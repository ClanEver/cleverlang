import Clever.Core.ParOutline
import Clever.Core.Moves

/-!
# Clever.Core.Tasks — captures and lending of `spawn { }` (SPEC-v3 §10.2)

Owner: `concurrency`. `Elab` elaborates the body of `spawn { body }` in the enclosing
function, so its variables resolve as usual, and then moves it into a function of its own,
`f$taskK(captures..)`, a `suspend` function. This file says what the body captures and how,
and checks the structured-concurrency rules of §10.2 on a whole function body:

* **Captures.** A variable the body reads or writes that it does not bind is a capture:
  written (assigned, written through, lent `&mut`) → a `&mut` capture; else a scalar of the
  enclosing function's own (`val`, `var`, by-value parameter) → copied at the spawn; else
  (memory: arrays, records, slices, heap values, borrowed parameters) → a `&` capture,
  except that a flat heap value of the enclosing function's own (`Bytes`, `String`, `Buf<T>`
  of a scalar) that the body moves is moved in (§10.11: made unique at the spawn). A
  capability (§4.4) is used by at most one task, even when it is only read (an oracle read
  consumes an answer), so every capture of one is *exclusive*, like `&mut`.
* **Lending.** A task lends its `&`/`&mut` captures from its spawn to the end of the
  innermost enclosing `scope { }`. While lent: an exclusive capture may not be captured by
  another task, read or written by the parent, or declared again (a loop's next iteration);
  a shared (`&`) capture may be captured `&` by other tasks and read by the parent, but not
  written, captured exclusively, or declared again. So tasks of one scope never share
  mutable state and a scope's result does not depend on the schedule.

The check walks the function's statements in order, with every loop body taken **twice**:
the second copy stands for the next iteration, so a task spawned in a loop that captures
`&mut` (two tasks would share it), or a loop that writes what an earlier iteration's task
borrows, is caught by the same in-order rule. Scopes nest: `clv$scopeBegin` /
`clv$scopeEnd` calls (what Elab emits for `scope { }`) open and close a set of loans.
-/

namespace Clever.Core.Tasks

open Clever (Pos)
open ParOutline (Ev evE evP)

/-- How a task gets a capture. -/
structure Capture where
  name  : String
  ty    : Ty
  /-- The mode of the task function's parameter (and of the spawn's argument). -/
  mode  : BorrowMode
  /-- The binder's own mode in the enclosing function (`own` for a local). -/
  binder : BorrowMode
  /-- `&mut`, or a capability: one task only (§10.2). -/
  excl  : Bool
  deriving Repr, Inhabited

/-- The captures of a task body, in order of first use. `isCap ty` says whether a type is
a capability class. Fails with a message (without position) on `return`. -/
def captures (isCap : Ty → Bool) (body : Expr) : Except String (List Capture) := do
  let evs := evE body
  if evs.any (· matches .ret) then
    throw "`return` inside a `spawn { }` body: a task ends at the end of its body"
  let bound := evs.filterMap fun | .bind n => some n | _ => none
  let writes := evs.filterMap fun | .write r => some r | _ => none
  let mut out : List Capture := []
  for e in evs do
    if let .use n t m := e then
      if bound.contains n || out.any (·.name == n) then continue
      let flatHeap := match t with
        | .str => true
        | .buf e => e.isScalar
        | _ => false
      let mode : BorrowMode :=
        if writes.contains n then .refMut
        else if m == .own && !t.isAggregate && !t.isSlice && !t.isHeap && !isCap t then .own
        else if m == .own && flatHeap && Moves.movesE Ty.isHeap n body then .own
        else .ref
      out := out ++ [{ name := n, ty := t, mode, binder := m, excl := mode == .refMut || isCap t }]
  pure out

/-- What the lending check sees: an event of `ParOutline`, or a spawn. -/
inductive Act where
  | ev (e : Ev)
  | spawn (pos : Pos) (f : String)

/-- Spawn sites by the name of their spawn function, with their borrowed captures
(`(name, exclusive)`); by-value captures lend nothing. -/
abbrev SpawnTable := List (String × List (String × Bool))

mutual
partial def actE (tbl : SpawnTable) (e : Expr) : List Act :=
  match e with
  | .call _ p f args =>
    if (tbl.lookup f).isSome then
      -- the spawn's own arguments are the loans themselves, not uses by the parent
      [.spawn p f]
    else .ev (.call f) :: args.flatMap (actA tbl)
  | .ite _ c t e => actE tbl c ++ actE tbl t ++ actE tbl e
  | .block _ ss r => actS tbl ss ++ actE tbl r
  | .record _ _ as | .tuple _ as | .arrayLit _ as | .construct _ _ as => as.flatMap (actE tbl)
  | .cases _ sc arms d => actE tbl sc ++ arms.flatMap (actE tbl ·.body) ++ ((d.map (actE tbl)).getD [])
  | e => (evE e).map .ev

partial def actA (tbl : SpawnTable) : CallArg → List Act
  | .val e | .refTemp e => actE tbl e
  | .ref p => (evP p).map .ev
  | .refMut p => .ev (.write p.root) :: (evP p).map .ev

partial def actS (tbl : SpawnTable) (ss : List Stmt) : List Act := ss.flatMap fun s =>
  match s with
  | .let _ n _ _ e => actE tbl e ++ [.ev (.bind n)]
  | .letTuple _ ns e => actE tbl e ++ ns.filterMap fun (n?, _) => n?.map fun n => Act.ev (.bind n)
  | .assign _ p v => .ev (.write p.root) :: (evP p).map .ev ++ actE tbl v
  | .forRange _ v _ lo hi body =>
    let once := .ev (.bind v) :: actS tbl body
    actE tbl lo ++ actE tbl hi ++ once ++ once
  | .ret _ v => .ev .ret :: actE tbl v
  | .expr _ e => actE tbl e
  | .forChunks _ par idx srcs body =>
    let once := (if par.isPar then [Act.ev .par] else []) ++ .ev (.bind idx) ::
      srcs.map (fun c => Act.ev (.bind c.name)) ++ actS tbl body
    (srcs.flatMap fun c => (evP c.src).map .ev) ++ once ++ once
  | .while _ c m body =>
    let once := actE tbl c ++ ((m.map (actE tbl)).getD []) ++ actS tbl body
    once ++ once
  | .brk _ => []
end

/-- The display form of a unique binder name (`x'2` is `x`). -/
def display (n : String) : String := ParOutline.displayName n

/-- Check the lending rules of §10.2 over a function body. -/
def checkLending (tbl : SpawnTable) (body : Expr) : Except String Unit := do
  -- loans of the open scopes, innermost first: (name, exclusive, where it was lent)
  let mut scopes : List (List (String × Bool × Pos)) := [[]]
  for a in actE tbl body do
    let lent := scopes.flatten
    match a with
    | .spawn p f =>
      for (n, excl) in (tbl.lookup f).getD [] do
        if let some (_, e0, _) := lent.find? (·.1 == n) then
          if excl || e0 then
            throw (p.errorAt s!"`{display n}` is captured by two tasks while one may change it: a `&mut` capture, or a capability, belongs to one task of a scope (SPEC-v3 §10.2); a task spawned in a loop counts once per iteration")
        scopes := match scopes with
          | top :: rest => ((n, excl, p) :: top) :: rest
          | [] => [[(n, excl, p)]]
    | .ev (.call "clv$scopeBegin") => scopes := [] :: scopes
    | .ev (.call "clv$scopeEnd") => scopes := scopes.tail
    | .ev (.use n _ _) =>
      if let some (_, true, p) := lent.find? (·.1 == n) then
        throw (p.errorAt s!"`{display n}` is lent to a task (a `&mut` capture or a capability) until the end of its scope; it cannot be used here before the scope ends (SPEC-v3 §10.2)")
    | .ev (.write n) =>
      if let some (_, _, p) := lent.find? (·.1 == n) then
        throw (p.errorAt s!"`{display n}` is lent to a task until the end of its scope; it cannot be changed before the scope ends (SPEC-v3 §10.2)")
    | .ev (.bind n) =>
      if let some (_, _, p) := lent.find? (·.1 == n) then
        throw (p.errorAt s!"`{display n}` is lent to a task until the end of its scope, but the next iteration of a loop declares it again; declare it outside the loop (SPEC-v3 §10.2)")
    | _ => pure ()

end Clever.Core.Tasks
