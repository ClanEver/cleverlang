import Clever.Core.Core

/-!
# Clever.Core.Ownership — v0 borrow / aliasing checker on Core

Owner: ownership component. Runs after Elab, before Lower; it does not change the program.

The checker walks every function body, law claim and constant initializer, keeping a flat
table of binders (Core binder names are unique per function, invariant 2) with their kind:
by-value / `&` / `&mut` parameter, `val`, `var`, or `for` variable. It re-checks the rules Elab
already enforces with friendlier messages (assignability, `&mut` roots) so that hand-built or
transformed Core is also checked, and adds the rules Elab does not check: no aliasing of a
`&mut` argument within one call, and no write by a later argument to the root of a `&`
argument of the same call.
-/

namespace Clever.Core.Ownership

open Clever (Pos)

/-- What a name is bound to inside a function. -/
inductive Binder where
  | param (m : BorrowMode)
  | val
  | var
  | forVar
  deriving Repr, BEq, Inhabited

structure Ctx where
  funcs : List Func := []
  where_ : String := ""

abbrev OwnM := ReaderT Ctx (StateT (List (String × Binder)) (Except String))

/-- Strip Elab's renaming suffix (`x'2` ↦ `x`) for messages. -/
def displayName (n : String) : String := (n.splitOn "'").headD n

def err {α} (p : Pos) (msg : String) : OwnM α := do
  let w := (← read).where_
  throw (p.errorAt (if w.isEmpty then msg else s!"{msg} (in {w})"))

def binder? (n : String) : OwnM (Option Binder) := return (← get).lookup n

def bind (n : String) (b : Binder) : OwnM Unit := modify ((n, b) :: ·)

def describe : Binder → String
  | .val => "a `val` (declare it with `var` to make it mutable)"
  | .var => "a `var`"
  | .forVar => "a `for` loop variable"
  | .param .own => "a by-value parameter (declare it `&mut` to modify the caller's value)"
  | .param .ref => "a `&` (read-only) parameter"
  | .param .refMut => "a `&mut` parameter"

def pick (q p : Pos) : Pos := if q.isNone then p else q

/-- A variable read/borrow must use the binder's mode (`own` for locals). -/
def checkVarMode (p : Pos) (n : String) (m : BorrowMode) : OwnM Unit := do
  match ← binder? n with
  | none => err p s!"unknown variable `{displayName n}`"
  | some (.param m') =>
    if m != m' then err p s!"borrow mode mismatch for parameter `{displayName n}`"
  | some _ =>
    if m != .own then err p s!"local `{displayName n}` used as a borrowed parameter"

/-- The root of a place that is written (assignment target or `&mut` argument) must be a
`var` local or a `&mut` parameter. -/
def checkMutRoot (p : Pos) (what : String) (pl : Place) : OwnM Unit := do
  let r := pl.root
  if pl.isConstRoot then err p s!"{what} `{r}`: it is a constant"
  match ← binder? r with
  | none => err p s!"{what} `{displayName r}`: unknown variable"
  | some .var => pure ()
  | some (.param .refMut) => pure ()
  | some b => err p s!"{what} `{displayName r}`: it is {describe b}"

mutual
/-- Does the expression mention variable `r` (read, borrow, or assignment)? -/
partial def mentionsE (r : String) : Expr → Bool
  | .var _ n _ => n == r
  | .unary _ _ a | .cast _ _ a => mentionsE r a
  | .binary _ _ _ a b => mentionsE r a || mentionsE r b
  | .intrinsic _ _ as => as.any (mentionsE r)
  | .call _ _ _ args => args.any (mentionsA r)
  | .field _ x .. => mentionsE r x
  | .index _ _ a i _ => mentionsE r a || mentionsE r i
  | .record _ _ fs | .arrayLit _ fs => fs.any (mentionsE r)
  | .arrayRepeat _ e _ => mentionsE r e
  | .ite _ c a b => mentionsE r c || mentionsE r a || mentionsE r b
  | .block _ ss res => ss.any (mentionsS r) || mentionsE r res
  | _ => false

partial def mentionsP (r : String) : Place → Bool
  | .var _ n _ => n == r
  | .const _ n => n == r
  | .index _ _ b i _ => mentionsP r b || mentionsE r i
  | .field _ b .. => mentionsP r b

partial def mentionsA (r : String) : CallArg → Bool
  | .val e | .refTemp e => mentionsE r e
  | .ref p | .refMut p => mentionsP r p

partial def mentionsS (r : String) : Stmt → Bool
  | .let _ _ _ _ e => mentionsE r e
  | .assign _ p v => mentionsP r p || mentionsE r v
  | .forRange _ _ _ lo hi body => mentionsE r lo || mentionsE r hi || body.any (mentionsS r)
  | .ret _ v => mentionsE r v
  | .expr _ e => mentionsE r e
end

mutual
/-- May evaluating the expression write (any part of) variable `r`? True when it contains an
assignment to a place rooted at `r`, or a call that passes a place rooted at `r` as `&mut`.
(Core has no other way to write a variable: constants are immutable and a callee can only
write the caller's variables through its `&mut` parameters.) -/
partial def writesE (r : String) : Expr → Bool
  | .unary _ _ a | .cast _ _ a => writesE r a
  | .binary _ _ _ a b => writesE r a || writesE r b
  | .intrinsic _ _ as => as.any (writesE r)
  | .call _ _ _ args => args.any (writesA r)
  | .field _ x .. => writesE r x
  | .index _ _ a i _ => writesE r a || writesE r i
  | .record _ _ fs | .arrayLit _ fs => fs.any (writesE r)
  | .arrayRepeat _ e _ => writesE r e
  | .ite _ c a b => writesE r c || writesE r a || writesE r b
  | .block _ ss res => ss.any (writesS r) || writesE r res
  | _ => false

/-- May evaluating the place (its index expressions) write variable `r`? -/
partial def writesP (r : String) : Place → Bool
  | .var .. | .const .. => false
  | .index _ _ b i _ => writesP r b || writesE r i
  | .field _ b .. => writesP r b

partial def writesA (r : String) : CallArg → Bool
  | .val e | .refTemp e => writesE r e
  | .ref p => writesP r p
  | .refMut p => p.root == r || writesP r p

partial def writesS (r : String) : Stmt → Bool
  | .let _ _ _ _ e => writesE r e
  | .assign _ p v => p.root == r || writesP r p || writesE r v
  | .forRange _ _ _ lo hi body => writesE r lo || writesE r hi || body.any (writesS r)
  | .ret _ v => writesE r v
  | .expr _ e => writesE r e
end

mutual
partial def chkE (p : Pos) : Expr → OwnM Unit
  | .var _ n m => checkVarMode p n m
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ => pure ()
  | .unary _ _ a | .cast _ _ a => chkE p a
  | .binary _ q _ a b => do chkE (pick q p) a; chkE (pick q p) b
  | .intrinsic _ _ as => as.forM (chkE p)
  | .call _ q f args => chkCall (pick q p) f args
  | .field _ r .. => chkE p r
  | .index _ q a i _ => do chkE (pick q p) a; chkE (pick q p) i
  | .record _ _ fs | .arrayLit _ fs => fs.forM (chkE p)
  | .arrayRepeat _ e _ => chkE p e
  | .ite _ c a b => do chkE p c; chkE p a; chkE p b
  | .block _ ss r => do ss.forM (chkS p); chkE p r

partial def chkPlace (p : Pos) : Place → OwnM Unit
  | .var _ n m => checkVarMode p n m
  | .const _ _ => pure ()
  | .index _ q b i _ => do chkPlace (pick q p) b; chkE (pick q p) i
  | .field _ b .. => chkPlace p b

partial def chkS (p : Pos) (s : Stmt) : OwnM Unit := do
  let q := pick s.pos p
  match s with
  | .let _ n _ m init =>
    chkE q init
    if (← binder? n).isSome then err q s!"binder `{n}` is declared twice"
    bind n (if m then .var else .val)
  | .assign _ pl v =>
    chkPlace q pl
    checkMutRoot q "cannot assign to" pl
    chkE q v
  | .forRange _ n _ lo hi body =>
    chkE q lo
    chkE q hi
    if (← binder? n).isSome then err q s!"binder `{n}` is declared twice"
    bind n .forVar
    body.forM (chkS q)
  | .ret _ v => chkE q v
  | .expr _ e => chkE q e

partial def chkCall (p : Pos) (f : String) (args : List CallArg) : OwnM Unit := do
  -- the callee's parameter modes must match the argument kinds
  match (← read).funcs.find? (·.name == f) with
  | none => err p s!"call to unknown function `{f}`"
  | some fn =>
    if fn.params.length != args.length then
      err p s!"`{f}` takes {fn.params.length} arguments, got {args.length}"
    for (prm, a) in fn.params.zip args do
      if prm.mode != a.mode then
        err p s!"argument for parameter `{prm.name}` of `{f}` is passed with the wrong borrow mode"
  for a in args do
    match a with
    | .val e | .refTemp e => chkE p e
    | .ref pl => chkPlace p pl
    | .refMut pl =>
      if pl.isConstRoot then err p s!"cannot pass constant `{pl.root}` as `&mut` to `{f}`"
      chkPlace p pl
      checkMutRoot p s!"cannot pass as `&mut` to `{f}`" pl
  -- exclusivity: a `&mut` argument's root appears in no other argument
  let indexed := (List.range args.length).zip args
  for (i, a) in indexed do
    if let .refMut pl := a then
      let r := pl.root
      for (j, b) in indexed do
        if i != j && mentionsA r b then
          let how := match b with
            | .refMut _ => "also passed as `&mut`"
            | .ref _ | .refTemp _ => "also borrowed"
            | .val _ => "also read"
          err p s!"`{displayName r}` is passed as `&mut` to `{f}` and {how} in another argument of the same call"
  -- a `&` argument is a pointer taken at its position and read by the callee only after all
  -- arguments are evaluated, so no *later* argument may write its root (otherwise pointer
  -- backends would see the write and a by-value model would not)
  for (i, a) in indexed do
    if let .ref pl := a then
      let r := pl.root
      for (j, b) in indexed do
        if i < j && writesA r b then
          err p s!"`{displayName r}` is borrowed by `{f}` and modified by a later argument of the same call"
end

/-- Check the v0 ownership rules on an elaborated program:

* in one call, a variable passed as `&mut` (any place rooted at it) must not appear in any
  other argument of the same call (neither borrowed nor read by value);
* in one call, a variable borrowed as `&` (any place rooted at it) must not be written by a
  later argument of the same call (an assignment in a block, or a nested call passing it as
  `&mut`). Together with the previous rule this makes every borrow observe exactly the value
  at its argument position, so pointer semantics (Interp, C, wasm) and a copy-at-position
  model (`Elab.Eval`, the Lean model) agree;
* `&mut` arguments must be places rooted at a `var` local or a `&mut` parameter
  (not a `val`, a `&` parameter, a `for` variable or a `const`);
* assignments must target places rooted at a `var` local or a `&mut` parameter;
* borrows never escape: `ref`/`refMut` parameters are only read, written, or re-borrowed in
  calls (Core has no way to store or return a pointer, so this is a sanity check).

Returns `.ok ()` or the first violation as `"line:col: message"`. -/
def checkProgram (p : Program) : Except String Unit := do
  let ctx (w : String) : Ctx := { funcs := p.funcs, where_ := w }
  for f in p.funcs do
    let mut seen : List String := []
    for q in f.params do
      if seen.contains q.name then .error (f.pos.errorAt s!"duplicate parameter `{q.name}` of `{f.name}`")
      seen := q.name :: seen
    if let some b := f.body then
      let init := f.params.reverse.map fun q => (q.name, Binder.param q.mode)
      ((chkE f.pos b).run (ctx s!"function `{f.name}`")).run' init
  for l in p.laws do
    for q in l.params do
      if q.mode != .own then
        .error (l.pos.errorAt s!"law parameter `{q.name}` of `{l.name}` must be passed by value")
    let init := l.params.reverse.map fun q => (q.name, Binder.param .own)
    ((chkE l.pos l.claim).run (ctx s!"law `{l.name}`")).run' init
  for c in p.consts do
    ((chkE c.pos c.init).run (ctx s!"constant `{c.name}`")).run' []

end Clever.Core.Ownership
