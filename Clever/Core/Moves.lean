import Clever.Core.Core
import Clever.Core.Ownership
import Clever.Core.ParOutline
import Clever.Core.Walk

/-!
# Clever.Core.Moves — moves of heap values (SPEC-v3 §2.3, owner `bytes`)

Runs with the ownership checker (`Ownership.checkProgram` calls `checkProgram` last). A
heap value (`Ty.isHeap`: `Buf<T>`, `Bytes`) moves when it is read as a value
(`Expr.var t n .own` with `t.isHeap`: assignment, a by-value argument, a result); every
other use goes through a place (`b.len`, `b[i]`, `b.share()`, a `&`/`&mut` borrow). The
checker follows the evaluation order of `Core.lean` with the set of variables that *may*
have been moved on some path, and reports:

* a use of a moved variable: ``x was moved at L:C; write `x.share()` before the move to
  keep a second reference`` (an assignment of the whole variable re-initializes it);
* a move or `share()` of a variable in a call that also borrows it (the borrow would see
  a moved or no longer unique value);
* a place rooted at a heap variable whose index expressions, assigned value or slice
  operation arguments write, move or share that variable: the place's address is taken
  first, and growth or a move could free the block behind it;
* heap values inside a `par for` body (§2.3: no allocation, `share()` or drop happens in a
  parallel region in this stage).

Loops are analysed to a fixed point, so a move in one iteration and a use in the next
is reported. Unreachable code (after `return`, `break` or `unreachable`) moves nothing.
-/

namespace Clever.Core.Moves

open Clever (Pos)

/-- The variables that may have been moved, with the first move's position; `none` when
control cannot reach the point. -/
abbrev State := Option (List (String × Pos))

def join : State → State → State
  | none, s | s, none => s
  | some a, some b => some (a ++ b.filter fun (n, _) => !(a.any (·.1 == n)))

structure Ctx where
  where_ : String := ""
  /-- The states at the `break`s of the innermost loop are collected here. -/
  inLoop : Bool := false

structure St where
  cur : State := some []
  brks : State := none

abbrev MM := ReaderT Ctx (StateT St (Except String))

def err {α} (p : Pos) (msg : String) : MM α := do
  let w := (← read).where_
  throw (p.errorAt (if w.isEmpty then msg else s!"{msg} (in {w})"))

def displayName := Ownership.displayName

/-- The root variable of a place and the root's type, when the root is a heap variable. -/
def heapRoot? : Place → Option String
  | .var t n _ => if t.isHeap then some n else none
  | .const .. => none
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _ => heapRoot? b

mutual
/-- Does evaluating `e` move or `share()` variable `r`? -/
partial def movesE (r : String) : Expr → Bool
  | .var t n .own => t.isHeap && n == r
  | .sliceOp _ _ op ps as _ =>
    (op == .bufShare && ps.any (heapRoot? · == some r)) || ps.any (movesP r) || as.any (movesE r)
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .arrayRepeat _ a _ => movesE r a
  | .binary _ _ _ a b | .index _ _ a b _ => movesE r a || movesE r b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.any (movesE r)
  | .call _ _ _ args => args.any fun
    | .val e | .refTemp e => movesE r e
    | .ref p | .refMut p => movesP r p
  | .ite _ c a b => movesE r c || movesE r a || movesE r b
  | .block _ ss res => ss.any (movesS r) || movesE r res
  | .ofPlace _ p => movesP r p
  | .construct _ _ as => as.any (movesE r)
  | .cases _ sc arms d => movesE r sc || arms.any (movesE r ·.body) || d.any (movesE r)
  | .variantField _ e _ _ => movesE r e
  | _ => false

partial def movesP (r : String) : Place → Bool
  | .var .. | .const .. => false
  | .index _ _ b i _ => movesP r b || movesE r i
  | .field _ b .. => movesP r b
  | .sub _ _ b o n _ | .records _ _ b o n _ => movesP r b || movesE r o || movesE r n

partial def movesS (r : String) : Stmt → Bool
  | .let _ _ _ _ e | .letTuple _ _ e | .ret _ e | .expr _ e => movesE r e
  | .assign _ p v => movesP r p || movesE r v
  | .forRange _ _ _ lo hi body => movesE r lo || movesE r hi || body.any (movesS r)
  | .forChunks _ _ _ srcs body => srcs.any (fun s => movesP r s.src) || body.any (movesS r)
  | .while _ c m body => movesE r c || m.any (movesE r) || body.any (movesS r)
  | .brk _ => false
end

/-- Writes, moves or shares `r` (anything that may change or free its block). -/
def touchesE (r : String) (e : Expr) : Bool := Ownership.writesE r e || movesE r e

/-- Does a place's own evaluation (index expressions, offsets) touch `r`? -/
def touchesP (r : String) (p : Place) : Bool := Ownership.writesP r p || movesP r p

mutual
/-- Is any expression in here (or a binder) of a heap type? -/
partial def heapE (e : Expr) : Bool :=
  Core.foldExpr (fun b x => b || x.ty.isHeap) false e

partial def heapS (s : Stmt) : Bool :=
  match s with
  | .let _ _ t _ e => t.isHeap || heapE e
  | s => Core.foldStmt (fun b x => b || x.ty.isHeap) false s
end

def use (p : Pos) (n : String) : MM Unit := do
  match (← get).cur with
  | none => pure ()
  | some ms =>
    if let some (_, q) := ms.find? (·.1 == n) then
      err p s!"`{displayName n}` was moved at {q.line}:{q.col}; write `{displayName n}.share()` before the move to keep a second reference"

def move (p : Pos) (n : String) : MM Unit := do
  use p n
  modify fun s => { s with cur := s.cur.map fun ms => ms ++ [(n, p)] }

def reinit (n : String) : MM Unit :=
  modify fun s => { s with cur := s.cur.map (·.filter (·.1 != n)) }

def pick (q p : Pos) : Pos := if q.isNone then p else q

/-- A place rooted at a heap variable whose evaluation must not change it. -/
def guardPlace (p : Pos) (pl : Place) : MM Unit := do
  if let some r := heapRoot? pl then
    if touchesP r pl then
      err p s!"an index of `{displayName r}` changes `{displayName r}` while its place is evaluated; compute the index first (`val i = ...`)"

mutual
partial def expr (p : Pos) : Expr → MM Unit
  | .var t n m => do if t.isHeap && m == .own then move p n
  | .lit .. | .boolLit .. | .unit _ | .const .. => pure ()
  | .unreachable _ => modify fun s => { s with cur := none }
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .arrayRepeat _ a _ => expr p a
  | .binary _ q _ a b => do expr (pick q p) a; expr (pick q p) b
  | .index _ q a i _ => do expr (pick q p) a; expr (pick q p) i
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.forM (expr p)
  | .call _ q _ args => call (pick q p) args
  | .ite _ c a b => do
    expr p c
    let s0 := (← get).cur
    expr p a
    let s1 := (← get).cur
    modify fun s => { s with cur := s0 }
    expr p b
    modify fun s => { s with cur := join s1 s.cur }
  | .block _ ss r => do ss.forM (stmt p); expr p r
  | .ofPlace _ pl => place p pl
  | .construct _ _ as => as.forM (expr p)
  | .variantField _ e _ _ => expr p e
  | .unwrapFail .. => modify fun s => { s with cur := none }
  | .cases _ sc arms d => do
    expr p sc
    let s0 := (← get).cur
    let mut acc : State := none
    for a in arms.map (·.body) ++ d.toList do
      modify fun s => { s with cur := s0 }
      expr p a
      acc := join acc (← get).cur
    modify fun s => { s with cur := acc }
  | .sliceOp _ q op ps as _ => do
    let q := pick q p
    -- a slice operation (not a `Buf` one, whose handle is read after its arguments) on a
    -- heap place: its address is taken before the arguments run
    unless op.isBuf do
      for pl in ps do
        if let some r := heapRoot? pl then
          if as.any (touchesE r) then
            err q s!"an argument changes `{displayName r}` while it is being accessed; compute it first (`val v = ...`)"
    ps.forM (place q)
    as.forM (expr q)

partial def place (p : Pos) (pl : Place) : MM Unit := do
  guardPlace p pl
  match pl with
  | .var t n _ => if t.isHeap then use p n
  | .const .. => pure ()
  | .index _ q b i _ => do place (pick q p) b; expr (pick q p) i
  | .field _ b .. => place p b
  | .sub _ q b o n _ | .records _ q b o n _ => do place (pick q p) b; expr (pick q p) o; expr (pick q p) n

partial def call (p : Pos) (args : List CallArg) : MM Unit := do
  -- a variable borrowed by one argument is not moved or shared by another
  let indexed := (List.range args.length).zip args
  for (i, a) in indexed do
    let root? := match a with
      | .ref pl | .refMut pl => heapRoot? pl
      | _ => none
    if let some r := root? then
      for (j, b) in indexed do
        if i != j then
          let bad := match b with
            | .val e | .refTemp e => movesE r e
            | .ref q | .refMut q => movesP r q
          if bad then
            err p s!"`{displayName r}` is borrowed by this call and moved or shared by another of its arguments; move or share it before the call"
  for a in args do
    match a with
    | .val e | .refTemp e => expr p e
    | .ref pl | .refMut pl => place p pl

partial def loop (body : MM Unit) : MM Unit := do
  -- to a fixed point: the body may run any number of times (zero included)
  let outer := (← get).brks
  let mut inS := (← get).cur
  let mut exits : State := none
  for _ in [0:64] do
    modify fun s => { s with cur := inS, brks := none }
    withReader ({ · with inLoop := true }) body
    let st ← get
    exits := join exits st.brks
    let next := join inS st.cur
    if next == inS then break
    inS := next
  modify fun s => { s with cur := join inS exits, brks := outer }

partial def stmt (p : Pos) (s : Stmt) : MM Unit := do
  let q := pick s.pos p
  match s with
  | .let _ n _ _ init => do expr q init; reinit n
  | .letTuple _ _ init => expr q init
  | .assign _ pl v => do
    match pl with
    | .var t n _ =>
      expr q v
      if t.isHeap then reinit n
    | _ =>
      if let some r := heapRoot? pl then
        if touchesE r v then
          err q s!"the value assigned to an element of `{displayName r}` changes `{displayName r}`; compute it first (`val v = ...`)"
      place q pl
      expr q v
  | .ret _ v => do expr q v; modify fun st => { st with cur := none }
  | .expr _ e => expr q e
  | .brk _ => modify fun st => { st with brks := join st.brks st.cur, cur := none }
  | .forRange _ _ _ lo hi body => do
    expr q lo
    expr q hi
    loop (body.forM (stmt q))
  | .while _ c m body => do
    loop do
      expr q c
      if let some m := m then expr q m
      body.forM (stmt q)
  | .forChunks _ _ _ srcs body => do
    for s in srcs do place q s.src
    loop (body.forM (stmt q))
end

/-- The functions that may allocate, move, share or drop a heap value, directly or through
a call. -/
partial def heapFuncs (prog : Program) : List String := Id.run do
  let direct := prog.funcs.filter fun f =>
    f.params.any (fun q => q.ty.isHeap && q.mode == .own) || f.ret.isHeap ||
      f.codeExprs.any heapE
  let mut out := direct.map (·.name)
  let mut changed := true
  while changed do
    changed := false
    for f in prog.funcs do
      if !out.contains f.name && f.codeExprs.any (·.callees.any out.contains) then
        out := out ++ [f.name]
        changed := true
  out

/-- Check every function body (SPEC-v3 §2.3). -/
def checkProgram (prog : Program) : Except String Unit := do
  -- no heap work in a parallel region (SPEC-v3 §2.3): the body of every `par for` is an
  -- outlined function `..$par..` (`ParOutline`), or a `par` chunk loop
  let heap := heapFuncs prog
  let parBad (callees : List String) (direct : Bool) : Option String :=
    if direct then some "a heap value"
    else (callees.find? heap.contains).map fun c => s!"a call of `{c}`"
  let parErr (p : Pos) (what : String) : Except String Unit :=
    throw (p.errorAt s!"par for bodies may not allocate (they may not use heap values: {what}; SPEC-v3 §2.3)")
  for f in prog.funcs do
    if ParOutline.isParName f.name then
      if let some b := f.body then
        if let some what := parBad b.callees (heapE b) then parErr f.pos what
    if let some b := f.body then
      let loops := Core.foldExpr (fun acc e => match e with
        | .block _ ss _ => acc ++ ss.filterMap fun
          | .forChunks q par _ _ body => if par.isPar then some (q, body) else none
          | _ => none
        | _ => acc) [] b
      for (q, body) in loops do
        let callees := body.flatMap fun s => Core.foldStmt (fun acc e => acc ++ e.callees) [] s
        if let some what := parBad callees (body.any heapS) then parErr q what
  for f in prog.funcs do
    if let some b := f.body then
      ((expr f.pos b).run { where_ := s!"function `{f.name}`" }).run' {}
  -- a heap value cannot be moved by a contract clause (Elab rejects it; checked again here)
  for f in prog.funcs do
    for r in f.requires do
      if heapE r.clause && Core.foldExpr (fun b e => b || match e with
          | .var t _ .own => t.isHeap
          | _ => false) false r.clause then
        throw (r.pos.errorAt s!"a `requires` clause of `{f.name}` moves a heap value")

end Clever.Core.Moves
