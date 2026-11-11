import Clever.Core.Core
import Std.Data.HashMap

/-!
# Clever.Core.ParOutline — `par for` checking and outlining (SPEC-v1 §10.2, §10.4)

Owner: Safety/Parallel. `Driver.frontend` runs `run` after `Secrecy.check` and before the
ownership checker. For every `par for` it

1. checks the rules of §10.2 on the body: the roots of the sources are not named; nothing
   declared outside the body is assigned, borrowed as `&mut` or written through; no
   `return`; no nested `par for`; and, transitively through every function the body calls,
   no `extern` call and no `par for`;
2. moves the body into a function `f$parK(i, chunks.., captures..)`. A capture is a
   variable the body reads: a scalar or `Vec` is passed by value, anything in memory as a
   `&` borrow. The outlined function is ordinary Core, so the ownership checker, the Lean
   model and every backend handle it unchanged;
3. leaves a loop whose body is exactly that call:

   * `par for (i, c1 in X1.chunksExact(N1), ..)` stays a `Stmt.forChunks` with the `par`
     flag;
   * `par for (i, c in X.chunks(n))` becomes plain Core, in the order §10.3 gives:

         val c$len = X.len                 // X with its checks
         val c$n   = n
         val c$cnt = c$len / c$n + (c$len % c$n != 0).toU64()     // n == 0: division by zero
         for (i in 0 until c$cnt) { f$parK(i, X.sub(i * c$n, min(c$n, c$len - i * c$n)), ..) }

     The `sub` is unchecked: `i < c$cnt` gives `i * c$n < c$len`, and the length is the
     minimum of what is left.

The **meaning** of the result is the sequential loop that is written there, on every
target. That its body is a call of a function named `..$par..` (`isParBody`; `$` cannot
occur in a source name) is the licence for Lower to run the iterations through
`Inst.par`. The licence rests on the checks of step 1 and on the ownership checker, which
are tested, not proven (SPEC-v1 §10.6).

Between Elab and this pass, a `ChunkBind` with `n = 0` stands for the run-time chunk of
`X.chunks(n)`: its variable is a `&mut Slice<T>` and its source is the place
`X.sub(0, n)`, which carries `n`. No `n = 0` bind survives this pass.
-/

namespace Clever.Core.ParOutline

open Clever (Pos)

/-- Is `n` the name of an outlined `par for` body? -/
def isParName (n : String) : Bool := (n.splitOn "$par").length > 1

/-- Is this loop body the call a `par for` was outlined to? -/
def isParBody : List Stmt → Bool
  | [.expr _ (.call _ _ callee _)] => isParName callee
  | _ => false

def displayName (n : String) : String := (n.splitOn "'").headD n

/-! ## What a body does -/

inductive Ev where
  /-- A variable occurrence, with the type and mode recorded on it. -/
  | use (name : String) (ty : Ty) (mode : BorrowMode)
  | bind (name : String)
  /-- An assignment to, `&mut` borrow of, or slice write through a place with this root. -/
  | write (root : String)
  | ret
  | par
  | call (callee : String)

mutual
partial def evE : Expr → List Ev
  | .var t n m => [.use n t m]
  | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ | .field _ a .. => evE a
  | .binary _ _ _ a b | .index _ _ a b _ => evE a ++ evE b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.flatMap evE
  | .call _ _ f args => .call f :: args.flatMap evA
  | .ite _ c a b => evE c ++ evE a ++ evE b
  | .block _ ss r => evS ss ++ evE r
  | .ofPlace _ p => evP p
  | .sliceOp _ _ op ps as _ =>
    (if op.writes then (ps.head?.map fun p => [Ev.write p.root]).getD [] else []) ++
    ps.flatMap evP ++ as.flatMap evE
  | .construct _ _ as => as.flatMap evE
  | .cases _ s arms d => evE s ++ arms.flatMap (evE ·.body) ++ (d.map evE).getD []
  | .variantField _ x _ _ => evE x
  | _ => []

partial def evP : Place → List Ev
  | .var t n m => [.use n t m]
  | .const .. => []
  | .index _ _ b i _ => evP b ++ evE i
  | .field _ b .. => evP b
  | .sub _ _ b o n _ => evP b ++ evE o ++ evE n
  | .records _ _ b o n _ => evP b ++ evE o ++ evE n

partial def evA : CallArg → List Ev
  | .val e | .refTemp e => evE e
  | .ref p => evP p
  | .refMut p => .write p.root :: evP p

partial def evS (ss : List Stmt) : List Ev := ss.flatMap fun
  | .let _ n _ _ e => evE e ++ [.bind n]
  | .letTuple _ ns e => evE e ++ ns.filterMap fun (n?, _) => n?.map Ev.bind
  | .assign _ p v => .write p.root :: evP p ++ evE v
  | .forRange _ v _ lo hi body => evE lo ++ evE hi ++ [.bind v] ++ evS body
  | .ret _ v => .ret :: evE v
  | .expr _ e => evE e
  | .forChunks _ par idx srcs body =>
    (if par.isPar then [Ev.par] else []) ++ srcs.flatMap (fun c => evP c.src) ++
    [.bind idx] ++ srcs.map (fun c => Ev.bind c.name) ++ evS body
  | .while _ c m body => evE c ++ (m.map evE).getD [] ++ evS body
  | .brk _ => []
end

mutual
/-- No call and no statement block, so no effect: evaluating the expression again gives
the same value (or the same trap, which then already happened the first time). -/
partial def pureE : Expr → Bool
  | .lit .. | .boolLit .. | .unit .. | .var .. | .const .. => true
  | .unary _ _ a | .cast _ _ a | .field _ a .. => pureE a
  | .binary _ _ _ a b | .index _ _ a b _ => pureE a && pureE b
  | .ofPlace _ p => pureP p
  | _ => false

partial def pureP : Place → Bool
  | .var .. | .const .. => true
  | .index _ _ b i _ => pureP b && pureE i
  | .field _ b .. => pureP b
  | .sub _ _ b o n _ => pureP b && pureE o && pureE n
  | .records _ _ b o n _ => pureP b && pureE o && pureE n
end

/-! ## The pass -/

/-- What the transitive rules need to know about a function of the original program. -/
structure FInfo where
  isExtern : Bool
  /-- `pure extern fun` (SPEC-v3 §4.5): allowed in a parallel `let` (§10.4). -/
  isPure   : Bool := false
  hasPar   : Bool
  callees  : List String

structure Ctx where
  info  : Std.HashMap String FInfo
  fname : String := ""

structure St where
  next  : Nat := 0
  funcs : Array Func := #[]
  /-- Mode rewrite for the body being outlined (a captured variable becomes a `&`
  parameter). Empty outside `outline`. -/
  modes : Std.HashMap String BorrowMode := {}

abbrev M := ReaderT Ctx (StateT St (Except String))

instance {α : Type} : Inhabited (M α) := ⟨throw "ParOutline: internal error"⟩

def fail {α : Type} (p : Pos) (msg : String) : M α := do
  throw (p.errorAt s!"{msg} (in `{(← read).fname}`)")

def reMode (n : String) (m : BorrowMode) : M BorrowMode := do
  pure (((← get).modes[n]?).getD m)

/-- Functions reachable from `roots` through calls, each with the callee it was first
reached from (for the message). -/
partial def reachable (info : Std.HashMap String FInfo) (roots : List String) :
    List (String × String) :=
  go (roots.map fun r => (r, "")) []
where
  go (todo : List (String × String)) (seen : List (String × String)) : List (String × String) :=
    match todo with
    | [] => seen.reverse
    | (f, via) :: rest =>
      if seen.any (·.1 == f) then go rest seen
      else
        let cs := ((info[f]?).map (·.callees)).getD []
        go (rest ++ cs.map fun c => (c, f)) ((f, via) :: seen)

mutual
partial def rwE (e : Expr) : M Expr := do
  match e with
  | .var t n m => pure (.var t n (← reMode n m))
  | .unary t o a => pure (.unary t o (← rwE a))
  | .binary t p o a b => pure (.binary t p o (← rwE a) (← rwE b))
  | .cast t k a => pure (.cast t k (← rwE a))
  | .intrinsic t o as => pure (.intrinsic t o (← as.mapM rwE))
  | .call t p f as => pure (.call t p f (← as.mapM rwA))
  | .field t a r n i => pure (.field t (← rwE a) r n i)
  | .index t p a i c => pure (.index t p (← rwE a) (← rwE i) c)
  | .record t n fs => pure (.record t n (← fs.mapM rwE))
  | .arrayLit t es => pure (.arrayLit t (← es.mapM rwE))
  | .arrayRepeat t x n => pure (.arrayRepeat t (← rwE x) n)
  | .ite t c a b => pure (.ite t (← rwE c) (← rwE a) (← rwE b))
  | .block t ss r => do
    let ss' ← rwS ss
    pure (.block t ss' (← rwE r))
  | .prim t p as => pure (.prim t p (← as.mapM rwE))
  | .tuple t es => pure (.tuple t (← es.mapM rwE))
  | .ofPlace t p => pure (.ofPlace t (← rwP p))
  | .sliceOp t p o ps as c => pure (.sliceOp t p o (← ps.mapM rwP) (← as.mapM rwE) c)
  | .construct t v as => pure (.construct t v (← as.mapM rwE))
  | .cases t s arms d =>
    pure (.cases t (← rwE s) (← arms.mapM fun a => do pure (CaseArm.mk a.variants (← rwE a.body)))
      (← d.mapM rwE))
  | .variantField t x v k => pure (.variantField t (← rwE x) v k)
  | e => pure e

partial def rwP (p : Place) : M Place := do
  match p with
  | .var t n m => pure (.var t n (← reMode n m))
  | .const .. => pure p
  | .index t pos b i c => pure (.index t pos (← rwP b) (← rwE i) c)
  | .field t b r n i => pure (.field t (← rwP b) r n i)
  | .sub t pos b o n c => pure (.sub t pos (← rwP b) (← rwE o) (← rwE n) c)
  | .records t pos b o n c => pure (.records t pos (← rwP b) (← rwE o) (← rwE n) c)

partial def rwA (a : CallArg) : M CallArg := do
  match a with
  | .val e => pure (.val (← rwE e))
  | .refTemp e => pure (.refTemp (← rwE e))
  | .ref p => pure (.ref (← rwP p))
  | .refMut p => pure (.refMut (← rwP p))

partial def rwS (ss : List Stmt) : M (List Stmt) := do
  let mut out : List Stmt := []
  for s in ss do
    match s with
    | .let p n t m e => out := out ++ [.let p n t m (← rwE e)]
    | .letTuple p ns e => out := out ++ [.letTuple p ns (← rwE e)]
    | .assign p pl v => out := out ++ [.assign p (← rwP pl) (← rwE v)]
    | .forRange p v w lo hi body =>
      out := out ++ [.forRange p v w (← rwE lo) (← rwE hi) (← rwS body)]
    | .ret p v => out := out ++ [.ret p (← rwE v)]
    | .expr p e => out := out ++ [.expr p (← rwE e)]
    | .forChunks p par idx srcs body =>
      if par == .cpu then out := out ++ (← outline p idx srcs body)
      else
        -- a sequential chunk loop, or a `par(gpu) for`, which keeps its mode for Lower and
        -- `Flow.GpuKernel` (§10.5) and may not contain a `par for`
        if par == .gpu && (evS body).any (· matches .par) then
          fail p "nested `par for`: a `par(gpu) for` body may not contain a `par for` or another `par(gpu) for`"
        if par == .gpu then
          -- SPEC-v3 §5.3: memory from outside (slices, arrays, records) may be read, never
          -- written: the only `&mut` a kernel sees is its own chunks. Assignments to outside
          -- scalars are reported by `Flow.GpuKernel` (§10.5).
          let evs := evS body
          let bound := idx :: srcs.map (·.name) ++ evs.filterMap fun | .bind n => some n | _ => none
          for c in srcs do
            let r := c.src.root
            if evs.any fun | .use n .. => n == r | _ => false then
              fail p s!"par(gpu): `{displayName r}` is a source of this loop and may not be named in its body; use its chunk variable"
          for e in evs do
            if let .write r := e then
              if bound.contains r then continue
              let mem := evs.any fun
                | .use n t _ => n == r && (t.isAggregate || t.isSlice || t.isHeap)
                | _ => false
              let borrowed := evs.any fun
                | .use n t m => n == r && m != .own && !t.isAggregate && !t.isSlice
                | _ => false
              if mem || borrowed then
                fail p s!"par(gpu): the body writes `{displayName r}`, which is declared outside the loop; memory from outside is read-only in a kernel (SPEC-v3 §5.3: the only `&mut` a kernel sees is its own chunks)"
        let srcs' ← srcs.mapM fun c => do
          pure (ChunkBind.mk c.name (← rwP c.src) c.elem c.n c.mode)
        out := out ++ [.forChunks p par idx srcs' (← rwS body)]
    | .while p c m body => out := out ++ [.while p (← rwE c) (← m.mapM rwE) (← rwS body)]
    | .brk p => out := out ++ [.brk p]
  pure out

/-- The arms of a parallel `let` as `Elab.parLetLoop` builds them: `(result, component)`. -/
partial def parLetArms : Expr → Option (List (String × Expr))
  | .block _ [.assign _ (.index _ _ (.var _ r _) _ _) e] _ => some [(r, e)]
  | .ite _ _ (.block _ [.assign _ (.index _ _ (.var _ r _) _ _) e] _) rest =>
    (parLetArms rest).map ((r, e) :: ·)
  | _ => none

/-- A parallel `let` (SPEC-v3 §10.4): Elab leaves `par for` without sources whose body
writes component `k` into result `k` when the index is `k`. Each component may read what
is declared outside it and may not write it, return, contain a `par for` or call a
non-`pure` extern; it becomes `f$parK(k, &mut r1, .., &mut rn, captures..)` run for
`k = 0 .. n-1`, which Lower runs through `Inst.par` like a `par for`. -/
partial def outlineParLet (p : Pos) (idx : String) (body : List Stmt) : M (List Stmt) := do
  let c ← read
  let some arms := (match body with
      | [.expr _ e] => parLetArms e
      | _ => none)
    | fail p "internal: malformed parallel `let`"
  let results := arms.map (·.1)
  let mut caps : List (String × Ty × BorrowMode) := []
  let mut roots : List String := []
  for (_, e) in arms do
    let evs := evE e
    if evs.any (· matches .par) then
      fail p "a component of `par(..)` may not contain a `par for` or a parallel `let`"
    if evs.any (· matches .ret) then
      fail p "`return` inside a component of `par(..)`"
    let bound := evs.filterMap fun | .bind n => some n | _ => none
    for ev in evs do
      match ev with
      | .write r =>
        unless bound.contains r do
          fail p s!"`{displayName r}` is declared outside this `par(..)`: a component may read it, but not assign it, write through it or borrow it as `&mut` (SPEC-v3 §10.4)"
      | .use n t m =>
        unless bound.contains n || caps.any (·.1 == n) || results.contains n do
          caps := caps ++ [(n, t, m)]
      | .call f => roots := roots ++ [f]
      | _ => pure ()
  for (g, via) in reachable c.info roots.eraseDups do
    let how := if via.isEmpty then "" else s!" (reached through `{via}`)"
    match c.info[g]? with
    | some i =>
      if i.isExtern && !i.isPure then
        fail p s!"call of the extern function `{g}` in a component of `par(..)`{how}: only `pure extern` functions may run in parallel (SPEC-v3 §10.4)"
      if i.hasPar then
        fail p s!"nested `par for`: `{g}`, called in a component of `par(..)`{how}, contains a `par for` or a parallel `let`"
    | none => pure ()
  let mut params : List Param := [{ pos := p, name := idx, ty := .u64 }]
  let mut args : List CallArg := [.val (.var .u64 idx .own)]
  for (r, e) in arms do
    let ct := Ty.array e.ty 1
    params := params ++ [{ pos := p, name := r, ty := ct, mode := .refMut }]
    args := args ++ [.refMut (.var ct r .own)]
  let mut modes : Std.HashMap String BorrowMode := {}
  for (r, _) in arms do modes := modes.insert r .refMut
  for (n, t, m) in caps do
    if m == .own && !t.isAggregate && !t.isSlice && !t.isHeap then
      params := params ++ [{ pos := p, name := n, ty := t }]
      args := args ++ [.val (.var t n .own)]
    else
      params := params ++ [{ pos := p, name := n, ty := t, mode := .ref }]
      args := args ++ [.ref (.var t n m)]
      modes := modes.insert n .ref
  let k := (← get).next
  let name := s!"{c.fname}$par{k}"
  modify fun s => { s with next := k + 1, modes }
  let body' ← rwS body
  modify fun s => { s with modes := {} }
  let f : Func := { pos := p, name, params, ret := .unit
                    body := some (.block .unit body' (.unit .unit)) }
  modify fun s => { s with funcs := s.funcs.push f }
  let u := Ty.u64
  pure [.forRange p idx .w64 (.lit u 0) (.lit u arms.length)
    [.expr p (.call .unit p name args)]]

/-- Check §10.2 on one `par for` and outline its body. -/
partial def outline (p : Pos) (idx : String) (srcs : List ChunkBind) (body : List Stmt) :
    M (List Stmt) := do
  if srcs.isEmpty then return ← outlineParLet p idx body
  let c ← read
  let evs := evS body
  if evs.any (· matches .par) then
    fail p "nested `par for`: a `par for` body may not contain another one"
  if evs.any (· matches .ret) then
    fail p "`return` inside a `par for` body"
  match srcs.head? with
  | some s =>
    unless s.mode == .refMut do
      fail p s!"the first source of a `par for` must be writable (a `var` or a `&mut` parameter)"
  | none => fail p "`par for` without a source"
  let bound := idx :: srcs.map (·.name) ++ evs.filterMap fun | .bind n => some n | _ => none
  for s in srcs do
    let r := s.src.root
    if evs.any fun | .use n .. => n == r | _ => false then
      fail p s!"`{displayName r}` is a source of this `par for` and may not be named in its body; use the chunk variable `{displayName s.name}`"
  for e in evs do
    if let .write r := e then
      unless bound.contains r do
        fail p s!"`{displayName r}` is declared outside the `par for` body: the body may read it, but not assign it, write through it or borrow it as `&mut`"
  -- transitive rules: the body and everything it calls
  let roots := (evs.filterMap fun | .call f => some f | _ => none).eraseDups
  for (g, via) in reachable c.info roots do
    let how := if via.isEmpty then "" else s!" (reached through `{via}`)"
    match c.info[g]? with
    | some i =>
      if i.isExtern then
        fail p s!"call of the extern function `{g}` in a `par for` body{how}: a host function would see concurrent calls in any order"
      if i.hasPar then
        fail p s!"nested `par for`: `{g}`, called in this `par for` body{how}, contains a `par for`"
    | none => pure ()
  -- captures: every variable the body reads that it does not bind
  let mut caps : List (String × Ty × BorrowMode) := []
  for e in evs do
    if let .use n t m := e then
      unless bound.contains n || caps.any (·.1 == n) do caps := caps ++ [(n, t, m)]
  let mut params : List Param := [{ pos := p, name := idx, ty := .u64 }]
  let mut args : List CallArg := [.val (.var .u64 idx .own)]
  for s in srcs do
    let t : Ty := if s.n == 0 then .slice s.elem else .array s.elem s.n
    params := params ++ [{ pos := p, name := s.name, ty := t, mode := s.mode }]
    unless s.n == 0 do
      let pl := Place.var t s.name s.mode
      args := args ++ [if s.mode == .refMut then .refMut pl else .ref pl]
  let mut modes : Std.HashMap String BorrowMode := {}
  let mut capArgs : List CallArg := []
  for (n, t, m) in caps do
    -- a heap value (SPEC-v3 §2.3) is lent like memory, never moved into the body
    if m == .own && !t.isAggregate && !t.isSlice && !t.isHeap then
      params := params ++ [{ pos := p, name := n, ty := t }]
      capArgs := capArgs ++ [.val (.var t n .own)]
    else
      params := params ++ [{ pos := p, name := n, ty := t, mode := .ref }]
      capArgs := capArgs ++ [.ref (.var t n m)]
      modes := modes.insert n .ref
  let k := (← get).next
  let name := s!"{c.fname}$par{k}"
  modify fun s => { s with next := k + 1, modes }
  let body' ← rwS body
  modify fun s => { s with modes := {} }
  let f : Func := { pos := p, name, params, ret := .unit
                    body := some (.block .unit body' (.unit .unit)) }
  modify fun s => { s with funcs := s.funcs.push f }
  match srcs with
  | [.mk cname (.sub _ sp x _ size _) elem 0 _] =>
    -- `X.chunks(n)`: the sequential loop of §10.3 in plain Core
    unless pureP x do
      fail sp "the source of `chunks(n)` is evaluated for every chunk: it may not contain a call; bind the offsets to `val`s first"
    let u := Ty.u64
    let v (n : String) : Expr := .var u n .own
    let lenN := cname ++ "$len"
    let nN := cname ++ "$n"
    let cntN := cname ++ "$cnt"
    let quot := Expr.binary u p .udivChecked (v lenN) (v nN)
    let odd := Expr.binary .bool p .ne (.binary u p .uremNZ (v lenN) (v nN)) (.lit u 0)
    let cnt := Expr.binary u p .addWrap quot (.cast u .boolToUInt odd)
    let off := Expr.binary u p .mulWrap (v idx) (v nN)
    let left := Expr.binary u p .subWrap (v lenN) off
    let len := Expr.ite u (.binary .bool p .ult left (v nN)) left (v nN)
    let chunk := Place.sub (.slice elem) sp x off len false
    let call := Expr.call .unit p name (.val (v idx) :: .refMut chunk :: capArgs)
    pure [.let p lenN u false (.sliceOp u sp .len [x] [] false),
          .let p nN u false size,
          .let p cntN u false cnt,
          .forRange p idx .w64 (.lit u 0) (v cntN) [.expr p call]]
  | _ =>
    if srcs.any (·.n == 0) then fail p "`chunks(n)` takes the only source of a `par for`"
    pure [.forChunks p .cpu idx srcs [.expr p (.call .unit p name (args ++ capArgs))]]
end

/-- Check §10.2 and outline every `par for` body into a function. A program without
`par for` comes back unchanged. -/
def run (p : Program) : Except String Program := do
  let evsOf (f : Func) : List Ev := match f.body with
    | some b => evE b
    | none => []
  let all := p.funcs.map fun f => (f, evsOf f)
  unless all.any fun (_, evs) => evs.any (· matches .par) do return p
  let info : Std.HashMap String FInfo := all.foldl (fun m (f, evs) =>
    m.insert f.name { isExtern := f.isExtern, isPure := f.isPure
                      hasPar := evs.any (· matches .par)
                      callees := (evs.filterMap fun | .call g => some g | _ => none).eraseDups }) {}
  let mut funcs : Array Func := #[]
  for (f, evs) in all do
    match f.body with
    | some b =>
      if evs.any (· matches .par) then
        if (p.funcs.any fun g => isParName g.name) then
          throw s!"ParOutline: a function name contains `$par`"
        let (b', st) ← ((rwE b).run { info, fname := f.name }).run {}
        -- the outlined bodies first: a callee before its caller
        funcs := funcs ++ st.funcs
        funcs := funcs.push { f with body := some b' }
      else funcs := funcs.push f
    | none => funcs := funcs.push f
  pure { p with funcs := funcs.toList }

end Clever.Core.ParOutline
