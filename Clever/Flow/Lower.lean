import Std.Data.HashMap
import Clever.Core.Core
import Clever.Flow.IR

/-!
# Clever.Flow.Lower — typed Core → Flow

Owner: lowering component. Target-independent: the result uses any widths (`bv 1 … bv 128`)
and has `Module.target = none`. Only the **exact** typing forms of `IR.lean` are produced.

## Storage of Core bindings
* own scalar parameters and immutable scalar `val`s: plain operands (a temp or an immediate);
* `var` scalars: a *slot* (mutable local);
* `Unit` values do not exist at all (no local, no parameter, no result), whatever their mode.

## Checks (Core invariant 7: Lower never decides elision)
* `+` : `r = add a b; trap overflow if r <u a`
* `-` : `trap overflow if a <u b; r = sub a b`
* `*` (w ≤ 64): `trap overflow if mulhi_u a b ≠ 0; r = mul a b`;
  (w = 128): `r = mul a b; if a ≠ 0 { trap overflow if udiv r a ≠ b }` (no `mulhiU w128`)
* `/ %`: `trap divByZero if b = 0`
* `<< >>`: `trap badShift if b ≥u w`
A trap is emitted as `ite c [trap r] []`.
-/

namespace Clever.Flow.Lower

open Clever.Core (Ty Width Value RecordEnv)

/-- Core width ↦ Flow width. -/
def wOf : Width → W
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64 | .w128 => .w128

/-- Flow width of a scalar non-`Unit` Core type (`Bool` ↦ `w1`). -/
def scalarW? : Ty → Option W
  | .bool => some .w1
  | .uint w => some (wOf w)
  | _ => none

/-- How a Core binding is stored. -/
inductive Binding where
  /-- Immutable scalar value (`none` for `Unit`). -/
  | val (op : Option Operand)
  /-- `var` scalar in a slot. -/
  | slot (id : LocalId) (w : W)
  deriving Inhabited

/-- Result of evaluating a `Core.Place`. -/
inductive Loc where
  | val (op : Option Operand)
  | slot (id : LocalId) (w : W)
  deriving Inhabited

structure Ctx where
  consts : Std.HashMap String Core.Const
  fname  : String := ""

structure St where
  locals   : Array Local := #[]
  code     : Array Inst := #[]
  labels   : Nat := 0
  vars     : Std.HashMap String Binding := {}

abbrev M := ReaderT Ctx (StateT St (Except String))

instance {α : Type} : Inhabited (M α) := ⟨throw "Lower: internal error"⟩

def fail {α : Type} (msg : String) : M α := do
  throw s!"Lower: in function `{(← read).fname}`: {msg}"

def fresh (ty : VTy) (name : String := "t") (mutable : Bool := false) : M LocalId := do
  let s ← get
  let id := s.locals.size
  set { s with locals := s.locals.push { id, name, ty, mutable } }
  pure id

def emit (i : Inst) : M Unit := modify fun s => { s with code := s.code.push i }

/-- Run `k` with an empty instruction buffer; return what it emitted. -/
def collect {α : Type} (k : M α) : M (α × List Inst) := do
  let saved := (← get).code
  modify fun s => { s with code := #[] }
  let r ← k
  let body := (← get).code
  modify fun s => { s with code := saved }
  pure (r, body.toList)

def newLabel (pfx : String) : M String := do
  let s ← get
  set { s with labels := s.labels + 1 }
  pure s!"{pfx}{s.labels}"

def bindVar (n : String) (b : Binding) : M Unit :=
  modify fun s => { s with vars := s.vars.insert n b }

def wOfTy (t : Ty) : M W :=
  match scalarW? t with
  | some w => pure w
  | none => fail s!"expected a scalar type, got {t}"

def need (o : Option Operand) : M Operand :=
  match o with
  | some o => pure o
  | none => fail "expected a value, got Unit"

/-- `dst := a op_w b` into a fresh temp (`bv 1` for comparisons). -/
def bin (op : BinOp) (w : W) (a b : Operand) (name : String := "t") : M Operand := do
  let d ← fresh (if op.isComparison then .bv .w1 else .bv w) name
  emit (.bin d op w a b)
  pure (.local d)

def trapIf (c : Operand) (r : TrapReason) : M Unit := emit (.ite c [.trap r] [])

def valueOperand : Value → Option Operand
  | .bool b => some (.imm .w1 (if b then 1 else 0))
  | .uint w n => some (.imm (wOf w) n)
  | _ => none

def constOperand (n : String) : M (Option Operand) := do
  match (← read).consts[n]? with
  | none => fail s!"unknown const {n}"
  | some c =>
    if c.ty.isUnit then pure none
    else match valueOperand c.value with
      | some o => pure (some o)
      | none => fail s!"const {n} is not a scalar"

/-- Dummy value for a point that was just made unreachable by a `trap`. -/
def dummy (t : Ty) : M (Option Operand) := do
  match scalarW? t with
  | some w => pure (some (.imm w 0))
  | none => if t.isUnit then pure none else fail s!"dummy of aggregate type {t}"

mutual

/-- Evaluate a scalar (or `Unit`) expression. -/
partial def scalar (e : Core.Expr) : M (Option Operand) := do
  match e with
  | .lit t n => pure (some (.imm (← wOfTy t) n))
  | .boolLit _ b => pure (some (.imm .w1 (if b then 1 else 0)))
  | .unit _ => pure none
  | .var _ n _ =>
    match (← get).vars[n]? with
    | some (.val o) => pure o
    | some (.slot id _) => pure (some (.local id))
    | none => fail s!"unbound variable {n}"
  | .const _ n => constOperand n
  | .unary t op a =>
    let v ← need (← scalar a)
    let w ← match op with
      | .bnot => wOfTy t
      | .not => pure .w1
    let d ← fresh (.bv w)
    emit (.not d w v)
    pure (some (.local d))
  | .binary _ _ op l r => binary op l r
  | .cast t k a =>
    let v ← need (← scalar a)
    let tw ← wOfTy t
    let fw ← wOfTy a.ty
    if fw == tw then pure (some v)
    else
      let d ← fresh (.bv tw)
      match k with
      | .zext | .boolToUInt => emit (.zext d fw tw v)
      | .trunc => emit (.trunc d fw tw v)
      pure (some (.local d))
  | .intrinsic t op args =>
    let vs ← (← scalars args).mapM need
    let tw ← wOfTy t
    match op, vs with
    | .mulHi, [a, b] =>
      if tw.bits > 64 then fail "mulHi at 128 bits is not supported"
      some <$> bin .mulhiU tw a b
    | .mulWide, [a, b] =>
      let aw ← wOfTy (args.headD default).ty
      let za ← fresh (.bv tw); emit (.zext za aw tw a)
      let zb ← fresh (.bv tw); emit (.zext zb aw tw b)
      some <$> bin .mul tw (.local za) (.local zb)
    | .rotl, [x, k] => some <$> bin .rotl tw x k
    | .rotr, [x, k] => some <$> bin .rotr tw x k
    | _, _ => fail s!"intrinsic {op.name}: wrong number of arguments"
  | .ite t c th el =>
    let cv ← need (← scalar c)
    if t.isUnit then
      let (_, tb) ← collect (do let _ ← scalar th)
      let (_, eb) ← collect (do let _ ← scalar el)
      emit (.ite cv tb eb)
      pure none
    else
      let w ← wOfTy t
      let s ← fresh (.bv w) "ite" true
      let (_, tb) ← collect (do emit (.mov s (← need (← scalar th))))
      let (_, eb) ← collect (do emit (.mov s (← need (← scalar el))))
      emit (.ite cv tb eb)
      pure (some (.local s))
  | .block _ ss r =>
    ss.forM stmt
    scalar r
  | .unreachable t =>
    emit (.trap .unreachable)
    dummy t
  | .record .. | .arrayLit .. | .arrayRepeat .. =>
    fail "aggregate expression in scalar position"
  | _ => fail "expression not implemented"

/-- Evaluate scalar expressions left to right, snapshotting slot reads that a later operand
could overwrite. -/
partial def scalars (es : List Core.Expr) : M (List (Option Operand)) := do
  match es with
  | [] => pure []
  | e :: rest =>
    let v ← scalar e
    pure (v :: (← scalars rest))

partial def binary (op : Core.BinOp) (l r : Core.Expr) : M (Option Operand) := do
  match op with
  | .and | .or =>
    let lv ← need (← scalar l)
    let s ← fresh (.bv .w1) (if op == .and then "and" else "or") true
    let (_, rb) ← collect (do emit (.mov s (← need (← scalar r))))
    if op == .and then emit (.ite lv rb [.mov s .false_])
    else emit (.ite lv [.mov s .true_] rb)
    pure (some (.local s))
  | _ =>
    let lv ← need (← scalar l)
    let rv ← need (← scalar r)
    let w ← wOfTy l.ty
    let res ← match op with
      | .addChecked =>
        let s ← bin .add w lv rv
        let c ← bin .ult w s lv "ovf"
        trapIf c .overflow
        pure s
      | .subChecked =>
        let c ← bin .ult w lv rv "ovf"
        trapIf c .overflow
        bin .sub w lv rv
      | .mulChecked =>
        if w == .w128 then
          let p ← bin .mul w lv rv
          let nz ← bin .ne w lv (.imm w 0)
          let (_, chk) ← collect do
            let q ← bin .udiv w p lv
            let c ← bin .ne w q rv "ovf"
            trapIf c .overflow
          emit (.ite nz chk [])
          pure p
        else
          let h ← bin .mulhiU w lv rv
          let c ← bin .ne w h (.imm w 0) "ovf"
          trapIf c .overflow
          bin .mul w lv rv
      | .addWrap => bin .add w lv rv
      | .subWrap => bin .sub w lv rv
      | .mulWrap => bin .mul w lv rv
      | .udivChecked | .uremChecked =>
        let c ← bin .eq w rv (.imm w 0) "dz"
        trapIf c .divByZero
        bin (if op == .udivChecked then .udiv else .urem) w lv rv
      | .udivNZ => bin .udiv w lv rv
      | .uremNZ => bin .urem w lv rv
      | .band => bin .and w lv rv
      | .bor => bin .or w lv rv
      | .bxor => bin .xor w lv rv
      | .shlChecked | .lshrChecked =>
        let c ← bin .uge w rv (.imm w w.bits) "bs"
        trapIf c .badShift
        bin (if op == .shlChecked then .shl else .lshr) w lv rv
      | .shlInRange => bin .shl w lv rv
      | .lshrInRange => bin .lshr w lv rv
      | .eq => bin .eq w lv rv
      | .ne => bin .ne w lv rv
      | .ult => bin .ult w lv rv
      | .ule => bin .ule w lv rv
      | .ugt => bin .ugt w lv rv
      | .uge => bin .uge w lv rv
      | .and | .or => fail "unreachable: short-circuit op"
    pure (some res)

/-- Evaluate for effects only. -/
partial def effect (e : Core.Expr) : M Unit := do
  let _ ← scalar e

/-- Evaluate a place: index expressions and bounds checks, root first. -/
partial def placeLoc (p : Core.Place) : M Loc := do
  match p with
  | .var _ n _ =>
    match (← get).vars[n]? with
    | some (.val o) => pure (.val o)
    | some (.slot id w) => pure (.slot id w)
    | none => fail s!"unbound variable {n}"
  | .const _ n => pure (.val (← constOperand n))
  | _ => fail "place not implemented"

partial def assign (p : Core.Place) (v : Core.Expr) : M Unit := do
  let loc ← placeLoc p
  if p.ty.isUnit then effect v
  else match loc with
    | .slot id _ => emit (.mov id (← need (← scalar v)))
    | .val _ => fail "assignment to an immutable binding"

partial def retE (v : Core.Expr) : M Unit := do
  if v.ty.isUnit then
    effect v
    emit (.ret [])
  else emit (.ret [← need (← scalar v)])

partial def stmt (s : Core.Stmt) : M Unit := do
  match s with
  | .let _ name ty mutable init =>
    if ty.isUnit then
      effect init
      bindVar name (.val none)
    else
      let v ← need (← scalar init)
      if mutable then
        let w ← wOfTy ty
        let sl ← fresh (.bv w) name true
        emit (.mov sl v)
        bindVar name (.slot sl w)
      else
        bindVar name (.val (some v))
  | .assign _ p v => assign p v
  | .forRange _ var w lo hi body =>
    let fw := wOf w
    let lv ← need (← scalar lo)
    let hv ← need (← scalar hi)
    let i ← fresh (.bv fw) var true
    emit (.mov i lv)
    let exit ← newLabel "for_end"
    let lp ← newLabel "for"
    let (_, b) ← collect do
      let c ← bin .uge fw (.local i) hv
      emit (.brIf c exit)
      bindVar var (.val (some (.local i)))
      body.forM stmt
      -- cannot wrap: i < hi ≤ 2^w - 1
      emit (.bin i .add fw (.local i) (.imm fw 1))
      emit (.br lp)
    emit (.block exit [.loop lp b])
  | .ret _ v => retE v
  | .expr _ e => effect e

end

/-! ## Functions, imports, data -/

/-- Flow parameter type of a Core parameter (`none` for `Unit`). -/
def paramVTy (p : Core.Param) : Option VTy :=
  if p.ty.isUnit then none
  else if p.mode == .own && p.ty.isScalar then (scalarW? p.ty).map VTy.bv
  else some .ptr

def resultVTys (t : Ty) : List VTy :=
  match scalarW? t with
  | some w => [.bv w]
  | none => []

def lowerFunc (ctx : Ctx) (f : Core.Func) (body : Core.Expr) : Except String Func := do
  let ctx := { ctx with fname := f.name }
  let act : M (List LocalId) := do
    let mut ps : Array LocalId := #[]
    for p in f.params do
      match paramVTy p with
      | none => bindVar p.name (.val none)
      | some .ptr =>
        fail s!"parameter `{p.name}`: aggregate and borrowed parameters are not implemented"
      | some ty =>
        let id ← fresh ty p.name
        bindVar p.name (.val (some (.local id)))
        ps := ps.push id
    retE body
    pure ps.toList
  let (ps, st) ← (act.run ctx).run {}
  pure {
    name := f.name
    params := ps
    results := resultVTys f.ret
    locals := st.locals.toList
    body := st.code.toList }

/-- Lower an elaborated, ownership-checked program to Flow.

Contract (see `Clever/Flow/IR.lean` for the IR rules):
* one Flow `Func` per Core `Func` with a body; `extern` functions become `Import`s;
  `export` functions get `export_ = some name`;
* `Bool` ↦ `bv 1`, `U<n>` ↦ `bv n`, `Unit` ↦ no value; arrays and records live in memory
  with the layout from `Core.Ty.sizeOf` / `alignOf` / `fieldOffset`, following the IR's
  calling convention (by-value aggregates as pointers to caller copies, `sret` results);
* every Core check becomes explicit Flow code: checked `+ - *` (overflow), `/ %` (divisor ≠ 0),
  `<< >>` (amount < width), and checked indexing (`index < length`) each emit the test and a
  `trap` with the matching `TrapReason`; the elided forms (`…Wrap`, `udivNZ`, `uremNZ`,
  `shlInRange`, `lshrInRange`, `checked = false`) emit no check. Lower never decides elision
  itself (Core invariant 7);
* checked `*` at U128 must not use `mulhiU w128` (ill-formed, see `IR.lean`);
* `Expr.unreachable` ↦ `trap .unreachable`;
* evaluation order exactly as in `Core.lean` (*Evaluation order*): places before the
  assigned value, each call argument (including its bounds checks) in its own position;
* `CallArg.ref (Place.const ..)` ↦ pointer into the const's data segment (`dataAddr` +
  `addr`); `CallArg.refTemp e` ↦ evaluate `e` into a fresh caller `alloca` (scalars are
  stored there too) and pass its address;
* `&&`/`||` short-circuit via `ite`; `for` loops become `block`+`loop`;
* `mulWide a b` ↦ `zext` both operands to `2w` then `mul` (or `mul` + `mulhiU` recombined);
* array/record `const`s become `DataSeg`s; scalar `const`s become immediates;
* names (functions, imports, data segments) are preserved; locals get fresh ids.

Laws are not lowered. Errors (only for unsupported constructs) are plain messages. -/
def lowerProgram (p : Core.Program) : Except String Module := do
  let ctx : Ctx := {
    consts := p.consts.foldl (fun m c => m.insert c.name c) {} }
  let mut fs : Array Func := #[]
  for f in p.funcs do
    match f.body with
    | some b => fs := fs.push (← lowerFunc ctx f b)
    | none => throw s!"Lower: function `{f.name}` has no body (extern functions are not implemented)"
  pure { funcs := fs.toList }

end Clever.Flow.Lower
