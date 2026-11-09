import Std.Data.HashMap
import Clever.Flow.IR

/-!
# Clever.Flow.Legalize — per-target rewrites of Flow

Owner: legalization component. Each rewrite must preserve the interpreter semantics exactly
(and the backend preconditions documented in `Clever/Flow/IR.lean`).

## Targets
* `interp` — identity.
* `c` — identity (C has `unsigned __int128`); the module is checked for `mulhiU` at 128 bits.
* `wasm`, `wgsl` — not implemented yet.

Every rewrite is meant to be checked with `validate`, which encodes the typing rules of
`IR.lean`: exact forms for Lower's output (and C), relaxed forms for widened targets.
-/

namespace Clever.Flow.Legalize

/-! ## Validation (also used by the tests) -/

section Validate

structure VEnv where
  m      : Module
  t      : Option Target
  /-- Exact forms only (Lower output, C). -/
  exact  : Bool
  f      : Func
  tys    : Std.HashMap LocalId Local

abbrev VM := ReaderT VEnv (StateT (Std.HashMap LocalId Nat) (Except String))

def vfail {α : Type} (msg : String) : VM α := do
  throw s!"invalid Flow in `{(← read).f.name}`: {msg}"

def opTy (o : Operand) : VM VTy := do
  match o with
  | .imm w n =>
    if n < w.modulus then pure (.bv w) else vfail s!"immediate {n} does not fit {w}"
  | .local id =>
    match (← read).tys[id]? with
    | some l => pure l.ty
    | none => vfail s!"undeclared local {id}"

def expectTy (o : Operand) (t : VTy) (what : String) : VM Unit := do
  let t' ← opTy o
  unless t' == t do vfail s!"{what}: operand {repr o} has type {t'}, expected {t}"

def bvWidth (o : Operand) (what : String) : VM W := do
  match ← opTy o with
  | .bv w => pure w
  | .ptr => vfail s!"{what}: expected a bitvector, got ptr"

def dstTy (d : LocalId) : VM VTy := do
  let some l := (← read).tys[d]? | vfail s!"undeclared local {d}"
  if !l.mutable then
    modify fun m => m.insert d (m.getD d 0 + 1)
  pure l.ty

def checkCond (c : Operand) : VM Unit := do
  let w ← bvWidth c "condition"
  let e ← read
  if e.exact && w != .w1 then vfail s!"condition of width {w} in an exact-form module"
  match e.t with
  | some .wasm => unless w == .w32 do vfail s!"wasm condition of width {w}"
  | some .wgsl => unless w == .w1 do vfail s!"wgsl condition of width {w}"
  | _ => pure ()

def noNarrowOp (w : W) (what : String) : VM Unit := do
  if (← read).t == some .wasm && (w == .w1 || w == .w8 || w == .w16) then
    vfail s!"wasm: {what} at width {w}"

def checkAddr (a : Addr) : VM Unit := do
  expectTy a.base .ptr "address base"
  match a.index with
  | none => pure ()
  | some i =>
    let w ← bvWidth i "address index"
    if (← read).t == some .wasm && w != .w32 then vfail s!"wasm address index of width {w}"

partial def vInsts (labels : List String) (is : List Inst) : VM Unit :=
  is.forM fun i => vInst labels i
where
  vInst (labels : List String) (i : Inst) : VM Unit := do
    let e ← read
    match i with
    | .bin d op w a b =>
      unless op.validAt w do vfail s!"{op.mnemonic} at width {w}"
      expectTy a (.bv w) op.mnemonic
      expectTy b (.bv w) op.mnemonic
      let dt ← dstTy d
      if op.isComparison then
        match dt with
        | .bv dw =>
          if e.exact && dw != .w1 then vfail "comparison into a non-bv1 local"
          match e.t with
          | some .wasm => unless dw == .w32 || dw == .w64 do vfail s!"wasm comparison dst {dw}"
          | _ => pure ()
        | .ptr => vfail "comparison into a ptr"
      else
        unless dt == .bv w do vfail s!"{op.mnemonic}: dst type {dt}, expected {VTy.bv w}"
        noNarrowOp w op.mnemonic
    | .not d w a =>
      expectTy a (.bv w) "not"
      unless (← dstTy d) == .bv w do vfail "not: dst type"
      noNarrowOp w "not"
    | .zext d f t a | .trunc d f t a =>
      expectTy a (.bv f) "zext/trunc"
      unless (← dstTy d) == .bv t do vfail "zext/trunc: dst type"
      if (i matches .zext ..) && f.bits > t.bits then vfail "zext to a narrower width"
      if (i matches .trunc ..) && f.bits < t.bits then vfail "trunc to a wider width"
      noNarrowOp f "zext/trunc"
      noNarrowOp t "zext/trunc"
    | .select d ty c a b =>
      let _ ← bvWidth c "select condition"
      if e.t == some .wgsl || e.t == some .wasm then checkCond c
      else if e.exact then checkCond c
      expectTy a ty "select"
      expectTy b ty "select"
      unless (← dstTy d) == ty do vfail "select: dst type"
    | .mov d s =>
      let st ← opTy s
      unless (← dstTy d) == st do vfail s!"mov: dst/src types differ ({st})"
    | .alloca d _ al =>
      unless (← dstTy d) == .ptr do vfail "alloca: dst not ptr"
      if al == 0 then vfail "alloca: alignment 0"
    | .dataAddr d seg =>
      unless (← dstTy d) == .ptr do vfail "dataAddr: dst not ptr"
      if (e.m.findData? seg).isNone then vfail s!"unknown data segment {seg}"
    | .addr d a =>
      checkAddr a
      unless (← dstTy d) == .ptr do vfail "addr: dst not ptr"
    | .load d w a =>
      checkAddr a
      match ← dstTy d with
      | .bv dw =>
        if e.exact then unless dw == w do vfail "load: dst width differs (exact form)"
        if dw.bits < w.bits then vfail "load: dst narrower than the access"
        noNarrowOp dw "load dst"
      | .ptr => vfail "load into a ptr"
    | .store w a v =>
      checkAddr a
      let vw ← bvWidth v "store value"
      if e.exact then unless vw == w do vfail "store: value width differs (exact form)"
      if vw.bits < w.bits then vfail "store: value narrower than the access"
    | .memcpy a b _ => checkAddr a; checkAddr b
    | .memset a byte _ =>
      checkAddr a
      if byte ≥ 256 then vfail "memset: byte ≥ 256"
    | .call kind ds callee args =>
      let (ps, rs) ← match kind with
        | .direct =>
          match e.m.findFunc? callee with
          | some g => pure (g.paramTys, g.results)
          | none => vfail s!"call of unknown function {callee}"
        | .extern =>
          match e.m.findImport? callee with
          | some g => pure (g.params, g.results)
          | none => vfail s!"call of unknown import {callee}"
      unless ps.length == args.length do vfail s!"call of {callee}: argument count"
      for (a, p) in args.zip ps do expectTy a p s!"argument of {callee}"
      unless rs.length == ds.length do vfail s!"call of {callee}: result count"
      for (d, r) in ds.zip rs do
        unless (← dstTy d) == r do vfail s!"call of {callee}: result type"
    | .trap _ => pure ()
    | .block l body => vInsts (l :: labels) body
    | .loop l body => vInsts (l :: labels) body
    | .ite c t el =>
      checkCond c
      vInsts labels t
      vInsts labels el
    | .br l => unless labels.contains l do vfail s!"br to unknown label {l}"
    | .brIf c l =>
      checkCond c
      unless labels.contains l do vfail s!"br_if to unknown label {l}"
    | .ret vs =>
      unless vs.length == e.f.results.length do vfail "ret: value count"
      for (v, r) in vs.zip e.f.results do expectTy v r "ret"

def validateFunc (m : Module) (t : Option Target) (exact : Bool) (f : Func) :
    Except String Unit := do
  let mut tys : Std.HashMap LocalId Local := {}
  for l in f.locals do
    if tys.contains l.id then throw s!"invalid Flow in `{f.name}`: duplicate local {l.id}"
    if let some t := t then
      unless t.supports l.ty do
        throw s!"invalid Flow in `{f.name}`: local {l.id} of type {l.ty} not supported by {t}"
    tys := tys.insert l.id l
  for p in f.params do
    unless tys.contains p do throw s!"invalid Flow in `{f.name}`: undeclared parameter {p}"
  let env : VEnv := { m, t, exact, f, tys }
  let ((), writes) ← ((vInsts [] f.body).run env).run {}
  for (id, n) in writes.toList do
    if f.params.contains id then
      throw s!"invalid Flow in `{f.name}`: parameter {id} is written"
    if n > 1 then
      throw s!"invalid Flow in `{f.name}`: temp {id} is written by {n} instructions"

/-- Structural / type check of a module: declared locals, operand and result types (exact
forms if `t` is `none` or `c`, relaxed forms otherwise), call signatures, labels in scope,
single static writes of temps, `mulhiU` widths, and (for `some t`) `Target.supports` plus the
wasm/wgsl restrictions. Does not check dominance of temps. -/
def validate (t : Option Target) (m : Module) : Except String Unit := do
  let exact := t == none || t == some .c
  for f in m.funcs do validateFunc m t exact f
  if let some t := t then
    for i in m.imports do
      for ty in i.params ++ i.results do
        unless t.supports ty do throw s!"import {i.name}: type {ty} not supported by {t}"

end Validate

/-- `mulhiU` must not occur at 128 bits in any module. -/
partial def checkMulhi (m : Module) : Except String Unit := do
  for f in m.funcs do go f.name f.body
where
  go (fn : String) (is : List Inst) : Except String Unit :=
    is.forM fun i => match i with
      | .bin _ op w _ _ =>
        if op.validAt w then pure () else throw s!"Legalize: in `{fn}`: {op.mnemonic} at {w}"
      | .block _ b | .loop _ b => go fn b
      | .ite _ t e => do go fn t; go fn e
      | _ => pure ()

/-- Rewrite `m` so that it only uses what `t` supports (`Target.supports` plus the per-target
notes in `IR.lean`), and set `target := some t`.

* `.interp`: identity (apart from setting `target`).
* `.c`: identity in v0 (C has `unsigned __int128`; `mulhiU w128` never occurs).
* `.wasm`: widen `bv 1/8/16` to `bv 32` using the relaxed forms of `IR.lean` (*Typing
  rules*): comparisons into `bv 32`, `bv 32` conditions, narrow loads/stores with `bv 32`
  values; keep widened booleans 0/1; split `bv 128` values, params and results into
  `(lo, hi)` pairs of `bv 64` (params/results/imports included, lo first); expand 64-bit
  `mulhiU` and 128-bit ops (helper functions may be added to the module).
* `.wgsl`: split 64/128-bit values into 32-bit limbs; reject what WGSL cannot express.

Errors are plain messages naming the function and the unsupported construct. -/
def legalize (t : Target) (m : Module) : Except String Module :=
  match t with
  | .interp => .ok { m with target := some .interp }
  | .c => do
    checkMulhi m
    pure { m with target := some .c }
  | _ => .error s!"Legalize: not implemented for target {t}"

end Clever.Flow.Legalize
