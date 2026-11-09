import Clever.Flow.IR

/-!
# Clever.Flow.Legalize — per-target rewrites of Flow

Owner: legalization component. Each rewrite must preserve the interpreter semantics exactly
(and the backend preconditions documented in `Clever/Flow/IR.lean`).
-/

namespace Clever.Flow.Legalize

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
  | _ => .error s!"Legalize: not implemented for target {t}"

end Clever.Flow.Legalize
