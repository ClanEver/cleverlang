import Clever.Flow.IR

/-!
# Clever.Backend.WGSL — dormant

WGSL is specified but not built in v3 (SPEC-v3 §5.8): `clever wgsl` fails with
`WGSL is not built in v3 (SPEC-v3 §5.8)`. A later WGSL printer starts from a module
legalized for `Target.w32` (32-bit limbs, SPEC-v3 §11.1), which the JS printer
(`Clever/Backend/Js.lean`) already uses.
-/

namespace Clever.Backend.WGSL

/-- Always fails: WGSL is not built in v3 (SPEC-v3 §5.8). -/
def emitWGSL (_m : Flow.Module) : Except String String :=
  .error "WGSL is not built in v3 (SPEC-v3 §5.8)"

end Clever.Backend.WGSL
