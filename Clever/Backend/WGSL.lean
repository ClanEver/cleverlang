import Clever.Flow.IR

/-!
# Clever.Backend.WGSL — Flow (legalized for `.wgsl`) → WGSL source

Owner: WGSL backend component (kernels come later; v0 may only support scalar u32 code).
-/

namespace Clever.Backend.WGSL

/-- Print a module legalized for `Target.wgsl` as WGSL source (`bv 32` ↦ `u32`,
`bv 1` ↦ `bool`). Traps have no WGSL equivalent; v0 reports an error for functions that can
trap unless a later design adds a trap flag buffer. -/
def emitWGSL (m : Flow.Module) : Except String String :=
  if m.target != some .wgsl then .error "WGSL backend: module not legalized for target wgsl"
  else .error "WGSL backend: not implemented"

end Clever.Backend.WGSL
