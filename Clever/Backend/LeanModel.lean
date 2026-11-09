import Clever.Core.Core

/-!
# Clever.Backend.LeanModel — typed Core → Lean 4 model

Owner: Lean-model component. The emitted file must build with core Lean 4.34 only (no Mathlib).
-/

namespace Clever.Backend.LeanModel

/-- Emit a Lean 4 source file (namespace `moduleName`) modelling the program:

* `U<n>` ↦ `UInt<n>` (U128 ↦ `BitVec 128`), `Bool` ↦ `Bool`, arrays ↦ a fixed-length
  representation, records ↦ `structure`s;
* each function ↦ a `def` whose meaning matches `Flow/Interp.lean` bit for bit; computations
  that can trap return `Except TrapReason`-style results (checked ops, indexing, division);
  `&mut` parameters become extra returned values; elided ops (`…Wrap`, `udivNZ`,
  `shlInRange`, …) are modelled like their checked forms minus the (proved-impossible) trap;
  `Expr.unreachable ty` is dead code (any value, e.g. `default`); trap order follows Core's
  *Evaluation order* so the first trap reported matches the interpreter;
* each `law` ↦ a `theorem` stating `∀ params, claim`, proved with the law's `proof` text
  (`by <proof>`); laws without proof are handled per `PROOF_STATUS.md` policy.

Errors are plain messages for constructs the model does not support yet. -/
def emitLeanModel (_p : Core.Program) (_moduleName : String) : Except String String :=
  .error "LeanModel: not implemented"

end Clever.Backend.LeanModel
