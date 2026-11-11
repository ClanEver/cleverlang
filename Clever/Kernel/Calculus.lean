/-!
# Clever.Kernel.Calculus — the kernel interface (SPEC-v3 §9.2)

`clever prove` reaches a proof checker only through this interface. A `Calculus` is a
checker; a `LawfulCalculus` is one whose checking function is proved sound against its
declarative rules and whose rules are proved consistent, in Lean. Only a lawful calculus
gives the status `proven (clever kernel)` (§9.6).

Two instances exist:
* `Clever.Kernel.kernel` (`Clever/Kernel/Kernel.lean`): Clever's own kernel, lawful.
* `Clever.Kernel.leanRoute` (`Clever/Kernel/LeanRoute.lean`): the K0 instance, which *is*
  today's route (the Lean model, checked by Lean's kernel and audited by
  `tools/proof_audit.lean`). It is not lawful: its checking happens outside this process.
-/

namespace Clever.Kernel

/-- A checker's refusal. -/
structure KErr where
  msg : String
  deriving Repr, Inhabited

class Calculus where
  Term    : Type
  Ctx     : Type
  empty   : Ctx
  falseTy : Term
  /-- The context holds only allowed axioms (§9.4). -/
  Axioms  : Ctx → Prop
  /-- The declarative rules. -/
  Typing  : Ctx → Term → Term → Prop
  /-- The kernel (executable). -/
  infer   : Ctx → Term → Except KErr Term
  defEq   : Ctx → Term → Term → Bool

class LawfulCalculus extends Calculus where
  sound      : ∀ Γ t T, infer Γ t = .ok T → Typing Γ t T
  consistent : ∀ Γ, Axioms Γ → ¬ ∃ t, Typing Γ t falseTy

end Clever.Kernel
