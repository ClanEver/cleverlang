import Clever.Kernel.Kernel
import Clever.Kernel.LeanRoute

/-! The axioms of the Clever kernel's metatheory (SPEC-v3 §9.2, §9.6): soundness of `infer`,
of the `bv` rule and of `checkLaw` (what `clever prove` runs), and consistency. Run by
tests/kernel/run.sh, which accepts only `propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms Clever.Kernel.infer_sound
#print axioms Clever.Kernel.checkBV_sound
#print axioms Clever.Kernel.checkLaw_sound
#print axioms Clever.Kernel.consistent_kernel
#print axioms Clever.Kernel.derives_valid
#print axioms Clever.Kernel.kernel
#print axioms Clever.Kernel.tr_correct
#print axioms Clever.Kernel.okT_correct
#print axioms Clever.Kernel.norm_val_ok
#print axioms Clever.Kernel.den_eq
