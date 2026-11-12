import Clever.Kernel.Kernel
import Clever.Kernel.LeanRoute

/-! The axioms of the Clever kernel's metatheory (SPEC-v3 §9.2, §9.6): soundness of `infer`,
of the `bv` rule, of every rule of `inferP` and of `checkLaw`/`checkLaws` (what `clever
prove` runs), the substitution lemmas behind them, and consistency. Run by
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
#print axioms Clever.Kernel.inferP_sound
#print axioms Clever.Kernel.checkLaws_sound
#print axioms Clever.Kernel.den_replace
#print axioms Clever.Kernel.den_replace_congr
#print axioms Clever.Kernel.den_congr_reads
#print axioms Clever.Kernel.den_closed
#print axioms Clever.Kernel.den_upd_same
