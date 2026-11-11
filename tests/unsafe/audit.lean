import Clever.Backend.LeanModel.Mem
/-! The theorems of SPEC-v3 §11.4 U2/U3 as built (§11.7); tests/unsafe/check.sh checks that
each depends only on `propext`, `Classical.choice` and `Quot.sound`. -/
open Clever.LeanModel.Mem
#print axioms rd64_wr64
#print axioms rd64_frame
#print axioms tok_full_iff
#print axioms push_self
#print axioms push_other
#print axioms push_inv
#print axioms share_abs
#print axioms share_inv
#print axioms drop_abs
#print axioms drop_inv
#print axioms len_refines
#print axioms get_refines
