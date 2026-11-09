import Clever.Flow.Optimize

/-!
Kernel-checked lemmas for two interval transfer rules used by Optimize.resultRange.
These do not constitute a correctness proof for the full optimizer, its control-flow
analysis, inliner or scalar replacement. Check with `lake env lean` on this file.
-/
namespace Clever.Flow.Optimize

def Contains (r : Range) (x : Nat) : Prop := r.lo ≤ x ∧ x ≤ r.hi

private theorem mask_lt_modulus (w : W) : w.mask < w.modulus := by
  cases w <;> decide

theorem add_interval_sound (w : W) (a b : Range) (x y : Nat)
    (hx : Contains a x) (hy : Contains b y) (h : a.hi + b.hi ≤ w.mask) :
    Contains (resultRange .add w a b) (Interp.binNat .add w x y) := by
  have hxy : x + y < w.modulus := by
    have hm := mask_lt_modulus w
    unfold Contains at hx hy
    omega
  simp only [resultRange, h, ↓reduceIte, Interp.binNat, Nat.mod_eq_of_lt hxy, Contains]
  unfold Contains at hx hy
  omega

theorem mul_interval_sound (w : W) (a b : Range) (x y : Nat)
    (hx : Contains a x) (hy : Contains b y) (h : a.hi * b.hi ≤ w.mask) :
    Contains (resultRange .mul w a b) (Interp.binNat .mul w x y) := by
  have lo := Nat.mul_le_mul hx.1 hy.1
  have hi := Nat.mul_le_mul hx.2 hy.2
  have hxy : x * y < w.modulus := Nat.lt_of_le_of_lt (Nat.le_trans hi h) (mask_lt_modulus w)
  simp only [resultRange, h, ↓reduceIte, Interp.binNat, Nat.mod_eq_of_lt hxy, Contains]
  exact ⟨lo, hi⟩

end Clever.Flow.Optimize
