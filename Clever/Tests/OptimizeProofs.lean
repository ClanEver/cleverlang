import Clever.Flow.Optimize

/-!
Kernel-checked lemmas for interval transfer rules used by Optimize.resultRange
(add, mul, sub, and, urem, ult).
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

theorem sub_interval_sound (w : W) (a b : Range) (x y : Nat)
    (hx : Contains a x) (hy : Contains b y) (hxw : x < w.modulus) (h : b.hi ≤ a.lo) :
    Contains (resultRange .sub w a b) (Interp.binNat .sub w x y) := by
  unfold Contains at hx hy
  have hyx : y ≤ x := by omega
  have hym : y < w.modulus := by omega
  have hv : (x + (w.modulus - y % w.modulus)) % w.modulus = x - y := by
    rw [Nat.mod_eq_of_lt hym]
    have : x + (w.modulus - y) = (x - y) + w.modulus := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [resultRange, h, ↓reduceIte, Interp.binNat, hv, Contains]
  omega

theorem and_interval_sound (w : W) (a b : Range) (x y : Nat)
    (hx : Contains a x) (hy : Contains b y) :
    Contains (resultRange .and w a b) (Interp.binNat .and w x y) := by
  unfold Contains at hx hy
  simp only [resultRange, Interp.binNat, Contains]
  refine ⟨Nat.zero_le _, ?_⟩
  have h1 : x &&& y ≤ x := Nat.and_le_left
  have h2 : x &&& y ≤ y := Nat.and_le_right
  omega

theorem urem_interval_sound (w : W) (a b : Range) (x y : Nat)
    (hx : Contains a x) (hy : Contains b y) (h : b.lo > 0) :
    Contains (resultRange .urem w a b) (Interp.binNat .urem w x y) := by
  unfold Contains at hx hy
  have hy0 : y ≠ 0 := by omega
  simp only [resultRange, h, ↓reduceIte, Interp.binNat, hy0, Contains]
  have h1 : x % y < y := Nat.mod_lt _ (by omega)
  have h2 : x % y ≤ x := Nat.mod_le _ _
  omega

theorem ult_interval_sound (w : W) (a b : Range) (x y : Nat)
    (hx : Contains a x) (hy : Contains b y) :
    Contains (resultRange .ult w a b) (Interp.binNat .ult w x y) := by
  unfold Contains at hx hy
  simp only [resultRange, Interp.binNat, Contains, exact]
  by_cases h1 : a.hi < b.lo
  · have hlt : x < y := by omega
    simp [h1, hlt]
  · by_cases h2 : a.lo ≥ b.hi
    · have hge : ¬x < y := by omega
      simp [h1, h2, hge]
    · rcases Nat.lt_or_ge x y with h | h
      · simp [h1, h2, h]
      · simp [h1, h2, Nat.not_lt.mpr h]

end Clever.Flow.Optimize
