import Clever.Flow.Interp

/-!
# Clever.Flow.Linear.Lemmas — the fact rules of SPEC-v2 §1.3 are true

One lemma per rule of the table in §1.3, stated about the interpreter's own arithmetic
(`Interp.binNat`, the normative semantics of `Inst.bin`) on operands below `2^w`. The fact
engine (`Linear/Query.lean`) produces exactly these facts; each refutation it uses is
checked by `Cert.check` (`CertProofs.check_sound`). Core Lean and `omega` only, no `sorry`.
-/

namespace Clever.Flow.Linear.Lemmas

open Clever.Flow (W BinOp)
open Clever.Flow.Interp (binNat)

variable (w : W)

/-- `add` is exact when the sum fits. -/
theorem add_exact (a b : Nat) (h : a + b < w.modulus) : binNat .add w a b = a + b := by
  simp [binNat, Nat.mod_eq_of_lt h]

/-- The checked-add guard: a sum that is `≥ a` did not wrap. -/
theorem add_exact_of_ge (a b : Nat) (ha : a < w.modulus) (hb : b < w.modulus)
    (h : a ≤ binNat .add w a b) : binNat .add w a b = a + b := by
  simp only [binNat] at *
  by_cases hs : a + b < w.modulus
  · exact Nat.mod_eq_of_lt hs
  · have h2 : (a + b) % w.modulus = a + b - w.modulus := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- `sub` is exact when `b ≤ a`. -/
theorem sub_exact (a b : Nat) (ha : a < w.modulus) (hb : b < w.modulus) (h : b ≤ a) :
    binNat .sub w a b = a - b := by
  simp only [binNat, Nat.mod_eq_of_lt hb]
  have : a + (w.modulus - b) = (a - b) + w.modulus := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `mul` is exact when the product fits (for a constant `k` this is the fact `d = k·a`). -/
theorem mul_exact (a b : Nat) (h : a * b < w.modulus) : binNat .mul w a b = a * b := by
  simp [binNat, Nat.mod_eq_of_lt h]

/-- `mulhiU` by a constant: `2^w·h ≤ a·k ≤ 2^w·h + 2^w − 1`, and the checked-mul guard
`h = 0` makes the product fit. -/
theorem mulhi_bounds (a k : Nat) (ha : a < w.modulus) (hk : k < w.modulus) :
    w.modulus * binNat .mulhiU w a k ≤ a * k ∧
      a * k ≤ w.modulus * binNat .mulhiU w a k + (w.modulus - 1) := by
  have hm : 0 < w.modulus := Nat.two_pow_pos _
  have hlt : a * k / w.modulus < w.modulus := by
    apply Nat.div_lt_of_lt_mul
    exact Nat.mul_lt_mul_of_lt_of_lt ha hk
  simp only [binNat, Nat.mod_eq_of_lt hlt]
  have h1 := Nat.div_add_mod (a * k) w.modulus
  have h2 := Nat.mod_lt (a * k) hm
  constructor <;> omega

/-- `shl` by a constant `k < w` is a multiplication by `2^k`. -/
theorem shl_exact (a k : Nat) (hk : k < w.bits) (h : a * 2 ^ k < w.modulus) :
    binNat .shl w a k = a * 2 ^ k := by
  simp only [binNat]
  rw [if_neg (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

/-- A constant `k` shifted by an amount `e` with `lo ≤ e ≤ hi < w` and `k·2^hi < 2^w`:
`k·2^lo ≤ d ≤ k·2^hi`. -/
theorem shl_bounds (k e lo hi : Nat) (hle : lo ≤ e) (heh : e ≤ hi) (hw : hi < w.bits)
    (hfit : k * 2 ^ hi < w.modulus) :
    k * 2 ^ lo ≤ binNat .shl w k e ∧ binNat .shl w k e ≤ k * 2 ^ hi := by
  have h1 : 2 ^ lo ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hle
  have h2 : 2 ^ e ≤ 2 ^ hi := Nat.pow_le_pow_right (by decide) heh
  have h3 : k * 2 ^ e ≤ k * 2 ^ hi := Nat.mul_le_mul_left k h2
  rw [shl_exact w k e (by omega) (by omega)]
  exact ⟨Nat.mul_le_mul_left k h1, h3⟩

/-- `lshr` by a constant `k < w`: `2^k·d ≤ a ≤ 2^k·d + 2^k − 1`. -/
theorem lshr_bounds (a k : Nat) (hk : k < w.bits) :
    2 ^ k * binNat .lshr w a k ≤ a ∧ a ≤ 2 ^ k * binNat .lshr w a k + (2 ^ k - 1) := by
  simp only [binNat]
  rw [if_neg (by omega), Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos _
  have h1 := Nat.div_add_mod a (2 ^ k)
  have h2 := Nat.mod_lt a hp
  constructor <;> omega

/-- `udiv` by a constant `k > 0`: `k·d ≤ a ≤ k·d + k − 1`. -/
theorem udiv_bounds (a k : Nat) (hk : 0 < k) :
    k * binNat .udiv w a k ≤ a ∧ a ≤ k * binNat .udiv w a k + (k - 1) := by
  simp only [binNat, if_neg (Nat.pos_iff_ne_zero.1 hk)]
  have h1 := Nat.div_add_mod a k
  have h2 := Nat.mod_lt a hk
  constructor <;> omega

/-- `urem` by a constant `k > 0`: `d ≤ k − 1` and `d ≤ a`. -/
theorem urem_bounds (a k : Nat) (hk : 0 < k) :
    binNat .urem w a k ≤ k - 1 ∧ binNat .urem w a k ≤ a := by
  simp only [binNat, if_neg (Nat.pos_iff_ne_zero.1 hk)]
  exact ⟨by have := Nat.mod_lt a hk; omega, Nat.mod_le a k⟩

/-- `and`: `d ≤ a` and `d ≤ b`. -/
theorem and_bounds (a b : Nat) : binNat .and w a b ≤ a ∧ binNat .and w a b ≤ b :=
  ⟨Nat.and_le_left, Nat.and_le_right⟩

/-- `or`: `d ≥ a` and `d ≥ b`. -/
theorem or_bounds (a b : Nat) : a ≤ binNat .or w a b ∧ b ≤ binNat .or w a b :=
  ⟨Nat.left_le_or, Nat.right_le_or⟩

/-- `addCarry` (`Prim/Scalar.lean`'s `eval`): `s + 2^w·co = a + b + ci`. -/
theorem addCarry_eq (m a b c : Nat) (ha : a < m) (hb : b < m) (hc : c ≤ 1) :
    (a + b + c) % m + m * (if a + b + c ≥ m then 1 else 0) = a + b + c := by
  by_cases h : a + b + c ≥ m
  · rw [if_pos h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]; omega

/-- `subBorrow`: `s − 2^w·bo = a − b − bi` (over the integers). -/
theorem subBorrow_eq (m a b c : Nat) (ha : a < m) (hb : b < m) (hc : c ≤ 1) :
    (((a + 2 * m - b - c) % m : Nat) : Int) - m * (if a < b + c then 1 else 0) =
      (a : Int) - b - c := by
  by_cases h : a < b + c
  · have e : (a + 2 * m - b - c) % m = a + m - b - c := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [if_pos h, e]; omega
  · have e : (a + 2 * m - b - c) % m = a - b - c := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [if_neg h, e]; omega

/-- Comparisons are their unsigned relations (the facts of a branch or a passed guard). -/
theorem ult_iff (a b : Nat) : binNat .ult w a b = 1 ↔ a < b := by
  simp [binNat]

theorem ule_iff (a b : Nat) : binNat .ule w a b = 1 ↔ a ≤ b := by
  simp [binNat]

theorem eq_iff (a b : Nat) : binNat .eq w a b = 1 ↔ a = b := by
  simp [binNat]

/-- `x ≠ 0` is `x ≥ 1` (the only linear `≠`, S19). -/
theorem ne_zero_iff (a : Nat) : binNat .ne w a 0 = 1 ↔ 1 ≤ a := by
  simp [binNat]; omega

end Clever.Flow.Linear.Lemmas
