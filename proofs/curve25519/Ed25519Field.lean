import Ed25519
import Fp25519

/-!
# Layer C: the 5×51-bit field arithmetic of `lib/crypto/ed25519.clvr` modulo p = 2^255 - 19

Against the model `clever lean lib/crypto/ed25519.clvr` emits (namespace `Ed25519`). A field element
is five 64-bit limbs with value `val5 a = a0 + 2^51 a1 + 2^102 a2 + 2^153 a3 + 2^204 a4`; `Lim k a`
says every limb is below 2^k. The `…Secret` variants used by the constant-time code are the same
functions (`feMulSecret_eq` etc., by `rfl`).
-/

namespace Ed25519
namespace E25519
open C25519Prime

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def P : Nat := 2 ^ 255 - 19

def val5 (a : Vector UInt64 5) : Nat :=
  a[0].toNat + 2^51 * a[1].toNat + 2^102 * a[2].toNat + 2^153 * a[3].toNat + 2^204 * a[4].toNat

/-- Every limb below 2^k. -/
def Lim (k : Nat) (a : Vector UInt64 5) : Prop :=
  a[0].toNat < 2^k ∧ a[1].toNat < 2^k ∧ a[2].toNat < 2^k ∧ a[3].toNat < 2^k ∧ a[4].toNat < 2^k

theorem Lim.mono {k l : Nat} {a : Vector UInt64 5} (h : Lim k a) (hkl : k ≤ l) : Lim l a := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hkl
  obtain ⟨h0, h1, h2, h3, h4⟩ := h; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## Bit-level facts about the model's operations -/

theorem mw_toNat (a b : UInt64) : (U64.mulWide a b).toNat = a.toNat * b.toNat := by
  simp only [U64.mulWide, BitVec.toNat_mul, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
  apply Nat.mod_eq_of_lt
  calc a.toNat * b.toNat < 2^64 * 2^64 := Nat.mul_lt_mul'' ha hb
    _ = 2^128 := by rfl

theorem bv_add_toNat (x y : BitVec 128) : (x + y).toNat = (x.toNat + y.toNat) % 2^128 :=
  BitVec.toNat_add x y

theorem bv_shr51 (x : BitVec 128) : (x >>> (51#128)).toNat = x.toNat / 2^51 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv_shl1 (x : BitVec 128) : (x <<< (1#128)).toNat = 2 * x.toNat % 2^128 := by
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem bv_lo64 (x : BitVec 128) : (UInt64.ofBitVec (x.setWidth 64)).toNat = x.toNat % 2^64 := by
  simp [BitVec.toNat_setWidth]

theorem and_mask51 (a : UInt64) : (a &&& MASK51).toNat = a.toNat % 2^51 := by
  rw [MASK51, UInt64.toNat_and]; simp only [UInt64.reduceToNat]
  rw [show (2251799813685247 : Nat) = 2^51 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem shr51 (a : UInt64) : (a >>> (51 : UInt64)).toNat = a.toNat / 2^51 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

macro "to_nat5" : tactic => `(tactic| simp only [mw_toNat, bv_add_toNat, bv_shr51, bv_shl1, bv_lo64,
  and_mask51, shr51, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub, UInt64.reduceToNat,
  idxU, Nat.reduceLT, dite_true, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
  List.getElem_cons_succ] at *)

/-! ## The carry chain -/

/-- `feCarryWide` on column sums `C_i` (C0..C3 < 2^115, C4 < 5·2^108): the result is congruent
to `Σ 2^(51 i) C_i` (exactly: plus `p · top`) and tight. -/
theorem feCarryWide_spec (c0 c1 c2 c3 c4 : BitVec 128) (h0 : c0.toNat < 2^115) (h1 : c1.toNat < 2^115)
    (h2 : c2.toNat < 2^115) (h3 : c3.toNat < 2^115) (h4 : c4.toNat < 5 * 2^108) :
    ∃ top, val5 (feCarryWide c0 c1 c2 c3 c4) + P * top =
        c0.toNat + 2^51 * c1.toNat + 2^102 * c2.toNat + 2^153 * c3.toNat + 2^204 * c4.toNat ∧
      Lim 52 (feCarryWide c0 c1 c2 c3 c4) := by
  simp only [feCarryWide, val5, Lim]
  to_nat5
  rw [Nat.mod_eq_of_lt (a := c1.toNat + c0.toNat / 2 ^ 51) (by omega)]
  generalize hd1 : c1.toNat + c0.toNat / 2 ^ 51 = d1
  rw [Nat.mod_eq_of_lt (a := c2.toNat + d1 / 2 ^ 51) (by omega)]
  generalize hd2 : c2.toNat + d1 / 2 ^ 51 = d2
  rw [Nat.mod_eq_of_lt (a := c3.toNat + d2 / 2 ^ 51) (by omega)]
  generalize hd3 : c3.toNat + d2 / 2 ^ 51 = d3
  rw [Nat.mod_eq_of_lt (a := c4.toNat + d3 / 2 ^ 51) (by omega)]
  generalize hd4 : c4.toNat + d3 / 2 ^ 51 = d4
  have ht : d4 / 2 ^ 51 < 5 * 2 ^ 57 + 2 ^ 15 := by omega
  rw [Nat.mod_eq_of_lt (a := d4 / 2 ^ 51) (b := 2 ^ 64) (by omega)]
  generalize htop : d4 / 2 ^ 51 = top at ht
  rw [Nat.mod_eq_of_lt (a := top * 19) (b := 2 ^ 64) (by omega)]
  simp only [Nat.mod_mod_of_dvd _ (show 2 ^ 51 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide))]
  rw [Nat.mod_eq_of_lt (a := c0.toNat % 2 ^ 51 + top * 19) (b := 2 ^ 64) (by omega)]
  generalize hr0 : c0.toNat % 2 ^ 51 + top * 19 = r0
  have hr0b : r0 < 2 ^ 51 + 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (a := d1 % 2 ^ 51 + r0 / 2 ^ 51) (b := 2 ^ 64) (by omega)]
  refine ⟨top, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold P; omega
  all_goals omega

theorem carry_goal {c0 c1 c2 c3 c4 : BitVec 128} {V : Nat} (h0 : c0.toNat < 2^115)
    (h1 : c1.toNat < 2^115) (h2 : c2.toNat < 2^115) (h3 : c3.toNat < 2^115) (h4 : c4.toNat < 5 * 2^108)
    (hV : (c0.toNat + 2^51 * c1.toNat + 2^102 * c2.toNat + 2^153 * c3.toNat + 2^204 * c4.toNat) % P = V % P) :
    val5 (feCarryWide c0 c1 c2 c3 c4) % P = V % P ∧ Lim 52 (feCarryWide c0 c1 c2 c3 c4) := by
  obtain ⟨top, e, hl⟩ := feCarryWide_spec c0 c1 c2 c3 c4 h0 h1 h2 h3 h4
  refine ⟨?_, hl⟩
  rw [← hV, ← e, Nat.add_mul_mod_self_left]

theorem sum5 (p1 p2 p3 p4 p5 : Nat) (hs : p1 + p2 + p3 + p4 + p5 < 2^128) :
    ((((p1 + p2) % 2^128 + p3) % 2^128 + p4) % 2^128 + p5) % 2^128 = p1 + p2 + p3 + p4 + p5 := by
  omega

theorem mul_le54 {x y : Nat} (hx : x < 2^54) (hy : y < 2^54) : x * y ≤ (2^54 - 1) * (2^54 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem mul_expand (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    (a0 + 2^51 * a1 + 2^102 * a2 + 2^153 * a3 + 2^204 * a4) *
      (b0 + 2^51 * b1 + 2^102 * b2 + 2^153 * b3 + 2^204 * b4) =
    (a0 * b0 + 19 * (a4 * b1) + 19 * (a3 * b2) + 19 * (a2 * b3) + 19 * (a1 * b4)) +
    2^51 * (a1 * b0 + a0 * b1 + 19 * (a4 * b2) + 19 * (a3 * b3) + 19 * (a2 * b4)) +
    2^102 * (a2 * b0 + a1 * b1 + a0 * b2 + 19 * (a4 * b3) + 19 * (a3 * b4)) +
    2^153 * (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3 + 19 * (a4 * b4)) +
    2^204 * (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4) +
    (2^255 - 19) * (a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4 + 2^51 * (a4 * b2 + a3 * b3 + a2 * b4) +
      2^102 * (a4 * b3 + a3 * b4) + 2^153 * (a4 * b4)) := by grind

/-- **feMul** (5×51): for limbs below 2^54, `feMul a b ≡ a * b (mod p)` with limbs below 2^52. -/
theorem feMul_spec (a b : Vector UInt64 5) (ha : Lim 54 a) (hb : Lim 54 b) :
    val5 (feMul a b) % P = (val5 a * val5 b) % P ∧ Lim 52 (feMul a b) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  simp only [feMul]
  have e19 : ∀ x : UInt64, x.toNat < 2^54 → (x * 19).toNat = 19 * x.toNat := by
    intro x hx; rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have m00 := mul_le54 a0 b0
  have m01 := mul_le54 a0 b1
  have m02 := mul_le54 a0 b2
  have m03 := mul_le54 a0 b3
  have m04 := mul_le54 a0 b4
  have m10 := mul_le54 a1 b0
  have m11 := mul_le54 a1 b1
  have m12 := mul_le54 a1 b2
  have m13 := mul_le54 a1 b3
  have m14 := mul_le54 a1 b4
  have m20 := mul_le54 a2 b0
  have m21 := mul_le54 a2 b1
  have m22 := mul_le54 a2 b2
  have m23 := mul_le54 a2 b3
  have m24 := mul_le54 a2 b4
  have m30 := mul_le54 a3 b0
  have m31 := mul_le54 a3 b1
  have m32 := mul_le54 a3 b2
  have m33 := mul_le54 a3 b3
  have m34 := mul_le54 a3 b4
  have m40 := mul_le54 a4 b0
  have m41 := mul_le54 a4 b1
  have m42 := mul_le54 a4 b2
  have m43 := mul_le54 a4 b3
  have m44 := mul_le54 a4 b4
  apply carry_goal
  all_goals simp only [mw_toNat, bv_add_toNat, idxU, Nat.reduceLT, dite_true, e19 _ b1, e19 _ b2,
    e19 _ b3, e19 _ b4]
  all_goals try simp only [Nat.mul_left_comm _ 19]
  all_goals simp (disch := omega) only [sum5]
  all_goals try omega
  unfold val5 P; rw [mul_expand]
  rw [Nat.add_mul_mod_self_left]

theorem sq3 (p1 p2 p3 : Nat) (hs : p1 + 2 * (p2 + p3) < 2^128) :
    (p1 + 2 * ((p2 + p3) % 2^128) % 2^128) % 2^128 = p1 + 2 * (p2 + p3) := by omega

theorem sq_expand (a0 a1 a2 a3 a4 : Nat) :
    (a0 + 2^51 * a1 + 2^102 * a2 + 2^153 * a3 + 2^204 * a4) *
      (a0 + 2^51 * a1 + 2^102 * a2 + 2^153 * a3 + 2^204 * a4) =
    (a0 * a0 + 2 * (19 * (a1 * a4) + 19 * (a2 * a3))) +
    2^51 * (19 * (a3 * a3) + 2 * (a0 * a1 + 19 * (a2 * a4))) +
    2^102 * (a1 * a1 + 2 * (a0 * a2 + 19 * (a4 * a3))) +
    2^153 * (19 * (a4 * a4) + 2 * (a0 * a3 + a1 * a2)) +
    2^204 * (a2 * a2 + 2 * (a0 * a4 + a1 * a3)) +
    (2^255 - 19) * (2 * (a1 * a4 + a2 * a3) + 2^51 * (2 * (a2 * a4) + a3 * a3) +
      2^102 * (2 * (a3 * a4)) + 2^153 * (a4 * a4)) := by grind

/-- **feSq** (5×51): for limbs below 2^54, `feSq a ≡ a² (mod p)` with limbs below 2^52. -/
theorem feSq_spec (a : Vector UInt64 5) (ha : Lim 54 a) :
    val5 (feSq a) % P = (val5 a * val5 a) % P ∧ Lim 52 (feSq a) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  simp only [feSq]
  have e19 : ∀ x : UInt64, x.toNat < 2^54 → (x * 19).toNat = 19 * x.toNat := by
    intro x hx; rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have m00 := mul_le54 a0 a0
  have m01 := mul_le54 a0 a1
  have m02 := mul_le54 a0 a2
  have m03 := mul_le54 a0 a3
  have m04 := mul_le54 a0 a4
  have m11 := mul_le54 a1 a1
  have m12 := mul_le54 a1 a2
  have m13 := mul_le54 a1 a3
  have m14 := mul_le54 a1 a4
  have m22 := mul_le54 a2 a2
  have m23 := mul_le54 a2 a3
  have m24 := mul_le54 a2 a4
  have m33 := mul_le54 a3 a3
  have m34 := mul_le54 a3 a4
  have m44 := mul_le54 a4 a4
  have m43 := mul_le54 a4 a3
  apply carry_goal
  all_goals simp only [mw_toNat, bv_add_toNat, bv_shl1, idxU, Nat.reduceLT, dite_true, e19 _ a3, e19 _ a4]
  all_goals try simp only [Nat.mul_left_comm _ 19]
  all_goals simp (disch := omega) only [sq3]
  all_goals try omega
  unfold val5 P; rw [sq_expand]
  rw [Nat.add_mul_mod_self_left]

/-- **feAdd** (5×51): limbwise, exact. -/
theorem feAdd_spec (k : Nat) (hk : k ≤ 63) (a b : Vector UInt64 5) (ha : Lim k a) (hb : Lim k b) :
    val5 (feAdd a b) = val5 a + val5 b ∧ Lim (k + 1) (feAdd a b) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  have h2 : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  simp only [feAdd, val5, Lim]
  to_nat5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **feWeak** (5×51): one carry pass, congruent, limbs below 2^52, for any limbs. -/
theorem feWeak_spec (a : Vector UInt64 5) :
    val5 (feWeak a) % P = val5 a % P ∧ Lim 52 (feWeak a) := by
  have := (idxU a 0).toNat_lt; have := (idxU a 1).toNat_lt; have := (idxU a 2).toNat_lt
  have := (idxU a 3).toNat_lt; have := (idxU a 4).toNat_lt
  simp only [feWeak, val5, Lim]
  to_nat5
  have e : a[4].toNat / 2 ^ 51 * 19 % 2 ^ 64 = 19 * (a[4].toNat / 2 ^ 51) := by omega
  rw [e]
  have hh : a[4].toNat / 2 ^ 51 < 2 ^ 13 := by omega
  have hh0 : a[0].toNat / 2 ^ 51 < 2 ^ 13 := by omega
  have hh1 : a[1].toNat / 2 ^ 51 < 2 ^ 13 := by omega
  have hh2 : a[2].toNat / 2 ^ 51 < 2 ^ 13 := by omega
  have hh3 : a[3].toNat / 2 ^ 51 < 2 ^ 13 := by omega
  have hr : (a[0].toNat % 2 ^ 51 + 19 * (a[4].toNat / 2 ^ 51)) % 2 ^ 64 =
      a[0].toNat % 2 ^ 51 + 19 * (a[4].toNat / 2 ^ 51) := Nat.mod_eq_of_lt (by omega)
  rw [hr]
  simp (disch := omega) only [Nat.mod_eq_of_lt (b := 2 ^ 64)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (a[0].toNat % 2 ^ 51 + 19 * (a[4].toNat / 2 ^ 51)) +
        2 ^ 51 * (a[1].toNat % 2 ^ 51 + a[0].toNat / 2 ^ 51) +
        2 ^ 102 * (a[2].toNat % 2 ^ 51 + a[1].toNat / 2 ^ 51) +
        2 ^ 153 * (a[3].toNat % 2 ^ 51 + a[2].toNat / 2 ^ 51) +
        2 ^ 204 * (a[4].toNat % 2 ^ 51 + a[3].toNat / 2 ^ 51) + P * (a[4].toNat / 2 ^ 51) =
        a[0].toNat + 2 ^ 51 * a[1].toNat + 2 ^ 102 * a[2].toNat + 2 ^ 153 * a[3].toNat +
          2 ^ 204 * a[4].toNat := by unfold P; omega
    rw [← this, Nat.add_mul_mod_self_left]
  all_goals omega

theorem weak_goal {v : Vector UInt64 5} {A B : Nat} (hv : val5 v + B = A + 16 * P) :
    (val5 (feWeak v) + B) % P = A % P ∧ Lim 52 (feWeak v) := by
  obtain ⟨h1, h2⟩ := feWeak_spec v
  refine ⟨?_, h2⟩
  rw [Nat.add_mod, h1, ← Nat.add_mod, hv, Nat.add_mul_mod_self_right]

/-- **feSub** (5×51): `a + 16 p - b` then one carry pass. For limbs of a below 2^63 and of b below
2^54: `feSub a b + b ≡ a (mod p)`, limbs below 2^52. (The source comment allows b below 2^55;
limb 0 of 16 p is 2^55 - 304, so b's limb 0 must stay below that — every caller passes b below
2^52.) -/
theorem feSub_spec (a b : Vector UInt64 5) (ha : Lim 63 a) (hb : Lim 54 b) :
    (val5 (feSub a b) + val5 b) % P = val5 a % P ∧ Lim 52 (feSub a b) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  simp only [feSub]
  apply weak_goal
  simp only [val5, P]
  to_nat5
  omega

/-! ## The `Secret` variants are the same functions -/

theorem feMulSecret_eq (a b : Vector UInt64 5) : feMulSecret a b = feMul a b := rfl
theorem feSqSecret_eq (a : Vector UInt64 5) : feSqSecret a = feSq a := rfl
theorem feAddSecret_eq (a b : Vector UInt64 5) : feAddSecret a b = feAdd a b := rfl
theorem feWeakSecret_eq (a : Vector UInt64 5) : feWeakSecret a = feWeak a := rfl
theorem feSubSecret_eq (a b : Vector UInt64 5) : feSubSecret a b = feSub a b := rfl
theorem feSqNSecret_eq (a : Vector UInt64 5) (n : UInt32) : feSqNSecret a n = feSqN a n := rfl
theorem feInvertSecret_eq (z : Vector UInt64 5) : feInvertSecret z = feInvert z := by
  unfold feInvertSecret feInvert; simp only [feMulSecret_eq, feSqSecret_eq, feSqNSecret_eq]

theorem ctsel5 (c : Bool) (x y : UInt64) : ctSelect64 (ctBool c) x y = if c then x else y := by
  cases c <;> simp [ctSelect64, ctBool]
  rw [UInt64.xor_comm x y, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

/-- **feSelectSecret**: the constant-time choice is `if c then a else b`. -/
theorem feSelectSecret_spec (c : Bool) (a b : Vector UInt64 5) :
    feSelectSecret c a b = if c then a else b := by
  cases c <;> simp only [feSelectSecret, ctsel5, idxU, Nat.reduceLT, dite_true, Bool.false_eq_true,
    ite_false, ite_true] <;> ext i hi <;>
    (match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl)

/-! ## As field elements -/

def fe5 (a : Vector UInt64 5) : F := F.ofNat (val5 a)

theorem F.ofNat_add' (x y : Nat) : F.ofNat (x + y) = F.ofNat x + F.ofNat y :=
  F.ext (by rw [F.val_add, F.val_ofNat, F.val_ofNat, F.val_ofNat, Nat.add_mod])

theorem F.ofNat_mul' (x y : Nat) : F.ofNat (x * y) = F.ofNat x * F.ofNat y :=
  F.ext (by rw [F.val_mul, F.val_ofNat, F.val_ofNat, F.val_ofNat, Nat.mul_mod])

theorem F.ofNat_mod' (x : Nat) : F.ofNat (x % P) = F.ofNat x :=
  F.ext (by rw [F.val_ofNat, F.val_ofNat]; exact Nat.mod_mod x pp)

theorem fe5_of_mod {a : Vector UInt64 5} {x : Nat} (h : val5 a % P = x % P) : fe5 a = F.ofNat x := by
  rw [fe5, ← F.ofNat_mod', h, F.ofNat_mod']

theorem fe5_feMul {a b : Vector UInt64 5} (ha : Lim 54 a) (hb : Lim 54 b) :
    fe5 (feMul a b) = fe5 a * fe5 b := by
  rw [fe5_of_mod (feMul_spec a b ha hb).1, F.ofNat_mul']; rfl

theorem fe5_feSq {a : Vector UInt64 5} (ha : Lim 54 a) : fe5 (feSq a) = fe5 a * fe5 a := by
  rw [fe5_of_mod (feSq_spec a ha).1, F.ofNat_mul']; rfl

theorem fe5_feAdd {k : Nat} (hk : k ≤ 63) {a b : Vector UInt64 5} (ha : Lim k a) (hb : Lim k b) :
    fe5 (feAdd a b) = fe5 a + fe5 b := by
  rw [fe5, (feAdd_spec k hk a b ha hb).1, F.ofNat_add']; rfl

theorem fe5_feSub {a b : Vector UInt64 5} (ha : Lim 63 a) (hb : Lim 54 b) :
    fe5 (feSub a b) = fe5 a - fe5 b := by
  have h := (feSub_spec a b ha hb).1
  have : fe5 (feSub a b) + fe5 b = fe5 a := by
    rw [fe5, fe5, ← F.ofNat_add', ← F.ofNat_mod', h, F.ofNat_mod']; rfl
  rw [← this]; grind

/-! ## Repeated squaring and the inversion -/

theorem forIn_r32_id {β : Type} (r : Range32) (b : β) (f : UInt32 → β → Id (ForInStep β)) :
    forIn r b f = Range32.forIn r b f := rfl

theorem feSqN_eq (a : Vector UInt64 5) (n : UInt32) :
    feSqN a n = foldNat 1 (n.toNat - 1) (feSq a) (fun _ r => feSq r) := by
  simp only [feSqN, Id.run, forIn_r32_id, Range32.forIn_eq, UInt32.reduceToNat]
  rw [show (fun (i : Nat) (r : Vector UInt64 5) => (pure (ForInStep.yield (feSq r)) : Id _)) =
    (fun i r => pure (ForInStep.yield ((fun _ r => feSq r) i r))) from rfl, loopNat_yield]
  rfl

theorem F_pow_two (a : F) : a ^ 2 = a * a := by
  rw [show 2 = 1 + 1 from rfl, F.pow_add, F.pow_one]

theorem fold_sq (i : Nat) : ∀ m (r : Vector UInt64 5), Lim 52 r →
    fe5 (foldNat i m r (fun _ r => feSq r)) = fe5 r ^ (2 ^ m) ∧ Lim 52 (foldNat i m r (fun _ r => feSq r))
  | 0, r, h => ⟨by rw [foldNat_zero, Nat.pow_zero, F.pow_one], h⟩
  | m + 1, r, h => by
    rw [foldNat_succ]
    have h1 := fe5_feSq (h.mono (by decide))
    have h2 := (feSq_spec r (h.mono (by decide))).2
    obtain ⟨e, l⟩ := fold_sq (i + 1) m (feSq r) h2
    refine ⟨?_, l⟩
    rw [e, h1, Nat.pow_succ, Nat.mul_comm, F.pow_mul, ← F_pow_two]

theorem fe5_feSqN {a : Vector UInt64 5} (ha : Lim 52 a) (n : UInt32) (hn : 1 ≤ n.toNat) :
    fe5 (feSqN a n) = fe5 a ^ (2 ^ n.toNat) ∧ Lim 52 (feSqN a n) := by
  rw [feSqN_eq]
  obtain ⟨e, l⟩ := fold_sq 1 (n.toNat - 1) (feSq a) (feSq_spec a (ha.mono (by decide))).2
  refine ⟨?_, l⟩
  rw [e, fe5_feSq (ha.mono (by decide)), ← F_pow_two, ← F.pow_mul]
  congr 1
  rw [← Nat.pow_succ']; congr 1; omega

theorem pw_mul {x : F} {a b c : Nat} (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← F.pow_add, h]

theorem pw_pow {x : F} {a b c : Nat} (h : a * b = c) : (x ^ a) ^ b = x ^ c := by
  rw [← F.pow_mul, h]

/-- **feInvert** (5×51): the addition chain computes `z^(p-2)` (254 squarings, 11 multiplies),
for limbs below 2^54; with Fermat this is `1/z` (`fe5_feInvert_mul`). -/
theorem feInvert_spec (z : Vector UInt64 5) (hz : Lim 54 z) :
    fe5 (feInvert z) = fe5 z ^ (pp - 2) ∧ Lim 52 (feInvert z) := by
  generalize hx : fe5 z = x
  simp only [feInvert]
  have m : ∀ {a b : Vector UInt64 5}, Lim 52 a → Lim 52 b →
      fe5 (feMul a b) = fe5 a * fe5 b ∧ Lim 52 (feMul a b) := fun ha hb =>
    ⟨fe5_feMul (ha.mono (by decide)) (hb.mono (by decide)),
      (feMul_spec _ _ (ha.mono (by decide)) (hb.mono (by decide))).2⟩
  -- z2 = z^2
  have h2 : fe5 (feSq z) = x ^ 2 ∧ Lim 52 (feSq z) :=
    ⟨by rw [fe5_feSq hz, hx, F_pow_two], (feSq_spec z hz).2⟩
  generalize feSq z = z2 at h2 ⊢
  have h8 := fe5_feSqN h2.2 2 (by decide)
  rw [h2.1, pw_pow (show 2 * 2 ^ (2 : UInt32).toNat = 8 by decide)] at h8
  generalize feSqN z2 2 = t8 at h8 ⊢
  -- z9 = z * z^8 (z itself has limbs below 2^54)
  have h9 : fe5 (feMul z t8) = x ^ 9 ∧ Lim 52 (feMul z t8) :=
    ⟨by rw [fe5_feMul hz (h8.2.mono (by decide)), hx, h8.1, F.pow_succ x 8]; grind,
      (feMul_spec _ _ hz (h8.2.mono (by decide))).2⟩
  generalize feMul z t8 = z9 at h9 ⊢
  have h11 := m h2.2 h9.2
  rw [h2.1, h9.1, pw_mul rfl] at h11
  generalize feMul z2 z9 = z11 at h11 ⊢
  have h22 : fe5 (feSq z11) = x ^ 22 ∧ Lim 52 (feSq z11) :=
    ⟨by rw [fe5_feSq (h11.2.mono (by decide)), h11.1, pw_mul rfl], (feSq_spec _ (h11.2.mono (by decide))).2⟩
  generalize feSq z11 = z22 at h22 ⊢
  have h31 := m h9.2 h22.2
  rw [h9.1, h22.1, pw_mul rfl] at h31
  generalize feMul z9 z22 = e5 at h31 ⊢
  -- e10 = e5^(2^5) * e5
  have s5 := fe5_feSqN h31.2 5 (by decide)
  rw [h31.1, pw_pow rfl] at s5
  generalize feSqN e5 5 = s5v at s5 ⊢
  have h10 := m s5.2 h31.2
  rw [s5.1, h31.1, pw_mul rfl] at h10
  generalize feMul s5v e5 = e10 at h10 ⊢
  have s10 := fe5_feSqN h10.2 10 (by decide)
  rw [h10.1, pw_pow rfl] at s10
  generalize feSqN e10 10 = s10v at s10 ⊢
  have h20 := m s10.2 h10.2
  rw [s10.1, h10.1, pw_mul rfl] at h20
  generalize feMul s10v e10 = e20 at h20 ⊢
  have s20 := fe5_feSqN h20.2 20 (by decide)
  rw [h20.1, pw_pow rfl] at s20
  generalize feSqN e20 20 = s20v at s20 ⊢
  have h40 := m s20.2 h20.2
  rw [s20.1, h20.1, pw_mul rfl] at h40
  generalize feMul s20v e20 = e40 at h40 ⊢
  have s40 := fe5_feSqN h40.2 10 (by decide)
  rw [h40.1, pw_pow rfl] at s40
  generalize feSqN e40 10 = s40v at s40 ⊢
  have h50 := m s40.2 h10.2
  rw [s40.1, h10.1, pw_mul rfl] at h50
  generalize feMul s40v e10 = e50 at h50 ⊢
  have s50 := fe5_feSqN h50.2 50 (by decide)
  rw [h50.1, pw_pow rfl] at s50
  generalize feSqN e50 50 = s50v at s50 ⊢
  have h100 := m s50.2 h50.2
  rw [s50.1, h50.1, pw_mul rfl] at h100
  generalize feMul s50v e50 = e100 at h100 ⊢
  have s100 := fe5_feSqN h100.2 100 (by decide)
  rw [h100.1, pw_pow rfl] at s100
  generalize feSqN e100 100 = s100v at s100 ⊢
  have h200 := m s100.2 h100.2
  rw [s100.1, h100.1, pw_mul rfl] at h200
  generalize feMul s100v e100 = e200 at h200 ⊢
  have s200 := fe5_feSqN h200.2 50 (by decide)
  rw [h200.1, pw_pow rfl] at s200
  generalize feSqN e200 50 = s200v at s200 ⊢
  have h250 := m s200.2 h50.2
  rw [s200.1, h50.1, pw_mul rfl] at h250
  generalize feMul s200v e50 = e250 at h250 ⊢
  have s250 := fe5_feSqN h250.2 5 (by decide)
  rw [h250.1, pw_pow rfl] at s250
  generalize feSqN e250 5 = s250v at s250 ⊢
  have hf := m s250.2 h11.2
  rw [s250.1, h11.1, pw_mul rfl] at hf
  refine ⟨?_, hf.2⟩
  rw [hf.1]; congr 1

end E25519
end Ed25519
