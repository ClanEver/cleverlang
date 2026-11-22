import Clever.Flow.LegalizeSoundCore

/-!
# Clever.Flow.LegalizeSoundRot — the rotates of the limb legalization

* `rotOK`: the narrow rotates (`rotSingle` on a `bv 1/8/16` value widened to 32 bits)
  compute the rotation at the narrow width (`RotOK`, for every configuration);
* `pbok_rotl`, `pbok_rotr`: the pair rotate `pairRotl` computes the rotation of the split
  width (`PairBinOK`). `pairRotl` reduces the amount to `k' = k mod 2L` (the amount's low limb
  suffices: `2L` divides `2^L`), swaps the halves when `k' ≥ L`, then rotates the pair by
  `m = k' mod L` (no shift when `m = 0`); `rotr` is `rotl` by `0 - k`.

The arithmetic is done on `Nat` with `testBit` (`rot2`: a rotation of a `2L`-bit value).
-/

namespace Clever.Flow.LegalizeSound

open Clever.Flow Clever.Flow.Legalize Clever.Flow.CallSem
open Clever.Flow.FlowSem (State Out opnd Res truncNat TyVal OpTy)
open Clever.Flow.Interp (binNat)
open Clever.Flow.Legalize.Proofs (Narrow)

/-! ## Rotations as numbers -/

theorem tb_ge {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

theorem join_or {L x0 : Nat} (h0 : x0 < 2 ^ L) (x1 : Nat) :
    x1 * 2 ^ L + x0 = x1 <<< L ||| x0 := by
  rw [← Nat.shiftLeft_eq]; exact Nat.shiftLeft_add_eq_or_of_lt h0 x1

theorem testBit_join {L x0 : Nat} (h0 : x0 < 2 ^ L) (x1 i : Nat) :
    (x1 * 2 ^ L + x0).testBit i = if i < L then x0.testBit i else x1.testBit (i - L) := by
  rw [join_or h0, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < L
  · simp [h, show ¬ (i ≥ L) by omega]
  · simp [h, show i ≥ L by omega, tb_ge h0 (show L ≤ i by omega)]

theorem join_lt {L x0 x1 : Nat} (h0 : x0 < 2 ^ L) (h1 : x1 < 2 ^ L) :
    x1 * 2 ^ L + x0 < 2 ^ (2 * L) := by
  rw [show 2 * L = L + L by omega, Nat.pow_add]
  have := Nat.mul_le_mul_right (2 ^ L) (show x1 + 1 ≤ 2 ^ L by omega)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem join_mod {L x0 : Nat} (h0 : x0 < 2 ^ L) (x1 : Nat) : (x1 * 2 ^ L + x0) % 2 ^ L = x0 := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]

theorem join_div {L x0 : Nat} (h0 : x0 < 2 ^ L) (x1 : Nat) : (x1 * 2 ^ L + x0) / 2 ^ L = x1 := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt h0,
    Nat.zero_add]

/-- The rotation of the `2L`-bit value `V` left by `s ≤ 2L` (`Interp.binNat .rotl` at a width
of `2L` bits, for `s` already reduced). -/
def rot2 (L V s : Nat) : Nat := ((V <<< s) ||| (V >>> (2 * L - s))) % 2 ^ (2 * L)

theorem testBit_rot2 {L V s : Nat} (hV : V < 2 ^ (2 * L)) (hs : s ≤ 2 * L) (i : Nat) :
    (rot2 L V s).testBit i = (decide (i < 2 * L) &&
      if s ≤ i then V.testBit (i - s) else V.testBit (i + 2 * L - s)) := by
  unfold rot2
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 2 * L
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h : s ≤ i
    · simp [h, tb_ge hV (show 2 * L ≤ 2 * L - s + i by omega)]
    · simp [h, show 2 * L - s + i = i + 2 * L - s by omega]
  · simp [hi]

/-- One limb of the rotation of the pair `(y0, y1)` (low limb first) by `0 < m < L`. -/
def rlimb (L m y0 y1 : Nat) : Nat := (y0 <<< m) % 2 ^ L ||| y1 >>> (L - m)

theorem rlimb_lt {L m y0 y1 : Nat} (h1 : y1 < 2 ^ L) : rlimb L m y0 y1 < 2 ^ L :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos L))
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h1)

theorem testBit_rlimb {L m y0 y1 : Nat} (hm : m ≤ L) (h1 : y1 < 2 ^ L) (i : Nat) :
    (rlimb L m y0 y1).testBit i =
      (decide (i < L) && ((decide (m ≤ i) && y0.testBit (i - m)) || y1.testBit (i + L - m))) := by
  unfold rlimb
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < L
  · simp [hi, show L - m + i = i + L - m by omega]
  · simp [hi, tb_ge h1 (show L ≤ L - m + i by omega)]

/-- A rotation by `0 < m < L`, limb by limb. -/
theorem rot2_small {L x0 x1 m : Nat} (h0 : x0 < 2 ^ L) (h1 : x1 < 2 ^ L) (hm0 : 0 < m)
    (hm : m < L) :
    rot2 L (x1 * 2 ^ L + x0) m = rlimb L m x1 x0 * 2 ^ L + rlimb L m x0 x1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_rot2 (join_lt h0 h1) (by omega), testBit_join (rlimb_lt h1)]
  by_cases hi : i < L
  · rw [ite_eq_left hi, testBit_rlimb (by omega) h1]
    by_cases hs : m ≤ i
    · simp [hi, hs, show i < 2 * L by omega, testBit_join h0, show i - m < L by omega,
        tb_ge h1 (show L ≤ i + L - m by omega)]
    · simp [hi, hs, show i < 2 * L by omega, testBit_join h0,
        show ¬ (i + 2 * L - m < L) by omega, show i + 2 * L - m - L = i + L - m by omega]
  · rw [ite_eq_right hi, testBit_rlimb (by omega) h0]
    by_cases h2 : i < 2 * L
    · simp [h2, show m ≤ i by omega, show i - L < L by omega, testBit_join h0,
        show m ≤ i - L ↔ m + L ≤ i by omega]
      by_cases h3 : m + L ≤ i
      · simp [h3, show ¬ (i - m < L) by omega, show i - m - L = i - L - m by omega,
          tb_ge h0 (show L ≤ i - L + L - m by omega)]
      · simp [h3, show i - m < L by omega, show i - L + L - m = i - m by omega]
    · simp [h2, show ¬ (i - L < L) by omega]

/-- A rotation by `L + m` is the rotation of the swapped pair by `m`. -/
theorem rot2_swap {L x0 x1 m : Nat} (h0 : x0 < 2 ^ L) (h1 : x1 < 2 ^ L) (hm : m < L) :
    rot2 L (x1 * 2 ^ L + x0) (L + m) = rot2 L (x0 * 2 ^ L + x1) m := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_rot2 (join_lt h0 h1) (by omega), testBit_rot2 (join_lt h1 h0) (by omega)]
  by_cases h2 : i < 2 * L
  · simp only [h2, decide_true, Bool.true_and, testBit_join h0, testBit_join h1]
    by_cases ha : L + m ≤ i
    · simp [ha, show m ≤ i by omega, show i - (L + m) < L by omega,
        show ¬ (i - m < L) by omega, show i - m - L = i - (L + m) by omega]
    · by_cases hb : m ≤ i
      · simp [ha, hb, show ¬ (i + 2 * L - (L + m) < L) by omega, show i - m < L by omega,
          show i + 2 * L - (L + m) - L = i - m by omega]
      · simp [ha, hb, show i + 2 * L - (L + m) < L by omega,
          show ¬ (i + 2 * L - m < L) by omega,
          show i + 2 * L - m - L = i + 2 * L - (L + m) by omega]
  · simp [h2]

theorem rot2_zero {L V : Nat} (hV : V < 2 ^ (2 * L)) : rot2 L V 0 = V := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_rot2 hV (by omega)]
  by_cases h : i < 2 * L
  · simp [h]
  · simp [h, tb_ge hV (by omega : 2 * L ≤ i)]

/-- `rotr` by `s` is `rotl` by `(2L - s) mod 2L`. -/
theorem rotr_rot2 {L V s : Nat} (hV : V < 2 ^ (2 * L)) (hs : s < 2 * L) :
    ((V >>> s) ||| (V <<< (2 * L - s))) % 2 ^ (2 * L) = rot2 L V ((2 * L - s) % (2 * L)) := by
  by_cases h0 : s = 0
  · subst h0
    rw [Nat.sub_zero, Nat.mod_self, rot2_zero hV, Nat.shiftRight_zero, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt hV, Nat.shiftLeft_eq, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hV]
  · rw [Nat.mod_eq_of_lt (show 2 * L - s < 2 * L by omega)]
    unfold rot2
    rw [show 2 * L - (2 * L - s) = s by omega, Nat.or_comm]

theorem and_pow_ne_zero {x j : Nat} (hx : x < 2 ^ (j + 1)) : x &&& 2 ^ j ≠ 0 ↔ 2 ^ j ≤ x := by
  constructor
  · intro h; apply Nat.le_of_not_lt; intro hlt; apply h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : j = i
    · subst hi; simp [Nat.testBit_lt_two_pow hlt]
    · simp [hi]
  · intro h h0
    have h1 := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hx
    have : (x &&& 2 ^ j).testBit j = true := by
      rw [Nat.testBit_and, Nat.testBit_two_pow]; simp [h1]
    rw [h0, Nat.zero_testBit] at this; cases this

theorem shl_lt {X b k n : Nat} (hX : X < 2 ^ b) (h : b + k ≤ n) : X <<< k < 2 ^ n := by
  rw [Nat.shiftLeft_eq]
  calc X * 2 ^ k < 2 ^ b * 2 ^ k := Nat.mul_lt_mul_of_pos_right hX (Nat.two_pow_pos k)
    _ = 2 ^ (b + k) := (Nat.pow_add 2 b k).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h

theorem shr_self {X b : Nat} (hX : X < 2 ^ b) : X >>> b = 0 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hX

/-! ## The interpreter's rotations -/

/-- `rotl` at the split width of a configuration: `rot2` at the limb width. -/
theorem rotl_wide {c : Cfg} (hc : CfgOK c) (X Y : Nat) :
    binNat .rotl c.wide X Y = rot2 c.limb.bits X (Y % (2 * c.limb.bits)) := by
  have hb := wide_bits hc
  have hm : c.wide.modulus = 2 ^ (2 * c.limb.bits) := by rw [w_mod, hb]
  simp only [binNat, hb, hm, rot2]

theorem rotr_wide {c : Cfg} (hc : CfgOK c) {X : Nat} (hX : X < c.wide.modulus) (Y : Nat) :
    binNat .rotr c.wide X Y =
      rot2 c.limb.bits X ((2 * c.limb.bits - Y % (2 * c.limb.bits)) % (2 * c.limb.bits)) := by
  have hb := wide_bits hc
  have hm : c.wide.modulus = 2 ^ (2 * c.limb.bits) := by rw [w_mod, hb]
  have h0 : 0 < 2 * c.limb.bits := by
    rcases hc.shape with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  simp only [binNat, hb, hm]
  exact rotr_rot2 (hm ▸ hX) (Nat.mod_lt _ h0)

/-- The narrow rotates: `rotSingle` at a width `2^j ≤ 16` held in 32 bits. -/
theorem narrow_rot_val (left : Bool) (j : Nat) (hj : j ≤ 4) (X Kv : Nat) (hX : X < 2 ^ 2 ^ j) :
    let b := 2 ^ j
    let K1 := Kv &&& ((b - 1) % 2 ^ 32)
    let S0 := (b % 2 ^ 32 + (2 ^ 32 - K1 % 2 ^ 32)) % 2 ^ 32
    let S := S0 &&& ((b - 1) % 2 ^ 32)
    let sh (x k : Nat) := if k ≥ 32 then 0 else (x <<< k) % 2 ^ 32
    let sr (x k : Nat) := if k ≥ 32 then 0 else x >>> k
    let u := if left then sh X K1 else sr X K1
    let v := if left then sr X S else sh X S
    (u ||| v) &&& ((2 ^ b - 1) % 2 ^ 32) =
      (if left then ((X <<< (Kv % b)) ||| (X >>> (b - Kv % b))) % 2 ^ b
       else ((X >>> (Kv % b)) ||| (X <<< (b - Kv % b))) % 2 ^ b) := by
  intro b K1 S0 S sh sr u v
  have hb : b ≤ 16 := by
    show 2 ^ j ≤ 16; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hj) (by decide)
  have hb0 : 0 < b := Nat.two_pow_pos j
  have hbb : 2 ^ b ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hb
  have hm1 : (b - 1) % 2 ^ 32 = 2 ^ j - 1 := Nat.mod_eq_of_lt (by omega)
  have hK1 : K1 = Kv % b := by
    show Kv &&& ((b - 1) % 2 ^ 32) = _; rw [hm1]; exact Nat.and_two_pow_sub_one_eq_mod Kv j
  have hK1b : K1 < b := by rw [hK1]; exact Nat.mod_lt _ hb0
  have hS0 : S0 = b - K1 := by show (b % 2 ^ 32 + (2 ^ 32 - K1 % 2 ^ 32)) % 2 ^ 32 = _; omega
  have hS : S = (b - K1) % b := by
    show S0 &&& ((b - 1) % 2 ^ 32) = _; rw [hm1, hS0]; exact Nat.and_two_pow_sub_one_eq_mod _ j
  have hmask : (2 ^ b - 1) % 2 ^ 32 = 2 ^ b - 1 :=
    Nat.mod_eq_of_lt (by have := Nat.two_pow_pos b; omega)
  have hsh : ∀ k, k < b → sh X k = X <<< k := fun k hk => by
    show (if k ≥ 32 then 0 else (X <<< k) % 2 ^ 32) = _
    rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (shl_lt hX (by omega))]
  have hsr : ∀ k, k < b → sr X k = X >>> k := fun k hk => by
    show (if k ≥ 32 then 0 else X >>> k) = _
    rw [ite_eq_right (by omega)]
  have hSb : S < b := by rw [hS]; exact Nat.mod_lt _ hb0
  rw [show u ||| v = (if left then X <<< K1 ||| X >>> S else X >>> K1 ||| X <<< S) by
    cases left
    · show sr X K1 ||| sh X S = _; rw [hsr K1 hK1b, hsh S hSb]; rfl
    · show sh X K1 ||| sr X S = _; rw [hsh K1 hK1b, hsr S hSb]; rfl]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, ← hK1]
  by_cases h0 : K1 = 0
  · have hS' : S = 0 := by rw [hS, h0, Nat.sub_zero, Nat.mod_self]
    rw [hS', h0, Nat.sub_zero]
    have hXb : X % 2 ^ b = X := Nat.mod_eq_of_lt hX
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_zero, Nat.shiftLeft_zero,
        Nat.or_self, hXb]
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hX, Nat.shiftLeft_eq,
        Nat.mul_add_mod_self_right, hXb]
    · have hz : X >>> b = 0 := shr_self hX
      simp only [↓reduceIte, Nat.shiftRight_zero, Nat.shiftLeft_zero, Nat.or_self, hXb, hz,
        Nat.or_zero]
  · have hS' : S = b - K1 := by rw [hS]; exact Nat.mod_eq_of_lt (by omega)
    rw [hS']
    cases left <;> rfl

/-- `rotSingle` at `bv 8` / `bv 16`, as the interpreter computes each emitted instruction. -/
theorem narrow_rot_binNat (left : Bool) (w : W) (hw : w = .w8 ∨ w = .w16) (X Kv : Nat)
    (hX : X < w.modulus) :
    binNat .and .w32 (binNat .or .w32
      (binNat (if left then .shl else .lshr) .w32 X
        (binNat .and .w32 Kv ((w.bits - 1) % W.w32.modulus)))
      (binNat (if left then .lshr else .shl) .w32 X
        (binNat .and .w32 (binNat .sub .w32 (w.bits % W.w32.modulus)
          (binNat .and .w32 Kv ((w.bits - 1) % W.w32.modulus))) ((w.bits - 1) % W.w32.modulus))))
      (w.mask % W.w32.modulus) = binNat (if left then .rotl else .rotr) w X Kv := by
  obtain ⟨j, hj, hb⟩ : ∃ j, j ≤ 4 ∧ w.bits = 2 ^ j := by
    rcases hw with rfl | rfl
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
  have hX' : X < 2 ^ 2 ^ j := by rw [← hb]; exact hX
  have key := narrow_rot_val left j hj X Kv hX'
  simp only [W.mask, W.modulus, hb] at key ⊢
  cases left <;> simpa [binNat, W.modulus, hb, show W.w32.bits = 32 from rfl] using key

/-- The values `pairRotl` computes, emitted instruction by emitted instruction (at the limb
width `L`, amount limb `Kv`): the high and low limbs of the rotation by `Kv mod 2L`. -/
theorem pair_rot_binNat {L : W} (hL : L = .w64 ∨ L = .w32) {A0 A1 Kv : Nat}
    (h0 : A0 < L.modulus) (h1 : A1 < L.modulus) :
    let K1 := binNat .and L Kv ((2 * L.bits - 1) % L.modulus)
    let H := binNat .and L K1 (L.bits % L.modulus)
    let SW := binNat .ne L H (0 % L.modulus)
    let X0 := if SW ≠ 0 then A1 else A0
    let X1 := if SW ≠ 0 then A0 else A1
    let M := binNat .and L K1 ((L.bits - 1) % L.modulus)
    let Z := binNat .eq L M (0 % L.modulus)
    let S := binNat .sub L (L.bits % L.modulus) M
    let R0 := if Z ≠ 0 then X0 else binNat .or L (binNat .shl L X0 M) (binNat .lshr L X1 S)
    let R1 := if Z ≠ 0 then X1 else binNat .or L (binNat .shl L X1 M) (binNat .lshr L X0 S)
    R1 * L.modulus + R0 = rot2 L.bits (A1 * L.modulus + A0) (Kv % (2 * L.bits)) ∧
      R0 < L.modulus ∧ R1 < L.modulus := by
  intro K1 H SW X0 X1 M Z S R0 R1
  obtain ⟨j, hj, hjb, hb⟩ : ∃ j, 5 ≤ j ∧ j + 1 ≤ 2 ^ j ∧ L.bits = 2 ^ j := by
    rcases hL with rfl | rfl
    · exact ⟨6, by decide, by decide, rfl⟩
    · exact ⟨5, by decide, by decide, rfl⟩
  have hB : L.modulus = 2 ^ 2 ^ j := by rw [w_mod, hb]
  rw [hB] at h0 h1
  have hBj : 2 ^ (j + 1) ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right (by decide) hjb
  have hjpos : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hj2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
  have hmod : ∀ n, n < 2 ^ 2 ^ j → n % 2 ^ 2 ^ j = n := fun n hn => Nat.mod_eq_of_lt hn
  have hK1 : K1 = Kv % (2 * 2 ^ j) := by
    show binNat .and L Kv ((2 * L.bits - 1) % L.modulus) = _
    simp only [binNat]
    rw [hB, hb, hmod _ (by omega), hj2]; exact Nat.and_two_pow_sub_one_eq_mod Kv (j + 1)
  have hK1lt : K1 < 2 ^ (j + 1) := by rw [hK1, hj2]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hSW : SW ≠ 0 ↔ 2 ^ j ≤ K1 := by
    have hH : H = K1 &&& 2 ^ j := by
      show binNat .and L K1 (L.bits % L.modulus) = _
      simp only [binNat]; rw [hB, hb, hmod _ (by omega)]
    show binNat .ne L H (0 % L.modulus) ≠ 0 ↔ _
    simp only [binNat, Nat.zero_mod, ne_eq]
    rw [← and_pow_ne_zero hK1lt, ← hH]
    cases decide (H = 0) <;> simp_all
  have hM : M = K1 % 2 ^ j := by
    show binNat .and L K1 ((L.bits - 1) % L.modulus) = _
    simp only [binNat]
    rw [hB, hb, hmod _ (by omega)]; exact Nat.and_two_pow_sub_one_eq_mod K1 j
  have hMlt : M < 2 ^ j := by rw [hM]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hZ : Z ≠ 0 ↔ M = 0 := by
    show binNat .eq L M (0 % L.modulus) ≠ 0 ↔ _
    simp only [binNat, Nat.zero_mod]; cases h : decide (M = 0) <;> simp_all
  have hbits : ∀ n, n < 2 ^ j → ¬ (n ≥ L.bits) := fun n hn => by rw [hb]; omega
  have hnz : M ≠ 0 → R0 = rlimb (2 ^ j) M X0 X1 ∧ R1 = rlimb (2 ^ j) M X1 X0 := by
    intro hM0
    have hz : ¬ (Z ≠ 0) := fun h => hM0 (hZ.1 h)
    have hS : S = 2 ^ j - M := by
      show binNat .sub L (L.bits % L.modulus) M = _
      simp only [binNat]; rw [hB, hb]
      rw [Nat.mod_eq_of_lt (show 2 ^ j < 2 ^ 2 ^ j by omega),
        Nat.mod_eq_of_lt (show M < 2 ^ 2 ^ j by omega),
        show 2 ^ j + (2 ^ 2 ^ j - M) = (2 ^ j - M) + 2 ^ 2 ^ j by omega,
        Nat.add_mod_right, hmod _ (by omega)]
    have hS' : ¬ (S ≥ L.bits) := by rw [hS]; exact hbits _ (by omega)
    refine ⟨?_, ?_⟩
    · show (if Z ≠ 0 then X0 else binNat .or L (binNat .shl L X0 M) (binNat .lshr L X1 S)) = _
      rw [ite_eq_right hz]
      simp only [binNat, ite_eq_right (hbits M hMlt), ite_eq_right hS', hB, rlimb]
      rw [hS]
    · show (if Z ≠ 0 then X1 else binNat .or L (binNat .shl L X1 M) (binNat .lshr L X0 S)) = _
      rw [ite_eq_right hz]
      simp only [binNat, ite_eq_right (hbits M hMlt), ite_eq_right hS', hB, rlimb]
      rw [hS]
  have hz : M = 0 → R0 = X0 ∧ R1 = X1 := by
    intro hM0
    have hz : Z ≠ 0 := hZ.2 hM0
    exact ⟨ite_eq_left hz, ite_eq_left hz⟩
  have hX0 : X0 < 2 ^ 2 ^ j := by show (if SW ≠ 0 then A1 else A0) < _; split <;> assumption
  have hX1 : X1 < 2 ^ 2 ^ j := by show (if SW ≠ 0 then A0 else A1) < _; split <;> assumption
  have hlt : R0 < 2 ^ 2 ^ j ∧ R1 < 2 ^ 2 ^ j := by
    by_cases hM0 : M = 0
    · rw [(hz hM0).1, (hz hM0).2]; exact ⟨hX0, hX1⟩
    · rw [(hnz hM0).1, (hnz hM0).2]; exact ⟨rlimb_lt hX1, rlimb_lt hX0⟩
  rw [hB, hb]
  refine ⟨?_, hlt⟩
  rw [← hK1]
  by_cases hsw : 2 ^ j ≤ K1
  · have e0 : X0 = A1 := ite_eq_left (hSW.2 hsw)
    have e1 : X1 = A0 := ite_eq_left (hSW.2 hsw)
    have hKm : K1 = 2 ^ j + M := by
      rw [hM, Nat.mod_eq_sub_mod hsw, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hKm, rot2_swap h0 h1 hMlt]
    by_cases hM0 : M = 0
    · rw [(hz hM0).1, (hz hM0).2, e0, e1, hM0, rot2_zero (join_lt h1 h0)]
    · rw [(hnz hM0).1, (hnz hM0).2, e0, e1, rot2_small h1 h0 (by omega) hMlt]
  · have e0 : X0 = A0 := ite_eq_right (fun h => hsw (hSW.1 h))
    have e1 : X1 = A1 := ite_eq_right (fun h => hsw (hSW.1 h))
    have hKm : K1 = M := by rw [hM, Nat.mod_eq_of_lt (by omega)]
    rw [hKm]
    by_cases hM0 : M = 0
    · rw [(hz hM0).1, (hz hM0).2, e0, e1, hM0, rot2_zero (join_lt h0 h1)]
    · rw [(hnz hM0).1, (hnz hM0).2, e0, e1, rot2_small h0 h1 (by omega) hMlt]

/-! ## The narrow rotates (`RotOK`) -/

/-- Find a fact: the newest first, then the hypotheses and immediates. -/
local macro "gets" : tactic => `(tactic| (repeat (first
  | exact Gets.head
  | assumption
  | exact Gets.imm'
  | (apply Gets.right; assumption)
  | apply Gets.tail)))

section Narrow
variable {c : Cfg}

/-- `rotSingle` on a narrow width held in 32 bits rotates at the narrow width. -/
theorem rotOK (c : Cfg) : RotOK c := by
  intro left w hw x k X Kv old b n hX hK hx hk hob
  by_cases h1 : w = .w1
  · subst h1
    have hv : binNat (if left then .rotl else .rotr) .w1 X Kv = X := by
      have : X = 0 ∨ X = 1 := by have : X < 2 := hX; omega
      rcases this with rfl | rfl <;> cases left <;> simp [binNat, W.modulus, W.bits, Nat.mod_one]
    intro s a s' hn ho hbn hs hrun
    unfold Legalize.rotSingle at hrun
    simp only [show (W.w1 == W.w1) = true from rfl, ↓reduceIte] at hrun
    obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun
    refine ⟨[], Ext.refl _, fun p hp => ?_, fun p hp => ?_,
      fun call σ hso _ => ⟨σ, reach_nil, Agree.refl _ _ _, fun p hp => ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hx.below ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact Or.inl (hx.below hob)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      rw [hv]; exact hx.opnd hso
  · have hw' : w = .w8 ∨ w = .w16 := by
      rcases hw with h | h | h
      · exact absurd h h1
      · exact Or.inl h
      · exact Or.inr h
    have hne1 : (w == .w1) = false := by rcases hw' with rfl | rfl <;> rfl
    have hne32 : (w == .w32) = false := by rcases hw' with rfl | rfl <;> rfl
    have hk' : Gets ([] ++ old) k Kv := hk
    have hx' : Gets ([] ++ old) x X := hx
    unfold Legalize.rotSingle
    simp only [hne1, hne32, Bool.false_eq_true, ↓reduceIte]
    refine Sim.bind (sim_bn hk' Gets.imm') fun k' => ?_
    refine Sim.bind (sim_bn Gets.imm' Gets.head) fun s0 => ?_
    refine Sim.bind (sim_bn Gets.head Gets.imm') fun s => ?_
    have key := narrow_rot_binNat left w hw' X Kv hX
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte] at key ⊢
      refine Sim.bind (sim_bn (by gets) (by gets)) fun u => ?_
      refine Sim.bind (sim_bn (by gets) (by gets)) fun v => ?_
      simp only [pure_bind]
      refine Sim.bind (sim_bn (by gets) (by gets)) fun o => ?_
      exact Sim.final (sim_bnv (by gets) (by gets) key) fun _ hp => by cases hp
    · simp only [↓reduceIte] at key ⊢
      refine Sim.bind (sim_bn (by gets) (by gets)) fun u => ?_
      refine Sim.bind (sim_bn (by gets) (by gets)) fun v => ?_
      simp only [pure_bind]
      refine Sim.bind (sim_bn (by gets) (by gets)) fun o => ?_
      exact Sim.final (sim_bnv (by gets) (by gets) key) fun _ hp => by cases hp

end Narrow

/-! ## The pair rotate -/

section Pair
variable {c : Cfg}

/-- The tail of `pairRotl` once the amount is split into the swap and `m`: two result
slots, written by the arm `m = 0` selects (`mov`s of the halves, or the shifted halves
`or`ed directly into the slots). -/
def rotTail (L : W) (x0 x1 m : Operand) : LM Pair := do
  let Lb := L.bits
  let r0 ← slotL "rot_lo"
  let r1 ← slotL "rot_hi"
  let z ← bn .eq L m (imm L 0)
  let (_, zb) ← collectL do
    emitL (.mov r0 x0)
    emitL (.mov r1 x1)
  let (_, nzb) ← collectL do
    let s ← bn .sub L (imm L Lb) m
    let t1 ← bn .shl L x0 m
    let t2 ← bn .lshr L x1 s
    emitL (.bin r0 .or L t1 t2)
    let t3 ← bn .shl L x1 m
    let t4 ← bn .lshr L x0 s
    emitL (.bin r1 .or L t3 t4)
  emitL (.ite z zb nzb)
  pure (.local r0, .local r1)

/-- The arm for `m ≠ 0` (slots at `d`, `d + 1`; temps from `d + 3`). -/
def rotNZ (L : W) (d : Nat) (x0 x1 m : Operand) : List Inst :=
  [.bin (d + 3) .sub L (imm L L.bits) m, .bin (d + 4) .shl L x0 m,
   .bin (d + 5) .lshr L x1 (.local (d + 3)), .bin d .or L (.local (d + 4)) (.local (d + 5)),
   .bin (d + 6) .shl L x1 m, .bin (d + 7) .lshr L x0 (.local (d + 3)),
   .bin (d + 1) .or L (.local (d + 6)) (.local (d + 7))]

/-- The code `rotTail` appends. -/
def rotCode (L : W) (d : Nat) (x0 x1 m : Operand) : List Inst :=
  [.bin (d + 2) .eq L m (imm L 0),
   .ite (.local (d + 2)) [.mov d x0, .mov (d + 1) x1] (rotNZ L d x0 x1 m)]

theorem rotTail_run (L : W) (x0 x1 m : Operand) (s : LSt) :
    ∃ s', rotTail L x0 x1 m c s = .ok ((.local s.next, .local (s.next + 1)), s') ∧
      Ext s s' (rotCode L s.next x0 x1 m) ∧ s'.next = s.next + 8 := by
  refine ⟨_, rfl, ⟨rfl, ?_, ?_, ?_, id⟩, ?_⟩
  · show s.next ≤ s.next + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1; omega
  · simp [rotCode, rotNZ]
  · simp only [Array.toList_push, List.append_assoc, List.singleton_append]; exact ⟨_, rfl⟩
  · show s.next + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = s.next + 8; omega

theorem opnd_set_below {σ : State} {o : Operand} {d j v : Nat} (h : OpBelow d o) (hj : d ≤ j) :
    opnd (σ.set j v) o = opnd σ o := by
  cases o with
  | imm w k => rfl
  | «local» i =>
    exact get_set_ne σ v (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show i < d from h) hj))

theorem opnd_local (σ : State) (k : Nat) : opnd σ (.local k) = σ.env[k]? := rfl

/-- The values the tail writes into the two slots. -/
def rotR (L : W) (v0 v1 vm : Nat) : Nat × Nat :=
  let Z := binNat .eq L vm (0 % L.modulus)
  let S := binNat .sub L (L.bits % L.modulus) vm
  (if Z ≠ 0 then v0 else binNat .or L (binNat .shl L v0 vm) (binNat .lshr L v1 S),
   if Z ≠ 0 then v1 else binNat .or L (binNat .shl L v1 vm) (binNat .lshr L v0 S))

theorem sim_rotTail {b n : Nat} {old new : Ins} {x0 x1 m : Operand} {v0 v1 vm : Nat}
    (h0 : Gets (new ++ old) x0 v0) (h1 : Gets (new ++ old) x1 v1)
    (hm : Gets (new ++ old) m vm) :
    Sim c b n old new (rotTail c.limb x0 x1 m)
      (fun r => (r.1, (rotR c.limb v0 v1 vm).1) :: (r.2, (rotR c.limb v0 v1 vm).2) :: new) := by
  intro s r s' hn ho hb hs hrun
  obtain ⟨s2, hrun2, hext, hnext⟩ := rotTail_run (c := c) c.limb x0 x1 m s
  rw [hrun2] at hrun; cases hrun
  generalize hd : s.next = d at *
  have hbel : BelowAll d (new ++ old) := fun p hp => by
    rcases List.mem_append.1 hp with h | h
    · exact hb p h
    · exact ho p h
  have b0 := h0.below hbel
  have b1 := h1.below hbel
  have bm := hm.below hbel
  refine ⟨_, hext, fun p hp => ?_, fun p hp => ?_, fun call σ hso hsn => ?_⟩
  · rw [hnext]
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · show d < d + 8; omega
    · show d + 1 < d + 8; omega
    · exact (hb p hp).mono (by omega)
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact Or.inr (show n ≤ d by omega)
    · exact Or.inr (show n ≤ d + 1 by omega)
    · exact hs p hp
  · have hall : Holds σ (new ++ old) := hsn.append hso
    have e0 := h0.opnd hall
    have e1 := h1.opnd hall
    have em := hm.opnd hall
    have k0 : ∀ (σ' : State) (j v : Nat), d ≤ j → opnd (σ'.set j v) x0 = opnd σ' x0 :=
      fun σ' j v hj => opnd_set_below b0 hj
    have k1 : ∀ (σ' : State) (j v : Nat), d ≤ j → opnd (σ'.set j v) x1 = opnd σ' x1 :=
      fun σ' j v hj => opnd_set_below b1 hj
    have km : ∀ (σ' : State) (j v : Nat), d ≤ j → opnd (σ'.set j v) m = opnd σ' m :=
      fun σ' j v hj => opnd_set_below bm hj
    have keep : ∀ (σ' : State), Agree d (d + 8) σ σ' → Holds σ' new := fun σ' ha =>
      hsn.agree ha hb
    rw [hnext]
    by_cases hz : binNat .eq c.limb vm (0 % c.limb.modulus) ≠ 0
    · have hz' : binNat .eq c.limb vm 0 ≠ 0 := by simpa using hz
      have hag : Agree d (d + 8) σ
          (((σ.set (d + 2) (binNat .eq c.limb vm (0 % c.limb.modulus))).set d v0).set (d + 1) v1) := by
        intro y hy
        rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]
      refine ⟨_, ⟨5, ?_, by simp⟩, hag, ?_⟩
      · simp [rotCode, exec, em, imm_val, opnd_local, get_set, hz', k0, k1, e0, e1]
      · refine Holds.cons (Holds.cons (keep _ hag) ?_) ?_
        · simp [opnd_local, get_set, rotR, hz']
        · simp [opnd_local, get_set, rotR, hz']
    · have hz' : binNat .eq c.limb vm 0 = 0 := by simpa using hz
      let L := c.limb
      let S := binNat .sub L (L.bits % L.modulus) vm
      let T1 := binNat .shl L v0 vm
      let T2 := binNat .lshr L v1 S
      let T3 := binNat .shl L v1 vm
      let T4 := binNat .lshr L v0 S
      have hag : Agree d (d + 8) σ
          ((((((((σ.set (d + 2) (binNat .eq c.limb vm (0 % c.limb.modulus))).set (d + 3) S).set
            (d + 4) T1).set (d + 5) T2).set d (binNat .or L T1 T2)).set (d + 6) T3).set
            (d + 7) T4).set (d + 1) (binNat .or L T3 T4)) := by
        intro y hy
        rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega), get_set_ne _ _ (by omega),
          get_set_ne _ _ (by omega), get_set_ne _ _ (by omega), get_set_ne _ _ (by omega),
          get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]
      refine ⟨_, ⟨12, ?_, by simp⟩, hag, ?_⟩
      · simp [rotCode, rotNZ, exec, em, imm_val, opnd_local, get_set, hz', k0, k1, km, e0, e1, S,
          T1, T2, T3, T4, L]
      · refine Holds.cons (Holds.cons (keep _ hag) ?_) ?_
        · simp [opnd_local, get_set, rotR, hz', S, T1, T2, T3, T4, L]
        · simp [opnd_local, get_set, rotR, hz', S, T1, T2, T3, T4, L]

/-- What `pairRotl` writes, from the limbs `A0 A1` and the amount limb `Kv`. -/
def pairRotV (L : W) (A0 A1 Kv : Nat) : Nat × Nat :=
  let K1 := binNat .and L Kv ((2 * L.bits - 1) % L.modulus)
  let H := binNat .and L K1 (L.bits % L.modulus)
  let SW := binNat .ne L H (0 % L.modulus)
  let M := binNat .and L K1 ((L.bits - 1) % L.modulus)
  rotR L (if SW ≠ 0 then A1 else A0) (if SW ≠ 0 then A0 else A1) M

/-- A fact listed in the current facts. -/
local macro "mem" : tactic => `(tactic| (
  repeat (first
    | exact List.mem_cons_self ..
    | assumption
    | apply List.mem_cons_of_mem)
  done))

theorem sim_pairRotl {b n : Nat} {old new : Ins} {a : Pair} {k : Operand} {A0 A1 Kv : Nat}
    (h0 : Gets (new ++ old) a.1 A0) (h1 : Gets (new ++ old) a.2 A1)
    (hk : Gets (new ++ old) k Kv) :
    Sim c b n old new (pairRotl a k) (fun r =>
      (r.1, (pairRotV c.limb A0 A1 Kv).1) :: (r.2, (pairRotV c.limb A0 A1 Kv).2) :: new) := by
  unfold Legalize.pairRotl
  refine Sim.read_bind ?_
  refine Sim.bind (sim_bn hk Gets.imm') fun k' => ?_
  refine Sim.bind (sim_bn Gets.head Gets.imm') fun hb => ?_
  refine Sim.bind (sim_bn Gets.head Gets.imm') fun sw => ?_
  refine Sim.bind (sim_selL Gets.head (by gets) (by gets)) fun x0 => ?_
  refine Sim.bind (sim_selL (by gets) (by gets) (by gets)) fun x1 => ?_
  refine Sim.bind (sim_bn (by gets) Gets.imm') fun m => ?_
  exact Sim.final2 (sim_rotTail (by gets) (by gets) Gets.head) fun p hp => by mem

theorem limb_w {c : Cfg} (hc : CfgOK c) : c.limb = .w64 ∨ c.limb = .w32 := by
  rcases hc.shape with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- The limbs `pairRotl` writes: those of the rotation by `Kv mod 2L`. -/
theorem pairRotV_val (hc : CfgOK c) {X : Nat} (hX : X < c.wide.modulus) (Kv : Nat) :
    (pairRotV c.limb (X % c.limb.modulus) (X / c.limb.modulus) Kv).1 =
        rot2 c.limb.bits X (Kv % (2 * c.limb.bits)) % c.limb.modulus ∧
      (pairRotV c.limb (X % c.limb.modulus) (X / c.limb.modulus) Kv).2 =
        rot2 c.limb.bits X (Kv % (2 * c.limb.bits)) / c.limb.modulus := by
  have hB := c.limb.modulus
  have hpos := hc.limb_pos
  have h0 : X % c.limb.modulus < c.limb.modulus := Nat.mod_lt _ hpos
  have h1 : X / c.limb.modulus < c.limb.modulus :=
    Nat.div_lt_of_lt_mul (by rw [← hc.wide_mod]; exact hX)
  obtain ⟨e, l0, l1⟩ := pair_rot_binNat (Kv := Kv) (limb_w hc) h0 h1
  have hX' : X / c.limb.modulus * c.limb.modulus + X % c.limb.modulus = X := Nat.div_add_mod' X _
  rw [hX'] at e
  rw [← e]
  have hm : c.limb.modulus = 2 ^ c.limb.bits := w_mod _
  rw [hm] at l0 l1 ⊢
  exact ⟨(join_mod l0 _).symm, (join_div l0 _).symm⟩

theorem two_limb_dvd (hc : CfgOK c) : 2 * c.limb.bits ∣ c.limb.modulus := by
  rcases limb_w hc with h | h <;> rw [h] <;> decide

theorem pairBin_rotl (a b : Pair) (s : LSt) : pairBin .rotl a b c s = pairRotl a b.1 c s := by
  unfold pairBin; rw [run_bind, read_run]

theorem pairBin_rotr (a b : Pair) (s : LSt) : pairBin .rotr a b c s =
    (do pairRotl a (← bn .sub c.limb (imm c.limb 0) b.1) : LM Pair) c s := by
  unfold pairBin; rw [run_bind, read_run]

theorem pbok_rotl (hc : CfgOK c) {call : Oracle} : PairBinOK c call .rotl :=
  pbok_of_simN (fun a b => pairRotl a b.1) pairBin_rotl
    fun old a b X Y hX hY _ ha1 ha2 hb1 _ n0 => by
      have e : binNat .rotl c.wide X Y =
          rot2 c.limb.bits X (Y % c.limb.modulus % (2 * c.limb.bits)) := by
        rw [rotl_wide hc, Nat.mod_mod_of_dvd _ (two_limb_dvd hc)]
      obtain ⟨v0, v1⟩ := pairRotV_val hc hX (Y % c.limb.modulus)
      rw [e, ← v0, ← v1]
      exact Sim.final2 (sim_pairRotl ha1 ha2 hb1) fun _ hp => by cases hp

theorem pbok_rotr (hc : CfgOK c) {call : Oracle} : PairBinOK c call .rotr :=
  pbok_of_simN (fun a b => do pairRotl a (← bn .sub c.limb (imm c.limb 0) b.1))
    pairBin_rotr
    fun old a b X Y hX hY _ ha1 ha2 hb1 _ n0 => by
      have e : binNat .rotr c.wide X Y = rot2 c.limb.bits X
          (binNat .sub c.limb (0 % c.limb.modulus) (Y % c.limb.modulus) % (2 * c.limb.bits)) := by
        rw [rotr_wide hc hX]
        congr 1
        rcases limb_w hc with h | h <;> simp only [h, binNat] <;>
          simp only [W.modulus, W.bits] <;> omega
      obtain ⟨v0, v1⟩ :=
        pairRotV_val hc hX (binNat .sub c.limb (0 % c.limb.modulus) (Y % c.limb.modulus))
      rw [e, ← v0, ← v1]
      refine Sim.bind (sim_bn Gets.imm' hb1) fun kk => ?_
      exact Sim.final2 (sim_pairRotl (Gets.tail ha1) (Gets.tail ha2) Gets.head)
        fun _ hp => by cases hp

end Pair

end Clever.Flow.LegalizeSound
