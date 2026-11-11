import Clever.Flow.InterpFast

/-!
# Clever.Flow.InterpFastProofs — the word paths equal the `Nat` specification

The interpreters compute on `UInt64` words; `binNat` / `notNat` (`Clever/Flow/Interp.lean`,
SMT-LIB `QF_BV` on naturals) are the specification of every op. This file proves, for all
inputs in range (`a, b < 2^w`), that the word paths the fast interpreter executes
(`Clever/Flow/InterpFast.lean`, SPEC-v3 §6.11) agree with it:

* `bin64` at every width below 128 for `add sub mul and or xor shl lshr eq ne ult ule ugt
  uge`, and `mulhiU` below 64 bits (the reference's word path; the fast interpreter's
  generic `bin` instruction calls it, and its dedicated `add sub mul and or xor shl lshr eq
  ne ult ule` instructions compute the same expressions);
* `notRV` (the fast `not` instruction) against `notNat`, and the mask of `trunc`;
* `mulhi64`, the 64-bit high product (so `bin64 .mulhiU .w64`);
* the 128-bit limb arithmetic of the fast `add2`, `sub2` and `mul2` instructions
  (`add128`, `sub128`, `mul128`) against `binNat` at `w128`;
* `adcU` / `sbbU` (the fast `adc` / `sbb` instructions) against `addCarry` / `subBorrow`
  of `Clever/Prim/Scalar.lean` at 64 bits.

Not proved here (tested against the reference by the differential suite, SPEC-v3 §6.11):
`shl128` / `lshr128`, `rotl rotr`, the signed ops (`sdiv srem ashr slt sle sgt sge mulhiS`, through `bin64`'s
`sx`), `udiv urem`, `sext`, and the `bin128` paths.

No `sorry`; every theorem depends on `propext`, `Classical.choice` and `Quot.sound` at most
(`proofs/interpfast_audit.lean`, run by `proofs/check.sh`).
-/

namespace Clever.Flow.InterpFastProofs

open Clever.Flow Clever.Flow.Interp Clever.Flow.InterpFast

/-! ## Words -/

theorem bits_le (w : W) (hw : w ≠ .w128) : w.bits ≤ 64 := by
  cases w <;> simp_all [W.bits]

theorem modulus_eq (w : W) : w.modulus = 2 ^ w.bits := rfl

theorem maskU_toNat (w : W) (hw : w ≠ .w128) : (maskU w).toNat = 2 ^ w.bits - 1 := by
  cases w <;> first | (exact absurd rfl hw) | rfl

theorem bitsU_toNat (w : W) : (bitsU w).toNat = w.bits := by
  cases w <;> rfl

theorem mod_mod_pow (x k : Nat) (hk : k ≤ 64) : x % 2 ^ 64 % 2 ^ k = x % 2 ^ k :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)

theorem toNat_and_mask (x : UInt64) (w : W) (hw : w ≠ .w128) :
    (x &&& maskU w).toNat = x.toNat % 2 ^ w.bits := by
  rw [UInt64.toNat_and, maskU_toNat w hw, Nat.and_two_pow_sub_one_eq_mod]

theorem b2u_toNat (p : Bool) : (b2u p).toNat = p.toNat := by
  cases p <;> rfl

/-- `2^64 - b + a ≡ a + (2^k - b)` modulo `2^k` (`b < 2^k ≤ 2^64`). -/
theorem sub_mod_pow (a b k : Nat) (hk : k ≤ 64) (hb : b < 2 ^ k) :
    (2 ^ 64 - b + a) % 2 ^ k = (a + (2 ^ k - b)) % 2 ^ k := by
  obtain ⟨c, hc⟩ : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · simp [h] at hc
    · exact h
  have : 2 ^ k ≤ 2 ^ k * c := Nat.le_mul_of_pos_right _ hc1
  have e : 2 ^ 64 - b + a = (a + (2 ^ k - b)) + 2 ^ k * (c - 1) := by
    rw [hc, Nat.mul_sub, Nat.mul_one]; omega
  rw [e, Nat.add_mul_mod_self_left]

/-! ## `bin64` = `binNat` -/

theorem bin64_add (w : W) (hw : w ≠ .w128) (a b : UInt64) :
    (bin64 .add w a b).toNat = binNat .add w a.toNat b.toNat := by
  simp only [bin64, binNat]
  rw [toNat_and_mask _ w hw, UInt64.toNat_add, mod_mod_pow _ _ (bits_le w hw)]
  rfl

theorem bin64_sub (w : W) (hw : w ≠ .w128) (a b : UInt64) (hb : b.toNat < w.modulus) :
    (bin64 .sub w a b).toNat = binNat .sub w a.toNat b.toNat := by
  simp only [bin64, binNat]
  rw [toNat_and_mask _ w hw, UInt64.toNat_sub, mod_mod_pow _ _ (bits_le w hw)]
  rw [modulus_eq] at hb ⊢
  rw [Nat.mod_eq_of_lt hb, sub_mod_pow _ _ _ (bits_le w hw) hb]

theorem bin64_mul (w : W) (hw : w ≠ .w128) (a b : UInt64) :
    (bin64 .mul w a b).toNat = binNat .mul w a.toNat b.toNat := by
  simp only [bin64, binNat]
  rw [toNat_and_mask _ w hw, UInt64.toNat_mul, mod_mod_pow _ _ (bits_le w hw)]
  rfl

theorem bin64_and (w : W) (a b : UInt64) :
    (bin64 .and w a b).toNat = binNat .and w a.toNat b.toNat := by
  simp [bin64, binNat]

theorem bin64_or (w : W) (a b : UInt64) :
    (bin64 .or w a b).toNat = binNat .or w a.toNat b.toNat := by
  simp [bin64, binNat]

theorem bin64_xor (w : W) (a b : UInt64) :
    (bin64 .xor w a b).toNat = binNat .xor w a.toNat b.toNat := by
  simp [bin64, binNat]

theorem ge_bitsU (w : W) (b : UInt64) : (bitsU w ≤ b) ↔ b.toNat ≥ w.bits := by
  rw [UInt64.le_iff_toNat_le, bitsU_toNat]

theorem bin64_shl (w : W) (hw : w ≠ .w128) (a b : UInt64) :
    (bin64 .shl w a b).toNat = binNat .shl w a.toNat b.toNat := by
  simp only [bin64, binNat]
  have hk := bits_le w hw
  by_cases h : b.toNat ≥ w.bits
  · simp [(ge_bitsU w b).2 h, h]
  · have h' : ¬ (bitsU w ≤ b) := fun x => h ((ge_bitsU w b).1 x)
    simp only [ge_iff_le, h', h, ite_false]
    rw [toNat_and_mask _ w hw, UInt64.toNat_shiftLeft, mod_mod_pow _ _ hk]
    have : b.toNat % 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
    rw [this]; rfl

theorem bin64_lshr (w : W) (hw : w ≠ .w128) (a b : UInt64) :
    (bin64 .lshr w a b).toNat = binNat .lshr w a.toNat b.toNat := by
  simp only [bin64, binNat]
  have hk := bits_le w hw
  by_cases h : b.toNat ≥ w.bits
  · simp [(ge_bitsU w b).2 h, h]
  · have h' : ¬ (bitsU w ≤ b) := fun x => h ((ge_bitsU w b).1 x)
    simp only [ge_iff_le, h', h, ite_false]
    rw [UInt64.toNat_shiftRight]
    have : b.toNat % 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
    rw [this]

theorem bin64_eq (w : W) (a b : UInt64) :
    (bin64 .eq w a b).toNat = binNat .eq w a.toNat b.toNat := by
  simp only [bin64, binNat, b2u_toNat]
  by_cases h : a = b
  · simp [h]
  · have : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.1 e)
    simp [h, this]

theorem bin64_ne (w : W) (a b : UInt64) :
    (bin64 .ne w a b).toNat = binNat .ne w a.toNat b.toNat := by
  simp only [bin64, binNat, b2u_toNat]
  by_cases h : a = b
  · simp [h]
  · have : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.1 e)
    simp [h, this]

theorem bin64_ult (w : W) (a b : UInt64) :
    (bin64 .ult w a b).toNat = binNat .ult w a.toNat b.toNat := by
  simp only [bin64, binNat, b2u_toNat]
  simp [UInt64.lt_iff_toNat_lt]

theorem bin64_ule (w : W) (a b : UInt64) :
    (bin64 .ule w a b).toNat = binNat .ule w a.toNat b.toNat := by
  simp only [bin64, binNat, b2u_toNat]
  simp [UInt64.le_iff_toNat_le]

theorem bin64_ugt (w : W) (a b : UInt64) :
    (bin64 .ugt w a b).toNat = binNat .ugt w a.toNat b.toNat := by
  simp only [bin64, binNat, b2u_toNat]
  simp [UInt64.lt_iff_toNat_lt]

theorem bin64_uge (w : W) (a b : UInt64) :
    (bin64 .uge w a b).toNat = binNat .uge w a.toNat b.toNat := by
  simp only [bin64, binNat, b2u_toNat]
  simp [UInt64.le_iff_toNat_le]

/-- `mulhiU` below 64 bits: the product fits a word. -/
theorem bin64_mulhiU_narrow (w : W) (hw : w ≠ .w128) (hw64 : w ≠ .w64) (a b : UInt64)
    (ha : a.toNat < w.modulus) (hb : b.toNat < w.modulus) :
    (bin64 .mulhiU w a b).toNat = binNat .mulhiU w a.toNat b.toNat := by
  have hk : w.bits ≤ 32 := by cases w <;> simp_all [W.bits]
  have hne : (bitsU w == 64) = false := by
    cases w <;> simp_all [bitsU] <;> decide
  simp only [bin64, binNat, hne, Bool.false_eq_true, ite_false]
  rw [modulus_eq] at ha hb ⊢
  have h32 : 2 ^ w.bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hab : a.toNat * b.toNat < 2 ^ w.bits * 2 ^ w.bits := Nat.mul_lt_mul'' ha hb
  have hab64 : a.toNat * b.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hab (by
      calc 2 ^ w.bits * 2 ^ w.bits ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul h32 h32
        _ = 2 ^ 64 := by decide)
  rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, Nat.mod_eq_of_lt hab64, bitsU_toNat,
    Nat.mod_eq_of_lt (by omega : w.bits < 64), Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hab)]

/-! ## The 64-bit high product -/

theorem lo32 (a : UInt64) : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem hi32 (a : UInt64) : (a >>> 32).toNat = a.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem mul32 (x y : UInt64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul]
  apply Nat.mod_eq_of_lt
  calc x.toNat * y.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ 64 := by decide

theorem prod_split (a1 a0 b1 b0 : Nat) :
    (a1 * 2 ^ 32 + a0) * (b1 * 2 ^ 32 + b0) =
      a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := by
  grind

theorem mulhi64_spec (a b : UInt64) :
    (mulhi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  simp only [mulhi64]
  have ha0 := lo32 a; have ha1 := hi32 a; have hb0 := lo32 b; have hb1 := hi32 b
  have la : a.toNat / 2 ^ 32 < 2 ^ 32 := by have := a.toNat_lt; omega
  have lb : b.toNat / 2 ^ 32 < 2 ^ 32 := by have := b.toNat_lt; omega
  have p00 := mul32 (a &&& 0xFFFFFFFF) (b &&& 0xFFFFFFFF) (by rw [ha0]; omega) (by rw [hb0]; omega)
  have p01 := mul32 (a &&& 0xFFFFFFFF) (b >>> 32) (by rw [ha0]; omega) (by rw [hb1]; exact lb)
  have p10 := mul32 (a >>> 32) (b &&& 0xFFFFFFFF) (by rw [ha1]; exact la) (by rw [hb0]; omega)
  have p11 := mul32 (a >>> 32) (b >>> 32) (by rw [ha1]; exact la) (by rw [hb1]; exact lb)
  rw [ha0, hb0] at p00
  rw [ha0, hb1] at p01
  rw [ha1, hb0] at p10
  rw [ha1, hb1] at p11
  simp only [UInt64.toNat_add, hi32, lo32, p00, p01, p10, p11]
  have ea : a.toNat = a.toNat / 2 ^ 32 * 2 ^ 32 + a.toNat % 2 ^ 32 := (Nat.div_add_mod' _ _).symm
  have eb : b.toNat = b.toNat / 2 ^ 32 * 2 ^ 32 + b.toNat % 2 ^ 32 := (Nat.div_add_mod' _ _).symm
  have hab := prod_split (a.toNat / 2 ^ 32) (a.toNat % 2 ^ 32) (b.toNat / 2 ^ 32) (b.toNat % 2 ^ 32)
  rw [← ea, ← eb] at hab
  rw [hab]
  have m1 : a.toNat / 2 ^ 32 ≤ 2 ^ 32 - 1 := by omega
  have m2 : b.toNat / 2 ^ 32 ≤ 2 ^ 32 - 1 := by omega
  have m3 : a.toNat % 2 ^ 32 ≤ 2 ^ 32 - 1 := by omega
  have m4 : b.toNat % 2 ^ 32 ≤ 2 ^ 32 - 1 := by omega
  have k11 := Nat.mul_le_mul m1 m2
  have k01 := Nat.mul_le_mul m3 m2
  have k10 := Nat.mul_le_mul m1 m4
  have k00 := Nat.mul_le_mul m3 m4
  generalize a.toNat / 2 ^ 32 * (b.toNat / 2 ^ 32) = x11 at *
  generalize a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) = x01 at *
  generalize a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) = x10 at *
  generalize a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) = x00 at *
  omega

theorem bin64_mulhiU_64 (a b : UInt64) :
    (bin64 .mulhiU .w64 a b).toNat = binNat .mulhiU .w64 a.toNat b.toNat := by
  have h : (bitsU .w64 == 64) = true := rfl
  simp only [bin64, binNat, h, ite_true, modulus_eq, W.bits]
  rw [mulhi64_spec]
  have := a.toNat_lt; have := b.toNat_lt
  have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul this)]

/-! ## `not` and `trunc` -/

theorem notRV_spec (w : W) (hw : w ≠ .w128) (a : UInt64) (ha : a.toNat < w.modulus) :
    notRV w a 0 = .v (UInt64.ofNat (notNat w a.toNat)) 0 := by
  have hk := bits_le w hw
  have e : notRV w a 0 = .v ((~~~a) &&& maskU w) 0 := by
    cases w <;> first | exact absurd rfl hw | rfl
  rw [e]
  congr 1
  apply UInt64.toNat_inj.1
  rw [toNat_and_mask _ w hw, UInt64.toNat_not]
  rw [modulus_eq] at ha
  simp only [notNat, W.mask, modulus_eq]
  rw [Nat.mod_eq_of_lt ha]
  have hlt : 2 ^ w.bits - 1 - a.toNat < 2 ^ 64 := by
    have : 2 ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    omega
  have hofn : (UInt64.ofNat (2 ^ w.bits - 1 - a.toNat)).toNat = 2 ^ w.bits - 1 - a.toNat := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt
  rw [hofn]
  obtain ⟨c, hc⟩ : 2 ^ w.bits ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · simp [h] at hc
    · exact h
  have : 2 ^ w.bits ≤ 2 ^ w.bits * c := Nat.le_mul_of_pos_right _ hc1
  have e2 : UInt64.size - 1 - a.toNat = (2 ^ w.bits - 1 - a.toNat) + 2 ^ w.bits * (c - 1) := by
    have hs : UInt64.size = 2 ^ 64 := rfl
    rw [hs, hc, Nat.mul_sub, Nat.mul_one]; omega
  rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem trunc_spec (w : W) (hw : w ≠ .w128) (a : UInt64) :
    ((a &&& maskU w).toNat) = a.toNat % w.modulus := toNat_and_mask a w hw

/-! ## 128-bit limbs -/

/-- The number a pair of limbs stands for. -/
def val (lo hi : UInt64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

theorem add128_spec (alo ahi blo bhi : UInt64) :
    val (add128 alo ahi blo bhi).1 (add128 alo ahi blo bhi).2 =
      binNat .add .w128 (val alo ahi) (val blo bhi) := by
  simp only [add128, binNat, val, modulus_eq, W.bits]
  have := alo.toNat_lt; have := blo.toNat_lt; have := ahi.toNat_lt; have := bhi.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, b2u_toNat]
  by_cases h : alo.toNat + blo.toNat < 2 ^ 64
  · have hc : ¬ (alo + blo < alo) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h]; omega
    simp only [hc, decide_false, Bool.toNat_false, Nat.mod_eq_of_lt h]
    omega
  · have hc : alo + blo < alo := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega
    simp only [hc, decide_true, Bool.toNat_true]
    omega

theorem sub128_spec (alo ahi blo bhi : UInt64) :
    val (sub128 alo ahi blo bhi).1 (sub128 alo ahi blo bhi).2 =
      binNat .sub .w128 (val alo ahi) (val blo bhi) := by
  simp only [sub128, binNat, val, modulus_eq, W.bits]
  have := alo.toNat_lt; have := blo.toNat_lt; have := ahi.toNat_lt; have := bhi.toNat_lt
  rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_sub, b2u_toNat]
  by_cases h : alo.toNat < blo.toNat
  · have hc : alo < blo := UInt64.lt_iff_toNat_lt.2 h
    simp only [hc, decide_true, Bool.toNat_true]
    omega
  · have hc : ¬ alo < blo := fun x => h (UInt64.lt_iff_toNat_lt.1 x)
    simp only [hc, decide_false, Bool.toNat_false]
    omega

theorem mul128_spec (alo ahi blo bhi : UInt64) :
    val (mul128 alo ahi blo bhi).1 (mul128 alo ahi blo bhi).2 =
      binNat .mul .w128 (val alo ahi) (val blo bhi) := by
  simp only [mul128, binNat, val, modulus_eq, W.bits]
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_mul,
    mulhi64_spec]
  have e : (ahi.toNat * 2 ^ 64 + alo.toNat) * (bhi.toNat * 2 ^ 64 + blo.toNat) =
      ahi.toNat * bhi.toNat * 2 ^ 128 + (alo.toNat * bhi.toNat + ahi.toNat * blo.toNat) * 2 ^ 64
        + alo.toNat * blo.toNat := by grind
  rw [e]
  have hl : alo.toNat * blo.toNat =
      alo.toNat * blo.toNat / 2 ^ 64 * 2 ^ 64 + alo.toNat * blo.toNat % 2 ^ 64 :=
    (Nat.div_add_mod' _ _).symm
  generalize alo.toNat * blo.toNat = p00 at *
  generalize alo.toNat * bhi.toNat = p01 at *
  generalize ahi.toNat * blo.toNat = p10 at *
  generalize ahi.toNat * bhi.toNat = p11 at *
  omega

/-! ## `addCarry` / `subBorrow` at 64 bits -/

theorem adcU_spec (a b c : UInt64) (hc : c.toNat ≤ 1) :
    (adcU 64 a b c).1.toNat = (a.toNat + b.toNat + c.toNat) % 2 ^ 64 ∧
    (adcU 64 a b c).2.toNat = (if a.toNat + b.toNat + c.toNat ≥ 2 ^ 64 then 1 else 0) := by
  simp only [adcU, beq_self_eq_true, ite_true]
  have := a.toNat_lt; have := b.toNat_lt
  refine ⟨?_, ?_⟩
  · rw [UInt64.toNat_add, UInt64.toNat_add]; omega
  · rw [b2u_toNat]
    by_cases h : a.toNat + b.toNat < 2 ^ 64
    · have h1 : ¬ (a + b < a) := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h]; omega
      by_cases h2 : a.toNat + b.toNat + c.toNat < 2 ^ 64
      · have : ¬ (a + b + c < a + b) := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add,
            Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h2]; omega
        simp [h1, this]; omega
      · have : a + b + c < a + b := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add,
            Nat.mod_eq_of_lt h]; omega
        simp [h1, this]; omega
    · have h1 : a + b < a := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega
      simp [h1]; omega

theorem sbbU_spec (a b c : UInt64) (hc : c.toNat ≤ 1) :
    (sbbU 64 a b c).1.toNat = (a.toNat + 2 * 2 ^ 64 - b.toNat - c.toNat) % 2 ^ 64 ∧
    (sbbU 64 a b c).2.toNat = (if a.toNat < b.toNat + c.toNat then 1 else 0) := by
  simp only [sbbU, beq_self_eq_true, ite_true]
  have := a.toNat_lt; have := b.toNat_lt
  refine ⟨?_, ?_⟩
  · rw [UInt64.toNat_sub, UInt64.toNat_sub]; omega
  · rw [b2u_toNat]
    by_cases h : a.toNat < b.toNat
    · have : a < b := UInt64.lt_iff_toNat_lt.2 h
      simp [this]; omega
    · have h1 : ¬ a < b := fun x => h (UInt64.lt_iff_toNat_lt.1 x)
      have e : (a - b).toNat = a.toNat - b.toNat := by rw [UInt64.toNat_sub]; omega
      by_cases h2 : a.toNat - b.toNat < c.toNat
      · have : a - b < c := by rw [UInt64.lt_iff_toNat_lt, e]; exact h2
        simp [h1, this]; omega
      · have : ¬ a - b < c := by rw [UInt64.lt_iff_toNat_lt, e]; exact h2
        simp [h1, this]; omega

end Clever.Flow.InterpFastProofs
