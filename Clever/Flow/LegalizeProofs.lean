import Clever.Flow.LegalizeLimb
import Clever.Flow.Interp

/-!
# Clever.Flow.LegalizeProofs — the U128 → U64-pair rewrites are correct

`Clever/Flow/LegalizeLimb.lean` defines the pair algorithms once, over abstract limb
operations; the compiler runs them with operations that emit Flow instructions
(`Legalize.limbOps`). Here the same definitions are run with `bvOps`, where each operation is
the `BitVec` function for that instruction at the wasm widths (limb `bv 64`, comparison
result `bv 32`), and each is proved equal to the 128-bit operation it replaces:

| rewrite | theorem | statement (`join (lo, hi) = hi·2^64 + lo`) |
|---|---|---|
| `add` | `pairAdd_correct` | `join (pairAdd a b) = join a + join b` |
| `sub` | `pairSub_correct` | `join (pairSub a b) = join a - join b` |
| `mul` | `pairMul_correct` | `join (pairMul mulhi a b) = join a * join b`, for any `mulhi` meeting `mulhiSpec` |
| `mulhiU 64` | `mulhiShort_correct`, `mulhiSum_correct` | both expansions `= ⌊a·b / 2^64⌋` (`mulhiSpec`) |
| `shl`, `lshr` | `pairShl_correct`, `pairShr_correct` | `= join a <<< n`, `>>> n` for `n < 128` |
| `eq ne ult ule ugt uge` | `pairCmp_correct` | `= 1` if the 128-bit comparison holds, else `0` |
| `and or xor` | `pairBitwise_correct` | per limb `= join a op join b` |
| narrow `add sub mul shl` | `narrow_masked` | op at 32 bits, then `and` mask `=` op at the width |
| narrow `udiv urem and or xor lshr`, comparisons | `narrow_unmasked` | op at 32 bits `=` op at the width (divisor ≠ 0) |
| narrow `mulhiU` | `narrow_mulhi` | 32-bit `mul` then `lshr` by the width |
| narrow `not` | `narrow_not` | `xor` with the mask `= notNat` |
| `mulhiU 32` (wasm) | `mulhi32_correct` | 64-bit product of the zero-extended operands `>> 32`, truncated |

Section "Agreement with the interpreter" proves that every operation of `bvOps`, and every
128-bit operation on the right-hand sides, is `Interp.binNat` (the reference semantics of
`Inst.bin`) on the values' `toNat`.

All proofs are by decomposition (`omega` over `toNat`, `grind` for the two polynomial
identities, bit extensionality for the shifts); none uses `bv_decide`, and
`proofs/check.sh` audits that they depend only on `propext`, `Classical.choice`,
`Quot.sound`.

Section "The `w32` limb width" repeats the pair lemmas for the JS target's second pass
(SPEC-v3 §11.1: limb `bv 32`, the same `LegalizeLimb` definitions): `pairAdd32_correct`,
`pairSub32_correct`, `pairMul32_correct`, `mulhiShort32_correct`, `mulhiSum32_correct`,
`pairShl32_correct`, `pairShr32_correct`, `pairCmp32_correct`, `pairBitwise32_correct`,
and the agreement of `bvOps32` with `Interp.binNat` at `w32`.

**Not proved here** (see `docs/guides/PROOF_STATUS.md`): that the instruction sequence emitted through
`Legalize.limbOps` evaluates, in the interpreter, to what `bvOps` computes (temps are
single-assignment and `ite2L` writes both slots on both arms, but that is argued, not
proved); rotates, division, the 4-limb high product (`mulhiU 64` on w32),
narrow rotates, width conversions, loads/stores and calls.
-/

namespace Clever.Flow.Legalize.Proofs
open Clever.Flow.Legalize

/-- A comparison result: the `bv 32` value 0 or 1. -/
def ofB (b : Bool) : BitVec 32 := if b then 1#32 else 0#32

/-- The limb operations of the wasm configuration (limb `bv 64`, booleans `bv 32`) as
bitvector functions. -/
def bvOps : LimbOps Id (BitVec 64) (BitVec 32) where
  bits := 64
  const n := BitVec.ofNat 64 n
  same a b := a == b
  add a b := a + b
  sub a b := a - b
  mul a b := a * b
  and a b := a &&& b
  or a b := a ||| b
  shl a n := a <<< n.toNat
  lshr a n := a >>> n.toNat
  eq a b := ofB (a == b)
  ne a b := ofB (a != b)
  ult a b := ofB (a.ult b)
  ule a b := ofB (a.ule b)
  band a b := a &&& b
  bor a b := a ||| b
  ofBool c := c.setWidth 64
  ite2 c t e := if c != 0#32 then t else e

/-- The pair `(lo, hi)` as the 128-bit value `hi·2^64 + lo`. -/
def join (p : BitVec 64 × BitVec 64) : BitVec 128 :=
  (p.2.setWidth 128 <<< 64) ||| p.1.setWidth 128

theorem join_toNat (p : BitVec 64 × BitVec 64) :
    (join p).toNat = p.2.toNat * 18446744073709551616 + p.1.toNat := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold join
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (a := p.2.toNat) (by omega), Nat.mod_eq_of_lt (a := p.1.toNat) (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega),
    ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]

theorem ofB_zext (c : Bool) : ((ofB c).setWidth 64).toNat = if c then 1 else 0 := by
  cases c <;> rfl

theorem pairAdd_correct (a b : BitVec 64 × BitVec 64) :
    join (Limb.pairAdd bvOps a b) = join a + join b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, join_toNat, join_toNat, join_toNat]
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  have h3 := b.1.isLt
  have h4 := b.2.isLt
  simp only [Limb.pairAdd, bvOps, bind, pure, BitVec.ult, BitVec.toNat_add, ofB_zext]
  split <;> simp only [decide_eq_true_eq, Nat.reducePow] at * <;> omega

theorem pairSub_correct (a b : BitVec 64 × BitVec 64) :
    join (Limb.pairSub bvOps a b) = join a - join b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, join_toNat, join_toNat, join_toNat]
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  have h3 := b.1.isLt
  have h4 := b.2.isLt
  simp only [Limb.pairSub, bvOps, bind, pure, BitVec.ult, BitVec.toNat_sub, ofB_zext]
  split <;> simp only [decide_eq_true_eq, Nat.reducePow] at * <;> omega

/-! ### High limb of a limb product -/

theorem and_mask32 (x : Nat) : x &&& 4294967295 = x % 4294967296 :=
  Nat.and_two_pow_sub_one_eq_mod x 32

theorem shr32 (x : Nat) : x >>> 32 = x / 4294967296 := Nat.shiftRight_eq_div_pow x 32

/-- `(ah·2^32 + al)·(bh·2^32 + bl)` by columns. -/
theorem expand32 (ah al bh bl : Nat) :
    (ah * 4294967296 + al) * (bh * 4294967296 + bl)
      = (ah * bh) * 18446744073709551616 + (ah * bl + al * bh) * 4294967296 + al * bl := by
  grind

theorem split32 (x : Nat) : x / 4294967296 * 4294967296 + x % 4294967296 = x := by omega

/-- The two-step middle column (`Limb.mulhiShort`) over `Nat`: `ll lh hl hh` are the four
half-limb products. -/
theorem mulhiShort_nat (al ah bl bh ll lh hl hh : Nat)
    (h1 : al < 4294967296) (h2 : ah < 4294967296) (h3 : bl < 4294967296) (h4 : bh < 4294967296)
    (ell : ll = al * bl) (elh : lh = al * bh) (ehl : hl = ah * bl) (ehh : hh = ah * bh) :
    ((hh % 18446744073709551616 +
        ((hl % 18446744073709551616 + (ll % 18446744073709551616) / 4294967296)
          % 18446744073709551616) / 4294967296) % 18446744073709551616 +
      ((lh % 18446744073709551616 +
          ((hl % 18446744073709551616 + (ll % 18446744073709551616) / 4294967296)
            % 18446744073709551616) % 4294967296) % 18446744073709551616) / 4294967296)
        % 18446744073709551616
      = (ah * 4294967296 + al) * (bh * 4294967296 + bl) / 18446744073709551616
          % 18446744073709551616 := by
  have b1 : al * bl ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : al * bh ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have b3 : ah * bl ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have b4 : ah * bh ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  rw [expand32, ← ell, ← elh, ← ehl, ← ehh]
  rw [← ell] at b1; rw [← elh] at b2; rw [← ehl] at b3; rw [← ehh] at b4
  omega

/-- All four partial halves summed separately (`Limb.mulhiSum`) over `Nat`. -/
theorem mulhiSum_nat (al ah bl bh ll lh hl hh : Nat)
    (h1 : al < 4294967296) (h2 : ah < 4294967296) (h3 : bl < 4294967296) (h4 : bh < 4294967296)
    (ell : ll = al * bl) (elh : lh = al * bh) (ehl : hl = ah * bl) (ehh : hh = ah * bh) :
    (((hh % 18446744073709551616 + lh % 18446744073709551616 / 4294967296) % 18446744073709551616 +
          hl % 18446744073709551616 / 4294967296) % 18446744073709551616 +
        ((ll % 18446744073709551616 / 4294967296 + lh % 18446744073709551616 % 4294967296)
              % 18446744073709551616 + hl % 18446744073709551616 % 4294967296)
            % 18446744073709551616 / 4294967296) % 18446744073709551616
      = (ah * 4294967296 + al) * (bh * 4294967296 + bl) / 18446744073709551616
          % 18446744073709551616 := by
  have b1 : al * bl ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : al * bh ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have b3 : ah * bl ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have b4 : ah * bh ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  rw [expand32, ← ell, ← elh, ← ehl, ← ehh]
  rw [← ell] at b1; rw [← elh] at b2; rw [← ehl] at b3; rw [← ehh] at b4
  omega

/-- The high limb of the 128-bit product of two limbs: what `mulhiU 64` computes. -/
def mulhiSpec (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (a.toNat * b.toNat / 18446744073709551616)

theorem mulhiShort_correct (a b : BitVec 64) : Limb.mulhiShort bvOps a b = mulhiSpec a b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hb : b.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have ha' : a.toNat / 4294967296 < 4294967296 := by have := a.isLt; omega
  have hb' : b.toNat / 4294967296 < 4294967296 := by have := b.isLt; omega
  by_cases hab : a = b
  · subst hab
    simp only [Limb.mulhiShort, mulhiSpec, bvOps, bind, pure, beq_self_eq_true, ite_true,
      BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
      and_mask32, shr32]
    have h := mulhiShort_nat _ _ _ _ _ _ _ _ ha ha' ha ha' rfl rfl (Nat.mul_comm _ _) rfl
    rw [split32] at h
    exact h
  · simp only [Limb.mulhiShort, mulhiSpec, bvOps, bind, pure, hab, beq_iff_eq, ite_false,
      BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
      and_mask32, shr32]
    have h := mulhiShort_nat _ _ _ _ _ _ _ _ ha ha' hb hb' rfl rfl rfl rfl
    rw [split32, split32] at h
    exact h

theorem mulhiSum_correct (a b : BitVec 64) : Limb.mulhiSum bvOps a b = mulhiSpec a b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hb : b.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have ha' : a.toNat / 4294967296 < 4294967296 := by have := a.isLt; omega
  have hb' : b.toNat / 4294967296 < 4294967296 := by have := b.isLt; omega
  simp only [Limb.mulhiSum, mulhiSpec, bvOps, bind,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
    and_mask32, shr32]
  have h := mulhiSum_nat _ _ _ _ _ _ _ _ ha ha' hb hb' rfl rfl rfl rfl
  rw [split32, split32] at h
  exact h

/-! ### Multiplication -/

theorem expand64 (a1 a0 b1 b0 : Nat) :
    (a1 * 18446744073709551616 + a0) * (b1 * 18446744073709551616 + b0)
      = (a1 * b1) * 340282366920938463463374607431768211456
        + (a1 * b0 + a0 * b1) * 18446744073709551616 + a0 * b0 := by
  grind

/-- `mul` on pairs, for any `mulhi` that computes the high limb of a limb product (the
primitive `mulhiU 64`, `Limb.mulhiShort` or `Limb.mulhiSum`). -/
theorem pairMul_correct (mh : BitVec 64 → BitVec 64 → Id (BitVec 64))
    (hmh : ∀ x y, mh x y = mulhiSpec x y) (a b : BitVec 64 × BitVec 64) :
    join (Limb.pairMul bvOps mh a b) = join a * join b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, join_toNat, join_toNat, join_toNat]
  have h1 := a.1.isLt
  have h3 := b.1.isLt
  have b0 : a.1.toNat * b.1.toNat ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [Limb.pairMul, bvOps, bind, pure, hmh, mulhiSpec, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.reducePow]
  rw [expand64]
  generalize a.1.toNat * b.1.toNat = p00 at *
  generalize a.1.toNat * b.2.toNat = p01 at *
  generalize a.2.toNat * b.1.toNat = p10 at *
  generalize a.2.toNat * b.2.toNat = p11 at *
  omega

/-! ### Comparisons -/

/-- The comparison `op` on 128-bit values. -/
def cmpSpec (op : Cmp) (x y : BitVec 128) : Bool :=
  match op with
  | .eq => x == y
  | .ne => x != y
  | .ult => x.ult y
  | .ule => x.ule y
  | .ugt => y.ult x
  | .uge => y.ule x

theorem ofB_and (x y : Bool) : ofB x &&& ofB y = ofB (x && y) := by
  cases x <;> cases y <;> rfl

theorem ofB_or (x y : Bool) : ofB x ||| ofB y = ofB (x || y) := by
  cases x <;> cases y <;> rfl

theorem join_eq_iff (a b : BitVec 64 × BitVec 64) :
    join a = join b ↔ a.1 = b.1 ∧ a.2 = b.2 := by
  have h1 := a.1.isLt
  have h3 := b.1.isLt
  rw [← BitVec.toNat_inj, join_toNat, join_toNat, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  omega

theorem pairLess_correct (orEq : Bool) (a b : BitVec 64 × BitVec 64) :
    Limb.pairLess bvOps orEq a b
      = ofB (if orEq then (join a).ule (join b) else (join a).ult (join b)) := by
  have h1 := a.1.isLt
  have h3 := b.1.isLt
  cases orEq <;>
    simp only [Limb.pairLess, bvOps, bind, ofB_and, ofB_or, ite_true, ite_false,
      Bool.false_eq_true] <;>
    congr 1 <;> rw [Bool.eq_iff_iff] <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, BitVec.ult, BitVec.ule,
      decide_eq_true_eq, join_toNat, ← BitVec.toNat_inj] <;>
    omega

theorem pairCmp_correct (op : Cmp) (a b : BitVec 64 × BitVec 64) :
    Limb.pairCmp bvOps op a b = ofB (cmpSpec op (join a) (join b)) := by
  cases op
  · simp only [Limb.pairCmp, bvOps, bind, ofB_and, cmpSpec]
    congr 1; rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, join_eq_iff]
  · simp only [Limb.pairCmp, bvOps, bind, ofB_or, cmpSpec]
    congr 1; rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, join_eq_iff]
    by_cases h : a.1 = b.1 <;> simp [h]
  all_goals simp only [Limb.pairCmp, pairLess_correct, cmpSpec, ite_true, ite_false,
    Bool.false_eq_true]

/-! ### Shifts -/

/-! The four shapes a pair shift takes, for a shift amount `k : Nat`. Proved bit by bit:
bit `i` of each side is a bit of `lo` or `hi` at an index that `omega` shows equal. -/

set_option linter.unusedSimpArgs false

theorem dec_true (p : Prop) [Decidable p] (h : p) : decide p = true := by simp [h]
theorem dec_false (p : Prop) [Decidable p] (h : ¬p) : decide p = false := by simp [h]
theorem lsb_ge (x : BitVec 64) (i : Nat) (h : 64 ≤ i) : x.getLsbD i = false := BitVec.getLsbD_of_ge x i h
theorem lsb_congr (x : BitVec 64) (i j : Nat) (h : i = j) : x.getLsbD i = x.getLsbD j := by rw [h]

theorem shl_small (lo hi : BitVec 64) (k : Nat) (h0 : k ≠ 0) (hk : k < 64) :
    join (lo <<< k, hi <<< k ||| lo >>> (64 - k)) = join (lo, hi) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [join, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  by_cases c1 : i < 64 <;> by_cases c2 : i < k <;> by_cases c3 : i - k < 64 <;>
    simp (disch := omega) only [dec_true, dec_false, lsb_ge, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_true, Bool.not_false] <;>
    first
    | done
    | (apply lsb_congr; omega)

theorem shl_big (lo hi : BitVec 64) (k : Nat) (h0 : 64 ≤ k) (hk : k < 128) :
    join (0#64, lo <<< (k - 64)) = join (lo, hi) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [join, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  by_cases c1 : i < 64 <;> by_cases c2 : i < k <;> by_cases c3 : i - k < 64 <;>
    simp (disch := omega) only [dec_true, dec_false, lsb_ge, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_true, Bool.not_false] <;>
    first
    | done
    | (apply lsb_congr; omega)

theorem shr_small (lo hi : BitVec 64) (k : Nat) (_h0 : k ≠ 0) (hk : k < 64) :
    join (lo >>> k ||| hi <<< (64 - k), hi >>> k) = join (lo, hi) >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [join, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  by_cases c1 : i < 64 <;> by_cases c2 : k + i < 64 <;> by_cases c3 : k + i < 128 <;>
    simp (disch := omega) only [dec_true, dec_false, lsb_ge, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_true, Bool.not_false] <;>
    first
    | done
    | (apply lsb_congr; omega)

theorem shr_big (lo hi : BitVec 64) (k : Nat) (h0 : 64 ≤ k) (hk : k < 128) :
    join (hi >>> (k - 64), 0#64) = join (lo, hi) >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [join, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  by_cases c1 : i < 64 <;> by_cases c2 : k + i < 64 <;> by_cases c3 : k + i < 128 <;>
    simp (disch := omega) only [dec_true, dec_false, lsb_ge, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_true, Bool.not_false] <;>
    first
    | done
    | (apply lsb_congr; omega)

theorem sub64 (n : BitVec 64) (h : n.toNat ≤ 64) : (64#64 - n).toNat = 64 - n.toNat := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

theorem sub64' (n : BitVec 64) (h : 64 ≤ n.toNat) : (n - 64#64).toNat = n.toNat - 64 := by
  have := n.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

/-- `shl` on pairs, for an amount below 128 (the shift precondition; the rewrite reads only
the low limb `n` of the amount). -/
theorem pairShl_correct (a : BitVec 64 × BitVec 64) (n : BitVec 64) (hn : n.toNat < 128) :
    join (Limb.pairShift bvOps true a n) = join a <<< n.toNat := by
  by_cases hz : n = 0#64
  · subst hz
    simp [Limb.pairShift, bvOps, bind, pure, ofB]
  have hz' : n.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
  simp only [Limb.pairShift, bvOps, bind, pure, ofB]
  by_cases hs : n.toNat < 64
  · simp [hz, hs, BitVec.ult, sub64 n (by omega)]
    exact shl_small a.1 a.2 n.toNat hz' hs
  · simp [hz, hs, BitVec.ult, sub64' n (by omega)]
    exact shl_big a.1 a.2 n.toNat (by omega) hn

/-- `lshr` on pairs, for an amount below 128. -/
theorem pairShr_correct (a : BitVec 64 × BitVec 64) (n : BitVec 64) (hn : n.toNat < 128) :
    join (Limb.pairShift bvOps false a n) = join a >>> n.toNat := by
  by_cases hz : n = 0#64
  · subst hz
    simp [Limb.pairShift, bvOps, bind, pure, ofB]
  have hz' : n.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
  simp only [Limb.pairShift, bvOps, bind, pure, ofB]
  by_cases hs : n.toNat < 64
  · simp [hz, hs, BitVec.ult, sub64 n (by omega)]
    exact shr_small a.1 a.2 n.toNat hz' hs
  · simp [hz, hs, BitVec.ult, sub64' n (by omega)]
    exact shr_big a.1 a.2 n.toNat (by omega) hn

/-! ### Agreement with the interpreter

`Interp.binNat op w x y` is the reference meaning of `Inst.bin _ op w _ _` on in-range
values. Each limb operation of `bvOps` is that function at `w64` (booleans: `w32`), and
each 128-bit right-hand side above is that function at `w128`. -/

section Interp
open Clever.Flow (W BinOp)
open Clever.Flow.Interp (binNat)

theorem m64 : W.w64.modulus = 18446744073709551616 := by decide
theorem m128 : W.w128.modulus = 340282366920938463463374607431768211456 := by decide

theorem ofB_toNat (c : Bool) : (ofB c).toNat = c.toNat := by cases c <;> rfl

theorem shl_ge (x n w : Nat) (h : w ≤ n) : (x <<< n) % 2 ^ w = 0 := by
  rw [Nat.shiftLeft_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
  exact Nat.mul_mod_left _ _

theorem shr_ge (x n w : Nat) (hx : x < 2 ^ w) (h : w ≤ n) : x >>> n = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))

theorem limb_const (n : Nat) : (bvOps.const n).toNat = n % W.w64.modulus := by
  simp [bvOps, m64]

theorem limb_add (a b : BitVec 64) : (bvOps.add a b : BitVec 64).toNat = binNat .add .w64 a.toNat b.toNat := by
  simp [bvOps, binNat, m64]

theorem limb_sub (a b : BitVec 64) : (bvOps.sub a b : BitVec 64).toNat = binNat .sub .w64 a.toNat b.toNat := by
  have := a.isLt; have := b.isLt
  simp only [bvOps, binNat, m64, BitVec.toNat_sub, Nat.reducePow]
  omega

theorem limb_mul (a b : BitVec 64) : (bvOps.mul a b : BitVec 64).toNat = binNat .mul .w64 a.toNat b.toNat := by
  simp [bvOps, binNat, m64]

theorem limb_and (a b : BitVec 64) : (bvOps.and a b : BitVec 64).toNat = binNat .and .w64 a.toNat b.toNat := by
  simp [bvOps, binNat]

theorem limb_or (a b : BitVec 64) : (bvOps.or a b : BitVec 64).toNat = binNat .or .w64 a.toNat b.toNat := by
  simp [bvOps, binNat]

theorem limb_shl (a n : BitVec 64) : (bvOps.shl a n : BitVec 64).toNat = binNat .shl .w64 a.toNat n.toNat := by
  simp only [bvOps, binNat, m64, BitVec.toNat_shiftLeft]
  split
  · exact shl_ge _ _ 64 (by assumption)
  · rfl

theorem limb_lshr (a n : BitVec 64) : (bvOps.lshr a n : BitVec 64).toNat = binNat .lshr .w64 a.toNat n.toNat := by
  simp only [bvOps, binNat, BitVec.toNat_ushiftRight]
  split
  · exact shr_ge _ _ 64 a.isLt (by assumption)
  · rfl

theorem limb_mulhi (a b : BitVec 64) : (mulhiSpec a b).toNat = binNat .mulhiU .w64 a.toNat b.toNat := by
  simp [mulhiSpec, binNat, m64]

theorem limb_eq (a b : BitVec 64) : (bvOps.eq a b : BitVec 32).toNat = binNat .eq .w64 a.toNat b.toNat := by
  simp only [bvOps, binNat, ofB_toNat]; congr 1; rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj]

theorem limb_ne (a b : BitVec 64) : (bvOps.ne a b : BitVec 32).toNat = binNat .ne .w64 a.toNat b.toNat := by
  simp only [bvOps, binNat, ofB_toNat]; congr 1; rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj]

theorem limb_ult (a b : BitVec 64) : (bvOps.ult a b : BitVec 32).toNat = binNat .ult .w64 a.toNat b.toNat := by
  simp only [bvOps, binNat, ofB_toNat, BitVec.ult]

theorem limb_ule (a b : BitVec 64) : (bvOps.ule a b : BitVec 32).toNat = binNat .ule .w64 a.toNat b.toNat := by
  simp only [bvOps, binNat, ofB_toNat, BitVec.ule]

theorem bool_and (x y : BitVec 32) : (bvOps.band x y : BitVec 32).toNat = binNat .and .w32 x.toNat y.toNat := by
  simp [bvOps, binNat]

theorem bool_or (x y : BitVec 32) : (bvOps.bor x y : BitVec 32).toNat = binNat .or .w32 x.toNat y.toNat := by
  simp [bvOps, binNat]

/-- `zext 32 → 64` keeps the value. -/
theorem bool_zext (x : BitVec 32) : (bvOps.ofBool x : BitVec 64).toNat = x.toNat := by
  have := x.isLt
  simp only [bvOps, BitVec.toNat_setWidth]; omega

theorem wide_add (x y : BitVec 128) : (x + y).toNat = binNat .add .w128 x.toNat y.toNat := by
  simp [binNat, m128]

theorem wide_sub (x y : BitVec 128) : (x - y).toNat = binNat .sub .w128 x.toNat y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [binNat, m128, BitVec.toNat_sub, Nat.reducePow]
  omega

theorem wide_mul (x y : BitVec 128) : (x * y).toNat = binNat .mul .w128 x.toNat y.toNat := by
  simp [binNat, m128]

theorem wide_shl (x : BitVec 128) (n : Nat) : (x <<< n).toNat = binNat .shl .w128 x.toNat n := by
  simp only [binNat, m128, BitVec.toNat_shiftLeft]
  split
  · exact shl_ge _ _ 128 (by assumption)
  · rfl

theorem wide_lshr (x : BitVec 128) (n : Nat) : (x >>> n).toNat = binNat .lshr .w128 x.toNat n := by
  simp only [binNat, BitVec.toNat_ushiftRight]
  split
  · exact shr_ge _ _ 128 x.isLt (by assumption)
  · rfl

/-- The `BinOp` of a `Cmp` (inverse of `Cmp.ofBinOp?` in `Legalize`). -/
def Cmp.toBinOp : Cmp → BinOp
  | .eq => .eq | .ne => .ne | .ult => .ult | .ule => .ule | .ugt => .ugt | .uge => .uge

theorem wide_cmp (op : Cmp) (x y : BitVec 128) :
    (ofB (cmpSpec op x y)).toNat = binNat (Cmp.toBinOp op) .w128 x.toNat y.toNat := by
  cases op <;> simp only [cmpSpec, Cmp.toBinOp, binNat, ofB_toNat, BitVec.ult, BitVec.ule] <;>
    congr 1 <;> rw [Bool.eq_iff_iff] <;> simp [BitVec.toNat_inj] <;> omega

end Interp

/-! ## Narrow widths, `mulhiU 32`, pair bitwise ops (SPEC-v3 §6.2, stream `trust`)

The rewrites of `Legalize.narrowBin` (`bv 1/8/16` kept zero-extended in `bv 32`), the narrow
`not`, `nativeBin`'s `mulhiU 32` through a 64-bit product, and `pairBin`'s per-limb `and or
xor`, each stated against `Interp.binNat` / `Interp.notNat` (or `join`) like the lemmas
above. `Clever/Trust/Legalize.lean` names the lemma of every rewrite for the trust report.
-/

section Narrow
open Clever.Flow (W BinOp)
open Clever.Flow.Interp (binNat notNat)

theorem and_mask (x : Nat) (w : W) : x &&& w.mask = x % w.modulus := by
  simp only [W.mask, W.modulus]; exact Nat.and_two_pow_sub_one_eq_mod x _

/-- The widths `Legalize.narrowBin` keeps zero-extended in `bv 32` on wasm. -/
def Narrow (w : W) : Prop := w = .w1 ∨ w = .w8 ∨ w = .w16

theorem Narrow.bits_le {w : W} (hw : Narrow w) : w.bits < 32 := by
  rcases hw with rfl | rfl | rfl <;> decide

theorem w32_bits : W.w32.bits = 32 := rfl

theorem Narrow.mod_mod {w : W} (hw : Narrow w) (x : Nat) :
    x % W.w32.modulus % w.modulus = x % w.modulus := by
  apply Nat.mod_mod_of_dvd
  simp only [W.modulus]
  exact Nat.pow_dvd_pow 2 (by have := hw.bits_le; rw [w32_bits]; omega)

/-- `narrowBin` on `add sub mul shl`: the op at 32 bits, then `and` with the width's mask,
equals the op at the narrow width (the shift amount below the width, Lower's check). -/
theorem narrow_masked (op : BinOp) (w : W) (hw : Narrow w)
    (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl)
    (a b : Nat) (ha : a < w.modulus) (hb : b < w.modulus) (hs : op = .shl → b < w.bits) :
    binNat .and .w32 (binNat op .w32 a b) w.mask = binNat op w a b := by
  have hk := hw.bits_le
  rcases hop with rfl | rfl | rfl | rfl
  · simp only [binNat]; rw [and_mask, hw.mod_mod]
  · simp only [binNat]; rw [and_mask]
    rcases hw with rfl | rfl | rfl <;> simp only [W.modulus, W.bits, Nat.reducePow] at * <;> omega
  · simp only [binNat]; rw [and_mask, hw.mod_mod]
  · have hb' := hs rfl
    have h1 : ¬ (b ≥ W.w32.bits) := by rw [w32_bits]; omega
    have h2 : ¬ (b ≥ w.bits) := by omega
    simp only [binNat, if_neg h1, if_neg h2]
    rw [and_mask, hw.mod_mod]

/-- `narrowBin` on `udiv urem and or xor lshr` and the comparisons: the op at 32 bits on
the zero-extended operands, unmasked, equals the op at the narrow width (a divisor is
nonzero: Lower checks it before every division). -/
theorem narrow_unmasked (op : BinOp) (w : W) (hw : Narrow w)
    (hop : op = .udiv ∨ op = .urem ∨ op = .and ∨ op = .or ∨ op = .xor ∨ op = .lshr ∨
      op = .eq ∨ op = .ne ∨ op = .ult ∨ op = .ule ∨ op = .ugt ∨ op = .uge)
    (a b : Nat) (ha : a < w.modulus) (hd : op = .udiv → b ≠ 0) :
    binNat op .w32 a b = binNat op w a b := by
  have hk := hw.bits_le
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [binNat]
  · simp [hd rfl]
  · by_cases h1 : b ≥ w.bits
    · have h0 : a >>> b = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_eq_of_lt
        exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) h1)
      simp only [if_pos h1, h0]; split <;> rfl
    · have h2 : ¬ (b ≥ W.w32.bits) := by rw [w32_bits]; omega
      simp only [if_neg h1, if_neg h2]

/-- `narrowBin` on `mulhiU`: the 32-bit product of the zero-extended operands, shifted
right by the width. -/
theorem narrow_mulhi (w : W) (hw : Narrow w) (a b : Nat) (ha : a < w.modulus) (hb : b < w.modulus) :
    binNat .lshr .w32 (binNat .mul .w32 a b) w.bits = binNat .mulhiU w a b := by
  have hk := hw.bits_le
  have hab : a * b < w.modulus * w.modulus := Nat.mul_lt_mul'' ha hb
  have h1 : ¬ (w.bits ≥ W.w32.bits) := by rw [w32_bits]; omega
  simp only [binNat, if_neg h1]
  rw [Nat.shiftRight_eq_div_pow]
  rcases hw with rfl | rfl | rfl <;> simp only [W.modulus, W.bits, Nat.reducePow] at * <;>
    generalize a * b = p at * <;> omega

/-- `legInst` on a narrow `not`: `xor` with the width's mask. -/
theorem narrow_not (w : W) (a : Nat) (ha : a < w.modulus) :
    binNat .xor .w32 a w.mask = notNat w a := by
  simp only [binNat, notNat]
  rw [Nat.mod_eq_of_lt ha]
  have hlt : a < 2 ^ w.bits := ha
  have hx : (BitVec.ofNat w.bits a ^^^ BitVec.allOnes w.bits).toNat = a ^^^ w.mask := by
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_allOnes]
    rfl
  rw [← hx, BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rfl

/-- `nativeBin` on `mulhiU 32` (wasm): the 64-bit product of the zero-extended operands,
shifted right by 32 and truncated. -/
theorem mulhi32_correct (a b : Nat) (ha : a < W.w32.modulus) (hb : b < W.w32.modulus) :
    binNat .lshr .w64 (binNat .mul .w64 a b) 32 % W.w32.modulus = binNat .mulhiU .w32 a b := by
  have hab : a * b < W.w32.modulus * W.w32.modulus := Nat.mul_lt_mul'' ha hb
  have h1 : ¬ (32 ≥ W.w64.bits) := by decide
  simp only [binNat, if_neg h1]
  rw [Nat.shiftRight_eq_div_pow]
  simp only [W.modulus, W.bits, Nat.reducePow] at *
  generalize a * b = p at *; omega

theorem pairBitwise_correct (a b : BitVec 64 × BitVec 64) :
    join (a.1 &&& b.1, a.2 &&& b.2) = join a &&& join b ∧
    join (a.1 ||| b.1, a.2 ||| b.2) = join a ||| join b ∧
    join (a.1 ^^^ b.1, a.2 ^^^ b.2) = join a ^^^ join b := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [join, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth] <;>
    by_cases h : i < 64 <;> simp [h] <;>
    simp [BitVec.getLsbD_of_ge _ i (show 64 ≤ i by omega)]
end Narrow

/-! ## The `w32` limb width (SPEC-v3 §11.1, stream `js`)

The JS target's legalization runs the same `LegalizeLimb` definitions a second time with
32-bit limbs (`Legalize.w32Cfg`: a `bv 64` becomes a `(lo, hi) : bv 32` pair, comparison
results are `bv 32`). `bvOps32` is that configuration as bitvector functions, and each
rewrite is proved equal to the 64-bit operation it replaces, as above for 64-bit limbs. -/

section W32
open Clever.Flow (W BinOp)
open Clever.Flow.Interp (binNat)

/-- The limb operations of `w32Cfg` (limb `bv 32`, booleans `bv 32`) as bitvector functions. -/
def bvOps32 : LimbOps Id (BitVec 32) (BitVec 32) where
  bits := 32
  const n := BitVec.ofNat 32 n
  same a b := a == b
  add a b := a + b
  sub a b := a - b
  mul a b := a * b
  and a b := a &&& b
  or a b := a ||| b
  shl a n := a <<< n.toNat
  lshr a n := a >>> n.toNat
  eq a b := ofB (a == b)
  ne a b := ofB (a != b)
  ult a b := ofB (a.ult b)
  ule a b := ofB (a.ule b)
  band a b := a &&& b
  bor a b := a ||| b
  ofBool c := c
  ite2 c t e := if c != 0#32 then t else e

/-- The pair `(lo, hi)` as the 64-bit value `hi·2^32 + lo`. -/
def join32 (p : BitVec 32 × BitVec 32) : BitVec 64 :=
  (p.2.setWidth 64 <<< 32) ||| p.1.setWidth 64

theorem join32_toNat (p : BitVec 32 × BitVec 32) :
    (join32 p).toNat = p.2.toNat * 4294967296 + p.1.toNat := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold join32
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (a := p.2.toNat) (by omega), Nat.mod_eq_of_lt (a := p.1.toNat) (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega),
    ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]

theorem ofB_toNat32 (c : Bool) : (ofB c).toNat = if c then 1 else 0 := by
  cases c <;> rfl

theorem pairAdd32_correct (a b : BitVec 32 × BitVec 32) :
    join32 (Limb.pairAdd bvOps32 a b) = join32 a + join32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, join32_toNat, join32_toNat, join32_toNat]
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  have h3 := b.1.isLt
  have h4 := b.2.isLt
  simp only [Limb.pairAdd, bvOps32, bind, pure, BitVec.ult, BitVec.toNat_add, ofB_toNat32]
  split <;> simp only [decide_eq_true_eq, Nat.reducePow] at * <;> omega

theorem pairSub32_correct (a b : BitVec 32 × BitVec 32) :
    join32 (Limb.pairSub bvOps32 a b) = join32 a - join32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, join32_toNat, join32_toNat, join32_toNat]
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  have h3 := b.1.isLt
  have h4 := b.2.isLt
  simp only [Limb.pairSub, bvOps32, bind, pure, BitVec.ult, BitVec.toNat_sub, ofB_toNat32]
  split <;> simp only [decide_eq_true_eq, Nat.reducePow] at * <;> omega

/-! ### High limb of a 32-bit limb product (16-bit halves) -/

theorem and_mask16 (x : Nat) : x &&& 65535 = x % 65536 :=
  Nat.and_two_pow_sub_one_eq_mod x 16

theorem shr16 (x : Nat) : x >>> 16 = x / 65536 := Nat.shiftRight_eq_div_pow x 16

theorem expand16 (ah al bh bl : Nat) :
    (ah * 65536 + al) * (bh * 65536 + bl)
      = (ah * bh) * 4294967296 + (ah * bl + al * bh) * 65536 + al * bl := by
  grind

theorem split16 (x : Nat) : x / 65536 * 65536 + x % 65536 = x := by omega

theorem mulhiShort32_nat (al ah bl bh ll lh hl hh : Nat)
    (h1 : al < 65536) (h2 : ah < 65536) (h3 : bl < 65536) (h4 : bh < 65536)
    (ell : ll = al * bl) (elh : lh = al * bh) (ehl : hl = ah * bl) (ehh : hh = ah * bh) :
    ((hh % 4294967296 +
        ((hl % 4294967296 + (ll % 4294967296) / 65536) % 4294967296) / 65536) % 4294967296 +
      ((lh % 4294967296 +
          ((hl % 4294967296 + (ll % 4294967296) / 65536) % 4294967296) % 65536) % 4294967296) / 65536)
        % 4294967296
      = (ah * 65536 + al) * (bh * 65536 + bl) / 4294967296 % 4294967296 := by
  have b1 : al * bl ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : al * bh ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have b3 : ah * bl ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have b4 : ah * bh ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  rw [expand16, ← ell, ← elh, ← ehl, ← ehh]
  rw [← ell] at b1; rw [← elh] at b2; rw [← ehl] at b3; rw [← ehh] at b4
  omega

theorem mulhiSum32_nat (al ah bl bh ll lh hl hh : Nat)
    (h1 : al < 65536) (h2 : ah < 65536) (h3 : bl < 65536) (h4 : bh < 65536)
    (ell : ll = al * bl) (elh : lh = al * bh) (ehl : hl = ah * bl) (ehh : hh = ah * bh) :
    (((hh % 4294967296 + lh % 4294967296 / 65536) % 4294967296 +
          hl % 4294967296 / 65536) % 4294967296 +
        ((ll % 4294967296 / 65536 + lh % 4294967296 % 65536)
              % 4294967296 + hl % 4294967296 % 65536)
            % 4294967296 / 65536) % 4294967296
      = (ah * 65536 + al) * (bh * 65536 + bl) / 4294967296 % 4294967296 := by
  have b1 : al * bl ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : al * bh ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have b3 : ah * bl ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have b4 : ah * bh ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  rw [expand16, ← ell, ← elh, ← ehl, ← ehh]
  rw [← ell] at b1; rw [← elh] at b2; rw [← ehl] at b3; rw [← ehh] at b4
  omega

/-- The high limb of the 64-bit product of two 32-bit limbs: what `mulhiU 32` computes. -/
def mulhiSpec32 (a b : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (a.toNat * b.toNat / 4294967296)

theorem mulhiShort32_correct (a b : BitVec 32) :
    Limb.mulhiShort bvOps32 a b = mulhiSpec32 a b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hb : b.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have ha' : a.toNat / 65536 < 65536 := by have := a.isLt; omega
  have hb' : b.toNat / 65536 < 65536 := by have := b.isLt; omega
  by_cases hab : a = b
  · subst hab
    simp only [Limb.mulhiShort, mulhiSpec32, bvOps32, bind, pure, beq_self_eq_true, ite_true,
      BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
      and_mask16, shr16]
    have h := mulhiShort32_nat _ _ _ _ _ _ _ _ ha ha' ha ha' rfl rfl (Nat.mul_comm _ _) rfl
    rw [split16] at h
    exact h
  · simp only [Limb.mulhiShort, mulhiSpec32, bvOps32, bind, pure, hab, beq_iff_eq, ite_false,
      BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
      and_mask16, shr16]
    have h := mulhiShort32_nat _ _ _ _ _ _ _ _ ha ha' hb hb' rfl rfl rfl rfl
    rw [split16, split16] at h
    exact h

theorem mulhiSum32_correct (a b : BitVec 32) : Limb.mulhiSum bvOps32 a b = mulhiSpec32 a b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hb : b.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have ha' : a.toNat / 65536 < 65536 := by have := a.isLt; omega
  have hb' : b.toNat / 65536 < 65536 := by have := b.isLt; omega
  simp only [Limb.mulhiSum, mulhiSpec32, bvOps32, bind,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
    and_mask16, shr16]
  have h := mulhiSum32_nat _ _ _ _ _ _ _ _ ha ha' hb hb' rfl rfl rfl rfl
  rw [split16, split16] at h
  exact h

/-! ### Multiplication -/

theorem expand32' (a1 a0 b1 b0 : Nat) :
    (a1 * 4294967296 + a0) * (b1 * 4294967296 + b0)
      = (a1 * b1) * 18446744073709551616 + (a1 * b0 + a0 * b1) * 4294967296 + a0 * b0 := by
  grind

/-- `mul` on 32-bit-limb pairs, for any `mulhi` that computes the high limb of a limb
product (`Limb.mulhiShort` or `Limb.mulhiSum` at 16-bit halves). -/
theorem pairMul32_correct (mh : BitVec 32 → BitVec 32 → Id (BitVec 32))
    (hmh : ∀ x y, mh x y = mulhiSpec32 x y) (a b : BitVec 32 × BitVec 32) :
    join32 (Limb.pairMul bvOps32 mh a b) = join32 a * join32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, join32_toNat, join32_toNat, join32_toNat]
  have h1 := a.1.isLt
  have h3 := b.1.isLt
  have b0 : a.1.toNat * b.1.toNat ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [Limb.pairMul, bvOps32, bind, pure, hmh, mulhiSpec32, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow]
  rw [expand32']
  generalize a.1.toNat * b.1.toNat = p00 at *
  generalize a.1.toNat * b.2.toNat = p01 at *
  generalize a.2.toNat * b.1.toNat = p10 at *
  generalize a.2.toNat * b.2.toNat = p11 at *
  omega

/-! ### Comparisons -/

/-- The comparison `op` on 64-bit values. -/
def cmpSpec64 (op : Cmp) (x y : BitVec 64) : Bool :=
  match op with
  | .eq => x == y
  | .ne => x != y
  | .ult => x.ult y
  | .ule => x.ule y
  | .ugt => y.ult x
  | .uge => y.ule x

theorem join32_eq_iff (a b : BitVec 32 × BitVec 32) :
    join32 a = join32 b ↔ a.1 = b.1 ∧ a.2 = b.2 := by
  have h1 := a.1.isLt
  have h3 := b.1.isLt
  rw [← BitVec.toNat_inj, join32_toNat, join32_toNat, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  omega

theorem pairLess32_correct (orEq : Bool) (a b : BitVec 32 × BitVec 32) :
    Limb.pairLess bvOps32 orEq a b
      = ofB (if orEq then (join32 a).ule (join32 b) else (join32 a).ult (join32 b)) := by
  have h1 := a.1.isLt
  have h3 := b.1.isLt
  cases orEq <;>
    simp only [Limb.pairLess, bvOps32, bind, ofB_and, ofB_or, ite_true, ite_false,
      Bool.false_eq_true] <;>
    congr 1 <;> rw [Bool.eq_iff_iff] <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, BitVec.ult, BitVec.ule,
      decide_eq_true_eq, join32_toNat, ← BitVec.toNat_inj] <;>
    omega

theorem pairCmp32_correct (op : Cmp) (a b : BitVec 32 × BitVec 32) :
    Limb.pairCmp bvOps32 op a b = ofB (cmpSpec64 op (join32 a) (join32 b)) := by
  cases op
  · simp only [Limb.pairCmp, bvOps32, bind, ofB_and, cmpSpec64]
    congr 1; rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, join32_eq_iff]
  · simp only [Limb.pairCmp, bvOps32, bind, ofB_or, cmpSpec64]
    congr 1; rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, join32_eq_iff]
    by_cases h : a.1 = b.1 <;> simp [h]
  all_goals simp only [Limb.pairCmp, pairLess32_correct, cmpSpec64, ite_true, ite_false,
    Bool.false_eq_true]

/-! ### Shifts -/

set_option linter.unusedSimpArgs false

theorem lsb_ge32 (x : BitVec 32) (i : Nat) (h : 32 ≤ i) : x.getLsbD i = false :=
  BitVec.getLsbD_of_ge x i h
theorem lsb_congr32 (x : BitVec 32) (i j : Nat) (h : i = j) : x.getLsbD i = x.getLsbD j := by
  rw [h]

theorem shl32_small (lo hi : BitVec 32) (k : Nat) (h0 : k ≠ 0) (hk : k < 32) :
    join32 (lo <<< k, hi <<< k ||| lo >>> (32 - k)) = join32 (lo, hi) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [join32, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.false_or]
  by_cases c1 : i < 32 <;> by_cases c2 : i < k <;> by_cases c3 : i - k < 32 <;>
    simp (disch := omega) only [dec_true, dec_false, lsb_ge32, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_true,
      Bool.not_false] <;>
    first
    | done
    | (apply lsb_congr32; omega)

theorem shl32_big (lo hi : BitVec 32) (k : Nat) (h0 : 32 ≤ k) (hk : k < 64) :
    join32 (0#32, lo <<< (k - 32)) = join32 (lo, hi) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [join32, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.false_or]
  by_cases c1 : i < 32 <;> by_cases c2 : i < k <;> by_cases c3 : i - k < 32 <;>
    simp (disch := omega) only [dec_true, dec_false, lsb_ge32, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_true,
      Bool.not_false] <;>
    first
    | done
    | (apply lsb_congr32; omega)

theorem shr32_small (lo hi : BitVec 32) (k : Nat) (_h0 : k ≠ 0) (hk : k < 32) :
    join32 (lo >>> k ||| hi <<< (32 - k), hi >>> k) = join32 (lo, hi) >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [join32, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.false_or]
  by_cases c1 : i < 32 <;> by_cases c2 : k + i < 32 <;> by_cases c3 : k + i < 64 <;>
    simp (disch := omega) only [dec_true, dec_false, lsb_ge32, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_true,
      Bool.not_false] <;>
    first
    | done
    | (apply lsb_congr32; omega)

theorem shr32_big (lo hi : BitVec 32) (k : Nat) (h0 : 32 ≤ k) (hk : k < 64) :
    join32 (hi >>> (k - 32), 0#32) = join32 (lo, hi) >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [join32, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.false_or]
  by_cases c1 : i < 32 <;> by_cases c2 : k + i < 32 <;> by_cases c3 : k + i < 64 <;>
    simp (disch := omega) only [dec_true, dec_false, lsb_ge32, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_true,
      Bool.not_false] <;>
    first
    | done
    | (apply lsb_congr32; omega)

theorem sub32 (n : BitVec 32) (h : n.toNat ≤ 32) : (32#32 - n).toNat = 32 - n.toNat := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

theorem sub32' (n : BitVec 32) (h : 32 ≤ n.toNat) : (n - 32#32).toNat = n.toNat - 32 := by
  have := n.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

/-- `shl` on 32-bit-limb pairs, for an amount below 64 (read from the low limb). -/
theorem pairShl32_correct (a : BitVec 32 × BitVec 32) (n : BitVec 32) (hn : n.toNat < 64) :
    join32 (Limb.pairShift bvOps32 true a n) = join32 a <<< n.toNat := by
  by_cases hz : n = 0#32
  · subst hz
    simp [Limb.pairShift, bvOps32, bind, pure, ofB]
  have hz' : n.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
  simp only [Limb.pairShift, bvOps32, bind, pure, ofB]
  by_cases hs : n.toNat < 32
  · simp [hz, hs, BitVec.ult, sub32 n (by omega)]
    exact shl32_small a.1 a.2 n.toNat hz' hs
  · simp [hz, hs, BitVec.ult, sub32' n (by omega)]
    exact shl32_big a.1 a.2 n.toNat (by omega) hn

/-- `lshr` on 32-bit-limb pairs, for an amount below 64. -/
theorem pairShr32_correct (a : BitVec 32 × BitVec 32) (n : BitVec 32) (hn : n.toNat < 64) :
    join32 (Limb.pairShift bvOps32 false a n) = join32 a >>> n.toNat := by
  by_cases hz : n = 0#32
  · subst hz
    simp [Limb.pairShift, bvOps32, bind, pure, ofB]
  have hz' : n.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
  simp only [Limb.pairShift, bvOps32, bind, pure, ofB]
  by_cases hs : n.toNat < 32
  · simp [hz, hs, BitVec.ult, sub32 n (by omega)]
    exact shr32_small a.1 a.2 n.toNat hz' hs
  · simp [hz, hs, BitVec.ult, sub32' n (by omega)]
    exact shr32_big a.1 a.2 n.toNat (by omega) hn

theorem pairBitwise32_correct (a b : BitVec 32 × BitVec 32) :
    join32 (a.1 &&& b.1, a.2 &&& b.2) = join32 a &&& join32 b ∧
    join32 (a.1 ||| b.1, a.2 ||| b.2) = join32 a ||| join32 b ∧
    join32 (a.1 ^^^ b.1, a.2 ^^^ b.2) = join32 a ^^^ join32 b := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [join32, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth] <;>
    by_cases h : i < 32 <;> simp [h] <;>
    simp [BitVec.getLsbD_of_ge _ i (show 32 ≤ i by omega)]

/-! ### Agreement with the interpreter at 32-bit limbs -/

theorem m32 : W.w32.modulus = 4294967296 := by decide

theorem limb32_add (a b : BitVec 32) :
    (bvOps32.add a b : BitVec 32).toNat = binNat .add .w32 a.toNat b.toNat := by
  simp [bvOps32, binNat, m32]

theorem limb32_sub (a b : BitVec 32) :
    (bvOps32.sub a b : BitVec 32).toNat = binNat .sub .w32 a.toNat b.toNat := by
  have := a.isLt; have := b.isLt
  simp only [bvOps32, binNat, m32, BitVec.toNat_sub, Nat.reducePow]
  omega

theorem limb32_mul (a b : BitVec 32) :
    (bvOps32.mul a b : BitVec 32).toNat = binNat .mul .w32 a.toNat b.toNat := by
  simp [bvOps32, binNat, m32]

theorem limb32_shl (a n : BitVec 32) :
    (bvOps32.shl a n : BitVec 32).toNat = binNat .shl .w32 a.toNat n.toNat := by
  simp only [bvOps32, binNat, m32, BitVec.toNat_shiftLeft]
  split
  · exact shl_ge _ _ 32 (by assumption)
  · rfl

theorem limb32_lshr (a n : BitVec 32) :
    (bvOps32.lshr a n : BitVec 32).toNat = binNat .lshr .w32 a.toNat n.toNat := by
  simp only [bvOps32, binNat, BitVec.toNat_ushiftRight]
  split
  · exact shr_ge _ _ 32 a.isLt (by assumption)
  · rfl

theorem limb32_mulhi (a b : BitVec 32) :
    (mulhiSpec32 a b).toNat = binNat .mulhiU .w32 a.toNat b.toNat := by
  simp [mulhiSpec32, binNat, m32]

theorem limb32_ult (a b : BitVec 32) :
    (bvOps32.ult a b : BitVec 32).toNat = binNat .ult .w32 a.toNat b.toNat := by
  simp only [bvOps32, binNat, ofB_toNat, BitVec.ult]

theorem limb32_eq (a b : BitVec 32) :
    (bvOps32.eq a b : BitVec 32).toNat = binNat .eq .w32 a.toNat b.toNat := by
  simp only [bvOps32, binNat, ofB_toNat]; congr 1; rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj]

theorem m64' : W.w64.modulus = 18446744073709551616 := by decide

theorem wide64_add (x y : BitVec 64) : (x + y).toNat = binNat .add .w64 x.toNat y.toNat := by
  simp [binNat, m64']

theorem wide64_mul (x y : BitVec 64) : (x * y).toNat = binNat .mul .w64 x.toNat y.toNat := by
  simp [binNat, m64']

end W32


end Clever.Flow.Legalize.Proofs
