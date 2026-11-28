import Poly1305
import Rfc8439

/-!
# The production Poly1305 tag is RFC 8439's `poly1305Mac` over `macData`

`mac_eq`: if `ks` starts with the 32-byte one-time key, and the accumulator holds (modulo p,
with `h2 <= 4`) the block fold over `aad` then over `ct` (each zero-padded to 16 bytes, which
is what `polyPadded` computes), then the length block and `writePolyTag` produce
`Rfc8439.poly1305Mac key (Rfc8439.macData aad ct)`.
-/

namespace ChaChaPoly
namespace P1305
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Bytes

/-! ## Folds, appends, little-endian numbers -/

theorem foldl_range_eq_foldNat {β : Type} (f : β → Nat → β) (a : β) (n : Nat) :
    (List.range n).foldl f a = foldNat 0 n a (fun i a => f a i) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, foldNat_last, Nat.zero_add]; rfl

theorem getD_append (a b : Array UInt8) (i : Nat) :
    (a ++ b).getD i 0 = if i < a.size then a.getD i 0 else b.getD (i - a.size) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl

theorem leNum_cons (x : UInt8) (l : List UInt8) : Rfc8439.leNum (x :: l) = x.toNat + 256 * Rfc8439.leNum l := rfl

/-- The little-endian number of a list of bytes is `leN` of the bytes. -/
theorem leNum_eq_leN (l : List UInt8) (a : Array UInt8) (off : Nat)
    (h : ∀ k, k < l.length → a.getD (off + k) 0 = l[k]!) : Rfc8439.leNum l = leN a off l.length := by
  induction l generalizing off with
  | nil => rfl
  | cons x l ih =>
    simp only [leNum_cons, List.length_cons, leN]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem!_cons_zero] at h0
    rw [h0, ih (off + 1) (fun k hk => by
      have := h (k + 1) (by simp; omega)
      rw [show off + (k + 1) = off + 1 + k by omega] at this
      rw [this]; simp)]

theorem chunk_length (m : Array UInt8) (i : Nat) (h : 16 * i + 16 ≤ m.size) :
    (Rfc8439.chunk m i).length = 16 := by
  simp [Rfc8439.chunk]; omega

theorem leNum_chunk (m : Array UInt8) (i : Nat) (h : 16 * i + 16 ≤ m.size) :
    Rfc8439.leNum (Rfc8439.chunk m i) = leN m (16 * i) 16 := by
  rw [leNum_eq_leN _ m (16 * i), chunk_length m i h]
  intro k hk
  rw [chunk_length m i h] at hk
  simp only [Rfc8439.chunk, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_getElem (by omega)]
  simp [Array.getElem_extract, getElem!_def, hk, show k < min (16 * i + 16) m.size - 16 * i by omega,
    Array.getElem?_eq_getElem (show 16 * i + k < m.size by omega)]

/-! ## The bytes of `macData` -/

theorem size_pad16 (n : Nat) : (Rfc8439.pad16 n).size = (16 - n % 16) % 16 := by simp [Rfc8439.pad16]

theorem getD_pad16 (n i : Nat) : (Rfc8439.pad16 n).getD i 0 = 0 := by
  simp only [Rfc8439.pad16, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem size_le64 (n : Nat) : (Rfc8439.le64 n).size = 8 := by simp [Rfc8439.le64]

/-- The number of padded 16-byte blocks of a length. -/
def nb (n : Nat) : Nat := (n + 15) / 16

theorem padded_size (n : Nat) : n + (16 - n % 16) % 16 = 16 * nb n := by unfold nb; omega

theorem size_macData (aad ct : Array UInt8) :
    (Rfc8439.macData aad ct).size = 16 * nb aad.size + 16 * nb ct.size + 16 := by
  simp only [Rfc8439.macData, Array.size_append, size_pad16, size_le64]
  have := padded_size aad.size; have := padded_size ct.size; omega

theorem macData_aad (aad ct : Array UInt8) (i : Nat) (hi : i < 16 * nb aad.size) :
    (Rfc8439.macData aad ct).getD i 0 = aad.getD i 0 := by
  have := padded_size aad.size
  simp only [Rfc8439.macData, getD_append, Array.size_append, size_pad16, size_le64]
  rw [ite_cond_eq_true _ _ (by simp; omega), ite_cond_eq_true _ _ (by simp; omega),
    ite_cond_eq_true _ _ (by simp; omega), ite_cond_eq_true _ _ (by simp; omega)]
  by_cases h : i < aad.size
  · rw [ite_cond_eq_true _ _ (by simp; omega)]
  · rw [ite_cond_eq_false _ _ (by simp; omega), getD_pad16, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega)]; rfl

theorem macData_ct (aad ct : Array UInt8) (i : Nat) (hi : i < 16 * nb ct.size) :
    (Rfc8439.macData aad ct).getD (16 * nb aad.size + i) 0 = ct.getD i 0 := by
  have := padded_size aad.size; have := padded_size ct.size
  simp only [Rfc8439.macData, getD_append, Array.size_append, size_pad16, size_le64]
  rw [ite_cond_eq_true _ _ (by simp; omega), ite_cond_eq_true _ _ (by simp; omega)]
  by_cases h : i < ct.size
  · rw [ite_cond_eq_true _ _ (by simp; omega), ite_cond_eq_false _ _ (by simp; omega)]; congr 1; omega
  · rw [ite_cond_eq_false _ _ (by simp; omega), getD_pad16, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega)]; rfl

theorem getD_le64 (n k : Nat) (hk : k < 8) : (Rfc8439.le64 n).getD k 0 = (n / 256 ^ k).toUInt8 := by
  simp [Rfc8439.le64, Array.getD_eq_getD_getElem?, hk]

theorem leN_le64 (n : Nat) : leN (Rfc8439.le64 n) 0 8 = n % 2^64 := by
  simp only [leN, Nat.zero_add, show (0 + 1 : Nat) = 1 from rfl]
  rw [getD_le64 _ _ (by decide : (0:Nat) < 8), getD_le64 _ _ (by decide : (1:Nat) < 8),
    getD_le64 _ _ (by decide : (2:Nat) < 8), getD_le64 _ _ (by decide : (3:Nat) < 8),
    getD_le64 _ _ (by decide : (4:Nat) < 8), getD_le64 _ _ (by decide : (5:Nat) < 8),
    getD_le64 _ _ (by decide : (6:Nat) < 8), getD_le64 _ _ (by decide : (7:Nat) < 8)]
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one, Nat.reducePow, Nat.mul_zero, Nat.add_zero]
  omega

theorem macData_len (aad ct : Array UInt8) :
    leN (Rfc8439.macData aad ct) (16 * nb aad.size + 16 * nb ct.size) 16 =
      aad.size % 2^64 + 2^64 * (ct.size % 2^64) := by
  have := padded_size aad.size; have := padded_size ct.size
  have e := leN_add (Rfc8439.macData aad ct) (16 * nb aad.size + 16 * nb ct.size) 8 8
  have h1 : leN (Rfc8439.macData aad ct) (16 * nb aad.size + 16 * nb ct.size) 8 = leN (Rfc8439.le64 aad.size) 0 8 := by
    apply leN_congr; intro k hk
    simp only [Rfc8439.macData, getD_append, Array.size_append, size_pad16, size_le64]
    rw [ite_cond_eq_true _ _ (by simp; omega), ite_cond_eq_false _ _ (by simp; omega)]
    exact congrArg (fun j => Array.getD _ j 0) (by omega)
  have h2 : leN (Rfc8439.macData aad ct) (16 * nb aad.size + 16 * nb ct.size + 8) 8 = leN (Rfc8439.le64 ct.size) 0 8 := by
    apply leN_congr; intro k hk
    simp only [Rfc8439.macData, getD_append, Array.size_append, size_pad16, size_le64]
    rw [ite_cond_eq_false _ _ (by simp; omega)]
    exact congrArg (fun j => Array.getD _ j 0) (by omega)
  rw [h1, h2, leN_le64, leN_le64] at e
  exact e

/-! ## The clamp, as one 128-bit mask -/

theorem land_split (x y M0 M1 : Nat) (hx : x < 2^64) (hM : M0 < 2^64) :
    (2^64 * y + x) &&& (2^64 * M1 + M0) = 2^64 * (y &&& M1) + (x &&& M0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hM,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hM)]
  split <;> simp [Nat.testBit_and]

/-- RFC 8439's clamp of the 16 bytes at the start of `ks` is the production's two masked limbs. -/
theorem clamp_eq (ks : Array UInt8) :
    Rfc8439.clamp (leN ks 0 16) =
      (loadLe64 ks 0 &&& 0x0ffffffc0fffffff).toNat + 2^64 * (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc).toNat := by
  rw [UInt64.toNat_and, UInt64.toNat_and, loadLe64_toNat, loadLe64_toNat, show (16 : Nat) = 8 + 8 from rfl,
    leN_add, Rfc8439.clamp]
  have h1 := leN_lt ks 0 8
  rw [show (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) = 2^64 * 0x0ffffffc0ffffffc + 0x0ffffffc0fffffff by decide,
    show leN ks 0 8 + 2 ^ (8 * 8) * leN ks (0 + 8) 8 = 2^64 * leN ks 8 8 + leN ks 0 8 by
      rw [Nat.zero_add]; simp only [Nat.reduceMul]; omega,
    land_split _ _ _ _ h1 (by decide)]
  simp only [UInt64.reduceToNat]
  omega

/-! ## The tag -/

/-- The block fold of `polyPadded aad` then `polyPadded ct` then the length block, over numbers. -/
def macAcc (R : Nat) (aad ct : Array UInt8) : Nat :=
  step R (polyFold R (polyFold R 0 aad (nb aad.size)) ct (nb ct.size)) (aad.size % 2^64 + 2^64 * (ct.size % 2^64))

theorem foldNat_congr {β : Type} (i n : Nat) (b : β) (F G : Nat → β → β)
    (h : ∀ j b, i ≤ j → j < i + n → F j b = G j b) : foldNat i n b F = foldNat i n b G := by
  induction n generalizing i b with
  | zero => rfl
  | succ n ih =>
    rw [foldNat_succ, foldNat_succ, h i b (by omega) (by omega)]
    exact ih (i + 1) _ (fun j b h1 h2 => h j b (by omega) (by omega))

theorem foldNat_shift' {β : Type} (F : Nat → β → β) (i : Nat) :
    ∀ n k (b : β), foldNat (i + k) n b F = foldNat k n b (fun j a => F (i + j) a)
  | 0, k, b => rfl
  | n + 1, k, b => by
    rw [foldNat_succ, foldNat_succ, show i + k + 1 = i + (k + 1) by omega]
    exact foldNat_shift' F i n (k + 1) (F (i + k) b)

theorem foldNat_shift {β : Type} (i n : Nat) (b : β) (F : Nat → β → β) :
    foldNat i n b F = foldNat 0 n b (fun j a => F (i + j) a) := foldNat_shift' F i n 0 b

/-- RFC 8439's accumulator over `macData` (before `+ s`) is `macAcc` (with `r` the clamped
number; the RFC multiplies `r * (a + n)`, the production `(a + n) * r`). -/
theorem rfc_acc (R : Nat) (aad ct : Array UInt8) :
    (List.range (((Rfc8439.macData aad ct).size + 15) / 16)).foldl (fun a i =>
      (R * (a + (Rfc8439.leNum (Rfc8439.chunk (Rfc8439.macData aad ct) i) +
        2 ^ (8 * (Rfc8439.chunk (Rfc8439.macData aad ct) i).length)))) % Rfc8439.P) 0 = macAcc R aad ct := by
  rw [foldl_range_eq_foldNat, size_macData,
    show (16 * nb aad.size + 16 * nb ct.size + 16 + 15) / 16 = nb aad.size + nb ct.size + 1 by omega,
    foldNat_last, foldNat_add, Nat.zero_add]
  have hsz := size_macData aad ct
  -- every block is a whole 16-byte block: its value is `leN` of macData
  have hstep : ∀ i a, i < nb aad.size + nb ct.size + 1 →
      (R * (a + (Rfc8439.leNum (Rfc8439.chunk (Rfc8439.macData aad ct) i) +
        2 ^ (8 * (Rfc8439.chunk (Rfc8439.macData aad ct) i).length)))) % Rfc8439.P =
      step R a (leN (Rfc8439.macData aad ct) (16 * i) 16) := by
    intro i a hi
    rw [leNum_chunk _ _ (by omega), chunk_length _ _ (by omega), step, Nat.mul_comm, ← Nat.add_assoc]
    rfl
  rw [hstep _ _ (by omega), Nat.zero_add,
    show 16 * (nb aad.size + nb ct.size) = 16 * nb aad.size + 16 * nb ct.size by omega, macData_len]
  unfold macAcc polyFold
  have hA : (foldNat 0 (nb aad.size) 0 fun i a =>
      R * (a + (Rfc8439.leNum (Rfc8439.chunk (Rfc8439.macData aad ct) i) +
        2 ^ (8 * (Rfc8439.chunk (Rfc8439.macData aad ct) i).length))) % Rfc8439.P) =
      foldNat 0 (nb aad.size) 0 fun i a => step R a (blk aad i) := by
    apply foldNat_congr; intro j b _ hj
    rw [hstep _ _ (by omega), blk, leN_congr _ aad (16 * j) (16 * j) 16
      (fun k hk => macData_aad _ _ _ (by unfold nb at *; omega))]
  have hC : ∀ a0, (foldNat (nb aad.size) (nb ct.size) a0 fun i a =>
      R * (a + (Rfc8439.leNum (Rfc8439.chunk (Rfc8439.macData aad ct) i) +
        2 ^ (8 * (Rfc8439.chunk (Rfc8439.macData aad ct) i).length))) % Rfc8439.P) =
      foldNat 0 (nb ct.size) a0 fun i a => step R a (blk ct i) := by
    intro a0
    rw [foldNat_shift]
    apply foldNat_congr; intro j b _ hj
    rw [hstep _ _ (by omega), blk, show 16 * (nb aad.size + j) = 16 * nb aad.size + 16 * j by omega,
      leN_congr _ ct (16 * nb aad.size + 16 * j) (16 * j) 16
        (fun k hk => by rw [Nat.add_assoc]; exact macData_ct _ _ _ (by unfold nb at *; omega))]
  rw [hA, hC]

theorem P_eq : P = Rfc8439.P := rfl

theorem leNum_key (ks : Array UInt8) (key : Vector UInt8 32) (hks : ∀ k, k < 32 → ks.getD k 0 = key.toArray.getD k 0) :
    Rfc8439.leNum (key.toList.take 16) = leN ks 0 16 ∧ Rfc8439.leNum (key.toList.drop 16) = leN ks 16 16 := by
  constructor
  · rw [leNum_eq_leN _ ks 0 (fun k hk => by
      simp only [List.length_take, Vector.length_toList] at hk
      rw [hks _ (by omega)]
      simp [Array.getD_eq_getD_getElem?, getElem!_def, show k < 32 by omega, show k < 16 by omega])]
    simp
  · rw [leNum_eq_leN _ ks 16 (fun k hk => by
      simp only [List.length_drop, Vector.length_toList] at hk
      rw [hks _ (by omega)]
      simp [Array.getD_eq_getD_getElem?, getElem!_def, show 16 + k < 32 by omega, show k < 16 by omega])]
    simp

/-- **The production tag is RFC 8439's Poly1305 over `macData`.** `ks` holds the one-time key
(the first 32 bytes of block 0); the accumulator `h` holds the fold over the padded `aad`, then
the padded `ct`; the length block, `writePolyTag` with `k = ks[16..32]`, give `poly1305Mac`. -/
theorem mac_eq (ks : Array UInt8) (key : Vector UInt8 32)
    (hks : ∀ k, k < 32 → ks.getD k 0 = key.toArray.getD k 0)
    (aad ct : Array UInt8) (haad : aad.size < 2^64) (hct : ct.size < 2^64)
    (h : UInt64 × UInt64 × UInt64) (tag0 : Vector UInt8 16)
    (hh : Acc h (polyFold ((loadLe64 ks 0 &&& 0x0ffffffc0fffffff).toNat + 2^64 * (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc).toNat)
      (polyFold ((loadLe64 ks 0 &&& 0x0ffffffc0fffffff).toNat + 2^64 * (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc).toNat)
        0 aad (nb aad.size)) ct (nb ct.size))) :
    writePolyTag tag0
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 ks 0 &&& 0x0ffffffc0fffffff) (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 ks 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 ks 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat ct.size)).1
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 ks 0 &&& 0x0ffffffc0fffffff) (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 ks 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 ks 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat ct.size)).2.1
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 ks 0 &&& 0x0ffffffc0fffffff) (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 ks 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 ks 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat ct.size)).2.2
      (loadLe64 ks 16) (loadLe64 ks 24) =
    Rfc8439.poly1305Mac key (Rfc8439.macData aad ct) := by
  have hf := polyBlock_acc h _ (loadLe64 ks 0 &&& 0x0ffffffc0fffffff) (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc)
    (UInt64.ofNat aad.size) (UInt64.ofNat ct.size) hh (clamped _ _)
  generalize polyBlock h.1 h.2.1 h.2.2 (loadLe64 ks 0 &&& 0x0ffffffc0fffffff) (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 ks 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 ks 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat ct.size) = f at hf ⊢
  rw [writePolyTag_spec _ _ _ _ _ _ hf.1]
  have hv : val3 (f.1, f.2.1, f.2.2) % P =
      macAcc ((loadLe64 ks 0 &&& 0x0ffffffc0fffffff).toNat + 2^64 * (loadLe64 ks 8 &&& 0x0ffffffc0ffffffc).toNat) aad ct := by
    have := hf.2
    rw [ofNat_toNat64 _ haad, ofNat_toNat64 _ hct] at this
    unfold macAcc
    rw [show val3 (f.1, f.2.1, f.2.2) = val3 f from rfl, this,
      Nat.mod_eq_of_lt (a := aad.size) haad, Nat.mod_eq_of_lt (a := ct.size) hct]
    unfold step
    exact Nat.mod_mod _ _
  rw [hv]
  unfold Rfc8439.poly1305Mac
  obtain ⟨hr, hs⟩ := leNum_key ks key hks
  simp only [hr, hs, clamp_eq, rfc_acc]
  rw [show (16 : Nat) = 8 + 8 from rfl, leN_add, ← loadLe64_toNat, ← loadLe64_toNat]

end P1305
end ChaChaPoly
