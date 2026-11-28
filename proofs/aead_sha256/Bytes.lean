import ChaChaPoly

/-!
# Byte-level facts about the model's array primitives

The model of `lib/crypto/chacha20poly1305.clvr` reads and writes bytes through `loadLe32/64`,
`storeLe32/64`, `asub` (slices), `toVec`, `asplice` (write-back of a slice) and `Array.getD`.
This module states what each does to individual bytes, and `leN`, the little-endian number of a
run of bytes, which the Poly1305 proofs use.
-/

namespace ChaChaPoly
namespace Bytes
set_option linter.unusedSimpArgs false

/-- The little-endian number of the `n` bytes `a[off] .. a[off+n-1]` (bytes past the end read 0). -/
def leN (a : Array UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (a.getD off 0).toNat + 256 * leN a (off + 1) n

theorem or_shift (x y k : Nat) (hx : x < 2^k) : x ||| y <<< k = x + y * 2^k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]; omega

theorem leN_lt (a : Array UInt8) (off n : Nat) : leN a off n < 2^(8*n) := by
  induction n generalizing off with
  | zero => simp [leN]
  | succ n ih =>
    simp only [leN]
    have := (a.getD off 0).toNat_lt
    have := ih (off + 1)
    rw [show 8 * (n+1) = 8 + 8 * n by omega, Nat.pow_add]
    omega

theorem leN_add (a : Array UInt8) (off n k : Nat) :
    leN a off (n + k) = leN a off n + 2^(8*n) * leN a (off + n) k := by
  induction n generalizing off with
  | zero => simp [leN]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [leN]
    rw [ih (off + 1), show off + 1 + n = off + (n + 1) by omega,
      show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

theorem leN_congr (a b : Array UInt8) (o1 o2 n : Nat)
    (h : ∀ k, k < n → a.getD (o1 + k) 0 = b.getD (o2 + k) 0) : leN a o1 n = leN b o2 n := by
  induction n generalizing o1 o2 with
  | zero => rfl
  | succ n ih =>
    simp only [leN]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, ih (o1 + 1) (o2 + 1) (fun k hk => by
      have := h (k + 1) (by omega); rwa [show o1 + (k + 1) = o1 + 1 + k by omega,
        show o2 + (k + 1) = o2 + 1 + k by omega] at this)]

theorem loadLe64_toNat (a : Array UInt8) (off : Nat) : (loadLe64 a off).toNat = leN a off 8 := by
  unfold loadLe64
  simp only [leN, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.reduceToNat,
    Nat.reduceMod, Nat.shiftLeft_zero, Nat.add_zero, Nat.mul_zero]
  have h0 := (a.getD (off + 0) 0).toNat_lt
  have h1 := (a.getD (off + 1) 0).toNat_lt
  have h2 := (a.getD (off + 2) 0).toNat_lt
  have h3 := (a.getD (off + 3) 0).toNat_lt
  have h4 := (a.getD (off + 4) 0).toNat_lt
  have h5 := (a.getD (off + 5) 0).toNat_lt
  have h6 := (a.getD (off + 6) 0).toNat_lt
  have h7 := (a.getD (off + 7) 0).toNat_lt
  simp only [Nat.add_zero] at h0
  simp only [show off + 1 + 1 = off + 2 by omega, show off + 2 + 1 = off + 3 by omega,
    show off + 3 + 1 = off + 4 by omega, show off + 4 + 1 = off + 5 by omega,
    show off + 5 + 1 = off + 6 by omega, show off + 6 + 1 = off + 7 by omega]
  generalize (a.getD off 0).toNat = b0 at *
  generalize (a.getD (off + 1) 0).toNat = b1 at *
  generalize (a.getD (off + 2) 0).toNat = b2 at *
  generalize (a.getD (off + 3) 0).toNat = b3 at *
  generalize (a.getD (off + 4) 0).toNat = b4 at *
  generalize (a.getD (off + 5) 0).toNat = b5 at *
  generalize (a.getD (off + 6) 0).toNat = b6 at *
  generalize (a.getD (off + 7) 0).toNat = b7 at *
  simp (disch := (simp only [Nat.shiftLeft_eq]; omega)) only [Nat.mod_eq_of_lt]
  simp (disch := omega) only [or_shift]
  omega

theorem loadLe32_toNat (a : Array UInt8) (off : Nat) : (loadLe32 a off).toNat = leN a off 4 := by
  unfold loadLe32
  simp only [leN, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.reduceToNat,
    Nat.reduceMod, Nat.shiftLeft_zero, Nat.add_zero, Nat.mul_zero]
  have h0 := (a.getD (off + 0) 0).toNat_lt
  have h1 := (a.getD (off + 1) 0).toNat_lt
  have h2 := (a.getD (off + 2) 0).toNat_lt
  have h3 := (a.getD (off + 3) 0).toNat_lt
  simp only [Nat.add_zero] at h0
  simp only [show off + 1 + 1 = off + 2 by omega, show off + 2 + 1 = off + 3 by omega]
  generalize (a.getD off 0).toNat = b0 at *
  generalize (a.getD (off + 1) 0).toNat = b1 at *
  generalize (a.getD (off + 2) 0).toNat = b2 at *
  generalize (a.getD (off + 3) 0).toNat = b3 at *
  simp (disch := (simp only [Nat.shiftLeft_eq]; omega)) only [Nat.mod_eq_of_lt]
  simp (disch := omega) only [or_shift]
  omega

/-- A byte of a slice copied into an array. -/
theorem getD_toVec_asub (m : Array UInt8) (off n k : Nat) (hk : k < n) :
    (toVec n (asub m off n)).toArray.getD k 0 = m.getD (off + k) 0 := by
  simp only [toVec, asub, Array.getD_eq_getD_getElem?, Vector.toArray_ofFn, Array.getElem?_ofFn, hk,
    dite_true, Option.getD_some, Array.getElem?_extract]
  by_cases h : off + k < m.size
  · simp [h, Array.getElem?_eq_getElem, show k < min (off + n) m.size - off by omega]
  · simp [show ¬ k < min (off + n) m.size - off by omega, Array.getElem?_eq_none (show m.size ≤ off + k by omega)]
    rfl

/-- A byte of a slice. -/
theorem getD_asub (m : Array UInt8) (off n k : Nat) :
    (asub m off n).getD k 0 = if k < n then m.getD (off + k) 0 else 0 := by
  simp only [asub, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split
  · rename_i h
    by_cases h' : k < n
    · simp [h']
    · omega
  · by_cases h' : k < n
    · rename_i h
      simp only [h', ite_true, Option.getD_none]
      rw [Array.getElem?_eq_none (by omega)]; rfl
    · simp [h']

theorem size_asub (m : Array UInt8) (off n : Nat) (h : off + n ≤ m.size) : (asub m off n).size = n := by
  simp [asub]; omega

/-- A byte of a slice written back (`asplice`). -/
theorem getD_asplice (cur v : Array UInt8) (off i : Nat) :
    (asplice cur off v).getD i 0 =
      if i < cur.size ∧ off ≤ i ∧ i < off + v.size then v.getD (i - off) 0 else cur.getD i 0 := by
  simp only [asplice, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases hi : i < cur.size
  · simp only [hi, dite_true, Option.getD_some, true_and]
    split
    · rfl
    · simp [Array.getElem?_eq_getElem hi]
  · simp [hi, Array.getElem?_eq_none (show cur.size ≤ i by omega)]

theorem size_asplice (cur v : Array UInt8) (off : Nat) : (asplice cur off v).size = cur.size := by
  simp [asplice]

theorem getD_setIfInBounds (a : Array UInt8) (j i : Nat) (v : UInt8) :
    (a.setIfInBounds j v).getD i 0 = if j = i ∧ i < a.size then v else a.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h; by_cases hs : j < a.size <;> simp [hs, ]
  · simp [h]

theorem u64_byte (x : UInt64) (k : Nat) (hk : k < 8) : (x >>> (UInt64.ofNat (8 * k))).toUInt8 = (x.toNat / 256 ^ k).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show 8 * k < 2^64 by omega), Nat.mod_eq_of_lt (show 8 * k < 64 by omega),
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem u64_byte' (x s : UInt64) (d k : Nat) (hs : s.toNat = 8 * k) (hd : d = 256 ^ k) (hk : k < 8) :
    (x >>> s).toUInt8 = UInt8.ofNat (x.toNat / d) := by
  have := u64_byte x k hk
  rw [show s = UInt64.ofNat (8 * k) from UInt64.toNat_inj.mp (by rw [hs, UInt64.toNat_ofNat']; omega), this, hd]

theorem getD_storeLe64 (a : Array UInt8) (off i : Nat) (x : UInt64) :
    (storeLe64 a off x).getD i 0 =
      if off ≤ i ∧ i < off + 8 ∧ i < a.size then (x.toNat / 256 ^ (i - off)).toUInt8 else a.getD i 0 := by
  unfold storeLe64
  simp only [getD_setIfInBounds, Array.size_setIfInBounds]
  by_cases h : off ≤ i ∧ i < off + 8
  · obtain ⟨k, rfl, hk⟩ : ∃ k, i = off + k ∧ k < 8 := ⟨i - off, by omega, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    by_cases hs : off + k < a.size
    · have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs] <;>
        first
        | exact u64_byte' x _ _ 1 (by decide) (by decide) (by decide)
        | exact u64_byte' x _ _ 2 (by decide) (by decide) (by decide)
        | exact u64_byte' x _ _ 3 (by decide) (by decide) (by decide)
        | exact u64_byte' x _ _ 4 (by decide) (by decide) (by decide)
        | exact u64_byte' x _ _ 5 (by decide) (by decide) (by decide)
        | exact u64_byte' x _ _ 6 (by decide) (by decide) (by decide)
        | exact u64_byte' x _ _ 7 (by decide) (by decide) (by decide)
    · have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs]
  · have : ¬ (off = i) ∧ ¬ (off + 1 = i) ∧ ¬ (off + 2 = i) ∧ ¬ (off + 3 = i) ∧ ¬ (off + 4 = i) ∧ ¬ (off + 5 = i) ∧
      ¬ (off + 6 = i) ∧ ¬ (off + 7 = i) := by omega
    simp [this, show ¬ (off ≤ i ∧ i < off + 8 ∧ i < a.size) by omega]

theorem getD_toVec (n : Nat) (a : Array UInt8) (j : Nat) (hj : j < n) : (toVec n a)[j] = a.getD j 0 := by
  simp [toVec, Array.getD_eq_getD_getElem?]; rfl

theorem getD_toVec_arr (n : Nat) (a : Array UInt8) (j : Nat) (hj : j < n) :
    (toVec n a).toArray.getD j 0 = a.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, Vector.getElem_toArray]
  exact getD_toVec n a j hj

theorem size_storeLe64 (a : Array UInt8) (off : Nat) (x : UInt64) : (storeLe64 a off x).size = a.size := by
  simp [storeLe64]

/-- Two 64-bit little-endian stores into a 16-byte array: the 16 bytes of `u0 + 2^64 u1`. -/
theorem store128 (tag : Vector UInt8 16) (u0 u1 : UInt64) :
    toVec 16 (storeLe64 (toVec 16 (storeLe64 tag.toArray 0 u0)).toArray 8 u1) =
      Vector.ofFn fun j : Fin 16 => ((u0.toNat + 2^64 * u1.toNat) / 256 ^ j.val).toUInt8 := by
  apply Vector.ext
  intro j hj
  rw [getD_toVec _ _ _ hj, getD_storeLe64, Vector.getElem_ofFn]
  simp only [Vector.size_toArray]
  have h0 := u0.toNat_lt
  have h1 := u1.toNat_lt
  by_cases hj8 : 8 ≤ j
  · rw [ite_cond_eq_true _ _ (by simp; omega)]
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    have : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · rw [ite_cond_eq_false _ _ (by simp; omega), getD_toVec_arr _ _ _ (by omega), getD_storeLe64]
    rw [ite_cond_eq_true _ _ (by simp; omega)]
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.sub_zero]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

end Bytes
end ChaChaPoly
