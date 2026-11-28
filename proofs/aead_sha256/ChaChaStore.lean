import ChaChaLanes
import Bytes

/-!
# Byte-level lemmas for the ChaCha20 stores and loads

`bt x j` is byte `j` (little-endian) of the 32-bit word `x`, the way `blockOf` serializes. The
vector stores `clvVStore 4 false` (four 32-bit lanes) and `storeLe32`, the vector loads
`clvVLoad 4 false`, and `loadLe32`, in terms of bytes.
-/

namespace ChaChaPoly
namespace CC
open Rfc8439 Bytes
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- Byte `j` of the word `x` (little-endian). -/
def bt (x : UInt32) (j : Nat) : UInt8 := (x >>> (8 * j).toUInt32).toUInt8

theorem bt_toNat (x : UInt32) (j : Nat) (hj : j < 4) : (bt x j).toNat = x.toNat / 2 ^ (8 * j) % 256 := by
  simp only [bt, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.toUInt32_eq, UInt32.toNat_ofNat',
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show 8 * j < 2^32 by omega), Nat.mod_eq_of_lt (show 8 * j < 32 by omega)]

theorem ofNat_shift_bt (x : UInt32) (j : Nat) (hj : j < 4) : UInt8.ofNat (x.toNat >>> (8 * j)) = bt x j := by
  apply UInt8.toNat_inj.mp
  rw [bt_toNat _ _ hj, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]

theorem bt_xor (x y : UInt32) (j : Nat) : bt (x ^^^ y) j = bt x j ^^^ bt y j := by
  simp only [bt, UInt32.shiftRight_xor, UInt32.toUInt8_xor]

theorem bt_loadLe32 (a : Array UInt8) (p j : Nat) (hj : j < 4) : bt (loadLe32 a p) j = a.getD (p + j) 0 := by
  apply UInt8.toNat_inj.mp
  rw [bt_toNat _ _ hj, loadLe32_toNat]
  simp only [leN, Nat.add_zero]
  have h0 := (a.getD p 0).toNat_lt
  have h1 := (a.getD (p + 1) 0).toNat_lt
  have h2 := (a.getD (p + 1 + 1) 0).toNat_lt
  have h3 := (a.getD (p + 1 + 1 + 1) 0).toNat_lt
  simp only [show p + 1 + 1 = p + 2 by omega, show p + 2 + 1 = p + 3 by omega] at *
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMul, Nat.reducePow, Nat.add_zero, Nat.div_one] <;>
    generalize (a.getD p 0).toNat = b0 at * <;>
    generalize (a.getD (p + 1) 0).toNat = b1 at * <;>
    generalize (a.getD (p + 2) 0).toNat = b2 at * <;>
    generalize (a.getD (p + 3) 0).toNat = b3 at * <;> omega

theorem vstore4_unfold (a : Array UInt8) (off : Nat) (x0 x1 x2 x3 : Nat) :
    clvVStore 4 false a off [x0, x1, x2, x3] = ((((((((((((((((a.setIfInBounds (off + 0 * 4 + 0) (UInt8.ofNat (x0 >>> (8 * (if false = true then 4 - 1 - 0 else 0))))).setIfInBounds (off + 0 * 4 + 1) (UInt8.ofNat (x0 >>> (8 * (if false = true then 4 - 1 - 1 else 1))))).setIfInBounds (off + 0 * 4 + 2) (UInt8.ofNat (x0 >>> (8 * (if false = true then 4 - 1 - 2 else 2))))).setIfInBounds (off + 0 * 4 + 3) (UInt8.ofNat (x0 >>> (8 * (if false = true then 4 - 1 - 3 else 3))))).setIfInBounds (off + 1 * 4 + 0) (UInt8.ofNat (x1 >>> (8 * (if false = true then 4 - 1 - 0 else 0))))).setIfInBounds (off + 1 * 4 + 1) (UInt8.ofNat (x1 >>> (8 * (if false = true then 4 - 1 - 1 else 1))))).setIfInBounds (off + 1 * 4 + 2) (UInt8.ofNat (x1 >>> (8 * (if false = true then 4 - 1 - 2 else 2))))).setIfInBounds (off + 1 * 4 + 3) (UInt8.ofNat (x1 >>> (8 * (if false = true then 4 - 1 - 3 else 3))))).setIfInBounds (off + 2 * 4 + 0) (UInt8.ofNat (x2 >>> (8 * (if false = true then 4 - 1 - 0 else 0))))).setIfInBounds (off + 2 * 4 + 1) (UInt8.ofNat (x2 >>> (8 * (if false = true then 4 - 1 - 1 else 1))))).setIfInBounds (off + 2 * 4 + 2) (UInt8.ofNat (x2 >>> (8 * (if false = true then 4 - 1 - 2 else 2))))).setIfInBounds (off + 2 * 4 + 3) (UInt8.ofNat (x2 >>> (8 * (if false = true then 4 - 1 - 3 else 3))))).setIfInBounds (off + 3 * 4 + 0) (UInt8.ofNat (x3 >>> (8 * (if false = true then 4 - 1 - 0 else 0))))).setIfInBounds (off + 3 * 4 + 1) (UInt8.ofNat (x3 >>> (8 * (if false = true then 4 - 1 - 1 else 1))))).setIfInBounds (off + 3 * 4 + 2) (UInt8.ofNat (x3 >>> (8 * (if false = true then 4 - 1 - 2 else 2))))).setIfInBounds (off + 3 * 4 + 3) (UInt8.ofNat (x3 >>> (8 * (if false = true then 4 - 1 - 3 else 3))))) := by
  simp only [clvVStore, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_append]

theorem getD_vstore4 (a : Array UInt8) (off i : Nat) (v : Vector UInt32 4) :
    (clvVStore 4 false a off (v.toList.map (·.toNat))).getD i 0 =
      if off ≤ i ∧ i < off + 16 ∧ i < a.size then bt (idxU v ((i - off) / 4)) ((i - off) % 4)
      else a.getD i 0 := by
  rw [vec4_eta v]
  show (clvVStore 4 false a off [v[0].toNat, v[1].toNat, v[2].toNat, v[3].toNat]).getD i 0 = _
  rw [vstore4_unfold]
  simp only [getD_setIfInBounds, Array.size_setIfInBounds, Bool.false_eq_true, ite_false]
  by_cases h : off ≤ i ∧ i < off + 16 ∧ i < a.size
  · obtain ⟨t, rfl, ht⟩ : ∃ t, i = off + t ∧ t < 16 := ⟨i - off, by omega, by omega⟩
    rw [if_pos h, Nat.add_sub_cancel_left]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (repeat rw [if_neg (by omega)]) <;> rw [if_pos ⟨by omega, by omega⟩] <;>
      exact ofNat_shift_bt _ _ (by decide)
  · rw [if_neg h]
    repeat rw [if_neg (by omega)]

theorem size_vstore4 (a : Array UInt8) (off : Nat) (v : Vector UInt32 4) :
    (clvVStore 4 false a off (v.toList.map (·.toNat))).size = a.size := by
  rw [vec4_eta v]
  show (clvVStore 4 false a off [v[0].toNat, v[1].toNat, v[2].toNat, v[3].toNat]).size = _
  rw [vstore4_unfold]; simp only [Array.size_setIfInBounds]

theorem vload4_lane (a : Array UInt8) (off m : Nat) (hm : m < 4) :
    idxU (clvVecOf 4 UInt32.ofNat (clvVLoad 4 false a off 4)) m = loadLe32 a (off + 4 * m) := by
  have hw : ∀ n, loadLe32 a n = UInt32.ofNat ((a.getD n 0).toNat + (a.getD (n+1) 0).toNat * 256 +
      (a.getD (n+2) 0).toNat * 65536 + (a.getD (n+3) 0).toNat * 16777216) := by
    intro n
    apply UInt32.toNat_inj.mp
    rw [loadLe32_toNat, UInt32.toNat_ofNat']
    simp only [leN, Nat.add_zero, show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega]
    have := (a.getD n 0).toNat_lt
    have := (a.getD (n+1) 0).toNat_lt
    have := (a.getD (n+2) 0).toNat_lt
    have := (a.getD (n+3) 0).toNat_lt
    omega
  rw [hw]
  unfold clvVecOf clvVLoad
  simp only [idxU, hm, dite_true, Vector.getElem_ofFn, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil]
  apply congrArg UInt32.ofNat
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.shiftLeft_eq] <;>
    simp only [Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.mul_zero, Nat.zero_add] <;> omega

theorem getD_storeLe32 (a : Array UInt8) (off i : Nat) (x : UInt32) :
    (storeLe32 a off x).getD i 0 =
      if off ≤ i ∧ i < off + 4 ∧ i < a.size then bt x (i - off) else a.getD i 0 := by
  unfold storeLe32
  simp only [getD_setIfInBounds, Array.size_setIfInBounds]
  by_cases h : off ≤ i ∧ i < off + 4
  · obtain ⟨k, rfl, hk⟩ : ∃ k, i = off + k ∧ k < 4 := ⟨i - off, by omega, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    by_cases hs : off + k < a.size
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp [hs] <;> rfl
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        (try simp only [Nat.add_zero] at hs) <;> simp [hs]
  · have : ¬ (off = i) ∧ ¬ (off + 1 = i) ∧ ¬ (off + 2 = i) ∧ ¬ (off + 3 = i) := by omega
    simp [this, show ¬ (off ≤ i ∧ i < off + 4 ∧ i < a.size) by omega]

theorem size_storeLe32 (a : Array UInt8) (off : Nat) (x : UInt32) : (storeLe32 a off x).size = a.size := by
  simp [storeLe32]

theorem toVec_size (n : Nat) (a : Array UInt8) : (toVec n a).toArray.size = n := by simp

end CC
end ChaChaPoly
