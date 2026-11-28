import ChaCha4

/-!
# `chacha2s`: two scalar ChaCha20 blocks (counters 0 and 1)

The loop state is thirty-two words: block 0 (`projX`) and block 1 (`projY`); each loop pass is
`innerBlock` on both (`qrs2` is two RFC quarter rounds). The output stores are `storeLe32`.
-/

namespace ChaChaPoly
namespace CC
open Rfc8439 Bytes
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

abbrev T32 := UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 ×
  UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 ×
  UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

/-- Words 0..15 of the loop state (block 0). -/
def projX (b : T32) : State := #v[b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
/-- Words 16..31 of the loop state (block 1). -/
def projY (b : T32) : State := #v[b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

theorem qrs2_p0 (a b c d e f g h : UInt32) : (qrs2 a b c d e f g h).1 = (quarterRound a b c d).1 := rfl
theorem qrs2_p1 (a b c d e f g h : UInt32) : (qrs2 a b c d e f g h).2.1 = (quarterRound a b c d).2.1 := rfl
theorem qrs2_p2 (a b c d e f g h : UInt32) : (qrs2 a b c d e f g h).2.2.1 = (quarterRound a b c d).2.2.1 := rfl
theorem qrs2_p3 (a b c d e f g h : UInt32) : (qrs2 a b c d e f g h).2.2.2.1 = (quarterRound a b c d).2.2.2 := rfl
theorem qrs2_p4 (a b c d e f g h : UInt32) : (qrs2 a b c d e f g h).2.2.2.2.1 = (quarterRound e f g h).1 := rfl
theorem qrs2_p5 (a b c d e f g h : UInt32) : (qrs2 a b c d e f g h).2.2.2.2.2.1 = (quarterRound e f g h).2.1 := rfl
theorem qrs2_p6 (a b c d e f g h : UInt32) : (qrs2 a b c d e f g h).2.2.2.2.2.2.1 = (quarterRound e f g h).2.2.1 := rfl
theorem qrs2_p7 (a b c d e f g h : UInt32) : (qrs2 a b c d e f g h).2.2.2.2.2.2.2 = (quarterRound e f g h).2.2.2 := rfl

theorem ks_eq' (st : Vector UInt32 16) (ctr : UInt32) (k w j L : Nat) (hk : k < 256 * 64) (hw : k % 64 / 4 = w)
    (hj : k % 4 = j) (hL : k / 64 = L) :
    ksByte st ctr k = (blockOf st (ctr + L.toUInt32))[4 * w + j]'(by omega) := by
  unfold ksByte
  subst hw hj hL
  congr 1; omega

theorem fin2s (st : Vector UInt32 16) (c : UInt32) (R : State) (hR : R = rounds (st.set 12 c)) (w : Nat)
    (j : Nat) (hw : w < 16) (hj : j < 4) (x s : UInt32) (hx : x = R[w]) (hs : s = (st.set 12 c)[w]) :
    bt (x + s) j = (blockOf st c)[4 * w + j]'(by omega) := by
  rw [blockOf_byte st c w j hw hj, hx, hs, hR]

theorem id_bind' {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl
theorem id_pure' {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-- The loop invariant: both blocks are `j` double rounds in. -/
def I2 (st : Vector UInt32 16) (j : Nat) (b : T32) : Prop :=
  projX b = iter innerBlock j (st.set 12 0) ∧ projY b = iter innerBlock j (st.set 12 1)

set_option maxHeartbeats 4000000 in
theorem chacha2s_spec (o : Vector UInt8 256) (st : Vector UInt32 16) (k : Nat) (hk : k < 128) :
    (chacha2s o st).toArray.getD k 0 = ksByte st 0 k := by
  unfold chacha2s
  simp only [forIn_r32, Range32.forIn_eq, UInt32.reduceToNat, Nat.reduceSub, Id.run]
  generalize hL : loopNat (m := Id) _ _ _ _ = b
  have hI : I2 st (0 + 10) b := by
    rw [← hL]
    refine loopNat_id_inv (I2 st) _ 10 0 _ ⟨?_, ?_⟩ ?_
    · apply Vector.ext; intro i hi
      simp only [projX, iter, Vector.getElem_set]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [idxU]
    · apply Vector.ext; intro i hi
      simp only [projY, iter, Vector.getElem_set]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [idxU]
    · intro j b _ _ ⟨hx, hy⟩
      unfold I2
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [iter_succ', ← hx]
        simp only [projX, innerBlock_eq, ib, qrs2_p0, qrs2_p1, qrs2_p2, qrs2_p3, qrs2_p4, qrs2_p5, qrs2_p6, qrs2_p7]
      · rw [iter_succ', ← hy]
        simp only [projY, innerBlock_eq, ib, qrs2_p0, qrs2_p1, qrs2_p2, qrs2_p3, qrs2_p4, qrs2_p5, qrs2_p6, qrs2_p7]
  have hk' : k < 256 := by omega
  simp only [id_bind', id_pure']
  simp only [getD_toVec_arr _ _ _ hk', getD_storeLe32, toVec_size, Vector.size_toArray, size_storeLe32]
  rcases (by omega : k / 4 = 0 ∨ k / 4 = 1 ∨ k / 4 = 2 ∨ k / 4 = 3 ∨ k / 4 = 4 ∨ k / 4 = 5 ∨ k / 4 = 6 ∨ k / 4 = 7 ∨ k / 4 = 8 ∨ k / 4 = 9 ∨ k / 4 = 10 ∨ k / 4 = 11 ∨ k / 4 = 12 ∨ k / 4 = 13 ∨ k / 4 = 14 ∨ k / 4 = 15 ∨ k / 4 = 16 ∨ k / 4 = 17 ∨ k / 4 = 18 ∨ k / 4 = 19 ∨ k / 4 = 20 ∨ k / 4 = 21 ∨ k / 4 = 22 ∨ k / 4 = 23 ∨ k / 4 = 24 ∨ k / 4 = 25 ∨ k / 4 = 26 ∨ k / 4 = 27 ∨ k / 4 = 28 ∨ k / 4 = 29 ∨ k / 4 = 30 ∨ k / 4 = 31) with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 0 = k % 4 by omega, ks_eq' st 0 k 0 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 0 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 4 = k % 4 by omega, ks_eq' st 0 k 1 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 1 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 8 = k % 4 by omega, ks_eq' st 0 k 2 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 2 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 12 = k % 4 by omega, ks_eq' st 0 k 3 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 3 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 16 = k % 4 by omega, ks_eq' st 0 k 4 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 4 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 20 = k % 4 by omega, ks_eq' st 0 k 5 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 5 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 24 = k % 4 by omega, ks_eq' st 0 k 6 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 6 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 28 = k % 4 by omega, ks_eq' st 0 k 7 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 7 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 32 = k % 4 by omega, ks_eq' st 0 k 8 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 8 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 36 = k % 4 by omega, ks_eq' st 0 k 9 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 9 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 40 = k % 4 by omega, ks_eq' st 0 k 10 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 10 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 44 = k % 4 by omega, ks_eq' st 0 k 11 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 11 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 48 = k % 4 by omega, ks_eq' st 0 k 12 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 12 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 52 = k % 4 by omega, ks_eq' st 0 k 13 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 13 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 56 = k % 4 by omega, ks_eq' st 0 k 14 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 14 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 60 = k % 4 by omega, ks_eq' st 0 k 15 (k % 4) 0 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.1.trans (by simp only [Nat.zero_add, rounds, show (0 : Nat).toUInt32 = 0 from rfl, UInt32.zero_add])) 15 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 64 = k % 4 by omega, ks_eq' st 0 k 0 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 0 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 68 = k % 4 by omega, ks_eq' st 0 k 1 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 1 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 72 = k % 4 by omega, ks_eq' st 0 k 2 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 2 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 76 = k % 4 by omega, ks_eq' st 0 k 3 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 3 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 80 = k % 4 by omega, ks_eq' st 0 k 4 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 4 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 84 = k % 4 by omega, ks_eq' st 0 k 5 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 5 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 88 = k % 4 by omega, ks_eq' st 0 k 6 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 6 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 92 = k % 4 by omega, ks_eq' st 0 k 7 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 7 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 96 = k % 4 by omega, ks_eq' st 0 k 8 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 8 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 100 = k % 4 by omega, ks_eq' st 0 k 9 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 9 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 104 = k % 4 by omega, ks_eq' st 0 k 10 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 10 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 108 = k % 4 by omega, ks_eq' st 0 k 11 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 11 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 112 = k % 4 by omega, ks_eq' st 0 k 12 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 12 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 116 = k % 4 by omega, ks_eq' st 0 k 13 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 13 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 120 = k % 4 by omega, ks_eq' st 0 k 14 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 14 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])
  · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [show k - 124 = k % 4 by omega, ks_eq' st 0 k 15 (k % 4) 1 (by omega) (by omega) (by omega) (by omega)]
    exact fin2s st _ _ (hI.2.trans (by simp only [Nat.zero_add, rounds, show (1 : Nat).toUInt32 = 1 from rfl, UInt32.zero_add])) 15 _
      (by decide) (by omega) _ _ rfl (by simp [Vector.getElem_set, idxU])

end CC
end ChaChaPoly
