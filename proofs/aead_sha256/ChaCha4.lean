import ChaChaStore

/-!
# `chacha4Ks` and `chacha4`: four ChaCha20 blocks in the four lanes

The loop state is sixteen `Vec<U32, 4>`; lane `l` of it (`proj16 l`) is an RFC 8439 state, and one
pass of the loop body is `innerBlock` on every lane. `put4Ks`/`put4` transpose and store (and xor).
-/

namespace ChaChaPoly
namespace CC
open Rfc8439 Bytes
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

abbrev V4 := Vector UInt32 4
abbrev T16 := V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4 × V4

theorem qr_l1 (a b c d : V4) (l : Nat) (hl : l < 4) :
    idxU (qr a b c d).1 l = (quarterRound (idxU a l) (idxU b l) (idxU c l) (idxU d l)).1 := by
  rw [← qr_lane _ _ _ _ _ hl]; rfl
theorem qr_l2 (a b c d : V4) (l : Nat) (hl : l < 4) :
    idxU (qr a b c d).2.1 l = (quarterRound (idxU a l) (idxU b l) (idxU c l) (idxU d l)).2.1 := by
  rw [← qr_lane _ _ _ _ _ hl]; rfl
theorem qr_l3 (a b c d : V4) (l : Nat) (hl : l < 4) :
    idxU (qr a b c d).2.2.1 l = (quarterRound (idxU a l) (idxU b l) (idxU c l) (idxU d l)).2.2.1 := by
  rw [← qr_lane _ _ _ _ _ hl]; rfl
theorem qr_l4 (a b c d : V4) (l : Nat) (hl : l < 4) :
    idxU (qr a b c d).2.2.2 l = (quarterRound (idxU a l) (idxU b l) (idxU c l) (idxU d l)).2.2.2 := by
  rw [← qr_lane _ _ _ _ _ hl]; rfl
def proj16 (l : Nat) (s : T16) : State :=
  #v[idxU s.1 l, idxU s.2.1 l, idxU s.2.2.1 l, idxU s.2.2.2.1 l, idxU s.2.2.2.2.1 l, idxU s.2.2.2.2.2.1 l,
     idxU s.2.2.2.2.2.2.1 l, idxU s.2.2.2.2.2.2.2.1 l, idxU s.2.2.2.2.2.2.2.2.1 l, idxU s.2.2.2.2.2.2.2.2.2.1 l,
     idxU s.2.2.2.2.2.2.2.2.2.2.1 l, idxU s.2.2.2.2.2.2.2.2.2.2.2.1 l, idxU s.2.2.2.2.2.2.2.2.2.2.2.2.1 l,
     idxU s.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l, idxU s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l, idxU s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 l]

def sel4 (a b c d : V4) (m : Nat) : V4 := if m = 0 then a else if m = 1 then b else if m = 2 then c else d

theorem off_facts (g : UInt64) (G : Nat) (hg : g.toNat = G) (hG : G < 4) :
    U64.mulC 16 g = .ok (16 * g) ∧ (16 * g).toNat = 16 * G ∧
    U64.addC 64 (16 * g) = .ok (64 + 16 * g) ∧ (64 + 16 * g).toNat = 64 + 16 * G ∧
    U64.addC 128 (16 * g) = .ok (128 + 16 * g) ∧ (128 + 16 * g).toNat = 128 + 16 * G ∧
    U64.addC 192 (16 * g) = .ok (192 + 16 * g) ∧ (192 + 16 * g).toNat = 192 + 16 * G := by
  have e : (16 * g).toNat = 16 * G := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  refine ⟨?_, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [U64.mulC, BitVec.umulOverflow, UInt64.toNat_toBitVec, UInt64.reduceToNat]
    rw [if_neg (by simp; omega)]
  · simp only [U64.addC, BitVec.uaddOverflow, UInt64.toNat_toBitVec, UInt64.reduceToNat, e]
    rw [if_neg (by simp; omega)]
  · rw [UInt64.toNat_add, e]; simp only [UInt64.reduceToNat]; omega
  · simp only [U64.addC, BitVec.uaddOverflow, UInt64.toNat_toBitVec, UInt64.reduceToNat, e]
    rw [if_neg (by simp; omega)]
  · rw [UInt64.toNat_add, e]; simp only [UInt64.reduceToNat]; omega
  · simp only [U64.addC, BitVec.uaddOverflow, UInt64.toNat_toBitVec, UInt64.reduceToNat, e]
    rw [if_neg (by simp; omega)]
  · rw [UInt64.toNat_add, e]; simp only [UInt64.reduceToNat]; omega

theorem put4Ks_spec (o : Vector UInt8 256) (g : UInt64) (G : Nat) (hg : g.toNat = G) (hG : G < 4) (a b c d : V4) :
    ∃ o', put4Ks o g a b c d = .ok o' ∧ ∀ k, k < 256 → o'.toArray.getD k 0 =
      if (k % 64) / 16 = G then bt (idxU (sel4 a b c d ((k % 16) / 4)) (k / 64)) (k % 4) else o.toArray.getD k 0 := by
  obtain ⟨m1, e1, a2, e2, a3, e3, a4, e4⟩ := off_facts g G hg hG
  unfold put4Ks
  simp only [m1, a2, a3, a4, e1, e2, e3, e4, except_ok_bind, chkRange, Vector.size_toArray]
  repeat rw [if_pos (by omega)]
  simp only [except_ok_bind]
  refine ⟨_, rfl, ?_⟩
  intro k hk
  rw [getD_toVec_arr _ _ _ hk, getD_vstore4, getD_toVec_arr _ _ _ hk, getD_vstore4, getD_toVec_arr _ _ _ hk, getD_vstore4,
    getD_toVec_arr _ _ _ hk, getD_vstore4]
  simp only [Vector.size_toArray, toVec_size, size_vstore4]
  by_cases hc : k % 64 / 16 = G
  · rw [if_pos hc]
    rcases (by omega : k / 64 = 0 ∨ k / 64 = 1 ∨ k / 64 = 2 ∨ k / 64 = 3) with h | h | h | h
    · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      rw [show (k - (16 * G)) / 4 = k % 16 / 4 by omega, show (k - (16 * G)) % 4 = k % 4 by omega, h]
      rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
        rw [hm] <;> rfl
    · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      rw [show (k - (64 + 16 * G)) / 4 = k % 16 / 4 by omega, show (k - (64 + 16 * G)) % 4 = k % 4 by omega, h]
      rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
        rw [hm] <;> rfl
    · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      rw [show (k - (128 + 16 * G)) / 4 = k % 16 / 4 by omega, show (k - (128 + 16 * G)) % 4 = k % 4 by omega, h]
      rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
        rw [hm] <;> rfl
    · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      rw [show (k - (192 + 16 * G)) / 4 = k % 16 / 4 by omega, show (k - (192 + 16 * G)) % 4 = k % 4 by omega, h]
      rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
        rw [hm] <;> rfl
  · rw [if_neg hc]
    repeat rw [if_neg (by omega)]

theorem put4_spec (o inp : Vector UInt8 256) (g : UInt64) (G : Nat) (hg : g.toNat = G) (hG : G < 4) (a b c d : V4) :
    ∃ o', put4 o inp g a b c d = .ok o' ∧ ∀ k, k < 256 → o'.toArray.getD k 0 =
      if (k % 64) / 16 = G then bt (idxU (sel4 a b c d ((k % 16) / 4)) (k / 64)) (k % 4) ^^^ inp.toArray.getD k 0 else o.toArray.getD k 0 := by
  obtain ⟨m1, e1, a2, e2, a3, e3, a4, e4⟩ := off_facts g G hg hG
  unfold put4
  simp only [m1, a2, a3, a4, e1, e2, e3, e4, except_ok_bind, chkRange, Vector.size_toArray]
  repeat rw [if_pos (by omega)]
  simp only [except_ok_bind]
  refine ⟨_, rfl, ?_⟩
  intro k hk
  rw [getD_toVec_arr _ _ _ hk, getD_vstore4, getD_toVec_arr _ _ _ hk, getD_vstore4, getD_toVec_arr _ _ _ hk, getD_vstore4,
    getD_toVec_arr _ _ _ hk, getD_vstore4]
  simp only [Vector.size_toArray, toVec_size, size_vstore4]
  by_cases hc : k % 64 / 16 = G
  · rw [if_pos hc]
    rcases (by omega : k / 64 = 0 ∨ k / 64 = 1 ∨ k / 64 = 2 ∨ k / 64 = 3) with h | h | h | h
    · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      rw [show (k - (16 * G)) / 4 = k % 16 / 4 by omega, show (k - (16 * G)) % 4 = k % 4 by omega,
        idxU_zipWith _ _ _ _ (by omega), vload4_lane _ _ _ (by omega), bt_xor, bt_loadLe32 _ _ _ (by omega),
        show 16 * G + 4 * (k % 16 / 4) + k % 4 = k by omega, h]
      rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
        rw [hm] <;> rfl
    · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      rw [show (k - (64 + 16 * G)) / 4 = k % 16 / 4 by omega, show (k - (64 + 16 * G)) % 4 = k % 4 by omega,
        idxU_zipWith _ _ _ _ (by omega), vload4_lane _ _ _ (by omega), bt_xor, bt_loadLe32 _ _ _ (by omega),
        show 64 + 16 * G + 4 * (k % 16 / 4) + k % 4 = k by omega, h]
      rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
        rw [hm] <;> rfl
    · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      rw [show (k - (128 + 16 * G)) / 4 = k % 16 / 4 by omega, show (k - (128 + 16 * G)) % 4 = k % 4 by omega,
        idxU_zipWith _ _ _ _ (by omega), vload4_lane _ _ _ (by omega), bt_xor, bt_loadLe32 _ _ _ (by omega),
        show 128 + 16 * G + 4 * (k % 16 / 4) + k % 4 = k by omega, h]
      rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
        rw [hm] <;> rfl
    · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      rw [show (k - (192 + 16 * G)) / 4 = k % 16 / 4 by omega, show (k - (192 + 16 * G)) % 4 = k % 4 by omega,
        idxU_zipWith _ _ _ _ (by omega), vload4_lane _ _ _ (by omega), bt_xor, bt_loadLe32 _ _ _ (by omega),
        show 192 + 16 * G + 4 * (k % 16 / 4) + k % 4 = k by omega, h]
      rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
        rw [hm] <;> rfl
  · rw [if_neg hc]
    repeat rw [if_neg (by omega)]

/-- The `w`-th of sixteen lane vectors. -/
def sel16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : V4) (w : Nat) : V4 :=
  [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15].getD w default

theorem put4Ks4 (o : Vector UInt8 256) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : V4)
    (Q : Vector UInt8 256 → Prop)
    (hQ : ∀ o', (∀ k, k < 256 → o'.toArray.getD k 0 =
      bt (idxU (sel16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ((k % 64) / 4)) (k / 64)) (k % 4)) → Q o') :
    ∃ o', (put4Ks o 0 a0 a1 a2 a3 >>= fun t0 => put4Ks t0 1 a4 a5 a6 a7 >>= fun t1 =>
      put4Ks t1 2 a8 a9 a10 a11 >>= fun t2 => put4Ks t2 3 a12 a13 a14 a15 >>= fun t3 => pure t3) =
        .ok o' ∧ Q o' := by
  obtain ⟨o1, e1, h1⟩ := put4Ks_spec o 0 0 rfl (by decide) a0 a1 a2 a3
  obtain ⟨o2, e2, h2⟩ := put4Ks_spec o1 1 1 rfl (by decide) a4 a5 a6 a7
  obtain ⟨o3, e3, h3⟩ := put4Ks_spec o2 2 2 rfl (by decide) a8 a9 a10 a11
  obtain ⟨o4, e4, h4⟩ := put4Ks_spec o3 3 3 rfl (by decide) a12 a13 a14 a15
  simp only [e1, e2, e3, e4, except_ok_bind, except_pure_ok]
  refine ⟨o4, rfl, hQ o4 ?_⟩
  intro k hk
  rw [h4 k hk, h3 k hk, h2 k hk, h1 k hk]
  rcases (by omega : k % 64 / 16 = 0 ∨ k % 64 / 16 = 1 ∨ k % 64 / 16 = 2 ∨ k % 64 / 16 = 3) with hG | hG | hG | hG <;>
    simp only [hG, ite_true, ite_false, show (0 : Nat) ≠ 1 from by decide, show (0 : Nat) ≠ 2 from by decide,
      show (0 : Nat) ≠ 3 from by decide, show (1 : Nat) ≠ 2 from by decide, show (1 : Nat) ≠ 3 from by decide,
      show (2 : Nat) ≠ 3 from by decide, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide,
      show (3 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, show (3 : Nat) ≠ 1 from by decide,
      show (3 : Nat) ≠ 2 from by decide] <;>
    rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
    rw [show k % 64 / 4 = 4 * (k % 64 / 16) + k % 16 / 4 by omega, hG, hm] <;> rfl

theorem put44 (o inp : Vector UInt8 256) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : V4)
    (Q : Vector UInt8 256 → Prop)
    (hQ : ∀ o', (∀ k, k < 256 → o'.toArray.getD k 0 =
      bt (idxU (sel16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ((k % 64) / 4)) (k / 64)) (k % 4) ^^^
        inp.toArray.getD k 0) → Q o') :
    ∃ o', (put4 o inp 0 a0 a1 a2 a3 >>= fun t0 => put4 t0 inp 1 a4 a5 a6 a7 >>= fun t1 =>
      put4 t1 inp 2 a8 a9 a10 a11 >>= fun t2 => put4 t2 inp 3 a12 a13 a14 a15 >>= fun t3 => pure t3) =
        .ok o' ∧ Q o' := by
  obtain ⟨o1, e1, h1⟩ := put4_spec o inp 0 0 rfl (by decide) a0 a1 a2 a3
  obtain ⟨o2, e2, h2⟩ := put4_spec o1 inp 1 1 rfl (by decide) a4 a5 a6 a7
  obtain ⟨o3, e3, h3⟩ := put4_spec o2 inp 2 2 rfl (by decide) a8 a9 a10 a11
  obtain ⟨o4, e4, h4⟩ := put4_spec o3 inp 3 3 rfl (by decide) a12 a13 a14 a15
  simp only [e1, e2, e3, e4, except_ok_bind, except_pure_ok]
  refine ⟨o4, rfl, hQ o4 ?_⟩
  intro k hk
  rw [h4 k hk, h3 k hk, h2 k hk, h1 k hk]
  rcases (by omega : k % 64 / 16 = 0 ∨ k % 64 / 16 = 1 ∨ k % 64 / 16 = 2 ∨ k % 64 / 16 = 3) with hG | hG | hG | hG <;>
    simp only [hG, ite_true, ite_false, show (0 : Nat) ≠ 1 from by decide, show (0 : Nat) ≠ 2 from by decide,
      show (0 : Nat) ≠ 3 from by decide, show (1 : Nat) ≠ 2 from by decide, show (1 : Nat) ≠ 3 from by decide,
      show (2 : Nat) ≠ 3 from by decide, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide,
      show (3 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, show (3 : Nat) ≠ 1 from by decide,
      show (3 : Nat) ≠ 2 from by decide] <;>
    rcases (by omega : k % 16 / 4 = 0 ∨ k % 16 / 4 = 1 ∨ k % 16 / 4 = 2 ∨ k % 16 / 4 = 3) with hm | hm | hm | hm <;>
    rw [show k % 64 / 4 = 4 * (k % 64 / 16) + k % 16 / 4 by omega, hG, hm] <;> rfl

/-- Byte `4 w + j` of a block, from the rounds and the input words. -/
theorem blockOf_byte (st : Vector UInt32 16) (c : UInt32) (w j : Nat) (hw : w < 16) (hj : j < 4) :
    (blockOf st c)[4 * w + j]'(by omega) =
      bt ((rounds (st.set 12 c))[w] + (st.set 12 c)[w]) j := by
  simp only [blockOf, Vector.getElem_ofFn, bt, show (4 * w + j) / 4 = w by omega, show (4 * w + j) % 4 = j by omega]

/-- The serialized lanes after the rounds: lane `l`, word `w`, byte `j` is byte `4 w + j` of block
`c0 + l` (word 12 of the input is `S12`, lane `l` of which is `c0 + l`). -/
theorem lanes_fin (st : Vector UInt32 16) (c0 : UInt32) (S12 : V4) (b : T16)
    (hS : ∀ l, l < 4 → idxU S12 l = c0 + l.toUInt32)
    (hb : ∀ l, l < 4 → proj16 l b = rounds (st.set 12 (c0 + l.toUInt32)))
    (l w j : Nat) (hl : l < 4) (hw : w < 16) (hj : j < 4) :
    bt (idxU (sel16 (Vector.zipWith (fun x y => x + y) b.1 (Vector.replicate 4 (idxU st 0)))
      (Vector.zipWith (fun x y => x + y) b.2.1 (Vector.replicate 4 (idxU st 1)))
      (Vector.zipWith (fun x y => x + y) b.2.2.1 (Vector.replicate 4 (idxU st 2)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.1 (Vector.replicate 4 (idxU st 3)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.1 (Vector.replicate 4 (idxU st 4)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 5)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 6)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 7)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 8)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 9)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 10)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 11)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.2.2.2.2.2.1 S12)
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 13)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Vector.replicate 4 (idxU st 14)))
      (Vector.zipWith (fun x y => x + y) b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Vector.replicate 4 (idxU st 15))) w) l) j =
    (blockOf st (c0 + l.toUInt32))[4 * w + j]'(by omega) := by
  rw [blockOf_byte _ _ _ _ hw hj, ← hb l hl]
  have h12 := hS l hl
  generalize c0 + l.toUInt32 = c at h12
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [sel16, List.getD_cons_zero, List.getD_cons_succ, idxU_zipWith _ _ _ _ hl, idxU_replicate _ _ hl,
      Vector.getElem_set, h12] <;> simp [proj16, idxU, hl]

theorem lane12 (ctr : UInt32) (base : Vector UInt32 4) (c0 : UInt32)
    (hb : ∀ l, l < 4 → idxU base l = c0 + l.toUInt32) (l : Nat) (hl : l < 4) :
    idxU (Vector.zipWith (fun x y => x + y) (Vector.replicate 4 ctr) base) l = ctr + c0 + l.toUInt32 := by
  rw [idxU_zipWith _ _ _ _ hl, idxU_replicate _ _ hl, hb l hl, UInt32.add_assoc]

theorem ks_eq (st : Vector UInt32 16) (ctr : UInt32) (k : Nat) (hk : k < 256) :
    ksByte st ctr k = (blockOf st (ctr + (k / 64).toUInt32))[4 * (k % 64 / 4) + k % 4]'(by omega) := by
  unfold ksByte
  congr 1; omega

/-- The initial state and one pass of the loop: lane invariants. -/
theorem init16 (st : Vector UInt32 16) (S12 : V4) (c0 : UInt32) (hS : ∀ l, l < 4 → idxU S12 l = c0 + l.toUInt32)
    (l : Nat) (hl : l < 4) :
    proj16 l (Vector.replicate 4 (idxU st 0), Vector.replicate 4 (idxU st 1), Vector.replicate 4 (idxU st 2),
      Vector.replicate 4 (idxU st 3), Vector.replicate 4 (idxU st 4), Vector.replicate 4 (idxU st 5),
      Vector.replicate 4 (idxU st 6), Vector.replicate 4 (idxU st 7), Vector.replicate 4 (idxU st 8),
      Vector.replicate 4 (idxU st 9), Vector.replicate 4 (idxU st 10), Vector.replicate 4 (idxU st 11), S12,
      Vector.replicate 4 (idxU st 13), Vector.replicate 4 (idxU st 14), Vector.replicate 4 (idxU st 15)) =
    st.set 12 (c0 + l.toUInt32) := by
  apply Vector.ext; intro i hi
  simp only [proj16, Vector.getElem_set, idxU_replicate _ _ hl, hS l hl]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [idxU]


theorem chacha4Ks_spec (o : Vector UInt8 256) (st : Vector UInt32 16) (ctr : UInt32) :
    ∃ o', chacha4Ks o st ctr = .ok o' ∧ ∀ k, k < 256 → o'.toArray.getD k 0 = ksByte st ctr k := by
  have hS : ∀ l, l < 4 → idxU (Vector.zipWith (fun x y => x + y) (Vector.replicate 4 ctr) #v[(0 : UInt32), 1, 2, 3]) l =
      ctr + l.toUInt32 := by
    intro l hl
    rw [idxU_zipWith _ _ _ _ hl, idxU_replicate _ _ hl]
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl
  unfold chacha4Ks
  simp only [forIn_r32, Range32.forIn_eq, UInt32.reduceToNat, Nat.reduceSub]
  refine loopNat_except_inv (fun j s => ∀ l, l < 4 → proj16 l s = iter innerBlock j (st.set 12 (ctr + l.toUInt32))) _ 10 0 _ _ _ ?_ ?_ ?_
  · intro l hl
    exact init16 st _ ctr hS l hl
  · intro j s _ _ hI
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := s
    simp only []
    refine ⟨_, rfl, ?_⟩
    intro l hl
    rw [iter_succ', ← hI l hl]
    simp only [proj16, innerBlock_eq, ib, qr_l1 _ _ _ _ _ hl, qr_l2 _ _ _ _ _ hl, qr_l3 _ _ _ _ _ hl, qr_l4 _ _ _ _ _ hl]
  · intro b hb
    simp only [Nat.zero_add] at hb
    apply put4Ks4
    intro o' ho' k hk
    rw [ho' k hk, ks_eq _ _ _ hk]
    exact lanes_fin st ctr _ b hS hb _ _ _ (by omega) (by omega) (by omega)

theorem chacha4_spec (o inp : Vector UInt8 256) (st : Vector UInt32 16) (ctr : UInt32) :
    ∃ o', chacha4 o inp st ctr = .ok o' ∧
      ∀ k, k < 256 → o'.toArray.getD k 0 = inp.toArray.getD k 0 ^^^ ksByte st ctr k := by
  have hS : ∀ l, l < 4 → idxU (Vector.zipWith (fun x y => x + y) (Vector.replicate 4 ctr) #v[(0 : UInt32), 1, 2, 3]) l =
      ctr + l.toUInt32 := by
    intro l hl
    rw [idxU_zipWith _ _ _ _ hl, idxU_replicate _ _ hl]
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl
  unfold chacha4
  simp only [forIn_r32, Range32.forIn_eq, UInt32.reduceToNat, Nat.reduceSub]
  refine loopNat_except_inv (fun j s => ∀ l, l < 4 → proj16 l s = iter innerBlock j (st.set 12 (ctr + l.toUInt32))) _ 10 0 _ _ _ ?_ ?_ ?_
  · intro l hl
    exact init16 st _ ctr hS l hl
  · intro j s _ _ hI
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := s
    simp only []
    refine ⟨_, rfl, ?_⟩
    intro l hl
    rw [iter_succ', ← hI l hl]
    simp only [proj16, innerBlock_eq, ib, qr_l1 _ _ _ _ _ hl, qr_l2 _ _ _ _ _ hl, qr_l3 _ _ _ _ _ hl, qr_l4 _ _ _ _ _ hl]
  · intro b hb
    simp only [Nat.zero_add] at hb
    apply put44
    intro o' ho' k hk
    rw [ho' k hk, ks_eq _ _ _ hk, UInt8.xor_comm]
    rw [lanes_fin st ctr _ b hS hb _ _ _ (by omega) (by omega) (by omega)]

end CC
end ChaChaPoly
