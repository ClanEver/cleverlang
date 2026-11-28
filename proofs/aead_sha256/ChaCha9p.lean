import ChaCha9pLemmas

/-!
# `chacha9p`: nine ChaCha20 blocks (two 4-lane groups and one scalar block) and 36 Poly1305 blocks

The 51-component loop state projects to the two lane groups (`proj16 l ∘ xs9`, `proj16 l ∘ ys9`), the scalar
block (`zs9`) and the Poly1305 accumulator (`ps9`); each pass is `innerBlock` on all nine blocks and three
block steps of `polyFull` over `cb` (which the loop does not write).
-/

namespace ChaChaPoly
namespace CC
open Rfc8439 Bytes
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

theorem toU32_8 : (8 : Nat).toUInt32 = 8 := rfl

theorem bind_ok_ex {ε α β : Type} (a : α) (f : α → Except ε β) (Q : β → Prop) (h : ∃ x, f a = .ok x ∧ Q x) :
    ∃ x, (Except.ok a >>= f) = .ok x ∧ Q x := h

set_option maxHeartbeats 2000000 in
theorem chacha9p_spec (o cb inp : Vector UInt8 576) (st : Vector UInt32 16) (ctr : UInt32) (skip : Bool)
    (h0 h1 h2 r0 r1 s1 : UInt64) :
    ∃ o', chacha9p o cb inp st ctr skip h0 h1 h2 r0 r1 s1 =
        .ok ((if skip then (h0, h1, h2) else polyFull h0 h1 h2 r0 r1 s1 cb.toArray), o', o') ∧
      ∀ k, k < 576 → o'.toArray.getD k 0 = inp.toArray.getD k 0 ^^^ ksByte st ctr k := by
  apply ex9
  unfold chacha9p
  simp only [forIn_r64', Range64.forIn_eq, UInt64.reduceToNat, Nat.reduceSub]
  refine loopNat_except_inv (fun j s => (∀ l, l < 4 →
      proj16 l (xs9 s) = iter innerBlock j (st.set 12 (ctr + l.toUInt32)) ∧
      proj16 l (ys9 s) = iter innerBlock j (st.set 12 (ctr + 4 + l.toUInt32))) ∧
      zs9 s = iter innerBlock j (st.set 12 (ctr + 8)) ∧
      ps9 s = foldNat 0 (3 * j) (h0, h1, h2) (PF cb r0 r1 s1)) _ 10 0 _ _ _ ⟨?_, ?_, ?_⟩ ?_ ?_
  · intro l hl
    exact ⟨init16 st _ ctr (lanesX ctr) l hl, init16 st _ (ctr + 4) (lanesY ctr) l hl⟩
  · apply Vector.ext; intro i hi
    simp only [zs9, iter, Vector.getElem_set]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [idxU]
  · rfl
  · intro j s _ hj ⟨hxy, hz, hp⟩
    rw [loopNat_except_pure]
    simp only [except_ok_bind, except_pure_ok]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · intro l hl
      constructor
      · rw [iter_succ', ← (hxy l hl).1]
        simp only [xs9, proj16, innerBlock_eq, ib, qr2_p0, qr2_p1, qr2_p2, qr2_p3, qr2_p4, qr2_p5, qr2_p6, qr2_p7, qr_l1 _ _ _ _ _ hl, qr_l2 _ _ _ _ _ hl,
          qr_l3 _ _ _ _ _ hl, qr_l4 _ _ _ _ _ hl]
      · rw [iter_succ', ← (hxy l hl).2]
        simp only [ys9, proj16, innerBlock_eq, ib, qr2_p0, qr2_p1, qr2_p2, qr2_p3, qr2_p4, qr2_p5, qr2_p6, qr2_p7, qr_l1 _ _ _ _ _ hl, qr_l2 _ _ _ _ _ hl,
          qr_l3 _ _ _ _ _ hl, qr_l4 _ _ _ _ _ hl]
    · rw [iter_succ', ← hz]
      simp only [zs9, innerBlock_eq, ib, qrs2_p0, qrs2_p1, qrs2_p2, qrs2_p3, qrs2_p4, qrs2_p5, qrs2_p6, qrs2_p7]
    · simp only [ps9] at hp ⊢
      rw [Nat.mul_succ, foldNat_add, ← hp, poly_inner _ _ _ _ _ (by omega), Nat.zero_add]
  · intro b ⟨hxy, hz, hp⟩
    rw [loopNat_except_pure]
    apply bind_ok_ex
    apply put4b_bind _ _ _ 0 0 rfl (by decide)
    intro o1 c1 ho1 hc1
    have hO1 := step_vs _ inp 0 (Or.inl rfl) o1 0 _ _ _ _ ho1
    have hC1 := step_vs _ inp 0 (Or.inl rfl) c1 0 _ _ _ _ hc1
    clear ho1 hc1
    apply put4b_bind _ _ _ 1 1 rfl (by decide)
    intro o2 c2 ho2 hc2
    have hO2 := step_vs _ inp 0 (Or.inl rfl) o2 1 _ _ _ _ ho2
    have hC2 := step_vs _ inp 0 (Or.inl rfl) c2 1 _ _ _ _ hc2
    clear ho2 hc2
    apply put4b_bind _ _ _ 2 2 rfl (by decide)
    intro o3 c3 ho3 hc3
    have hO3 := step_vs _ inp 0 (Or.inl rfl) o3 2 _ _ _ _ ho3
    have hC3 := step_vs _ inp 0 (Or.inl rfl) c3 2 _ _ _ _ hc3
    clear ho3 hc3
    apply put4b_bind _ _ _ 3 3 rfl (by decide)
    intro o4 c4 ho4 hc4
    have hO4 := step_vs _ inp 0 (Or.inl rfl) o4 3 _ _ _ _ ho4
    have hC4 := step_vs _ inp 0 (Or.inl rfl) c4 3 _ _ _ _ hc4
    clear ho4 hc4
    apply put4b_bind _ _ _ 0 0 rfl (by decide)
    intro o5 c5 ho5 hc5
    have hO5 := step_vs _ inp 256 (Or.inr rfl) o5 0 _ _ _ _ ho5
    have hC5 := step_vs _ inp 256 (Or.inr rfl) c5 0 _ _ _ _ hc5
    clear ho5 hc5
    apply put4b_bind _ _ _ 1 1 rfl (by decide)
    intro o6 c6 ho6 hc6
    have hO6 := step_vs _ inp 256 (Or.inr rfl) o6 1 _ _ _ _ ho6
    have hC6 := step_vs _ inp 256 (Or.inr rfl) c6 1 _ _ _ _ hc6
    clear ho6 hc6
    apply put4b_bind _ _ _ 2 2 rfl (by decide)
    intro o7 c7 ho7 hc7
    have hO7 := step_vs _ inp 256 (Or.inr rfl) o7 2 _ _ _ _ ho7
    have hC7 := step_vs _ inp 256 (Or.inr rfl) c7 2 _ _ _ _ hc7
    clear ho7 hc7
    apply put4b_bind _ _ _ 3 3 rfl (by decide)
    intro o8 c8 ho8 hc8
    have hO8 := step_vs _ inp 256 (Or.inr rfl) o8 3 _ _ _ _ ho8
    have hC8 := step_vs _ inp 256 (Or.inr rfl) c8 3 _ _ _ _ hc8
    clear ho8 hc8
    have hX := chain4 _ _ _ _ _ inp 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hO1 hO2 hO3 hO4
    have hY := chain4 _ _ _ _ _ inp 256 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hO5 hO6 hO7 hO8
    have hXc := chain4 _ _ _ _ _ inp 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC1 hC2 hC3 hC4
    have hYc := chain4 _ _ _ _ _ inp 256 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC5 hC6 hC7 hC8
    clear hO1 hO2 hO3 hO4 hO5 hO6 hO7 hO8 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
    refine ⟨_, rfl, ?_, fin_pair _ _ (fun k => inp.toArray.getD k 0 ^^^ ksByte st ctr k) ?_ ?_⟩
    · simp only [ps9, Nat.zero_add, Nat.reduceMul] at hp
      rw [polyFull_eq, P1305.prod3_eta, show (36 : Nat) = 30 + 6 from rfl, foldNat_add, Nat.zero_add, ← hp]
      by_cases hs : skip = true
      · rw [if_pos hs, if_pos hs]
      · rw [if_neg hs, if_neg hs]
        apply foldNat_congr
        intro i s _ hi
        obtain ⟨e1, e2⟩ := off16 i (by omega)
        rw [e1, e2, PF, load_blk _ _ 0 (Or.inl rfl), load_blk _ _ 8 (Or.inr rfl)]
    all_goals dsimp only at hX hY hXc hYc
    all_goals have hzR : zs9 b = rounds (st.set 12 (ctr + (8 : Nat).toUInt32)) := by rw [hz, Nat.zero_add]; rfl
    all_goals have hbx : ∀ l, l < 4 → proj16 l (xs9 b) = rounds (st.set 12 (ctr + l.toUInt32)) :=
      fun l hl => by rw [(hxy l hl).1, Nat.zero_add]; rfl
    all_goals have hby : ∀ l, l < 4 → proj16 l (ys9 b) = rounds (st.set 12 (ctr + (4 : Nat).toUInt32 + l.toUInt32)) :=
      fun l hl => by rw [(hxy l hl).2, Nat.zero_add]; rfl
    · intro k hk
      simp only [getD_toVec_arr _ _ _ hk, getD_storeLe64, size_storeLe64, toVec_size, Vector.size_toArray]
      by_cases hz5 : 512 ≤ k
      · rcases (by omega : (k - 512) / 4 = 0 ∨ (k - 512) / 4 = 1 ∨ (k - 512) / 4 = 2 ∨ (k - 512) / 4 = 3 ∨ (k - 512) / 4 = 4 ∨ (k - 512) / 4 = 5 ∨ (k - 512) / 4 = 6 ∨ (k - 512) / 4 = 7 ∨ (k - 512) / 4 = 8 ∨ (k - 512) / 4 = 9 ∨ (k - 512) / 4 = 10 ∨ (k - 512) / 4 = 11 ∨ (k - 512) / 4 = 12 ∨ (k - 512) / 4 = 13 ∨ (k - 512) / 4 = 14 ∨ (k - 512) / 4 = 15) with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 512 + (k - 512) = k by omega, if_pos (show k - 512 < 4 by omega),
            ks_eq' st ctr k 0 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 512) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 0 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 512 + (k - 512) = k by omega, if_neg (show ¬ (k - 512 < 4) by omega),
            ks_eq' st ctr k 1 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 512) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 1 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 520 + (k - 520) = k by omega, if_pos (show k - 520 < 4 by omega),
            ks_eq' st ctr k 2 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 520) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 2 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 520 + (k - 520) = k by omega, if_neg (show ¬ (k - 520 < 4) by omega),
            ks_eq' st ctr k 3 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 520) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 3 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 528 + (k - 528) = k by omega, if_pos (show k - 528 < 4 by omega),
            ks_eq' st ctr k 4 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 528) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 4 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 528 + (k - 528) = k by omega, if_neg (show ¬ (k - 528 < 4) by omega),
            ks_eq' st ctr k 5 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 528) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 5 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 536 + (k - 536) = k by omega, if_pos (show k - 536 < 4 by omega),
            ks_eq' st ctr k 6 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 536) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 6 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 536 + (k - 536) = k by omega, if_neg (show ¬ (k - 536 < 4) by omega),
            ks_eq' st ctr k 7 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 536) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 7 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 544 + (k - 544) = k by omega, if_pos (show k - 544 < 4 by omega),
            ks_eq' st ctr k 8 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 544) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 8 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 544 + (k - 544) = k by omega, if_neg (show ¬ (k - 544 < 4) by omega),
            ks_eq' st ctr k 9 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 544) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 9 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 552 + (k - 552) = k by omega, if_pos (show k - 552 < 4 by omega),
            ks_eq' st ctr k 10 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 552) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 10 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 552 + (k - 552) = k by omega, if_neg (show ¬ (k - 552 < 4) by omega),
            ks_eq' st ctr k 11 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 552) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 11 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 560 + (k - 560) = k by omega, if_pos (show k - 560 < 4 by omega),
            ks_eq' st ctr k 12 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 560) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 12 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 560 + (k - 560) = k by omega, if_neg (show ¬ (k - 560 < 4) by omega),
            ks_eq' st ctr k 13 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 560) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 13 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 568 + (k - 568) = k by omega, if_pos (show k - 568 < 4 by omega),
            ks_eq' st ctr k 14 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 568) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 14 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 568 + (k - 568) = k by omega, if_neg (show ¬ (k - 568 < 4) by omega),
            ks_eq' st ctr k 15 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 568) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 15 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
      · repeat rw [if_neg (by omega)]
        rw [hY k hk]
        by_cases hy : 256 ≤ k
        · rw [if_pos ⟨hy, by omega⟩, UInt8.xor_comm, ks_eq' st ctr k ((k - 256) % 64 / 4) ((k - 256) % 4)
            (4 + (k - 256) / 64) (by omega) (by omega) (by omega) (by omega), u32_add_lit ctr 4 _ (by omega)]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          exact lanes_fin st (ctr + (4 : Nat).toUInt32) _ (ys9 b) (lanesY ctr) hby ((k - 256) / 64) ((k - 256) % 64 / 4) ((k - 256) % 4) (by omega) (by omega) (by omega)
        · rw [if_neg (by omega), hX k hk, if_pos ⟨by omega, by omega⟩, UInt8.xor_comm, ks_eq' st ctr k ((k - 0) % 64 / 4)
            ((k - 0) % 4) ((k - 0) / 64) (by omega) (by omega) (by omega) (by omega)]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          exact lanes_fin st ctr _ (xs9 b) (lanesX ctr) hbx ((k - 0) / 64) ((k - 0) % 64 / 4) ((k - 0) % 4) (by omega) (by omega) (by omega)
    · intro k hk
      simp only [getD_toVec_arr _ _ _ hk, getD_storeLe64, size_storeLe64, toVec_size, Vector.size_toArray]
      by_cases hz5 : 512 ≤ k
      · rcases (by omega : (k - 512) / 4 = 0 ∨ (k - 512) / 4 = 1 ∨ (k - 512) / 4 = 2 ∨ (k - 512) / 4 = 3 ∨ (k - 512) / 4 = 4 ∨ (k - 512) / 4 = 5 ∨ (k - 512) / 4 = 6 ∨ (k - 512) / 4 = 7 ∨ (k - 512) / 4 = 8 ∨ (k - 512) / 4 = 9 ∨ (k - 512) / 4 = 10 ∨ (k - 512) / 4 = 11 ∨ (k - 512) / 4 = 12 ∨ (k - 512) / 4 = 13 ∨ (k - 512) / 4 = 14 ∨ (k - 512) / 4 = 15) with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 512 + (k - 512) = k by omega, if_pos (show k - 512 < 4 by omega),
            ks_eq' st ctr k 0 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 512) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 0 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 512 + (k - 512) = k by omega, if_neg (show ¬ (k - 512 < 4) by omega),
            ks_eq' st ctr k 1 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 512) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 1 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 520 + (k - 520) = k by omega, if_pos (show k - 520 < 4 by omega),
            ks_eq' st ctr k 2 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 520) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 2 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 520 + (k - 520) = k by omega, if_neg (show ¬ (k - 520 < 4) by omega),
            ks_eq' st ctr k 3 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 520) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 3 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 528 + (k - 528) = k by omega, if_pos (show k - 528 < 4 by omega),
            ks_eq' st ctr k 4 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 528) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 4 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 528 + (k - 528) = k by omega, if_neg (show ¬ (k - 528 < 4) by omega),
            ks_eq' st ctr k 5 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 528) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 5 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 536 + (k - 536) = k by omega, if_pos (show k - 536 < 4 by omega),
            ks_eq' st ctr k 6 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 536) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 6 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 536 + (k - 536) = k by omega, if_neg (show ¬ (k - 536 < 4) by omega),
            ks_eq' st ctr k 7 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 536) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 7 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 544 + (k - 544) = k by omega, if_pos (show k - 544 < 4 by omega),
            ks_eq' st ctr k 8 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 544) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 8 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 544 + (k - 544) = k by omega, if_neg (show ¬ (k - 544 < 4) by omega),
            ks_eq' st ctr k 9 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 544) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 9 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 552 + (k - 552) = k by omega, if_pos (show k - 552 < 4 by omega),
            ks_eq' st ctr k 10 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 552) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 10 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 552 + (k - 552) = k by omega, if_neg (show ¬ (k - 552 < 4) by omega),
            ks_eq' st ctr k 11 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 552) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 11 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 560 + (k - 560) = k by omega, if_pos (show k - 560 < 4 by omega),
            ks_eq' st ctr k 12 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 560) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 12 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 560 + (k - 560) = k by omega, if_neg (show ¬ (k - 560 < 4) by omega),
            ks_eq' st ctr k 13 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 560) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 13 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 568 + (k - 568) = k by omega, if_pos (show k - 568 < 4 by omega),
            ks_eq' st ctr k 14 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 568) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 14 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
        · repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
          rw [zbyte _ _ _ (by omega), show 568 + (k - 568) = k by omega, if_neg (show ¬ (k - 568 < 4) by omega),
            ks_eq' st ctr k 15 (k % 4) 8 (by omega) (by omega) (by omega) (by omega), show (k - 568) % 4 = k % 4 by omega]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          rw [blockOf_byte st _ 15 (k % 4) (by decide) (by omega), ← hzR,]
          simp only [Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff]
          rfl
      · repeat rw [if_neg (by omega)]
        rw [hYc k hk]
        by_cases hy : 256 ≤ k
        · rw [if_pos ⟨hy, by omega⟩, UInt8.xor_comm, ks_eq' st ctr k ((k - 256) % 64 / 4) ((k - 256) % 4)
            (4 + (k - 256) / 64) (by omega) (by omega) (by omega) (by omega), u32_add_lit ctr 4 _ (by omega)]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          exact lanes_fin st (ctr + (4 : Nat).toUInt32) _ (ys9 b) (lanesY ctr) hby ((k - 256) / 64) ((k - 256) % 64 / 4) ((k - 256) % 4) (by omega) (by omega) (by omega)
        · rw [if_neg (by omega), hXc k hk, if_pos ⟨by omega, by omega⟩, UInt8.xor_comm, ks_eq' st ctr k ((k - 0) % 64 / 4)
            ((k - 0) % 4) ((k - 0) / 64) (by omega) (by omega) (by omega) (by omega)]
          refine congrArg (fun x => inp.toArray.getD k 0 ^^^ x) ?_
          exact lanes_fin st ctr _ (xs9 b) (lanesX ctr) hbx ((k - 0) / 64) ((k - 0) % 64 / 4) ((k - 0) % 4) (by omega) (by omega) (by omega)

end CC
end ChaChaPoly
