import ChaChaStore

/-!
# `xorPart`: the message xor a window of the key-stream buffer

A 16-byte vector loop over the whole chunks, then a scalar loop over the tail; both keep the
invariant "bytes below the loop index are `inp[t] ^^^ ks[koff + t]`, the rest are unchanged".
-/
namespace ChaChaPoly
namespace CC
open Bytes
set_option linter.unusedSimpArgs false

theorem vstore1_gen (off t : Nat) : ∀ (xs : List Nat) (s : Nat) (a : Array UInt8),
    (List.foldl (fun a (p : Nat × Nat) => (List.range 1).foldl (fun a j =>
      a.setIfInBounds (off + p.2 * 1 + j) (UInt8.ofNat (p.1 >>> (8 * (if false = true then 1 - 1 - j else j))))) a)
      a (xs.zipIdx s)).getD t 0 =
    if off + s ≤ t ∧ t < off + s + xs.length ∧ t < a.size then UInt8.ofNat (xs.getD (t - off - s) 0)
    else a.getD t 0
  | [], s, a => by
    simp only [List.zipIdx_nil, List.foldl_nil, List.length_nil, Nat.add_zero]; rw [if_neg (by omega)]
  | x :: xs, s, a => by
    rw [List.zipIdx_cons, List.foldl_cons, vstore1_gen off t xs (s + 1)]
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ite_false, Nat.mul_zero,
      Nat.shiftRight_zero, Nat.mul_one, Nat.add_zero, Array.size_setIfInBounds, getD_setIfInBounds, List.length_cons]
    by_cases h1 : off + s = t
    · subst h1
      simp only [show ¬ (off + (s + 1) ≤ off + s) by omega, false_and, ite_false, true_and,
        show off + s - off - s = 0 by omega, List.getD_cons_zero]
      by_cases h2 : off + s < a.size <;> simp [h2]
    · simp only [h1, false_and, ite_false]
      by_cases h3 : off + (s + 1) ≤ t ∧ t < off + (s + 1) + xs.length ∧ t < a.size
      · rw [if_pos h3, if_pos (by omega)]
        rw [show t - off - s = (t - off - (s + 1)) + 1 by omega, List.getD_cons_succ]
      · rw [if_neg h3, if_neg (by omega)]

theorem getD_vstore1 (a : Array UInt8) (v : Vector UInt8 16) (m : Nat) :
    (clvVStore 1 false a 0 (v.toList.map (·.toNat))).getD m 0 =
      if m < 16 ∧ m < a.size then v.toArray.getD m 0 else a.getD m 0 := by
  unfold clvVStore
  refine (vstore1_gen 0 m (v.toList.map (·.toNat)) 0 a).trans ?_
  simp only [Nat.zero_add, Nat.sub_zero, List.length_map, Vector.length_toList, Nat.zero_le, true_and]
  split
  · rename_i h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Vector.getElem?_toList, Array.getD_eq_getD_getElem?,
      Vector.getElem?_toArray]
    rw [Vector.getElem?_eq_getElem h.1]
    simp
  · rfl

theorem vload1_lane (a : Array UInt8) (off m : Nat) (hm : m < 16) :
    (clvVecOf 16 UInt8.ofNat (clvVLoad 1 false a off 16))[m] = a.getD (off + m) 0 := by
  unfold clvVecOf clvVLoad
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
    Option.map_some, Option.getD_some, List.range_one, List.foldl_cons, List.foldl_nil, Bool.false_eq_true,
    ite_false, Nat.mul_zero, Nat.shiftLeft_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero, UInt8.ofNat_toNat]

set_option linter.deprecated false
theorem vec_getD {n : Nat} (v : Vector UInt8 n) (m : Nat) (h : m < n) : v.toArray.getD m 0 = v[m] := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem xorPart_spec (o inp : Array UInt8) (ks : Vector UInt8 256) (koff : UInt64)
    (hsz : o.size = inp.size) (hk : koff.toNat + o.size ≤ 256) :
    ∃ o', xorPart o inp ks koff = .ok o' ∧ o'.size = o.size ∧
      ∀ i, i < o.size → o'.getD i 0 = inp.getD i 0 ^^^ ks.toArray.getD (koff.toNat + i) 0 := by
  have hn : (UInt64.ofNat o.size).toNat = o.size := by rw [UInt64.toNat_ofNat']; omega
  have hF : (UInt64.ofNat o.size / 16 * 16).toNat = o.size / 16 * 16 := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, hn]; simp only [UInt64.reduceToNat]; omega
  have ho : ∀ j, j < 2^64 → (UInt64.ofNat j).toNat = j := fun j h => by rw [UInt64.toNat_ofNat']; omega
  unfold xorPart
  simp only [forIn_r64', Range64.forIn_eq, chkRange, chkTrue, hF, hn, UInt64.toNat_zero, Nat.sub_zero,
    size_asub o 0 _ (show 0 + o.size / 16 * 16 ≤ o.size by omega),
    size_asub inp 0 _ (show 0 + o.size / 16 * 16 ≤ inp.size by omega)]
  rw [if_pos (by omega), if_pos (by omega)]
  simp only [except_ok_bind, beq_self_eq_true, ite_true, ho _ (show o.size / 16 * 16 / 16 < 2^64 by omega)]
  refine loopNat_except_inv (fun j b => b.size = o.size ∧ ∀ t, t < o.size → b.getD t 0 =
    if t < 16 * j then inp.getD t 0 ^^^ ks.toArray.getD (koff.toNat + t) 0 else o.getD t 0) _ _ 0 o _ _
    ⟨rfl, fun t _ => by rw [if_neg (by omega)]⟩ ?_ ?_
  · intro j b _ hj ⟨hbs, hb⟩
    have hj' : (UInt64.ofNat j).toNat = j := ho j (by omega)
    have hm : U64.mulC 16 (UInt64.ofNat j) = .ok (16 * UInt64.ofNat j) := by
      simp only [U64.mulC, BitVec.umulOverflow, UInt64.toNat_toBitVec, UInt64.reduceToNat, hj']
      rw [if_neg (by simp; omega)]
    have hm' : (16 * UInt64.ofNat j).toNat = 16 * j := by
      rw [UInt64.toNat_mul, hj']; simp only [UInt64.reduceToNat]; omega
    have ha : U64.addC koff (16 * UInt64.ofNat j) = .ok (koff + 16 * UInt64.ofNat j) := by
      simp only [U64.addC, BitVec.uaddOverflow, UInt64.toNat_toBitVec, hm']
      rw [if_neg (by simp; omega)]
    have ha' : (koff + 16 * UInt64.ofNat j).toNat = koff.toNat + 16 * j := by
      rw [UInt64.toNat_add, hm']; omega
    simp only [hm, ha, ha', hj', except_ok_bind, Vector.size_toArray]
    rw [if_pos (by omega)]
    simp only [except_ok_bind, except_pure_ok]
    refine ⟨_, rfl, by simp [size_asplice, hbs], ?_⟩
    intro t ht
    rw [getD_asplice, getD_asplice]
    simp only [size_asplice, size_asub b 0 _ (show 0 + o.size / 16 * 16 ≤ b.size by omega), toVec_size, hbs]
    by_cases h1 : 16 * j ≤ t ∧ t < 16 * j + 16
    · rw [if_pos (by omega), Nat.sub_zero, if_pos (by omega), getD_toVec_arr _ _ _ (by omega), getD_vstore1,
        if_pos (by simp; omega), vec_getD _ _ (by omega), Vector.getElem_zipWith, vload1_lane _ _ _ (by omega),
        vload1_lane _ _ _ (by omega), Nat.zero_add, getD_toVec_asub _ _ _ _ (by omega), getD_asub, if_pos (by omega),
        Nat.zero_add, if_pos (by omega)]
      congr 2 <;> omega
    · by_cases h2 : t < o.size / 16 * 16
      · rw [if_pos (by omega), Nat.sub_zero, if_neg (by omega), getD_asub, if_pos h2, Nat.zero_add, hb t ht]
        by_cases h3 : t < 16 * j
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
      · rw [if_neg (by omega), hb t ht, if_neg (by omega), if_neg (by omega)]
  · intro b ⟨hbs, hb⟩
    refine loopNat_except_inv (fun j b => b.size = o.size ∧ ∀ t, t < o.size → b.getD t 0 =
      if t < j then inp.getD t 0 ^^^ ks.toArray.getD (koff.toNat + t) 0 else o.getD t 0) _ _ _ b _ _
      ⟨hbs, fun t ht => by rw [hb t ht, show 16 * (0 + o.size / 16 * 16 / 16) = o.size / 16 * 16 by omega]⟩ ?_ ?_
    · intro j b hj1 hj2 ⟨hbs, hb⟩
      have hj' : (UInt64.ofNat j).toNat = j := ho j (by omega)
      have ha : U64.addC koff (UInt64.ofNat j) = .ok (koff + UInt64.ofNat j) := by
        simp only [U64.addC, BitVec.uaddOverflow, UInt64.toNat_toBitVec, hj']
        rw [if_neg (by simp; omega)]
      have ha' : (koff + UInt64.ofNat j).toNat = koff.toNat + j := by
        rw [UInt64.toNat_add, hj']; omega
      simp only [hj', chkIdx, ha, ha', idxC, hbs]
      repeat rw [if_pos (by omega)]
      simp only [except_ok_bind, ha']
      rw [dif_pos (show koff.toNat + j < 256 by omega)]
      simp only [except_ok_bind, except_pure_ok]
      refine ⟨_, rfl, by simp [hbs], ?_⟩
      intro t ht
      simp only [aset, aidxU, getD_setIfInBounds, hbs]
      by_cases h : j = t
      · subst h
        rw [if_pos ⟨rfl, ht⟩, if_pos (by omega), vec_getD _ _ (by omega)]
        rfl
      · rw [if_neg (by omega), hb t ht]
        by_cases h3 : t < j
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
    · intro b ⟨hbs, hb⟩
      refine ⟨b, rfl, hbs, fun t ht => by rw [hb t ht, if_pos (by omega)]⟩

end CC
end ChaChaPoly
