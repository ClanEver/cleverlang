import Clever.Flow.SchedProofs.Region

/-!
# Clever.Flow.SchedProofs.Check — what the validator's acceptance of a region means

`matchItems_respects`: when `matchItems` accepts the output items, they are a `Respects`
reordering of the input items, item by item equal to them except that a unit may have a
body the validator accepted against the input unit's body.
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp Sched

theorem fail_ne_ok {α : Type} (fn msg : String) (a : α) : fail fn msg ≠ (.ok a : Except String α) := by
  simp [fail, throw, throwThe, MonadExceptOf.throw]

theorem allBelow_spec {p : Nat → Bool} : ∀ {k : Nat}, allBelow p k = true → ∀ a < k, p a = true
  | 0, _, a, ha => absurd ha (Nat.not_lt_zero a)
  | k + 1, h, a, ha => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · exact allBelow_spec h.2 a ha
    · exact h.1

/-- The steps of `matchItems` on a nonempty list of output items. -/
theorem matchItems_cons {env : Env} {fn : String} {xa : Array Inst} {infos : Array Info}
    {byKey : Std.HashMap String (Array Nat)} {used : Array Bool} {y : Inst} {ys : List Inst}
    (h : matchItems env fn xa infos byKey used (y :: ys) = .ok ()) :
    ∃ k, k < xa.size ∧ used[k]! = false ∧ sameItem xa[k]! y = true ∧
      (∀ l b l' b', xa[k]? = some (.block l b) → y = .block l' b' → checkList env fn b b' = .ok ()) ∧
      allBelow (fun a => used[a]! || !depends env infos[a]! infos[k]!) k = true ∧
      matchItems env fn xa infos byKey (used.set! k true) ys = .ok () := by
  rw [matchItems] at h
  simp only [bind, Except.bind] at h
  split at h
  · exact absurd h (fail_ne_ok _ _ _)
  · rename_i k hk
    have hp := Array.find?_some hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    obtain ⟨⟨hlt, hu⟩, hs⟩ := hp
    refine ⟨k, hlt, hu, hs, ?_⟩
    split at h
    · rename_i l b l2 b' hxk
      split at h
      · cases h
      · rename_i v hc
        refine ⟨fun l1 b1 l1' b1' h1 h2 => ?_, ?_⟩
        · rw [hxk] at h1; simp only [Option.some.injEq, Inst.block.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1; cases h2; cases v; exact hc
        · split at h
          · rename_i hab; exact ⟨hab, h⟩
          · split at h
            · cases h
            · rename_i v' hv'; exact absurd hv' (fail_ne_ok _ _ _)
    · rename_i hno
      refine ⟨fun l1 b1 l1' b1' h1 h2 => (hno l1 b1 l1' b1' h1 h2).elim, ?_⟩
      split at h
      · rename_i hab; exact ⟨hab, h⟩
      · split at h
        · cases h
        · rename_i v' hv'; exact absurd hv' (fail_ne_ok _ _ _)

/-! ## The remaining input items -/

/-- The input positions not used yet, in input order. -/
def rem (n : Nat) (used : Array Bool) : List Nat := (List.range n).filter fun a => !used[a]!

theorem range_split {k n : Nat} (hk : k < n) :
    List.range n = List.range k ++ k :: List.range' (k + 1) (n - (k + 1)) := by
  rw [List.range_eq_range', List.range_eq_range']
  have h1 : List.range' 0 n = List.range' 0 k ++ List.range' (0 + k) (n - k) := by
    rw [List.range'_append_1]; congr 1; omega
  rw [h1]
  congr 1
  rw [show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ]
  simp

theorem rem_split {n k : Nat} {used : Array Bool} (hk : k < n) (hu : used[k]! = false) :
    rem n used = (List.range k).filter (fun a => !used[a]!) ++
      k :: (List.range' (k + 1) (n - (k + 1))).filter (fun a => !used[a]!) := by
  unfold rem
  rw [range_split hk, List.filter_append, List.filter_cons]
  simp [hu]

theorem set_getElem! {used : Array Bool} {k a : Nat} (hk : k < used.size) :
    (used.set! k true)[a]! = if a = k then true else used[a]! := by
  simp only [Array.set!]
  by_cases h : a = k
  · subst h; simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hk]
  · simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, h, Ne.symm h]

theorem rem_set {n k : Nat} {used : Array Bool} (hk : k < n) (hs : used.size = n) :
    rem n (used.set! k true) = (List.range k).filter (fun a => !used[a]!) ++
      (List.range' (k + 1) (n - (k + 1))).filter (fun a => !used[a]!) := by
  unfold rem
  rw [range_split hk, List.filter_append, List.filter_cons]
  have hk' : k < used.size := hs ▸ hk
  simp only [set_getElem! hk', ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  congr 1
  · apply List.filter_congr
    intro a ha
    have : a ≠ k := by simp at ha; omega
    simp [this]
  · apply List.filter_congr
    intro a ha
    have : a ≠ k := by simp at ha; omega
    simp [this]

theorem rem_length {n k : Nat} {used : Array Bool} (hk : k < n) (hs : used.size = n)
    (hu : used[k]! = false) : (rem n (used.set! k true)).length + 1 = (rem n used).length := by
  rw [rem_split hk hu, rem_set hk hs]
  simp; omega

theorem rem_init (n : Nat) : rem n (Array.replicate n false) = List.range n := by
  unfold rem
  apply List.filter_eq_self.2
  intro a ha
  have : a < n := by simpa using ha
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, this]

theorem map_range_toArray (xs : List Inst) :
    (List.range xs.length).map (fun k => xs.toArray[k]!) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have : i < xs.length := by simpa using h1
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, this]

/-- Two lists related element by element. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

/-- How an output item may differ from the input item it was matched to. -/
def ItemMatch (env : Env) (fn : String) (z y : Inst) : Prop :=
  z = y ∨ ∃ l b b', z = .block l b ∧ y = .block l b' ∧ checkList env fn b b' = .ok ()

theorem itemMatch_of {env : Env} {fn : String} {z y : Inst} (hs : sameItem z y = true)
    (hb : ∀ l b l' b', some z = some (Inst.block l b) → y = .block l' b' →
      checkList env fn b b' = .ok ()) : ItemMatch env fn z y := by
  unfold sameItem at hs
  split at hs
  · rename_i l b l' b'
    simp only [decide_eq_true_eq] at hs
    subst hs
    exact Or.inr ⟨l, b, b', rfl, rfl, hb l b l b' rfl rfl⟩
  · exact Or.inl (eqb_sound _ _ hs)

/-- **What `matchItems` checks.** If it accepts the output items `ys`, they are a
dependency-respecting reordering of the unused input items, item by item. -/
theorem matchItems_respects (env : Env) (fn : String) (xs : List Inst)
    (byKey : Std.HashMap String (Array Nat)) :
    ∀ (ys : List Inst) (used : Array Bool), used.size = xs.length →
    matchItems env fn xs.toArray (xs.toArray.map (info env)) byKey used ys = .ok () →
    (rem xs.length used).length = ys.length →
    ∃ zs, Respects env ((rem xs.length used).map fun k => xs.toArray[k]!) zs ∧
      All2 (ItemMatch env fn) zs ys
  | [], used, _, _, hl => by
    have : rem xs.length used = [] := List.eq_nil_of_length_eq_zero hl
    rw [this]
    exact ⟨[], Respects.nil, All2.nil⟩
  | y :: ys, used, hs, h, hl => by
    obtain ⟨k, hk, hu, hsame, hbody, hall, hrest⟩ := matchItems_cons h
    simp only [List.size_toArray] at hk
    have hs' : (used.set! k true).size = xs.length := by simp [hs]
    have hl' : (rem xs.length (used.set! k true)).length = ys.length := by
      have := rem_length hk hs hu; simp only [List.length_cons] at hl; omega
    obtain ⟨zs, hr, hf⟩ := matchItems_respects env fn xs byKey ys (used.set! k true) hs' hrest hl'
    refine ⟨xs.toArray[k]! :: zs, ?_, All2.cons ?_ hf⟩
    · rw [rem_split hk hu, List.map_append, List.map_cons]
      rw [rem_set hk hs, List.map_append] at hr
      apply Respects.cons _ _ _ _ _ hr
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at ha
      have hok := allBelow_spec hall a ha.1
      simp only [ha.2, Bool.false_or, Bool.not_eq_true'] at hok
      have hak : a < xs.toArray.size := by simp; omega
      have hkk : k < xs.toArray.size := by simp; omega
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_eq_getElem hak, Array.getElem?_eq_getElem hkk, Option.map_some,
        Option.getD_some] at hok ⊢
      exact hok
    · apply itemMatch_of hsame
      intro l b l' b' h1 h2
      apply hbody l b l' b' _ h2
      have hkk : k < xs.toArray.size := by simp; omega
      rw [Array.getElem?_eq_getElem hkk]
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkk,
        Option.getD_some] at h1
      exact h1

end Clever.Flow.Sched.Sem
