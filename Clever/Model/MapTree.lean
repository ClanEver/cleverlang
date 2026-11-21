import Clever.Core.MapGen
/-!
# Clever.Model.MapTree — what the B+tree code of `Core/MapGen.lean` relies on (SPEC-v3 §17.1)

`Clever.Model.Map` proves the map laws of the *model* (a sorted association list). The B+tree
that implements it in one byte buffer is linked to the model by testing. This file proves, in
Lean, the algorithmic facts the B+tree code depends on, over a list model of a node, with the
generator's own constants (`MapGen.cap`, `MapGen.half`):

* **The padded scan** (`nodeSearch`). A node's key slots are its keys, sorted, then the *pad*
  `M` (all ones: the greatest value of the key type) up to `cap + 1` slots. The code scans the
  first `cap` slots and stops at the first key failing `op`. `scan_lt`: with `op = <` the scan
  is the number of keys below `k` (`lb`); `scan_le`: with `op = <=`, its minimum with the count
  is the number of keys not above `k` (`ub`). Neither needs the count during the scan.
* **The pad is kept.** The list effect of each slot edit the code makes keeps the slots of the
  form `slots M l`: removing key `i` (keys after it move left, the last slot gets the pad:
  `pad1`), inserting (keys move right into a pad), and keeping the first `h` keys after a
  split (`pad` from `h` on).
* **The rebuild** (`compact`, bulk loading). Leaves: `L = ⌈cnt / cap⌉`, leaf `j` gets
  `q + [j < r]` entries (`q = cnt / L`, `r = cnt % L`): at most `cap`, at least `half` when
  there are two leaves or more, `cnt` in all. Internal levels: `c` nodes go under
  `⌈c / (cap + 1)⌉` parents with `pq` or `pq + 1` children each, at most `cap + 1`, at least
  `half + 1` when there are two parents or more, and at least 2 for a lone root, and the
  level shrinks (`pn < c`), so the loop ends.

* **Byte-string keys: the prefix word** (`cmpP`). Different zero-padded 8-byte prefixes,
  read big-endian, order two keys as the bytewise key order does (`word_lt`); equal ones with
  a key of at most 8 bytes leave the order to the lengths (`pad_eq_short`).

What is *not* proven: that the generated Clever code performs these list operations on the
bytes (tested: `tests/cases/heap_map_tree`, `heap_map_edges`, `heap_map_laws` on every
target), and that the B+tree refines `Clever.Model.Map`.
-/

namespace Clever.Model.MapTree

open Clever.Core.MapGen (cap half)

theorem cap_eq : cap = 32 := rfl
theorem half_eq : half = 16 := rfl

/-! ## The padded scan -/

/-- The scan of `nodeSearch`: how many of the first `c` slots, from the start, pass `p`. -/
def scan (p : Nat → Bool) (c : Nat) (s : List Nat) : Nat := ((s.take c).takeWhile p).length

/-- A node's key slots: its keys `l`, then the pad `M` up to `cap + 1` slots. -/
def slots (M : Nat) (l : List Nat) : List Nat := l ++ List.replicate (cap + 1 - l.length) M

/-- On a sorted list, a predicate that holds below wherever it holds (`x < y → p y → p x`)
holds on a prefix: `takeWhile` and `filter` agree. -/
theorem takeWhile_eq_filter (p : Nat → Bool) (hp : ∀ x y, x < y → p y = true → p x = true) :
    ∀ l : List Nat, l.Pairwise (· < ·) → l.takeWhile p = l.filter p
  | [], _ => rfl
  | a :: t, h => by
    have ht : t.Pairwise (· < ·) := (List.pairwise_cons.mp h).2
    have ha : ∀ y ∈ t, a < y := (List.pairwise_cons.mp h).1
    by_cases hpa : p a = true
    · simp [hpa, takeWhile_eq_filter p hp t ht]
    · have hnone : t.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hpy
        exact hpa (hp a y (ha y hy) hpy)
      simp [hpa, hnone]

theorem takeWhile_append_all (p : Nat → Bool) :
    ∀ (l r : List Nat), (∀ x ∈ l, p x = true) → (l ++ r).takeWhile p = l ++ r.takeWhile p
  | [], _, _ => rfl
  | a :: t, r, h => by
    have ha : p a = true := h a (by simp)
    have ht : ∀ x ∈ t, p x = true := fun x hx => h x (by simp [hx])
    simp [ha, takeWhile_append_all p t r ht]

theorem takeWhile_append_not_all (p : Nat → Bool) :
    ∀ (l r : List Nat), (∃ x ∈ l, p x = false) → (l ++ r).takeWhile p = l.takeWhile p
  | [], _, h => by simp at h
  | a :: t, r, h => by
    by_cases ha : p a = true
    · have ht : ∃ x ∈ t, p x = false := by
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [ha] at hpx
        · exact ⟨x, hx', hpx⟩
      simp [ha, takeWhile_append_not_all p t r ht]
    · simp [ha]

theorem take_slots (M : Nat) (l : List Nat) (hn : l.length ≤ cap) :
    (slots M l).take cap = l ++ List.replicate (cap - l.length) M := by
  unfold slots
  rw [List.take_append, List.take_of_length_le hn, List.take_replicate]
  congr 2
  omega

/-- `lb`: the scan for `x < k` over a padded node is the number of keys below `k` (the pad
`M` is at least `k`, as `k` is a value of the key type). -/
theorem scan_lt (M k : Nat) (l : List Nat) (hs : l.Pairwise (· < ·)) (hn : l.length ≤ cap)
    (hk : k ≤ M) :
    scan (fun x => decide (x < k)) cap (slots M l) = (l.filter (fun x => decide (x < k))).length := by
  have hp : ∀ x y, x < y → decide (y < k) = true → decide (x < k) = true := by
    intro x y hxy h; simp at h ⊢; omega
  unfold scan
  rw [take_slots M l hn]
  by_cases hall : ∀ x ∈ l, decide (x < k) = true
  · rw [takeWhile_append_all _ l _ hall]
    have hpad : (List.replicate (cap - l.length) M).takeWhile (fun x => decide (x < k)) = [] := by
      cases h : cap - l.length with
      | zero => simp
      | succ n => simp [List.replicate_succ, List.takeWhile_cons]; omega
    rw [hpad, List.filter_eq_self.mpr hall]
    simp
  · have hex : ∃ x ∈ l, decide (x < k) = false := by
      apply Classical.byContradiction
      intro hne
      apply hall
      intro x hx
      cases hpx : decide (x < k)
      · exact absurd ⟨x, hx, hpx⟩ hne
      · rfl
    rw [takeWhile_append_not_all _ l _ hex, takeWhile_eq_filter _ hp l hs]

/-- `ub`: the scan for `x ≤ k` over a padded node, at most the count, is the number of keys
not above `k` (a pad passes only when `k` is the greatest value, where every key passes). -/
theorem scan_le (M k : Nat) (l : List Nat) (hs : l.Pairwise (· < ·)) (hn : l.length ≤ cap) :
    min (scan (fun x => decide (x ≤ k)) cap (slots M l)) l.length =
      (l.filter (fun x => decide (x ≤ k))).length := by
  have hp : ∀ x y, x < y → decide (y ≤ k) = true → decide (x ≤ k) = true := by
    intro x y hxy h; simp at h ⊢; omega
  unfold scan
  rw [take_slots M l hn]
  by_cases hall : ∀ x ∈ l, decide (x ≤ k) = true
  · rw [takeWhile_append_all _ l _ hall, List.filter_eq_self.mpr hall]
    simp
  · have hex : ∃ x ∈ l, decide (x ≤ k) = false := by
      apply Classical.byContradiction
      intro hne
      apply hall
      intro x hx
      cases hpx : decide (x ≤ k)
      · exact absurd ⟨x, hx, hpx⟩ hne
      · rfl
    rw [takeWhile_append_not_all _ l _ hex, takeWhile_eq_filter _ hp l hs]
    have : (l.filter (fun x => decide (x ≤ k))).length ≤ l.length := List.length_filter_le _ _
    omega

/-! ## The pad is kept -/

/-- Removing key `i` of a node of `n ≥ 1` keys (`del`, a borrow, `drop`): the keys after it
move left one slot, and slot `n - 1` gets the pad (`pad1`). -/
theorem slots_erase (M : Nat) (l : List Nat) (i : Nat) (hi : i < l.length)
    (hn : l.length ≤ cap + 1) :
    l.eraseIdx i ++ M :: List.replicate (cap + 1 - l.length) M = slots M (l.eraseIdx i) := by
  unfold slots
  rw [List.length_eraseIdx_of_lt hi]
  congr 1
  have : cap + 1 - (l.length - 1) = (cap + 1 - l.length) + 1 := by omega
  rw [this, List.replicate_succ]

/-- Inserting key `x` at slot `i` of a node of at most `cap` keys (`ins`): the keys from `i`
move right one slot, into the first pad. -/
theorem slots_insert (M x : Nat) (l : List Nat) (i : Nat) (hi : i ≤ l.length) :
    l.insertIdx i x ++ List.replicate (cap + 1 - l.length - 1) M = slots M (l.insertIdx i x) := by
  unfold slots
  rw [List.length_insertIdx_of_le_length hi]
  congr 2

/-- After a split the node keeps its first `h` keys and its slots from `h` on get the pad
(`pad m nd h`). -/
theorem slots_take (M : Nat) (l : List Nat) (h : Nat) (hh : h ≤ l.length) :
    l.take h ++ List.replicate (cap + 1 - h) M = slots M (l.take h) := by
  unfold slots
  rw [List.length_take_of_le hh]

/-! ## The rebuild: leaf and level fill -/

/-- Leaf `j` of a rebuild of `cnt` entries gets `q + [j < r]` of them. -/
def leafShare (cnt j : Nat) : Nat :=
  let L := (cnt + cap - 1) / cap
  if j < cnt % L then cnt / L + 1 else cnt / L

theorem leaves_pos (cnt : Nat) (h : 1 ≤ cnt) : 1 ≤ (cnt + cap - 1) / cap := by
  rw [cap_eq]; omega

/-- No leaf of a rebuild gets more than `cap` entries. -/
theorem leafShare_le (cnt j : Nat) (h : 1 ≤ cnt) : leafShare cnt j ≤ cap := by
  have hL := leaves_pos cnt h
  unfold leafShare
  simp only
  generalize hLd : (cnt + cap - 1) / cap = L at hL ⊢
  have hc : cnt ≤ cap * L := by rw [← hLd, cap_eq]; omega
  have hdm := Nat.div_add_mod cnt L
  split
  · rename_i hj
    have hr : 0 < cnt % L := by omega
    -- L * q + r = cnt ≤ cap * L with r > 0, so q < cap
    have : L * (cnt / L) < L * cap := by
      have := Nat.mul_comm cap L; omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  · have : L * (cnt / L) ≤ L * cap := by
      have := Nat.mul_comm cap L; omega
    exact Nat.le_of_mul_le_mul_left this hL

/-- With two leaves or more, every leaf of a rebuild gets at least `half` entries. -/
theorem leafShare_ge (cnt j : Nat) (h2 : 2 ≤ (cnt + cap - 1) / cap) : half ≤ leafShare cnt j := by
  unfold leafShare
  simp only
  generalize hLd : (cnt + cap - 1) / cap = L at h2 ⊢
  have hc : cap * L ≤ cnt + cap - 1 := by rw [← hLd]; exact Nat.mul_div_le _ _
  have hq : half ≤ cnt / L := by
    rw [Nat.le_div_iff_mul_le (by omega), half_eq]
    rw [cap_eq] at hc
    omega
  split <;> omega

/-- The leaves of a rebuild hold `cnt` entries in all. -/
theorem leafShare_sum (cnt : Nat) (h : 1 ≤ cnt) :
    ((List.range ((cnt + cap - 1) / cap)).map (leafShare cnt)).sum = cnt := by
  have hL := leaves_pos cnt h
  generalize hLd : (cnt + cap - 1) / cap = L at hL
  have key : ∀ m q r : Nat, r ≤ m →
      ((List.range m).map (fun j => if j < r then q + 1 else q)).sum = q * m + r := by
    intro m
    induction m with
    | zero => intro q r hr; simp; omega
    | succ m ih =>
      intro q r hr
      rw [List.range_succ, List.map_append, List.sum_append]
      by_cases hrm : r ≤ m
      · rw [ih q r hrm]
        simp [show ¬ m < r by omega, Nat.mul_succ]
        omega
      · have hr' : r = m + 1 := by omega
        have : (List.range m).map (fun j => if j < r then q + 1 else q) =
            (List.range m).map (fun j => if j < m then q + 1 else q) := by
          apply List.map_congr_left
          intro j hj
          have := List.mem_range.mp hj
          simp [show j < r by omega, this]
        rw [this, ih q m (Nat.le_refl m)]
        simp [show m < r by omega, Nat.mul_succ]
        omega
  have hmod : cnt % L ≤ L := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have e : (List.range L).map (leafShare cnt) =
      (List.range L).map (fun j => if j < cnt % L then cnt / L + 1 else cnt / L) := by
    apply List.map_congr_left
    intro j _
    simp [leafShare, hLd]
  rw [e, key L (cnt / L) (cnt % L) hmod, Nat.mul_comm]
  exact Nat.div_add_mod cnt L

/-- An internal level of a rebuild: `c ≥ 2` nodes under `⌈c / (cap + 1)⌉` parents. There is
at least one parent and fewer parents than nodes (so the loop of `compact` ends). -/
theorem level_shrinks (c : Nat) (h : 2 ≤ c) :
    1 ≤ (c + cap) / (cap + 1) ∧ (c + cap) / (cap + 1) < c := by
  rw [cap_eq]; omega

/-- Parent `p` of a level of `c` nodes gets `pq + [p < pr]` children. -/
def childShare (c p : Nat) : Nat :=
  let pn := (c + cap) / (cap + 1)
  if p < c % pn then c / pn + 1 else c / pn

/-- No parent gets more than `cap + 1` children, so at most `cap` separators. -/
theorem childShare_le (c p : Nat) (h : 2 ≤ c) : childShare c p ≤ cap + 1 := by
  have hpn := (level_shrinks c h).1
  unfold childShare
  simp only
  generalize hd : (c + cap) / (cap + 1) = pn at hpn ⊢
  have hc : c ≤ (cap + 1) * pn := by rw [← hd, cap_eq]; omega
  have hdm := Nat.div_add_mod c pn
  split
  · have hr : 0 < c % pn := by omega
    have : pn * (c / pn) < pn * (cap + 1) := by
      have := Nat.mul_comm (cap + 1) pn; omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  · have : pn * (c / pn) ≤ pn * (cap + 1) := by
      have := Nat.mul_comm (cap + 1) pn; omega
    exact Nat.le_of_mul_le_mul_left this hpn

/-- With two parents or more, every parent gets at least `half + 1` children (`half`
separators); a lone parent (the new root) gets all `c ≥ 2`. -/
theorem childShare_ge (c p : Nat) (h : 2 ≤ c) :
    (2 ≤ (c + cap) / (cap + 1) → half + 1 ≤ childShare c p) ∧
    ((c + cap) / (cap + 1) = 1 → p = 0 → childShare c p = c ∧ 2 ≤ childShare c p) := by
  unfold childShare
  simp only
  constructor
  · intro h2
    generalize hd : (c + cap) / (cap + 1) = pn at h2 ⊢
    have hc : (cap + 1) * pn ≤ c + cap := by rw [← hd]; exact Nat.mul_div_le _ _
    have hq : half + 1 ≤ c / pn := by
      rw [Nat.le_div_iff_mul_le (by omega), half_eq]
      rw [cap_eq] at hc
      omega
    split <;> omega
  · intro h1 hp
    rw [h1, hp, Nat.mod_one]
    simp
    exact h

/-! ## Byte-string keys: the prefix word

`cmpP` (byte-string keys) first compares one word per side: the key's first 8 bytes,
zero-padded, read big-endian (the blob's word is masked to its length). `pad 8` is that list
of bytes, `be` its big-endian value, `lexLt` the byte order of keys (a proper prefix first).
`be_lt`: on lists of equal length with bytes below 256, the words compare as the lists do;
`pad_ne_lt`: when the padded prefixes differ, they compare as the keys do (zero padding puts a
proper prefix first, as the key order does); `pad_eq_short`: when they are equal and a key
has at most 8 bytes, the keys compare by length. What is tested, not proven: that the
masked load of the code is `be (pad 8 _)` of the blob's bytes. -/

/-- The key order: bytewise, a proper prefix first. -/
def lexLt : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ lexLt xs ys)

/-- The first `k` bytes, zero-padded to `k`. -/
def pad : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, [] => 0 :: pad k []
  | k + 1, x :: xs => x :: pad k xs

/-- Big-endian value of a list of bytes. -/
def be : List Nat → Nat
  | [] => 0
  | x :: xs => x * 256 ^ xs.length + be xs

theorem length_pad : ∀ (k : Nat) (a : List Nat), (pad k a).length = k
  | 0, _ => rfl
  | k + 1, [] => by simp [pad, length_pad k []]
  | k + 1, _ :: xs => by simp [pad, length_pad k xs]

theorem pad_lt256 : ∀ (k : Nat) (a : List Nat), (∀ x ∈ a, x < 256) → ∀ x ∈ pad k a, x < 256
  | 0, _, _ => by simp [pad]
  | k + 1, [], _ => by
    intro x hx
    simp [pad] at hx
    rcases hx with hx | hx
    · omega
    · exact pad_lt256 k [] (by simp) x hx
  | k + 1, y :: ys, h => by
    intro x hx
    simp [pad] at hx
    rcases hx with hx | hx
    · subst hx; exact h _ (by simp)
    · exact pad_lt256 k ys (fun z hz => h z (by simp [hz])) x hx

theorem be_lt : ∀ a : List Nat, (∀ x ∈ a, x < 256) → be a < 256 ^ a.length
  | [], _ => by simp [be]
  | x :: xs, h => by
    have hx : x < 256 := h x (by simp)
    have ih := be_lt xs (fun z hz => h z (by simp [hz]))
    simp only [be, List.length_cons, Nat.pow_succ]
    have : x * 256 ^ xs.length + be xs < (x + 1) * 256 ^ xs.length := by
      rw [Nat.succ_mul]; omega
    have : (x + 1) * 256 ^ xs.length ≤ 256 * 256 ^ xs.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (256 ^ xs.length)]
    omega

/-- Words of bytes of the same length compare as the byte lists do. -/
theorem be_lt_iff : ∀ a b : List Nat, a.length = b.length → (∀ x ∈ a, x < 256) →
    (∀ x ∈ b, x < 256) → (be a < be b ↔ lexLt a b)
  | [], [], _, _, _ => by simp [be, lexLt]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, hl, ha, hb => by
    have hl' : xs.length = ys.length := by simpa using hl
    have ha' : ∀ z ∈ xs, z < 256 := fun z hz => ha z (by simp [hz])
    have hb' : ∀ z ∈ ys, z < 256 := fun z hz => hb z (by simp [hz])
    have ih := be_lt_iff xs ys hl' ha' hb'
    have bx := be_lt xs ha'
    have hby := be_lt ys hb'
    rw [← hl'] at hby
    simp only [be, lexLt, ← hl']
    generalize 256 ^ xs.length = B at bx hby
    constructor
    · intro h
      rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
      · exact Or.inl hxy
      · subst hxy; exact Or.inr ⟨rfl, ih.mp (by omega)⟩
      · have : (y + 1) * B ≤ x * B := Nat.mul_le_mul_right _ hxy
        rw [Nat.succ_mul] at this; omega
    · intro h
      rcases h with hxy | ⟨rfl, h⟩
      · have : (x + 1) * B ≤ y * B := Nat.mul_le_mul_right _ hxy
        rw [Nat.succ_mul] at this; omega
      · have := ih.mpr h; omega

theorem lexLt_nil_left (b : List Nat) : lexLt [] b ↔ b ≠ [] := by
  cases b <;> simp [lexLt]

theorem lexLt_nil_right (a : List Nat) : ¬ lexLt a [] := by
  cases a <;> simp [lexLt]

/-- Different padded prefixes order the keys. -/
theorem pad_ne_lt : ∀ (k : Nat) (a b : List Nat), pad k a ≠ pad k b →
    (lexLt (pad k a) (pad k b) ↔ lexLt a b)
  | 0, _, _, h => absurd rfl h
  | k + 1, [], [], h => absurd rfl h
  | k + 1, [], y :: ys, h => by
    simp only [pad, lexLt, iff_true]
    by_cases hy : y = 0
    · subst hy
      have h' : pad k [] ≠ pad k ys := fun e => h (by simp [pad, e])
      have ih := (pad_ne_lt k [] ys h').mpr
      refine Or.inr ⟨rfl, ih ((lexLt_nil_left ys).mpr ?_)⟩
      intro e; subst e; exact h' rfl
    · exact Or.inl (by omega)
  | k + 1, x :: xs, [], h => by
    simp only [pad, lexLt, iff_false]
    intro h2
    rcases h2 with h2 | ⟨rfl, h2⟩
    · omega
    · have h' : pad k xs ≠ pad k [] := fun e => h (by simp [pad, e])
      exact lexLt_nil_right xs ((pad_ne_lt k xs [] h').mp h2)
  | k + 1, x :: xs, y :: ys, h => by
    simp only [pad, lexLt]
    by_cases hxy : x = y
    · subst hxy
      have h' : pad k xs ≠ pad k ys := fun e => h (by simp [pad, e])
      have ih := pad_ne_lt k xs ys h'
      constructor
      · rintro (h1 | ⟨_, h1⟩)
        · omega
        · exact Or.inr ⟨rfl, ih.mp h1⟩
      · rintro (h1 | ⟨_, h1⟩)
        · omega
        · exact Or.inr ⟨rfl, ih.mpr h1⟩
    · constructor
      · rintro (h1 | ⟨h1, _⟩)
        · exact Or.inl h1
        · exact absurd h1 hxy
      · rintro (h1 | ⟨h1, _⟩)
        · exact Or.inl h1
        · exact absurd h1 hxy

/-- Equal padded prefixes, and one key of at most `k` bytes: the shorter key is first. -/
theorem pad_eq_short : ∀ (k : Nat) (a b : List Nat), pad k a = pad k b →
    (a.length ≤ k ∨ b.length ≤ k) → (lexLt a b ↔ a.length < b.length)
  | 0, [], [], _, _ => by simp [lexLt]
  | 0, [], _ :: _, _, _ => by simp [lexLt]
  | 0, _ :: _, [], _, _ => by simp [lexLt]
  | 0, _ :: _, _ :: _, _, h => by simp at h
  | k + 1, [], [], _, _ => by simp [lexLt]
  | k + 1, [], _ :: _, _, _ => by simp [lexLt]
  | k + 1, _ :: _, [], _, _ => by simp [lexLt]
  | k + 1, x :: xs, y :: ys, he, hs => by
    simp only [pad, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have ih := pad_eq_short k xs ys he (by simp at hs; omega)
    simp only [lexLt, List.length_cons]
    constructor
    · rintro (h1 | ⟨_, h1⟩)
      · omega
      · have := ih.mp h1; omega
    · intro h1; exact Or.inr ⟨by trivial, ih.mpr (by omega)⟩

/-- What `cmpP` decides on its first word: different prefix words order the keys. -/
theorem word_lt (a b : List Nat) (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256)
    (h : pad 8 a ≠ pad 8 b) : be (pad 8 a) < be (pad 8 b) ↔ lexLt a b := by
  rw [be_lt_iff _ _ (by simp [length_pad]) (pad_lt256 8 a ha) (pad_lt256 8 b hb)]
  exact pad_ne_lt 8 a b h

/-! ## Inline prefix words: padded prefix scan and tie-breaking

Byte-string nodes store each key's 8-byte big-endian prefix word `be (pad 8 k)` inline,
padded with `M = 2^64 - 1`. Unlike scalar keys, distinct byte-string keys can share the same
8-byte prefix, so the node's prefix array is monotonically non-decreasing (`Pairwise (· ≤ ·)`)
rather than strictly increasing:
* `lexLt_imp_word_le`: bytewise order implies `≤` on prefix words.
* `scan_prefix_lt`: the sentinel-padded linear scan `p < kp` over a non-decreasing prefix
  array stops at the exact count of slots with `p < kp` without testing `n` or overshooting
  into pad slots.
* `pad_eq_short_eq`: when two keys have equal 8-byte padded prefixes and one has length ≤ 8,
  they are equal iff their lengths are equal (so short keys resolve completely inline without
  touching any blob).
* `pad_eq_long_drop`: when both keys have length > 8 and equal 8-byte prefixes, their order
  is the order of their tails from byte 8 onwards (`cmpEqPre`). -/

/-- On a weakly sorted list (`Pairwise (· ≤ ·)`), an antitone predicate holds on a prefix:
`takeWhile` and `filter` agree. -/
theorem takeWhile_eq_filter_le (p : Nat → Bool) (hp : ∀ x y, x ≤ y → p y = true → p x = true) :
    ∀ l : List Nat, l.Pairwise (· ≤ ·) → l.takeWhile p = l.filter p
  | [], _ => rfl
  | a :: t, h => by
    have ht : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp h).2
    have ha : ∀ y ∈ t, a ≤ y := (List.pairwise_cons.mp h).1
    by_cases hpa : p a = true
    · simp [hpa, takeWhile_eq_filter_le p hp t ht]
    · have hnone : t.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hpy
        exact hpa (hp a y (ha y hy) hpy)
      simp [hpa, hnone]

/-- Padded linear scan over monotonically non-decreasing inline prefix words (`lb`/`ub` first
phase for byte-string keys): returns the exact count of slots with prefix strictly below `kp`. -/
theorem scan_prefix_lt (M kp : Nat) (ps : List Nat) (hs : ps.Pairwise (· ≤ ·))
    (hn : ps.length ≤ cap) (hkp : kp ≤ M) :
    scan (fun x => decide (x < kp)) cap (slots M ps) =
      (ps.filter (fun x => decide (x < kp))).length := by
  have hp : ∀ x y, x ≤ y → decide (y < kp) = true → decide (x < kp) = true := by
    intro x y hxy h; simp at h ⊢; omega
  unfold scan
  rw [take_slots M ps hn]
  by_cases hall : ∀ x ∈ ps, decide (x < kp) = true
  · rw [takeWhile_append_all _ ps _ hall]
    have hpad : (List.replicate (cap - ps.length) M).takeWhile (fun x => decide (x < kp)) = [] := by
      cases h : cap - ps.length with
      | zero => simp
      | succ n => simp [List.replicate_succ, List.takeWhile_cons]; omega
    rw [hpad, List.filter_eq_self.mpr hall]
    simp
  · have hex : ∃ x ∈ ps, decide (x < kp) = false := by
      apply Classical.byContradiction
      intro hne
      apply hall
      intro x hx
      cases hpx : decide (x < kp)
      · exact absurd ⟨x, hx, hpx⟩ hne
      · rfl
    rw [takeWhile_append_not_all _ ps _ hex, takeWhile_eq_filter_le _ hp ps hs]

/-- Bytewise key order implies non-decreasing 8-byte prefix words. -/
theorem lexLt_imp_word_le (a b : List Nat) (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256)
    (h : lexLt a b) : be (pad 8 a) ≤ be (pad 8 b) := by
  by_cases he : pad 8 a = pad 8 b
  · rw [he]; exact Nat.le_refl _
  · exact Nat.le_of_lt ((word_lt a b ha hb he).mpr h)

/-- Two lists of equal length `≤ k` with identical `pad k` are equal. -/
theorem pad_eq_short_eq : ∀ (k : Nat) (a b : List Nat), pad k a = pad k b →
    a.length ≤ k → b.length ≤ k → (a = b ↔ a.length = b.length)
  | 0, [], [], _, _, _ => by simp
  | 0, _ :: _, _, _, ha, _ => by simp at ha
  | 0, _, _ :: _, _, _, hb => by simp at hb
  | k + 1, [], [], _, _, _ => by simp
  | k + 1, [], _ :: _, _, _, _ => by simp
  | k + 1, _ :: _, [], _, _, _ => by simp
  | k + 1, x :: xs, y :: ys, he, ha, hb => by
    simp only [pad, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have ih := pad_eq_short_eq k xs ys he (by simp at ha; omega) (by simp at hb; omega)
    simp [ih]

/-- When two keys share the same `k`-byte prefix and both are longer than `k`, their bytewise
order is the order of their suffixes after byte `k`. -/
theorem pad_eq_long_drop : ∀ (k : Nat) (a b : List Nat), pad k a = pad k b →
    k ≤ a.length → k ≤ b.length → (lexLt a b ↔ lexLt (a.drop k) (b.drop k))
  | 0, _, _, _, _, _ => by simp
  | k + 1, [], _, _, ha, _ => by simp at ha
  | k + 1, _, [], _, _, hb => by simp at hb
  | k + 1, x :: xs, y :: ys, he, ha, hb => by
    simp only [pad, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have ih := pad_eq_long_drop k xs ys he (by simp at ha; omega) (by simp at hb; omega)
    simp [lexLt, ih]

end Clever.Model.MapTree
