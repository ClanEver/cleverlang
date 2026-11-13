/-!
# Clever.Model.Map — the logic model of `Map<K, V>` and `Set<K>` (SPEC-v3 §2.9, §2.10)

A map is a list of entries whose keys are strictly increasing:
`Clever.Map K V := { l : List (K × V) // l.Pairwise (·.1 < ·.1) }`, a subtype, so a statement
about maps quantifies only over maps that can exist. `K`'s order is a strict total order
(`StrictTotal`, the lawful `Ord` a `Map<K, _>` needs, §2.2 and §3.4). The operations are the
ones of the surface API: `set` (insert or replace), `get`, `remove`, `update` and the
iteration order `toList`; `Set K` is `Map K Unit`.

The lemmas are the map laws of §2.10, proven here for every key type with a strict total
order: every operation keeps the keys strictly sorted (so `for ((k, v) in m)` visits the
keys in ascending order, each once), `get` after `set` of the same key gives the new value
and of another key the old one, `get` after `remove` of the same key is `none` and of another
key unchanged, `update` applies its function to the one entry it finds and nothing else, and
`len` counts `set` and `remove` exactly.

The compiled map (`Core/MapGen.lean`: a B+tree in one byte buffer, SPEC-v3 §17.1) is linked to this
model by testing (`tests/cases/heap_map_laws`: the same laws as Clever functions over the
real maps, on every target and under `clever test`), not by proof: the generated Lean model
of a program still represents a map by its bytes. -/

set_option linter.unusedSectionVars false

namespace Clever.Model

/-- A strict total order on `K` (the laws of a lawful `Ord`, §3.4). -/
class StrictTotal (K : Type) [LT K] : Prop where
  irrefl : ∀ a : K, ¬ a < a
  trans : ∀ a b c : K, a < b → b < c → a < c
  total : ∀ a b : K, a < b ∨ a = b ∨ b < a

instance : StrictTotal Nat where
  irrefl := Nat.lt_irrefl
  trans := fun _ _ _ => Nat.lt_trans
  total := fun a b => by omega

namespace AList

variable {K V : Type} [LT K] [DecidableEq K] [DecidableRel (fun a b : K => a < b)]

/-- Keys strictly increasing. -/
abbrev Sorted (l : List (K × V)) : Prop := l.Pairwise (fun p q => p.1 < q.1)

/-- Insert or replace the entry of `k`, keeping the order. -/
def set (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(k, v)]
  | p :: t => if k < p.1 then (k, v) :: p :: t else if k = p.1 then (k, v) :: t else p :: set k v t

def get (k : K) : List (K × V) → Option V
  | [] => none
  | p :: t => if p.1 = k then some p.2 else get k t

def remove (k : K) : List (K × V) → List (K × V)
  | [] => []
  | p :: t => if p.1 = k then t else p :: remove k t

def update (k : K) (f : V → V) : List (K × V) → List (K × V)
  | [] => []
  | p :: t => if p.1 = k then (p.1, f p.2) :: t else p :: update k f t

theorem mem_set {k : K} {v : V} {q : K × V} :
    ∀ {l : List (K × V)}, q ∈ set k v l → q = (k, v) ∨ q ∈ l
  | [], h => by simp [set] at h; exact Or.inl h
  | p :: t, h => by
    unfold set at h
    split at h
    · simp at h; rcases h with h | h | h <;> simp [h]
    · split at h
      · simp at h; rcases h with h | h <;> simp [h]
      · simp at h
        rcases h with h | h
        · simp [h]
        · rcases mem_set h with h' | h' <;> simp [h']

theorem sorted_set [StrictTotal K] (k : K) (v : V) :
    ∀ {l : List (K × V)}, Sorted l → Sorted (set k v l)
  | [], _ => by simp [set, Sorted]
  | p :: t, h => by
    rw [Sorted, List.pairwise_cons] at h
    obtain ⟨hp, ht⟩ := h
    unfold set
    split
    · rename_i hk
      rw [Sorted, List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr ⟨hp, ht⟩⟩
      intro q hq
      simp at hq
      rcases hq with hq | hq
      · subst hq; exact hk
      · exact StrictTotal.trans _ _ _ hk (hp q hq)
    · split
      · rename_i _ he
        rw [Sorted, List.pairwise_cons]
        refine ⟨?_, ht⟩
        intro q hq; rw [he]; exact hp q hq
      · rename_i hlt hne
        have hpk : p.1 < k := by
          rcases StrictTotal.total k p.1 with h | h | h
          · exact absurd h hlt
          · exact absurd h hne
          · exact h
        rw [Sorted, List.pairwise_cons]
        refine ⟨?_, sorted_set k v ht⟩
        intro q hq
        rcases mem_set hq with hq | hq
        · subst hq; exact hpk
        · exact hp q hq

theorem get_set_self [StrictTotal K] (k : K) (v : V) :
    ∀ (l : List (K × V)), get k (set k v l) = some v
  | [] => by simp [set, get]
  | p :: t => by
    unfold set
    split
    · simp [get]
    · split
      · simp [get]
      · rename_i hlt hne
        have : p.1 ≠ k := fun h => hne h.symm
        simp [get, this, get_set_self k v t]

theorem get_set_ne {k k' : K} (v : V) (hne : k ≠ k') :
    ∀ (l : List (K × V)), get k' (set k v l) = get k' l
  | [] => by simp [set, get, hne]
  | p :: t => by
    unfold set
    split
    · simp [get, hne]
    · split
      · rename_i _ he
        have : p.1 ≠ k' := fun h => hne (he.trans h)
        simp [get, hne, this]
      · simp only [get]
        split
        · rfl
        · exact get_set_ne v hne t

theorem exists_of_get {k : K} {v : V} :
    ∀ {l : List (K × V)}, get k l = some v → ∃ q ∈ l, q.1 = k
  | [], h => by simp [get] at h
  | p :: t, h => by
    unfold get at h
    split at h
    · rename_i hk; exact ⟨p, by simp, hk⟩
    · obtain ⟨q, hq, hk⟩ := exists_of_get h
      exact ⟨q, by simp [hq], hk⟩

theorem mem_remove {k : K} {q : K × V} :
    ∀ {l : List (K × V)}, q ∈ remove k l → q ∈ l
  | [], h => by simp [remove] at h
  | p :: t, h => by
    unfold remove at h
    split at h
    · simp [h]
    · simp at h
      rcases h with h | h
      · simp [h]
      · simp [mem_remove h]

theorem sorted_remove (k : K) :
    ∀ {l : List (K × V)}, Sorted l → Sorted (remove k l)
  | [], _ => by simp [remove, Sorted]
  | p :: t, h => by
    rw [Sorted, List.pairwise_cons] at h
    obtain ⟨hp, ht⟩ := h
    unfold remove
    split
    · exact ht
    · rw [Sorted, List.pairwise_cons]
      exact ⟨fun q hq => hp q (mem_remove hq), sorted_remove k ht⟩

theorem get_remove_self [StrictTotal K] (k : K) :
    ∀ {l : List (K × V)}, Sorted l → get k (remove k l) = none
  | [], _ => by simp [remove, get]
  | p :: t, h => by
    rw [Sorted, List.pairwise_cons] at h
    obtain ⟨hp, ht⟩ := h
    unfold remove
    split
    · rename_i hk
      cases hg : get k t with
      | none => rfl
      | some v =>
        obtain ⟨q, hq, hqk⟩ := exists_of_get hg
        have := hp q hq
        rw [hk, ← hqk] at this
        exact absurd this (StrictTotal.irrefl _)
    · rename_i hk
      simp [get, hk, get_remove_self k ht]

theorem get_remove_ne {k k' : K} (hne : k ≠ k') :
    ∀ (l : List (K × V)), get k' (remove k l) = get k' l
  | [] => by simp [remove, get]
  | p :: t => by
    unfold remove
    split
    · rename_i hk
      have : p.1 ≠ k' := fun h => hne (hk.symm.trans h)
      simp [get, this]
    · simp only [get]
      split
      · rfl
      · exact get_remove_ne hne t

theorem mem_update {k : K} {f : V → V} {q : K × V} :
    ∀ {l : List (K × V)}, q ∈ update k f l → ∃ q' ∈ l, q'.1 = q.1
  | [], h => by simp [update] at h
  | p :: t, h => by
    unfold update at h
    split at h
    · simp at h
      rcases h with h | h
      · exact ⟨p, by simp, by rw [h]⟩
      · exact ⟨q, by simp [h], rfl⟩
    · simp at h
      rcases h with h | h
      · exact ⟨p, by simp, by rw [h]⟩
      · obtain ⟨q', hq', he⟩ := mem_update h
        exact ⟨q', by simp [hq'], he⟩

theorem sorted_update (k : K) (f : V → V) :
    ∀ {l : List (K × V)}, Sorted l → Sorted (update k f l)
  | [], _ => by simp [update, Sorted]
  | p :: t, h => by
    rw [Sorted, List.pairwise_cons] at h
    obtain ⟨hp, ht⟩ := h
    unfold update
    split
    · rw [Sorted, List.pairwise_cons]; exact ⟨hp, ht⟩
    · rw [Sorted, List.pairwise_cons]
      refine ⟨?_, sorted_update k f ht⟩
      intro q hq
      obtain ⟨q', hq', he⟩ := mem_update hq
      rw [← he]; exact hp q' hq'

theorem get_update_self (k : K) (f : V → V) :
    ∀ (l : List (K × V)), get k (update k f l) = (get k l).map f
  | [] => by simp [update, get]
  | p :: t => by
    unfold update
    split
    · rename_i hk; simp [get, hk]
    · rename_i hk; simp [get, hk, get_update_self k f t]

theorem get_update_ne {k k' : K} (f : V → V) (hne : k ≠ k') :
    ∀ (l : List (K × V)), get k' (update k f l) = get k' l
  | [] => by simp [update, get]
  | p :: t => by
    unfold update
    split
    · rename_i hk
      have : p.1 ≠ k' := fun h => hne (hk.symm.trans h)
      simp [get, this]
    · simp only [get]
      split
      · rfl
      · exact get_update_ne f hne t

theorem length_set_of_get_none [StrictTotal K] (k : K) (v : V) :
    ∀ (l : List (K × V)), get k l = none → (set k v l).length = l.length + 1
  | [], _ => by simp [set]
  | p :: t, h => by
    unfold get at h
    unfold set
    split
    · simp
    · split
      · rename_i _ he
        have : p.1 = k := he.symm
        simp [this] at h
      · split at h
        · simp at h
        · simp [length_set_of_get_none k v t h]

theorem length_set_of_get_some [StrictTotal K] (k : K) (v w : V) :
    ∀ {l : List (K × V)}, Sorted l → get k l = some w → (set k v l).length = l.length
  | [], _, h => by simp [get] at h
  | p :: t, hs, h => by
    rw [Sorted, List.pairwise_cons] at hs
    obtain ⟨hp, ht⟩ := hs
    unfold set
    split
    · rename_i hlt
      exfalso
      obtain ⟨q, hq, hqk⟩ := exists_of_get h
      simp at hq
      rcases hq with hq | hq
      · subst hq; rw [hqk] at hlt; exact StrictTotal.irrefl _ hlt
      · have := hp q hq
        rw [hqk] at this
        exact StrictTotal.irrefl _ (StrictTotal.trans _ _ _ hlt this)
    · split
      · simp
      · rename_i _ hne
        have hpk : p.1 ≠ k := fun e => hne e.symm
        unfold get at h
        rw [if_neg hpk] at h
        simp [length_set_of_get_some k v w ht h]

theorem length_remove_of_get_some (k : K) (w : V) :
    ∀ {l : List (K × V)}, get k l = some w → (remove k l).length + 1 = l.length
  | [], h => by simp [get] at h
  | p :: t, h => by
    unfold get at h
    unfold remove
    split
    · simp
    · rename_i hk
      rw [if_neg hk] at h
      simp [← length_remove_of_get_some k w h]

end AList

/-- `Map<K, V>` (SPEC-v3 §2.9): entries with strictly increasing keys. -/
def Map (K V : Type) [LT K] : Type := { l : List (K × V) // AList.Sorted l }

/-- `Set<K>`: a map to `Unit`. -/
abbrev Set (K : Type) [LT K] : Type := Map K Unit

namespace Map

variable {K V : Type} [LT K] [DecidableEq K] [DecidableRel (fun a b : K => a < b)] [StrictTotal K]

def empty : Map K V := ⟨[], List.Pairwise.nil⟩
def set (m : Map K V) (k : K) (v : V) : Map K V := ⟨AList.set k v m.1, AList.sorted_set k v m.2⟩
def get (m : Map K V) (k : K) : Option V := AList.get k m.1
def remove (m : Map K V) (k : K) : Map K V := ⟨AList.remove k m.1, AList.sorted_remove k m.2⟩
def update (m : Map K V) (k : K) (f : V → V) : Map K V :=
  ⟨AList.update k f m.1, AList.sorted_update k f m.2⟩
def contains (m : Map K V) (k : K) : Bool := (m.get k).isSome
def len (m : Map K V) : Nat := m.1.length
/-- The order of `for ((k, v) in m)`. -/
def toList (m : Map K V) : List (K × V) := m.1

@[simp] theorem get_empty (k : K) : (empty : Map K V).get k = none := rfl
@[simp] theorem get_set_self (m : Map K V) (k : K) (v : V) : (m.set k v).get k = some v :=
  AList.get_set_self k v m.1
theorem get_set_ne (m : Map K V) {k k' : K} (v : V) (h : k ≠ k') :
    (m.set k v).get k' = m.get k' := AList.get_set_ne v h m.1
@[simp] theorem get_remove_self (m : Map K V) (k : K) : (m.remove k).get k = none :=
  AList.get_remove_self k m.2
theorem get_remove_ne (m : Map K V) {k k' : K} (h : k ≠ k') :
    (m.remove k).get k' = m.get k' := AList.get_remove_ne h m.1
@[simp] theorem get_update_self (m : Map K V) (k : K) (f : V → V) :
    (m.update k f).get k = (m.get k).map f := AList.get_update_self k f m.1
theorem get_update_ne (m : Map K V) {k k' : K} (f : V → V) (h : k ≠ k') :
    (m.update k f).get k' = m.get k' := AList.get_update_ne f h m.1
/-- Iteration visits the keys in strictly increasing order (so each key once). -/
theorem toList_sorted (m : Map K V) : m.toList.Pairwise (fun p q => p.1 < q.1) := m.2
theorem len_set_new (m : Map K V) (k : K) (v : V) (h : m.get k = none) :
    (m.set k v).len = m.len + 1 := AList.length_set_of_get_none k v m.1 h
theorem len_set_old (m : Map K V) (k : K) (v w : V) (h : m.get k = some w) :
    (m.set k v).len = m.len := AList.length_set_of_get_some k v w m.2 h
theorem len_remove (m : Map K V) (k : K) (w : V) (h : m.get k = some w) :
    (m.remove k).len + 1 = m.len := AList.length_remove_of_get_some k w h
end Map

end Clever.Model
