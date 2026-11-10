/-!
# Clever.Flow.SchedProofs — reordering pure scalar code preserves the final store (§6.2)

SPEC-v2 §6.5: for straight-line pure scalar instructions (`bin`, `not`, `zext`, `trunc`,
`sext`, `select`, `mov`, `prim`) over a local store, any permutation that keeps the data
dependencies of the table of §6.1 yields the same final store as the input.

Each such instruction writes one local (`prim` with several results is several writes of
the same shape) with a value computed from the locals it reads and nothing else: no memory,
no trap. `PInst` is that shape: `dst`, the locals `srcs` it reads, and `eval`, which may
look only at `srcs` (`footprint`). Two instructions are independent exactly when the data
row of the table relates neither order (`Indep`: different destinations, neither reads the
other's destination).

A dependency-respecting permutation is described the way the list scheduler builds it
(`Respects`): the output's first item `x` comes from anywhere in the input, provided every
input item before it is independent of it, and the rest of the output respects the rest of
the input. (The validator's pairwise condition — no inverted pair is dependent — implies
this: the first output item has no dependent predecessor among the input items it passed.)

Memory, guards and units are not covered here; they are tested (`Clever/Tests/Sched.lean`,
the validator on every compile, and the differential suite).
-/

namespace Clever.Flow.Sched.Proofs

/-- A pure instruction writing `dst` from the locals `srcs`. -/
structure PInst (α : Type) where
  dst  : Nat
  srcs : List Nat
  eval : (Nat → α) → α
  footprint : ∀ s t : Nat → α, (∀ r ∈ srcs, s r = t r) → eval s = eval t

variable {α : Type}

/-- Run one instruction on a store. -/
def step (s : Nat → α) (i : PInst α) : Nat → α :=
  fun x => if x = i.dst then i.eval s else s x

/-- Run a list of instructions, first to last. -/
def run (s : Nat → α) (l : List (PInst α)) : Nat → α := l.foldl step s

/-- No data dependency between `a` and `b` in either order (§6.1, first row). -/
def Indep (a b : PInst α) : Prop := a.dst ≠ b.dst ∧ a.dst ∉ b.srcs ∧ b.dst ∉ a.srcs

theorem eval_step_other (a b : PInst α) (h : a.dst ∉ b.srcs) (s : Nat → α) :
    b.eval (step s a) = b.eval s := by
  apply b.footprint
  intro r hr
  simp only [step]
  split
  · next he => subst he; exact absurd hr h
  · rfl

/-- Two independent instructions commute. -/
theorem step_comm (a b : PInst α) (h : Indep a b) (s : Nat → α) :
    step (step s a) b = step (step s b) a := by
  obtain ⟨hd, hab, hba⟩ := h
  have e1 := eval_step_other a b hab s
  have e2 := eval_step_other b a hba s
  funext x
  simp only [step]
  by_cases hxb : x = b.dst
  · subst hxb
    have : ¬ b.dst = a.dst := fun h => hd h.symm
    simp [this, e1]
  · by_cases hxa : x = a.dst
    · subst hxa; simp [hxb, e2]
    · simp [hxa, hxb]

/-- An instruction independent of everything before it can move to the front. -/
theorem run_bubble (p q : List (PInst α)) (x : PInst α) (h : ∀ y ∈ p, Indep y x)
    (s : Nat → α) : run s (p ++ x :: q) = run s (x :: (p ++ q)) := by
  induction p generalizing s with
  | nil => rfl
  | cons y p ih =>
    have hy : Indep y x := h y (List.mem_cons_self ..)
    have hp : ∀ z ∈ p, Indep z x := fun z hz => h z (List.mem_cons_of_mem _ hz)
    show run (step s y) (p ++ x :: q) = run (step (step s x) y) (p ++ q)
    rw [ih hp, ← step_comm y x hy]
    rfl

/-- A permutation of the input that keeps every data dependency, built front to back. -/
inductive Respects : List (PInst α) → List (PInst α) → Prop
  | nil : Respects [] []
  | cons (p q r : List (PInst α)) (x : PInst α) :
      (∀ y ∈ p, Indep y x) → Respects (p ++ q) r → Respects (p ++ x :: q) (x :: r)

/-- §6.5: a dependency-respecting permutation of pure scalar instructions computes the
same final store. -/
theorem run_respects {l l' : List (PInst α)} (h : Respects l l') (s : Nat → α) :
    run s l = run s l' := by
  induction h generalizing s with
  | nil => rfl
  | cons p q r x hx _ ih =>
    rw [run_bubble p q x hx]
    exact ih (step s x)

/-- The output of `Respects` is a permutation of the input (nothing dropped or added). -/
theorem Respects.perm {l l' : List (PInst α)} (h : Respects l l') : l.Perm l' := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons p q r x _ _ ih =>
    exact (List.perm_middle).trans (List.Perm.cons x ih)

end Clever.Flow.Sched.Proofs
