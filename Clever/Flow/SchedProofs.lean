import Clever.Flow.SchedProofs.Lift

/-!
# Clever.Flow.SchedProofs — the scheduler's validator is sound (SPEC-v2 §6.2, §6.5)

The scheduler (`Flow/Sched.lean`) reorders the items of every region and hands its output to
the independent validator `SchedCheck.checkFunc`; a rejection is an internal compiler error.
This file and `Clever/Flow/SchedProofs/` prove that **everything the validator accepts is
correct**:

```
theorem Sem.checkFunc_sound (m : Module) (before after : Func)
    (h : checkFunc m before after = .ok ()) (σ : Ctx) (hσ : σ.Good) (fuel : Nat) (s : St)
    (hne : (execL σ (envOf m before) fuel before.body s).out ≠ .err) :
    (execL σ (envOf m before) fuel after.body s).out =
      (execL σ (envOf m before) fuel before.body s).out
```

The scheduled body ends exactly as the original one does — normally with the same locals,
memory and stack pointer, by the same branch, returning the same values with the same memory,
or trapping with the same reason and the same memory — from every machine state, for every
callee (calls go to an arbitrary oracle), with any amount of loop fuel, whenever the original
does not fail. The semantics is `Clever/Flow/SchedSem.lean`, a total restatement of the
reference interpreter `Interp.exec` (which is `partial`, so nothing can be proved about it
directly); its module doc lists the five places where it differs from the interpreter and why
(call oracle, fuel, uninitialized reads in pure code, the flat-memory shortcuts, objects).

`σ.Good` is the assumption the dependency table of §6.1 rests on and nothing else: accesses
through distinct roots (`alloca`s, `restrict` pointer parameters) stay in disjoint objects,
data segments are read-only. The theorem holds for every `Env` the validator is given: the
root and stability analysis of `envOf` is not trusted (a wrong root makes an access leave its
object, which the semantics treats as undefined).

How it is proved (each file's module doc has the details):

* `SchedProofs/Mem`: the interpreter's memory as bytes at locations; `Mem.read`/`Mem.write`
  frame and congruence lemmas.
* `SchedProofs/Footprint` (`frame`): a run of a loop-free, non-barrier instruction writes
  only the locals `info` lists, changes only the bytes its log marks as written, and logs only
  accesses that `info`'s `mem` records account for, at the address and size they describe.
* `SchedProofs/Stable` (`stable`): a run depends only on the locals `info` says it reads and on
  the bytes it touches.
* `SchedProofs/Commute`, `SchedProofs/Swap` (`commute`): two items that `depends` leaves
  unordered commute; `acc_disjoint` is where `mayOverlap`'s three rules (distinct roots, data
  segments, disjoint constant offsets from one address) meet `σ.Good`.
* `SchedProofs/Region` (`run_respects`): a reordering in which no item moves above one it
  depends on (`Respects`) is correct.
* `SchedProofs/Check` (`matchItems_respects`): the validator's matching accepts only such
  reorderings (its pairwise check that no inverted pair depends on each other is exactly that).
* `SchedProofs/Lift` (`checkList_sound`, `checkFunc_sound`): regions, units, blocks, loops and
  `ite`s, by induction on the input.

`proofs/sched_audit.lean` checks that every theorem above depends only on `propext`,
`Classical.choice` and `Quot.sound`.

The section below is the first, pure-scalar version of §6.5 (an abstract store, no memory, no
traps); `checkFunc_sound` supersedes it and it is kept as a small self-contained example.
-/

namespace Clever.Flow.Sched.Proofs

/-! ## Pure scalar code on an abstract store

For straight-line pure scalar instructions over a local store (`PInst`: a destination, the
locals it reads, and an `eval` that looks only at those), any permutation that keeps the data
dependencies (`Respects`, built front to back) yields the same final store (`run_respects`). -/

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

namespace Clever.Flow.Sched

/-- **The scheduler's validator is sound** (the statement of `Sem.checkFunc_sound`, under the
name the trust report and the audit use). -/
theorem checkFunc_sound (m : Module) (before after : Func) (h : checkFunc m before after = .ok ())
    (σ : Sem.Ctx) (hσ : σ.Good) (fuel : Nat) (s : Sem.St)
    (hne : (Sem.execL σ (envOf m before) fuel before.body s).out ≠ .err) :
    (Sem.execL σ (envOf m before) fuel after.body s).out =
      (Sem.execL σ (envOf m before) fuel before.body s).out :=
  Sem.checkFunc_sound m before after h σ hσ fuel s hne

end Clever.Flow.Sched
