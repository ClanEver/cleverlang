import Clever.Flow.SchedProofs.Swap

/-!
# Clever.Flow.SchedProofs.Region — reordering a region

* `bubble`: an item moves in front of a run of items that do not depend on it.
* `Respects env xs zs`: `zs` is a reordering of `xs` built front to back, each item taken from
  anywhere in what is left provided no item left before it depends on it.
* `run_respects`: such a reordering of items ends as the input does, whenever the input does
  not fail.
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp Sched

theorem execL_append_out (σ : Ctx) (env : Env) (fuel : Nat) (l1 l2 : List Inst) (s : St) :
    (execL σ env fuel (l1 ++ l2) s).out =
      match (execL σ env fuel l1 s).out with
      | .ok s' => (execL σ env fuel l2 s').out
      | o => o := by
  induction l1 generalizing s with
  | nil => rfl
  | cons j js ih =>
    rw [List.cons_append, execL_cons, execL_cons]
    unfold seqR
    cases h : (exec σ env fuel j s).out with
    | ok s1 => simp only; exact ih s1
    | _ => simp only [h]

theorem execL_cons_out (σ : Ctx) (env : Env) (fuel : Nat) (j : Inst) (js : List Inst) (s : St) :
    (execL σ env fuel (j :: js) s).out =
      match (exec σ env fuel j s).out with
      | .ok s' => (execL σ env fuel js s').out
      | o => o := by
  rw [execL_cons]; unfold seqR
  cases h : (exec σ env fuel j s).out with
  | ok s1 => rfl
  | _ => simp only [h]

/-- Two lists that end the same way after the same first part. -/
theorem out_congr_prefix (σ : Ctx) (env : Env) (fuel : Nat) {a b : List Inst} (rest : List Inst)
    (s : St) (h : (execL σ env fuel a s).out = (execL σ env fuel b s).out) :
    (execL σ env fuel (a ++ rest) s).out = (execL σ env fuel (b ++ rest) s).out := by
  rw [execL_append_out, execL_append_out, h]

/-- An item moves to the front of a run of items none of which it depends on. -/
theorem bubble (σ : Ctx) (hσ : σ.Good) (env : Env) (fuel : Nat) (x : Inst) (hx : isItem x = true)
    (q : List Inst) : ∀ (p : List Inst) (s : St), (∀ y ∈ p, isItem y = true) →
    (∀ y ∈ p, depends env (info env y) (info env x) = false) →
    (execL σ env fuel (p ++ x :: q) s).out ≠ .err →
    (execL σ env fuel (x :: (p ++ q)) s).out = (execL σ env fuel (p ++ x :: q) s).out
  | [], s, _, _, _ => rfl
  | y :: p, s, hi, hd, hne => by
    have hy : isItem y = true := hi y (List.mem_cons_self ..)
    have hdy := hd y (List.mem_cons_self ..)
    -- first: y then (x moved over p)
    have h1 : (execL σ env fuel (y :: x :: (p ++ q)) s).out =
        (execL σ env fuel (y :: p ++ x :: q) s).out := by
      rw [List.cons_append, execL_cons_out, execL_cons_out]
      cases h : (exec σ env fuel y s).out with
      | ok s1 =>
        simp only
        apply bubble σ hσ env fuel x hx q p s1 (fun z hz => hi z (List.mem_cons_of_mem _ hz))
          (fun z hz => hd z (List.mem_cons_of_mem _ hz))
        intro he; apply hne
        rw [List.cons_append, execL_cons_out, h]; exact he
      | _ => rfl
    -- then: swap y and x
    have hne1 : (execL σ env fuel (y :: x :: (p ++ q)) s).out ≠ .err := by rw [h1]; exact hne
    have hyx : (execL σ env fuel [y, x] s).out ≠ .err := by
      intro he; apply hne1
      have : y :: x :: (p ++ q) = [y, x] ++ (p ++ q) := rfl
      rw [this, execL_append_out, he]
    have hsw := commute σ hσ env fuel hy hx hdy s hyx
    rw [← h1]
    have e1 : x :: ((y :: p) ++ q) = [x, y] ++ (p ++ q) := rfl
    have e2 : y :: x :: (p ++ q) = [y, x] ++ (p ++ q) := rfl
    rw [e1, e2]
    exact out_congr_prefix σ env fuel (p ++ q) s hsw

/-- A reordering of a region built front to back: the next output item is any remaining input
item that no remaining input item before it depends on. -/
inductive Respects (env : Env) : List Inst → List Inst → Prop
  | nil : Respects env [] []
  | cons (p q r : List Inst) (x : Inst) :
      (∀ y ∈ p, depends env (info env y) (info env x) = false) →
      Respects env (p ++ q) r → Respects env (p ++ x :: q) (x :: r)

/-- A dependency-respecting reordering of items ends as the input does. -/
theorem run_respects (σ : Ctx) (hσ : σ.Good) (env : Env) (fuel : Nat) {l l' : List Inst}
    (h : Respects env l l') : (∀ z ∈ l, isItem z = true) → ∀ s,
    (execL σ env fuel l s).out ≠ .err →
    (execL σ env fuel l' s).out = (execL σ env fuel l s).out := by
  induction h with
  | nil => intro _ s _; rfl
  | cons p q r x hdep _ ih =>
    intro hi s hne
    have hx : isItem x = true := hi x (by simp)
    have hp : ∀ y ∈ p, isItem y = true := fun y hy => hi y (by simp [hy])
    have hpq : ∀ z ∈ p ++ q, isItem z = true := fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact hi z (by simp [hz])
      · exact hi z (by simp [hz])
    rw [← bubble σ hσ env fuel x hx q p s hp hdep hne]
    have hne' := hne
    rw [← bubble σ hσ env fuel x hx q p s hp hdep hne] at hne'
    rw [execL_cons_out, execL_cons_out] at *
    cases h : (exec σ env fuel x s).out with
    | ok s1 =>
      simp only [h] at hne' ⊢
      exact ih hpq s1 hne'
    | _ => rfl

end Clever.Flow.Sched.Sem
