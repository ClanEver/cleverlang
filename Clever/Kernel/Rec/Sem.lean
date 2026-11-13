import Clever.Kernel.Rec.Term

/-!
# Clever.Kernel.Rec.Sem — facts about evaluation with fuel

* **monotonicity** (`den_stable`): an answer that is not `.more` stays the same with more fuel,
  so two answers of one term agree (`den_det`);
* **locality** (`denWith_congr`): a term's meaning depends only on the variables below its
  `varBound`;
* **refinement under substitution** (`map_refine`): if every answer of `g i` under `A` is an
  answer of `g' i` under `A'`, then every answer of `t[g]` under `A` is an answer of `t[g']`
  under `A'`. Substitution of evaluated terms, instantiation of lemmas, rewriting and
  unfolding (`Clever/Kernel/Rec/Kernel.lean`) are all instances.
-/

namespace Clever.Kernel.Rec

/-- `.more` is below every result. -/
def Res.le (r r' : Res) : Prop := r = .more ∨ r = r'

theorem Res.le_refl (r : Res) : r.le r := .inr rfl

theorem Res.le_trans {a b c : Res} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  rcases h1 with h | h
  · exact .inl h
  · subst h; exact h2

theorem Res.bind_mono {r r' : Res} {f g : Val → Res} (h : r.le r') (hf : ∀ v, (f v).le (g v)) :
    (r.bind f).le (r'.bind g) := by
  rcases h with h | h
  · subst h; exact .inl rfl
  · subst h
    cases r with
    | ok v => exact hf v
    | trap => exact .inr rfl
    | more => exact .inl rfl

theorem denWith_mono {c c' : Nat → Val → Res} (hc : ∀ f x, (c f x).le (c' f x)) (A : Env) :
    ∀ t : Tm, (denWith c A t).le (denWith c' A t) := by
  intro t
  induction t with
  | var i => exact .inr rfl
  | lit v => exact .inr rfl
  | trap T => exact .inr rfl
  | op1 o a ih => exact Res.bind_mono ih (fun _ => .inr rfl)
  | op2 o a b iha ihb => exact Res.bind_mono iha (fun _ => Res.bind_mono ihb (fun _ => .inr rfl))
  | ite c a b ihc iha ihb =>
    refine Res.bind_mono ihc (fun x => ?_)
    cases x with
    | bool b => cases b <;> assumption
    | _ => exact .inr rfl
  | call f a ih => exact Res.bind_mono ih (fun x => hc f x)

theorem run_mono (S : Sig) : ∀ n f x, (run S n f x).le (run S (n + 1) f x) := by
  intro n
  induction n with
  | zero => intro f x; exact .inl rfl
  | succ n ih =>
    intro f x
    simp only [run]
    cases S.fns[f]? with
    | none => exact .inr rfl
    | some fn => exact denWith_mono ih _ _

theorem run_mono_le (S : Sig) {n m : Nat} (h : n ≤ m) : ∀ f x, (run S n f x).le (run S m f x) := by
  induction h with
  | refl => intro f x; exact .inr rfl
  | step _ ih => intro f x; exact Res.le_trans (ih f x) (run_mono S _ f x)

theorem den_mono (S : Sig) {n m : Nat} (h : n ≤ m) (A : Env) (t : Tm) :
    (den S n A t).le (den S m A t) := denWith_mono (run_mono_le S h) A t

theorem den_stable (S : Sig) {n m : Nat} {A : Env} {t : Tm} {r : Res}
    (h : den S n A t = r) (hr : r ≠ .more) (hnm : n ≤ m) : den S m A t = r := by
  rcases den_mono S hnm A t with h' | h'
  · rw [h] at h'; exact absurd h' hr
  · rw [← h', h]

theorem run_stable (S : Sig) {n m f : Nat} {x : Val} {r : Res}
    (h : run S n f x = r) (hr : r ≠ .more) (hnm : n ≤ m) : run S m f x = r := by
  rcases run_mono_le S hnm f x with h' | h'
  · rw [h] at h'; exact absurd h' hr
  · rw [← h', h]

theorem den_det (S : Sig) {n m : Nat} {A : Env} {t : Tm} {r r' : Res}
    (h : den S n A t = r) (h' : den S m A t = r') (hr : r ≠ .more) (hr' : r' ≠ .more) : r = r' := by
  have a := den_stable S h hr (Nat.le_max_left n m)
  have b := den_stable S h' hr' (Nat.le_max_right n m)
  rw [← a, ← b]

/-! ## Locality -/

theorem denWith_congr (c : Nat → Val → Res) (A B : Env) :
    ∀ t : Tm, (∀ i, i < t.varBound → A i = B i) → denWith c A t = denWith c B t := by
  intro t
  induction t with
  | var i => intro h; simp only [denWith, h i (by simp [Tm.varBound])]
  | lit v => intro _; rfl
  | trap T => intro _; rfl
  | op1 o a ih => intro h; simp only [denWith, ih h]
  | op2 o a b iha ihb =>
    intro h
    simp only [Tm.varBound] at h
    simp only [denWith, iha (fun i hi => h i (by omega)), ihb (fun i hi => h i (by omega))]
  | ite c a b ihc iha ihb =>
    intro h
    simp only [Tm.varBound] at h
    simp only [denWith, ihc (fun i hi => h i (by omega)), iha (fun i hi => h i (by omega)),
      ihb (fun i hi => h i (by omega))]
  | call f a ih => intro h; simp only [denWith, ih h]

theorem den_congr (S : Sig) (n : Nat) (A B : Env) (t : Tm)
    (h : ∀ i, i < t.varBound → A i = B i) : den S n A t = den S n B t :=
  denWith_congr _ A B t h

/-! ## Inversion of `bind` -/

theorem Res.bind_inv {r : Res} {f : Val → Res} {q : Res} (h : r.bind f = q) (hq : q ≠ .more) :
    (∃ v, r = .ok v ∧ f v = q) ∨ (r = .trap ∧ q = .trap) := by
  cases r with
  | ok v => exact .inl ⟨v, rfl, h⟩
  | trap => exact .inr ⟨rfl, h.symm⟩
  | more => exact absurd h.symm hq

theorem Res.ofOption_ne_more (o : Option Val) : Res.ofOption o ≠ .more := by
  cases o <;> simp [Res.ofOption]

/-! ## Refinement under substitution -/

/-- Every answer of `t` under `A` is an answer of `t'` under `A'`. -/
def Refines (S : Sig) (A : Env) (t : Tm) (A' : Env) (t' : Tm) : Prop :=
  ∀ r, r ≠ .more → (∃ n, den S n A t = r) → ∃ n, den S n A' t' = r

theorem map_refine (S : Sig) (g g' : Nat → Tm) (A A' : Env)
    (h : ∀ i, Refines S A (g i) A' (g' i)) :
    ∀ t : Tm, Refines S A (t.mapVars g) A' (t.mapVars g') := by
  intro t
  induction t with
  | var i => exact h i
  | lit v => intro r _ ⟨n, hn⟩; exact ⟨n, hn⟩
  | trap T => intro r _ ⟨n, hn⟩; exact ⟨n, hn⟩
  | op1 o a ih =>
    intro r hr ⟨n, hn⟩
    simp only [Tm.mapVars, den, denWith] at hn
    rcases Res.bind_inv hn hr with ⟨v, hv, hf⟩ | ⟨ht, hq⟩
    · obtain ⟨m, hm⟩ := ih (.ok v) (by simp) ⟨n, hv⟩
      refine ⟨m, ?_⟩
      simp only [den] at hm
      simp only [Tm.mapVars, den, denWith, hm, Res.bind, hf]
    · obtain ⟨m, hm⟩ := ih .trap (by simp) ⟨n, ht⟩
      refine ⟨m, ?_⟩
      simp only [den] at hm
      simp only [Tm.mapVars, den, denWith, hm, Res.bind, hq]
  | op2 o a b iha ihb =>
    intro r hr ⟨n, hn⟩
    simp only [Tm.mapVars, den, denWith] at hn
    rcases Res.bind_inv hn hr with ⟨x, hx, hf⟩ | ⟨ht, hq⟩
    · obtain ⟨m1, hm1⟩ := iha (.ok x) (by simp) ⟨n, hx⟩
      rcases Res.bind_inv hf hr with ⟨y, hy, hg⟩ | ⟨ht, hq⟩
      · obtain ⟨m2, hm2⟩ := ihb (.ok y) (by simp) ⟨n, hy⟩
        refine ⟨max m1 m2, ?_⟩
        have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 m2)
        have e2 := den_stable S hm2 (by simp) (Nat.le_max_right m1 m2)
        simp only [den] at e1 e2
        simp only [Tm.mapVars, den, denWith, e1, e2, Res.bind, hg]
      · obtain ⟨m2, hm2⟩ := ihb .trap (by simp) ⟨n, ht⟩
        refine ⟨max m1 m2, ?_⟩
        have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 m2)
        have e2 := den_stable S hm2 (by simp) (Nat.le_max_right m1 m2)
        simp only [den] at e1 e2
        simp only [Tm.mapVars, den, denWith, e1, e2, Res.bind, hq]
    · obtain ⟨m, hm⟩ := iha .trap (by simp) ⟨n, ht⟩
      refine ⟨m, ?_⟩
      simp only [den] at hm
      simp only [Tm.mapVars, den, denWith, hm, Res.bind, hq]
  | ite c a b ihc iha ihb =>
    intro r hr ⟨n, hn⟩
    simp only [Tm.mapVars, den, denWith] at hn
    rcases Res.bind_inv hn hr with ⟨x, hx, hf⟩ | ⟨ht, hq⟩
    · obtain ⟨m1, hm1⟩ := ihc (.ok x) (by simp) ⟨n, hx⟩
      have branch : ∀ (u u' : Tm), Refines S A u A' u' → denWith (run S n) A u = r →
          (∀ k, Res.sel x (fun _ => denWith (run S k) A' (Tm.mapVars g' a))
            (fun _ => denWith (run S k) A' (Tm.mapVars g' b)) = denWith (run S k) A' u') →
          ∃ k, den S k A' (Tm.mapVars g' (.ite c a b)) = r := by
        intro u u' hu hur hsel
        obtain ⟨m2, hm2⟩ := hu r hr ⟨n, hur⟩
        refine ⟨max m1 m2, ?_⟩
        have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 m2)
        have e2 := den_stable S hm2 hr (Nat.le_max_right m1 m2)
        simp only [den] at e1 e2
        simp only [Tm.mapVars, den, denWith, e1, Res.bind, hsel, e2]
      cases x with
      | bool bb =>
        cases bb with
        | true => exact branch _ _ iha hf (fun k => rfl)
        | false => exact branch _ _ ihb hf (fun k => rfl)
      | _ =>
        refine ⟨m1, ?_⟩
        simp only [den] at hm1
        simp only [Tm.mapVars, den, denWith, hm1, Res.bind]
        exact hf
    · obtain ⟨m, hm⟩ := ihc .trap (by simp) ⟨n, ht⟩
      refine ⟨m, ?_⟩
      simp only [den] at hm
      simp only [Tm.mapVars, den, denWith, hm, Res.bind, hq]
  | call f a ih =>
    intro r hr ⟨n, hn⟩
    simp only [Tm.mapVars, den, denWith] at hn
    rcases Res.bind_inv hn hr with ⟨x, hx, hf⟩ | ⟨ht, hq⟩
    · obtain ⟨m1, hm1⟩ := ih (.ok x) (by simp) ⟨n, hx⟩
      refine ⟨max m1 n, ?_⟩
      have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 n)
      have e2 := run_stable S hf hr (Nat.le_max_right m1 n)
      simp only [den] at e1
      simp only [Tm.mapVars, den, denWith, e1, Res.bind, e2]
    · obtain ⟨m, hm⟩ := ih .trap (by simp) ⟨n, ht⟩
      refine ⟨m, ?_⟩
      simp only [den] at hm
      simp only [Tm.mapVars, den, denWith, hm, Res.bind, hq]

theorem mapVars_var (t : Tm) : t.mapVars .var = t := by
  induction t with
  | var i => rfl
  | lit v => rfl
  | trap T => rfl
  | op1 o a ih => simp only [Tm.mapVars, ih]
  | op2 o a b iha ihb => simp only [Tm.mapVars, iha, ihb]
  | ite c a b ihc iha ihb => simp only [Tm.mapVars, ihc, iha, ihb]
  | call f a ih => simp only [Tm.mapVars, ih]

theorem Refines.holds {S : Sig} {A A' : Env} {t t' : Tm} (h : Refines S A t A' t')
    (ht : Holds S A t) : Holds S A' t' := h _ (by simp) ht

end Clever.Kernel.Rec
