import Clever.Kernel.Rec.Sem

/-!
# Clever.Kernel.Rec.Lim — the least fixed point of a signature, as a callee

`den S n A t` evaluates calls nested at most `n` deep and answers `.more` when that is not
enough. A proof about a translation that emits calls (`Clever/Kernel/Rec/FromCoreSound.lean`)
wants a meaning that does not count fuel: a callee whose calls unfold exactly. This file
defines it and relates it to `den`:

* `runLim S f x` is the answer some fuel gives (`.more` when none does): the least fixed point
  of the signature's functions (`run_stable` makes it well defined);
* `cT S` is `runLim S` with divergence read as a trap. It never answers `.more`
  (`cT_ne_more`) and unfolds exactly (`cT_unfold`), so evaluation with it (`denWith (cT S)`)
  behaves like a total evaluator;
* a claim that holds (`Holds`, what the kernel proves) evaluates to `true` with `cT S`
  (`holds_cT`), and a value of `denWith (cT S)` is a value of `den` with some fuel
  (`cT_ok_den`). So a term that evaluates to `false` or traps under `cT S` does not hold.
-/

namespace Clever.Kernel.Rec

/-- The answer some fuel gives to a call, `.more` when none does. -/
noncomputable def runLim (S : Sig) (f : Nat) (x : Val) : Res :=
  open Classical in
  if h : ∃ n, run S n f x ≠ .more then run S (Classical.choose h) f x else .more

/-- Divergence read as a trap. -/
def Res.noMore : Res → Res
  | .more => .trap
  | r => r

/-- The callee of the least fixed point, divergence a trap. -/
noncomputable def cT (S : Sig) (f : Nat) (x : Val) : Res := (runLim S f x).noMore

theorem Res.noMore_ne_more (r : Res) : r.noMore ≠ .more := by
  cases r <;> simp [Res.noMore]

theorem cT_ne_more (S : Sig) (f : Nat) (x : Val) : cT S f x ≠ .more := Res.noMore_ne_more _

theorem runLim_eq {S : Sig} {n f : Nat} {x : Val} {r : Res} (h : run S n f x = r) (hr : r ≠ .more) :
    runLim S f x = r := by
  have hex : ∃ n, run S n f x ≠ .more := ⟨n, by rw [h]; exact hr⟩
  simp only [runLim, hex, dite_true]
  have hc := Classical.choose_spec hex
  have a := run_stable S h hr (Nat.le_max_left n (Classical.choose hex))
  have b := run_stable S (rfl : run S (Classical.choose hex) f x = _) hc
    (Nat.le_max_right n (Classical.choose hex))
  rw [← b, a]

theorem runLim_spec {S : Sig} {f : Nat} {x : Val} {r : Res} (h : runLim S f x = r) (hr : r ≠ .more) :
    ∃ n, run S n f x = r := by
  unfold runLim at h
  split at h
  · exact ⟨_, h⟩
  · exact absurd h.symm hr

theorem run_le_lim (S : Sig) (n f : Nat) (x : Val) : (run S n f x).le (runLim S f x) := by
  cases h : run S n f x with
  | more => exact .inl rfl
  | ok v => exact .inr (runLim_eq h (by simp)).symm
  | trap => exact .inr (runLim_eq h (by simp)).symm

theorem den_le_lim (S : Sig) (n : Nat) (A : Env) (t : Tm) :
    (den S n A t).le (denWith (runLim S) A t) :=
  denWith_mono (fun f x => run_le_lim S n f x) A t

/-- A definite answer of the least fixed point is an answer of `den` with some fuel. -/
theorem lim_den {S : Sig} (A : Env) :
    ∀ (t : Tm) {r : Res}, denWith (runLim S) A t = r → r ≠ .more → ∃ n, den S n A t = r := by
  intro t
  induction t with
  | var i => intro r h _; exact ⟨0, h⟩
  | lit v => intro r h _; exact ⟨0, h⟩
  | trap T => intro r h _; exact ⟨0, h⟩
  | op1 o a ih =>
    intro r h hr
    simp only [denWith] at h
    rcases Res.bind_inv h hr with ⟨v, hv, hf⟩ | ⟨ht, hq⟩
    · obtain ⟨m, hm⟩ := ih hv (by simp)
      exact ⟨m, by simp only [den, denWith] at hm ⊢; rw [hm]; exact hf⟩
    · obtain ⟨m, hm⟩ := ih ht (by simp)
      exact ⟨m, by simp only [den, denWith] at hm ⊢; rw [hm, hq]; rfl⟩
  | op2 o a b iha ihb =>
    intro r h hr
    simp only [denWith] at h
    rcases Res.bind_inv h hr with ⟨x, hx, hf⟩ | ⟨ht, hq⟩
    · obtain ⟨m1, hm1⟩ := iha hx (by simp)
      rcases Res.bind_inv hf hr with ⟨y, hy, hg⟩ | ⟨ht, hq⟩
      · obtain ⟨m2, hm2⟩ := ihb hy (by simp)
        refine ⟨max m1 m2, ?_⟩
        have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 m2)
        have e2 := den_stable S hm2 (by simp) (Nat.le_max_right m1 m2)
        simp only [den] at e1 e2 ⊢
        simp only [denWith, e1, e2, Res.bind, hg]
      · obtain ⟨m2, hm2⟩ := ihb ht (by simp)
        refine ⟨max m1 m2, ?_⟩
        have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 m2)
        have e2 := den_stable S hm2 (by simp) (Nat.le_max_right m1 m2)
        simp only [den] at e1 e2 ⊢
        simp only [denWith, e1, e2, Res.bind, hq]
    · obtain ⟨m, hm⟩ := iha ht (by simp)
      exact ⟨m, by simp only [den, denWith] at hm ⊢; rw [hm, hq]; rfl⟩
  | ite c a b ihc iha ihb =>
    intro r h hr
    simp only [denWith] at h
    rcases Res.bind_inv h hr with ⟨x, hx, hf⟩ | ⟨ht, hq⟩
    · obtain ⟨m1, hm1⟩ := ihc hx (by simp)
      cases x with
      | bool bb =>
        cases bb with
        | true =>
          obtain ⟨m2, hm2⟩ := iha hf hr
          refine ⟨max m1 m2, ?_⟩
          have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 m2)
          have e2 := den_stable S hm2 hr (Nat.le_max_right m1 m2)
          simp only [den] at e1 e2 ⊢
          simp only [denWith, e1, Res.bind, Res.sel, e2]
        | false =>
          obtain ⟨m2, hm2⟩ := ihb hf hr
          refine ⟨max m1 m2, ?_⟩
          have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 m2)
          have e2 := den_stable S hm2 hr (Nat.le_max_right m1 m2)
          simp only [den] at e1 e2 ⊢
          simp only [denWith, e1, Res.bind, Res.sel, e2]
      | _ =>
        refine ⟨m1, ?_⟩
        simp only [den] at hm1 ⊢
        simp only [denWith, hm1, Res.bind]
        exact hf
    · obtain ⟨m, hm⟩ := ihc ht (by simp)
      exact ⟨m, by simp only [den, denWith] at hm ⊢; rw [hm, hq]; rfl⟩
  | call f a ih =>
    intro r h hr
    simp only [denWith] at h
    rcases Res.bind_inv h hr with ⟨x, hx, hf⟩ | ⟨ht, hq⟩
    · obtain ⟨m1, hm1⟩ := ih hx (by simp)
      obtain ⟨m2, hm2⟩ := runLim_spec hf hr
      refine ⟨max m1 m2, ?_⟩
      have e1 := den_stable S hm1 (by simp) (Nat.le_max_left m1 m2)
      have e2 := run_stable S hm2 hr (Nat.le_max_right m1 m2)
      simp only [den] at e1 ⊢
      simp only [denWith, e1, Res.bind, e2]
    · obtain ⟨m, hm⟩ := ih ht (by simp)
      exact ⟨m, by simp only [den, denWith] at hm ⊢; rw [hm, hq]; rfl⟩

/-- Evaluation with `cT S` is evaluation with the least fixed point, divergence a trap. -/
theorem den_cT (S : Sig) (A : Env) : ∀ t : Tm, denWith (cT S) A t = (denWith (runLim S) A t).noMore := by
  intro t
  induction t with
  | var i => rfl
  | lit v => rfl
  | trap T => rfl
  | op1 o a ih =>
    simp only [denWith, ih]
    cases denWith (runLim S) A a <;> simp [Res.bind, Res.noMore, Res.ofOption] <;>
      split <;> simp_all [Res.noMore]
  | op2 o a b iha ihb =>
    simp only [denWith, iha, ihb]
    cases denWith (runLim S) A a <;> cases denWith (runLim S) A b <;>
      simp [Res.bind, Res.noMore, Res.ofOption] <;> split <;> simp_all [Res.noMore]
  | ite c a b ihc iha ihb =>
    simp only [denWith, ihc, iha, ihb]
    cases denWith (runLim S) A c with
    | ok x =>
      simp only [Res.noMore, Res.bind]
      cases x with
      | bool bb => cases bb <;> rfl
      | _ => rfl
    | trap => rfl
    | more => rfl
  | call f a ih =>
    simp only [denWith, ih]
    cases denWith (runLim S) A a <;> rfl

theorem runLim_unfold (S : Sig) (f : Nat) (x : Val) :
    runLim S f x = match S.fns[f]? with
      | some fn => denWith (runLim S) (fun _ => x) fn.body
      | none => .trap := by
  cases hf : S.fns[f]? with
  | none =>
    exact runLim_eq (n := 1) (by simp [run, hf]) (by simp)
  | some fn =>
    simp only []
    cases hR : denWith (runLim S) (fun _ => x) fn.body with
    | more =>
      cases hL : runLim S f x with
      | more => rfl
      | ok v =>
        exfalso
        obtain ⟨n, hn⟩ := runLim_spec hL (by simp)
        cases n with
        | zero => simp [run] at hn
        | succ n =>
          simp only [run, hf] at hn
          rcases den_le_lim S n (fun _ => x) fn.body with h | h
          · simp only [den] at h; rw [hn] at h; cases h
          · simp only [den] at h; rw [hn, hR] at h; cases h
      | trap =>
        exfalso
        obtain ⟨n, hn⟩ := runLim_spec hL (by simp)
        cases n with
        | zero => simp [run] at hn
        | succ n =>
          simp only [run, hf] at hn
          rcases den_le_lim S n (fun _ => x) fn.body with h | h
          · simp only [den] at h; rw [hn] at h; cases h
          · simp only [den] at h; rw [hn, hR] at h; cases h
    | ok v =>
      obtain ⟨n, hn⟩ := lim_den (S := S) (fun _ => x) fn.body hR (by simp)
      exact runLim_eq (n := n + 1) (by simp only [run, hf]; exact hn) (by simp)
    | trap =>
      obtain ⟨n, hn⟩ := lim_den (S := S) (fun _ => x) fn.body hR (by simp)
      exact runLim_eq (n := n + 1) (by simp only [run, hf]; exact hn) (by simp)

/-- `cT S` unfolds exactly: a call is its function's body at the argument. -/
theorem cT_unfold (S : Sig) (f : Nat) (x : Val) :
    cT S f x = match S.fns[f]? with
      | some fn => denWith (cT S) (fun _ => x) fn.body
      | none => .trap := by
  simp only [cT, runLim_unfold S f x]
  cases S.fns[f]? with
  | none => rfl
  | some fn => exact (den_cT S _ fn.body).symm

/-- What holds evaluates to `true` under `cT S`. -/
theorem holds_cT {S : Sig} {A : Env} {t : Tm} (h : Holds S A t) :
    denWith (cT S) A t = .ok (.bool true) := by
  obtain ⟨n, hn⟩ := h
  rw [den_cT]
  rcases den_le_lim S n A t with h | h
  · rw [hn] at h; cases h
  · rw [← h, hn]; rfl

/-- A value under `cT S` is a value of `den` with some fuel. -/
theorem cT_ok_den {S : Sig} {A : Env} {t : Tm} {v : Val} (h : denWith (cT S) A t = .ok v) :
    ∃ n, den S n A t = .ok v := by
  rw [den_cT] at h
  cases hl : denWith (runLim S) A t with
  | ok w => rw [hl] at h; cases h; exact lim_den A t hl (by simp)
  | trap => rw [hl] at h; cases h
  | more => rw [hl] at h; cases h

/-- A term that does not evaluate to `true` under `cT S` does not hold. -/
theorem not_holds_of_cT {S : Sig} {A : Env} {t : Tm} (h : denWith (cT S) A t ≠ .ok (.bool true)) :
    ¬ Holds S A t := fun hh => h (holds_cT hh)

end Clever.Kernel.Rec
