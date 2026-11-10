import Clever.Flow.Linear.Cert

/-!
# Clever.Flow.Linear.CertProofs — the certificate checker is sound (SPEC-v2 §1.6)

`check_sound`: if `check H c` accepts, no integer assignment `ν` satisfies every fact of
`H`. Core Lean only (no Mathlib), no `sorry`; `proofs/check.sh` audits the axioms.
-/

namespace Clever.Flow.Linear

theorem evalRow_addRow (ν : Atom → Int) :
    ∀ (k : Nat) (xs ys : List Int), evalRow ν k (addRow xs ys) = evalRow ν k xs + evalRow ν k ys
  | _, [], ys => by simp [addRow, evalRow]
  | _, _ :: _, [] => by simp [addRow, evalRow]
  | k, x :: xs, y :: ys => by
    simp only [addRow, evalRow, evalRow_addRow ν (k + 1) xs ys, Int.add_mul]
    omega

theorem evalRow_scaleRow (ν : Atom → Int) (a : Int) :
    ∀ (k : Nat) (cs : List Int), evalRow ν k (scaleRow a cs) = a * evalRow ν k cs
  | _, [] => by simp [scaleRow, evalRow]
  | k, c :: cs => by
    have ih := evalRow_scaleRow ν a (k + 1) cs
    simp only [scaleRow, List.map_cons, evalRow] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_assoc]

theorem evalRow_zero (ν : Atom → Int) :
    ∀ (k : Nat) (cs : List Int), cs.all (· == 0) = true → evalRow ν k cs = 0
  | _, [], _ => rfl
  | k, c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [evalRow, h.1, evalRow_zero ν (k + 1) cs h.2]

theorem evalRow_divide (ν : Atom → Int) (g : Int) :
    ∀ (k : Nat) (cs : List Int), cs.all (fun c => c % g == 0) = true →
      evalRow ν k (cs.map (· / g)) * g = evalRow ν k cs
  | _, [], _ => by simp [evalRow]
  | k, c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := evalRow_divide ν g (k + 1) cs h.2
    have hc : c / g * g = c := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h.1)
    simp only [List.map_cons, evalRow, Int.add_mul, ih]
    rw [Int.mul_assoc, Int.mul_comm (ν k) g, ← Int.mul_assoc, hc]

theorem comb_holds (ν : Atom → Int) {a b : Int} {f g : Fact} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : f.holds ν) (hg : g.holds ν) : (Fact.comb a f b g).holds ν := by
  unfold Fact.holds Fact.comb at *
  simp only [evalRow_addRow, evalRow_scaleRow]
  have h1 := Int.mul_le_mul_of_nonneg_left hf ha
  have h2 := Int.mul_le_mul_of_nonneg_left hg hb
  omega

theorem divide_holds (ν : Atom → Int) {g : Int} {f : Fact} (hg : 0 < g)
    (hd : f.coeffs.all (fun c => c % g == 0) = true) (hf : f.holds ν) :
    (f.divide g).holds ν := by
  unfold Fact.holds Fact.divide at *
  simp only
  have e := evalRow_divide ν g 0 f.coeffs hd
  exact (Int.le_ediv_iff_mul_le hg).2 (by rw [e]; exact hf)

/-- Every row a valid step produces holds whenever the hypotheses and the earlier rows do. -/
theorem apply_holds (ν : Atom → Int) (H rows : List Fact) (st : Step) (r : Fact)
    (hH : ∀ h ∈ H, h.holds ν) (hr : ∀ x ∈ rows, x.holds ν)
    (e : st.apply H rows = some r) : r.holds ν := by
  cases st with
  | hyp k =>
    simp only [Step.apply] at e
    exact hH r (List.mem_of_getElem? e)
  | comb a s b t =>
    simp only [Step.apply] at e
    split at e
    · rename_i hab
      split at e
      · rename_i f g hs ht
        cases e
        exact comb_holds ν hab.1 hab.2 (hr f (List.mem_of_getElem? hs))
          (hr g (List.mem_of_getElem? ht))
      · cases e
    · cases e
  | tighten s g =>
    simp only [Step.apply] at e
    split at e
    · rename_i f hs
      split at e
      · rename_i hc
        cases e
        exact divide_holds ν hc.1 hc.2 (hr f (List.mem_of_getElem? hs))
      · cases e
    · cases e

theorem run_holds (ν : Atom → Int) (H : List Fact) (hH : ∀ h ∈ H, h.holds ν) :
    ∀ (rows : List Fact) (c : Cert) (out : List Fact),
      (∀ x ∈ rows, x.holds ν) → run H rows c = some out → ∀ x ∈ out, x.holds ν
  | rows, [], out, hr, e => by
    simp only [run, Option.some.injEq] at e
    subst e; exact hr
  | rows, st :: sts, out, hr, e => by
    simp only [run] at e
    split at e
    · rename_i r hst
      have hr' : ∀ x ∈ rows ++ [r], x.holds ν := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact apply_holds ν H rows st x hH hr hst
      exact run_holds ν H hH (rows ++ [r]) sts out hr' e
    · cases e

theorem check_sound (H : List Fact) (c : Cert) (ν : Atom → Int) :
    check H c = true → ¬ (∀ h ∈ H, h.holds ν) := by
  intro hc hH
  unfold check at hc
  split at hc
  · rename_i rows hrun
    split at hc
    · rename_i r hlast
      have hrow := run_holds ν H hH [] c rows (by simp) hrun r (List.mem_of_getLast? hlast)
      unfold Fact.isContradiction at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      unfold Fact.holds at hrow
      rw [evalRow_zero ν 0 r.coeffs hc.1] at hrow
      omega
    · cases hc
  · cases hc

end Clever.Flow.Linear
