/-
Gate 0, part 8: the agreement obligation in the form a *syntactic* kernel needs.

`Gate0.Accel` states agreement semantically (the fast function computes the body's meaning).
BendTT's kernel (bendtt.lean) has no set model: conversion is joinability under parallel
reduction, and the checker's evaluator is sound because each of its steps is a reduction
(`wnf_pars`). In such a kernel an accelerated step `nat.add 2 3 ↦ 5` is admissible exactly
when the definition *reduces* to the accelerated result. This file shows that this
reduction-agreement is provable, for all inputs, for the unary definition of `nat.add` on
literals, by induction on the literal: no change to any consistency argument is involved.

The literal `lit n` behaves as `succ^n 0` for reduction (`iotaLit*`, `succLit`), as
`Nat.lit` does in Lean 4's kernel; `erase` makes the abbreviation explicit.

Results: `Step` is sound for the semantics (`step_sound`); `natAdd_reduces`:
`nat.add (lit a) (lit b) ⟶* lit (a + b)` in `stdBook`.
-/
import Gate0.Examples

namespace Gate0

/-- One reduction step (the rules needed here, plus congruence where they are used). -/
inductive Step (bk : Book) : Tm → Tm → Prop
  | delta {k d a b} : bk.find k = some d → Step bk (.call k a b) (d.body.subst (args2 a b))
  | iotaLit0 {z s} : Step bk (.natRec (.lit 0) z s) z
  | iotaLitS {n z s} :
      Step bk (.natRec (.lit (n + 1)) z s) (s.subst (scons (.natRec (.lit n) z s) (scons (.lit n) .var)))
  | succLit {n} : Step bk (.succ (.lit n)) (.lit (n + 1))
  | succ {t u} : Step bk t u → Step bk (.succ t) (.succ u)
  | natRecN {n n' z s} : Step bk n n' → Step bk (.natRec n z s) (.natRec n' z s)

inductive Steps (bk : Book) : Tm → Tm → Prop
  | refl {t} : Steps bk t t
  | step {t u v} : Step bk t u → Steps bk u v → Steps bk t v

theorem Steps.trans {bk : Book} {t u v : Tm} (h1 : Steps bk t u) (h2 : Steps bk u v) :
    Steps bk t v := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem Steps.succ {bk : Book} {t u : Tm} (h : Steps bk t u) : Steps bk (.succ t) (.succ u) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.succ s) ih

theorem Steps.natRecN {bk : Book} {n n' z s : Tm} (h : Steps bk n n') :
    Steps bk (.natRec n z s) (.natRec n' z s) := by
  induction h with
  | refl => exact .refl
  | step st _ ih => exact .step (.natRecN st) ih

/-- Reduction preserves meaning. -/
theorem step_sound (bk : Book) (hbk : bk.wf = true) {t u : Tm} (h : Step bk t u) :
    ∀ ρ, den (Book.fns bk) t ρ = den (Book.fns bk) u ρ := by
  induction h with
  | delta hf =>
    intro ρ; simp only [den, den_subst, den_args2]; exact fns_find bk hbk _ _ hf _ _
  | iotaLit0 => intro ρ; rfl
  | iotaLitS =>
    intro ρ
    simp only [den, den_subst, Val.toNat_nat, natIter_succ]
    congr 1; funext i; rcases i with _ | _ | i <;> rfl
  | succLit => intro ρ; rfl
  | succ _ ih => intro ρ; simp only [den, ih]
  | natRecN _ ih => intro ρ; simp only [den, ih]

theorem steps_sound (bk : Book) (hbk : bk.wf = true) {t u : Tm} (h : Steps bk t u) :
    ∀ ρ, den (Book.fns bk) t ρ = den (Book.fns bk) u ρ := by
  induction h with
  | refl => intro ρ; rfl
  | step s _ ih => intro ρ; rw [step_sound bk hbk s ρ, ih ρ]

/-- `natRec (lit a) z (succ (var 0))` reduces to `z + a` on literals. -/
theorem addLoop_reduces (bk : Book) (b : Nat) :
    ∀ a, Steps bk (.natRec (.lit a) (.lit b) (.succ (.var 0))) (.lit (b + a))
  | 0 => .step .iotaLit0 .refl
  | a + 1 => by
    refine .step .iotaLitS ?_
    show Steps bk (.succ (.natRec (.lit a) (.lit b) (.succ (.var 0)))) (.lit (b + (a + 1)))
    exact (addLoop_reduces bk b a).succ.trans (.step .succLit .refl)

theorem natAdd_unfold :
    natAddBody.subst (args2 (.lit a) (.lit b)) =
      .natRec (.natRec (.lit a) (.lit b) (.succ (.var 0))) (.lit 0) (.succ (.var 0)) := rfl

/-- **Reduction agreement for `nat.add`**: the definition reduces to the accelerated result,
for every pair of literals. -/
theorem natAdd_reduces (a b : Nat) :
    Steps stdBook (.call "nat.add" (.lit a) (.lit b)) (.lit (a + b)) := by
  refine .step (.delta (d := ⟨"nat.add", (.nat, .nat, .nat), natAddBody⟩) (by decide)) ?_
  rw [natAdd_unfold]
  refine (Steps.natRecN (addLoop_reduces stdBook b a)).trans ?_
  have := addLoop_reduces stdBook 0 (b + a)
  rw [Nat.zero_add] at this
  rw [Nat.add_comm a b]
  exact this

/-- Literals as the unary terms they abbreviate. -/
def erase : Nat → Tm
  | 0 => .lit 0
  | n + 1 => .succ (erase n)

theorem erase_reduces (bk : Book) : ∀ n, Steps bk (erase n) (.lit n)
  | 0 => .refl
  | n + 1 => (erase_reduces bk n).succ.trans (.step .succLit .refl)

end Gate0
