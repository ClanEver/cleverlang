/-
Gate 0, part 7: state-passing elaboration of `&mut` capabilities (docs/VISION.md, "Two fragments" and "Ownership without lifetimes").

A function body over `n` `&mut` parameters is a statement (`Stmt`) that reads the current
values of its parameters (`var i` in a logic expression is parameter `i`) and assigns them.

* Imperative semantics (`exec`): the parameters are *addresses* into a mutable heap, updated
  in place, the way the compiled code runs.
* Elaboration (`elabS`): the body becomes an ordinary logic term from the tuple of parameter
  values to the new tuple (`State → State`), built only from `Gate0.Core` terms.

`elab_correct`: when the addresses are distinct (no two `&mut` parameters alias, which the
ownership checker enforces), running the body in place and reading the cells back gives exactly
the meaning of the elaborated logic term. Laws proved about the logic term therefore hold of
the imperative code (`transfer_conserves_exec`).

`aliasing_breaks_elab`: with two parameters at one address the two semantics disagree. So the
no-aliasing rule is what makes state passing sound, which is the design's claim (docs/VISION.md) that the
kernel's affine check, not a separate borrow checker, is the real safety check.
-/
import Gate0.Std

namespace Gate0

inductive Stmt where
  | skip
  /-- parameter `c` := `e` (`e` reads the current parameter values) -/
  | assign (c : Nat) (e : Tm)
  | seq (s t : Stmt)
  | cond (b : Tm) (s t : Stmt)
  deriving Repr

def Stmt.wf (n : Nat) : Stmt → Bool
  | .skip => true
  | .assign c e => decide (c < n) && e.closedAt n
  | .seq s t => s.wf n && t.wf n
  | .cond b s t => b.closedAt n && s.wf n && t.wf n

/-! ## Imperative semantics: in-place update of a heap -/

def update (H : Nat → Val) (a : Nat) (v : Val) : Nat → Val :=
  fun x => if x = a then v else H x

/-- The current values of the parameters, as a logic environment. -/
def readEnv (addr : List Nat) (H : Nat → Val) : Nat → Val := fun i => H (addr.getD i 0)

def exec (F : Fns) (addr : List Nat) : Stmt → (Nat → Val) → (Nat → Val)
  | .skip, H => H
  | .assign c e, H => update H (addr.getD c 0) (den F e (readEnv addr H))
  | .seq s t, H => exec F addr t (exec F addr s H)
  | .cond b s t, H => if (den F b (readEnv addr H)).toBool then exec F addr s H else exec F addr t H

/-! ## Elaboration to state passing -/

/-- The tuple of parameter values: `(v0, (v1, (..., ())))`. -/
def tup : List Val → Val
  | [] => .unit
  | v :: vs => .pair v (tup vs)

def proj : Nat → Tm → Tm
  | 0, t => .fst t
  | i + 1, t => proj i (.snd t)

def upd : Nat → Tm → Tm → Tm
  | 0, t, e => .pair e (.snd t)
  | i + 1, t, e => .pair (.fst t) (upd i (.snd t) e)

/-- Parameter reads become projections of the state tuple `var 0`. -/
def reads : Nat → Tm := fun i => proj i (.var 0)

/-- Elaboration: a statement becomes a logic term with `var 0` = the state tuple, whose
value is the new state tuple. -/
def elabS : Stmt → Tm
  | .skip => .var 0
  | .assign c e => upd c (.var 0) (e.subst reads)
  | .seq s t => (elabS t).subst (scons (elabS s) .var)
  | .cond b s t => .ite (b.subst reads) (elabS s) (elabS t)

def projV : Nat → Val → Val
  | 0, v => v.fst
  | i + 1, v => projV i v.snd

def updV : Nat → Val → Val → Val
  | 0, t, e => .pair e t.snd
  | i + 1, t, e => .pair t.fst (updV i t.snd e)

theorem den_proj (F : Fns) (i : Nat) : ∀ t ρ, den F (proj i t) ρ = projV i (den F t ρ) := by
  induction i with
  | zero => intro t ρ; rfl
  | succ i ih => intro t ρ; simp [proj, projV, ih, den]

theorem den_upd (F : Fns) (i : Nat) :
    ∀ t e ρ, den F (upd i t e) ρ = updV i (den F t ρ) (den F e ρ) := by
  induction i with
  | zero => intro t e ρ; rfl
  | succ i ih => intro t e ρ; simp [upd, updV, ih, den]

theorem projV_tup (vs : List Val) (i : Nat) (h : i < vs.length) :
    projV i (tup vs) = vs.getD i .unit := by
  induction vs generalizing i with
  | nil => simp at h
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [projV, tup, ih i (by simpa using h)]

/-- Updating one cell in place is updating one component of the tuple, *when the addresses
are distinct*. -/
theorem tup_update (H : Nat → Val) (v : Val) :
    ∀ (addr : List Nat) (c : Nat), addr.Nodup → c < addr.length →
      tup (addr.map (update H (addr.getD c 0) v)) = updV c (tup (addr.map H)) v := by
  intro addr
  induction addr with
  | nil => intro c _ h; simp at h
  | cons a as ih =>
    intro c hnd hc
    have ⟨ha, hnd'⟩ := List.nodup_cons.1 hnd
    cases c with
    | zero =>
      simp only [List.getD_cons_zero, List.map_cons, tup, updV, update, ite_true, Val.snd_pair]
      congr 1
      apply congrArg tup
      apply List.map_congr_left
      intro x hx
      have : x ≠ a := fun e => ha (e ▸ hx)
      simp [update, this]
    | succ c =>
      have hc' : c < as.length := by simpa using hc
      have hmem : as.getD c 0 ∈ as := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']
        exact List.getElem_mem hc'
      have hne : a ≠ as.getD c 0 := fun e => ha (e ▸ hmem)
      simp only [List.getD_cons_succ, List.map_cons, tup, updV, Val.fst_pair, Val.snd_pair]
      rw [ih c hnd' hc']
      simp only [update, hne, ite_false]

/-- **State passing is correct without aliasing.** -/
theorem elab_correct (F : Fns) (addr : List Nat) (hnd : addr.Nodup) (s : Stmt)
    (hs : s.wf addr.length = true) :
    ∀ (H : Nat → Val) (ρ : Nat → Val),
      tup (addr.map (exec F addr s H)) = den F (elabS s) (scons (tup (addr.map H)) ρ) := by
  -- a parameter read is a projection of the tuple
  have hread : ∀ (H : Nat → Val) (ρ : Nat → Val) (e : Tm), e.closedAt addr.length = true →
      den F (e.subst reads) (scons (tup (addr.map H)) ρ) = den F e (readEnv addr H) := by
    intro H ρ e he
    rw [den_subst]
    apply den_scope F e addr.length _ _ he
    intro i hi
    simp only [reads, den_proj, den, scons_zero, readEnv]
    rw [projV_tup _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, hi]
  induction s with
  | skip => intro H ρ; rfl
  | assign c e =>
    intro H ρ
    simp only [Stmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [exec, elabS, den_upd, den, scons_zero]
    rw [hread H ρ e hs.2, tup_update H _ addr c hnd hs.1]
  | seq s t ihs iht =>
    intro H ρ
    simp only [Stmt.wf, Bool.and_eq_true] at hs
    simp only [exec, elabS]
    rw [den_subst, iht hs.2 (exec F addr s H) (scons (tup (addr.map H)) ρ), ihs hs.1 H ρ]
    congr 1; funext i; cases i <;> rfl
  | cond b s t ihs iht =>
    intro H ρ
    simp only [Stmt.wf, Bool.and_eq_true] at hs
    simp only [exec, elabS, den]
    rw [hread H ρ b hs.1.1]
    split
    · exact ihs hs.1.2 H ρ
    · exact iht hs.2 H ρ

/-! ## Aliasing breaks it -/

/-- `p := 1; q := 2` over parameters `p`, `q`. -/
def twoWrites : Stmt := .seq (.assign 0 (.lit 1)) (.assign 1 (.lit 2))

def H0 : Nat → Val := fun _ => .nat 0

/-- Passed the *same* cell for `p` and `q`, the in-place code leaves `p = 2`... -/
theorem aliased_exec : (exec (fun _ _ _ => .unit) [7, 7] twoWrites H0) 7 = .nat 2 := by decide

/-- ...while the state-passing meaning says `p = 1`. -/
theorem aliased_elab :
    projV 0 (den (fun _ _ _ => .unit) (elabS twoWrites) (scons (tup ([7, 7].map H0)) junk)) =
      .nat 1 := by decide

theorem aliasing_breaks_elab :
    tup ([7, 7].map (exec (fun _ _ _ => .unit) [7, 7] twoWrites H0)) ≠
      den (fun _ _ _ => .unit) (elabS twoWrites) (scons (tup ([7, 7].map H0)) junk) := by
  decide

/-! ## A law about effectful-looking code: transfer conserves the total -/

/-- `transfer(from: &mut, to: &mut, amount: &)`: if `amount ≤ from`, move it. -/
def transfer : Stmt :=
  .cond (.isZero (.sub (.var 2) (.var 0)))
    (.seq (.assign 0 (.sub (.var 0) (.var 2))) (.assign 1 (.add (.var 1) (.var 2))))
    .skip

/-- The law, about the elaborated logic term (a pure `State → State` function). -/
theorem transfer_conserves (F : Fns) (x y a : Nat) (ρ : Nat → Val) :
    let s' := den F (elabS transfer) (scons (tup [.nat x, .nat y, .nat a]) ρ)
    (projV 0 s').toNat + (projV 1 s').toNat = x + y := by
  simp only [transfer, elabS, den, den_subst, den_upd, den_proj, den_isZero, toNat_den_sub,
    reads, scons_zero, tup, projV, Val.fst_pair, Val.snd_pair, updV]
  simp only [Val.toNat_nat, Val.toBool_bool, beq_iff_eq]
  split
  · rename_i h
    simp only [Val.fst_pair, Val.snd_pair, toNat_den_sub, toNat_den_add, den, projV,
      Val.toNat_nat]
    omega
  · simp

/-- ...and therefore about the in-place imperative code, through `elab_correct`. -/
theorem transfer_conserves_exec (F : Fns) (fromA toA amtA : Nat)
    (hnd : [fromA, toA, amtA].Nodup) (H : Nat → Val) (x y a : Nat)
    (hx : H fromA = .nat x) (hy : H toA = .nat y) (ha : H amtA = .nat a) :
    let H' := exec F [fromA, toA, amtA] transfer H
    (H' fromA).toNat + (H' toA).toNat = x + y := by
  intro H'
  have e := elab_correct F [fromA, toA, amtA] hnd transfer (by decide : transfer.wf 3 = true) H junk
  have c := transfer_conserves F x y a junk
  simp only [List.map_cons, List.map_nil, hx, hy, ha] at e
  rw [← e] at c
  simpa [tup, projV] using c

end Gate0
