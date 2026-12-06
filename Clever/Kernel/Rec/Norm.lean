import Clever.Kernel.Rec.Sem

/-!
# Clever.Kernel.Rec.Norm — a simplifier that changes no meaning

`Tm.norm` folds operations on literals, projections of pairs, constructor tests and payloads
of constructor applications, `x == x` on value terms and `if` on a literal condition. Every
step is **exact**: the simplified term has the same answer (value, trap or `.more`) under
every assignment and whatever calls answer (`norm_exact`), with no typing assumption. The
kernel's `norm` rule compares the normal forms of two claims.
-/

namespace Clever.Kernel.Rec

/-- A term that evaluates to a value under every assignment: variables, literals, and pairs
and constructor applications of such. -/
def Tm.isVal : Tm → Bool
  | .var _ | .lit _ => true
  | .op2 .pair a b => a.isVal && b.isVal
  | .op1 (.tag _ _) a => a.isVal
  | _ => false

theorem isVal_ok (c : Nat → Val → Res) (A : Env) :
    ∀ t : Tm, t.isVal = true → ∃ v, denWith c A t = .ok v := by
  intro t
  induction t with
  | var i => intro _; exact ⟨_, rfl⟩
  | lit v => intro _; exact ⟨_, rfl⟩
  | trap T => intro h; simp [Tm.isVal] at h
  | op1 o a ih =>
    intro h
    cases o <;> simp [Tm.isVal] at h
    rename_i d k
    obtain ⟨v, hv⟩ := ih h
    exact ⟨.tag d k v, by simp [denWith, hv, Res.bind, Op1.eval, Res.ofOption]⟩
  | op2 o a b iha ihb =>
    intro h
    cases o <;> simp [Tm.isVal] at h
    obtain ⟨x, hx⟩ := iha h.1
    obtain ⟨y, hy⟩ := ihb h.2
    exact ⟨.pair x y, by simp [denWith, hx, hy, Res.bind, Op2.eval, Res.ofOption]⟩
  | ite cnd a b _ _ _ => intro h; simp [Tm.isVal] at h
  | call f a _ => intro h; simp [Tm.isVal] at h

def norm1Op1Base (o : Op1) (a : Tm) : Tm :=
  match a with
  | .trap T =>
    match o with
    | .bnot | .isTag _ => .trap .bool
    | .not => .trap T
    | .cast v => .trap (.bv v)
    | .extract _ len => .trap (.bv len)
    | _ => .op1 o a
  | .lit v =>
    match o.eval v with
    | some r => .lit r
    | none => .op1 o a
  | .op2 .pair x y =>
    match o with
    | .fst => if y.isVal then x else .op1 o a
    | .snd => if x.isVal then y else .op1 o a
    | _ => .op1 o a
  | .op1 (.tag _ j) x =>
    match o with
    | .isTag k => if x.isVal then .lit (.bool (j == k)) else .op1 o a
    | .untag k => if j = k then x else .op1 o a
    | _ => .op1 o a
  | _ => .op1 o a

/-- A strict operation of one operand moves into the branches of an `if` (so that a test of
the constructor an `if` returns is decided in each branch). -/
def norm1Op1 (o : Op1) : Tm → Tm
  | .ite c x y => .ite c (norm1Op1 o x) (norm1Op1 o y)
  | a => norm1Op1Base o a

def norm1Op2Base (o : Op2) (a b : Tm) : Tm :=
  match a, b with
  | .trap T, _ =>
    match o with
    | .eq | .cmp _ => .trap .bool
    | .bin _ => .trap T
    | _ => .op2 o a b
  | .lit x, .lit y =>
    match o.eval x y with
    | some r => .lit r
    | none => .op2 o a b
  | .op1 (.tag d j) x, .op1 (.tag d' k) y =>
    match o with
    | .eq =>
      if x.isVal && y.isVal then
        if d == d' && j == k then
          if x == y then .lit (.bool true) else .op2 .eq x y
        else .lit (.bool false)
      else .op2 o a b
    | _ => .op2 o a b
  | _, _ => if o = .eq ∧ a = b ∧ a.isVal = true then .lit (.bool true) else .op2 o a b

/-- Push equality against a small value term into a left-hand `if` (e.g. `(if c then Some(i)
else None) == None`), deciding constructor comparisons per branch without unfolding callees.
Because `norm1Op2Base` collapses `trap == b` to `trap`, checked-arithmetic assertions
`(if c then x else trap) == b` normalize to `if c then (x == b) else trap`, which `toWord`
still translates as `.assert`. -/
def norm1Op2 (o : Op2) (a b : Tm) : Tm :=
  match a with
  | .ite c x y =>
    if o == .eq && b.isVal && b.size ≤ 8 then
      .ite c (norm1Op2 o x b) (norm1Op2 o y b)
    else norm1Op2Base o (.ite c x y) b
  | _ => norm1Op2Base o a b

def norm1Ite (c a b : Tm) : Tm :=
  match c with
  | .lit (.bool true) => a
  | .lit (.bool false) => b
  | _ => .ite c a b

/-- The simplifier: children first, then the head. -/
def Tm.norm : Tm → Tm
  | .op1 o a => norm1Op1 o a.norm
  | .op2 o a b => norm1Op2 o a.norm b.norm
  | .ite c a b => norm1Ite c.norm a.norm b.norm
  | .call f a => .call f a.norm
  | t => t

theorem norm1Op1Base_exact (c : Nat → Val → Res) (A : Env) (o : Op1) (a : Tm) :
    denWith c A (norm1Op1Base o a) = denWith c A (.op1 o a) := by
  unfold norm1Op1Base
  split
  · split <;> simp [denWith, Res.bind]
  · rename_i v
    split
    · rename_i r hr; simp [denWith, Res.bind, hr, Res.ofOption]
    · rfl
  · rename_i x y
    split
    · split
      · rename_i hy
        obtain ⟨w, hw⟩ := isVal_ok c A y hy
        simp only [denWith, hw]
        cases denWith c A x <;> simp [Res.bind, Op2.eval, Op1.eval, Res.ofOption]
      · rfl
    · split
      · rename_i hx
        obtain ⟨w, hw⟩ := isVal_ok c A x hx
        simp [denWith, hw, Res.bind, Op2.eval, Op1.eval, Res.ofOption]
        cases denWith c A y <;> simp
      · rfl
    · rfl
  · rename_i d j x
    split
    · rename_i k
      split
      · rename_i hx
        obtain ⟨w, hw⟩ := isVal_ok c A x hx
        simp [denWith, hw, Res.bind, Op1.eval, Res.ofOption]
      · rfl
    · rename_i k
      split
      · rename_i hjk
        subst hjk
        simp only [denWith]
        cases denWith c A x <;> simp [Res.bind, Op1.eval, Res.ofOption]
      · rfl
    · rfl
  · rfl

theorem op1_ite (c : Nat → Val → Res) (A : Env) (o : Op1) (cnd x y : Tm) :
    denWith c A (.ite cnd (.op1 o x) (.op1 o y)) = denWith c A (.op1 o (.ite cnd x y)) := by
  simp only [denWith]
  cases denWith c A cnd with
  | ok v =>
    cases v with
    | bool b => cases b <;> simp [Res.bind, Res.sel]
    | _ => simp [Res.bind, Res.sel]
  | trap => simp [Res.bind]
  | more => simp [Res.bind]

theorem norm1Op1_exact (c : Nat → Val → Res) (A : Env) (o : Op1) (a : Tm) :
    denWith c A (norm1Op1 o a) = denWith c A (.op1 o a) := by
  induction a with
  | ite cnd x y _ ihx ihy =>
    simp only [norm1Op1]
    rw [← op1_ite]
    simp only [denWith, ihx, ihy]
  | _ => simp only [norm1Op1]; exact norm1Op1Base_exact c A o _

theorem op2_ite (c : Nat → Val → Res) (A : Env) (o : Op2) (cnd x y b : Tm) :
    denWith c A (.ite cnd (.op2 o x b) (.op2 o y b)) = denWith c A (.op2 o (.ite cnd x y) b) := by
  simp only [denWith]
  cases denWith c A cnd with
  | ok v =>
    cases v with
    | bool bb => cases bb <;> simp [Res.bind, Res.sel]
    | _ => simp [Res.bind, Res.sel]
  | trap => simp [Res.bind]
  | more => simp [Res.bind]

theorem norm1Op2Base_exact (c : Nat → Val → Res) (A : Env) (o : Op2) (a b : Tm) :
    denWith c A (norm1Op2Base o a b) = denWith c A (.op2 o a b) := by
  unfold norm1Op2Base
  split
  · split <;> simp [denWith, Res.bind]
  · rename_i x y
    split
    · rename_i r hr; simp [denWith, Res.bind, hr, Res.ofOption]
    · rfl
  · rename_i d j x d' k y
    split
    · split
      · rename_i hvals
        simp only [Bool.and_eq_true] at hvals
        obtain ⟨vx, hvx⟩ := isVal_ok c A x hvals.1
        obtain ⟨vy, hvy⟩ := isVal_ok c A y hvals.2
        split
        · rename_i hdj
          simp only [Bool.and_eq_true, beq_iff_eq] at hdj
          obtain ⟨rfl, rfl⟩ := hdj
          split
          · rename_i hxy
            simp only [beq_iff_eq] at hxy; subst hxy
            rw [hvx] at hvy; cases hvy
            simp [denWith, hvx, Res.bind, Op1.eval, Op2.eval, Res.ofOption]
          · have htagEq : (Val.tag d j vx == Val.tag d j vy) = (vx == vy) := by
              cases h : (vx == vy) with
              | true => simp_all [beq_iff_eq]
              | false =>
                cases h2 : (Val.tag d j vx == Val.tag d j vy) with
                | false => rfl
                | true =>
                  simp only [beq_iff_eq, Val.tag.injEq] at h2
                  simp [h2.2.2] at h
            simp [denWith, hvx, hvy, Res.bind, Op1.eval, Op2.eval, Res.ofOption, htagEq]
        · rename_i hne
          have htagNe : (Val.tag d j vx == Val.tag d' k vy) = false := by
            cases h : (Val.tag d j vx == Val.tag d' k vy) with
            | false => rfl
            | true =>
              simp only [beq_iff_eq, Val.tag.injEq] at h
              exact absurd (by simp [h.1, h.2.1]) hne
          simp [denWith, hvx, hvy, Res.bind, Op1.eval, Op2.eval, Res.ofOption, htagNe]
      · rfl
    · rfl
  · split
    · rename_i h
      obtain ⟨ho, hab, hv⟩ := h
      subst ho; subst hab
      obtain ⟨w, hw⟩ := isVal_ok c A a hv
      simp [denWith, hw, Res.bind, Op2.eval, Res.ofOption]
    · rfl

theorem norm1Op2_exact (c : Nat → Val → Res) (A : Env) (o : Op2) (a b : Tm) :
    denWith c A (norm1Op2 o a b) = denWith c A (.op2 o a b) := by
  induction a with
  | ite cnd x y _ ihx ihy =>
    simp only [norm1Op2]
    split
    · rw [← op2_ite]
      simp only [denWith, ihx, ihy]
    · exact norm1Op2Base_exact c A o _ b
  | _ => simp only [norm1Op2]; exact norm1Op2Base_exact c A o _ b

theorem norm1Ite_exact (c : Nat → Val → Res) (A : Env) (cnd a b : Tm) :
    denWith c A (norm1Ite cnd a b) = denWith c A (.ite cnd a b) := by
  unfold norm1Ite
  split <;> simp [denWith, Res.bind, Res.sel]

theorem norm_exact (c : Nat → Val → Res) (A : Env) : ∀ t : Tm, denWith c A t.norm = denWith c A t := by
  intro t
  induction t with
  | var i => rfl
  | lit v => rfl
  | trap T => rfl
  | op1 o a ih => simp only [Tm.norm, norm1Op1_exact, denWith, ih]
  | op2 o a b iha ihb => simp only [Tm.norm, norm1Op2_exact, denWith, iha, ihb]
  | ite cnd a b ihc iha ihb => simp only [Tm.norm, norm1Ite_exact, denWith, ihc, iha, ihb]
  | call f a ih => simp only [Tm.norm, denWith, ih]

end Clever.Kernel.Rec
