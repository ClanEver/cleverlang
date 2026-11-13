import Clever.Kernel.Rec.Sem

/-!
# Clever.Kernel.Rec.Typing — the type checker of terms and what it guarantees

`wt S Γ t = some T` is a syntactic check. It guarantees two things, proved here:

* **preservation** (`den_pres`): in a checked signature (`Sig.ok`: every function body has the
  declared result type), if a well-typed term evaluates to a value, the value has the term's
  type;
* **totality of simple terms** (`simple_total`): a well-typed term without calls, traps and
  `untag` evaluates, with any fuel, under every well-typed assignment.

Neither says that a function terminates or does not trap: that is proved law by law.
-/

namespace Clever.Kernel.Rec

/-- The type a value claims to have. -/
def Val.ty : Val → Ty
  | .bool _ => .bool
  | .bv w _ => .bv w
  | .unit => .unit
  | .pair a b => .pair a.ty b.ty
  | .tag d _ _ => .data d

/-- Is `v` a value of type `T`? (decides `HasTy`) -/
def Val.check (S : Sig) : Val → Ty → Bool
  | .bool _, .bool => true
  | .bv w _, .bv w' => w == w'
  | .unit, .unit => true
  | .pair a b, .pair A B => a.check S A && b.check S B
  | .tag d k v, .data d' =>
    d == d' &&
      (match S.datas[d]? with
       | some cs =>
         (match cs[k]? with
          | some T => v.check S T
          | none => false)
       | none => false)
  | _, _ => false

theorem Val.check_sound (S : Sig) : ∀ (v : Val) (T : Ty), v.check S T = true → HasTy S v T := by
  intro v
  induction v with
  | bool b => intro T h; cases T <;> simp [Val.check] at h; exact .bool b
  | bv w x =>
    intro T h
    cases T <;> simp [Val.check] at h
    subst h; exact .bv w x
  | unit => intro T h; cases T <;> simp [Val.check] at h; exact .unit
  | pair a b iha ihb =>
    intro T h
    cases T <;> simp [Val.check] at h
    exact .pair (iha _ h.1) (ihb _ h.2)
  | tag d k v ih =>
    intro T h
    cases T <;> simp [Val.check] at h
    obtain ⟨hd, h⟩ := h
    subst hd
    split at h
    · rename_i cs hcs
      split at h
      · rename_i U hU
        exact .tag hcs hU (ih _ h)
      · cases h
    · cases h

def Op1.ty (S : Sig) : Op1 → Ty → Option Ty
  | .not, .bv w => some (.bv w)
  | .bnot, .bool => some .bool
  | .cast v, .bv _ => some (.bv v)
  | .extract _ len, .bv _ => some (.bv len)
  | .fst, .pair a _ => some a
  | .snd, .pair _ b => some b
  | .tag d k, T =>
    match S.datas[d]? with
    | some cs => if cs[k]? = some T then some (.data d) else none
    | none => none
  | .isTag _, .data _ => some .bool
  | .untag k, .data d =>
    match S.datas[d]? with
    | some cs => cs[k]?
    | none => none
  | _, _ => none

def Op2.ty : Op2 → Ty → Ty → Option Ty
  | .bin _, .bv w, .bv w' => if w' = w then some (.bv w) else none
  | .cmp _, .bv w, .bv w' => if w' = w then some .bool else none
  | .eq, a, b => if a = b then some .bool else none
  | .pair, a, b => some (.pair a b)
  | _, _, _ => none

/-- The type of a term in a context, when it is well typed. -/
def wt (S : Sig) (Γ : List Ty) : Tm → Option Ty
  | .var i => Γ[i]?
  | .lit v => if v.check S v.ty then some v.ty else none
  | .trap T => some T
  | .op1 o a => (wt S Γ a).bind (o.ty S)
  | .op2 o a b => (wt S Γ a).bind fun A => (wt S Γ b).bind fun B => o.ty A B
  | .ite c a b =>
    match wt S Γ c, wt S Γ a, wt S Γ b with
    | some .bool, some A, some B => if A = B then some A else none
    | _, _, _ => none
  | .call f a =>
    match S.fns[f]?, wt S Γ a with
    | some fn, some A => if A = fn.arg then some fn.ret else none
    | _, _ => none

/-- Every function body has its declared result type, over its argument alone. -/
def Sig.ok (S : Sig) : Bool := S.fns.all fun fn => wt S [fn.arg] fn.body == some fn.ret

theorem Sig.ok_fn {S : Sig} (h : S.ok = true) {f : Nat} {fn : Fn} (hf : S.fns[f]? = some fn) :
    wt S [fn.arg] fn.body = some fn.ret := by
  have := List.all_eq_true.mp h fn (List.mem_of_getElem? hf)
  simpa using this

/-! ## Operations preserve types -/

theorem Op1.pres (S : Sig) {o : Op1} {T U : Ty} {x v : Val} (ht : o.ty S T = some U)
    (hx : HasTy S x T) (he : o.eval x = some v) : HasTy S v U := by
  cases o <;> cases hx <;> simp [Op1.ty, Op1.eval] at ht he
  case not.bv => subst ht; subst he; exact .bv _ _
  case bnot.bool => subst ht; subst he; exact .bool _
  case cast.bv => subst ht; subst he; exact .bv _ _
  case extract.bv => subst ht; subst he; exact .bv _ _
  case fst.pair ha hb => subst ht; subst he; exact ha
  case snd.pair ha hb => subst ht; subst he; exact hb
  case isTag.tag => subst ht; subst he; exact .bool _
  case untag.tag cs T' hcs hk hv =>
    rw [hcs] at ht
    simp at ht
    obtain ⟨hjk, he⟩ := he
    subst hjk; subst he
    rw [hk] at ht
    cases ht
    exact hv
  all_goals
    split at ht
    · rename_i cs hcs
      split at ht
      · rename_i hk
        cases ht; subst he
        first
          | exact .tag hcs hk (.bool _)
          | exact .tag hcs hk (.bv _ _)
          | exact .tag hcs hk .unit
          | exact .tag hcs hk (.pair (by assumption) (by assumption))
          | exact .tag hcs hk (.tag (by assumption) (by assumption) (by assumption))
      · cases ht
    · cases ht

theorem Op2.pres (S : Sig) {o : Op2} {T T' U : Ty} {x y v : Val} (ht : o.ty T T' = some U)
    (hx : HasTy S x T) (hy : HasTy S y T') (he : o.eval x y = some v) : HasTy S v U := by
  cases o with
  | bin op =>
    cases hx <;> cases hy <;> simp [Op2.ty, Op2.eval] at ht he
    obtain ⟨hw, ht⟩ := ht
    subst hw; subst ht
    simp at he; subst he; exact .bv _ _
  | cmp op =>
    cases hx <;> cases hy <;> simp [Op2.ty, Op2.eval] at ht he
    obtain ⟨hw, ht⟩ := ht
    subst hw; subst ht
    simp at he; subst he; exact .bool _
  | eq =>
    simp [Op2.ty, Op2.eval] at ht he
    obtain ⟨_, ht⟩ := ht
    subst ht; subst he; exact .bool _
  | pair =>
    simp [Op2.ty, Op2.eval] at ht he
    subst ht; subst he; exact .pair hx hy

/-- Operations other than `untag` are total on values of their operand type. -/
def Op1.safe : Op1 → Bool
  | .untag _ => false
  | _ => true

theorem Op1.total (S : Sig) {o : Op1} {T U : Ty} {x : Val} (ht : o.ty S T = some U)
    (hx : HasTy S x T) (hs : o.safe = true) : ∃ v, o.eval x = some v := by
  cases o <;> cases hx <;> simp [Op1.ty, Op1.eval, Op1.safe] at ht hs ⊢

theorem Op2.total (S : Sig) {o : Op2} {T T' U : Ty} {x y : Val} (ht : o.ty T T' = some U)
    (hx : HasTy S x T) (hy : HasTy S y T') : ∃ v, o.eval x y = some v := by
  cases o with
  | bin op =>
    cases hx <;> cases hy <;> simp [Op2.ty, Op2.eval] at ht ⊢
    exact ⟨_, ht.1, rfl⟩
  | cmp op =>
    cases hx <;> cases hy <;> simp [Op2.ty, Op2.eval] at ht ⊢
    exact ⟨_, ht.1, rfl⟩
  | eq => simp [Op2.eval]
  | pair => simp [Op2.eval]

/-! ## Preservation -/

/-- What calls answer has the declared result type. -/
def CalleeTyped (S : Sig) (c : Nat → Val → Res) : Prop :=
  ∀ f fn x v, S.fns[f]? = some fn → HasTy S x fn.arg → c f x = .ok v → HasTy S v fn.ret

theorem denWith_pres (S : Sig) {c : Nat → Val → Res} (hc : CalleeTyped S c) {A : Env}
    {Γ : List Ty} (hA : Typed S A Γ) :
    ∀ (t : Tm) (T : Ty) (v : Val), wt S Γ t = some T → denWith c A t = .ok v → HasTy S v T := by
  intro t
  induction t with
  | var i =>
    intro T v ht hv
    simp only [denWith] at hv; cases hv
    exact hA i T ht
  | lit x =>
    intro T v ht hv
    simp only [denWith] at hv; cases hv
    simp only [wt] at ht
    split at ht
    · cases ht; exact Val.check_sound S _ _ (by assumption)
    · cases ht
  | trap U => intro T v _ hv; simp [denWith] at hv
  | op1 o a ih =>
    intro T v ht hv
    simp only [wt] at ht
    cases hwa : wt S Γ a with
    | none => rw [hwa] at ht; cases ht
    | some U =>
      rw [hwa] at ht
      simp only [Option.bind_some] at ht
      simp only [denWith] at hv
      rcases Res.bind_inv hv (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
      · cases he : o.eval x with
        | none => rw [he] at hf; cases hf
        | some r =>
          rw [he] at hf; cases hf
          exact Op1.pres S ht (ih _ _ hwa hx) he
      · cases h
  | op2 o a b iha ihb =>
    intro T v ht hv
    simp only [wt] at ht
    cases hwa : wt S Γ a with
    | none => rw [hwa] at ht; cases ht
    | some U =>
      cases hwb : wt S Γ b with
      | none => rw [hwa, hwb] at ht; cases ht
      | some U' =>
        rw [hwa, hwb] at ht
        simp only [Option.bind_some] at ht
        simp only [denWith] at hv
        rcases Res.bind_inv hv (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
        · rcases Res.bind_inv hf (by simp) with ⟨y, hy, hg⟩ | ⟨_, h⟩
          · cases he : o.eval x y with
            | none => rw [he] at hg; cases hg
            | some r =>
              rw [he] at hg; cases hg
              exact Op2.pres S ht (iha _ _ hwa hx) (ihb _ _ hwb hy) he
          · cases h
        · cases h
  | ite cnd a b ihc iha ihb =>
    intro T v ht hv
    simp only [wt] at ht
    split at ht
    · rename_i U U' hwc hwa hwb
      split at ht
      · rename_i hUU
        cases ht; subst hUU
        simp only [denWith] at hv
        rcases Res.bind_inv hv (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
        · cases x with
          | bool bb =>
            cases bb with
            | true => exact iha _ _ hwa hf
            | false => exact ihb _ _ hwb hf
          | _ => cases hf
        · cases h
      · cases ht
    · cases ht
  | call f a ih =>
    intro T v ht hv
    simp only [wt] at ht
    split at ht
    · rename_i fn U hfn hwa
      split at ht
      · rename_i hU
        cases ht; subst hU
        simp only [denWith] at hv
        rcases Res.bind_inv hv (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
        · exact hc f fn x v hfn (ih _ _ hwa hx) hf
        · cases h
      · cases ht
    · cases ht

theorem typed_arg (S : Sig) {x : Val} {T : Ty} (hx : HasTy S x T) : Typed S (fun _ => x) [T] := by
  intro i U h
  cases i with
  | zero => simp at h; subst h; exact hx
  | succ i => simp at h

theorem run_typed (S : Sig) (hS : S.ok = true) : ∀ n, CalleeTyped S (run S n) := by
  intro n
  induction n with
  | zero => intro f fn x v _ _ h; simp [run] at h
  | succ n ih =>
    intro f fn x v hfn hx h
    simp only [run, hfn] at h
    exact denWith_pres S ih (typed_arg S hx) _ _ _ (Sig.ok_fn hS hfn) h

theorem den_pres (S : Sig) (hS : S.ok = true) {A : Env} {Γ : List Ty} (hA : Typed S A Γ)
    {n : Nat} {t : Tm} {T : Ty} {v : Val} (ht : wt S Γ t = some T) (hv : den S n A t = .ok v) :
    HasTy S v T :=
  denWith_pres S (run_typed S hS n) hA t T v ht hv

/-! ## Simple terms evaluate -/

/-- No call, no trap, no `untag`. -/
def Tm.simple : Tm → Bool
  | .var _ | .lit _ => true
  | .trap _ => false
  | .op1 o a => o.safe && a.simple
  | .op2 _ a b => a.simple && b.simple
  | .ite c a b => c.simple && a.simple && b.simple
  | .call _ _ => false

theorem simple_total (S : Sig) (c : Nat → Val → Res) {A : Env} {Γ : List Ty} (hA : Typed S A Γ) :
    ∀ (t : Tm) (T : Ty), wt S Γ t = some T → t.simple = true →
      ∃ v, denWith c A t = .ok v ∧ HasTy S v T := by
  intro t
  induction t with
  | var i => intro T ht _; exact ⟨A i, rfl, hA i T ht⟩
  | lit x =>
    intro T ht _
    simp only [wt] at ht
    split at ht
    · cases ht; exact ⟨x, rfl, Val.check_sound S _ _ (by assumption)⟩
    · cases ht
  | trap U => intro T _ hs; simp [Tm.simple] at hs
  | op1 o a ih =>
    intro T ht hs
    simp only [Tm.simple, Bool.and_eq_true] at hs
    simp only [wt] at ht
    cases hwa : wt S Γ a with
    | none => rw [hwa] at ht; cases ht
    | some U =>
      rw [hwa] at ht
      simp only [Option.bind_some] at ht
      obtain ⟨x, hx, hxt⟩ := ih U hwa hs.2
      obtain ⟨v, hv⟩ := Op1.total S ht hxt hs.1
      exact ⟨v, by simp [denWith, hx, Res.bind, hv, Res.ofOption], Op1.pres S ht hxt hv⟩
  | op2 o a b iha ihb =>
    intro T ht hs
    simp only [Tm.simple, Bool.and_eq_true] at hs
    simp only [wt] at ht
    cases hwa : wt S Γ a with
    | none => rw [hwa] at ht; cases ht
    | some U =>
      cases hwb : wt S Γ b with
      | none => rw [hwa, hwb] at ht; cases ht
      | some U' =>
        rw [hwa, hwb] at ht
        simp only [Option.bind_some] at ht
        obtain ⟨x, hx, hxt⟩ := iha U hwa hs.1
        obtain ⟨y, hy, hyt⟩ := ihb U' hwb hs.2
        obtain ⟨v, hv⟩ := Op2.total S ht hxt hyt
        exact ⟨v, by simp [denWith, hx, hy, Res.bind, hv, Res.ofOption], Op2.pres S ht hxt hyt hv⟩
  | ite cnd a b ihc iha ihb =>
    intro T ht hs
    simp only [Tm.simple, Bool.and_eq_true] at hs
    simp only [wt] at ht
    split at ht
    · rename_i U U' hwc hwa hwb
      split at ht
      · rename_i hUU
        cases ht; subst hUU
        obtain ⟨x, hx, hxt⟩ := ihc _ hwc hs.1.1
        cases hxt with
        | bool bb =>
          cases bb with
          | true =>
            obtain ⟨v, hv, hvt⟩ := iha _ hwa hs.1.2
            exact ⟨v, by simp [denWith, hx, Res.bind, Res.sel, hv], hvt⟩
          | false =>
            obtain ⟨v, hv, hvt⟩ := ihb _ hwb hs.2
            exact ⟨v, by simp [denWith, hx, Res.bind, Res.sel, hv], hvt⟩
      · cases ht
    · cases ht
  | call f a _ => intro T _ hs; simp [Tm.simple] at hs

/-! ## A term in a strict position was evaluated -/

/-- Variable `y` occurs where it is always evaluated. -/
def Tm.strictIn (y : Nat) : Tm → Bool
  | .var i => i == y
  | .lit _ | .trap _ => false
  | .op1 _ a | .call _ a => a.strictIn y
  | .op2 _ a b => a.strictIn y || b.strictIn y
  | .ite c _ _ => c.strictIn y

theorem strict_def (c : Nat → Val → Res) (A : Env) (y : Nat) (s : Tm) :
    ∀ (P : Tm) (v : Val), P.strictIn y = true → denWith c A (P.subst1 y s) = .ok v →
      ∃ v', denWith c A s = .ok v' := by
  intro P
  induction P with
  | var i =>
    intro v hs hv
    simp only [Tm.strictIn, beq_iff_eq] at hs
    subst hs
    simp only [Tm.subst1, Tm.mapVars, ite_true] at hv
    exact ⟨v, hv⟩
  | lit x => intro v hs _; simp [Tm.strictIn] at hs
  | trap U => intro v hs _; simp [Tm.strictIn] at hs
  | op1 o a ih =>
    intro v hs hv
    simp only [Tm.subst1, Tm.mapVars, denWith] at hv
    rcases Res.bind_inv hv (by simp) with ⟨x, hx, _⟩ | ⟨_, h⟩
    · exact ih x hs hx
    · cases h
  | op2 o a b iha ihb =>
    intro v hs hv
    simp only [Tm.strictIn, Bool.or_eq_true] at hs
    simp only [Tm.subst1, Tm.mapVars, denWith] at hv
    rcases Res.bind_inv hv (by simp) with ⟨x, hx, hf⟩ | ⟨_, h⟩
    · rcases hs with hs | hs
      · exact iha x hs hx
      · rcases Res.bind_inv hf (by simp) with ⟨z, hz, _⟩ | ⟨_, h⟩
        · exact ihb z hs hz
        · cases h
    · cases h
  | ite cnd a b ihc _ _ =>
    intro v hs hv
    simp only [Tm.subst1, Tm.mapVars, denWith] at hv
    rcases Res.bind_inv hv (by simp) with ⟨x, hx, _⟩ | ⟨_, h⟩
    · exact ihc x hs hx
    · cases h
  | call f a ih =>
    intro v hs hv
    simp only [Tm.subst1, Tm.mapVars, denWith] at hv
    rcases Res.bind_inv hv (by simp) with ⟨x, hx, _⟩ | ⟨_, h⟩
    · exact ih x hs hx
    · cases h

end Clever.Kernel.Rec
