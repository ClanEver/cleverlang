/-
Gate 0, part 3: the kernel, its soundness and its consistency, for *any* sound evaluator.

A book is a list of definitions (newest first). A law is a formula; a proof is a `Prf` term;
`check` is the kernel's proof checker. The kernel uses an evaluator in exactly two rules:

* `compute a b`: `a = b` holds when the evaluator computes the same value for both;
* `discr p`: from `p : a = b`, derive `False` when the evaluator computes different values.

`check` takes the evaluator as a parameter. The consistency theorem (`consistent`) is proved
once, for every evaluator satisfying `EvSound` (what it returns is what the term means).
`evRef` (the reference evaluator, `den` run directly) is sound; `Gate0.Accel` proves the
accelerated evaluator sound and then applies *this same theorem*: the consistency argument is
not touched by acceleration.
-/
import Gate0.Std

namespace Gate0

/-! ## Books -/

structure Def where
  name : String
  /-- argument types and result type -/
  sig : Ty × Ty × Ty
  /-- `var 1` is the first argument, `var 0` the second -/
  body : Tm
  deriving DecidableEq, Repr

/-- The logic book, newest definition first. -/
abbrev Book := List Def

namespace Book

def sig : Book → Sig
  | [] => fun _ => none
  | d :: ds => fun k => if k = d.name then some d.sig else sig ds k

/-- The meaning of every definition: its body, interpreted with the earlier definitions. -/
def fns : Book → Fns
  | [] => fun _ _ _ => .unit
  | d :: ds => fun k a b => if k = d.name then den (fns ds) d.body (env2 a b) else fns ds k a b

def find : Book → String → Option Def
  | [], _ => none
  | d :: ds, k => if k = d.name then some d else find ds k

/-- Well-formedness, checked by the kernel when a definition is added: the name is new, and
the body is well typed at the declared signature using only *earlier* definitions. So the
logic calls only earlier logic definitions: no recursion except `natRec` / `listRec`, and no
call into the program fragment (whose definitions are never in this book). -/
def wf : Book → Bool
  | [] => true
  | d :: ds => wf ds && (sig ds d.name).isNone &&
      infer (sig ds) [d.sig.2.1, d.sig.1] d.body == some d.sig.2.2

end Book

theorem infer_callsIn (S : Sig) (t : Tm) :
    ∀ Γ τ, infer S Γ t = some τ → t.callsIn (fun k => (S k).isSome) = true := by
  induction t with
  | var => intros; rfl
  | lit => intros; rfl
  | tt => intros; rfl
  | ff => intros; rfl
  | unit => intros; rfl
  | nil => intros; rfl
  | succ t ih =>
    intro Γ τ h; simp only [infer] at h; split at h <;> simp at h; exact ih _ _ ‹_›
  | natRec n z s ihn ihz ihs =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · split at h <;> simp at h
      simp only [Tm.callsIn, Bool.and_eq_true]; exact ⟨⟨ihn _ _ ‹_›, ihz _ _ ‹_›⟩, ihs _ _ ‹_›⟩
    · simp at h
  | listRec l z s ihl ihz ihs =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · split at h <;> simp at h
      simp only [Tm.callsIn, Bool.and_eq_true]; exact ⟨⟨ihl _ _ ‹_›, ihz _ _ ‹_›⟩, ihs _ _ ‹_›⟩
    · simp at h
  | ite c a b ihc iha ihb =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · simp only [Tm.callsIn, Bool.and_eq_true]; exact ⟨⟨ihc _ _ ‹_›, iha _ _ ‹_›⟩, ihb _ _ ‹_›⟩
    · simp at h
  | pair a b iha ihb =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · simp only [Tm.callsIn, Bool.and_eq_true]; exact ⟨iha _ _ ‹_›, ihb _ _ ‹_›⟩
    · simp at h
  | fst p ih =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · exact ih _ _ ‹_›
    · simp at h
  | snd p ih =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · exact ih _ _ ‹_›
    · simp at h
  | cons hd tl ihh iht =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · simp only [Tm.callsIn, Bool.and_eq_true]; exact ⟨ihh _ _ ‹_›, iht _ _ ‹_›⟩
    · simp at h
  | call k a b iha ihb =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · simp only [Tm.callsIn, Bool.and_eq_true]
      rename_i hk _ _
      exact ⟨⟨by simp [hk], iha _ _ ‹_›⟩, ihb _ _ ‹_›⟩
    · simp at h

theorem wf_cons {d : Def} {ds : Book} (h : Book.wf (d :: ds) = true) :
    Book.wf ds = true ∧ Book.sig ds d.name = none ∧
      infer (Book.sig ds) [d.sig.2.1, d.sig.1] d.body = some d.sig.2.2 := by
  simp only [Book.wf, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Adding a definition does not change the meaning of the earlier ones. -/
theorem fns_cons_eq {d : Def} {ds : Book} (h : Book.wf (d :: ds) = true) (k : String)
    (hk : (Book.sig ds k).isSome = true) : Book.fns (d :: ds) k = Book.fns ds k := by
  have ⟨_, hn, _⟩ := wf_cons h
  have : k ≠ d.name := by intro e; subst e; simp [hn] at hk
  funext a b; simp [Book.fns, this]

theorem fnsOk (bk : Book) (h : bk.wf = true) : FnsOk (Book.sig bk) (Book.fns bk) := by
  induction bk with
  | nil => intro k _ _ _ _ _ hk; simp [Book.sig] at hk
  | cons d ds ih =>
    have ⟨hw, _, hb⟩ := wf_cons h
    intro k α β γ a b hk ha hb'
    simp only [Book.sig] at hk
    simp only [Book.fns]
    split
    · rename_i e; simp [e] at hk; rw [hk] at hb
      refine infer_sound _ _ (ih hw) _ _ _ _ hb ?_
      intro i τ hi
      match i, hi with
      | 0, hi => simp at hi; subst hi; exact hb'
      | 1, hi => simp at hi; subst hi; exact ha
    · rename_i e; simp [e] at hk; exact ih hw k _ _ _ _ _ hk ha hb'

/-- Unfolding: a call of a definition means its body at the arguments. -/
theorem fns_find (bk : Book) (h : bk.wf = true) (k : String) (d : Def)
    (hf : bk.find k = some d) (a b : Val) :
    Book.fns bk k a b = den (Book.fns bk) d.body (env2 a b) := by
  induction bk with
  | nil => simp [Book.find] at hf
  | cons e es ih =>
    have ⟨hw, _, hb⟩ := wf_cons h
    simp only [Book.find] at hf
    split at hf
    · rename_i hk; cases hf; subst hk
      simp only [Book.fns, ite_true]
      refine den_calls _ _ _ (fun k hk => (fns_cons_eq h k hk).symm) _ _
        (infer_callsIn _ _ _ _ hb)
    · rename_i hk
      simp only [Book.fns, hk, ite_false]
      rw [ih hw hf]
      have hfd : Book.find es k = some d := hf
      -- the body of `d` calls only definitions older than `d`, all of them in `es`
      exact den_calls _ _ (fun k => (Book.sig es k).isSome)
        (fun k hk => (fns_cons_eq h k hk).symm) _ _ (callsIn_find es hw k d hfd)
where
  callsIn_find (bk : Book) (h : bk.wf = true) (k : String) (d : Def)
      (hf : bk.find k = some d) : d.body.callsIn (fun k => (Book.sig bk k).isSome) = true := by
    induction bk with
    | nil => simp [Book.find] at hf
    | cons e es ih =>
      have ⟨hw, hn, hb⟩ := wf_cons h
      simp only [Book.find] at hf
      split at hf
      · cases hf
        exact callsIn_mono _ _ (fun k hk => by
          simp only [Book.sig]; split <;> simp_all) _ (infer_callsIn _ _ _ _ hb)
      · exact callsIn_mono _ _ (fun k hk => by
          simp only [Book.sig]; split <;> simp_all) _ (ih hw hf)
  callsIn_mono (p q : String → Bool) (hpq : ∀ k, p k = true → q k = true) (t : Tm) :
      t.callsIn p = true → t.callsIn q = true := by
    induction t <;> simp_all [Tm.callsIn]

/-! ## Formulas -/

inductive Fm where
  | eq (a b : Tm)
  | fls
  | imp (p q : Fm)
  | all (τ : Ty) (p : Fm)
  deriving DecidableEq, Repr

def Fm.subst (σ : Nat → Tm) : Fm → Fm
  | .eq a b => .eq (a.subst σ) (b.subst σ)
  | .fls => .fls
  | .imp p q => .imp (p.subst σ) (q.subst σ)
  | .all τ p => .all τ (p.subst (Sub.up σ))

/-- `φ` read one binder deeper (for hypotheses under a new ∀). -/
def Fm.shift (φ : Fm) : Fm := φ.subst (fun i => .var (i + 1))
/-- `φ` with `var 0` replaced by `t`. -/
def Fm.inst (φ : Fm) (t : Tm) : Fm := φ.subst (scons t .var)
/-- `φ` with `var 0` replaced by `succ (var 0)` (the induction step). -/
def Fm.next (φ : Fm) : Fm := φ.subst (scons (.succ (.var 0)) (fun i => .var (i + 1)))

def Fm.sat (F : Fns) : Fm → (Nat → Val) → Prop
  | .eq a b, ρ => den F a ρ = den F b ρ
  | .fls, _ => False
  | .imp p q, ρ => sat F p ρ → sat F q ρ
  | .all τ p, ρ => ∀ v, HasTy τ v → sat F p (scons v ρ)

theorem den_up (F : Fns) (σ : Nat → Tm) (ρ : Nat → Val) (v : Val) :
    (fun i => den F (Sub.up σ i) (scons v ρ)) = scons v (fun i => den F (σ i) ρ) := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp [Sub.up, den_ren]

theorem sat_subst (F : Fns) (φ : Fm) : ∀ (σ : Nat → Tm) (ρ : Nat → Val),
    Fm.sat F (φ.subst σ) ρ ↔ Fm.sat F φ (fun i => den F (σ i) ρ) := by
  induction φ with
  | eq a b => intro σ ρ; simp [Fm.subst, Fm.sat, den_subst]
  | fls => intro σ ρ; simp [Fm.subst, Fm.sat]
  | imp p q ihp ihq => intro σ ρ; simp [Fm.subst, Fm.sat, ihp, ihq]
  | all τ p ih => intro σ ρ; simp only [Fm.subst, Fm.sat, ih, den_up]

theorem sat_shift (F : Fns) (φ : Fm) (v : Val) (ρ : Nat → Val) :
    Fm.sat F φ.shift (scons v ρ) ↔ Fm.sat F φ ρ := by
  simp only [Fm.shift, sat_subst]; rfl

theorem sat_inst (F : Fns) (φ : Fm) (t : Tm) (ρ : Nat → Val) :
    Fm.sat F (φ.inst t) ρ ↔ Fm.sat F φ (scons (den F t ρ) ρ) := by
  simp only [Fm.inst, sat_subst]
  have : (fun i => den F (scons t Tm.var i) ρ) = scons (den F t ρ) ρ := by
    funext i; cases i <;> rfl
  rw [this]

theorem sat_next (F : Fns) (φ : Fm) (n : Nat) (ρ : Nat → Val) :
    Fm.sat F φ.next (scons (.nat n) ρ) ↔ Fm.sat F φ (scons (.nat (n + 1)) ρ) := by
  simp only [Fm.next, sat_subst]
  have : (fun i => den F (scons (Tm.succ (.var 0)) (fun i => Tm.var (i + 1)) i)
      (scons (.nat n) ρ)) = scons (.nat (n + 1)) ρ := by
    funext i; cases i <;> rfl
  rw [this]

/-! ## Proofs and the checker -/

inductive Prf where
  | hyp (i : Nat)
  | refl (a : Tm)
  | symm (p : Prf)
  | trans (p q : Prf)
  /-- `a = b` by evaluation (closed terms) -/
  | compute (a b : Tm)
  /-- `False` from `p : a = b` when evaluation tells `a` and `b` apart -/
  | discr (p : Prf)
  /-- `k(a, b) = body[a, b]` -/
  | unfold (k : String) (a b : Tm)
  | iotaZ (z s : Tm)
  | iotaS (n z s : Tm)
  | succInj (p : Prf)
  /-- from `p : a = b` and `q : φ[a]`, `φ[b]` -/
  | rewrite (φ : Fm) (p q : Prf)
  | impI (φ : Fm) (p : Prf)
  | impE (p q : Prf)
  | allI (τ : Ty) (p : Prf)
  | allE (p : Prf) (t : Tm)
  /-- induction on nat: `φ[0]`, `∀ n, φ[n] → φ[n+1]` give `∀ n, φ[n]` -/
  | ind (φ : Fm) (pz ps : Prf)
  | exfalso (φ : Fm) (p : Prf)
  deriving Repr

/-- The substitution for unfolding a body at arguments `a` (first) and `b` (second). -/
def args2 (a b : Tm) : Nat → Tm := scons b (scons a (fun _ => .unit))

/-- The kernel's proof checker. `ev` is its evaluator (closed terms → values). `Γ` lists the
types of the ∀-bound variables, `H` the hypotheses. Returns the proved formula. -/
def check (bk : Book) (ev : Tm → Option Val) (Γ : List Ty) (H : List Fm) : Prf → Option Fm
  | .hyp i => H[i]?
  | .refl a => some (.eq a a)
  | .symm p =>
    match check bk ev Γ H p with
    | some (.eq a b) => some (.eq b a)
    | _ => none
  | .trans p q =>
    match check bk ev Γ H p, check bk ev Γ H q with
    | some (.eq a b), some (.eq b' c) => if b = b' then some (.eq a c) else none
    | _, _ => none
  | .compute a b =>
    match ev a, ev b with
    | some v, some w => if v = w then some (.eq a b) else none
    | _, _ => none
  | .discr p =>
    match check bk ev Γ H p with
    | some (.eq a b) =>
      match ev a, ev b with
      | some v, some w => if v = w then none else some .fls
      | _, _ => none
    | _ => none
  | .unfold k a b =>
    match bk.find k with
    | some d => some (.eq (.call k a b) (d.body.subst (args2 a b)))
    | none => none
  | .iotaZ z s => some (.eq (.natRec (.lit 0) z s) z)
  | .iotaS n z s =>
    if infer (Book.sig bk) Γ n = some .nat then
      some (.eq (.natRec (.succ n) z s) (s.subst (scons (.natRec n z s) (scons n .var))))
    else none
  | .succInj p =>
    match check bk ev Γ H p with
    | some (.eq (.succ a) (.succ b)) =>
      if infer (Book.sig bk) Γ a = some .nat ∧ infer (Book.sig bk) Γ b = some .nat then
        some (.eq a b) else none
    | _ => none
  | .rewrite φ p q =>
    match check bk ev Γ H p, check bk ev Γ H q with
    | some (.eq a b), some ψ => if ψ = φ.inst a then some (φ.inst b) else none
    | _, _ => none
  | .impI φ p =>
    match check bk ev Γ (φ :: H) p with
    | some ψ => some (.imp φ ψ)
    | none => none
  | .impE p q =>
    match check bk ev Γ H p, check bk ev Γ H q with
    | some (.imp φ ψ), some φ' => if φ = φ' then some ψ else none
    | _, _ => none
  | .allI τ p =>
    match check bk ev (τ :: Γ) (H.map Fm.shift) p with
    | some ψ => some (.all τ ψ)
    | none => none
  | .allE p t =>
    match check bk ev Γ H p with
    | some (.all τ φ) => if infer (Book.sig bk) Γ t = some τ then some (φ.inst t) else none
    | _ => none
  | .ind φ pz ps =>
    match check bk ev Γ H pz, check bk ev Γ H ps with
    | some ψz, some ψs =>
      if ψz = φ.inst (.lit 0) ∧ ψs = .all .nat (.imp φ φ.next) then some (.all .nat φ)
      else none
    | _, _ => none
  | .exfalso φ p =>
    match check bk ev Γ H p with
    | some .fls => some φ
    | _ => none

/-- An evaluator is sound for a book when every value it returns is the term's meaning. -/
def EvSound (bk : Book) (ev : Tm → Option Val) : Prop :=
  ∀ t v, ev t = some v → ∀ ρ, den (Book.fns bk) t ρ = v

theorem den_args2 (F : Fns) (a b : Tm) (ρ : Nat → Val) :
    (fun i => den F (args2 a b i) ρ) = env2 (den F a ρ) (den F b ρ) := by
  funext i; rcases i with _ | _ | i <;> rfl

/-- **Soundness of the kernel.** Every checked proof proves a true formula, in every
well-typed environment satisfying the hypotheses, for every sound evaluator. -/
theorem check_sound (bk : Book) (hbk : bk.wf = true) (ev : Tm → Option Val)
    (hev : EvSound bk ev) (p : Prf) :
    ∀ (Γ : List Ty) (H : List Fm) (φ : Fm) (ρ : Nat → Val),
      check bk ev Γ H p = some φ → EnvOk Γ ρ → (∀ h ∈ H, Fm.sat (Book.fns bk) h ρ) →
      Fm.sat (Book.fns bk) φ ρ := by
  have hF := fnsOk bk hbk
  induction p with
  | hyp i =>
    intro Γ H φ ρ h _ hH
    simp only [check] at h
    exact hH φ (List.mem_of_getElem? h)
  | refl a => intro Γ H φ ρ h _ _; simp [check] at h; subst h; simp [Fm.sat]
  | symm p ih =>
    intro Γ H φ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i a b hp; cases h; exact (ih _ _ _ _ hp hρ hH).symm
    · simp at h
  | trans p q ihp ihq =>
    intro Γ H φ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i a b b' c hp hq
      split at h <;> simp at h
      subst h; subst_vars
      exact (ihp _ _ _ _ hp hρ hH).trans (ihq _ _ _ _ hq hρ hH)
    · simp at h
  | compute a b =>
    intro Γ H φ ρ h _ _
    simp only [check] at h
    split at h
    · rename_i v w ha hb
      split at h <;> simp at h
      subst h; subst_vars
      simp only [Fm.sat, hev _ _ ha, hev _ _ hb]
    · simp at h
  | discr p ih =>
    intro Γ H φ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i a b hp
      split at h
      · rename_i v w ha hb
        split at h <;> simp at h
        rename_i hne
        have e := ih _ _ _ _ hp hρ hH
        simp only [Fm.sat, hev _ _ ha, hev _ _ hb] at e
        exact absurd e hne
      · simp at h
    · simp at h
  | unfold k a b =>
    intro Γ H φ ρ h _ _
    simp only [check] at h
    split at h
    · rename_i d hd; cases h
      simp only [Fm.sat, den, den_subst, den_args2]
      exact fns_find bk hbk k d hd _ _
    · simp at h
  | iotaZ z s => intro Γ H φ ρ h _ _; simp [check] at h; subst h; simp [Fm.sat, den]
  | iotaS n z s =>
    intro Γ H φ ρ h hρ _
    simp only [check] at h
    split at h <;> simp at h
    rename_i hn; subst h
    have hv := hasTy_nat (infer_sound _ _ hF _ _ _ _ hn hρ)
    simp only [Fm.sat, den_subst]
    simp only [den, Val.toNat_nat, natIter_succ]
    congr 1; funext i; rcases i with _ | _ | i
    · rfl
    · simp only [scons_succ, scons_zero]; exact hv.symm
    · rfl
  | succInj p ih =>
    intro Γ H φ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i a b hp
      split at h <;> simp at h
      rename_i hab; subst h
      have e := ih _ _ _ _ hp hρ hH
      simp only [Fm.sat, den, Val.nat.injEq, Nat.add_right_cancel_iff] at e ⊢
      rw [hasTy_nat (infer_sound _ _ hF _ _ _ _ hab.1 hρ),
        hasTy_nat (infer_sound _ _ hF _ _ _ _ hab.2 hρ), e]
    · simp at h
  | rewrite φ p q ihp ihq =>
    intro Γ H ψ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i a b χ hp hq
      split at h <;> simp at h
      subst h; subst_vars
      have e : den (Book.fns bk) a ρ = den (Book.fns bk) b ρ := ihp _ _ _ _ hp hρ hH
      have := ihq _ _ _ _ hq hρ hH
      rw [sat_inst] at this ⊢
      rwa [← e]
    · simp at h
  | impI φ p ih =>
    intro Γ H ψ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i χ hp; cases h
      intro hφ
      exact ih _ _ _ _ hp hρ (by
        intro h hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact hφ
        · exact hH h hm)
    · simp at h
  | impE p q ihp ihq =>
    intro Γ H ψ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i φ χ φ' hp hq
      split at h <;> simp at h
      subst h; subst_vars
      exact ihp _ _ _ _ hp hρ hH (ihq _ _ _ _ hq hρ hH)
    · simp at h
  | allI τ p ih =>
    intro Γ H ψ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i χ hp; cases h
      intro v hv
      exact ih _ _ _ _ hp (envOk_cons hv hρ) (by
        intro h hm; simp only [List.mem_map] at hm
        obtain ⟨h0, hm, rfl⟩ := hm
        exact (sat_shift _ _ _ _).2 (hH h0 hm))
    · simp at h
  | allE p t ih =>
    intro Γ H ψ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i τ φ hp
      split at h <;> simp at h
      rename_i ht; subst h
      rw [sat_inst]
      exact ih _ _ _ _ hp hρ hH _ (infer_sound _ _ hF _ _ _ _ ht hρ)
    · simp at h
  | ind φ pz ps ihz ihs =>
    intro Γ H ψ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i ψz ψs hz hs
      split at h <;> simp at h
      rename_i e; obtain ⟨rfl, rfl⟩ := e; subst h
      have h0 := ihz _ _ _ _ hz hρ hH
      have hstep := ihs _ _ _ _ hs hρ hH
      rw [sat_inst] at h0
      intro v hv
      rw [hasTy_nat hv]
      generalize v.toNat = n
      induction n with
      | zero => exact h0
      | succ n ihn => exact (sat_next _ _ _ _).1 (hstep (.nat n) (by simp [HasTy]) ihn)
    · simp at h
  | exfalso φ p ih =>
    intro Γ H ψ ρ h hρ hH
    simp only [check] at h
    split at h
    · rename_i hp; cases h; exact (ih _ _ _ _ hp hρ hH).elim
    · simp at h

/-- **Consistency**, for every sound evaluator: no checked proof of `False` from no hypotheses. -/
theorem consistent (bk : Book) (hbk : bk.wf = true) (ev : Tm → Option Val)
    (hev : EvSound bk ev) (p : Prf) : check bk ev [] [] p ≠ some .fls := by
  intro h
  exact check_sound bk hbk ev hev p [] [] .fls junk h (by intro i τ hi; simp at hi) (by simp)

/-- Nor does it prove `0 = 1`. -/
theorem no_zero_eq_one (bk : Book) (hbk : bk.wf = true) (ev : Tm → Option Val)
    (hev : EvSound bk ev) (p : Prf) : check bk ev [] [] p ≠ some (.eq (.lit 0) (.lit 1)) := by
  intro h
  have := check_sound bk hbk ev hev p [] [] _ junk h (by intro i τ hi; simp at hi) (by simp)
  simp [Fm.sat, den] at this

/-! ## The reference evaluator -/

/-- The reference evaluator: run the semantics on a closed term (natRec iterates in unary). -/
def evRef (bk : Book) (t : Tm) : Option Val :=
  if t.closedAt 0 then some (den (Book.fns bk) t junk) else none

theorem evRef_sound (bk : Book) : EvSound bk (evRef bk) := by
  intro t v h ρ
  simp only [evRef] at h
  split at h <;> simp at h
  subst h
  exact den_closed _ _ ‹_› _ _

theorem consistent_ref (bk : Book) (hbk : bk.wf = true) (p : Prf) :
    check bk (evRef bk) [] [] p ≠ some .fls :=
  consistent bk hbk (evRef bk) (evRef_sound bk) p

end Gate0
