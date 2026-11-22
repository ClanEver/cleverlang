import Clever.Kernel.Rec.FromCoreSound.Calls

/-!
# Clever.Kernel.Rec.FromCoreSound — the data kernel's translation preserves Core's meaning

The induction over the translation's budget and the theorems about laws; the statements, the
invariants and the lemmas for each construct are in `FromCoreSound/Base.lean` (see its module
doc).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Clever.Kernel.Rec.FromCoreSound

open Clever.Core
open Clever.Kernel.Rec
open Clever.Kernel.Rec.FromCore
open Clever.Kernel.Rec.CoreSem (DV VEnv)
open Clever.Kernel.CoreSem (R)

variable {C : Nat → Val → Res} [NoMore C] {Tot : Nat → Bool} {sf : St} {G : String → Bool}

/-! ## The induction -/

theorem all_succ {n : Nat} (ih : All C Tot sf G n) : All C Tot sf G (n + 1) := by
  refine ⟨fun cx e hf => ?_, fun cx st hf => ?_⟩
  · cases e with
    | lit t k => exact pe_lit
    | boolLit t b => exact pe_boolLit
    | unit t => exact pe_unit
    | var t x mode => exact pe_var
    | const t x => exact pe_const
    | unary t op a => exact pe_unary ih (by simpa [fragE] using hf)
    | binary t pos op a b =>
      simp only [fragE, Bool.and_eq_true] at hf
      by_cases hao : op = .and ∨ op = .or
      · exact pe_andor ih hao hf.1.2 hf.2
      · exact pe_binary ih hf.1.1 ⟨fun e => hao (.inl e), fun e => hao (.inr e)⟩ hf.1.2 hf.2
    | cast t k a =>
      simp only [fragE, Bool.and_eq_true, Bool.not_eq_true'] at hf
      exact pe_cast ih hf.1.1 hf.1.2 hf.2
    | ite t c a b =>
      simp only [fragE, Bool.and_eq_true] at hf
      exact pe_ite ih hf.1.1 hf.1.2 hf.2
    | block t ss r =>
      simp only [fragE, Bool.and_eq_true] at hf
      exact pe_block ih hf.1 hf.2
    | unreachable t => exact pe_unreachable
    | unwrapFail t pos => exact pe_unwrapFail
    | tuple t es => exact pe_tuple ih (by simpa [fragE] using hf)
    | record t nm es => exact pe_record ih (by simpa [fragE] using hf)
    | field t recv rn nm idx => exact pe_field ih (by simpa [fragE] using hf)
    | construct t k es => exact pe_construct ih (by simpa [fragE] using hf)
    | variantField t a k i => exact pe_variantField ih (by simpa [fragE] using hf)
    | cases t sc arms d =>
      simp only [fragE, Bool.and_eq_true] at hf
      have hne : arms ≠ [] := by intro he; simp [he] at hf
      exact pe_cases ih hf.1.1.1.1 hf.1.1.2 hf.1.2 hne
    | intrinsic _ _ _ | call _ _ _ _ | index _ _ _ _ _ | arrayLit _ _ | arrayRepeat _ _ _
    | prim _ _ _ | ofPlace _ _ | sliceOp _ _ _ _ _ _ => simp [fragE] at hf
  · cases st with
    | «let» pos x t mu init => exact ps_let ih (by simpa [fragS] using hf)
    | assign pos pl e =>
      cases pl with
      | var t x mode => exact ps_assign ih (by simpa [fragS] using hf)
      | const _ _ | index _ _ _ _ _ | field _ _ _ _ _ | sub _ _ _ _ _ _ | records _ _ _ _ _ _
      | variantField _ _ _ _ => simp [fragS] at hf
    | expr pos e => exact ps_expr ih (by simpa [fragS] using hf)
    | forRange _ _ _ _ _ _ | ret _ _ | letTuple _ _ _ | forChunks _ _ _ _ _ | «while» _ _ _ _
    | brk _ => simp [fragS] at hf

theorem all (n : Nat) : All C Tot sf G n := by
  induction n with
  | zero => exact all_zero
  | succ n ih => exact all_succ ih

/-! ## Laws -/

/-- A step that changes only the functions of the signature (a sequence helper made). -/
def FnsOnly (s s' : St) : Prop :=
  s'.env = s.env ∧ s'.eff = s.eff ∧ s'.datas = s.datas ∧ FP s s' ∧ s'.userFns = s.userFns

theorem FnsOnly.step {s s' : St} (h : FnsOnly s s') : Step s s' :=
  ⟨⟨[], by simp [keys, h.2.2.1]⟩, ⟨[], by simp [h.2.1]⟩, h.2.2.2.1⟩

theorem FnsOnly.nc {s s' : St} (h : FnsOnly s s') (hn : NC Tot s) : NC Tot s' :=
  hn.grow h.1 h.2.1 h.2.2.2.1.size

theorem FnsOnly.gs {p : Program} {s s' : St} (h : FnsOnly s s') : GS C Tot sf p s s' := GS.of_eq h.2.2.2.2

theorem helperFn_ok {name : String} {arg ret : RTy} {body : Nat → Tm} {s s' : St} {i : Nat}
    (h : helperFn name arg ret body s = .ok (i, s')) : FnsOnly s s' := by
  unfold helperFn at h
  obtain ⟨st, s1, h1, h2⟩ := bind_ok h
  obtain ⟨ha, hb⟩ := get_ok h1
  subst ha hb
  cases hf : List.lookup name s1.helpers with
  | some j =>
    simp only [hf] at h2; obtain ⟨-, rfl⟩ := pure_ok h2
    exact ⟨rfl, rfl, rfl, FP.refl _, rfl⟩
  | none =>
    simp only [hf] at h2
    obtain ⟨st2, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := get_ok h3
    obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
    have := modify_ok h5; subst this
    obtain ⟨-, rfl⟩ := pure_ok h6
    refine ⟨rfl, rfl, rfl, ⟨by simp, fun i hi => ?_, fun _ _ h => h, ⟨[_], rfl, by simp⟩,
      fun _ _ h => .inl h, fun _ h => .inl h, rfl, fun _ _ h => .inl h⟩, rfl⟩
    simp [Array.getElem?_push, Nat.ne_of_lt hi]

theorem hasTy_array {p : Program} {e : CTy} {k : Nat} (v : DV) : CoreSem.hasTy p (.array e k) v = false := by
  cases v <;> simp [CoreSem.hasTy, eraseTyT]

/-- The parameters bound, at typed arguments (so none is an array): each value related to its
variable, in order; no hypothesis. -/
theorem bindLawParams_ok {p : Program} {what : String} : ∀ (qs : List Param) (i0 : Nat) (s s' : St)
    (ps : List (String × RTy)) (hyps : List Tm) (args : List DV),
    CoreSem.hasTys p (qs.map (·.ty)) args = true →
    bindLawParams p what (qs.zipIdx i0) s = .ok ((ps, hyps), s') →
    Step s s' ∧ (NC Tot s → NC Tot s') ∧ s'.userFns = s.userFns ∧ hyps = [] ∧ s'.eff = s.eff ∧
    ∀ K A ρ, (∀ j v, args[j]? = some v → A (i0 + j) = enc K v) → KPre s' K → EnvRel C K A ρ s.env →
      EnvRel C K A (CoreSem.bindArgs qs args ρ) s'.env := by
  intro qs
  induction qs with
  | nil =>
    intro i0 s s' ps hyps args hty h
    simp only [List.zipIdx_nil, bindLawParams] at h
    obtain ⟨he, rfl⟩ := pure_ok h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨Step.refl _, id, rfl, rfl, rfl, fun K A ρ _ _ hρ => by
      cases args <;> simpa [CoreSem.bindArgs] using hρ⟩
  | cons q qs ihq =>
    intro i0 s s' ps hyps args hty h
    cases args with
    | nil => simp [CoreSem.hasTys] at hty
    | cons v vs =>
      rw [List.map_cons, CoreSem.hasTys, Bool.and_eq_true] at hty
      obtain ⟨hv, hvs⟩ := hty
      simp only [List.zipIdx_cons, bindLawParams] at h
      split at h
      · obtain ⟨_, _, h1, _⟩ := bind_ok h; exact absurd h1 refuse_ne
      · obtain ⟨T, s1, h1, h2⟩ := bind_ok h
        have q1 := tyOf_q' h1
        obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
        have hs2 := bindVar_ok h3
        have key : ∃ r, bindLawParams p what (qs.zipIdx (i0 + 1)) s2 = .ok (r, s') ∧
            ps = (q.name, T) :: r.1 ∧ hyps = r.2 := by
          cases hq : q.ty <;> simp only [hq] at h4
          case array e k => rw [hq, hasTy_array] at hv; cases hv
          all_goals
            obtain ⟨hh, s3, h5, h6⟩ := bind_ok h4
            obtain ⟨rfl, rfl⟩ := pure_ok h5
            obtain ⟨r, s4, h7, h8⟩ := bind_ok h6
            obtain ⟨he, rfl⟩ := pure_ok h8
            simp only [Prod.mk.injEq, List.nil_append] at he
            exact ⟨r, h7, he.1, he.2⟩
        obtain ⟨r, h7, rfl, rfl⟩ := key
        obtain ⟨st3, nc3, hu3, hr, hf3, out3⟩ := ihq (i0 + 1) s2 s' r.1 r.2 vs hvs h7
        refine ⟨q1.step.trans ((bindVar_step h3).trans st3),
          fun hn => nc3 (bindVar_nc h3 (q1.nc hn) rfl),
          by rw [hu3, hs2]; exact q1.2.2.1.2.1, hr, by rw [hf3, hs2]; exact q1.2.1, ?_⟩
        intro K A ρ hA hK hρ
        have hrel : Rel C K A v ⟨.var i0, T⟩ := by
          refine ⟨?_, tyOf_tyok' hv h1⟩
          have := hA 0 v rfl
          simp only [Nat.add_zero] at this
          simp [ev, denWith, this]
        have henv2 : EnvRel C K A (CoreSem.setVar ρ q.name v) s2.env := by
          rw [hs2]; exact (show EnvRel C K A ρ s1.env by rw [q1.1]; exact hρ).set hrel
        exact out3 K A _ (fun j w hw => by
          have := hA (j + 1) w (by simpa using hw); rw [← this]; congr 1; omega) hK henv2

/-- At the top of a law, a claim of the fragment is translated directly (`expr`), then its
effects and value are emitted. -/
theorem exprK_frag {fu : Nat} {p : Program} {e : Expr} {s s' : St} {claim : Tm} (hf : fragE G e = true)
    (h : exprK (fu + 1) { prog := p } { resTy := .bool } e (fun v => do emit (← asBool v)) s =
      .ok (claim, s')) :
    ∃ v s1, expr fu { prog := p } e s = .ok (v, s1) ∧ v.ty = .bool ∧
      claim = seqs s1.eff.toList v.tm ∧ s' = { s1 with eff := #[] } := by
  simp only [exprK, frag_k G p e hf, Bool.not_false, Bool.true_and, Bool.false_and, Bool.not_false,
    ite_true] at h
  obtain ⟨v, s1, h1, h2⟩ := bind_ok h
  obtain ⟨t, s3, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hty, rfl⟩ := asBool_ok h3
  obtain ⟨rfl, rfl⟩ := emit_ok h4
  exact ⟨v, _, h1, hty, rfl, rfl⟩

/-- The Core functions are called right at every fuel, when those registered are good (the
induction on Core's fuel). -/
theorem callOK_all {p : Program} {K : List CTy} {s : St} (hg : Good C sf p K [] s) :
    ∀ m, CallOK C sf p K m s := by
  intro m
  induction m with
  | zero =>
    intro g i _ _ m' hm vs
    rw [Nat.le_zero.1 hm]; simp [CoreSem.callFn]
  | succ m ih =>
    intro g i hgi hci m' hm
    rcases Nat.lt_or_ge m' (m + 1) with h | h
    · exact ih g i hgi hci m' (by omega)
    · rw [show m' = m + 1 by omega]
      exact hg g i hgi hci (by simp) m ih

/-- What `lawM` builds for a law of the fragment, at typed arguments: no hypothesis, and a claim
that means what the Core claim means. -/
theorem law_core {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G) {args : List DV}
    (hty : CoreSem.hasTys p (l.params.map (·.ty)) args = true) :
    rl.law.hyps = [] ∧ Step s s' ∧ GS C Tot sf p s s' ∧
    ∀ K (A : Env) m O, GP C Tot sf p O s s' K m → (∀ j v, args[j]? = some v → A j = enc K v) →
      match CoreSem.eval m p (CoreSem.bindArgs l.params args []) l.claim with
      | .ok (.bool b, _) => ev C A rl.law.claim = .ok (.bool b)
      | .trap => ev C A rl.law.claim = .trap
      | _ => True := by
  unfold lawM at h
  obtain ⟨saved, s0, h0, h1⟩ := bind_ok h
  obtain ⟨hsv, hs0⟩ := get_ok h0
  rw [hsv, hs0] at h1
  obtain ⟨_, s0', h2, h3⟩ := bind_ok h1
  have hs0' := set_ok h2
  rw [hs0'] at h3
  obtain ⟨pr, s1, h4, h5⟩ := bind_ok h3
  obtain ⟨ps, hyps⟩ := pr
  obtain ⟨claim, s2, h6, h7⟩ := bind_ok h5
  obtain ⟨_, s3, h8, h9⟩ := bind_ok h7
  have hs3 := checkSize_ok h8
  rw [hs3] at h9
  obtain ⟨_, s4, h10, h11⟩ := bind_ok h9
  have hs4 := modify_ok h10
  obtain ⟨hrl, hs'⟩ := pure_ok h11
  subst hrl
  rw [show recFuel = 99999 + 1 from rfl] at h6
  obtain ⟨v, s1', he, hvty, hclaim, hs2⟩ := exprK_frag hf h6
  obtain ⟨stp, ncp, hup, hhyps, hfp, outp⟩ :=
    bindLawParams_ok (C := C) (Tot := Tot) l.params 0 _ s1 ps hyps args hty h4
  have n0 : NC Tot { s with env := [], eff := #[] } := ⟨by simp, by simp, by simp⟩
  have n1 := ncp n0
  obtain ⟨st, nce, gse, oute⟩ := (all (C := C) (Tot := Tot) (sf := sf) 99999).e { prog := p } l.claim hf hP s1 s1' v he
  have kf0 : KF s { s with env := [], eff := #[] } := KF.of_eq rfl rfl rfl
  have kfe : KF s1' s' := by rw [hs', hs4, hs2]; exact KF.of_eq rfl rfl rfl
  have kfall : KF s s' := kf0.trans (stp.kf.trans (st.kf.trans kfe))
  have hstep : Step s s' := by
    refine ⟨kfall.keys, ⟨[], ?_⟩, kfall.fns⟩
    rw [hs', hs4, hs2]; simp
  refine ⟨hhyps, hstep,
    GS.transK kf0 (stp.kf.trans (st.kf.trans kfe)) (GS.of_eq rfl)
      (GS.transK stp.kf (st.kf.trans kfe) (GS.of_eq hup) (GS.transK st.kf kfe gse
        (by rw [hs', hs4, hs2]; exact GS.of_eq rfl))),
    fun K A m O hG hA => ?_⟩
  have hρ := outp K A [] (by simpa using hA) (KPre.of_kf (st.kf.trans kfe) hG.q.kpre) (by intro x; simp)
  have hok : allOk C A s1.eff.toList = true := by rw [hfp]; rfl
  have o := oute K A m _ O n1 (hG.sub (kf0.trans stp.kf) kfe) hρ hok
  simp only []
  rw [hclaim]
  cases hev : CoreSem.eval m p (CoreSem.bindArgs l.params args []) l.claim with
  | err => trivial
  | trap =>
    rw [hev] at o
    simp only []
    rw [ev_seqs]
    rcases o with o | ⟨o, -⟩
    · rw [o]; rfl
    · split <;> first | exact o | rfl
  | ok res =>
    obtain ⟨dv, ρ'⟩ := res
    rw [hev] at o
    obtain ⟨hok', hrel, -⟩ := o
    cases dv with
    | bool b =>
      simp only []
      rw [ev_seqs, ite_eq_left hok']
      exact (rel_bool.1 hrel).2
    | _ => trivial

/-! ### In the kernel's semantics -/

/-- The callee of the final signature unfolds. -/
theorem cT_sig (sf : St) (f : Nat) (x : Val) :
    cT (sigOf sf) f x = match sf.fns[f]? with
      | some (_, fn) => denWith (cT (sigOf sf)) (fun _ => x) fn.body
      | none => .trap := by
  rw [cT_unfold]
  simp only [sigOf, List.getElem?_map, Array.getElem?_toList]
  cases sf.fns[f]? <;> rfl

theorem TP_of_ext {O : List Nat} {s : St} (h : Ext sf O s) : TP (totalIn sf) s := by
  intro f hf
  have e := h.head f hf
  exact (totalIn_eq hf (by
    have := congrArg (Option.map Prod.fst) e
    simp only [Option.map_map] at this
    exact this) h.helpers).symm

/-- A state the translation can start a law from: the registered Core functions' entries bear
their names, only entries are certified, no `when` scrutinee is memoized (true of `{}`). -/
def WF (s : St) : Prop :=
  (∀ g i, s.userFns.lookup g = some i → (s.fns[i]?).map (·.1) = some g) ∧
    (∀ j ∈ s.cert, j < s.fns.size) ∧ s.memo = []

theorem WF.empty : WF {} := ⟨fun g i h => by simp at h, fun j h => by simp at h, rfl⟩

/-- **Soundness of the data kernel's translation** on the fragment, in the signature the law is
checked in: the signature of a later state `sf` of the translation (every law of a program is
translated into one signature), whose callee is the least fixed point of its functions
(`cT`), divergence a trap. When the Core functions the translation registered before this law
are translated right (`Good`; vacuous for the first law, `law_sound_first`), at argument values
each of its parameter's type, encoded (`enc`) as the values of the law's variables, the
translated claim evaluates to the Boolean the Core claim evaluates to, and traps where it traps. -/
theorem law_sound {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' sf : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G) (hext : Ext sf [] s')
    (hwf : WF s) (hcert : ∀ g i, s'.userFns.lookup g = some i → i ∈ sf.cert)
    (K : List CTy) (hK : KPre s' K) (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.law n p l args with
    | .ok b => denWith (cT (sigOf sf)) A rl.law.claim = .ok (.bool b)
    | .trap => denWith (cT (sigOf sf)) A rl.law.claim = .trap
    | .err => True := by
  by_cases hc : l.params.length = args.length ∧ CoreSem.hasTys p (l.params.map (·.ty)) args = true
  · obtain ⟨-, hstep, hgs, hsem⟩ := law_core (C := cT (sigOf sf)) (Tot := totalIn sf) (sf := sf) h hf hP hc.2
    have hq : GQ (totalIn sf) sf [] s s' K :=
      ⟨fun _ h => absurd h List.not_mem_nil, hext, hK, TP_of_ext hext, hcert, hwf.1, hwf.2.1, hwf.2.2⟩
    have hg' := hgs K [] hq hgood
    have := hsem K A n [] ⟨hq, callOK_all hg' n⟩ hA
    simp only [CoreSem.law, hc, and_self, ite_true]
    cases hev : CoreSem.eval n p (CoreSem.bindArgs l.params args []) l.claim with
    | err => trivial
    | trap => simp only [hev] at this; exact this
    | ok res =>
      obtain ⟨dv, ρ'⟩ := res
      cases dv <;> simp only [hev] at this <;> first | exact this | trivial
  · simp only [CoreSem.law, hc, ite_false]

/-- The first law translated (from the empty state): nothing to assume of earlier ones. -/
theorem law_sound_first {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s' sf : St}
    (h : lawM p l {} = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G) (hext : Ext sf [] s')
    (hcert : ∀ g i, s'.userFns.lookup g = some i → i ∈ sf.cert) (K : List CTy) (hK : KPre s' K)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.law n p l args with
    | .ok b => denWith (cT (sigOf sf)) A rl.law.claim = .ok (.bool b)
    | .trap => denWith (cT (sigOf sf)) A rl.law.claim = .trap
    | .err => True :=
  law_sound h hf hP hext WF.empty hcert K hK (fun g i hg => by simp at hg) args A hA n

/-- The same in the kernel's fuel semantics: a `true` or `false` of Core is the kernel's with
enough fuel; where Core traps, no fuel gives the kernel claim a value. -/
theorem law_sound_den {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' sf : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G) (hext : Ext sf [] s')
    (hwf : WF s) (hcert : ∀ g i, s'.userFns.lookup g = some i → i ∈ sf.cert)
    (K : List CTy) (hK : KPre s' K) (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.law n p l args with
    | .ok b => ∃ fuel, den (sigOf sf) fuel A rl.law.claim = .ok (.bool b)
    | .trap => ∀ fuel v, den (sigOf sf) fuel A rl.law.claim ≠ .ok v
    | .err => True := by
  have hs := law_sound h hf hP hext hwf hcert K hK hgood args A hA n
  cases hl : CoreSem.law n p l args with
  | err => trivial
  | ok b => rw [hl] at hs; exact cT_ok_den hs
  | trap =>
    rw [hl] at hs
    intro fuel v hv
    rw [den_cT] at hs
    rcases den_le_lim (sigOf sf) fuel A rl.law.claim with h1 | h1
    · rw [hv] at h1; cases h1
    · rw [← h1, hv] at hs; cases hs

/-- **A proven law holds in Core**: when the kernel claim holds at every typed assignment
satisfying its hypotheses in the final signature (what `checkLaw_sound` gives a law the kernel
proved), the Core claim at arguments whose encoding is such an assignment never evaluates to
`false` and never traps. -/
theorem law_valid {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' sf : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G) (hext : Ext sf [] s')
    (hwf : WF s) (hcert : ∀ g i, s'.userFns.lookup g = some i → i ∈ sf.cert)
    (K : List CTy) (hK : KPre s' K) (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (hv : ∀ A, Typed (sigOf sf) A rl.law.tys → (∀ hy ∈ rl.law.hyps, Holds (sigOf sf) A hy) →
      Holds (sigOf sf) A rl.law.claim)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v)
    (htyped : Typed (sigOf sf) A rl.law.tys) (n : Nat) :
    CoreSem.law n p l args ≠ .ok false ∧ CoreSem.law n p l args ≠ .trap := by
  have hs := law_sound h hf hP hext hwf hcert K hK hgood args A hA n
  have hhyps : CoreSem.law n p l args ≠ .err → rl.law.hyps = [] := by
    intro hne
    by_cases hc : l.params.length = args.length ∧ CoreSem.hasTys p (l.params.map (·.ty)) args = true
    · exact (law_core (C := cT (sigOf sf)) (Tot := totalIn sf) (sf := sf) h hf hP hc.2).1
    · simp only [CoreSem.law, hc, ite_false] at hne; exact absurd rfl hne
  refine ⟨fun hfalse => ?_, fun htrap => ?_⟩
  · have hh := holds_cT (hv A htyped (by rw [hhyps (by rw [hfalse]; simp)]; simp))
    rw [hfalse] at hs; rw [hs] at hh; cases hh
  · have hh := holds_cT (hv A htyped (by rw [hhyps (by rw [htrap]; simp)]; simp))
    rw [htrap] at hs; rw [hs] at hh; cases hh

end Clever.Kernel.Rec.FromCoreSound
