import Clever.Kernel.Rec.FromCoreSound.CPSStmts

/-!
# Clever.Kernel.Rec.FromCoreSound — the data kernel's translation preserves Core's meaning

The induction over the translation's budget and the theorems about laws (both the direct fragment
`CoreSem.law` and the full CPS fragment `CoreSem.lawK` with `&mut` calls, early `return`, `break`,
runtime-bound `for` loops, and `while` loops); the statements, the invariants and the lemmas for
each construct are in `FromCoreSound/Base.lean`, `Calls.lean`, `Seq.lean`, `CPS.lean`,
`CPSMain.lean`, `CPSFinal.lean`, `CPSWhile.lean`, `CPSExpr.lean`, and `CPSStmts.lean`.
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

theorem all_succ [Unf C sf] {n : Nat} (ih : ∀ k ≤ n, All C Tot sf G k) : All C Tot sf G (n + 1) := by
  have ih0 := ih n (Nat.le_refl n)
  refine ⟨fun cx e hf => ?_, fun cx st hf => ?_, fun cx g => pf_fnIndex ih, fun cx ss r => pt_tailStmts ih,
    fun cx e => pek_exprK ih cx e, fun cx ss => psk_stmtsK ih cx ss⟩
  · cases e with
    | lit t k => exact pe_lit
    | boolLit t b => exact pe_boolLit
    | unit t => exact pe_unit
    | var t x mode => exact pe_var
    | const t x => exact pe_const
    | unary t op a => exact pe_unary ih0 (by simpa [fragE] using hf)
    | binary t pos op a b =>
      simp only [fragE, Bool.and_eq_true] at hf
      by_cases hao : op = .and ∨ op = .or
      · exact pe_andor ih0 hao hf.1.2 hf.2
      · exact pe_binary ih0 hf.1.1 ⟨fun e => hao (.inl e), fun e => hao (.inr e)⟩ hf.1.2 hf.2
    | cast t k a =>
      simp only [fragE, Bool.and_eq_true, Bool.not_eq_true'] at hf
      exact pe_cast ih0 hf.1.1 hf.1.2 hf.2
    | ite t c a b =>
      simp only [fragE, Bool.and_eq_true] at hf
      exact pe_ite ih0 hf.1.1 hf.1.2 hf.2
    | block t ss r =>
      simp only [fragE, Bool.and_eq_true] at hf
      exact pe_block ih0 hf.1 hf.2
    | unreachable t => exact pe_unreachable
    | unwrapFail t pos => exact pe_unwrapFail
    | tuple t es => exact pe_tuple ih0 (by simpa [fragE] using hf)
    | record t nm es => exact pe_record ih0 (by simpa [fragE] using hf)
    | field t recv rn nm idx => exact pe_field ih0 (by simpa [fragE] using hf)
    | construct t k es => exact pe_construct ih0 (by simpa [fragE] using hf)
    | variantField t a k i => exact pe_variantField ih0 (by simpa [fragE] using hf)
    | cases t sc arms d =>
      simp only [fragE, Bool.and_eq_true] at hf
      have hne : arms ≠ [] := by intro he; simp [he] at hf
      exact pe_cases ih0 hf.1.1.1.1 hf.1.1.2 hf.1.2 hne
    | call t pos callee args =>
      simp only [fragE, Bool.and_eq_true] at hf
      exact pe_call ih hf.1 hf.2
    | ofPlace t pl => exact pe_ofPlace (by simpa [fragE] using hf)
    | arrayLit t es => exact pe_arrayLit ih0 (by simpa [fragE] using hf)
    | arrayRepeat t e k => exact pe_arrayRepeat ih0 (by simpa [fragE] using hf)
    | index t pos arr i chk =>
      simp only [fragE, Bool.and_eq_true] at hf
      exact pe_index ih0 hf.1 hf.2
    | sliceOp t pos op pls args chk => exact pe_sliceOp ih (by simpa [fragE] using hf)
    | intrinsic _ _ _ | prim _ _ _ => simp [fragE] at hf
  · cases st with
    | «let» pos x t mu init => exact ps_let ih0 (by simpa [fragS] using hf)
    | assign pos pl e =>
      cases pl with
      | var t x mode => exact ps_assign ih0 (by simpa [fragS] using hf)
      | index t ppos base idx chk =>
        cases base with
        | var aty x u =>
          simp only [fragS, Bool.and_eq_true] at hf
          exact ps_assign_index ih hf.1 hf.2
        | _ => simp [fragS] at hf
      | const _ _ | field _ _ _ _ _ | sub _ _ _ _ _ _ | records _ _ _ _ _ _
      | variantField _ _ _ _ => simp [fragS] at hf
    | expr pos e => exact ps_expr ih0 (by simpa [fragS] using hf)
    | letTuple pos names init => exact ps_letTuple ih0 (by simpa [fragS] using hf)
    | forRange pos x w lo hi body =>
      cases lo with
      | lit ta a =>
        cases hi with
        | lit tb b =>
          simp only [fragS, Bool.and_eq_true] at hf
          exact ps_forRange ih0 hf.2
        | _ => simp [fragS] at hf
      | _ => simp [fragS] at hf
    | ret _ _ | forChunks _ _ _ _ _ | «while» _ _ _ _ | brk _ => simp [fragS] at hf

theorem all [Unf C sf] (n : Nat) : All C Tot sf G n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact all_zero
    | succ n => exact all_succ (fun k hk => ih k (Nat.lt_succ_of_le hk))

/-! ## Laws -/

/-- The parameters bound, at typed arguments (including fixed-size array parameters `[T; N]`):
each value is related to its variable, and every generated array-length hypothesis evaluates to
`true` at the encoded arguments. -/
theorem bindLawParams_ok [Unf C sf] {p : Program} {what : String} :
    ∀ (qs : List Param) (i0 : Nat) (s s' : St)
    (ps : List (String × RTy)) (hyps : List Tm) (args : List DV),
    CoreSem.hasTys p (qs.map (·.ty)) args = true →
    bindLawParams p what (qs.zipIdx i0) s = .ok ((ps, hyps), s') →
    Step s s' ∧ (NC Tot s → NC Tot s') ∧ s'.userFns = s.userFns ∧ s'.eff = s.eff ∧
    ∀ K A ρ O, (∀ j v, args[j]? = some v → A (i0 + j) = enc K v) →
      KPre s' K → Ext sf O s' → DatasOK p K sf → HelpersOK sf → EnvRel C K A ρ s.env →
      EnvRel C K A (CoreSem.bindArgs qs args ρ) s'.env ∧
      ∀ hy ∈ hyps, ev C A hy = .ok (.bool true) := by
  intro qs
  induction qs with
  | nil =>
    intro i0 s s' ps hyps args hty h
    simp only [List.zipIdx_nil, bindLawParams] at h
    obtain ⟨he, rfl⟩ := pure_ok h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨Step.refl _, id, rfl, rfl, fun K A ρ O _ _ _ _ _ hρ =>
      ⟨by cases args <;> simpa [CoreSem.bindArgs] using hρ, fun _ hh => by simp at hh⟩⟩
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
        have hstep_hh : ∃ (hh : List Tm) (s3 : St) (r : List (String × RTy) × List Tm),
            bindLawParams p what (qs.zipIdx (i0 + 1)) s3 = .ok (r, s') ∧
            ps = (q.name, T) :: r.1 ∧ hyps = hh ++ r.2 ∧
            FnsOnly s2 s3 ∧
            ∀ K A O, A i0 = enc K v → KPre s3 K → Ext sf O s3 → DatasOK p K sf → HelpersOK sf →
              TyOK K T v → ∀ hy ∈ hh, ev C A hy = .ok (.bool true) := by
          cases hq : q.ty with
          | array e k =>
            simp only [hq] at h4 hv
            obtain ⟨⟨d, E⟩, s2a, hle, h5a⟩ := bind_ok h4
            obtain ⟨hs2a, hT, _, _⟩ := listElem_ok hle; subst s2a
            obtain ⟨ltm, s2b, hlenm, h5b⟩ := bind_ok h5a
            simp only [lenTm] at hlenm
            obtain ⟨li, s2c, hli, h5c⟩ := bind_ok hlenm
            obtain ⟨rfl, hs2c⟩ := pure_ok h5c; subst s2c
            obtain ⟨hh0, s2d, h5d, h5e⟩ := bind_ok h5b
            obtain ⟨rfl, hs2d⟩ := pure_ok h5d; subst s2d
            obtain ⟨r, s4, h7, h8⟩ := bind_ok h5e
            obtain ⟨he, hs4⟩ := pure_ok h8; subst hs4
            simp only [Prod.mk.injEq] at he
            obtain ⟨hfn, hmem, -⟩ := helperFn_spec hli
            refine ⟨[Tm.eq (.call li (.var i0)) (u64 k)], s2b, r, h7, he.1, he.2, hfn,
              fun K A O hAi0 hK3 hext3 hdok hhok htyT hy hhy => ?_⟩
            simp only [List.mem_singleton] at hhy; subst hhy
            cases v with
            | seq e0 xs =>
              simp only [CoreSem.hasTy, eraseTyT, Bool.and_eq_true, decide_eq_true_eq] at hv
              have hlen_eq : xs.length = k := hv.1.2
              obtain ⟨hd_eq, -⟩ := listElem_tyok hle htyT (KPre.of_step hfn.step hK3)
                (hext3.of_fp hfn.step.dext hfn.step.fns) hdok
              have hlen := lenFn_eval (C := C) (sf := sf) (d := d) (i := li) hhok
                (helper_in_sf hmem hext3) (encs K xs)
              simp only [ev, denWith, Tm.eq, u64, Tm.bvLit, hAi0, enc, ← hd_eq]
              simp only [Res.bind]
              rw [hlen, encs_length, hlen_eq]
              simp [Op2.eval, Res.ofOption]
            | _ => simp [CoreSem.hasTy, eraseTyT] at hv
          | _ =>
            simp only [hq] at h4
            obtain ⟨hh0, s2d, h5d, h5e⟩ := bind_ok h4
            obtain ⟨rfl, hs2d⟩ := pure_ok h5d; subst s2d
            obtain ⟨r, s4, h7, h8⟩ := bind_ok h5e
            obtain ⟨he, hs4⟩ := pure_ok h8; subst hs4
            simp only [Prod.mk.injEq, List.nil_append] at he
            exact ⟨[], s2, r, h7, he.1, by simp [he.2], ⟨rfl, rfl, rfl, FP.refl _, rfl⟩,
              fun _ _ _ _ _ _ _ _ _ _ hhy => by simp at hhy⟩
        obtain ⟨hh, s3, r, h7, rfl, rfl, hfn23, hhh_ok⟩ := hstep_hh
        obtain ⟨st3, nc3, hu3, hf3, out3⟩ := ihq (i0 + 1) s3 s' r.1 r.2 vs hvs h7
        refine ⟨q1.step.trans ((bindVar_step h3).trans (hfn23.step.trans st3)),
          fun hn => nc3 (hfn23.nc (bindVar_nc h3 (q1.nc hn) rfl)),
          by rw [hu3, hfn23.2.2.2.2, hs2]; exact q1.2.2.1.2.1,
          by rw [hf3, hfn23.2.1, hs2]; exact q1.2.1, ?_⟩
        intro K A ρ O hA hK hext hdok hhok hρ
        have hAi0 : A i0 = enc K v := by simpa using hA 0 v rfl
        have htyT : TyOK K T v :=
          tyOf_tyok' (KPre.of_step ((bindVar_step h3).trans (hfn23.step.trans st3)) hK) hv h1
        have hrel : Rel C K A v ⟨.var i0, T⟩ := ⟨by simp [ev, denWith, hAi0], htyT⟩
        have henv3 : EnvRel C K A (CoreSem.setVar ρ q.name v) s3.env := by
          rw [hfn23.1, hs2]; exact (show EnvRel C K A ρ s1.env by rw [q1.1]; exact hρ).set hrel
        obtain ⟨henv_out, hhyps_out⟩ := out3 K A _ O (fun j w hw => by
          have := hA (j + 1) w (by simpa using hw); rw [← this]; congr 1; omega)
          hK hext hdok hhok henv3
        refine ⟨henv_out, fun hy hhy => ?_⟩
        simp only [List.mem_append] at hhy
        rcases hhy with hhy | hhy
        · exact hhh_ok K A O hAi0 (KPre.of_step st3 hK) (hext.of_fp st3.dext st3.fns) hdok hhok htyT hy hhy
        · exact hhyps_out hy hhy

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
    intro g i _ m' hm vs
    rw [Nat.le_zero.1 hm]; simp [CoreSem.callFnMut]
  | succ m ih =>
    intro g i hgi m' hm
    rcases Nat.lt_or_ge m' (m + 1) with h | h
    · exact ih g i hgi m' (by omega)
    · rw [show m' = m + 1 by omega]
      exact hg g i hgi (by simp) m ih

/-- What `lawM` builds for a law of the fragment, at typed arguments (including fixed-size array
parameters): every generated hypothesis holds, and the claim means what the Core claim means. -/
theorem law_core [Unf C sf] {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G)
    {args : List DV} (hty : CoreSem.hasTys p (l.params.map (·.ty)) args = true) :
    Step s s' ∧ GS C Tot sf p s s' ∧
    ∀ K (A : Env) m O, GP C Tot sf p O s s' K m → (∀ j v, args[j]? = some v → A j = enc K v) →
      (∀ hy ∈ rl.law.hyps, ev C A hy = .ok (.bool true)) ∧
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
  obtain ⟨stp, ncp, hup, hfp, outp⟩ :=
    bindLawParams_ok (C := C) (Tot := Tot) (sf := sf) l.params 0 _ s1 ps hyps args hty h4
  obtain ⟨st, nce, gse, oute⟩ := (all (C := C) (Tot := Tot) (sf := sf) 99999).e { prog := p } l.claim hf hP s1 s1' v he
  have kf0 : KF s { s with env := [], eff := #[] } := KF.of_eq rfl rfl rfl
  have kfe : KF s1' s' := by rw [hs', hs4, hs2]; exact KF.of_eq rfl rfl rfl
  have kfall : KF s s' := kf0.trans (stp.kf.trans (st.kf.trans kfe))
  have hstep : Step s s' := by
    refine ⟨kfall.dext, ⟨[], ?_⟩, kfall.fns⟩
    rw [hs', hs4, hs2]; simp
  refine ⟨hstep,
    GS.transK kf0 (stp.kf.trans (st.kf.trans kfe)) (GS.of_eq rfl)
      (GS.transK stp.kf (st.kf.trans kfe) (GS.of_eq hup) (GS.transK st.kf kfe gse
        (by rw [hs', hs4, hs2]; exact GS.of_eq rfl))),
    fun K A m O hG hA => ?_⟩
  have n0 : NC Tot { s with env := [], eff := #[] } := ⟨by simp, by simp, by simp, hG.q.hw⟩
  have n1 := ncp n0
  obtain ⟨hρ, hhyps⟩ := outp K A [] O (by simpa using hA) (KPre.of_kf (st.kf.trans kfe) hG.q.kpre)
    (hG.q.ext.of_fp (st.kf.trans kfe).dext (st.kf.trans kfe).fns) hG.dok hG.hok (by intro x; simp)
  have hok : allOk C A s1.eff.toList = true := by rw [hfp]; rfl
  have o := oute K A m _ O n1 (hG.sub (kf0.trans stp.kf) kfe) hρ hok
  refine ⟨hhyps, ?_⟩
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
    (∀ j ∈ s.cert, j < s.fns.size) ∧ (∀ e ∈ s.helpers, e.2 < s.fns.size) ∧ s.memo = []

theorem WF.empty : WF {} := ⟨fun g i h => by simp at h, fun j h => by simp at h, fun e h => by simp at h, rfl⟩

/-- **Soundness of the data kernel's translation** on the fragment (including calls, arrays/Buf/Slice
operations, tuple destructuring, indexed assignment, unrolled `for` loops, and fixed-size array law
parameters), in the signature the law is checked in: the signature of a later state `sf` of the
translation, whose callee is the least fixed point of its functions (`cT`), divergence a trap. -/
theorem law_sound {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' sf : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G)
    (hext : Ext sf [] s')
    (hwf : WF s)
    (K : List CTy) (hK : KPre s' K) (hdok : DatasOK p K sf) (hhok : HelpersOK sf)
    (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.law n p l args with
    | .ok b => denWith (cT (sigOf sf)) A rl.law.claim = .ok (.bool b)
    | .trap => denWith (cT (sigOf sf)) A rl.law.claim = .trap
    | .err => True := by
  by_cases hc : l.params.length = args.length ∧ CoreSem.hasTys p (l.params.map (·.ty)) args = true
  · obtain ⟨hstep, hgs, hsem⟩ := law_core (C := cT (sigOf sf)) (Tot := totalIn sf) (sf := sf) h hf hP hc.2
    have hq : GQ (totalIn sf) sf [] s s' K :=
      ⟨fun _ h => absurd h List.not_mem_nil, hext, hK, TP_of_ext hext, hwf.1, hwf.2.2.1, hwf.2.2.2⟩
    have hg' := hgs K [] hq hdok hhok hgood
    have := (hsem K A n [] ⟨hq, callOK_all hg' n, hdok, hhok⟩ hA).2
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
    (h : lawM p l {} = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G)
    (hext : Ext sf [] s')
    (K : List CTy) (hK : KPre s' K)
    (hdok : DatasOK p K sf) (hhok : HelpersOK sf) (args : List DV) (A : Env)
    (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.law n p l args with
    | .ok b => denWith (cT (sigOf sf)) A rl.law.claim = .ok (.bool b)
    | .trap => denWith (cT (sigOf sf)) A rl.law.claim = .trap
    | .err => True :=
  law_sound h hf hP hext WF.empty K hK hdok hhok (fun g i hg => by simp at hg) args A hA n

/-- The same in the kernel's fuel semantics: a `true` or `false` of Core is the kernel's with
enough fuel; where Core traps, no fuel gives the kernel claim a value. -/
theorem law_sound_den {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' sf : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G)
    (hext : Ext sf [] s')
    (hwf : WF s)
    (K : List CTy) (hK : KPre s' K) (hdok : DatasOK p K sf) (hhok : HelpersOK sf)
    (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.law n p l args with
    | .ok b => ∃ fuel, den (sigOf sf) fuel A rl.law.claim = .ok (.bool b)
    | .trap => ∀ fuel v, den (sigOf sf) fuel A rl.law.claim ≠ .ok v
    | .err => True := by
  have hs := law_sound h hf hP hext hwf K hK hdok hhok hgood args A hA n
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
    (h : lawM p l s = .ok (rl, s')) (hf : fragLaw G l = true) (hP : FragG p G)
    (hext : Ext sf [] s')
    (hwf : WF s)
    (K : List CTy) (hK : KPre s' K) (hdok : DatasOK p K sf) (hhok : HelpersOK sf)
    (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (hv : ∀ A, Typed (sigOf sf) A rl.law.tys → (∀ hy ∈ rl.law.hyps, Holds (sigOf sf) A hy) →
      Holds (sigOf sf) A rl.law.claim)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v)
    (htyped : Typed (sigOf sf) A rl.law.tys) (n : Nat) :
    CoreSem.law n p l args ≠ .ok false ∧ CoreSem.law n p l args ≠ .trap := by
  have hs := law_sound h hf hP hext hwf K hK hdok hhok hgood args A hA n
  have hhyps : CoreSem.law n p l args ≠ .err → ∀ hy ∈ rl.law.hyps, Holds (sigOf sf) A hy := by
    intro hne hy hhy
    by_cases hc : l.params.length = args.length ∧ CoreSem.hasTys p (l.params.map (·.ty)) args = true
    · obtain ⟨-, hgs, hsem⟩ := law_core (C := cT (sigOf sf)) (Tot := totalIn sf) (sf := sf) h hf hP hc.2
      have hq : GQ (totalIn sf) sf [] s s' K :=
        ⟨fun _ h => absurd h List.not_mem_nil, hext, hK, TP_of_ext hext, hwf.1, hwf.2.2.1, hwf.2.2.2⟩
      have hg' := hgs K [] hq hdok hhok hgood
      exact cT_ok_den ((hsem K A n [] ⟨hq, callOK_all hg' n, hdok, hhok⟩ hA).1 hy hhy)
    · simp only [CoreSem.law, hc, ite_false] at hne; exact absurd rfl hne
  refine ⟨fun hfalse => ?_, fun htrap => ?_⟩
  · have hh := holds_cT (hv A htyped (hhyps (by rw [hfalse]; simp)))
    rw [hfalse] at hs; rw [hs] at hh; cases hh
  · have hh := holds_cT (hv A htyped (hhyps (by rw [htrap]; simp)))
    rw [htrap] at hs; rw [hs] at hh; cases hh

/-! ### Full CPS fragment (`CoreSem.lawK`): `&mut` calls, early `return`, `break`, `for`, `while` -/

/-- `bindLawParams` preserves `NodupEnv` and `FreshDollar` whenever every parameter name is a user
(non-`$`) identifier. -/
theorem bindLawParams_nodup_fresh {p : Program} {what : String} :
    ∀ (qs : List Param) (i0 : Nat) (s s' : St) (ps : List (String × RTy)) (hyps : List Tm),
    qs.all (fun q => noDollar q.name) = true →
    bindLawParams p what (qs.zipIdx i0) s = .ok ((ps, hyps), s') →
    NodupEnv s → FreshDollar s → NodupEnv s' ∧ FreshDollar s' := by
  intro qs
  induction qs with
  | nil =>
    intro i0 s s' ps hyps _ h hnd hfd
    simp only [List.zipIdx_nil, bindLawParams] at h
    obtain ⟨_, rfl⟩ := pure_ok h
    exact ⟨hnd, hfd⟩
  | cons q qs ihq =>
    intro i0 s s' ps hyps hndq h hnd hfd
    simp only [List.all_cons, Bool.and_eq_true] at hndq
    obtain ⟨hq_nd, hqs_nd⟩ := hndq
    simp only [List.zipIdx_cons, bindLawParams] at h
    split at h
    · obtain ⟨_, _, h1, _⟩ := bind_ok h; exact absurd h1 refuse_ne
    · obtain ⟨T, s1, h1, h2⟩ := bind_ok h
      have q1 := tyOf_q' h1
      obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
      have hnd1 : NodupEnv s1 := by simp only [NodupEnv, q1.1]; exact hnd
      have hfd1 : FreshDollar s1 := by
        intro pr hpr
        have hpr0 : pr ∈ s.env := by rw [← q1.1]; exact hpr
        exact dollarKeyOK_mono (by rw [q1.size]; exact Nat.le_refl _) (.inr (by rw [q1.1]; exact Nat.le_refl _)) (hfd pr hpr0)
      have hnd2 : NodupEnv s2 := nodupEnv_bindVar h3 hnd1
      have hfd2 : FreshDollar s2 := freshDollar_bindVar h3 hnd1 hfd1 (.inl hq_nd)
      have hstep : ∃ s3 r, bindLawParams p what (qs.zipIdx (i0 + 1)) s3 = .ok (r, s') ∧
          s3.env = s2.env ∧ s2.fns.size ≤ s3.fns.size := by
        cases hq : q.ty with
        | array e k =>
          simp only [hq] at h4
          obtain ⟨⟨d, E⟩, s2a, hle, h5a⟩ := bind_ok h4
          obtain ⟨hs2a, -, -, -⟩ := listElem_ok hle; subst s2a
          obtain ⟨ltm, s2b, hlenm, h5b⟩ := bind_ok h5a
          simp only [lenTm] at hlenm
          obtain ⟨li, s2c, hli, h5c⟩ := bind_ok hlenm
          obtain ⟨rfl, hs2c⟩ := pure_ok h5c; subst s2c
          obtain ⟨hh0, s2d, h5d, h5e⟩ := bind_ok h5b
          obtain ⟨rfl, hs2d⟩ := pure_ok h5d; subst s2d
          obtain ⟨r, s4, h7, h8⟩ := bind_ok h5e
          obtain ⟨_, hs4⟩ := pure_ok h8; subst hs4
          obtain ⟨hfn, -, -⟩ := helperFn_spec hli
          exact ⟨s2b, r, h7, hfn.1, hfn.step.fns.size⟩
        | _ =>
          simp only [hq] at h4
          obtain ⟨hh0, s2d, h5d, h5e⟩ := bind_ok h4
          obtain ⟨rfl, hs2d⟩ := pure_ok h5d; subst s2d
          obtain ⟨r, s4, h7, h8⟩ := bind_ok h5e
          obtain ⟨_, hs4⟩ := pure_ok h8; subst hs4
          exact ⟨s2, r, h7, rfl, Nat.le_refl _⟩
      obtain ⟨s3, r, h7, henv3, hF23⟩ := hstep
      have hnd3 : NodupEnv s3 := by simp only [NodupEnv, henv3]; exact hnd2
      have hfd3 : FreshDollar s3 := by
        intro pr hpr
        have hpr2 : pr ∈ s2.env := by rw [← henv3]; exact hpr
        exact dollarKeyOK_mono hF23 (.inr (by rw [henv3]; exact Nat.le_refl _)) (hfd2 pr hpr2)
      exact ihq (i0 + 1) s3 s' r.1 r.2 hqs_nd h7 hnd3 hfd3

/-- What `lawM` builds for any law of the full CPS fragment (`fragKLaw`), including `&mut` calls,
early `return` in callees, `break`, runtime-bound `for` loops, and `while` loops: every generated
hypothesis holds, and the claim matches `CoreSem.evalK`. -/
theorem lawK_core [Unf C sf] {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragKLaw G l = true) (hP : FragG p G)
    {args : List DV} (hty : CoreSem.hasTys p (l.params.map (·.ty)) args = true) :
    Step s s' ∧ GS C Tot sf p s s' ∧
    ∀ K (A : Env) m O, GP C Tot sf p O s s' K m → (∀ j v, args[j]? = some v → A j = enc K v) →
      (∀ hy ∈ rl.law.hyps, ev C A hy = .ok (.bool true)) ∧
      match CoreSem.evalK m p (CoreSem.bindArgs l.params args []) l.claim with
      | .ok (.val (.bool b) _) => ev C A rl.law.claim = .ok (.bool b)
      | .trap => ev C A rl.law.claim = .trap
      | _ => True := by
  simp only [fragKLaw, Bool.and_eq_true] at hf
  obtain ⟨⟨hnd_ps, hfc⟩, hndc⟩ := hf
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
  obtain ⟨stp, ncp, hup, hfp, outp⟩ :=
    bindLawParams_ok (C := C) (Tot := Tot) (sf := sf) l.params 0 _ s1 ps hyps args hty h4
  obtain ⟨hnd1, hfd1⟩ := bindLawParams_nodup_fresh l.params 0 _ s1 ps hyps hnd_ps h4 rfl (fun _ hp => by cases hp)
  have hcx : CtxOK ({ prog := p } : Ctx) := ⟨fun _ hc => by simp at hc, fun _ => rfl⟩
  have hkS : KStruct C Tot sf { prog := p } { resTy := .bool } :=
    ⟨fun _ hc => by simp at hc, fun _ hc => by simp at hc⟩
  let kv_law : TT → M Tm := fun v => do emit (← asBool v)
  have hkvS : KvStruct C Tot sf { prog := p } kv_law := by
    intro v sa sb tm hkv
    obtain ⟨bt, s_b, hab, hem⟩ := bind_ok hkv
    obtain ⟨hsb, _, hbt⟩ := asBool_ok hab; subst s_b; subst hbt
    obtain ⟨rfl, rfl⟩ := emit_ok hem
    refine ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl, ?_⟩
    intro A _ _ _ htr _
    rw [ev_seqs]; split <;> first | exact htr | rfl
  obtain ⟨kf_ek, gs_ek, _, hsem_ek⟩ :=
    (all (C := C) (Tot := Tot) (sf := sf) recFuel).ek { prog := p } l.claim hP hcx hfc hndc
      { resTy := .bool } kv_law s1 s2 claim hkS hkvS h6
  have kf0 : KF s { s with env := [], eff := #[] } := KF.of_eq rfl rfl rfl
  have kfe : KF s2 s' := by rw [hs', hs4]; exact KF.of_eq rfl rfl rfl
  have kfall : KF s s' := kf0.trans (stp.kf.trans (kf_ek.trans kfe))
  have hstep : Step s s' := by
    refine ⟨kfall.dext, ⟨[], ?_⟩, kfall.fns⟩
    rw [hs', hs4]; simp
  refine ⟨hstep,
    GS.transK kf0 (stp.kf.trans (kf_ek.trans kfe)) (GS.of_eq rfl)
      (GS.transK stp.kf (kf_ek.trans kfe) (GS.of_eq hup) (GS.transK kf_ek kfe gs_ek
        (by rw [hs', hs4]; exact GS.of_eq rfl))),
    fun K A m O hG hA => ?_⟩
  have n0 : NC Tot { s with env := [], eff := #[] } := ⟨by simp, by simp, by simp, hG.q.hw⟩
  have n1 := ncp n0
  obtain ⟨hρ, hhyps⟩ := outp K A [] O (by simpa using hA) (KPre.of_kf (kf_ek.trans kfe) hG.q.kpre)
    (hG.q.ext.of_fp (kf_ek.trans kfe).dext (kf_ek.trans kfe).fns) hG.dok hG.hok (by intro x; simp)
  have hok : allOk C A s1.eff.toList = true := by rw [hfp]; rfl
  let RVal : DV → VEnv → Res → Prop := fun dv _ res =>
    match dv with | .bool b => res = .ok (.bool b) | _ => True
  have hkSem : KSem C Tot sf { prog := p } K m { resTy := .bool } [] (fun _ _ _ => True) (fun _ _ => True) :=
    ⟨fun _ hc => by simp at hc, fun _ hc => by simp at hc,
     fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun hc => by cases hc⟩
  have hkvSem : KvSem C Tot sf { prog := p } K m s1.fns.size kv_law RVal := by
    intro v sa sb tm hkv A0 ρ0 O0 _ _ _ _ _ _ _ _ hok0 dv hrel0
    obtain ⟨bt, s_b, hab, hem⟩ := bind_ok hkv
    obtain ⟨hsb, _, hbt⟩ := asBool_ok hab; subst s_b; subst hbt
    obtain ⟨rfl, rfl⟩ := emit_ok hem
    cases dv with
    | bool b =>
      simp only [RVal]
      rw [ev_seqs, ite_eq_left hok0]
      exact (rel_bool.1 hrel0).2
    | _ => trivial
  have hres := hsem_ek K m [] RVal (fun _ _ _ => True) (fun _ _ => True) hkSem hkvSem A
    (CoreSem.bindArgs l.params args []) O n1 hnd1 hfd1 (hG.sub (kf0.trans stp.kf) kfe)
    hρ (fun _ hy => by cases hy) (fun _ hy => by cases hy) hok m (Nat.le_refl m)
  refine ⟨hhyps, ?_⟩
  cases hev : CoreSem.evalK m p (CoreSem.bindArgs l.params args []) l.claim with
  | err => trivial
  | trap => rw [hev] at hres; exact hres
  | ok oc =>
    rw [hev] at hres
    cases oc with
    | val dv _ =>
      cases dv with
      | bool b => exact hres
      | _ => trivial
    | ret _ _ | brk _ => trivial

/-- **Full CPS soundness of the data kernel's translation** (`CoreSem.lawK`), covering `&mut`
state passing, early `return`, `break`, runtime-bound `for` loops, `while` loops (with or without
`decreases` measures), calls, arrays/`Buf`/`Slice`, ADTs, and records. -/
theorem lawK_sound {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' sf : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragKLaw G l = true) (hP : FragG p G)
    (hext : Ext sf [] s')
    (hwf : WF s)
    (K : List CTy) (hK : KPre s' K) (hdok : DatasOK p K sf) (hhok : HelpersOK sf)
    (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.lawK n p l args with
    | .ok b => denWith (cT (sigOf sf)) A rl.law.claim = .ok (.bool b)
    | .trap => denWith (cT (sigOf sf)) A rl.law.claim = .trap
    | .err => True := by
  by_cases hc : l.params.length = args.length ∧ CoreSem.hasTys p (l.params.map (·.ty)) args = true
  · obtain ⟨hstep, hgs, hsem⟩ := lawK_core (C := cT (sigOf sf)) (Tot := totalIn sf) (sf := sf) h hf hP hc.2
    have hq : GQ (totalIn sf) sf [] s s' K :=
      ⟨fun _ h => absurd h List.not_mem_nil, hext, hK, TP_of_ext hext, hwf.1, hwf.2.2.1, hwf.2.2.2⟩
    have hg' := hgs K [] hq hdok hhok hgood
    have := (hsem K A n [] ⟨hq, callOK_all hg' n, hdok, hhok⟩ hA).2
    simp only [CoreSem.lawK, hc, and_self, ite_true]
    cases hev : CoreSem.evalK n p (CoreSem.bindArgs l.params args []) l.claim with
    | err => trivial
    | trap => simp only [hev] at this; exact this
    | ok oc =>
      cases oc with
      | val dv _ => cases dv <;> simp only [hev] at this <;> first | exact this | trivial
      | ret _ _ | brk _ => trivial
  · simp only [CoreSem.lawK, hc, ite_false]

/-- The first CPS law translated (from the empty state): nothing to assume of earlier ones. -/
theorem lawK_sound_first {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s' sf : St}
    (h : lawM p l {} = .ok (rl, s')) (hf : fragKLaw G l = true) (hP : FragG p G)
    (hext : Ext sf [] s')
    (K : List CTy) (hK : KPre s' K)
    (hdok : DatasOK p K sf) (hhok : HelpersOK sf) (args : List DV) (A : Env)
    (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.lawK n p l args with
    | .ok b => denWith (cT (sigOf sf)) A rl.law.claim = .ok (.bool b)
    | .trap => denWith (cT (sigOf sf)) A rl.law.claim = .trap
    | .err => True :=
  lawK_sound h hf hP hext WF.empty K hK hdok hhok (fun g i hg => by simp at hg) args A hA n

/-- Full CPS soundness in the kernel's fuel semantics. -/
theorem lawK_sound_den {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' sf : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragKLaw G l = true) (hP : FragG p G)
    (hext : Ext sf [] s')
    (hwf : WF s)
    (K : List CTy) (hK : KPre s' K) (hdok : DatasOK p K sf) (hhok : HelpersOK sf)
    (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v) (n : Nat) :
    match CoreSem.lawK n p l args with
    | .ok b => ∃ fuel, den (sigOf sf) fuel A rl.law.claim = .ok (.bool b)
    | .trap => ∀ fuel v, den (sigOf sf) fuel A rl.law.claim ≠ .ok v
    | .err => True := by
  have hs := lawK_sound h hf hP hext hwf K hK hdok hhok hgood args A hA n
  cases hl : CoreSem.lawK n p l args with
  | err => trivial
  | ok b => rw [hl] at hs; exact cT_ok_den hs
  | trap =>
    rw [hl] at hs
    intro fuel v hv
    rw [den_cT] at hs
    rcases den_le_lim (sigOf sf) fuel A rl.law.claim with h1 | h1
    · rw [hv] at h1; cases h1
    · rw [← h1, hv] at hs; cases hs

/-- **A proven CPS law holds in Core (`CoreSem.lawK`)**: when the kernel claim holds at every typed
assignment satisfying its hypotheses in the final signature (what `checkLaw_sound` gives a law the
kernel proved), the Core CPS claim never evaluates to `false` and never traps. -/
theorem lawK_valid {p : Program} {l : Clever.Core.Law} {rl : RLaw} {s s' sf : St}
    (h : lawM p l s = .ok (rl, s')) (hf : fragKLaw G l = true) (hP : FragG p G)
    (hext : Ext sf [] s')
    (hwf : WF s)
    (K : List CTy) (hK : KPre s' K) (hdok : DatasOK p K sf) (hhok : HelpersOK sf)
    (hgood : Good (cT (sigOf sf)) sf p K [] s)
    (hv : ∀ A, Typed (sigOf sf) A rl.law.tys → (∀ hy ∈ rl.law.hyps, Holds (sigOf sf) A hy) →
      Holds (sigOf sf) A rl.law.claim)
    (args : List DV) (A : Env) (hA : ∀ j v, args[j]? = some v → A j = enc K v)
    (htyped : Typed (sigOf sf) A rl.law.tys) (n : Nat) :
    CoreSem.lawK n p l args ≠ .ok false ∧ CoreSem.lawK n p l args ≠ .trap := by
  have hs := lawK_sound h hf hP hext hwf K hK hdok hhok hgood args A hA n
  have hhyps : CoreSem.lawK n p l args ≠ .err → ∀ hy ∈ rl.law.hyps, Holds (sigOf sf) A hy := by
    intro hne hy hhy
    by_cases hc : l.params.length = args.length ∧ CoreSem.hasTys p (l.params.map (·.ty)) args = true
    · obtain ⟨-, hgs, hsem⟩ := lawK_core (C := cT (sigOf sf)) (Tot := totalIn sf) (sf := sf) h hf hP hc.2
      have hq : GQ (totalIn sf) sf [] s s' K :=
        ⟨fun _ h => absurd h List.not_mem_nil, hext, hK, TP_of_ext hext, hwf.1, hwf.2.2.1, hwf.2.2.2⟩
      have hg' := hgs K [] hq hdok hhok hgood
      exact cT_ok_den ((hsem K A n [] ⟨hq, callOK_all hg' n, hdok, hhok⟩ hA).1 hy hhy)
    · simp only [CoreSem.lawK, hc, ite_false] at hne; exact absurd rfl hne
  refine ⟨fun hfalse => ?_, fun htrap => ?_⟩
  · have hh := holds_cT (hv A htyped (hhyps (by rw [hfalse]; simp)))
    rw [hfalse] at hs; rw [hs] at hh; cases hh
  · have hh := holds_cT (hv A htyped (hhyps (by rw [htrap]; simp)))
    rw [htrap] at hs; rw [hs] at hh; cases hh

end Clever.Kernel.Rec.FromCoreSound
