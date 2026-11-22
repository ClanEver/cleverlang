import Clever.Kernel.Rec.FromCoreSound.CPSWhile

/-!
# Clever.Kernel.Rec.FromCoreSound.CPSExpr — soundness of `exprK`

Proves `pek_exprK` (`PEK1 C Tot sf G (n + 1) cx e`) for all CPS expressions: fast-path `expr`,
blocks, `if`/`then`/`else`, `when` (`cases`), `&mut`/CPS calls (`callK`), short-circuiting
`&&`/`||`, and general binary operations.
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

/-- Pending effect trap propagates across any `Step`. -/
theorem eff_trap_of_step {s s' : St} (hst : Step s s') {A : Env}
    (hbad : allOk C A s.eff.toList = false) : allOk C A s'.eff.toList = false := by
  obtain ⟨xs, hxs⟩ := hst.eff
  simp only [allOk, hxs, List.all_append]
  simp only [allOk] at hbad
  rw [hbad]; rfl

/-- Filtering `s.env` by key preserves `NodupEnv`. -/
theorem nodupEnv_filter {s : St} (P : String → Bool) (hnd : NodupEnv s) :
    NodupEnv { s with env := s.env.filter fun p => P p.1 } := by
  have hmap : (s.env.filter fun p => P p.1).map (·.1) = (s.env.map (·.1)).filter P := by
    induction s.env with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filter_cons, List.map_cons]
      split <;> simp [ih]
  simp only [NodupEnv, hmap]
  exact nodupStr_filter P hnd

/-- `EnvRel` transfers across lookup-equal Core environments. -/
theorem envRel_of_lookup_eq {K : List CTy} {A : Env} {ρ1 ρ2 : VEnv} {env : List (String × TT)}
    (heq : ∀ x, ρ1.lookup x = ρ2.lookup x) (h : EnvRel C K A ρ1 env) : EnvRel C K A ρ2 env := by
  intro x
  have hx := h x
  rw [heq x] at hx
  exact hx

/-- `CoreSem.evalK m p ρ e ≠ .err` implies `m ≥ 2` (every branch spends fuel before `eval` or `execsK`). -/
theorem evalK_ge_two {p : Program} {m : Nat} {ρ : VEnv} {e : Expr}
    (h : CoreSem.evalK m p ρ e ≠ .err) : 2 ≤ m := by
  match m with
  | 0 => exact absurd rfl h
  | 1 =>
    cases e with
    | block _ _ _ => simp [CoreSem.evalK, CoreSem.execsK, Clever.Kernel.CoreSem.err_bind] at h
    | ite _ _ _ _ => simp [CoreSem.evalK, Clever.Kernel.CoreSem.err_bind] at h
    | cases _ _ _ _ => simp [CoreSem.evalK, Clever.Kernel.CoreSem.err_bind] at h
    | binary _ _ op _ _ =>
      cases op <;> simp [CoreSem.evalK, Clever.Kernel.CoreSem.err_bind] at h
    | lit _ _ | boolLit _ _ | unit _ | var _ _ _ | const _ _ | unary _ _ _ | cast _ _ _
    | unreachable _ | unwrapFail _ _ | tuple _ _ | record _ _ _ | field _ _ _ _ _
    | construct _ _ _ | variantField _ _ _ _ | call _ _ _ _ | ofPlace _ _ | arrayLit _ _
    | arrayRepeat _ _ _ | index _ _ _ _ _ | sliceOp _ _ _ _ _ _ | intrinsic _ _ _ | prim _ _ _ =>
      simp [CoreSem.evalK, CoreSem.eval, Clever.Kernel.CoreSem.err_bind] at h
  | m' + 2 => omega

/-- `pickCond` on the arm conditions built by `exprK` for `.cases` matches `CoreSem.pick`. -/
private theorem pickCond_cases {A : Env} {sc : Tm} {d k : Nat} {X : Val}
    (hsc : ev C A sc = .ok (.tag d k X)) (arms : List CaseArm) :
    pickCond C A (arms.map fun a => match a with
      | .mk vs body =>
        let cond := match vs.map (fun j => Tm.op1 (.isTag j) sc) with
          | [] => Tm.ff
          | c :: cs => cs.foldl Tm.bor c
        (cond, body)) = CoreSem.pick arms k := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | mk vs body =>
      simp only [List.map_cons, pickCond, CoreSem.pick]
      have hcond : ev C A (match vs.map (fun j => Tm.op1 (.isTag j) sc) with
          | [] => Tm.ff | c :: cs => cs.foldl Tm.bor c) = .ok (.bool (vs.contains k)) :=
        ev_armCond hsc vs
      rw [hcond]
      cases hmem : vs.contains k <;> simp [hmem, ih]

/-- Lookup congruence for `CoreSem.restore` when the variable is in `ρ0` and preserved in `ρ1`. -/
theorem lookup_restore_eq_of_dom {ρ0 ρ1 : VEnv} {y : String}
    (h0 : (ρ0.lookup y).isSome = true) (h1 : (ρ1.lookup y).isSome = true) :
    (CoreSem.restore ρ0 ρ1).lookup y = ρ1.lookup y := by
  rw [lookup_restore]
  cases hr0 : ρ0.lookup y with
  | none => rw [hr0] at h0; cases h0
  | some v0 =>
    cases hr1 : ρ1.lookup y with
    | none => rw [hr1] at h1; cases h1
    | some v1 => rfl

/-- `KvSem` only depends on `ρ` via `lookup`, so it automatically lifts to lookup-congruent `RVal`. -/
theorem kvSem_lookup_congr {cx : Ctx} {K : List CTy} {Mf Fmin Fmin' : Nat} {kv : TT → M Tm}
    {RVal : DV → VEnv → Res → Prop} (hF : Fmin ≤ Fmin')
    (hkv : KvSem C Tot sf cx K Mf Fmin kv RVal) :
    KvSem C Tot sf cx K Mf Fmin' kv (fun dv ρ x => ∀ ρ', (∀ z, ρ'.lookup z = ρ.lookup z) → RVal dv ρ' x) := by
  intro v s0 s1 t0 h0 A ρ O hN hnd hfd hF0 hcb hG hρ hsc hok dv hrel ρ' hlu
  exact hkv v s0 s1 t0 h0 A ρ' O hN hnd hfd (Nat.le_trans hF hF0) hcb hG
    (envRel_of_lookup_eq (fun z => (hlu z).symm) hρ)
    (hasScope_of_dom hsc (fun z hz => by rw [hlu z]; exact hz)) hok dv hrel

/-- `CoreSem.restore ρ ρ` has the same lookups as `ρ`. -/
theorem lookup_restore_self (ρ : VEnv) (z : String) : (CoreSem.restore ρ ρ).lookup z = ρ.lookup z := by
  rw [lookup_restore]
  cases h : ρ.lookup z with
  | none => rfl
  | some v => rfl

/-- `fragKArms` + `noDollarArms` unpack to per-arm predicates for `branchesK_ok`. -/
private theorem arms_frag_nodol {arms : List CaseArm} {f : CaseArm → Tm × Expr}
    (hf : fragKArms G arms = true) (hnd : noDollarArms arms = true)
    (hbody : ∀ a, (f a).2 = a.body) :
    ∀ p ∈ arms.map f, fragKE G p.2 = true ∧ noDollarE p.2 = true := by
  induction arms with
  | nil => intro p hp; simp at hp
  | cons a rest ih =>
    cases a with
    | mk vs b =>
      simp only [fragKArms, noDollarArms, Bool.and_eq_true] at hf hnd
      intro p hp
      simp only [List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · rw [hbody]; exact ⟨hf.1, hnd.1⟩
      · exact ih hf.2 hnd.2 p hp'

set_option maxHeartbeats 600000 in
/-- Soundness of `exprK` on the full CPS fragment (`PEK1`). -/
theorem pek_exprK {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) (cx : Ctx) (e : Expr) :
    PEK1 C Tot sf G (n + 1) cx e := by
  have ih0 := ih n (Nat.le_refl n)
  intro hP hcx hfe hnde k kv s s' t hkS hkvS h
  simp only [exprK] at h
  -- Split on the fast path: `!exprK? p e && !(cx.share && ...)`
  have hite_split : ∀ {P : Prop} [Decidable P] {A B : M Tm},
      (if P then A else B) s = .ok (t, s') → (P ∧ A s = .ok (t, s')) ∨ (¬ P ∧ B s = .ok (t, s')) := by
    intro P _ A B h0; by_cases hP0 : P <;> simp [hP0] at h0 ⊢ <;> exact h0
  rcases hite_split h with ⟨hfast, h⟩ | ⟨_, h⟩
  · -- Fast path: `kv (← expr n cx e)`
    have hk_false : exprK? cx.prog e = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfast; exact hfast.1
    have hfe' : fragE G e = true := fragKE_of_not_k.1 e hfe hk_false
    obtain ⟨v, s1, he, hkv⟩ := bind_ok h
    obtain ⟨st1, nc1, gs1, out1⟩ := ih0.e cx e hfe' hP s s1 v he
    obtain ⟨kf2, gs2, htrap2_eff, htrap2_v⟩ := hkvS v s1 s' t hkv
    have hkf : KF s s' := st1.kf.trans kf2
    have hgs : GS C Tot sf cx.prog s s' := GS.transK st1.kf kf2 gs1 gs2
    refine ⟨hkf, hgs, fun A hbad => htrap2_eff A (eff_trap_of_step st1 hbad), ?_⟩
    intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
    have hTP1 : TP Tot s1 := (hG.sub (KF.refl s) kf2).q.tp
    obtain ⟨hN1, hcb1⟩ := nc1 hTP1 hN
    have hnd1 : NodupEnv s1 := (nodupEnv_frag (cx := cx) ih hP n (Nat.le_succ n)).1 e hfe' s s1 v he hnd
    have hlift := evalK_lift_frag (p := cx.prog) (G := G) (n := m) (ρ := ρ) hfe'
    have hout := out1 K A m ρ O hN ((hG.sub (KF.refl s) kf2).mono hm) hρ hok
    cases hk_ev : CoreSem.evalK m cx.prog ρ e with
    | err => trivial
    | trap =>
      rw [hk_ev] at hlift
      rw [hlift] at hout
      simp only [OutK]
      rcases hout with hbad | ⟨htrap, hmf⟩
      · exact htrap2_eff A hbad
      · exact htrap2_v A hG.q.tp hN1 hcb1 htrap hmf
    | ok out =>
      rw [hk_ev] at hlift
      cases out with
      | ret _ _ | brk _ => exact hlift.elim
      | val dv ρ' =>
        obtain ⟨ρ'', hev_e, hlu_eq⟩ := hlift
        rw [hev_e] at hout
        obtain ⟨hok1, hrel1, hEnv1⟩ := hout
        have hEnv1' : EnvRel C K A ρ' s1.env := envRel_of_lookup_eq hlu_eq hEnv1
        have hdom_eq : ∀ z, (ρ'.lookup z).isSome = (ρ.lookup z).isSome := by
          intro z; rw [← hlu_eq z]; exact (eval_dom_eq cx.prog m).1 ρ e dv ρ'' hev_e z
        have hdol_pres : ∀ z, noDollar z = false → ρ'.lookup z = ρ.lookup z := by
          intro z hz
          have h1 := (noDollar_envEq_core cx.prog m).1 ρ ρ e (EnvEq.refl _) hnde
          rw [hev_e] at h1
          rw [← hlu_eq z]; exact h1.2.2 z hz
        have hfd1 : FreshDollar s1 :=
          freshDollar_of_envRel hnd hnd1 hfd st1.kf.fns.size hρ hEnv1' (fun z hz => by rw [hdom_eq z]; exact hz) hdol_pres
        have hsc_m1 : HasScope cx.muts ρ' := hasScope_of_dom hsc_m (fun z hz => by rw [hdom_eq z]; exact hz)
        exact hkvSem v s1 s' t hkv A ρ' O hN1 hnd1 hfd1 st1.kf.fns.size hcb1
          (hG.sub st1.kf (KF.refl s')) hEnv1' hsc_m1 hok1 dv hrel1
  · -- Non-fast path: match on `e`
    cases e with
    | block t_b ss result =>
      simp only [fragKE, noDollarE, Bool.and_eq_true] at hfe hnde
      obtain ⟨hfss, hfr⟩ := hfe; obtain ⟨hndss, hndr⟩ := hnde
      obtain ⟨st0, s0, hg0, h1⟩ := bind_ok h
      obtain ⟨hst0, hs0⟩ := get_ok hg0; rw [hst0, hs0] at h1
      let names := s.env.map (·.1)
      let kv_r : TT → M Tm := fun v => do restoreScope names; kv v
      have hkv_rS : KvStruct C Tot sf cx kv_r := by
        intro v sa sb t0 h0
        obtain ⟨_, sa1, hrs, hkv0⟩ := bind_ok h0; have hsa1 := restoreScope_ok hrs
        obtain ⟨kf0, gs0, ht_eff, ht_v⟩ := hkvS v sa1 sb t0 hkv0
        have kfa : KF sa sa1 := by rw [hsa1]; exact KF.of_eq rfl rfl rfl
        have gsa : GS C Tot sf cx.prog sa sa1 := by rw [hsa1]; exact GS.of_eq rfl
        refine ⟨kfa.trans kf0, GS.transK kfa kf0 gsa gs0,
          fun A hbad => ht_eff A (by rw [hsa1]; exact hbad),
          fun A hTP hNa hcb htr hmf => ht_v A hTP
            ⟨fun p hp => by rw [hsa1] at hp ⊢; exact hNa.1 p (List.mem_filter.1 hp).1,
             by rw [hsa1]; exact hNa.2.1, by rw [hsa1]; exact hNa.2.2.1, by rw [hsa1]; exact hNa.2.2.2⟩
            (by rw [hsa1]; exact hcb) htr hmf⟩
      let next_r : M Tm := exprK n cx k result kv_r
      have hnext_rS : NextStruct C Tot sf cx next_r := by
        intro sa sb t0 h0
        obtain ⟨kf0, gs0, htr, _⟩ := ih0.ek cx result hP hcx hfr hndr k kv_r sa sb t0 hkS hkv_rS h0
        exact ⟨kf0, gs0, htr⟩
      obtain ⟨kf_all, gs_all, htrap_all, hsem_ss⟩ := ih0.sk cx ss hP hcx hfss hndss k next_r s s' t hkS hnext_rS h1
      refine ⟨kf_all, gs_all, htrap_all, ?_⟩
      intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
      cases m with
      | zero => simp [CoreSem.evalK, OutK]
      | succ m' =>
        simp only [CoreSem.evalK]
        have hdom_ρ : ∀ z, (ρ.lookup z).isSome = true ↔ z ∈ names := fun z => by
          rw [envRel_dom_iff hρ]; exact env_mem_map_iff_lookup.symm
        have hNextSem : NextSem C Tot sf cx K M s.fns.size next_r
            (fun ρ1 res =>
              (∀ z, (ρ.lookup z).isSome = true → (ρ1.lookup z).isSome = true) →
              OutK (fun dv ρ2 x => RVal dv (CoreSem.restore ρ ρ2) x)
                   (fun dv ρ2 x => RRet dv (CoreSem.restore ρ ρ2) x)
                   (fun ρ2 x => RBrk (CoreSem.restore ρ ρ2) x)
                   (CoreSem.evalK m' cx.prog ρ1 result) res) := by
          intro sa sb t_r h_r Ar ρ1 Or hNa hnda hfda hFa hGPa hρa hsca hoka hdom1
          obtain ⟨-, -, -, hsem_r⟩ := ih0.ek cx result hP hcx hfr hndr k kv_r sa sb t_r hkS hkv_rS h_r
          have hkv_rSem : KvSem C Tot sf cx K M sa.fns.size kv_r
              (fun dv ρ2 x => (∀ z, (ρ.lookup z).isSome = true → (ρ2.lookup z).isSome = true) →
                RVal dv (CoreSem.restore ρ ρ2) x) := by
            intro v s0 s1 t0 h0 A0 ρ2 O0 hN0 hnd0 hfd0 hF0 hcb0 hG0 hρ0 hsc0 hok0 dv hrel hdom2
            obtain ⟨_, s0a, hrs, hkv0⟩ := bind_ok h0; have hs0a := restoreScope_ok hrs
            have hsub0 : ∀ z ∈ s.env.map (·.1), z ∈ s0.env.map (·.1) := by
              intro z hz
              have h1 := hdom2 z ((hdom_ρ z).2 hz)
              rw [envRel_dom_iff hρ0] at h1; exact env_mem_map_iff_lookup.2 h1
            have hEnv_rs : EnvRel C K A0 (CoreSem.restore ρ ρ2) s0a.env := by
              rw [hs0a]
              exact envRel_restoreScope_dom (envRel_dom_iff hρ) hρ0 hdom2
            have hN_rs : NC Tot s0a := by
              rw [hs0a]
              exact ⟨fun p hp => hN0.1 p (List.mem_filter.1 hp).1, hN0.2.1, hN0.2.2.1, hN0.2.2.2⟩
            have hnd_rs : NodupEnv s0a := by
              rw [hs0a]; exact nodupEnv_filter (fun n => (s.env.map (·.1)).contains n) hnd0
            have hfd_rs : FreshDollar s0a := by
              rw [hs0a]; exact freshDollar_restoreScope hnd hnd0 hfd (Nat.le_trans hFa hF0) hsub0
            have hsc_rs : HasScope cx.muts (CoreSem.restore ρ ρ2) :=
              hasScope_of_dom hsc_m (fun z hz => by simp [lookup_restore_isSome, hz])
            have kfa : KF s0 s0a := by rw [hs0a]; exact KF.of_eq rfl rfl rfl
            exact hkvSem v s0a s1 t0 hkv0 A0 (CoreSem.restore ρ ρ2) O0 hN_rs hnd_rs hfd_rs
              (by rw [hs0a]; exact Nat.le_trans hFa hF0) (by rw [hs0a]; exact hcb0)
              (hG0.sub kfa (KF.refl s1)) hEnv_rs hsc_rs (by rw [hs0a]; exact hok0) dv hrel
          have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b hdom1
          have hres := hsem_r K M brkNames _ RRet RBrk hkSem hkv_rSem Ar ρ1 Or hNa hnda hfda hGPa
            hρa hsca hsc_b1 hoka m' (by omega)
          cases hrk : CoreSem.evalK m' cx.prog ρ1 result with
          | err => trivial
          | trap => rw [hrk] at hres; exact hres
          | ok o2 =>
            rw [hrk] at hres
            have hdom2 := (evalK_dom_core cx.prog m').1 ρ1 result o2 hrk
            cases o2 with
            | val dv ρ2 =>
              exact hres (fun z hz => by rw [hdom2 z]; exact hdom1 z hz)
            | ret dv ρ2 =>
              exact hkSem.2.2.1 dv ρ2 (CoreSem.restore ρ ρ2) _
                (fun y hy => (lookup_restore_eq_of_dom (hsc_m y hy) (hdom2 y (hdom1 y (hsc_m y hy)))).symm) hres
            | brk ρ2 =>
              exact hkSem.2.2.2.1 ρ2 (CoreSem.restore ρ ρ2) _
                (fun y hy => (lookup_restore_eq_of_dom (hsc_b y hy) (hdom2 y (hdom1 y (hsc_b y hy)))).symm) hres
        have hss_res := hsem_ss K M brkNames _ RRet RBrk hkSem hNextSem A ρ O hN hnd hfd hG
          hρ hsc_m hsc_b hok m' (by omega)
        cases hsk : CoreSem.execsK m' cx.prog ρ ss with
        | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
        | trap => rw [hsk] at hss_res; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hss_res
        | ok o1 =>
          rw [hsk] at hss_res
          have hdom1 := (evalK_dom_core cx.prog m').2.1 ρ ss o1 hsk
          cases o1 with
          | val _ ρ1 =>
            simp only [Clever.Kernel.CoreSem.ok_bind]
            have h2 := hss_res hdom1
            cases hrk : CoreSem.evalK m' cx.prog ρ1 result with
            | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
            | trap => rw [hrk] at h2; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using h2
            | ok o2 =>
              rw [hrk] at h2
              cases o2 <;> simpa [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK] using h2
          | ret dv ρ1 =>
            simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
            exact hkSem.2.2.1 dv ρ1 (CoreSem.restore ρ ρ1) _
              (fun y hy => (lookup_restore_eq_of_dom (hsc_m y hy) (hdom1 y (hsc_m y hy))).symm) hss_res
          | brk ρ1 =>
            simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
            exact hkSem.2.2.2.1 ρ1 (CoreSem.restore ρ ρ1) _
              (fun y hy => (lookup_restore_eq_of_dom (hsc_b y hy) (hdom1 y (hsc_b y hy))).symm) hss_res
    | ite t_i c a b =>
      simp only [fragKE, noDollarE, Bool.and_eq_true] at hfe hnde
      obtain ⟨⟨hfc, hfa⟩, hfb⟩ := hfe; obtain ⟨⟨hndc, hnda⟩, hndb⟩ := hnde
      obtain ⟨T, s1, hty, h1⟩ := bind_ok h
      have hq1 := tyOf_q' hty
      let kv_c : TT → M Tm := fun cv => do branchesK n cx k T [(← asBool cv, a)] (some b) kv
      have harms_f : ∀ {ct : Tm}, ∀ p ∈ [(ct, a)], fragKE G p.2 = true ∧ noDollarE p.2 = true := by
        intro ct p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hfa, hnda⟩
      have hdflt_f : ∀ d, some b = some d → fragKE G d = true ∧ noDollarE d = true := by
        intro d hd; simp only [Option.some.injEq] at hd; subst hd; exact ⟨hfb, hndb⟩
      have hkv_cS : KvStruct C Tot sf cx kv_c := by
        intro cv sa sb t0 h0
        obtain ⟨ct, sa1, hasB, hbr⟩ := bind_ok h0
        obtain ⟨hsa1, -, hct⟩ := asBool_ok hasB; subst sa1; subst hct
        cases n with
        | zero => simp only [branchesK] at hbr; exact absurd hbr tooDeep_ne
        | succ n' =>
          obtain ⟨kf0, gs0, htr_eff, htr_c, _⟩ :=
            branchesK_ok (ih n' (Nat.le_succ n')) hP hcx harms_f hdflt_f hkS hkvS hbr
          exact ⟨kf0, gs0, htr_eff, fun A _ _ _ htr _ => htr_c A cv.tm a rfl htr⟩
      obtain ⟨kf1, gs1, htrap1, hsem_c⟩ :=
        ih0.ek cx c hP hcx (fragE_to_fragKE.1 c hfc) hndc k kv_c s1 s' t hkS hkv_cS h1
      refine ⟨hq1.step.kf.trans kf1, GS.transK hq1.step.kf kf1 hq1.gs gs1,
        fun A hbad => htrap1 A (by rw [hq1.2.1]; exact hbad), ?_⟩
      intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
      cases m with
      | zero => simp [CoreSem.evalK, OutK]
      | succ m' =>
        simp only [CoreSem.evalK]
        have hkv_cSem : KvSem C Tot sf cx K M s1.fns.size kv_c
            (fun cvVal ρ1 res =>
              HasScope brkNames ρ1 →
              match cvVal with
              | .bool true => OutK (fun dv ρ2 x => RVal dv (CoreSem.restore ρ1 ρ2) x)
                  (fun dv ρ2 x => RRet dv (CoreSem.restore ρ1 ρ2) x)
                  (fun ρ2 x => RBrk (CoreSem.restore ρ1 ρ2) x)
                  (CoreSem.evalK m' cx.prog ρ1 a) res
              | .bool false => OutK (fun dv ρ2 x => RVal dv (CoreSem.restore ρ1 ρ2) x)
                  (fun dv ρ2 x => RRet dv (CoreSem.restore ρ1 ρ2) x)
                  (fun ρ2 x => RBrk (CoreSem.restore ρ1 ρ2) x)
                  (CoreSem.evalK m' cx.prog ρ1 b) res
              | _ => True) := by
          intro cv sa sb t0 h0 A0 ρ1 O0 hN0 hnd0 hfd0 hF0 hcb0 hG0 hρ0 hsc0 hok0 cvVal hrel0 hsc_b1
          obtain ⟨ct, sa1, hasB, hbr⟩ := bind_ok h0
          obtain ⟨hsa1, -, hct⟩ := asBool_ok hasB; subst sa1; subst hct
          cases n with
          | zero => simp only [branchesK] at hbr; exact absurd hbr tooDeep_ne
          | succ n' =>
            obtain ⟨-, -, -, -, hbr_sem⟩ := branchesK_ok (ih n' (Nat.le_succ n')) hP hcx harms_f hdflt_f hkS hkvS hbr
            cases cvVal with
            | bool bv =>
              have hcv_ev : ev C A0 cv.tm = .ok (.bool bv) := (rel_bool.1 hrel0).2
              have hkv_lift : KvSem C Tot sf cx K M sa.fns.size kv RVal :=
                fun v s0 s1' t1 hkv1 A1 ρ2 O1 hN1 hnd1 hfd1 hF1 =>
                  hkvSem v s0 s1' t1 hkv1 A1 ρ2 O1 hN1 hnd1 hfd1 (Nat.le_trans (by rw [← hq1.size]; exact hF0) hF1)
              have hres := hbr_sem K M brkNames RVal RRet RBrk hkSem hkv_lift A0 ρ1 O0 hN0 hnd0 hfd0 hG0
                hρ0 hsc0 hsc_b1 hok0
                (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨bv, hcv_ev⟩)
                m' (by omega)
              cases bv with
              | true =>
                have hp : pickCond C A0 [(cv.tm, a)] = some a := by simp [pickCond, hcv_ev]
                rw [hp] at hres; dsimp only at hres
                cases ha_ev : CoreSem.evalK m' cx.prog ρ1 a with
                | err => trivial
                | trap => rw [ha_ev] at hres; exact hres
                | ok oa =>
                  rw [ha_ev] at hres
                  have hdom_a := (evalK_dom_core cx.prog m').1 ρ1 a oa ha_ev
                  cases oa with
                  | val dv ρ2 => exact hres
                  | ret dv ρ2 =>
                    exact hkSem.2.2.1 dv ρ2 (CoreSem.restore ρ1 ρ2) _
                      (fun y hy => (lookup_restore_eq_of_dom (hsc0 y hy) (hdom_a y (hsc0 y hy))).symm) hres
                  | brk ρ2 =>
                    exact hkSem.2.2.2.1 ρ2 (CoreSem.restore ρ1 ρ2) _
                      (fun y hy => (lookup_restore_eq_of_dom (hsc_b1 y hy) (hdom_a y (hsc_b1 y hy))).symm) hres
              | false =>
                have hp : pickCond C A0 [(cv.tm, a)] = none := by simp [pickCond, hcv_ev]
                rw [hp] at hres; dsimp only at hres
                cases hb_ev : CoreSem.evalK m' cx.prog ρ1 b with
                | err => trivial
                | trap => rw [hb_ev] at hres; exact hres
                | ok ob =>
                  rw [hb_ev] at hres
                  have hdom_b := (evalK_dom_core cx.prog m').1 ρ1 b ob hb_ev
                  cases ob with
                  | val dv ρ2 => exact hres
                  | ret dv ρ2 =>
                    exact hkSem.2.2.1 dv ρ2 (CoreSem.restore ρ1 ρ2) _
                      (fun y hy => (lookup_restore_eq_of_dom (hsc0 y hy) (hdom_b y (hsc0 y hy))).symm) hres
                  | brk ρ2 =>
                    exact hkSem.2.2.2.1 ρ2 (CoreSem.restore ρ1 ρ2) _
                      (fun y hy => (lookup_restore_eq_of_dom (hsc_b1 y hy) (hdom_b y (hsc_b1 y hy))).symm) hres
            | _ => trivial
        have hN1 : NC Tot s1 := hq1.nc hN
        have hnd1 : NodupEnv s1 := by simp only [NodupEnv, hq1.1]; exact hnd
        have hfd1 : FreshDollar s1 := by simp only [FreshDollar, hq1.1, hq1.size]; exact hfd
        have hc_res := hsem_c K M brkNames _ RRet RBrk hkSem hkv_cSem A ρ O hN1 hnd1 hfd1
          (hG.sub hq1.step.kf (KF.refl s')) (by rw [hq1.1]; exact hρ) hsc_m hsc_b (by rw [hq1.2.1]; exact hok)
          m' (by omega)
        cases hck : CoreSem.evalK m' cx.prog ρ c with
        | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
        | trap => rw [hck] at hc_res; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hc_res
        | ok oc =>
          rw [hck] at hc_res
          have hdom_c := (evalK_dom_core cx.prog m').1 ρ c oc hck
          cases oc with
          | ret dv ρ1 => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hc_res
          | brk ρ1 => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hc_res
          | val cvVal ρ1 =>
            have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom_c z]; exact hz)
            have h2 := hc_res hsc_b1
            cases cvVal with
            | bool bv =>
              cases bv with
              | true =>
                simp only [Clever.Kernel.CoreSem.ok_bind]
                cases ha_ev : CoreSem.evalK m' cx.prog ρ1 a with
                | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                | trap => rw [ha_ev] at h2; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using h2
                | ok oa => rw [ha_ev] at h2; cases oa <;> simpa [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK] using h2
              | false =>
                simp only [Clever.Kernel.CoreSem.ok_bind]
                cases hb_ev : CoreSem.evalK m' cx.prog ρ1 b with
                | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                | trap => rw [hb_ev] at h2; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using h2
                | ok ob => rw [hb_ev] at h2; cases ob <;> simpa [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK] using h2
            | _ => simp [Clever.Kernel.CoreSem.ok_bind, OutK]
    | cases t_c scrut arms dflt =>
      simp only [fragKE, noDollarE, Bool.and_eq_true, Bool.not_eq_true'] at hfe hnde
      obtain ⟨⟨⟨⟨hfsc, hnotcall⟩, hfarms⟩, hfdflt⟩, hne_arms⟩ := hfe
      obtain ⟨⟨hndsc, hndarms⟩, hnddflt⟩ := hnde
      have hsc_notk : exprK? cx.prog scrut = false := frag_k G cx.prog scrut hfsc
      simp only [hsc_notk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨sc, s1, hsc, h1⟩ := bind_ok h
      obtain ⟨_, s2, hrec, h2⟩ := bind_ok h1
      obtain ⟨T, s3, hty, h3⟩ := bind_ok h2
      rw [if_neg (by intro hc; simp only [Bool.and_eq_true] at hc; cases scrut <;> simp at hc hnotcall)] at h3
      obtain ⟨st1, nc1, gs1, out1⟩ := ih0.e cx scrut hfsc hP s s1 sc hsc
      have hrec_eq := record_fns hrec
      have hq3 := tyOf_q' hty
      have harms_fn : ∀ p ∈ arms.map (fun a => match a with
          | .mk vs body => (match vs.map (fun k => Tm.op1 (.isTag k) sc.tm) with | [] => Tm.ff | c :: cs => cs.foldl Tm.bor c, body)),
          fragKE G p.2 = true ∧ noDollarE p.2 = true :=
        arms_frag_nodol hfarms hndarms (fun a => by cases a; rfl)
      have hdflt_fn : ∀ d, dflt = some d → fragKE G d = true ∧ noDollarE d = true := by
        intro d hd; subst hd; exact ⟨hfdflt, hnddflt⟩
      cases n with
      | zero => simp only [branchesK] at h3; exact absurd h3 tooDeep_ne
      | succ n' =>
      obtain ⟨kf4, gs4, htrap4, -, hbr_sem⟩ := branchesK_ok (ih n' (Nat.le_succ n')) hP hcx harms_fn hdflt_fn hkS hkvS h3
      have kf12 : KF s1 s2 := KF.of_eq hrec_eq.2.2.1 hrec_eq.1 hrec_eq.2.1 hrec_eq.2.2.2.2.1 hrec_eq.2.2.2.2.2.1 hrec_eq.2.2.2.2.2.2
      have gs12 : GS C Tot sf cx.prog s1 s2 := GS.of_eq hrec_eq.2.1
      have kf03 : KF s s3 := st1.kf.trans (kf12.trans hq3.step.kf)
      have gs03 : GS C Tot sf cx.prog s s3 :=
        GS.transK st1.kf (kf12.trans hq3.step.kf) gs1 (GS.transK kf12 hq3.step.kf gs12 hq3.gs)
      have htrap03 : ∀ A, allOk C A s.eff.toList = false → allOk C A s3.eff.toList = false := by
        intro A hbad
        rw [hq3.2.1]
        have hbad1 := eff_trap_of_step st1 hbad
        rcases record_ok hrec with ⟨hr, _⟩ | ⟨hr, _⟩
        · rw [hr, allOk_push, hbad1]; rfl
        · rw [hr]; exact hbad1
      refine ⟨kf03.trans kf4, GS.transK kf03 kf4 gs03 gs4, fun A hbad => htrap4 A (htrap03 A hbad), ?_⟩
      intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
      cases m with
      | zero => simp [CoreSem.evalK, OutK]
      | succ m' =>
        simp only [CoreSem.evalK]
        have hTP1 : TP Tot s1 := (hG.sub (KF.refl s) (kf12.trans (hq3.step.kf.trans kf4))).q.tp
        obtain ⟨hN1, hcb1⟩ := nc1 hTP1 hN
        have hN2 : NC Tot s2 := record_nc hrec hTP1 hN1 hcb1
        have hN3 : NC Tot s3 := hq3.nc hN2
        have hnd1 : NodupEnv s1 := (nodupEnv_frag (cx := cx) ih hP (n' + 1) (Nat.le_succ (n' + 1))).1 scrut hfsc s s1 sc hsc hnd
        have hnd3 : NodupEnv s3 := by simp only [NodupEnv, hq3.1, hrec_eq.2.2.2.1]; exact hnd1
        have hlift := evalK_lift_frag (p := cx.prog) (G := G) (n := m') (ρ := ρ) hfsc
        have hout := out1 K A m' ρ O hN
          ((hG.sub (KF.refl s) (kf12.trans (hq3.step.kf.trans kf4))).mono (by omega)) hρ hok
        cases hsk : CoreSem.evalK m' cx.prog ρ scrut with
        | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
        | trap =>
          rw [hsk] at hlift
          rw [hlift] at hout
          simp only [Clever.Kernel.CoreSem.trap_bind, OutK]
          apply htrap4 A
          rw [hq3.2.1, allOk_record hrec hTP1 hcb1]
          rcases hout with hbad | ⟨htr, hmf⟩
          · rw [hbad]; rfl
          · rw [htr, hmf]; simp [okR]
        | ok osc =>
          rw [hsk] at hlift
          cases osc with
          | ret _ _ | brk _ => exact hlift.elim
          | val dvsc ρ1 =>
            obtain ⟨ρ1', hev_sc, hlu1⟩ := hlift
            rw [hev_sc] at hout
            obtain ⟨hok1, hrel1, hEnv1⟩ := hout
            have hEnv1' : EnvRel C K A ρ1 s1.env := envRel_of_lookup_eq hlu1 hEnv1
            have hdom1_eq : ∀ z, (ρ1.lookup z).isSome = (ρ.lookup z).isSome := by
              intro z; rw [← hlu1 z]; exact (eval_dom_eq cx.prog m').1 ρ scrut dvsc ρ1' hev_sc z
            have hdol1 : ∀ z, noDollar z = false → ρ1.lookup z = ρ.lookup z := by
              intro z hz
              have h1 := (noDollar_envEq_core cx.prog m').1 ρ ρ scrut (EnvEq.refl _) hndsc
              rw [hev_sc] at h1; rw [← hlu1 z]; exact h1.2.2 z hz
            have hfd1 : FreshDollar s1 :=
              freshDollar_of_envRel hnd hnd1 hfd st1.kf.fns.size hρ hEnv1' (fun z hz => by rw [hdom1_eq z]; exact hz) hdol1
            have hfd3 : FreshDollar s3 := by
              simp only [FreshDollar, hq3.1, hrec_eq.2.2.2.1, hq3.size, hrec_eq.1]; exact hfd1
            have hsc_m1 : HasScope cx.muts ρ1 := hasScope_of_dom hsc_m (fun z hz => by rw [hdom1_eq z]; exact hz)
            have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom1_eq z]; exact hz)
            have hok3 : allOk C A s3.eff.toList = true := by
              rw [hq3.2.1, allOk_record hrec hTP1 hcb1, hok1, hrel1.1]; rfl
            cases dvsc with
            | vnt dn kvnt flds =>
              have hsc_ev : ∃ d X, ev C A sc.tm = .ok (.tag d kvnt X) := by
                have h1 := hrel1.1
                simp only [enc] at h1
                exact ⟨_, _, h1⟩
              obtain ⟨d_v, X_v, hsc_tag⟩ := hsc_ev
              have hkv_lift : KvSem C Tot sf cx K M s3.fns.size kv RVal :=
                fun v s0 s1' t1 hkv1 A1 ρ2 O1 hN0 hnd0 hfd0 hF0 =>
                  hkvSem v s0 s1' t1 hkv1 A1 ρ2 O1 hN0 hnd0 hfd0 (Nat.le_trans kf03.fns.size hF0)
              have hconds_ok : ∀ p ∈ arms.map (fun a => match a with
                  | .mk vs body => (match vs.map (fun k => Tm.op1 (.isTag k) sc.tm) with | [] => Tm.ff | c :: cs => cs.foldl Tm.bor c, body)),
                  ∃ bv : Bool, ev C A p.1 = .ok (.bool bv) := by
                intro p hp
                obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
                cases a with
                | mk vs body => exact ⟨vs.contains kvnt, ev_armCond hsc_tag vs⟩
              have hres := hbr_sem K M brkNames RVal RRet RBrk hkSem hkv_lift A ρ1 O hN3 hnd3 hfd3
                (hG.sub kf03 (KF.refl s')) (by rw [hq3.1, hrec_eq.2.2.2.1]; exact hEnv1') hsc_m1 hsc_b1 hok3 hconds_ok m' (by omega)
              rw [pickCond_cases hsc_tag arms] at hres
              simp only [Clever.Kernel.CoreSem.ok_bind]
              cases hpk : CoreSem.pick arms kvnt with
              | some body =>
                rw [hpk] at hres; dsimp only at hres ⊢
                cases hb_ev : CoreSem.evalK m' cx.prog ρ1 body with
                | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                | trap => rw [hb_ev] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
                | ok ob =>
                  rw [hb_ev] at hres
                  have hdom_b := (evalK_dom_core cx.prog m').1 ρ1 body ob hb_ev
                  cases ob with
                  | val dv ρ2 => simpa [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK] using hres
                  | ret dv ρ2 =>
                    simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
                    exact hkSem.2.2.1 dv ρ2 (CoreSem.restore ρ1 ρ2) _
                      (fun y hy => (lookup_restore_eq_of_dom (hsc_m1 y hy) (hdom_b y (hsc_m1 y hy))).symm) hres
                  | brk ρ2 =>
                    simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
                    exact hkSem.2.2.2.1 ρ2 (CoreSem.restore ρ1 ρ2) _
                      (fun y hy => (lookup_restore_eq_of_dom (hsc_b1 y hy) (hdom_b y (hsc_b1 y hy))).symm) hres
              | none =>
                rw [hpk] at hres; dsimp only at hres ⊢
                cases dflt with
                | none => simp [OutK]
                | some d =>
                  dsimp only at hres ⊢
                  cases hd_ev : CoreSem.evalK m' cx.prog ρ1 d with
                  | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                  | trap => rw [hd_ev] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
                  | ok od =>
                    rw [hd_ev] at hres
                    have hdom_d := (evalK_dom_core cx.prog m').1 ρ1 d od hd_ev
                    cases od with
                    | val dv ρ2 => simpa [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK] using hres
                    | ret dv ρ2 =>
                      simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
                      exact hkSem.2.2.1 dv ρ2 (CoreSem.restore ρ1 ρ2) _
                        (fun y hy => (lookup_restore_eq_of_dom (hsc_m1 y hy) (hdom_d y (hsc_m1 y hy))).symm) hres
                    | brk ρ2 =>
                      simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
                      exact hkSem.2.2.2.1 ρ2 (CoreSem.restore ρ1 ρ2) _
                        (fun y hy => (lookup_restore_eq_of_dom (hsc_b1 y hy) (hdom_d y (hsc_b1 y hy))).symm) hres
            | _ => simp [Clever.Kernel.CoreSem.ok_bind, OutK]
    | call t_c pos callee args =>
      simp only [fragKE, noDollarE, Bool.and_eq_true] at hfe hnde
      obtain ⟨hg, hfa⟩ := hfe
      rcases hite_split h with ⟨_, href⟩ | ⟨_, hcall⟩
      · obtain ⟨_, _, hr, _⟩ := bind_ok href; exact absurd hr refuse_ne
      cases n with
      | zero => simp only [callK] at hcall; exact absurd hcall tooDeep_ne
      | succ n' =>
      obtain ⟨kf1, gs1, htr1, hsem1⟩ := callK_ok (fun k hk => ih k (Nat.le_succ_of_le hk)) hP hcx hg hfa hnde hkvS hcall
      refine ⟨kf1, gs1, htr1, fun K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm => ?_⟩
      have hres := hsem1 K M RVal hkvSem A ρ O hN hnd hfd hG hρ hsc_m hok m hm
      have heq_call : CoreSem.evalK m cx.prog ρ (.call t_c pos callee args) =
          CoreSem.evalK m cx.prog ρ (.call .unit {} callee args) := by
        cases m with
        | zero => rfl
        | succ m' => cases m' <;> simp [CoreSem.evalK, CoreSem.eval]
      rw [heq_call]
      cases hck : CoreSem.evalK m cx.prog ρ (.call .unit {} callee args) with
      | err => trivial
      | trap => rw [hck] at hres; exact hres
      | ok o => rw [hck] at hres; cases o with | val _ _ => exact hres | ret _ _ => exact hres.elim | brk _ => exact hres.elim
    | binary t_b pos op l r =>
      by_cases hao : (op == .and || op == .or) = true
      · -- Short-circuiting `&&` / `||`
        simp only [fragKE, noDollarE, hao, ↓reduceIte, Bool.and_eq_true] at hfe hnde h
        obtain ⟨hfl, hfr⟩ := hfe; obtain ⟨hndl, hndr⟩ := hnde
        obtain ⟨T, s1, hty, h1⟩ := bind_ok h
        have hq1 := tyOf_q' hty
        have hl_notk : exprK? cx.prog l = false := frag_k G cx.prog l hfl
        simp only [hl_notk, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨vl, s2, hl_ev, h2⟩ := bind_ok h1
        obtain ⟨ct, s2a, hasB, h3⟩ := bind_ok h2
        obtain ⟨hs2a, -, hct⟩ := asBool_ok hasB; subst s2a; subst hct
        obtain ⟨st2, nc2, gs2, out2⟩ := ih0.e cx l hfl hP s1 s2 vl hl_ev
        have hkf02 : KF s s2 := hq1.step.kf.trans st2.kf
        have hgs02 : GS C Tot sf cx.prog s s2 := GS.transK hq1.step.kf st2.kf hq1.gs gs2
        have htrap02 : ∀ A, allOk C A s.eff.toList = false → allOk C A s2.eff.toList = false :=
          fun A hbad => eff_trap_of_step st2 (by rw [hq1.2.1]; exact hbad)
        by_cases hand : op = .and
        · subst hand
          simp only [show (BinOp.and == BinOp.and) = true from rfl, ↓reduceIte] at h3
          have harms_f : ∀ p ∈ [(vl.tm, r)], fragKE G p.2 = true ∧ noDollarE p.2 = true := by
            intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hfr, hndr⟩
          have hdflt_f : ∀ d, some (.boolLit .bool false) = some d → fragKE G d = true ∧ noDollarE d = true := by
            intro d hd; simp only [Option.some.injEq] at hd; subst hd; exact ⟨rfl, rfl⟩
          cases n with
          | zero => simp only [branchesK] at h3; exact absurd h3 tooDeep_ne
          | succ n' =>
          obtain ⟨kf3, gs3, htr3_eff, htr3_c, hbr_sem⟩ := branchesK_ok (ih n' (Nat.le_succ n')) hP hcx harms_f hdflt_f hkS hkvS h3
          refine ⟨hkf02.trans kf3, GS.transK hkf02 kf3 hgs02 gs3, fun A hbad => htr3_eff A (htrap02 A hbad), ?_⟩
          intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
          cases m with
          | zero => simp [CoreSem.evalK, OutK]
          | succ m' =>
            simp only [CoreSem.evalK]
            have hN1 : NC Tot s1 := hq1.nc hN
            have hTP2 : TP Tot s2 := (hG.sub hq1.step.kf kf3).q.tp
            obtain ⟨hN2, hcb2⟩ := nc2 hTP2 hN1
            have hnd1 : NodupEnv s1 := by simp only [NodupEnv, hq1.1]; exact hnd
            have hnd2 : NodupEnv s2 := (nodupEnv_frag (cx := cx) ih hP (n' + 1) (Nat.le_succ (n' + 1))).1 l hfl s1 s2 vl hl_ev hnd1
            have hlift := evalK_lift_frag (p := cx.prog) (G := G) (n := m') (ρ := ρ) hfl
            have hout := out2 K A m' ρ O hN1 ((hG.sub hq1.step.kf kf3).mono (by omega))
              (by rw [hq1.1]; exact hρ) (by rw [hq1.2.1]; exact hok)
            cases hlk : CoreSem.evalK m' cx.prog ρ l with
            | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
            | trap =>
              rw [hlk] at hlift; rw [hlift] at hout
              simp only [Clever.Kernel.CoreSem.trap_bind, OutK]
              rcases hout with hbad | ⟨htr, -⟩
              · exact htr3_eff A hbad
              · exact htr3_c A vl.tm r rfl htr
            | ok ol =>
              rw [hlk] at hlift
              cases ol with
              | ret _ _ | brk _ => exact hlift.elim
              | val v1 ρ1 =>
                obtain ⟨ρ1', hev_l, hlu1⟩ := hlift
                rw [hev_l] at hout
                obtain ⟨hok2, hrel2, hEnv2⟩ := hout
                have hEnv2' : EnvRel C K A ρ1 s2.env := envRel_of_lookup_eq hlu1 hEnv2
                have hdom1_eq : ∀ z, (ρ1.lookup z).isSome = (ρ.lookup z).isSome := by
                  intro z; rw [← hlu1 z]; exact (eval_dom_eq cx.prog m').1 ρ l v1 ρ1' hev_l z
                have hdol1 : ∀ z, noDollar z = false → ρ1.lookup z = ρ.lookup z := by
                  intro z hz
                  have h1 := (noDollar_envEq_core cx.prog m').1 ρ ρ l (EnvEq.refl _) hndl
                  rw [hev_l] at h1; rw [← hlu1 z]; exact h1.2.2 z hz
                have hfd1 : FreshDollar s1 := by simp only [FreshDollar, hq1.1, hq1.size]; exact hfd
                have hfd2 : FreshDollar s2 :=
                  freshDollar_of_envRel hnd1 hnd2 hfd1 st2.kf.fns.size (by rw [hq1.1]; exact hρ) hEnv2'
                    (fun z hz => by rw [hdom1_eq z]; exact hz) hdol1
                have hsc_m1 : HasScope cx.muts ρ1 := hasScope_of_dom hsc_m (fun z hz => by rw [hdom1_eq z]; exact hz)
                have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom1_eq z]; exact hz)
                cases v1 with
                | bool bv =>
                  have hvl_ev : ev C A vl.tm = .ok (.bool bv) := (rel_bool.1 hrel2).2
                  have hkv_lift := kvSem_lookup_congr hkf02.fns.size hkvSem
                  have hres := hbr_sem K M brkNames _ RRet RBrk hkSem hkv_lift A ρ1 O hN2 hnd2 hfd2
                    (hG.sub hkf02 (KF.refl s')) hEnv2' hsc_m1 hsc_b1 hok2
                    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨bv, hvl_ev⟩) m' (by omega)
                  cases bv with
                  | true =>
                    have hp : pickCond C A [(vl.tm, r)] = some r := by simp [pickCond, hvl_ev]
                    rw [hp] at hres; dsimp only at hres
                    simp only [Clever.Kernel.CoreSem.ok_bind]
                    cases hrk : CoreSem.evalK m' cx.prog ρ1 r with
                    | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                    | trap => rw [hrk] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
                    | ok or_ =>
                      rw [hrk] at hres
                      have hdom_r := (evalK_dom_core cx.prog m').1 ρ1 r or_ hrk
                      cases or_ with
                      | val vr ρ2 =>
                        cases vr with
                        | bool b2 =>
                          simp only [Clever.Kernel.CoreSem.ok_bind, pure, OutK]
                          exact hres _ (fun _ => rfl)
                        | _ => simp [Clever.Kernel.CoreSem.ok_bind, OutK]
                      | ret dv ρ2 =>
                        simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
                        exact hkSem.2.2.1 dv ρ2 (CoreSem.restore ρ1 ρ2) _
                          (fun y hy => (lookup_restore_eq_of_dom (hsc_m1 y hy) (hdom_r y (hsc_m1 y hy))).symm) hres
                      | brk ρ2 =>
                        simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
                        exact hkSem.2.2.2.1 ρ2 (CoreSem.restore ρ1 ρ2) _
                          (fun y hy => (lookup_restore_eq_of_dom (hsc_b1 y hy) (hdom_r y (hsc_b1 y hy))).symm) hres
                  | false =>
                    have hp : pickCond C A [(vl.tm, r)] = none := by simp [pickCond, hvl_ev]
                    rw [hp] at hres; dsimp only at hres
                    have hm2 : 2 ≤ m' := evalK_ge_two (by rw [hlk]; exact fun hc => by cases hc)
                    have hlit : CoreSem.evalK m' cx.prog ρ1 (.boolLit .bool false) = .ok (.val (.bool false) ρ1) := by
                      match m', hm2 with
                      | m'' + 2, _ => rfl
                    rw [hlit] at hres
                    simp only [Clever.Kernel.CoreSem.ok_bind, pure, OutK]
                    exact hres ρ1 (fun z => (lookup_restore_self ρ1 z).symm)
                | _ => simp [Clever.Kernel.CoreSem.ok_bind, OutK]
        · have hop_eq : op = .or := by
            cases op <;> simp at hao hand <;> first | rfl | exact absurd hao (by decide)
          subst hop_eq
          simp only [show (BinOp.or == BinOp.and) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h3
          have harms_f : ∀ p ∈ [(vl.tm, Expr.boolLit .bool true)], fragKE G p.2 = true ∧ noDollarE p.2 = true := by
            intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩
          have hdflt_f : ∀ d, some r = some d → fragKE G d = true ∧ noDollarE d = true := by
            intro d hd; simp only [Option.some.injEq] at hd; subst hd; exact ⟨hfr, hndr⟩
          cases n with
          | zero => simp only [branchesK] at h3; exact absurd h3 tooDeep_ne
          | succ n' =>
          obtain ⟨kf3, gs3, htr3_eff, htr3_c, hbr_sem⟩ := branchesK_ok (ih n' (Nat.le_succ n')) hP hcx harms_f hdflt_f hkS hkvS h3
          refine ⟨hkf02.trans kf3, GS.transK hkf02 kf3 hgs02 gs3, fun A hbad => htr3_eff A (htrap02 A hbad), ?_⟩
          intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
          cases m with
          | zero => simp [CoreSem.evalK, OutK]
          | succ m' =>
            simp only [CoreSem.evalK]
            have hN1 : NC Tot s1 := hq1.nc hN
            have hTP2 : TP Tot s2 := (hG.sub hq1.step.kf kf3).q.tp
            obtain ⟨hN2, hcb2⟩ := nc2 hTP2 hN1
            have hnd1 : NodupEnv s1 := by simp only [NodupEnv, hq1.1]; exact hnd
            have hnd2 : NodupEnv s2 := (nodupEnv_frag (cx := cx) ih hP (n' + 1) (Nat.le_succ (n' + 1))).1 l hfl s1 s2 vl hl_ev hnd1
            have hlift := evalK_lift_frag (p := cx.prog) (G := G) (n := m') (ρ := ρ) hfl
            have hout := out2 K A m' ρ O hN1 ((hG.sub hq1.step.kf kf3).mono (by omega))
              (by rw [hq1.1]; exact hρ) (by rw [hq1.2.1]; exact hok)
            cases hlk : CoreSem.evalK m' cx.prog ρ l with
            | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
            | trap =>
              rw [hlk] at hlift; rw [hlift] at hout
              simp only [Clever.Kernel.CoreSem.trap_bind, OutK]
              rcases hout with hbad | ⟨htr, -⟩
              · exact htr3_eff A hbad
              · exact htr3_c A vl.tm (.boolLit .bool true) rfl htr
            | ok ol =>
              rw [hlk] at hlift
              cases ol with
              | ret _ _ | brk _ => exact hlift.elim
              | val v1 ρ1 =>
                obtain ⟨ρ1', hev_l, hlu1⟩ := hlift
                rw [hev_l] at hout
                obtain ⟨hok2, hrel2, hEnv2⟩ := hout
                have hEnv2' : EnvRel C K A ρ1 s2.env := envRel_of_lookup_eq hlu1 hEnv2
                have hdom1_eq : ∀ z, (ρ1.lookup z).isSome = (ρ.lookup z).isSome := by
                  intro z; rw [← hlu1 z]; exact (eval_dom_eq cx.prog m').1 ρ l v1 ρ1' hev_l z
                have hdol1 : ∀ z, noDollar z = false → ρ1.lookup z = ρ.lookup z := by
                  intro z hz
                  have h1 := (noDollar_envEq_core cx.prog m').1 ρ ρ l (EnvEq.refl _) hndl
                  rw [hev_l] at h1; rw [← hlu1 z]; exact h1.2.2 z hz
                have hfd1 : FreshDollar s1 := by simp only [FreshDollar, hq1.1, hq1.size]; exact hfd
                have hfd2 : FreshDollar s2 :=
                  freshDollar_of_envRel hnd1 hnd2 hfd1 st2.kf.fns.size (by rw [hq1.1]; exact hρ) hEnv2'
                    (fun z hz => by rw [hdom1_eq z]; exact hz) hdol1
                have hsc_m1 : HasScope cx.muts ρ1 := hasScope_of_dom hsc_m (fun z hz => by rw [hdom1_eq z]; exact hz)
                have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom1_eq z]; exact hz)
                cases v1 with
                | bool bv =>
                  have hvl_ev : ev C A vl.tm = .ok (.bool bv) := (rel_bool.1 hrel2).2
                  have hkv_lift := kvSem_lookup_congr hkf02.fns.size hkvSem
                  have hres := hbr_sem K M brkNames _ RRet RBrk hkSem hkv_lift A ρ1 O hN2 hnd2 hfd2
                    (hG.sub hkf02 (KF.refl s')) hEnv2' hsc_m1 hsc_b1 hok2
                    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨bv, hvl_ev⟩) m' (by omega)
                  cases bv with
                  | true =>
                    have hp : pickCond C A [(vl.tm, Expr.boolLit .bool true)] = some (.boolLit .bool true) := by simp [pickCond, hvl_ev]
                    rw [hp] at hres; dsimp only at hres
                    have hm2 : 2 ≤ m' := evalK_ge_two (by rw [hlk]; exact fun hc => by cases hc)
                    have hlit : CoreSem.evalK m' cx.prog ρ1 (.boolLit .bool true) = .ok (.val (.bool true) ρ1) := by
                      match m', hm2 with
                      | m'' + 2, _ => rfl
                    rw [hlit] at hres
                    simp only [Clever.Kernel.CoreSem.ok_bind, pure, OutK]
                    exact hres ρ1 (fun z => (lookup_restore_self ρ1 z).symm)
                  | false =>
                    have hp : pickCond C A [(vl.tm, Expr.boolLit .bool true)] = none := by simp [pickCond, hvl_ev]
                    rw [hp] at hres; dsimp only at hres
                    simp only [Clever.Kernel.CoreSem.ok_bind]
                    cases hrk : CoreSem.evalK m' cx.prog ρ1 r with
                    | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                    | trap => rw [hrk] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
                    | ok or_ =>
                      rw [hrk] at hres
                      have hdom_r := (evalK_dom_core cx.prog m').1 ρ1 r or_ hrk
                      cases or_ with
                      | val vr ρ2 =>
                        cases vr with
                        | bool b2 =>
                          simp only [Clever.Kernel.CoreSem.ok_bind, pure, OutK]
                          exact hres _ (fun _ => rfl)
                        | _ => simp [Clever.Kernel.CoreSem.ok_bind, OutK]
                      | ret dv ρ2 =>
                        simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
                        exact hkSem.2.2.1 dv ρ2 (CoreSem.restore ρ1 ρ2) _
                          (fun y hy => (lookup_restore_eq_of_dom (hsc_m1 y hy) (hdom_r y (hsc_m1 y hy))).symm) hres
                      | brk ρ2 =>
                        simp only [Clever.Kernel.CoreSem.ok_bind, pure, CoreSem.Out.scope, OutK]
                        exact hkSem.2.2.2.1 ρ2 (CoreSem.restore ρ1 ρ2) _
                          (fun y hy => (lookup_restore_eq_of_dom (hsc_b1 y hy) (hdom_r y (hsc_b1 y hy))).symm) hres
                | _ => simp [Clever.Kernel.CoreSem.ok_bind, OutK]
      · -- General binary op with `$tmp`
        have hao_f : (op == .and || op == .or) = false := by
          cases hq : (op == .and || op == .or) <;> simp_all
        have hne_ao : op ≠ .and ∧ op ≠ .or := by
          constructor <;> (rintro rfl; exact absurd hao_f (by decide))
        simp only [fragKE, noDollarE, hao_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hfe hnde h
        obtain ⟨⟨hop_ok, hfl⟩, hfr⟩ := hfe; obtain ⟨hndl, hndr⟩ := hnde
        obtain ⟨st_g1, s_g1, hg1, h1⟩ := bind_ok h
        obtain ⟨hst1, hsg1⟩ := get_ok hg1; rw [hst1, hsg1] at h1
        obtain ⟨st_g2, s_g2, hg2, h2⟩ := bind_ok h1
        obtain ⟨hst2, hsg2⟩ := get_ok hg2; rw [hst2, hsg2] at h2
        let tmp := s!"$tmp{s.fns.size}.{s.env.length}"
        have hnodol_tmp : noDollar tmp = false := by
          have h1 : tmp = "$tmp" ++ (toString s.fns.size ++ ("." ++ toString s.env.length)) := by
            show ((toString "$tmp" ++ toString s.fns.size) ++ toString ".") ++ toString s.env.length = _
            rw [String.append_assoc, String.append_assoc]; rfl
          rw [h1]; exact noDollar_prefix "$tmp" _ rfl
        let kv_r : TT → M Tm := fun b => do
          let a' ← lookupVar tmp
          modify fun st => { st with env := st.env.filter (·.1 != tmp) }
          kv (← binop op a' b)
        let kv_l : TT → M Tm := fun a => do
          record a.tm
          bindVar tmp a
          exprK n cx k r kv_r
        have hkv_rS : KvStruct C Tot sf cx kv_r := by
          intro b sa sb t0 h0
          obtain ⟨a', sa1, hlu, h01⟩ := bind_ok h0
          obtain ⟨hsa1, ha'_lu⟩ := lookupVar_ok hlu; subst sa1
          obtain ⟨_, sa2, hm1, h02⟩ := bind_ok h01; have hsa2 := modify_ok hm1
          obtain ⟨k_res, sa3, hbin, hkv0⟩ := bind_ok h02
          obtain ⟨hsa3, hcb_bin, hstr_bin, -⟩ := binop_ok (C := C) (Tot := Tot) [] cx.prog l.ty hbin hop_ok hne_ao
          subst sa3
          obtain ⟨kf0, gs0, htr_eff, htr_v⟩ := hkvS k_res sa2 sb t0 hkv0
          have kfa : KF sa sa2 := by rw [hsa2]; exact KF.of_eq rfl rfl rfl
          have gsa : GS C Tot sf cx.prog sa sa2 := by rw [hsa2]; exact GS.of_eq rfl
          refine ⟨kfa.trans kf0, GS.transK kfa kf0 gsa gs0,
            fun A hbad => htr_eff A (by rw [hsa2]; exact hbad),
            fun A hTP hNa hcbb htrb hmfb => ?_⟩
          have ha'_mem : (tmp, a') ∈ sa.env := by
            have aux : ∀ (ls : List (String × TT)), ls.lookup tmp = some a' → (tmp, a') ∈ ls := by
              intro ls; induction ls with
              | nil => intro hl; simp at hl
              | cons p ls' ih =>
                cases p with | mk pk pv =>
                  intro hl; simp only [List.lookup_cons] at hl
                  cases hq : (tmp == pk) with
                  | true => rw [hq] at hl; simp only [Option.some.injEq] at hl; subst hl; have := beq_iff_eq.1 hq; subst this; simp
                  | false => rw [hq] at hl; exact List.mem_cons_of_mem _ (ih hl)
            exact aux sa.env ha'_lu
          have hcba' : cbelow sa.fns.size a'.tm = true := hNa.1 (tmp, a') ha'_mem
          have hcbk : cbelow sa2.fns.size k_res.tm = true := by rw [hsa2]; exact hcb_bin sa.fns.size hcba' hcbb
          obtain ⟨htrk, hmfk⟩ := hstr_bin A (.inr ⟨htrb, hmfb⟩)
          exact htr_v A hTP
            ⟨fun p hp => by rw [hsa2] at hp ⊢; exact hNa.1 p (List.mem_filter.1 hp).1,
             by rw [hsa2]; exact hNa.2.1, by rw [hsa2]; exact hNa.2.2.1, by rw [hsa2]; exact hNa.2.2.2⟩
            hcbk htrk hmfk
        have hkv_lS : KvStruct C Tot sf cx kv_l := by
          intro a sa sb t0 h0
          obtain ⟨_, s_rec, hrec, h01⟩ := bind_ok h0
          obtain ⟨_, s_bv, hbv, h02⟩ := bind_ok h01
          have hrec_eq := record_fns hrec
          have hsbv := bindVar_ok hbv
          obtain ⟨kf_r, gs_r, htr_r, _⟩ := ih0.ek cx r hP hcx hfr hndr k kv_r s_bv sb t0 hkS hkv_rS h02
          have kf_ab : KF sa s_bv := by
            rw [hsbv]
            exact KF.of_eq hrec_eq.2.2.1 hrec_eq.1 hrec_eq.2.1 hrec_eq.2.2.2.2.1 hrec_eq.2.2.2.2.2.1 hrec_eq.2.2.2.2.2.2
          have gs_ab : GS C Tot sf cx.prog sa s_bv := by rw [hsbv]; exact GS.of_eq hrec_eq.2.1
          refine ⟨kf_ab.trans kf_r, GS.transK kf_ab kf_r gs_ab gs_r, ?_, ?_⟩
          · intro A hbad
            apply htr_r A
            rw [hsbv]
            rcases record_ok hrec with ⟨hr, _⟩ | ⟨hr, _⟩
            · rw [hr, allOk_push, hbad]; rfl
            · rw [hr]; exact hbad
          · intro A hTP hNa hcba htra hmfa
            have hTP_a : TP Tot sa := TP.of_fp (kf_ab.trans kf_r).fns hTP
            apply htr_r A
            rw [hsbv, allOk_record hrec hTP_a hcba, htra, hmfa]; simp [okR]
        obtain ⟨kf_all, gs_all, htrap_all, hsem_l⟩ := ih0.ek cx l hP hcx hfl hndl k kv_l s s' t hkS hkv_lS h2
        refine ⟨kf_all, gs_all, htrap_all, ?_⟩
        intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
        cases m with
        | zero => simp [CoreSem.evalK, OutK]
        | succ m' =>
          have hne_and : op ≠ .and := hne_ao.1
          have hne_or : op ≠ .or := hne_ao.2
          have hevalK_bin : CoreSem.evalK (m' + 1) cx.prog ρ (.binary t_b pos op l r) =
              (do let o ← CoreSem.evalK m' cx.prog ρ l
                  match o with
                  | .val x ρ1 => do
                    let o2 ← CoreSem.evalK m' cx.prog ρ1 r
                    match o2 with
                    | .val y ρ2 => do let res ← CoreSem.evalBin cx.prog l.ty op x y; pure (.val res ρ2)
                    | o2 => pure o2
                  | o => pure o) := by
            cases op <;> first | exact absurd rfl hne_and | exact absurd rfl hne_or | rfl
          rw [hevalK_bin]
          have hkv_lSem : KvSem C Tot sf cx K M s.fns.size kv_l
              (fun dv_a ρ1 res =>
                (∀ z, (ρ1.lookup z).isSome = (ρ.lookup z).isSome) →
                (∀ z, noDollar z = false → ρ1.lookup z = ρ.lookup z) →
                HasScope brkNames ρ1 →
                OutK (fun dv_b ρ2 x =>
                    match CoreSem.evalBin cx.prog l.ty op dv_a dv_b with
                    | .ok dv_res => RVal dv_res ρ2 x
                    | .trap => x = .trap
                    | .err => True)
                  RRet RBrk (CoreSem.evalK m' cx.prog ρ1 r) res) := by
            intro a sa sb t0 h0 A1 ρ1 O1 hN1 hnd1 hfd1 hF1 hcba hG1 hρ1 hsc_m1 hok1 dv_a hrel_a hdom1_eq hdol1_l hsc_b1
            obtain ⟨_, s_rec, hrec, h01⟩ := bind_ok h0
            obtain ⟨_, s_bv, hbv, h02⟩ := bind_ok h01
            have hrec_eq := record_fns hrec
            have hsbv := bindVar_ok hbv
            obtain ⟨kf_r, gs_r, htr_r, hsem_r⟩ := ih0.ek cx r hP hcx hfr hndr k kv_r s_bv sb t0 hkS hkv_rS h02
            have kf_ab : KF sa s_bv := by
              rw [hsbv]
              exact KF.of_eq hrec_eq.2.2.1 hrec_eq.1 hrec_eq.2.1 hrec_eq.2.2.2.2.1 hrec_eq.2.2.2.2.2.1 hrec_eq.2.2.2.2.2.2
            have hTP_a : TP Tot sa := (hG1.sub (KF.refl sa) (kf_ab.trans kf_r)).q.tp
            have hN_rec : NC Tot s_rec := record_nc hrec hTP_a hN1 hcba
            have hN_bv : NC Tot s_bv := bindVar_nc hbv hN_rec (by rw [hrec_eq.1]; exact hcba)
            have hnd_rec : NodupEnv s_rec := by simp only [NodupEnv, hrec_eq.2.2.2.1]; exact hnd1
            have hnd_bv : NodupEnv s_bv := nodupEnv_bindVar hbv hnd_rec
            -- Prove `s.fns.size < sa.fns.size ∨ (s.fns.size = sa.fns.size ∧ s.env.length ≤ sa.env.length)`
            have hlen_le : s.env.length ≤ sa.env.length := by
              have hsub : ∀ z ∈ s.env.map (·.1), z ∈ sa.env.map (·.1) := by
                intro z hz
                have h1 : (ρ.lookup z).isSome = true := by rw [envRel_dom_iff hρ]; exact env_mem_map_iff_lookup.1 hz
                have h2 : (ρ1.lookup z).isSome = true := by rw [hdom1_eq z]; exact h1
                rw [envRel_dom_iff hρ1] at h2; exact env_mem_map_iff_lookup.2 h2
              have := nodupStr_length_le hnd hsub
              simpa [List.length_map] using this
            have hFL : s.fns.size < sa.fns.size ∨ (s.fns.size = sa.fns.size ∧ s.env.length ≤ sa.env.length) := by
              rcases Nat.lt_or_eq_of_le hF1 with hlt | heq
              · exact .inl hlt
              · exact .inr ⟨heq, hlen_le⟩
            have htmp_not_s : tmp ∉ s.env.map (·.1) := freshDollar_not_mem_tmp hfd (Or.inr ⟨rfl, Nat.le_refl _⟩)
            have htmp_not_sa : tmp ∉ sa.env.map (·.1) := by
              intro hm_sa
              have h1 : (ρ1.lookup tmp).isSome = true := by rw [envRel_dom_iff hρ1]; exact env_mem_map_iff_lookup.1 hm_sa
              rw [hdol1_l tmp hnodol_tmp, envRel_dom_iff hρ] at h1
              exact htmp_not_s (env_mem_map_iff_lookup.2 h1)
            have htmp_none_ρ1 : ρ1.lookup tmp = none := by
              cases hq : ρ1.lookup tmp with
              | none => rfl
              | some _ =>
                have h1 : (ρ1.lookup tmp).isSome = true := by rw [hq]; rfl
                rw [envRel_dom_iff hρ1] at h1
                exact absurd (env_mem_map_iff_lookup.2 h1) htmp_not_sa
            have hsbv_env : s_bv.env = (tmp, a) :: sa.env := by
              rw [hsbv, hrec_eq.2.2.2.1, env_filter_not_mem htmp_not_sa]
            have hfd_bv : FreshDollar s_bv := by
              intro p hp
              rw [hsbv_env] at hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp'
              · refine .inr (.inr (.inl ⟨s.fns.size, s.env.length, rfl, ?_⟩))
                rcases hFL with hlt | ⟨heq, hle⟩
                · left; rw [hsbv, hrec_eq.1]; exact hlt
                · right; refine ⟨by rw [hsbv, hrec_eq.1]; exact heq, ?_⟩
                  rw [hsbv_env]; simp only [List.length_cons]; omega
              · have hd := hfd1 p hp'
                have hle_bv : sa.env.length ≤ s_bv.env.length := by rw [hsbv_env]; simp
                exact dollarKeyOK_mono (by rw [hsbv, hrec_eq.1]; exact Nat.le_refl _) (.inr hle_bv) hd
            let ρ1_ext := CoreSem.setVar ρ1 tmp dv_a
            have hEnv_bv : EnvRel C K A1 ρ1_ext s_bv.env := by
              rw [hsbv]; exact (show EnvRel C K A1 ρ1 s_rec.env by rw [hrec_eq.2.2.2.1]; exact hρ1).set hrel_a
            have hsc_m_ext : HasScope cx.muts ρ1_ext := fun y hy => by
              simp only [ρ1_ext, lookup_setVar]
              by_cases hyt : y = tmp <;> simp [hyt, hsc_m1 y hy]
            have hsc_b_ext : HasScope brkNames ρ1_ext := fun y hy => by
              simp only [ρ1_ext, lookup_setVar]
              by_cases hyt : y = tmp <;> simp [hyt, hsc_b1 y hy]
            have hok_bv : allOk C A1 s_bv.eff.toList = true := by
              rw [hsbv, allOk_record hrec hTP_a hcba, hok1, hrel_a.1]; rfl
            have hkv_rSem : KvSem C Tot sf cx K M s_bv.fns.size kv_r
                (fun dv_b ρ2_ext x =>
                  ρ2_ext.lookup tmp = some dv_a →
                  (∀ z, noDollar z = false → ρ2_ext.lookup z = ρ1_ext.lookup z) →
                  ∀ ρ2, EnvEq ρ2_ext ρ2 →
                    (∀ z, noDollar z = false → ρ2.lookup z = ρ1.lookup z) →
                    (∀ z, (ρ2.lookup z).isSome = (ρ1.lookup z).isSome) →
                    match CoreSem.evalBin cx.prog l.ty op dv_a dv_b with
                    | .ok dv_res => RVal dv_res ρ2 x
                    | .trap => x = .trap
                    | .err => True) := by
              intro b s4 s5 t1 h1 A2 ρ2_ext O2 hN4 hnd4 hfd4 hF4 hcbb hG4 hρ4 hsc4 hok4 dv_b hrel_b
                h2tmp h2dol ρ2 heq2 h2dol_cur hdom2_eq
              obtain ⟨a', s4a, hlu, h11⟩ := bind_ok h1; obtain ⟨hs4a, ha'_lu⟩ := lookupVar_ok hlu; subst s4a
              obtain ⟨_, s4b, hm1, h12⟩ := bind_ok h11; have hs4b := modify_ok hm1
              obtain ⟨k_res, s4c, hbin, hkv1⟩ := bind_ok h12
              obtain ⟨hs4c, hcb_bin, hstr_bin, hout_bin⟩ := binop_ok (C := C) (Tot := Tot) K cx.prog l.ty hbin hop_ok hne_ao
              subst s4c
              have hrel_a' : Rel C K A2 dv_a a' := by
                have h1 := hρ4 tmp; rw [h2tmp, ha'_lu] at h1; exact h1
              have ha'_mem : (tmp, a') ∈ s4.env := by
                have aux : ∀ (ls : List (String × TT)), ls.lookup tmp = some a' → (tmp, a') ∈ ls := by
                  intro ls; induction ls with
                  | nil => intro hl; simp at hl
                  | cons p ls' ih =>
                    cases p with | mk pk pv =>
                      intro hl; simp only [List.lookup_cons] at hl
                      cases hq : (tmp == pk) with
                      | true => rw [hq] at hl; simp only [Option.some.injEq] at hl; subst hl; have := beq_iff_eq.1 hq; subst this; simp
                      | false => rw [hq] at hl; exact List.mem_cons_of_mem _ (ih hl)
                exact aux s4.env ha'_lu
              have hN_4b : NC Tot s4b := by
                rw [hs4b]
                exact ⟨fun p hp => hN4.1 p (List.mem_filter.1 hp).1, hN4.2.1, hN4.2.2.1, hN4.2.2.2⟩
              have hnd_4b : NodupEnv s4b := by rw [hs4b]; exact nodupEnv_filter (· != tmp) hnd4
              have hcb_k : cbelow s4b.fns.size k_res.tm = true := by
                rw [hs4b]; exact hcb_bin s4.fns.size (hN4.1 (tmp, a') ha'_mem) hcbb
              have hEnv_4b : EnvRel C K A2 ρ2 s4b.env := by
                intro z
                rw [hs4b]; dsimp only
                by_cases hzt : z = tmp
                · subst hzt
                  have hz_none : ρ2.lookup tmp = none := by
                    cases hq : ρ2.lookup tmp with
                    | none => rfl
                    | some _ => have h1 := hdom2_eq tmp; rw [hq, htmp_none_ρ1] at h1; cases h1
                  have hfilt_none : (s4.env.filter (·.1 != tmp)).lookup tmp = none := by
                    have aux : ∀ (ls : List (String × TT)), (ls.filter (·.1 != tmp)).lookup tmp = none := by
                      intro ls; induction ls with
                      | nil => rfl
                      | cons p ls' ih =>
                        cases p with | mk pk pv =>
                          simp only [List.filter_cons]
                          cases hq : (pk != tmp) with
                          | false => simp [hq, ih]
                          | true =>
                            have hne : (tmp == pk) = false := by
                              have : pk ≠ tmp := by simpa [bne] using hq
                              exact beq_eq_false_iff_ne.2 this.symm
                            simp [hq, List.lookup_cons, hne, ih]
                    exact aux s4.env
                  rw [hz_none, hfilt_none]; trivial
                · have hfilt_eq : (s4.env.filter (·.1 != tmp)).lookup z = s4.env.lookup z := by
                    have aux : ∀ (ls : List (String × TT)), (ls.filter (·.1 != tmp)).lookup z = ls.lookup z := by
                      intro ls; induction ls with
                      | nil => rfl
                      | cons p ls' ih =>
                        cases p with | mk pk pv =>
                          simp only [List.filter_cons, List.lookup_cons]
                          cases hq : (pk != tmp) with
                          | true => simp [hq, List.lookup_cons, ih]
                          | false =>
                            have hpk : pk = tmp := by simpa [bne] using hq
                            have hne : (z == pk) = false := beq_eq_false_iff_ne.2 (hpk ▸ hzt)
                            simp [hq, hne, ih]
                    exact aux s4.env
                  rw [hfilt_eq]
                  have hlu_eq : ρ2.lookup z = ρ2_ext.lookup z := by
                    cases hndz : noDollar z with
                    | true => exact (heq2 z hndz).symm
                    | false =>
                      rw [h2dol_cur z hndz, h2dol z hndz]
                      simp [ρ1_ext, lookup_setVar, hzt]
                  rw [hlu_eq]; exact hρ4 z
              have hF_sa_4b : sa.fns.size ≤ s4b.fns.size := by
                rw [hs4b]; simpa [hsbv, hrec_eq.1] using hF4
              have hfd_4b : FreshDollar s4b := by
                -- `s4b.env` has the exact same key set as `sa.env` (via `hdom2_eq`, `hρ1`, `hEnv_4b`)!
                have hsub_sa : ∀ z ∈ sa.env.map (·.1), z ∈ s4b.env.map (·.1) := by
                  intro z hz
                  have h1 : (ρ1.lookup z).isSome = true := by rw [envRel_dom_iff hρ1]; exact env_mem_map_iff_lookup.1 hz
                  have h2 : (ρ2.lookup z).isSome = true := by rw [hdom2_eq z]; exact h1
                  rw [envRel_dom_iff hEnv_4b] at h2; exact env_mem_map_iff_lookup.2 h2
                have hlen_sa_4b : sa.env.length ≤ s4b.env.length := by
                  have := nodupStr_length_le hnd1 hsub_sa
                  simpa [List.length_map] using this
                intro p hp
                cases hndp : noDollar p.1 with
                | true => exact .inl hndp
                | false =>
                  have h1 : (ρ2.lookup p.1).isSome = true := by
                    rw [envRel_dom_iff hEnv_4b]; exact env_mem_map_iff_lookup.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
                  rw [h2dol_cur p.1 hndp] at h1
                  rw [envRel_dom_iff hρ1] at h1
                  obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (env_mem_map_iff_lookup.2 h1)
                  have hd := hfd1 q hq; rw [hqp] at hd
                  exact dollarKeyOK_mono hF_sa_4b (.inr hlen_sa_4b) hd
              have hsc_m2 : HasScope cx.muts ρ2 := hasScope_of_dom hsc_m1 (fun z hz => by rw [hdom2_eq z]; exact hz)
              have kf4b : KF s4 s4b := by rw [hs4b]; exact KF.of_eq rfl rfl rfl
              have hout_b := hout_bin A2 dv_a dv_b hrel_a' hrel_b
              cases hbin_ev : CoreSem.evalBin cx.prog l.ty op dv_a dv_b with
              | err => trivial
              | trap =>
                rw [hbin_ev] at hout_b
                obtain ⟨htrk, hmfk⟩ := hout_b
                exact (hkvS k_res s4b s5 t1 hkv1).2.2.2 A2 hG4.q.tp hN_4b hcb_k htrk hmfk
              | ok dv_res =>
                rw [hbin_ev] at hout_b
                exact hkvSem k_res s4b s5 t1 hkv1 A2 ρ2 O2 hN_4b hnd_4b hfd_4b
                  (Nat.le_trans hF1 hF_sa_4b) hcb_k (hG4.sub kf4b (KF.refl s5)) hEnv_4b hsc_m2
                  (by rw [hs4b]; exact hok4) dv_res hout_b
            have hr_res := hsem_r K M brkNames _ RRet RBrk hkSem hkv_rSem A1 ρ1_ext O1
              hN_bv hnd_bv hfd_bv (hG1.sub kf_ab (KF.refl sb)) hEnv_bv hsc_m_ext hsc_b_ext hok_bv m' (by omega)
            have heq_ext : EnvEq ρ1_ext ρ1 := EnvEq.setVar_dollar hnodol_tmp dv_a
            have hbr_r := (noDollar_envEq_core cx.prog m').2.2.2.2.2.2.1 ρ1_ext ρ1 r heq_ext hndr
            cases hrk : CoreSem.evalK m' cx.prog ρ1 r with
            | err => trivial
            | trap =>
              rw [hrk] at hbr_r
              cases hrk_e : CoreSem.evalK m' cx.prog ρ1_ext r with
              | err => rw [hrk_e] at hbr_r; exact hbr_r.elim
              | ok a => rw [hrk_e] at hbr_r; cases a <;> exact hbr_r.elim
              | trap => rw [hrk_e] at hr_res; exact hr_res
            | ok or_ =>
              rw [hrk] at hbr_r
              cases hrk_e : CoreSem.evalK m' cx.prog ρ1_ext r with
              | err => rw [hrk_e] at hbr_r; exact hbr_r.elim
              | trap => rw [hrk_e] at hbr_r; exact hbr_r.elim
              | ok or_e =>
                rw [hrk_e] at hbr_r hr_res
                have hdom_r := (evalK_dom_core cx.prog m').1 ρ1 r or_ hrk
                cases or_ with
                | val dv_b ρ2 =>
                  cases or_e with
                  | ret _ _ | brk _ => exact hbr_r.elim
                  | val dv_be ρ2_ext =>
                    obtain ⟨rfl, heq2, hdol2⟩ := hbr_r
                    have hdol2_cur : ∀ z, noDollar z = false → ρ2.lookup z = ρ1.lookup z := by
                      intro z hz
                      have h1 := (noDollar_envEq_core cx.prog m').2.2.2.2.2.2.1 ρ1 ρ1 r (EnvEq.refl _) hndr
                      rw [hrk] at h1; exact h1.2.2 z hz
                    exact hr_res (by rw [hdol2 tmp hnodol_tmp]; simp [ρ1_ext, lookup_setVar])
                      hdol2 ρ2 heq2 hdol2_cur hdom_r
                | ret dv_r ρ2 =>
                  cases or_e with
                  | val _ _ | brk _ => exact hbr_r.elim
                  | ret dv_re ρ2_ext =>
                    obtain ⟨rfl, heq2, hdol2⟩ := hbr_r
                    have hlu_m : ∀ y ∈ cx.muts, ρ2_ext.lookup y = ρ2.lookup y := by
                      intro y hy
                      cases hndy : noDollar y with
                      | true => exact heq2 y hndy
                      | false =>
                        have hyt : y ≠ tmp := fun h => by
                          have h1 := hsc_m1 y hy; rw [h, htmp_none_ρ1] at h1; cases h1
                        have h1 := (noDollar_envEq_core cx.prog m').2.2.2.2.2.2.1 ρ1 ρ1 r (EnvEq.refl _) hndr
                        rw [hrk] at h1
                        rw [hdol2 y hndy, h1.2.2 y hndy]; simp [ρ1_ext, lookup_setVar, hyt]
                    exact hkSem.2.2.1 dv_re ρ2_ext ρ2 _ hlu_m hr_res
                | brk ρ2 =>
                  cases or_e with
                  | val _ _ | ret _ _ => exact hbr_r.elim
                  | brk ρ2_ext =>
                    obtain ⟨heq2, hdol2⟩ := hbr_r
                    have hlu_b : ∀ y ∈ brkNames, ρ2_ext.lookup y = ρ2.lookup y := by
                      intro y hy
                      cases hndy : noDollar y with
                      | true => exact heq2 y hndy
                      | false =>
                        have hyt : y ≠ tmp := fun h => by
                          have h1 := hsc_b1 y hy; rw [h, htmp_none_ρ1] at h1; cases h1
                        have h1 := (noDollar_envEq_core cx.prog m').2.2.2.2.2.2.1 ρ1 ρ1 r (EnvEq.refl _) hndr
                        rw [hrk] at h1
                        rw [hdol2 y hndy, h1.2 y hndy]; simp [ρ1_ext, lookup_setVar, hyt]
                    exact hkSem.2.2.2.1 ρ2_ext ρ2 _ hlu_b hr_res
          have hl_res := hsem_l K M brkNames _ RRet RBrk hkSem hkv_lSem A ρ O hN hnd hfd hG
            hρ hsc_m hsc_b hok m' (by omega)
          cases hlk : CoreSem.evalK m' cx.prog ρ l with
          | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
          | trap => rw [hlk] at hl_res; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hl_res
          | ok ol =>
            rw [hlk] at hl_res
            have hdom_l := (evalK_dom_core cx.prog m').1 ρ l ol hlk
            cases ol with
            | ret dv ρ1 => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hl_res
            | brk ρ1 => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hl_res
            | val dv_a ρ1 =>
              simp only [Clever.Kernel.CoreSem.ok_bind]
              have hdol1_l : ∀ z, noDollar z = false → ρ1.lookup z = ρ.lookup z := by
                intro z hz
                have h1 := (noDollar_envEq_core cx.prog m').2.2.2.2.2.2.1 ρ ρ l (EnvEq.refl _) hndl
                rw [hlk] at h1; exact h1.2.2 z hz
              have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom_l z]; exact hz)
              have h2 := hl_res hdom_l hdol1_l hsc_b1
              cases hrk : CoreSem.evalK m' cx.prog ρ1 r with
              | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
              | trap => rw [hrk] at h2; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using h2
              | ok or_ =>
                rw [hrk] at h2
                cases or_ with
                | ret dv ρ2 => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using h2
                | brk ρ2 => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using h2
                | val dv_b ρ2 =>
                  simp only [Clever.Kernel.CoreSem.ok_bind, OutK] at h2 ⊢
                  cases hbe : CoreSem.evalBin cx.prog l.ty op dv_a dv_b with
                  | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                  | trap => rw [hbe] at h2; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using h2
                  | ok dv_res => rw [hbe] at h2; simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using h2
    | lit _ _ | boolLit _ _ | unit _ | var _ _ _ | const _ _ | unary _ _ _ | cast _ _ _
    | unreachable _ | unwrapFail _ _ | tuple _ _ | record _ _ _ | field _ _ _ _ _
    | construct _ _ _ | variantField _ _ _ _ | ofPlace _ _ | arrayLit _ _
    | arrayRepeat _ _ _ | index _ _ _ _ _ | sliceOp _ _ _ _ _ _ | intrinsic _ _ _ | prim _ _ _ =>
      exact absurd h refuse_ne

end Clever.Kernel.Rec.FromCoreSound
