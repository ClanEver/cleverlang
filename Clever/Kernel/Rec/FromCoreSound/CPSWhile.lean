import Clever.Kernel.Rec.FromCoreSound.CPSFinal

/-!
# Clever.Kernel.Rec.FromCoreSound.CPSWhile — soundness of `loopK` for `while` loops

Proves `loopK_while_ok` for both unmeasured (`measure = none`) and measured (`measure = some m`)
`while` loops, reusing `loopK_after_ok`, `loopK_done_ok`, `loopK_again_ok`, and `loopK_k'_ok`
from `CPSFinal`.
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

private theorem mem_of_lookup_eq_some {α : Type} {l : List (String × α)} {x : String} {v : α}
    (h : l.lookup x = some v) : (x, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l' ih =>
    cases p with
    | mk pk pv =>
      simp only [List.lookup_cons] at h
      cases hq : (x == pk) with
      | true =>
        rw [hq] at h; simp only [Option.some.injEq] at h; subst h
        have := beq_iff_eq.1 hq; subst this; simp
      | false => rw [hq] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem rel_boolT {K : List CTy} {A : Env} (b : Bool) :
    Rel C K A (.bool b) (boolT (if b then .tt else .ff)) := by
  cases b <;> exact ⟨by simp [ev, denWith, boolT, enc, Tm.tt, Tm.ff], by simp [boolT, TyOK]⟩

private theorem rel_bvLit_zero {K : List CTy} {A : Env} {w : Nat} {w0 : Width} (hw : w0.bits = w) :
    Rel C K A (.word w0 0) (bvLit w 0) := by
  subst hw
  exact ⟨by simp [ev, denWith, bvLit, Tm.bvLit, enc], by simp [bvLit, TyOK]; exact Nat.two_pow_pos _⟩

set_option maxHeartbeats 400000 in
/-- Core of `loopK_while_ok` for `measure = none` after `ctlData` / `pure none`. -/
private theorem loopK_while_nomeas_body {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx}
    (hP : FragG cx.prog G) (hcx : CtxOK cx) {k : K} {c : Expr}
    {body : List Stmt} {after : M Tm}
    (hfc : fragE G c = true) (hndc : noDollarE c = true)
    (hfb : fragKSs G body = true) (hndb : noDollarSs body = true)
    (hkS : KStruct C Tot sf cx k) (haS : NextStruct C Tot sf cx after)
    {s s3 s' : St} {t : Tm} (ctl : Option Nat)
    (hctl_st : Step s s3 ∧ s3.env = s.env ∧ s3.eff = s.eff ∧ s3.fns = s.fns ∧
      s3.userFns = s.userFns ∧ s3.helpers = s.helpers ∧ s3.cert = s.cert ∧ s3.memo = s.memo)
    (h6 : (let stateTys := s.env.map fun p => p.2.ty
           let stateTy := tupleTy stateTys
           let resTy : RTy := Option.casesOn (motive := fun _ => RTy) ctl stateTy (fun d => .data d)
           let fname := (cx.self.map fun f => f.name).getD "law"
           let hidden := [s!"$loop{s.fns.size}.i", s!"$loop{s.fns.size}.hi", s!"$loop{s.fns.size}.first", s!"$loop{s.fns.size}.prev"]
           let done (ls : List String) : M Tm := do
             checkLocalTys (ls.zip stateTys)
             let t ← localsTuple ls []
             emit (Option.casesOn (motive := fun _ => Tm) ctl t (fun d => .op1 (.tag d 0) t))
           (do
             let (lf, ls) ← mkJoin s!"{fname}$loop" resTy true [] fun me _ => do
               let names := (← get).env.map fun p => p.1
               let again : M Tm := do
                 restoreScope names
                 checkLocalTys (names.zip stateTys)
                 emit (.call me (← localsTuple names []))
               let k' : K := {
                 resTy
                 brk := some (do restoreScope names; done names)
                 ret := Option.casesOn (motive := fun _ => Option (Tm → M Tm)) ctl none
                   (fun d => some fun fin => emit (.op1 (.tag d 1) fin)) }
               let cv ← asBool (← expr n cx c)
               let pre := (← get).eff
               modify fun st => { st with eff := #[] }
               let saved := (← get).env
               let bodyTm ← stmtsK n cx k' body again
               modify fun st => { st with env := saved, eff := #[] }
               let exit ← done names
               pure (seqs pre.toList (.ite cv bodyTm exit))
             let callTm ← localsTuple ls []
             let (j, _) ← mkJoin s!"{fname}$after" k.resTy false [resTy] fun _ xs => do
               let r := (xs.headD ⟨.lit .unit, .unit⟩).tm
               let nLen := ls.length
               let bindState (st : Tm) : M Unit := do
                 let tys := stateTys
                 modify fun st0 => { st0 with env := (ls.zip tys).zipIdx.map fun ((x0, T), j0) => (x0, ⟨proj nLen j0 st, T⟩) }
                 restoreScope ((← get).env.map (fun p => p.1) |>.filter fun x0 => !hidden.contains x0)
               Option.casesOn (motive := fun _ => M Tm) ctl
                 (do bindState r; after)
                 (fun _ => do
                   let retTm ← match k.ret with
                     | some f => f (.op1 (.untag 1) r)
                     | none => refuse "`return` outside a function"
                   bindState (.op1 (.untag 0) r)
                   let cont ← after
                   pure (.ite (.op1 (.isTag 1) r) retTm cont))
             emit (.call j (.call lf callTm)) : M Tm)) s3 = .ok (t, s')) :
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    ∀ K M brkNames RNext RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      NextSem C Tot sf cx K M s.fns.size after RNext →
      ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s →
        GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true →
        ∀ m ≤ M, OutK (fun _ ρ' res => RNext ρ' res) RRet RBrk
          (CoreSem.evalWhile m cx.prog ρ c none true 0 body) (ev C A t) := by
  have ih0 := ih n (Nat.le_refl n)
  let id := s.fns.size
  let hI := s!"$loop{id}.i"
  let hHi := s!"$loop{id}.hi"
  let hFirst := s!"$loop{id}.first"
  let hPrev := s!"$loop{id}.prev"
  let hidden := [hI, hHi, hFirst, hPrev]
  let stateTys := s.env.map fun p => p.2.ty
  let stateTy := tupleTy stateTys
  let fname := (cx.self.map fun f => f.name).getD "law"
  let resTy : RTy := Option.casesOn (motive := fun _ => RTy) ctl stateTy (fun d => .data d)
  obtain ⟨⟨lf, ls⟩, s4, hmj_lf, h7⟩ := bind_ok h6
  obtain ⟨hlf_eq, hls_eq, bTm, inner_lf, hbody_lf, hs4⟩ := mkJoin_ok (C := C) (sf := sf) hmj_lf
  subst lf
  have hs3_fns : s3.fns = s.fns := hctl_st.2.2.2.1
  have hs3_eff : s3.eff = s.eff := hctl_st.2.2.1
  have hkf_03 : KF s s3 := hctl_st.1.kf
  have hgs_03 : GS C Tot sf cx.prog s s3 := GS.of_eq hctl_st.2.2.2.2.1
  -- Unpack `lf` body (`mkJoin`)
  let locals_lf := visible s3.env
  let tys_lf := locals_lf.map (·.2.ty)
  let n_lf := tys_lf.length
  let nm_lf := s!"{s!"{fname}$loop"}${s3.fns.size}"
  let sPush_lf : St := { s3 with fns := s3.fns.push (nm_lf, { arg := tupleTy tys_lf, ret := resTy, body := .trap resTy }) }
  let env'_lf := locals_lf.zipIdx.map fun ((nm, v), j) => (nm, (⟨proj n_lf j (.var 0), v.ty⟩ : TT))
  let sBody0 : St := { sPush_lf with env := env'_lf, eff := #[] }
  simp only [↓reduceIte, List.append_nil] at hbody_lf hs4 hls_eq
  obtain ⟨stB0, sB0a, hgB0, hb1⟩ := bind_ok hbody_lf
  obtain ⟨hstB0, hsB0a⟩ := get_ok hgB0; rw [hstB0, hsB0a] at hb1
  let names := sBody0.env.map (·.1)
  obtain ⟨vC, sC0, heC, hb2a⟩ := bind_ok hb1
  obtain ⟨cv, sC, hasB, hb2⟩ := bind_ok hb2a
  obtain ⟨hsC_eq, hvC_ty, hcv_eq⟩ := asBool_ok hasB; subst sC0; subst hcv_eq
  obtain ⟨stC, sC_a, hgC, hb3⟩ := bind_ok hb2
  obtain ⟨hstC, hsC_a⟩ := get_ok hgC; rw [hstC, hsC_a] at hb3
  obtain ⟨_, sC1, hmC, hb4⟩ := bind_ok hb3
  have hsC1 := modify_ok hmC
  obtain ⟨stC1, sC1_a, hgC1, hb5⟩ := bind_ok hb4
  obtain ⟨hstC1, hsC1_a⟩ := get_ok hgC1; rw [hstC1, hsC1_a] at hb5
  obtain ⟨bodyTm, sB2, hsk_body, hb6⟩ := bind_ok hb5
  obtain ⟨_, sB3, hmB3, hb7⟩ := bind_ok hb6
  have hsB3 := modify_ok hmB3; rw [hsB3] at hb7
  obtain ⟨exitTm, sB4, hdone_exit, hb8⟩ := bind_ok hb7
  obtain ⟨hbTm_eq, hs_inner⟩ := pure_ok hb8; subst sB4
  have hlen_vis : ∀ (hnd3 : NodupEnv s3), names = ls ∧ names.length = stateTys.length := by
    intro hnd3
    have hvis3 : locals_lf = s3.env := visible_of_nodup hnd3
    have hnames_eq : names = locals_lf.map (·.1) := env'_map_fst locals_lf n_lf
    refine ⟨by rw [hnames_eq, hls_eq], ?_⟩
    rw [hnames_eq, hvis3, hctl_st.2.1]; simp [stateTys]
  have hdone_kf : ∀ {s0 s1 : St} {t0 : Tm},
      (do checkLocalTys (names.zip stateTys)
          let lt ← localsTuple names []
          emit (Option.casesOn (motive := fun _ => Tm) ctl lt (fun d => .op1 (.tag d 0) lt)) : M Tm) s0 = .ok (t0, s1) →
      s1 = { s0 with eff := #[] } ∧ (∀ A, allOk C A s0.eff.toList = false → ev C A t0 = .trap) := by
    intro s0 s1 t0 h0
    obtain ⟨_, sa, hchk, h1a⟩ := bind_ok h0; obtain ⟨rfl, _⟩ := checkLocalTys_ok hchk
    obtain ⟨lt, sb, hloc, h2a⟩ := bind_ok h1a; obtain ⟨rfl, _, _, _⟩ := localsTuple_ok hloc
    obtain ⟨rfl, rfl⟩ := emit_ok h2a
    exact ⟨rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl⟩
  let done' : M Tm := do
    checkLocalTys (names.zip stateTys)
    let t ← localsTuple names []
    emit (Option.casesOn (motive := fun _ => Tm) ctl t (fun d => .op1 (.tag d 0) t))
  let k' : K := {
    resTy := resTy
    brk := some (do restoreScope names; done')
    ret := Option.casesOn (motive := fun _ => Option (Tm → M Tm)) ctl none
      (fun d => some fun fin => emit (.op1 (.tag d 1) fin)) }
  let again' : M Tm := do
    restoreScope names
    checkLocalTys (names.zip stateTys)
    emit (.call s3.fns.size (← localsTuple names []))
  have hk'S : KStruct C Tot sf cx k' := by
    refine ⟨?_, ?_⟩
    · intro kr hkr fin s0 s1 t0 h0
      cases ctl with
      | none => simp [k'] at hkr
      | some d =>
        simp only [k', Option.some.injEq] at hkr; subst hkr
        obtain ⟨rfl, rfl⟩ := emit_ok h0
        exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, rfl,
          fun A hbad => by rw [ev_seqs, hbad]; rfl,
          fun A htrap => by
            rw [ev_seqs]; split
            · simp only [ev, denWith]; rw [show denWith C A fin = .trap from htrap]; rfl
            · rfl⟩
    · intro kb hkb s0 s1 t0 h0
      simp only [k', Option.some.injEq] at hkb; subst hkb
      obtain ⟨_, sa, hrs, h1a⟩ := bind_ok h0; have := restoreScope_ok hrs; subst sa
      obtain ⟨hs1a, htrap⟩ := hdone_kf h1a
      rw [hs1a]; exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, htrap⟩
  have hagain'S : NextStruct C Tot sf cx again' := by
    intro s0 s1 t0 h0
    obtain ⟨_, sa, hrs, h1a⟩ := bind_ok h0; have := restoreScope_ok hrs; subst sa
    obtain ⟨_, sb, hchk, h2a⟩ := bind_ok h1a; obtain ⟨rfl, _⟩ := checkLocalTys_ok hchk
    obtain ⟨lt, sc, hloc, h3a⟩ := bind_ok h2a; obtain ⟨rfl, _, _, _⟩ := localsTuple_ok hloc
    obtain ⟨rfl, rfl⟩ := emit_ok h3a
    exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl⟩
  obtain ⟨stC_step, ncC, gsC, outC⟩ := ih0.e cx c hfc hP sBody0 sC vC heC
  obtain ⟨kfB12, gsB12, htrapB12, hsemB12⟩ := ih0.sk cx body hP hcx hfb hndb k' again' sC1 sB2 bodyTm hk'S hagain'S hsk_body
  obtain ⟨hs_exit, _⟩ := hdone_kf hdone_exit
  have kfC_C1 : KF sC sC1 := by rw [hsC1]; exact KF.of_eq rfl rfl rfl
  have kfB24 : KF sB2 inner_lf := by rw [hs_exit]; exact KF.of_eq rfl rfl rfl
  have kf0_C1 : KF sBody0 sC1 := stC_step.kf.trans kfC_C1
  have gs0_C1 : GS C Tot sf cx.prog sBody0 sC1 :=
    GS.transK stC_step.kf kfC_C1 gsC (by rw [hsC1]; exact GS.of_eq rfl)
  have kfB_all : KF sBody0 inner_lf := kf0_C1.trans (kfB12.trans kfB24)
  have gsB_all : GS C Tot sf cx.prog sBody0 inner_lf :=
    GS.transK kf0_C1 (kfB12.trans kfB24) gs0_C1
      (GS.transK kfB12 kfB24 gsB12 (by rw [hs_exit]; exact GS.of_eq rfl))
  obtain ⟨kf_lf, gs_lf, hq_lf⟩ := mkJoin_close (C := C) (Tot := Tot) (sf := sf) (p := cx.prog)
    (s := s3) (s' := s4) (inner := inner_lf) (nm := nm_lf) (argT := tupleTy tys_lf) (retT := resTy)
    (bTm := bTm) (env' := env'_lf) hs4 kfB_all gsB_all
  obtain ⟨callTm0, s4a, hloc0, _⟩ := bind_ok h7
  obtain ⟨hs4a, _, _, _⟩ := localsTuple_ok hloc0; subst s4a
  obtain ⟨kf4', gs4', htrap4'_eff, htrap4'_call, hafter_sem⟩ :=
    loopK_after_ok (C := C) (Tot := Tot) (sf := sf) (sBase := s) (s_lf := s4)
      (fname := fname) (ls := ls) (hidden := hidden) (stateTys := stateTys) (ctl := ctl) (resTy := resTy) (lf := s3.fns.size)
      hkS haS h7
  have hs4_eff : s4.eff = s.eff := by rw [hs4, hs3_eff]
  have hs4_env : s4.env = s.env := by rw [hs4, hctl_st.2.1]
  have hkf_all : KF s s' := hkf_03.trans (kf_lf.trans kf4')
  have hgs_all : GS C Tot sf cx.prog s s' :=
    GS.transK hkf_03 (kf_lf.trans kf4') hgs_03 (GS.transK kf_lf kf4' gs_lf gs4')
  refine ⟨hkf_all, hgs_all, fun A hbad => htrap4'_eff A (by rw [hs4_eff]; exact hbad), ?_⟩
  -- Semantic part
  intro K M brkNames RNext RRet RBrk hkSem haSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
  have hhI_eq_s : hI = s!"$loop{id}.{"i"}" := by
    show (toString "$loop" ++ toString id) ++ (toString "." ++ toString "i") = _; exact String.append_assoc.symm
  have hhHi_eq_s : hHi = s!"$loop{id}.{"hi"}" := by
    show (toString "$loop" ++ toString id) ++ (toString "." ++ toString "hi") = _; exact String.append_assoc.symm
  have hhFirst_eq_s : hFirst = s!"$loop{id}.{"first"}" := by
    show (toString "$loop" ++ toString id) ++ (toString "." ++ toString "first") = _; exact String.append_assoc.symm
  have hhPrev_eq_s : hPrev = s!"$loop{id}.{"prev"}" := by
    show (toString "$loop" ++ toString id) ++ (toString "." ++ toString "prev") = _; exact String.append_assoc.symm
  have hhI_not : hI ∉ s.env.map (·.1) := by rw [hhI_eq_s]; exact freshDollar_not_mem_loop hfd (Nat.le_refl _) "i"
  have hhHi_not : hHi ∉ s.env.map (·.1) := by rw [hhHi_eq_s]; exact freshDollar_not_mem_loop hfd (Nat.le_refl _) "hi"
  have hhFirst_not : hFirst ∉ s.env.map (·.1) := by rw [hhFirst_eq_s]; exact freshDollar_not_mem_loop hfd (Nat.le_refl _) "first"
  have hhPrev_not : hPrev ∉ s.env.map (·.1) := by rw [hhPrev_eq_s]; exact freshDollar_not_mem_loop hfd (Nat.le_refl _) "prev"
  have hnd3 : NodupEnv s3 := by simp only [NodupEnv, hctl_st.2.1]; exact hnd
  have hvis3 : locals_lf = s3.env := visible_of_nodup hnd3
  obtain ⟨hnames_eq, hlen_names⟩ := hlen_vis hnd3
  have hls_val : ls = s.env.map (·.1) := by
    rw [hls_eq, show visible s3.env = s3.env from hvis3, hctl_st.2.1]
  have hnd_ls : nodupStr ls = true := by rw [hls_val]; exact hnd
  have hfilter_eq : ls.filter (fun z => !hidden.contains z) = s.env.map (·.1) := by
    rw [hls_val]
    exact List.filter_eq_self.2 (fun z hz => by
      simp only [hidden, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
        Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => hhI_not (h ▸ hz), fun h => hhHi_not (h ▸ hz),
        fun h => hhFirst_not (h ▸ hz), fun h => hhPrev_not (h ▸ hz)⟩)
  have hN3 : NC Tot s3 := ⟨by rw [hctl_st.2.1, hs3_fns]; exact hN.1,
    by rw [hs3_eff, hs3_fns]; exact hN.2.1,
    by rw [hs3_eff]; exact hN.2.2.1,
    by rw [hs3_fns, hctl_st.2.2.2.2.2.1]; exact hN.2.2.2⟩
  have hN4 : NC Tot s4 := by
    have hsz34 : s3.fns.size ≤ s4.fns.size := kf_lf.fns.size
    refine ⟨fun p hp => cb_mono hsz34 _ (hN3.1 p (by rw [hctl_st.2.1, ← hs4_env]; exact hp)),
      fun t ht => cb_mono hsz34 _ (hN3.2.1 t (by rw [hs3_eff, ← hs4_eff]; exact ht)),
      by rw [hs4_eff, ← hs3_eff]; exact hN3.2.2.1,
      kf_lf.fns.hw hN3.2.2.2⟩
  obtain ⟨dvs0, hdvs0_rel, hdvs0_lu⟩ := forall2_locals_of_envRel (C := C) (K := K) (A := A) (ρ := ρ)
    (locals := s4.env) (by rw [hs4_env]; exact hnd) (by rw [hs4_env]; exact hρ)
  have hloc_ev : ev C A callTm0 = .ok (tupV (encs K dvs0)) := by
    obtain ⟨-, ts0, hts0, rfl⟩ := localsTuple_ok hloc0
    have hts_eq : ts0 = s4.env.map (·.2) := by
      have hls_map : ls = s4.env.map (·.1) := by rw [hls_val, hs4_env]
      have aux : ∀ (l : List (String × TT)) (ys : List TT), nodupStr (l.map (·.1)) = true →
          Forall2 (fun nm tt => l.lookup nm = some tt) (l.map (·.1)) ys → ys = l.map (·.2) := by
        intro l
        induction l with
        | nil => intro ys _ h; cases ys with | nil => rfl | cons _ _ => exact h.elim
        | cons p l' ih =>
          intro ys hnd0 hf
          cases p with
          | mk pk pv =>
            cases ys with
            | nil => exact hf.elim
            | cons y0 ys' =>
              have h1 := hf.1; simp [List.lookup_cons] at h1; subst h1
              have hnot := nodupStr_not_mem_of_head hnd0
              have hf2 : Forall2 (fun nm tt => l'.lookup nm = some tt) (l'.map (·.1)) ys' := by
                have haux : ∀ (ns : List String) (zs : List TT), (∀ z ∈ ns, z ≠ pk) →
                    Forall2 (fun nm tt => (((pk, pv) :: l').lookup nm = some tt)) ns zs →
                    Forall2 (fun nm tt => l'.lookup nm = some tt) ns zs := by
                  intro ns
                  induction ns with
                  | nil => intro zs _ h0; cases zs with | nil => trivial | cons _ _ => exact h0.elim
                  | cons n0 ns' ihN =>
                    intro zs hne h0
                    cases zs with
                    | nil => exact h0.elim
                    | cons z0 zs' =>
                      have hne0 : (n0 == pk) = false := by simp [hne n0 (by simp)]
                      have h01 := h0.1; simp [List.lookup_cons, hne0] at h01
                      exact ⟨h01, ihN zs' (fun z hz => hne z (by simp [hz])) h0.2⟩
                exact haux (l'.map (·.1)) ys' (fun z hz heq => hnot (heq ▸ hz)) hf.2
              simp only [List.map_cons, List.cons.injEq, true_and]
              exact ih ys' (by simp only [List.map_cons, nodupStr, Bool.and_eq_true] at hnd0; exact hnd0.2) hf2
      exact aux s4.env ts0 (by rw [hs4_env]; exact hnd) (by rw [← hls_map]; exact hts0)
    subst hts_eq
    simp only [List.append_nil, List.map_map]
    have hrel_tm : Forall2 (fun t v => ev C A t = .ok v) (s4.env.map fun p => p.2.tm) (encs K dvs0) := by
      have aux : ∀ (l : List (String × TT)) (ds : List DV),
          Forall2 (fun p dv => Rel C K A dv p.2) l ds →
          Forall2 (fun t v => ev C A t = .ok v) (l.map fun p => p.2.tm) (encs K ds) := by
        intro l
        induction l with
        | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
        | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1.1, ih _ h0.2⟩
      exact aux s4.env dvs0 hdvs0_rel
    exact ev_tupleTm_ok hrel_tm
  obtain ⟨hq_B, hsf_lf⟩ := hq_lf K O (hG.q.sub hkf_03 kf4')
  have hGP_B : GP C Tot sf cx.prog (s3.fns.size :: O) sBody0 inner_lf K M :=
    ⟨hq_B, fun g gi hgi hci m' hm' =>
      hG.call g gi (kf4'.fns.users g gi (by rw [hs4]; exact hgi)) hci m' hm',
      hG.dok, hG.hok⟩
  have hN_B0 : NC Tot sBody0 := nc_of_mkJoin (Tot := Tot) (s := s3) (nm := nm_lf) (argT := tupleTy tys_lf) (retT := resTy) (locals := locals_lf) (n := n_lf) hN3
  have hnd_B0 : NodupEnv sBody0 := by simp only [NodupEnv, sBody0, env'_lf, env'_map_fst, hvis3]; exact hnd3
  have hfd_B0 : FreshDollar sBody0 := by
    intro p hp
    have hmem : p.1 ∈ s.env.map (·.1) := by
      have h1 : p.1 ∈ sBody0.env.map (·.1) := List.mem_map.2 ⟨p, hp, rfl⟩
      rw [show sBody0.env.map (·.1) = locals_lf.map (·.1) from env'_map_fst locals_lf n_lf, hvis3, hctl_st.2.1] at h1
      exact h1
    obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hmem
    have hd := hfd q hq
    rw [hqp] at hd
    have hsz_lt : s.fns.size < sBody0.fns.size := by simp [sBody0, sPush_lf, hs3_fns]
    exact dollarKeyOK_mono (Nat.le_of_lt hsz_lt) (.inl hsz_lt) hd
  have hnd_C : NodupEnv sC := (nodupEnv_frag (cx := cx) ih hP n (Nat.le_succ n)).1 c hfc sBody0 sC vC heC hnd_B0
  have hnd_C1 : NodupEnv sC1 := by simp only [NodupEnv, hsC1]; exact hnd_C
  have hN_C : NC Tot sC := (ncC (hGP_B.sub (KF.refl sBody0) (kfC_C1.trans (kfB12.trans kfB24))).q.tp hN_B0).1
  have hN_C1 : NC Tot sC1 := by
    rw [hsC1]; exact ⟨hN_C.1, by simp, by simp, hN_C.2.2.2⟩
  have hunf_lf : ∀ (dvs : List DV), C s3.fns.size (tupV (encs K dvs)) = ev C (fun _ => tupV (encs K dvs)) bTm := by
    intro dvs; rw [Unf.unf (C := C) (sf := sf) s3.fns.size (tupV (encs K dvs)), hsf_lf]
  -- Main induction on Core fuel `mf` for `LoopFnOK` of `C s3.fns.size`!
  have hwhile_ind : ∀ (mf : Nat), mf ≤ M →
      ∀ (ρ_cur : VEnv) (first : Bool) (prev : Nat) (dvs : List DV),
        (∀ z, (ρ_cur.lookup z).isSome = true ↔ z ∈ s.env.map (·.1)) →
        HasScope cx.muts ρ_cur →
        Forall2 (fun T dv => TyOK K T dv) stateTys dvs →
        Forall2 (fun nm dv => ρ_cur.lookup nm = some dv) ls dvs →
        LoopFnOK C K cx.prog cx ls hidden stateTys ctl
          (CoreSem.evalWhile mf cx.prog ρ_cur c none first prev body) (C s3.fns.size (tupV (encs K dvs))) := by
    intro mf
    induction mf with
    | zero => intro _ _ _ _ _ _ _ _ _; trivial
    | succ mf' ihW =>
      intro hmf ρ_cur first prev dvs hdom_cur hsc_cur hdvs_tys hdvs_lu
      have hTys_loc : Forall2 (fun p dv => TyOK K p.2.ty dv) locals_lf dvs := by
        have aux : ∀ (l : List (String × TT)) (ds : List DV),
            Forall2 (fun T dv => TyOK K T dv) (l.map (·.2.ty)) ds →
            Forall2 (fun p dv => TyOK K p.2.ty dv) l ds := by
          intro l
          induction l with
          | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
          | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
        exact aux locals_lf dvs (by rw [hvis3, hctl_st.2.1]; exact hdvs_tys)
      have hLu_loc : Forall2 (fun p dv => ρ_cur.lookup p.1 = some dv) locals_lf dvs := by
        have aux : ∀ (l : List (String × TT)) (ds : List DV),
            Forall2 (fun nm dv => ρ_cur.lookup nm = some dv) (l.map (·.1)) ds →
            Forall2 (fun p dv => ρ_cur.lookup p.1 = some dv) l ds := by
          intro l
          induction l with
          | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
          | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
        exact aux locals_lf dvs (by rw [← hls_eq]; exact hdvs_lu)
      let Aa : Env := fun _ => tupV (encs K dvs)
      have hEnvB0 : EnvRel C K Aa ρ_cur sBody0.env := by
        have h1 := envRel_of_mkJoin (C := C) (K := K) (ρ := ρ_cur) (locals := locals_lf) (dvs := dvs) (extraVs := [])
          (by rw [hvis3]; exact hnd3) hTys_loc hLu_loc (fun z hz => by rw [← hls_eq, hls_val]; exact (hdom_cur z).1 hz)
        simpa [sBody0, sPush_lf, env'_lf, n_lf, tys_lf, List.append_nil, Aa] using h1
      rw [hunf_lf dvs, hbTm_eq]
      simp only [CoreSem.evalWhile]
      have houtC := outC K Aa mf' ρ_cur (s3.fns.size :: O) hN_B0
        ((hGP_B.sub (KF.refl sBody0) (kfC_C1.trans (kfB12.trans kfB24))).mono (by omega)) hEnvB0 rfl
      cases hevC : CoreSem.eval mf' cx.prog ρ_cur c with
      | err => simp [Clever.Kernel.CoreSem.err_bind, LoopFnOK]
      | trap =>
        rw [hevC] at houtC
        simp only [Clever.Kernel.CoreSem.trap_bind, LoopFnOK]
        rw [ev_seqs]
        rcases houtC with hbad | ⟨htrap, -⟩
        · rw [hbad]; rfl
        · split
          · simp only [ev, denWith]; rw [show denWith C Aa vC.tm = .trap from htrap]; rfl
          · rfl
      | ok resC =>
        obtain ⟨cvVal, ρ1⟩ := resC
        rw [hevC] at houtC
        obtain ⟨hokC, hrelC, hEnvC⟩ := houtC
        have hdom1_eq : ∀ z, (ρ1.lookup z).isSome = (ρ_cur.lookup z).isSome :=
          (eval_dom_eq cx.prog mf').1 ρ_cur c cvVal ρ1 hevC
        have hdom1 : ∀ z, (ρ1.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := fun z => by
          rw [hdom1_eq z]; exact hdom_cur z
        have hdol1_c : ∀ z, noDollar z = false → ρ1.lookup z = ρ_cur.lookup z := by
          have h1 := (noDollar_envEq_core cx.prog mf').1 ρ_cur ρ_cur c (EnvEq.refl _) hndc
          rw [hevC] at h1; exact h1.2.2
        rw [ev_seqs, ite_eq_left hokC]
        cases cvVal with
        | bool b =>
          have hcv_ev : ev C Aa vC.tm = .ok (.bool b) := (rel_bool.1 hrelC).2
          cases b with
          | false =>
            simp only [Clever.Kernel.CoreSem.ok_bind, pure]
            have hite : ev C Aa (.ite vC.tm bodyTm exitTm) = ev C Aa exitTm := by
              simp only [ev, denWith] at hcv_ev ⊢; rw [hcv_ev]; rfl
            rw [hite]
            obtain ⟨-, -, hdone_ev⟩ := loopK_done_ok (C := C) hlen_names hdone_exit
            have hsc_n : HasScope names ρ1 := fun y hy => (hdom1 y).2 (by rw [hnames_eq, hls_val] at hy; exact hy)
            obtain ⟨dvs_ex, h1, h2, h3⟩ := hdone_ev K Aa ρ1 (by rw [hsC1]; exact hEnvC) hsc_n rfl
            cases ctl with
            | none => exact ⟨ρ1, dvs_ex, h1, by rw [← hnames_eq]; exact h2, fun _ _ => rfl, h3⟩
            | some d => exact ⟨ρ1, dvs_ex, h1, by rw [← hnames_eq]; exact h2, fun _ _ => rfl, h3⟩
          | true =>
            simp only [Clever.Kernel.CoreSem.ok_bind]
            have hite : ev C Aa (.ite vC.tm bodyTm exitTm) = ev C Aa bodyTm := by
              simp only [ev, denWith] at hcv_ev ⊢; rw [hcv_ev]; rfl
            rw [hite]
            have hfd_C1 : FreshDollar sC1 := by
              have hfd_C := freshDollar_of_envRel (C := C) (K := K) (A := Aa) hnd_B0 hnd_C hfd_B0
                stC_step.kf.fns.size hEnvB0 hEnvC (fun z hz => by rw [hdom1_eq z]; exact hz) hdol1_c
              simp only [FreshDollar, hsC1]; exact hfd_C
            have hsc_m1 : HasScope cx.muts ρ1 :=
              hasScope_of_dom hsc_cur (fun z hz => by rw [hdom1_eq z]; exact hz)
            have hsc_n1 : HasScope names ρ1 := fun y hy => (hdom1 y).2 (by rw [hnames_eq, hls_val] at hy; exact hy)
            have hk'Sem := (loopK_k'_ok (C := C) (Tot := Tot) (sf := sf) (hidden := hidden) (ctl := ctl) (resTy := resTy) hcx hlen_names).2 K M
            have hAgainSem : NextSem C Tot sf cx K M sC1.fns.size again'
                (fun ρ2 res =>
                  (∀ z, (ρ1.lookup z).isSome = true → (ρ2.lookup z).isSome = true) →
                  LoopFnOK C K cx.prog cx ls hidden stateTys ctl
                    (CoreSem.evalWhile mf' cx.prog (CoreSem.restore ρ1 ρ2) c none false 0 body) res) := by
              intro sa sb t_n hn An ρ2 On hNa hnda hfda hFa hGPa hρa hsca hoka hdom2
              obtain ⟨-, -, hag⟩ := loopK_again_ok (C := C) hlen_names hn
              have hsc_n2 : HasScope names ρ2 := fun y hy => hdom2 y (hsc_n1 y hy)
              obtain ⟨dvs_next, hntys, hnlu, hnev⟩ := hag K An ρ2 hρa hsc_n2 hoka
              rw [hnev]
              let ρ_next := CoreSem.restore ρ1 ρ2
              have hdom_next : ∀ z, (ρ_next.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := fun z => by
                simp only [ρ_next, lookup_restore_isSome]; exact hdom1 z
              have hlu_eq : ∀ z ∈ ls, ρ_next.lookup z = ρ2.lookup z := by
                intro z hz
                simp only [ρ_next, lookup_restore]
                have h1 := (hdom1 z).2 (by rw [← hls_val]; exact hz)
                have h2 := hdom2 z h1
                cases hr1 : ρ1.lookup z with
                | none => rw [hr1] at h1; cases h1
                | some v1 => cases hr2 : ρ2.lookup z with | none => rw [hr2] at h2; cases h2 | some v2 => rfl
              have hnlu' : Forall2 (fun nm dv => ρ_next.lookup nm = some dv) ls dvs_next := by
                have aux : ∀ (ns : List String) (ds : List DV), (∀ z ∈ ns, z ∈ ls) →
                    Forall2 (fun nm dv => ρ2.lookup nm = some dv) ns ds →
                    Forall2 (fun nm dv => ρ_next.lookup nm = some dv) ns ds := by
                  intro ns
                  induction ns with
                  | nil => intro ds _ h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
                  | cons z0 ns' ih =>
                    intro ds hsub h0
                    cases ds with
                    | nil => exact h0.elim
                    | cons d0 ds' =>
                      exact ⟨by dsimp only; rw [hlu_eq z0 (hsub z0 (by simp))]; exact h0.1, ih ds' (fun z hz => hsub z (by simp [hz])) h0.2⟩
                exact aux ls dvs_next (fun _ h => h) (by rw [← hnames_eq]; exact hnlu)
              have hsc_next : HasScope cx.muts ρ_next :=
                hasScope_of_dom hsc_m1 (fun z hz => by simp only [ρ_next, lookup_restore_isSome]; exact hz)
              exact ihW (by omega) ρ_next false 0 dvs_next hdom_next hsc_next hntys hnlu'
            have hbody_sem := hsemB12 K M names _ _ _ hk'Sem hAgainSem Aa ρ1 (s3.fns.size :: O)
              hN_C1 hnd_C1 hfd_C1 (hGP_B.sub kf0_C1 kfB24) (by rw [hsC1]; exact hEnvC) hsc_m1 hsc_n1
              (by rw [hsC1]; rfl) mf' (by omega)
            cases hbk : CoreSem.execsK mf' cx.prog ρ1 body with
            | err => simp [Clever.Kernel.CoreSem.err_bind, LoopFnOK]
            | trap => rw [hbk] at hbody_sem; simpa [Clever.Kernel.CoreSem.trap_bind, LoopFnOK, OutK] using hbody_sem
            | ok o_b =>
              rw [hbk] at hbody_sem
              have hdom_bk := (evalK_dom_core cx.prog mf').2.1 ρ1 body o_b hbk
              cases o_b with
              | val dv_b ρ2 => exact hbody_sem hdom_bk
              | brk ρ2 =>
                simp only [Clever.Kernel.CoreSem.ok_bind, pure]
                obtain ⟨ρ_x, dvs_x, h1, h2, h3, h4⟩ := hbody_sem
                refine ⟨ρ_x, dvs_x, h1, by rw [← hnames_eq]; exact h2, fun y hy => ?_, h4⟩
                have hy_s : y ∈ s.env.map (·.1) := by rw [← hfilter_eq]; exact hy
                have hy_dom1 : (ρ1.lookup y).isSome = true := (hdom1 y).2 hy_s
                have hy_dom2 : (ρ2.lookup y).isSome = true := hdom_bk y hy_dom1
                have hy_rest : (CoreSem.restore ρ1 ρ2).lookup y = ρ2.lookup y := by
                  rw [lookup_restore]
                  cases hr1 : ρ1.lookup y with
                  | none => rw [hr1] at hy_dom1; cases hy_dom1
                  | some v1 => cases hr2 : ρ2.lookup y with | none => rw [hr2] at hy_dom2; cases hy_dom2 | some v2 => rfl
                rw [hy_rest]; exact h3 y (by rw [hnames_eq]; exact hy)
              | ret dv_b ρ2 =>
                simp only [Clever.Kernel.CoreSem.ok_bind, pure]
                have hlu_m : ∀ y ∈ cx.muts, ρ2.lookup y = (CoreSem.restore ρ1 ρ2).lookup y := by
                  intro y hy
                  have hy_dom1 : (ρ1.lookup y).isSome = true := hsc_m1 y hy
                  have hy_dom2 : (ρ2.lookup y).isSome = true := hdom_bk y hy_dom1
                  rw [lookup_restore]
                  cases hr1 : ρ1.lookup y with
                  | none => rw [hr1] at hy_dom1; cases hy_dom1
                  | some v1 => cases hr2 : ρ2.lookup y with | none => rw [hr2] at hy_dom2; cases hy_dom2 | some v2 => rfl
                have hret_congr := hk'Sem.2.2.1 dv_b ρ2 (CoreSem.restore ρ1 ρ2) (ev C Aa bodyTm) hlu_m hbody_sem
                simpa [hnames_eq] using hret_congr
        | _ => simp [Clever.Kernel.CoreSem.ok_bind, LoopFnOK]
  have hdom_ρ : ∀ z, (ρ.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := fun z => by
    rw [envRel_dom_iff hρ]; exact env_mem_map_iff_lookup.symm
  have hdvs0_tys : Forall2 (fun T dv => TyOK K T dv) stateTys dvs0 := by
    have aux : ∀ (l : List (String × TT)) (ds : List DV),
        Forall2 (fun p dv => Rel C K A dv p.2) l ds →
        Forall2 (fun T dv => TyOK K T dv) (l.map (·.2.ty)) ds := by
      intro l
      induction l with
      | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
      | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1.2, ih _ h0.2⟩
    simp only [stateTys]; rw [← hs4_env]; exact aux s4.env dvs0 hdvs0_rel
  have hdvs0_lu' : Forall2 (fun nm dv => ρ.lookup nm = some dv) ls dvs0 := by
    have aux : ∀ (l : List (String × TT)) (ds : List DV),
        Forall2 (fun p dv => ρ.lookup p.1 = some dv) l ds →
        Forall2 (fun nm dv => ρ.lookup nm = some dv) (l.map (·.1)) ds := by
      intro l
      induction l with
      | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
      | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
    have hls_map : ls = s4.env.map (·.1) := by rw [hls_val, hs4_env]
    rw [hls_map]; exact aux s4.env dvs0 hdvs0_lu
  have hloop_res := hwhile_ind m hm ρ true 0 dvs0 hdom_ρ hsc_m hdvs0_tys hdvs0_lu'
  have hdom_while : ∀ dv ρ', CoreSem.evalWhile m cx.prog ρ c none true 0 body = .ok (.val dv ρ') →
      ∀ z, (ρ'.lookup z).isSome = (ρ.lookup z).isSome :=
    fun dv ρ' hw => (evalK_dom_core cx.prog m).2.2.2.2 ρ c none true 0 body (.val dv ρ') hw
  have hlf_lt : s3.fns.size < s4.fns.size := by
    rw [hs4]; simp only [Array.set!, Array.size_setIfInBounds]
    exact Nat.lt_of_lt_of_le (show s3.fns.size < sBody0.fns.size by
      simp only [sBody0, sPush_lf, Array.size_push]; exact Nat.lt_succ_self _) kfB_all.fns.size
  have hafter := hafter_sem hnd_ls (by rw [← hnames_eq]; exact hlen_names.symm) hfilter_eq
    (Nat.le_trans hkf_03.fns.size kf_lf.fns.size) hlf_lt rfl
  exact hafter K M brkNames RNext RRet RBrk hkSem haSem A ρ O callTm0 (tupV (encs K dvs0))
    (CoreSem.evalWhile m cx.prog ρ c none true 0 body) hN4 hnd hfd
    (hG.sub (hkf_03.trans kf_lf) (KF.refl s')) (by rw [hs4_eff]; exact hok)
    hloc0 hloc_ev hsc_m hdom_ρ hdom_while hloop_res

set_option maxHeartbeats 400000 in
/-- Core of `loopK_while_ok` for `measure = some m` after `ctlData` / `pure none`. -/
private theorem loopK_while_meas_body {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx}
    (hP : FragG cx.prog G) (hcx : CtxOK cx) {k : K} {c meas : Expr} {w : Nat} {w0 : Width}
    {body : List Stmt} {after : M Tm}
    (hw0 : w0.bits = w)
    (hfc : fragE G c = true) (hndc : noDollarE c = true)
    (hfm : fragE G meas = true) (hndm : noDollarE meas = true)
    (hfb : fragKSs G body = true) (hndb : noDollarSs body = true)
    (hkS : KStruct C Tot sf cx k) (haS : NextStruct C Tot sf cx after)
    {s s_ty s1 s2 s3 s' : St} {t : Tm} {u1 u2 : Unit} (ctl : Option Nat)
    (hty_q : TyQ s s_ty)
    (hbv1 : bindVar s!"$loop{s.fns.size}.first" (boolT .tt) s_ty = .ok (u1, s1))
    (hbv2 : bindVar s!"$loop{s.fns.size}.prev" (bvLit w 0) s1 = .ok (u2, s2))
    (hctl_st : Step s2 s3 ∧ s3.env = s2.env ∧ s3.eff = s2.eff ∧ s3.fns = s2.fns ∧
      s3.userFns = s2.userFns ∧ s3.helpers = s2.helpers ∧ s3.cert = s2.cert ∧ s3.memo = s2.memo)
    (h6 : (let stateTys := s2.env.map fun p => p.2.ty
           let stateTy := tupleTy stateTys
           let resTy : RTy := Option.casesOn (motive := fun _ => RTy) ctl stateTy (fun d => .data d)
           let fname := (cx.self.map fun f => f.name).getD "law"
           let hidden := [s!"$loop{s.fns.size}.i", s!"$loop{s.fns.size}.hi", s!"$loop{s.fns.size}.first", s!"$loop{s.fns.size}.prev"]
           let done (ls : List String) : M Tm := do
             checkLocalTys (ls.zip stateTys)
             let t ← localsTuple ls []
             emit (Option.casesOn (motive := fun _ => Tm) ctl t (fun d => .op1 (.tag d 0) t))
           (do
             let (lf, ls) ← mkJoin s!"{fname}$loop" resTy true [] fun me _ => do
               let names := (← get).env.map fun p => p.1
               let again : M Tm := do
                 restoreScope names
                 checkLocalTys (names.zip stateTys)
                 emit (.call me (← localsTuple names []))
               let k' : K := {
                 resTy
                 brk := some (do restoreScope names; done names)
                 ret := Option.casesOn (motive := fun _ => Option (Tm → M Tm)) ctl none
                   (fun d => some fun fin => emit (.op1 (.tag d 1) fin)) }
               let cv ← asBool (← expr n cx c)
               let pre := (← get).eff
               modify fun st => { st with eff := #[] }
               let saved := (← get).env
               let bodyTm ← do
                 let mv ← expr n cx meas
                 if mv.ty != .bv w then throw "kernel translation: measure type mismatch"
                 record mv.tm
                 let first ← lookupVar s!"$loop{s.fns.size}.first"
                 let prev ← lookupVar s!"$loop{s.fns.size}.prev"
                 bindVar s!"$loop{s.fns.size}.prev" mv
                 bindVar s!"$loop{s.fns.size}.first" (boolT .ff)
                 let pre2 := (← get).eff
                 modify fun st => { st with eff := #[] }
                 let b ← stmtsK n cx k' body again
                 pure (seqs pre2.toList
                   (.assert resTy (.bor first.tm (.op2 (.cmp .ult) mv.tm prev.tm)) b))
               modify fun st => { st with env := saved, eff := #[] }
               let exit ← done names
               pure (seqs pre.toList (.ite cv bodyTm exit))
             let callTm ← localsTuple ls []
             let (j, _) ← mkJoin s!"{fname}$after" k.resTy false [resTy] fun _ xs => do
               let r := (xs.headD ⟨.lit .unit, .unit⟩).tm
               let nLen := ls.length
               let bindState (st : Tm) : M Unit := do
                 let tys := stateTys
                 modify fun st0 => { st0 with env := (ls.zip tys).zipIdx.map fun ((x0, T), j0) => (x0, ⟨proj nLen j0 st, T⟩) }
                 restoreScope ((← get).env.map (fun p => p.1) |>.filter fun x0 => !hidden.contains x0)
               Option.casesOn (motive := fun _ => M Tm) ctl
                 (do bindState r; after)
                 (fun _ => do
                   let retTm ← match k.ret with
                     | some f => f (.op1 (.untag 1) r)
                     | none => refuse "`return` outside a function"
                   bindState (.op1 (.untag 0) r)
                   let cont ← after
                   pure (.ite (.op1 (.isTag 1) r) retTm cont))
             emit (.call j (.call lf callTm)) : M Tm)) s3 = .ok (t, s')) :
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    ∀ K M brkNames RNext RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      NextSem C Tot sf cx K M s.fns.size after RNext →
      ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s →
        GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true →
        ∀ m ≤ M, OutK (fun _ ρ' res => RNext ρ' res) RRet RBrk
          (CoreSem.evalWhile m cx.prog ρ c (some meas) true 0 body) (ev C A t) := by
  have ih0 := ih n (Nat.le_refl n)
  let id := s.fns.size
  let hI := s!"$loop{id}.i"
  let hHi := s!"$loop{id}.hi"
  let hFirst := s!"$loop{id}.first"
  let hPrev := s!"$loop{id}.prev"
  let hidden := [hI, hHi, hFirst, hPrev]
  have hs1 := bindVar_ok hbv1
  have hs2 := bindVar_ok hbv2
  let stateTys := s2.env.map fun p => p.2.ty
  let stateTy := tupleTy stateTys
  let fname := (cx.self.map fun f => f.name).getD "law"
  let resTy : RTy := Option.casesOn (motive := fun _ => RTy) ctl stateTy (fun d => .data d)
  obtain ⟨⟨lf, ls⟩, s4, hmj_lf, h7⟩ := bind_ok h6
  obtain ⟨hlf_eq, hls_eq, bTm, inner_lf, hbody_lf, hs4⟩ := mkJoin_ok (C := C) (sf := sf) hmj_lf
  subst lf
  have hs_ty_env : s_ty.env = s.env := hty_q.1
  have hs_ty_eff : s_ty.eff = s.eff := hty_q.2.1
  have hs_ty_fns : s_ty.fns = s.fns := hty_q.2.2.1.1
  have hs2_fns : s2.fns = s.fns := by rw [hs2, hs1, hs_ty_fns]
  have hs3_fns : s3.fns = s.fns := by rw [hctl_st.2.2.2.1, hs2_fns]
  have hs3_eff : s3.eff = s.eff := by rw [hctl_st.2.2.1, hs2, hs1, hs_ty_eff]
  have hkf_01 : KF s s_ty := hty_q.step.kf
  have hgs_01 : GS C Tot sf cx.prog s s_ty := hty_q.gs
  have hkf_12 : KF s_ty s2 := by rw [hs2, hs1]; exact KF.of_eq rfl rfl rfl
  have hgs_12 : GS C Tot sf cx.prog s_ty s2 := by rw [hs2, hs1]; exact GS.of_eq rfl
  have hkf_02 : KF s s2 := hkf_01.trans hkf_12
  have hgs_02 : GS C Tot sf cx.prog s s2 := GS.transK hkf_01 hkf_12 hgs_01 hgs_12
  have hkf_03 : KF s s3 := hkf_02.trans hctl_st.1.kf
  have hgs_03 : GS C Tot sf cx.prog s s3 :=
    GS.transK hkf_02 hctl_st.1.kf hgs_02 (GS.of_eq hctl_st.2.2.2.2.1)
  have hhFirst_ne_hPrev : hFirst ≠ hPrev := fun heq => by
    have h1 := congrArg (fun (s : String) => s.toList) heq
    simp only [hFirst, hPrev, String.toList_append, List.append_cancel_left_eq] at h1
    cases h1
  have hnodol_hFirst : noDollar hFirst = false := by
    rw [show hFirst = "$loop" ++ (toString id ++ ".first") from String.append_assoc]
    exact noDollar_prefix "$loop" (toString id ++ ".first") rfl
  have hnodol_hPrev : noDollar hPrev = false := by
    rw [show hPrev = "$loop" ++ (toString id ++ ".prev") from String.append_assoc]
    exact noDollar_prefix "$loop" (toString id ++ ".prev") rfl
  -- Unpack `lf` body (`mkJoin`)
  let locals_lf := visible s3.env
  let tys_lf := locals_lf.map (·.2.ty)
  let n_lf := tys_lf.length
  let nm_lf := s!"{s!"{fname}$loop"}${s3.fns.size}"
  let sPush_lf : St := { s3 with fns := s3.fns.push (nm_lf, { arg := tupleTy tys_lf, ret := resTy, body := .trap resTy }) }
  let env'_lf := locals_lf.zipIdx.map fun ((nm, v), j) => (nm, (⟨proj n_lf j (.var 0), v.ty⟩ : TT))
  let sBody0 : St := { sPush_lf with env := env'_lf, eff := #[] }
  simp only [↓reduceIte, List.append_nil] at hbody_lf hs4 hls_eq
  obtain ⟨stB0, sB0a, hgB0, hb1⟩ := bind_ok hbody_lf
  obtain ⟨hstB0, hsB0a⟩ := get_ok hgB0; rw [hstB0, hsB0a] at hb1
  let names := sBody0.env.map (·.1)
  obtain ⟨vC, sC0, heC, hb2a⟩ := bind_ok hb1
  obtain ⟨cv, sC, hasB, hb2⟩ := bind_ok hb2a
  obtain ⟨hsC_eq, hvC_ty, hcv_eq⟩ := asBool_ok hasB; subst sC0; subst hcv_eq
  obtain ⟨stC, sC_a, hgC, hb3⟩ := bind_ok hb2
  obtain ⟨hstC, hsC_a⟩ := get_ok hgC; rw [hstC, hsC_a] at hb3
  obtain ⟨_, sC1, hmC, hb4⟩ := bind_ok hb3
  have hsC1 := modify_ok hmC
  obtain ⟨stC1, sC1_a, hgC1, hb5⟩ := bind_ok hb4
  obtain ⟨hstC1, hsC1_a⟩ := get_ok hgC1; rw [hstC1, hsC1_a] at hb5
  -- Unpack measured bodyTm
  obtain ⟨mv, sM, heM, hm1⟩ := bind_ok hb5
  split at hm1
  · obtain ⟨_, _, hth, _⟩ := bind_ok hm1; exact absurd hth throw_ne
  rename_i hne_mv
  have hmv_ty : mv.ty = .bv w := by
    cases hq : (mv.ty == .bv w) with
    | true => exact beq_iff_eq.1 hq
    | false => simp [bne, hq] at hne_mv
  obtain ⟨_, sM1, hrecM, hm3⟩ := bind_ok hm1
  obtain ⟨firstTT, sM1a, hlu_f, hm4⟩ := bind_ok hm3
  obtain ⟨hsM1a, hf_lu⟩ := lookupVar_ok hlu_f; rw [hsM1a] at hm4
  obtain ⟨prevTT, sM1b, hlu_p, hm5⟩ := bind_ok hm4
  obtain ⟨hsM1b, hp_lu⟩ := lookupVar_ok hlu_p; rw [hsM1b] at hm5
  obtain ⟨_, sM2, hbv_p, hm6⟩ := bind_ok hm5
  have hsM2 := bindVar_ok hbv_p
  obtain ⟨_, sM3, hbv_f, hm7⟩ := bind_ok hm6
  have hsM3 := bindVar_ok hbv_f
  obtain ⟨stM3, sM3a, hgM3, hm8⟩ := bind_ok hm7
  obtain ⟨hstM3, hsM3a⟩ := get_ok hgM3; rw [hstM3, hsM3a] at hm8
  obtain ⟨_, sM4, hmM4, hm9⟩ := bind_ok hm8
  have hsM4 := modify_ok hmM4
  obtain ⟨b_tm, sB2, hsk_body, hm10⟩ := bind_ok hm9
  obtain ⟨bodyTm, sB2_a, hp_bt, hb6⟩ := bind_ok hm10
  obtain ⟨hbodyTm_eq, hsB2_a⟩ := pure_ok hp_bt; rw [hsB2_a] at hb6
  obtain ⟨_, sB3, hmB3, hb7⟩ := bind_ok hb6
  have hsB3 := modify_ok hmB3; rw [hsB3] at hb7
  obtain ⟨exitTm, sB4, hdone_exit, hb8⟩ := bind_ok hb7
  obtain ⟨hbTm_eq, hs_inner⟩ := pure_ok hb8; subst sB4
  have hlen_vis : ∀ (hnd3 : NodupEnv s3), names = ls ∧ names.length = stateTys.length := by
    intro hnd3
    have hvis3 : locals_lf = s3.env := visible_of_nodup hnd3
    have hnames_eq : names = locals_lf.map (·.1) := env'_map_fst locals_lf n_lf
    refine ⟨by rw [hnames_eq, hls_eq], ?_⟩
    rw [hnames_eq, hvis3, hctl_st.2.1]; simp [stateTys]
  have hdone_kf : ∀ {s0 s1 : St} {t0 : Tm},
      (do checkLocalTys (names.zip stateTys)
          let lt ← localsTuple names []
          emit (Option.casesOn (motive := fun _ => Tm) ctl lt (fun d => .op1 (.tag d 0) lt)) : M Tm) s0 = .ok (t0, s1) →
      s1 = { s0 with eff := #[] } ∧ (∀ A, allOk C A s0.eff.toList = false → ev C A t0 = .trap) := by
    intro s0 s1 t0 h0
    obtain ⟨_, sa, hchk, h1a⟩ := bind_ok h0; obtain ⟨rfl, _⟩ := checkLocalTys_ok hchk
    obtain ⟨lt, sb, hloc, h2a⟩ := bind_ok h1a; obtain ⟨rfl, _, _, _⟩ := localsTuple_ok hloc
    obtain ⟨rfl, rfl⟩ := emit_ok h2a
    exact ⟨rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl⟩
  let done' : M Tm := do
    checkLocalTys (names.zip stateTys)
    let t ← localsTuple names []
    emit (Option.casesOn (motive := fun _ => Tm) ctl t (fun d => .op1 (.tag d 0) t))
  let k' : K := {
    resTy := resTy
    brk := some (do restoreScope names; done')
    ret := Option.casesOn (motive := fun _ => Option (Tm → M Tm)) ctl none
      (fun d => some fun fin => emit (.op1 (.tag d 1) fin)) }
  let again' : M Tm := do
    restoreScope names
    checkLocalTys (names.zip stateTys)
    emit (.call s3.fns.size (← localsTuple names []))
  have hk'S : KStruct C Tot sf cx k' := by
    refine ⟨?_, ?_⟩
    · intro kr hkr fin s0 s1 t0 h0
      cases ctl with
      | none => simp [k'] at hkr
      | some d =>
        simp only [k', Option.some.injEq] at hkr; subst hkr
        obtain ⟨rfl, rfl⟩ := emit_ok h0
        exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, rfl,
          fun A hbad => by rw [ev_seqs, hbad]; rfl,
          fun A htrap => by
            rw [ev_seqs]; split
            · simp only [ev, denWith]; rw [show denWith C A fin = .trap from htrap]; rfl
            · rfl⟩
    · intro kb hkb s0 s1 t0 h0
      simp only [k', Option.some.injEq] at hkb; subst hkb
      obtain ⟨_, sa, hrs, h1a⟩ := bind_ok h0; have := restoreScope_ok hrs; subst sa
      obtain ⟨hs1a, htrap⟩ := hdone_kf h1a
      rw [hs1a]; exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, htrap⟩
  have hagain'S : NextStruct C Tot sf cx again' := by
    intro s0 s1 t0 h0
    obtain ⟨_, sa, hrs, h1a⟩ := bind_ok h0; have := restoreScope_ok hrs; subst sa
    obtain ⟨_, sb, hchk, h2a⟩ := bind_ok h1a; obtain ⟨rfl, _⟩ := checkLocalTys_ok hchk
    obtain ⟨lt, sc, hloc, h3a⟩ := bind_ok h2a; obtain ⟨rfl, _, _, _⟩ := localsTuple_ok hloc
    obtain ⟨rfl, rfl⟩ := emit_ok h3a
    exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl⟩
  obtain ⟨stC_step, ncC, gsC, outC⟩ := ih0.e cx c hfc hP sBody0 sC vC heC
  obtain ⟨stM_step, ncM, gsM, outM⟩ := ih0.e cx meas hfm hP sC1 sM mv heM
  obtain ⟨kfB12, gsB12, htrapB12, hsemB12⟩ := ih0.sk cx body hP hcx hfb hndb k' again' sM4 sB2 b_tm hk'S hagain'S hsk_body
  obtain ⟨hs_exit, _⟩ := hdone_kf hdone_exit
  have hrec_eq := record_fns hrecM
  have kfC_C1 : KF sC sC1 := by rw [hsC1]; exact KF.of_eq rfl rfl rfl
  have kfM_M4 : KF sM sM4 := by
    rw [hsM4, hsM3, hsM2]
    exact KF.of_eq hrec_eq.2.2.1 hrec_eq.1 hrec_eq.2.1 hrec_eq.2.2.2.2.1 hrec_eq.2.2.2.2.2.1 hrec_eq.2.2.2.2.2.2
  have gsM_M4 : GS C Tot sf cx.prog sM sM4 := by
    rw [hsM4, hsM3, hsM2]; exact GS.of_eq hrec_eq.2.1
  have kfB24 : KF sB2 inner_lf := by rw [hs_exit]; exact KF.of_eq rfl rfl rfl
  have kf0_C1 : KF sBody0 sC1 := stC_step.kf.trans kfC_C1
  have gs0_C1 : GS C Tot sf cx.prog sBody0 sC1 :=
    GS.transK stC_step.kf kfC_C1 gsC (by rw [hsC1]; exact GS.of_eq rfl)
  have kfC1_M4 : KF sC1 sM4 := stM_step.kf.trans kfM_M4
  have gsC1_M4 : GS C Tot sf cx.prog sC1 sM4 := GS.transK stM_step.kf kfM_M4 gsM gsM_M4
  have kf0_M4 : KF sBody0 sM4 := kf0_C1.trans kfC1_M4
  have gs0_M4 : GS C Tot sf cx.prog sBody0 sM4 := GS.transK kf0_C1 kfC1_M4 gs0_C1 gsC1_M4
  have kfB_all : KF sBody0 inner_lf := kf0_M4.trans (kfB12.trans kfB24)
  have gsB_all : GS C Tot sf cx.prog sBody0 inner_lf :=
    GS.transK kf0_M4 (kfB12.trans kfB24) gs0_M4
      (GS.transK kfB12 kfB24 gsB12 (by rw [hs_exit]; exact GS.of_eq rfl))
  obtain ⟨kf_lf, gs_lf, hq_lf⟩ := mkJoin_close (C := C) (Tot := Tot) (sf := sf) (p := cx.prog)
    (s := s3) (s' := s4) (inner := inner_lf) (nm := nm_lf) (argT := tupleTy tys_lf) (retT := resTy)
    (bTm := bTm) (env' := env'_lf) hs4 kfB_all gsB_all
  obtain ⟨callTm0, s4a, hloc0, _⟩ := bind_ok h7
  obtain ⟨hs4a, _, _, _⟩ := localsTuple_ok hloc0; subst s4a
  obtain ⟨kf4', gs4', htrap4'_eff, htrap4'_call, hafter_sem⟩ :=
    loopK_after_ok (C := C) (Tot := Tot) (sf := sf) (sBase := s) (s_lf := s4)
      (fname := fname) (ls := ls) (hidden := hidden) (stateTys := stateTys) (ctl := ctl) (resTy := resTy) (lf := s3.fns.size)
      hkS haS h7
  have hs4_eff : s4.eff = s.eff := by rw [hs4, hs3_eff]
  have hs4_env : s4.env = s2.env := by rw [hs4, hctl_st.2.1]
  have hkf_all : KF s s' := hkf_03.trans (kf_lf.trans kf4')
  have hgs_all : GS C Tot sf cx.prog s s' :=
    GS.transK hkf_03 (kf_lf.trans kf4') hgs_03 (GS.transK kf_lf kf4' gs_lf gs4')
  refine ⟨hkf_all, hgs_all, fun A hbad => htrap4'_eff A (by rw [hs4_eff]; exact hbad), ?_⟩
  -- Semantic part
  intro K M brkNames RNext RRet RBrk hkSem haSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
  have hhI_eq_s : hI = s!"$loop{id}.{"i"}" := by
    show (toString "$loop" ++ toString id) ++ (toString "." ++ toString "i") = _; exact String.append_assoc.symm
  have hhHi_eq_s : hHi = s!"$loop{id}.{"hi"}" := by
    show (toString "$loop" ++ toString id) ++ (toString "." ++ toString "hi") = _; exact String.append_assoc.symm
  have hhFirst_eq_s : hFirst = s!"$loop{id}.{"first"}" := by
    show (toString "$loop" ++ toString id) ++ (toString "." ++ toString "first") = _; exact String.append_assoc.symm
  have hhPrev_eq_s : hPrev = s!"$loop{id}.{"prev"}" := by
    show (toString "$loop" ++ toString id) ++ (toString "." ++ toString "prev") = _; exact String.append_assoc.symm
  have hhI_not : hI ∉ s.env.map (·.1) := by rw [hhI_eq_s]; exact freshDollar_not_mem_loop hfd (Nat.le_refl _) "i"
  have hhHi_not : hHi ∉ s.env.map (·.1) := by rw [hhHi_eq_s]; exact freshDollar_not_mem_loop hfd (Nat.le_refl _) "hi"
  have hhFirst_not : hFirst ∉ s.env.map (·.1) := by rw [hhFirst_eq_s]; exact freshDollar_not_mem_loop hfd (Nat.le_refl _) "first"
  have hhPrev_not : hPrev ∉ s.env.map (·.1) := by rw [hhPrev_eq_s]; exact freshDollar_not_mem_loop hfd (Nat.le_refl _) "prev"
  have hs1_eq : s1.env = (hFirst, boolT .tt) :: s.env := by rw [hs1, hs_ty_env, env_filter_not_mem hhFirst_not]
  have hs2_eq : s2.env = (hPrev, bvLit w 0) :: (hFirst, boolT .tt) :: s.env := by
    have hhPrev_not1 : hPrev ∉ s1.env.map (·.1) := by
      rw [hs1_eq, List.map_cons, List.mem_cons, not_or]
      exact ⟨fun h => hhFirst_ne_hPrev h.symm, hhPrev_not⟩
    rw [hs2, env_filter_not_mem hhPrev_not1, hs1_eq]
  have hnd_ty : NodupEnv s_ty := by simp only [NodupEnv, hs_ty_env]; exact hnd
  have hnd1 : NodupEnv s1 := nodupEnv_bindVar hbv1 hnd_ty
  have hnd2 : NodupEnv s2 := nodupEnv_bindVar hbv2 hnd1
  have hnd3 : NodupEnv s3 := by simp only [NodupEnv, hctl_st.2.1]; exact hnd2
  have hvis3 : locals_lf = s3.env := visible_of_nodup hnd3
  obtain ⟨hnames_eq, hlen_names⟩ := hlen_vis hnd3
  have hls_val : ls = hPrev :: hFirst :: s.env.map (·.1) := by
    rw [hls_eq, show visible s3.env = s3.env from hvis3, hctl_st.2.1, hs2_eq]; simp
  have hnd_ls : nodupStr ls = true := by rw [hls_eq, show visible s3.env = s3.env from hvis3]; exact hnd3
  have hfilter_eq : ls.filter (fun z => !hidden.contains z) = s.env.map (·.1) := by
    rw [hls_val]
    have hnot_in : ∀ z ∈ s.env.map (·.1), (!hidden.contains z) = true := by
      intro z hz
      simp only [hidden, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
        Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => hhI_not (h ▸ hz), fun h => hhHi_not (h ▸ hz),
        fun h => hhFirst_not (h ▸ hz), fun h => hhPrev_not (h ▸ hz)⟩
    have hp_c : (!hidden.contains hPrev) = false := by
      simp only [hidden, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true]
    have hf_c : (!hidden.contains hFirst) = false := by
      simp only [hidden, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true]
    simp only [List.filter_cons, hp_c, hf_c, Bool.false_eq_true, ↓reduceIte]
    exact List.filter_eq_self.2 hnot_in
  let ρ_init := CoreSem.setVar (CoreSem.setVar ρ hFirst (.bool true)) hPrev (.word w0 0)
  have hρ_init : EnvRel C K A ρ_init s4.env := by
    rw [hs4_env]
    have h1 : EnvRel C K A (CoreSem.setVar ρ hFirst (.bool true)) s1.env := by
      rw [hs1]; exact (show EnvRel C K A ρ s_ty.env by rw [hs_ty_env]; exact hρ).set (rel_boolT true)
    rw [hs2]; exact h1.set (rel_bvLit_zero hw0)
  have hN_ty : NC Tot s_ty := hty_q.nc hN
  have hN3 : NC Tot s3 := by
    refine ⟨fun p hp => ?_, ?_, ?_, ?_⟩
    · rw [hctl_st.2.1, hs2_eq] at hp
      simp only [List.mem_cons] at hp
      rw [hs3_fns]
      rcases hp with rfl | rfl | hp'
      · rfl
      · rfl
      · exact hN.1 p hp'
    · rw [hs3_eff, hs3_fns]; exact hN.2.1
    · rw [hs3_eff]; exact hN.2.2.1
    · rw [hs3_fns, hctl_st.2.2.2.2.2.1, hs2, hs1, hty_q.2.2.1.2.2.1]; exact hN.2.2.2
  have hN4 : NC Tot s4 := by
    have hsz34 : s3.fns.size ≤ s4.fns.size := kf_lf.fns.size
    refine ⟨fun p hp => cb_mono hsz34 _ (hN3.1 p (by rw [hctl_st.2.1, ← hs4_env]; exact hp)),
      fun t ht => cb_mono hsz34 _ (hN3.2.1 t (by rw [hs3_eff, ← hs4_eff]; exact ht)),
      by rw [hs4_eff, ← hs3_eff]; exact hN3.2.2.1,
      kf_lf.fns.hw hN3.2.2.2⟩
  obtain ⟨dvs0, hdvs0_rel, hdvs0_lu⟩ := forall2_locals_of_envRel (C := C) (K := K) (A := A) (ρ := ρ_init)
    (locals := s4.env) (by rw [hs4_env]; exact hnd2) hρ_init
  have hloc_ev : ev C A callTm0 = .ok (tupV (encs K dvs0)) := by
    obtain ⟨-, ts0, hts0, rfl⟩ := localsTuple_ok hloc0
    have hts_eq : ts0 = s4.env.map (·.2) := by
      have hls_map : ls = s4.env.map (·.1) := by rw [hls_val, hs4_env, hs2_eq]; simp
      have aux : ∀ (l : List (String × TT)) (ys : List TT), nodupStr (l.map (·.1)) = true →
          Forall2 (fun nm tt => l.lookup nm = some tt) (l.map (·.1)) ys → ys = l.map (·.2) := by
        intro l
        induction l with
        | nil => intro ys _ h; cases ys with | nil => rfl | cons _ _ => exact h.elim
        | cons p l' ih =>
          intro ys hnd0 hf
          cases p with
          | mk pk pv =>
            cases ys with
            | nil => exact hf.elim
            | cons y0 ys' =>
              have h1 := hf.1; simp [List.lookup_cons] at h1; subst h1
              have hnot := nodupStr_not_mem_of_head hnd0
              have hf2 : Forall2 (fun nm tt => l'.lookup nm = some tt) (l'.map (·.1)) ys' := by
                have haux : ∀ (ns : List String) (zs : List TT), (∀ z ∈ ns, z ≠ pk) →
                    Forall2 (fun nm tt => (((pk, pv) :: l').lookup nm = some tt)) ns zs →
                    Forall2 (fun nm tt => l'.lookup nm = some tt) ns zs := by
                  intro ns
                  induction ns with
                  | nil => intro zs _ h0; cases zs with | nil => trivial | cons _ _ => exact h0.elim
                  | cons n0 ns' ihN =>
                    intro zs hne h0
                    cases zs with
                    | nil => exact h0.elim
                    | cons z0 zs' =>
                      have hne0 : (n0 == pk) = false := by simp [hne n0 (by simp)]
                      have h01 := h0.1; simp [List.lookup_cons, hne0] at h01
                      exact ⟨h01, ihN zs' (fun z hz => hne z (by simp [hz])) h0.2⟩
                exact haux (l'.map (·.1)) ys' (fun z hz heq => hnot (heq ▸ hz)) hf.2
              simp only [List.map_cons, List.cons.injEq, true_and]
              exact ih ys' (by simp only [List.map_cons, nodupStr, Bool.and_eq_true] at hnd0; exact hnd0.2) hf2
      exact aux s4.env ts0 (by rw [hs4_env]; exact hnd2) (by rw [← hls_map]; exact hts0)
    subst hts_eq
    simp only [List.append_nil, List.map_map]
    have hrel_tm : Forall2 (fun t v => ev C A t = .ok v) (s4.env.map fun p => p.2.tm) (encs K dvs0) := by
      have aux : ∀ (l : List (String × TT)) (ds : List DV),
          Forall2 (fun p dv => Rel C K A dv p.2) l ds →
          Forall2 (fun t v => ev C A t = .ok v) (l.map fun p => p.2.tm) (encs K ds) := by
        intro l
        induction l with
        | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
        | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1.1, ih _ h0.2⟩
      exact aux s4.env dvs0 hdvs0_rel
    exact ev_tupleTm_ok hrel_tm
  obtain ⟨hq_B, hsf_lf⟩ := hq_lf K O (hG.q.sub hkf_03 kf4')
  have hGP_B : GP C Tot sf cx.prog (s3.fns.size :: O) sBody0 inner_lf K M :=
    ⟨hq_B, fun g gi hgi hci m' hm' =>
      hG.call g gi (kf4'.fns.users g gi (by rw [hs4]; exact hgi)) hci m' hm',
      hG.dok, hG.hok⟩
  have hN_B0 : NC Tot sBody0 := nc_of_mkJoin (Tot := Tot) (s := s3) (nm := nm_lf) (argT := tupleTy tys_lf) (retT := resTy) (locals := locals_lf) (n := n_lf) hN3
  have hnd_B0 : NodupEnv sBody0 := by simp only [NodupEnv, sBody0, env'_lf, env'_map_fst, hvis3]; exact hnd3
  have hfd_B0 : FreshDollar sBody0 := by
    intro p hp
    have hmem : p.1 ∈ s3.env.map (·.1) := by
      have h1 : p.1 ∈ sBody0.env.map (·.1) := List.mem_map.2 ⟨p, hp, rfl⟩
      rw [show sBody0.env.map (·.1) = locals_lf.map (·.1) from env'_map_fst locals_lf n_lf, hvis3] at h1
      exact h1
    rw [hctl_st.2.1, hs2_eq] at hmem
    simp only [List.map_cons, List.mem_cons] at hmem
    have hsz_lt : id < sBody0.fns.size := by simp [sBody0, sPush_lf, id, hs3_fns]
    rcases hmem with h1 | h1 | h1
    · exact .inr (.inl ⟨id, "prev", h1.trans hhPrev_eq_s, hsz_lt⟩)
    · exact .inr (.inl ⟨id, "first", h1.trans hhFirst_eq_s, hsz_lt⟩)
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h1
      have hd := hfd q hq
      rw [hqp] at hd
      exact dollarKeyOK_mono (Nat.le_of_lt hsz_lt) (.inl hsz_lt) hd
  have hnd_C : NodupEnv sC := (nodupEnv_frag (cx := cx) ih hP n (Nat.le_succ n)).1 c hfc sBody0 sC vC heC hnd_B0
  have hnd_C1 : NodupEnv sC1 := by simp only [NodupEnv, hsC1]; exact hnd_C
  have hnd_M : NodupEnv sM := (nodupEnv_frag (cx := cx) ih hP n (Nat.le_succ n)).1 meas hfm sC1 sM mv heM hnd_C1
  have hnd_M1 : NodupEnv sM1 := by simp only [NodupEnv, hrec_eq.2.2.2.1]; exact hnd_M
  have hnd_M2 : NodupEnv sM2 := nodupEnv_bindVar hbv_p hnd_M1
  have hnd_M3 : NodupEnv sM3 := nodupEnv_bindVar hbv_f hnd_M2
  have hnd_M4 : NodupEnv sM4 := by simp only [NodupEnv, hsM4]; exact hnd_M3
  have hN_C : NC Tot sC := (ncC (hGP_B.sub (KF.refl sBody0) (kfC_C1.trans (kfC1_M4.trans (kfB12.trans kfB24)))).q.tp hN_B0).1
  have hN_C1 : NC Tot sC1 := by rw [hsC1]; exact ⟨hN_C.1, by simp, by simp, hN_C.2.2.2⟩
  have hTP_M : TP Tot sM := (hGP_B.sub (kf0_C1.trans stM_step.kf) (kfM_M4.trans (kfB12.trans kfB24))).q.tp
  obtain ⟨hN_M, hcb_mv⟩ := ncM hTP_M hN_C1
  have hN_M1 : NC Tot sM1 := record_nc hrecM hTP_M hN_M hcb_mv
  have hN_M2 : NC Tot sM2 := bindVar_nc hbv_p hN_M1 (by rw [hrec_eq.1]; exact hcb_mv)
  have hN_M3 : NC Tot sM3 := bindVar_nc hbv_f hN_M2 rfl
  have hN_M4 : NC Tot sM4 := by rw [hsM4]; exact ⟨hN_M3.1, by simp, by simp, hN_M3.2.2.2⟩
  have hunf_lf : ∀ (dvs : List DV), C s3.fns.size (tupV (encs K dvs)) = ev C (fun _ => tupV (encs K dvs)) bTm := by
    intro dvs; rw [Unf.unf (C := C) (sf := sf) s3.fns.size (tupV (encs K dvs)), hsf_lf]
  -- Main induction on Core fuel `mf` for `LoopFnOK` of `C s3.fns.size`!
  have hwhile_ind : ∀ (mf : Nat), mf ≤ M →
      ∀ (ρ_cur ρ_ext : VEnv) (firstCur : Bool) (wPrev : Width) (prevCur : Nat) (dvs : List DV),
        wPrev.bits = w →
        prevCur < 2 ^ w →
        EnvEq ρ_ext ρ_cur →
        ρ_ext.lookup hFirst = some (.bool firstCur) →
        ρ_ext.lookup hPrev = some (.word wPrev prevCur) →
        (∀ z, (ρ_cur.lookup z).isSome = true ↔ z ∈ s.env.map (·.1)) →
        (∀ z, (ρ_ext.lookup z).isSome = true ↔ z ∈ ls) →
        (∀ z ∈ s.env.map (·.1), ρ_ext.lookup z = ρ_cur.lookup z) →
        HasScope cx.muts ρ_cur →
        Forall2 (fun T dv => TyOK K T dv) stateTys dvs →
        Forall2 (fun nm dv => ρ_ext.lookup nm = some dv) ls dvs →
        LoopFnOK C K cx.prog cx ls hidden stateTys ctl
          (CoreSem.evalWhile mf cx.prog ρ_cur c (some meas) firstCur prevCur body)
          (C s3.fns.size (tupV (encs K dvs))) := by
    intro mf
    induction mf with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
    | succ mf' ihW =>
      intro hmf ρ_cur ρ_ext firstCur wPrev prevCur dvs hwPrev hprev_lt heq_cur hlu_F hlu_P hdom_cur hdom_ext hagree_cur hsc_cur hdvs_tys hdvs_lu
      have hTys_loc : Forall2 (fun p dv => TyOK K p.2.ty dv) locals_lf dvs := by
        have aux : ∀ (l : List (String × TT)) (ds : List DV),
            Forall2 (fun T dv => TyOK K T dv) (l.map (·.2.ty)) ds →
            Forall2 (fun p dv => TyOK K p.2.ty dv) l ds := by
          intro l
          induction l with
          | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
          | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
        exact aux locals_lf dvs (by rw [hvis3, hctl_st.2.1]; exact hdvs_tys)
      have hLu_loc : Forall2 (fun p dv => ρ_ext.lookup p.1 = some dv) locals_lf dvs := by
        have aux : ∀ (l : List (String × TT)) (ds : List DV),
            Forall2 (fun nm dv => ρ_ext.lookup nm = some dv) (l.map (·.1)) ds →
            Forall2 (fun p dv => ρ_ext.lookup p.1 = some dv) l ds := by
          intro l
          induction l with
          | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
          | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
        exact aux locals_lf dvs (by rw [← hls_eq]; exact hdvs_lu)
      let Aa : Env := fun _ => tupV (encs K dvs)
      have hEnvB0 : EnvRel C K Aa ρ_ext sBody0.env := by
        have h1 := envRel_of_mkJoin (C := C) (K := K) (ρ := ρ_ext) (locals := locals_lf) (dvs := dvs) (extraVs := [])
          (by rw [hvis3]; exact hnd3) hTys_loc hLu_loc (fun z hz => by rw [← hls_eq]; exact (hdom_ext z).1 hz)
        simpa [sBody0, sPush_lf, env'_lf, n_lf, tys_lf, List.append_nil, Aa] using h1
      rw [hunf_lf dvs, hbTm_eq]
      simp only [CoreSem.evalWhile]
      have houtC := outC K Aa mf' ρ_ext (s3.fns.size :: O) hN_B0
        ((hGP_B.sub (KF.refl sBody0) (kfC_C1.trans (kfC1_M4.trans (kfB12.trans kfB24)))).mono (by omega)) hEnvB0 rfl
      have hbrC := (noDollar_envEq_core cx.prog mf').1 ρ_ext ρ_cur c heq_cur hndc
      cases hevC : CoreSem.eval mf' cx.prog ρ_cur c with
      | err => simp [Clever.Kernel.CoreSem.err_bind, LoopFnOK]
      | trap =>
        rw [hevC] at hbrC
        cases hevC_e : CoreSem.eval mf' cx.prog ρ_ext c with
        | err => rw [hevC_e] at hbrC; exact hbrC.elim
        | ok _ => rw [hevC_e] at hbrC; exact hbrC.elim
        | trap =>
          rw [hevC_e] at houtC
          simp only [Clever.Kernel.CoreSem.trap_bind, LoopFnOK]
          rw [ev_seqs]
          rcases houtC with hbad | ⟨htrap, -⟩
          · rw [hbad]; rfl
          · split
            · simp only [ev, denWith]; rw [show denWith C Aa vC.tm = .trap from htrap]; rfl
            · rfl
      | ok resC =>
        obtain ⟨cvVal, ρ1⟩ := resC
        rw [hevC] at hbrC
        cases hevC_e : CoreSem.eval mf' cx.prog ρ_ext c with
        | err => rw [hevC_e] at hbrC; exact hbrC.elim
        | trap => rw [hevC_e] at hbrC; exact hbrC.elim
        | ok resC_e =>
          obtain ⟨cvVal_e, ρ1_ext⟩ := resC_e
          rw [hevC_e] at hbrC houtC
          obtain ⟨rfl, heq1, hdol1⟩ := hbrC
          obtain ⟨hokC, hrelC, hEnvC⟩ := houtC
          have hdom1_cur_eq : ∀ z, (ρ1.lookup z).isSome = (ρ_cur.lookup z).isSome :=
            (eval_dom_eq cx.prog mf').1 ρ_cur c cvVal_e ρ1 hevC
          have hdom1_ext_eq : ∀ z, (ρ1_ext.lookup z).isSome = (ρ_ext.lookup z).isSome :=
            (eval_dom_eq cx.prog mf').1 ρ_ext c cvVal_e ρ1_ext hevC_e
          have hdom1_cur : ∀ z, (ρ1.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := fun z => by
            rw [hdom1_cur_eq z]; exact hdom_cur z
          have hdom1_ext : ∀ z, (ρ1_ext.lookup z).isSome = true ↔ z ∈ ls := fun z => by
            rw [hdom1_ext_eq z]; exact hdom_ext z
          have hdol1_cur : ∀ z, noDollar z = false → ρ1.lookup z = ρ_cur.lookup z := by
            have h1 := (noDollar_envEq_core cx.prog mf').1 ρ_cur ρ_cur c (EnvEq.refl _) hndc
            rw [hevC] at h1; exact h1.2.2
          have hagree1 : ∀ z ∈ s.env.map (·.1), ρ1_ext.lookup z = ρ1.lookup z := by
            intro z hz
            cases hndz : noDollar z with
            | true => exact heq1 z hndz
            | false => rw [hdol1 z hndz, hdol1_cur z hndz, hagree_cur z hz]
          rw [ev_seqs, ite_eq_left hokC]
          cases cvVal_e with
          | bool b =>
            have hcv_ev : ev C Aa vC.tm = .ok (.bool b) := (rel_bool.1 hrelC).2
            cases b with
            | false =>
              simp only [Clever.Kernel.CoreSem.ok_bind, pure]
              have hite : ev C Aa (.ite vC.tm bodyTm exitTm) = ev C Aa exitTm := by
                simp only [ev, denWith] at hcv_ev ⊢; rw [hcv_ev]; rfl
              rw [hite]
              obtain ⟨-, -, hdone_ev⟩ := loopK_done_ok (C := C) hlen_names hdone_exit
              have hsc_n : HasScope names ρ1_ext := fun y hy => (hdom1_ext y).2 (by rw [← hnames_eq]; exact hy)
              obtain ⟨dvs_ex, h1, h2, h3⟩ := hdone_ev K Aa ρ1_ext (by rw [hsC1]; exact hEnvC) hsc_n rfl
              cases ctl with
              | none =>
                exact ⟨ρ1_ext, dvs_ex, h1, by rw [← hnames_eq]; exact h2,
                  fun y hy => (hagree1 y (by rw [← hfilter_eq]; exact hy)).symm, h3⟩
              | some d =>
                exact ⟨ρ1_ext, dvs_ex, h1, by rw [← hnames_eq]; exact h2,
                  fun y hy => (hagree1 y (by rw [← hfilter_eq]; exact hy)).symm, h3⟩
            | true =>
              simp only [Clever.Kernel.CoreSem.ok_bind]
              have hite : ev C Aa (.ite vC.tm bodyTm exitTm) = ev C Aa bodyTm := by
                simp only [ev, denWith] at hcv_ev ⊢; rw [hcv_ev]; rfl
              rw [hite, hbodyTm_eq]
              have hfd_C1 : FreshDollar sC1 := by
                have hfd_C := freshDollar_of_envRel (C := C) (K := K) (A := Aa) hnd_B0 hnd_C hfd_B0
                  stC_step.kf.fns.size hEnvB0 hEnvC (fun z hz => by rw [hdom1_ext_eq z]; exact hz) hdol1
                simp only [FreshDollar, hsC1]; exact hfd_C
              have houtM := outM K Aa mf' ρ1_ext (s3.fns.size :: O) hN_C1
                ((hGP_B.sub kf0_C1 (kfM_M4.trans (kfB12.trans kfB24))).mono (by omega))
                (by rw [hsC1]; exact hEnvC) (by rw [hsC1]; rfl)
              have hbrM := (noDollar_envEq_core cx.prog mf').1 ρ1_ext ρ1 meas heq1 hndm
              have hpre2_eq : sM3.eff = sM1.eff := by rw [hsM3, hsM2]
              cases hevM : CoreSem.eval mf' cx.prog ρ1 meas with
              | err => simp [Clever.Kernel.CoreSem.err_bind, LoopFnOK]
              | trap =>
                rw [hevM] at hbrM
                cases hevM_e : CoreSem.eval mf' cx.prog ρ1_ext meas with
                | err => rw [hevM_e] at hbrM; exact hbrM.elim
                | ok _ => rw [hevM_e] at hbrM; exact hbrM.elim
                | trap =>
                  rw [hevM_e] at houtM
                  simp only [Clever.Kernel.CoreSem.trap_bind, LoopFnOK]
                  rw [ev_seqs, hpre2_eq, allOk_record hrecM hTP_M hcb_mv]
                  rcases houtM with hbad | ⟨htrap, hmfM⟩
                  · rw [hbad]; rfl
                  · rw [htrap, hmfM]; simp [okR]
              | ok resM =>
                obtain ⟨mvVal, ρ2⟩ := resM
                rw [hevM] at hbrM
                cases hevM_e : CoreSem.eval mf' cx.prog ρ1_ext meas with
                | err => rw [hevM_e] at hbrM; exact hbrM.elim
                | trap => rw [hevM_e] at hbrM; exact hbrM.elim
                | ok resM_e =>
                  obtain ⟨mvVal_e, ρ2_ext⟩ := resM_e
                  rw [hevM_e] at hbrM houtM
                  obtain ⟨rfl, heq2, hdol2⟩ := hbrM
                  obtain ⟨hokM, hrelM, hEnvM⟩ := houtM
                  have hok_M1 : allOk C Aa sM1.eff.toList = true := by
                    rw [allOk_record hrecM hTP_M hcb_mv, hokM, hrelM.1]; rfl
                  rw [ev_seqs, hpre2_eq, ite_eq_left hok_M1]
                  cases mvVal_e with
                  | word wm cur =>
                    have hmv_tyok : TyOK K (.bv w) (.word wm cur) := hmv_ty ▸ hrelM.2
                    obtain ⟨hwm_ty, hcur_lt0⟩ := hmv_tyok
                    have hwm : wm.bits = w := (Ty.bv.inj hwm_ty).symm
                    have hcur_lt : cur < 2 ^ w := hwm ▸ hcur_lt0
                    have hlu_F2 : ρ2_ext.lookup hFirst = some (.bool firstCur) := by
                      rw [hdol2 hFirst hnodol_hFirst, hdol1 hFirst hnodol_hFirst]; exact hlu_F
                    have hlu_P2 : ρ2_ext.lookup hPrev = some (.word wPrev prevCur) := by
                      rw [hdol2 hPrev hnodol_hPrev, hdol1 hPrev hnodol_hPrev]; exact hlu_P
                    have hrel_fTT : Rel C K Aa (.bool firstCur) firstTT := by
                      have h1 := hEnvM hFirst; rw [hlu_F2, ← hrec_eq.2.2.2.1, hf_lu] at h1; exact h1
                    have hrel_pTT : Rel C K Aa (.word wPrev prevCur) prevTT := by
                      have h1 := hEnvM hPrev; rw [hlu_P2, ← hrec_eq.2.2.2.1, hp_lu] at h1; exact h1
                    have hbor_ev : ev C Aa (.bor firstTT.tm (.op2 (.cmp .ult) mv.tm prevTT.tm)) =
                        .ok (.bool (firstCur || decide (cur < prevCur))) := by
                      have hf_ev : ev C Aa firstTT.tm = .ok (.bool firstCur) := by
                        simpa [enc] using hrel_fTT.1
                      cases firstCur with
                      | true =>
                        simp only [Tm.bor, ev, denWith] at hf_ev ⊢
                        rw [hf_ev]; rfl
                      | false =>
                        simp only [Tm.bor, ev, denWith] at hf_ev ⊢
                        rw [hf_ev]
                        have hweq : wPrev = wm := by
                          cases wPrev <;> cases wm <;> simp [Width.bits] at hwPrev hwm <;> first | rfl | omega
                        subst wPrev
                        rw [show denWith C Aa mv.tm = .ok (enc K (.word wm cur)) from hrelM.1,
                            show denWith C Aa prevTT.tm = .ok (enc K (.word wm prevCur)) from hrel_pTT.1]
                        simp [Res.bind, Res.sel, enc, Op2.eval, Res.ofOption, Clever.Kernel.COp.eval,
                          bv_ult_ofNat hcur_lt0 (hwm ▸ hprev_lt)]
                    simp only [Clever.Kernel.CoreSem.ok_bind]
                    by_cases hdec : (firstCur || decide (cur < prevCur)) = true
                    · simp only [hdec, ↓reduceIte]
                      have hassert_ev : ev C Aa (.assert resTy (.bor firstTT.tm (.op2 (.cmp .ult) mv.tm prevTT.tm)) b_tm) =
                          ev C Aa b_tm := by
                        simp only [Tm.assert, ev, denWith] at hbor_ev ⊢
                        rw [hbor_ev, hdec]; rfl
                      rw [hassert_ev]
                      have hdom2_cur_eq : ∀ z, (ρ2.lookup z).isSome = (ρ1.lookup z).isSome :=
                        (eval_dom_eq cx.prog mf').1 ρ1 meas (.word wm cur) ρ2 hevM
                      have hdom2_ext_eq : ∀ z, (ρ2_ext.lookup z).isSome = (ρ1_ext.lookup z).isSome :=
                        (eval_dom_eq cx.prog mf').1 ρ1_ext meas (.word wm cur) ρ2_ext hevM_e
                      have hdom2_cur : ∀ z, (ρ2.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := fun z => by
                        rw [hdom2_cur_eq z]; exact hdom1_cur z
                      have hdom2_ext : ∀ z, (ρ2_ext.lookup z).isSome = true ↔ z ∈ ls := fun z => by
                        rw [hdom2_ext_eq z]; exact hdom1_ext z
                      have hdol2_cur : ∀ z, noDollar z = false → ρ2.lookup z = ρ1.lookup z := by
                        have h1 := (noDollar_envEq_core cx.prog mf').1 ρ1 ρ1 meas (EnvEq.refl _) hndm
                        rw [hevM] at h1; exact h1.2.2
                      have hagree2 : ∀ z ∈ s.env.map (·.1), ρ2_ext.lookup z = ρ2.lookup z := by
                        intro z hz
                        cases hndz : noDollar z with
                        | true => exact heq2 z hndz
                        | false => rw [hdol2 z hndz, hdol2_cur z hndz, hagree1 z hz]
                      let ρ2_upd := CoreSem.setVar (CoreSem.setVar ρ2_ext hPrev (.word wm cur)) hFirst (.bool false)
                      have hEnvM4 : EnvRel C K Aa ρ2_upd sM4.env := by
                        rw [hsM4, hsM3]
                        have h1 : EnvRel C K Aa (CoreSem.setVar ρ2_ext hPrev (.word wm cur)) sM2.env := by
                          rw [hsM2]; exact (show EnvRel C K Aa ρ2_ext sM1.env by rw [hrec_eq.2.2.2.1]; exact hEnvM).set hrelM
                        exact h1.set (rel_boolT false)
                      have hfd_M1 : FreshDollar sM1 := by
                        have hfd_M := freshDollar_of_envRel (C := C) (K := K) (A := Aa) hnd_C1 hnd_M hfd_C1
                          stM_step.kf.fns.size (by rw [hsC1]; exact hEnvC) hEnvM
                          (fun z hz => by rw [hdom2_ext_eq z]; exact hz) hdol2
                        simp only [FreshDollar, hrec_eq.1, hrec_eq.2.2.2.1]; exact hfd_M
                      have hfd_M4 : FreshDollar sM4 := by
                        have hdom_upd : ∀ z, (ρ2_ext.lookup z).isSome = true → (ρ2_upd.lookup z).isSome = true := by
                          intro z hz
                          simp only [ρ2_upd, lookup_setVar]
                          by_cases h1 : z = hFirst
                          · simp [h1]
                          · simp only [h1, ↓reduceIte]
                            by_cases h2 : z = hPrev <;> simp [h2, hz]
                        -- Keys of `sM4.env` are a subset of keys of `sM1.env` (since `hFirst`, `hPrev` already in `sM1.env`),
                        -- and `sM4.fns.size = sM1.fns.size` and `sM4.env.length = sM1.env.length`!
                        have hsub_keys : ∀ z ∈ sM4.env.map (·.1), z ∈ sM1.env.map (·.1) := by
                          intro z hz
                          have h1 : (ρ2_upd.lookup z).isSome = true := by
                            rw [envRel_dom_iff hEnvM4]; exact env_mem_map_iff_lookup.1 hz
                          have h2 : (ρ2_ext.lookup z).isSome = true := by
                            simp only [ρ2_upd, lookup_setVar] at h1
                            by_cases hf1 : z = hFirst
                            · subst hf1; rw [hlu_F2]; rfl
                            · simp only [hf1, ↓reduceIte] at h1
                              by_cases hp1 : z = hPrev
                              · subst hp1; rw [hlu_P2]; rfl
                              · simp only [hp1, ↓reduceIte] at h1; exact h1
                          rw [envRel_dom_iff (show EnvRel C K Aa ρ2_ext sM1.env by rw [hrec_eq.2.2.2.1]; exact hEnvM)] at h2
                          exact env_mem_map_iff_lookup.2 h2
                        have hsub_rev : ∀ z ∈ sM1.env.map (·.1), z ∈ sM4.env.map (·.1) := by
                          intro z hz
                          have h1 : (ρ2_ext.lookup z).isSome = true := by
                            rw [envRel_dom_iff (show EnvRel C K Aa ρ2_ext sM1.env by rw [hrec_eq.2.2.2.1]; exact hEnvM)]
                            exact env_mem_map_iff_lookup.1 hz
                          have h2 := hdom_upd z h1
                          rw [envRel_dom_iff hEnvM4] at h2
                          exact env_mem_map_iff_lookup.2 h2
                        have hlen_le : sM1.env.length ≤ sM4.env.length := by
                          have := nodupStr_length_le hnd_M1 hsub_rev
                          simpa [List.length_map] using this
                        intro p hp
                        obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (hsub_keys p.1 (List.mem_map.2 ⟨p, hp, rfl⟩))
                        have hd := hfd_M1 q hq
                        rw [hqp] at hd
                        exact dollarKeyOK_mono (by rw [hsM4, hsM3, hsM2]; exact Nat.le_refl _) (.inr hlen_le) hd
                      have hsc_m2_cur : HasScope cx.muts ρ2 :=
                        hasScope_of_dom hsc_cur (fun z hz => by rw [hdom2_cur_eq z, hdom1_cur_eq z]; exact hz)
                      have hsc_m2_upd : HasScope cx.muts ρ2_upd := by
                        intro y hy
                        have h1 := hsc_m2_cur y hy
                        have hy_s := (hdom2_cur y).1 h1
                        have h2 : (ρ2_ext.lookup y).isSome = true := by rw [hagree2 y hy_s]; exact h1
                        simp only [ρ2_upd, lookup_setVar]
                        by_cases hf1 : y = hFirst
                        · simp [hf1]
                        · simp only [hf1, ↓reduceIte]
                          by_cases hp1 : y = hPrev <;> simp [hp1, h2]
                      have hsc_n2 : HasScope names ρ2_upd := by
                        intro y hy
                        have h1 : (ρ2_ext.lookup y).isSome = true := (hdom2_ext y).2 (by rw [← hnames_eq]; exact hy)
                        simp only [ρ2_upd, lookup_setVar]
                        by_cases hf1 : y = hFirst
                        · simp [hf1]
                        · simp only [hf1, ↓reduceIte]
                          by_cases hp1 : y = hPrev <;> simp [hp1, h1]
                      have heq2_upd : EnvEq ρ2_upd ρ2 :=
                        (EnvEq.setVar_dollar hnodol_hFirst _).trans ((EnvEq.setVar_dollar hnodol_hPrev _).trans heq2)
                      have hk'Sem := (loopK_k'_ok (C := C) (Tot := Tot) (sf := sf) (hidden := hidden) (ctl := ctl) (resTy := resTy) hcx hlen_names).2 K M
                      have hAgainSem : NextSem C Tot sf cx K M sM4.fns.size again'
                          (fun ρ3_ext res =>
                            ρ3_ext.lookup hFirst = some (.bool false) →
                            ρ3_ext.lookup hPrev = some (.word wm cur) →
                            (∀ z, noDollar z = false → ρ3_ext.lookup z = ρ2_upd.lookup z) →
                            ∀ ρ3, EnvEq ρ3_ext ρ3 →
                              (∀ z, noDollar z = false → ρ3.lookup z = ρ2.lookup z) →
                              (∀ z, (ρ2.lookup z).isSome = true → (ρ3.lookup z).isSome = true) →
                              LoopFnOK C K cx.prog cx ls hidden stateTys ctl
                                (CoreSem.evalWhile mf' cx.prog (CoreSem.restore ρ2 ρ3) c (some meas) false cur body) res) := by
                        intro sa sb t_n hn An ρ3_ext On hNa hnda hfda hFa hGPa hρa hsca hoka h3F h3P h3dol ρ3 heq3 h3dol_cur hdom3
                        obtain ⟨-, -, hag⟩ := loopK_again_ok (C := C) hlen_names hn
                        have hsc_n3 : HasScope names ρ3_ext := by
                          intro y hy
                          cases hndy : noDollar y with
                          | false => rw [h3dol y hndy]; exact hsc_n2 y hy
                          | true =>
                            rw [heq3 y hndy]
                            have hy_s : y ∈ s.env.map (·.1) := by
                              rw [hnames_eq, hls_val] at hy
                              simp only [List.mem_cons] at hy
                              rcases hy with rfl | rfl | hy'
                              · rw [hnodol_hPrev] at hndy; cases hndy
                              · rw [hnodol_hFirst] at hndy; cases hndy
                              · exact hy'
                            exact hdom3 y ((hdom2_cur y).2 hy_s)
                        obtain ⟨dvs_next, hntys, hnlu, hnev⟩ := hag K An ρ3_ext hρa hsc_n3 hoka
                        rw [hnev]
                        let ρ_next_cur := CoreSem.restore ρ2 ρ3
                        let ρ_next_ext := CoreSem.restore ρ2_upd ρ3_ext
                        have hdom_nc : ∀ z, (ρ_next_cur.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := fun z => by
                          simp only [ρ_next_cur, lookup_restore_isSome]; exact hdom2_cur z
                        have hdom_ne : ∀ z, (ρ_next_ext.lookup z).isSome = true ↔ z ∈ ls := by
                          intro z
                          simp only [ρ_next_ext, lookup_restore_isSome, ρ2_upd, lookup_setVar]
                          by_cases hf1 : z = hFirst
                          · subst hf1; simp [hls_val]
                          · simp only [hf1, ↓reduceIte]
                            by_cases hp1 : z = hPrev
                            · subst hp1; simp [hls_val]
                            · simp only [hp1, ↓reduceIte]; exact hdom2_ext z
                        have hlu_ne_eq : ∀ z ∈ ls, ρ_next_ext.lookup z = ρ3_ext.lookup z := by
                          intro z hz
                          simp only [ρ_next_ext, lookup_restore]
                          have h1 := hsc_n2 z (by rw [hnames_eq]; exact hz)
                          have h2 := hsc_n3 z (by rw [hnames_eq]; exact hz)
                          cases hr1 : ρ2_upd.lookup z with
                          | none => rw [hr1] at h1; cases h1
                          | some v1 => cases hr2 : ρ3_ext.lookup z with | none => rw [hr2] at h2; cases h2 | some v2 => rfl
                        have hnlu' : Forall2 (fun nm dv => ρ_next_ext.lookup nm = some dv) ls dvs_next := by
                          have aux : ∀ (ns : List String) (ds : List DV), (∀ z ∈ ns, z ∈ ls) →
                              Forall2 (fun nm dv => ρ3_ext.lookup nm = some dv) ns ds →
                              Forall2 (fun nm dv => ρ_next_ext.lookup nm = some dv) ns ds := by
                            intro ns
                            induction ns with
                            | nil => intro ds _ h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
                            | cons z0 ns' ih =>
                              intro ds hsub h0
                              cases ds with
                              | nil => exact h0.elim
                              | cons d0 ds' =>
                                exact ⟨by dsimp only; rw [hlu_ne_eq z0 (hsub z0 (by simp))]; exact h0.1,
                                  ih ds' (fun z hz => hsub z (by simp [hz])) h0.2⟩
                          exact aux ls dvs_next (fun _ h => h) (by rw [← hnames_eq]; exact hnlu)
                        have heq_next : EnvEq ρ_next_ext ρ_next_cur := EnvEq.restore heq2_upd heq3
                        have hagree_next : ∀ z ∈ s.env.map (·.1), ρ_next_ext.lookup z = ρ_next_cur.lookup z := by
                          intro z hz
                          have hzf : z ≠ hFirst := fun h => hhFirst_not (h ▸ hz)
                          have hzp : z ≠ hPrev := fun h => hhPrev_not (h ▸ hz)
                          have hlu2u : ρ2_upd.lookup z = ρ2.lookup z := by
                            simp only [ρ2_upd, lookup_setVar, hzf, hzp, ↓reduceIte]; exact hagree2 z hz
                          simp only [ρ_next_ext, ρ_next_cur, lookup_restore, hlu2u]
                          cases hndz : noDollar z with
                          | true => rw [heq3 z hndz]
                          | false => rw [h3dol z hndz, h3dol_cur z hndz, hlu2u]
                        have hlu_nF : ρ_next_ext.lookup hFirst = some (.bool false) := by
                          rw [hlu_ne_eq hFirst (by rw [hls_val]; simp)]; exact h3F
                        have hlu_nP : ρ_next_ext.lookup hPrev = some (.word wm cur) := by
                          rw [hlu_ne_eq hPrev (by rw [hls_val]; simp)]; exact h3P
                        have hsc_nc : HasScope cx.muts ρ_next_cur :=
                          hasScope_of_dom hsc_m2_cur (fun z hz => by simp only [ρ_next_cur, lookup_restore_isSome]; exact hz)
                        exact ihW (by omega) ρ_next_cur ρ_next_ext false wm cur dvs_next hwm hcur_lt heq_next
                          hlu_nF hlu_nP hdom_nc hdom_ne hagree_next hsc_nc hntys hnlu'
                      have hbody_sem := hsemB12 K M names _ _ _ hk'Sem hAgainSem Aa ρ2_upd (s3.fns.size :: O)
                        hN_M4 hnd_M4 hfd_M4 (hGP_B.sub kf0_M4 kfB24) hEnvM4 hsc_m2_upd hsc_n2
                        (by rw [hsM4]; rfl) mf' (by omega)
                      have hbridge := (noDollar_envEq_core cx.prog mf').2.2.2.2.2.2.2.1 ρ2_upd ρ2 body heq2_upd hndb
                      cases hbk : CoreSem.execsK mf' cx.prog ρ2 body with
                      | err => simp [Clever.Kernel.CoreSem.err_bind, LoopFnOK]
                      | trap =>
                        rw [hbk] at hbridge
                        cases hbk_e : CoreSem.execsK mf' cx.prog ρ2_upd body with
                        | err => rw [hbk_e] at hbridge; exact hbridge.elim
                        | ok a => rw [hbk_e] at hbridge; cases a <;> exact hbridge.elim
                        | trap =>
                          rw [hbk_e] at hbody_sem
                          simpa [Clever.Kernel.CoreSem.trap_bind, LoopFnOK, OutK] using hbody_sem
                      | ok o_b =>
                        rw [hbk] at hbridge
                        cases hbk_e : CoreSem.execsK mf' cx.prog ρ2_upd body with
                        | err => rw [hbk_e] at hbridge; exact hbridge.elim
                        | trap => rw [hbk_e] at hbridge; exact hbridge.elim
                        | ok o_e =>
                          rw [hbk_e] at hbridge hbody_sem
                          have hdom_bk := (evalK_dom_core cx.prog mf').2.1 ρ2 body o_b hbk
                          cases o_b with
                          | val dv_b ρ3 =>
                            cases o_e with
                            | ret _ _ | brk _ => exact hbridge.elim
                            | val dv_e ρ3_ext =>
                              obtain ⟨-, heq3, hdol3⟩ := hbridge
                              have hdol3_cur : ∀ z, noDollar z = false → ρ3.lookup z = ρ2.lookup z := by
                                intro z hz
                                have h1 := (noDollar_envEq_core cx.prog mf').2.2.2.2.2.2.2.1 ρ2 ρ2 body (EnvEq.refl _) hndb
                                rw [hbk] at h1; exact h1.2.2 z hz
                              exact hbody_sem
                                (by rw [hdol3 hFirst hnodol_hFirst]; simp [ρ2_upd, lookup_setVar])
                                (by rw [hdol3 hPrev hnodol_hPrev]; simp [ρ2_upd, lookup_setVar, hhFirst_ne_hPrev.symm])
                                hdol3 ρ3 heq3 hdol3_cur hdom_bk
                          | brk ρ3 =>
                            cases o_e with
                            | val _ _ | ret _ _ => exact hbridge.elim
                            | brk ρ3_ext =>
                              obtain ⟨heq3, hdol3⟩ := hbridge
                              simp only [Clever.Kernel.CoreSem.ok_bind, pure]
                              obtain ⟨ρ_x, dvs_x, h1, h2, h3, h4⟩ := hbody_sem
                              refine ⟨ρ_x, dvs_x, h1, by rw [← hnames_eq]; exact h2, fun y hy => ?_, h4⟩
                              have hy_s : y ∈ s.env.map (·.1) := by rw [← hfilter_eq]; exact hy
                              have hy_dom2 : (ρ2.lookup y).isSome = true := (hdom2_cur y).2 hy_s
                              have hy_dom3 : (ρ3.lookup y).isSome = true := hdom_bk y hy_dom2
                              have hy_rest : (CoreSem.restore ρ2 ρ3).lookup y = ρ3.lookup y := by
                                rw [lookup_restore]
                                cases hr2 : ρ2.lookup y with
                                | none => rw [hr2] at hy_dom2; cases hy_dom2
                                | some v2 => cases hr3 : ρ3.lookup y with | none => rw [hr3] at hy_dom3; cases hy_dom3 | some v3 => rfl
                              rw [hy_rest]
                              have hy_eq : ρ3.lookup y = ρ3_ext.lookup y := by
                                cases hndy : noDollar y with
                                | true => exact (heq3 y hndy).symm
                                | false =>
                                  have h1 := (noDollar_envEq_core cx.prog mf').2.2.2.2.2.2.2.1 ρ2 ρ2 body (EnvEq.refl _) hndb
                                  rw [hbk] at h1
                                  have hyf : y ≠ hFirst := fun h => hhFirst_not (h ▸ hy_s)
                                  have hyp : y ≠ hPrev := fun h => hhPrev_not (h ▸ hy_s)
                                  rw [h1.2 y hndy, hdol3 y hndy]
                                  simp only [ρ2_upd, lookup_setVar, hyf, hyp, ↓reduceIte]
                                  exact (hagree2 y hy_s).symm
                              rw [hy_eq]; exact h3 y (by rw [hnames_eq]; exact hy)
                          | ret dv_b ρ3 =>
                            cases o_e with
                            | val _ _ | brk _ => exact hbridge.elim
                            | ret dv_e ρ3_ext =>
                              obtain ⟨rfl, heq3, hdol3⟩ := hbridge
                              simp only [Clever.Kernel.CoreSem.ok_bind, pure]
                              have hlu_m : ∀ y ∈ cx.muts, ρ3_ext.lookup y = (CoreSem.restore ρ2 ρ3).lookup y := by
                                intro y hy
                                have hy_dom2 : (ρ2.lookup y).isSome = true := hsc_m2_cur y hy
                                have hy_dom3 : (ρ3.lookup y).isSome = true := hdom_bk y hy_dom2
                                have hy_rest : (CoreSem.restore ρ2 ρ3).lookup y = ρ3.lookup y := by
                                  rw [lookup_restore]
                                  cases hr2 : ρ2.lookup y with
                                  | none => rw [hr2] at hy_dom2; cases hy_dom2
                                  | some v2 => cases hr3 : ρ3.lookup y with | none => rw [hr3] at hy_dom3; cases hy_dom3 | some v3 => rfl
                                rw [hy_rest]
                                cases hndy : noDollar y with
                                | true => exact heq3 y hndy
                                | false =>
                                  have h1 := (noDollar_envEq_core cx.prog mf').2.2.2.2.2.2.2.1 ρ2 ρ2 body (EnvEq.refl _) hndb
                                  rw [hbk] at h1
                                  have hy_s := (hdom2_cur y).1 hy_dom2
                                  have hyf : y ≠ hFirst := fun h => hhFirst_not (h ▸ hy_s)
                                  have hyp : y ≠ hPrev := fun h => hhPrev_not (h ▸ hy_s)
                                  rw [h1.2.2 y hndy, hdol3 y hndy]
                                  simp only [ρ2_upd, lookup_setVar, hyf, hyp, ↓reduceIte]
                                  exact hagree2 y hy_s
                              have hret_congr := hk'Sem.2.2.1 dv_e ρ3_ext (CoreSem.restore ρ2 ρ3) (ev C Aa b_tm) hlu_m hbody_sem
                              simpa [hnames_eq] using hret_congr
                    · -- Measure did not decrease: both trap!
                      simp only [hdec, Bool.false_eq_true, ↓reduceIte, LoopFnOK]
                      have hfalse : (firstCur || decide (cur < prevCur)) = false := by
                        cases hq : (firstCur || decide (cur < prevCur)) with
                        | true => exact absurd hq hdec
                        | false => rfl
                      simp only [Tm.assert, ev, denWith] at hbor_ev ⊢
                      rw [hbor_ev, hfalse]; rfl
                  | _ => simp [Clever.Kernel.CoreSem.ok_bind, LoopFnOK]
          | _ => simp [Clever.Kernel.CoreSem.ok_bind, LoopFnOK]
  -- Invoke `loopK_after_ok`!
  have hdom_ρ : ∀ z, (ρ.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := fun z => by
    rw [envRel_dom_iff hρ]; exact env_mem_map_iff_lookup.symm
  have hdom_init : ∀ z, (ρ_init.lookup z).isSome = true ↔ z ∈ ls := by
    intro z; rw [hls_val, envRel_dom_iff hρ_init, hs4_env, hs2_eq]
    simp only [← env_mem_map_iff_lookup, List.map_cons]
  have hagree_init : ∀ z ∈ s.env.map (·.1), ρ_init.lookup z = ρ.lookup z := by
    intro z hz
    have h1 : z ≠ hPrev := fun h => hhPrev_not (h ▸ hz)
    have h2 : z ≠ hFirst := fun h => hhFirst_not (h ▸ hz)
    simp [ρ_init, lookup_setVar, h1, h2]
  have heq_init : EnvEq ρ_init ρ :=
    (EnvEq.setVar_dollar hnodol_hPrev _).trans (EnvEq.setVar_dollar hnodol_hFirst _)
  have hdvs0_tys : Forall2 (fun T dv => TyOK K T dv) stateTys dvs0 := by
    have aux : ∀ (l : List (String × TT)) (ds : List DV),
        Forall2 (fun p dv => Rel C K A dv p.2) l ds →
        Forall2 (fun T dv => TyOK K T dv) (l.map (·.2.ty)) ds := by
      intro l
      induction l with
      | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
      | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1.2, ih _ h0.2⟩
    simp only [stateTys]; rw [← hs4_env]; exact aux s4.env dvs0 hdvs0_rel
  have hdvs0_lu' : Forall2 (fun nm dv => ρ_init.lookup nm = some dv) ls dvs0 := by
    have aux : ∀ (l : List (String × TT)) (ds : List DV),
        Forall2 (fun p dv => ρ_init.lookup p.1 = some dv) l ds →
        Forall2 (fun nm dv => ρ_init.lookup nm = some dv) (l.map (·.1)) ds := by
      intro l
      induction l with
      | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
      | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
    have hls_map : ls = s4.env.map (·.1) := by rw [hls_val, hs4_env, hs2_eq]; simp
    rw [hls_map]; exact aux s4.env dvs0 hdvs0_lu
  have hloop_res := hwhile_ind m hm ρ ρ_init true w0 0 dvs0 hw0 (by rw [← hw0]; exact Nat.two_pow_pos _)
    heq_init (by simp [ρ_init, lookup_setVar, hhFirst_ne_hPrev]) (by simp [ρ_init, lookup_setVar])
    hdom_ρ hdom_init hagree_init hsc_m hdvs0_tys hdvs0_lu'
  have hdom_while : ∀ dv ρ', CoreSem.evalWhile m cx.prog ρ c (some meas) true 0 body = .ok (.val dv ρ') →
      ∀ z, (ρ'.lookup z).isSome = (ρ.lookup z).isSome :=
    fun dv ρ' hw => (evalK_dom_core cx.prog m).2.2.2.2 ρ c (some meas) true 0 body (.val dv ρ') hw
  have hlf_lt : s3.fns.size < s4.fns.size := by
    rw [hs4]; simp only [Array.set!, Array.size_setIfInBounds]
    exact Nat.lt_of_lt_of_le (show s3.fns.size < sBody0.fns.size by
      simp only [sBody0, sPush_lf, Array.size_push]; exact Nat.lt_succ_self _) kfB_all.fns.size
  have hafter := hafter_sem hnd_ls (by rw [← hnames_eq]; exact hlen_names.symm) hfilter_eq
    (Nat.le_trans hkf_03.fns.size kf_lf.fns.size) hlf_lt rfl
  exact hafter K M brkNames RNext RRet RBrk hkSem haSem A ρ O callTm0 (tupV (encs K dvs0))
    (CoreSem.evalWhile m cx.prog ρ c (some meas) true 0 body) hN4 hnd hfd
    (hG.sub (hkf_03.trans kf_lf) (KF.refl s')) (by rw [hs4_eff]; exact hok)
    hloc0 hloc_ev hsc_m hdom_ρ hdom_while hloop_res

private theorem map_ok'' {α β : Type} {f : α → β} {m : M α} {s s' : St} {b : β}
    (h : (f <$> m) s = .ok (b, s')) : ∃ a, m s = .ok (a, s') ∧ b = f a := by
  cases hm : m s with
  | error e => simp [Functor.map, ExceptT.map, ExceptT.mk, StateT.map, StateT.run, Except.map, hm] at h
  | ok r =>
    obtain ⟨a, sa⟩ := r
    simp [Functor.map, ExceptT.map, ExceptT.mk, StateT.map, StateT.run, Except.map, hm] at h
    exact ⟨a, by rw [h.2], h.1.symm⟩

/-- Soundness of `loopK` for `while` loops (both unmeasured and `decreases (m)`). -/
theorem loopK_while_ok {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx}
    (hP : FragG cx.prog G) (hcx : CtxOK cx) {k : K} {c : Expr} {meas : Option Expr}
    {body : List Stmt} {after : M Tm}
    (hfc : fragE G c = true) (hndc : noDollarE c = true)
    (hfm : match meas with | some m => fragE G m = true | none => True)
    (hndm : noDollarOpt meas = true)
    (hfb : fragKSs G body = true) (hndb : noDollarSs body = true)
    (hkS : KStruct C Tot sf cx k) (haS : NextStruct C Tot sf cx after)
    {s s' : St} {t : Tm}
    (h : loopK (n + 1) cx k none (some c) meas body after s = .ok (t, s')) :
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    ∀ K M brkNames RNext RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      NextSem C Tot sf cx K M s.fns.size after RNext →
      ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s →
        GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true →
        ∀ m ≤ M, OutK (fun _ ρ' res => RNext ρ' res) RRet RBrk
          (CoreSem.evalWhile m cx.prog ρ c meas true 0 body) (ev C A t) := by
  simp only [loopK] at h
  obtain ⟨st_g, s_g, hg0, h1⟩ := bind_ok h
  obtain ⟨hst_g, hs_g⟩ := get_ok hg0; rw [hst_g, hs_g] at h1
  cases meas with
  | none =>
    simp only [] at h1
    obtain ⟨mw, s0b, hpmw, h3⟩ := bind_ok h1
    obtain ⟨rfl, hs0b⟩ := pure_ok hpmw; rw [hs0b] at h3
    obtain ⟨st0, s0c, hg1, h4⟩ := bind_ok h3
    obtain ⟨hst0, hs0c⟩ := get_ok hg1; rw [hst0, hs0c] at h4
    cases hhr : body.any stmtRet with
    | false =>
      simp only [hhr, Bool.false_eq_true, ↓reduceIte] at h4
      obtain ⟨ctl, s3, hp, h6⟩ := bind_ok h4
      obtain ⟨rfl, hs3⟩ := pure_ok hp
      exact loopK_while_nomeas_body ih hP hcx hfc hndc hfb hndb hkS haS none
        (by rw [hs3]; exact ⟨Step.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h6
    | true =>
      simp only [hhr, ↓reduceIte] at h4
      obtain ⟨ctl, s3, hcd_m, h6⟩ := bind_ok h4
      obtain ⟨d, hcd, rfl⟩ := map_ok'' hcd_m
      exact loopK_while_nomeas_body ih hP hcx hfc hndc hfb hndb hkS haS (some d) (ctlData_step hcd) h6
  | some m =>
    simp only [] at h1 hfm hndm
    obtain ⟨T_m, s_ty, hty_m, hms1⟩ := bind_ok h1
    cases T_m with
    | bv w =>
      obtain ⟨u1, s1, hbv1, hms2⟩ := bind_ok hms1
      obtain ⟨u2, s2, hbv2, hms3⟩ := bind_ok hms2
      obtain ⟨mw, s2a, hpmw, h3⟩ := bind_ok hms3
      obtain ⟨rfl, hs2a⟩ := pure_ok hpmw; rw [hs2a] at h3
      obtain ⟨w0, hw0⟩ := tyOfN_bv_width recFuel m.ty s s_ty w hty_m
      have hty_q := tyOf_q' hty_m
      obtain ⟨st0, s2b, hg1, h4⟩ := bind_ok h3
      obtain ⟨hst0, hs2b⟩ := get_ok hg1; rw [hst0, hs2b] at h4
      cases hhr : body.any stmtRet with
      | false =>
        simp only [hhr, Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨ctl, s3, hp, h6⟩ := bind_ok h4
        obtain ⟨rfl, hs3⟩ := pure_ok hp
        exact loopK_while_meas_body ih hP hcx hw0 hfc hndc hfm hndm hfb hndb hkS haS none hty_q hbv1 hbv2
          (by rw [hs3]; exact ⟨Step.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h6
      | true =>
        simp only [hhr, ↓reduceIte] at h4
        obtain ⟨ctl, s3, hcd_m, h6⟩ := bind_ok h4
        obtain ⟨d, hcd, rfl⟩ := map_ok'' hcd_m
        exact loopK_while_meas_body ih hP hcx hw0 hfc hndc hfm hndm hfb hndb hkS haS (some d) hty_q hbv1 hbv2 (ctlData_step hcd) h6
    | bool | unit | pair _ _ | data _ => obtain ⟨_, _, href, _⟩ := bind_ok hms1; exact absurd href refuse_ne

end Clever.Kernel.Rec.FromCoreSound
