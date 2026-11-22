import Clever.Kernel.Rec.FromCoreSound.CPSExpr

/-!
# Clever.Kernel.Rec.FromCoreSound.CPSStmts — soundness of `stmtsK`

Proves `checkpoint_join_ok` (the checkpoint join point inserted in `stmtsK` when locals grow large
or after binding a fallible call) and `psk_stmtsK` (`PSK1 C Tot sf G (n + 1) cx ss`) for all CPS
statement lists: empty, fast-path `stmt` (+ optional checkpoint), `return`, `break`, `expr`,
`let`, `assign` (both variable and indexed array/buffer places), runtime-bound `for`, and `while`
(with or without `decreases` measures).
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

private theorem hite_split_stmts {P : Prop} [Decidable P] {A B : M Tm} {s s' : St} {t : Tm}
    (h : (if P then A else B) s = .ok (t, s')) :
    (P ∧ A s = .ok (t, s')) ∨ (¬ P ∧ B s = .ok (t, s')) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact .inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact .inr ⟨hp, h⟩

/-- Helper: a `mkJoin` checkpoint wrapping `stmtsK n cx k rest next` preserves `KF`, `GS`,
pending-effect trap propagation, and CPS semantics. -/
theorem checkpoint_join_ok {n : Nat} [Unf C sf] (ih0 : All C Tot sf G n) {cx : Ctx}
    (hP : FragG cx.prog G) (hcx : CtxOK cx) {k : K} {rest : List Stmt} {next : M Tm}
    (hfr : fragKSs G rest = true) (hndr : noDollarSs rest = true)
    (hkS : KStruct C Tot sf cx k) (hnS : NextStruct C Tot sf cx next)
    {s s' : St} {t : Tm}
    (h : (do
      let (j, ls) ← mkJoin ((cx.self.map fun (f : Func) => f.name).getD "law") k.resTy true [] fun _ _ =>
        stmtsK n cx k rest next
      emit (.call j (← localsTuple ls []))) s = .ok (t, s')) :
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    ∀ K M brkNames RNext RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      NextSem C Tot sf cx K M s.fns.size next RNext →
      ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s →
        GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true →
        ∀ m ≤ M, OutK (fun _ ρ' x => RNext ρ' x) RRet RBrk (CoreSem.execsK m cx.prog ρ rest) (ev C A t) := by
  let fname := (cx.self.map fun (f : Func) => f.name).getD "law"
  obtain ⟨⟨j, ls⟩, s1, hmj, h1⟩ := bind_ok h
  obtain ⟨locTm, s2, hloc, h2⟩ := bind_ok h1
  obtain ⟨hs2_eq, vs, hvs, rfl⟩ := localsTuple_ok hloc
  rw [hs2_eq] at h2
  obtain ⟨rfl, hs'⟩ := emit_ok h2
  have hmj' := mkJoin_ok (C := C) (sf := sf) hmj
  dsimp only at hmj'
  obtain ⟨rfl, rfl, bTm, inner, hb, hs1⟩ := hmj'
  obtain ⟨kfB, gsB, _, hsemB⟩ := ih0.sk cx rest hP hcx hfr hndr k next _ inner bTm hkS hnS hb
  have hs1_eq : s1 = ({ inner with
      env := s.env, eff := s.eff, memo := s.memo,
      fns := inner.fns.set! s.fns.size (s!"{fname}${s.fns.size}",
        { arg := tupleTy ((visible s.env).map (·.2.ty) ++ []), ret := k.resTy, body := bTm }) } : St) := by
    simpa [fname] using hs1
  obtain ⟨kf01, gs01, hclose⟩ := mkJoin_close (C := C) (Tot := Tot) (sf := sf) (p := cx.prog) hs1_eq kfB gsB
  have hs1_eff : s1.eff = s.eff := by rw [hs1_eq]
  have hs1_env : s1.env = s.env := by rw [hs1_eq]
  have kf1' : KF s1 s' := by rw [hs']; exact KF.of_eq rfl rfl rfl
  have gs1' : GS C Tot sf cx.prog s1 s' := by rw [hs']; exact GS.of_eq rfl
  refine ⟨kf01.trans kf1', GS.transK kf01 kf1' gs01 gs1', ?_, ?_⟩
  · intro A hbad
    rw [hs1_eff, ev_seqs, hbad]; rfl
  · intro K M brkNames RNext RRet RBrk hkSem hnSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
    have hvis : visible s.env = s.env := visible_of_nodup hnd
    have hq01 : GQ Tot sf O s s1 K := (hG.sub (KF.refl s) kf1').q
    obtain ⟨hqB, hsf_j⟩ := hclose K O hq01
    -- Evaluate `seqs s1.eff.toList (.call s.fns.size (tupleTm (vs.map (·.tm) ++ [])))`
    rw [ev_seqs, ite_eq_left (by rw [hs1_eff]; exact hok)]
    have hvs0 : Forall2 (fun x v => s.env.lookup x = some v) (s.env.map (·.1)) vs := by
      simpa [hs1_env, hvis] using hvs
    obtain ⟨dvs, hdvs_rel, hdvs_lu⟩ := localsTuple_vals hρ hvs0
    have hvs_eq : vs = s.env.map (·.2) := forall2_unique hvs0 (lookup_zip_eq hnd)
    have hdvs_rel' : Forall2 (fun t dv => Rel C K A dv t) vs dvs := by
      have aux : ∀ (ds : List DV) (ts : List TT), Forall2 (Rel C K A) ds ts → Forall2 (fun t dv => Rel C K A dv t) ts ds := by
        intro ds; induction ds with
        | nil => intro ts h0; cases ts with | nil => trivial | cons _ _ => exact h0.elim
        | cons _ _ ih => intro ts h0; cases ts with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
      exact aux dvs vs hdvs_rel
    have hloc_ev : ev C A (tupleTm (vs.map (·.tm) ++ [])) = .ok (tupV (encs K dvs)) := by
      rw [List.append_nil]
      exact ev_tupleTm_ok (forall2_encs hdvs_rel')
    have hcall_ev : ev C A (.call s.fns.size (tupleTm (vs.map (·.tm) ++ []))) =
        ev C (fun _ => tupV (encs K dvs)) bTm := by
      simp only [ev, denWith] at hloc_ev ⊢
      rw [hloc_ev, Res.bind, Unf.unf (C := C) (sf := sf), hsf_j]
    rw [hcall_ev]
    -- Establish invariants at `sBody0`
    let sBody0 : St := { s with
      fns := s.fns.push (s!"{fname}${s.fns.size}",
        { arg := tupleTy ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ []), ret := k.resTy, body := Tm.trap k.resTy }),
      env := (visible s.env).zipIdx.map fun ((x, v), j) =>
        (x, (⟨proj ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ []).length j (.var 0), v.ty⟩ : TT)),
      eff := #[] }
    have hN_B : NC Tot sBody0 := nc_of_mkJoin (Tot := Tot) (s := s)
      (nm := s!"{fname}${s.fns.size}")
      (argT := tupleTy ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ [])) (retT := k.resTy)
      (locals := visible s.env) (n := ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ []).length) hN
    have hnd_B : NodupEnv sBody0 := nodup_of_mkJoin (s := s)
      (nm := s!"{fname}${s.fns.size}")
      (argT := tupleTy ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ [])) (retT := k.resTy)
      (locals := visible s.env) (n := ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ []).length) (by rw [hvis]; exact hnd)
    have hfd_B : FreshDollar sBody0 := by
      have h0 := freshDollar_of_mkJoin (s := s)
        (nm := s!"{fname}${s.fns.size}")
        (argT := tupleTy ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ [])) (retT := k.resTy)
        (n := ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ []).length) hfd
      simpa only [sBody0, hvis] using h0
    have hdvs_tys : Forall2 (fun p dv => TyOK K p.2.ty dv) s.env dvs := by
      have aux : ∀ (l : List (String × TT)) (ds : List DV),
          Forall2 (Rel C K A) ds (l.map (·.2)) → Forall2 (fun p dv => TyOK K p.2.ty dv) l ds := by
        intro l; induction l with
        | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
        | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1.2, ih _ h0.2⟩
      exact aux s.env dvs (hvs_eq ▸ hdvs_rel)
    have hdvs_look : Forall2 (fun p dv => ρ.lookup p.1 = some dv) s.env dvs := by
      have aux : ∀ (l : List (String × TT)) (ds : List DV),
          Forall2 (fun x dv => ρ.lookup x = some dv) (l.map (·.1)) ds → Forall2 (fun p dv => ρ.lookup p.1 = some dv) l ds := by
        intro l; induction l with
        | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
        | cons _ _ ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
      exact aux s.env dvs hdvs_lu
    have hdom_ρ : ∀ x, (ρ.lookup x).isSome = true → x ∈ s.env.map (·.1) := fun x hx => by
      rw [envRel_dom_iff hρ] at hx; exact env_mem_map_iff_lookup.2 hx
    have hρ_B := envRel_of_mkJoin (C := C) (K := K) (ρ := ρ) (locals := s.env) (dvs := dvs) (extraVs := [])
      hnd hdvs_tys hdvs_look hdom_ρ
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at hρ_B
    have hlen_eq : ((visible s.env).map (fun (p : String × TT) => p.2.ty) ++ []).length = s.env.length := by simp [hvis]
    have hnext_B : NextSem C Tot sf cx K M sBody0.fns.size next RNext :=
      fun s0 s1' t1 hn1 A1 ρ1 O1 hN1 hnd1 hfd1 hF1 =>
        hnSem s0 s1' t1 hn1 A1 ρ1 O1 hN1 hnd1 hfd1 (Nat.le_trans (by simp [sBody0]) hF1)
    have hGP_B' : GP C Tot sf cx.prog (s.fns.size :: O) sBody0 inner K M :=
      ⟨hqB, fun g i hgi hci => hG.call g i (by rw [hs']; simp only []; rw [hs1_eq]; exact hgi) hci, hG.dok, hG.hok⟩
    exact hsemB K M brkNames RNext RRet RBrk hkSem hnext_B
      (fun _ => tupV (encs K dvs)) ρ (s.fns.size :: O)
      hN_B hnd_B hfd_B hGP_B'
      (by simpa [sBody0, hvis, hlen_eq] using hρ_B) hsc_m hsc_b rfl m hm

/-- Unpack the `boundCall` + checkpoint continuation after `stmt` in `stmtsK`'s fast path. -/
private theorem fast_after_stmt {n : Nat} {cx : Ctx} {k : K} {st : Stmt} {rest : List Stmt} {next : M Tm}
    {s1 s' : St} {t : Tm}
    (h : (match st with
      | .let _ x _ _ _ | .assign _ (.var _ x _) _ => do
        let st0 : St ← get
        let v ← lookupVar x
        let boundCall ← pure (mayFailT (totalFn st0) v.tm && !(v.tm matches .var _))
        let st1 : St ← get
        if (boundCall || decide (st1.env.foldl (fun n (p : String × TT) => n + sizeUpTo 2000 p.2.tm) 0 > 2000)) = true then
          let (j, ls) ← mkJoin ((cx.self.map fun (f : Func) => f.name).getD "law") k.resTy true [] fun _ _ =>
            stmtsK n cx k rest next
          emit (.call j (← localsTuple ls []))
        else stmtsK n cx k rest next
      | _ => do
        let boundCall ← pure false
        let st1 : St ← get
        if (boundCall || decide (st1.env.foldl (fun n (p : String × TT) => n + sizeUpTo 2000 p.2.tm) 0 > 2000)) = true then
          let (j, ls) ← mkJoin ((cx.self.map fun (f : Func) => f.name).getD "law") k.resTy true [] fun _ _ =>
            stmtsK n cx k rest next
          emit (.call j (← localsTuple ls []))
        else stmtsK n cx k rest next) s1 = .ok (t, s')) :
    (do
      let (j, ls) ← mkJoin ((cx.self.map fun (f : Func) => f.name).getD "law") k.resTy true [] fun _ _ =>
        stmtsK n cx k rest next
      emit (.call j (← localsTuple ls []))) s1 = .ok (t, s') ∨
    stmtsK n cx k rest next s1 = .ok (t, s') := by
  have unpack_if : ∀ (bc : Bool),
      (do
        let st1 : St ← get
        if (bc || decide (st1.env.foldl (fun n (p : String × TT) => n + sizeUpTo 2000 p.2.tm) 0 > 2000)) = true then
          let (j, ls) ← mkJoin ((cx.self.map fun (f : Func) => f.name).getD "law") k.resTy true [] fun _ _ =>
            stmtsK n cx k rest next
          emit (.call j (← localsTuple ls []))
        else stmtsK n cx k rest next) s1 = .ok (t, s') →
      (do
        let (j, ls) ← mkJoin ((cx.self.map fun (f : Func) => f.name).getD "law") k.resTy true [] fun _ _ =>
          stmtsK n cx k rest next
        emit (.call j (← localsTuple ls []))) s1 = .ok (t, s') ∨
      stmtsK n cx k rest next s1 = .ok (t, s') := by
    intro bc h0
    obtain ⟨st1, sg, hg, h1⟩ := bind_ok h0
    obtain ⟨hst1, hsg⟩ := get_ok hg; rw [hst1, hsg] at h1
    rcases hite_split_stmts h1 with ⟨_, hcp⟩ | ⟨_, hno⟩
    · exact .inl hcp
    · exact .inr hno
  cases st with
  | «let» _ x _ _ _ =>
    obtain ⟨st0, sa, hg, h1⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok hg
    obtain ⟨v, sb, hlu, h2⟩ := bind_ok h1; obtain ⟨rfl, _⟩ := lookupVar_ok hlu
    obtain ⟨bc, sc, hp, h3⟩ := bind_ok h2; obtain ⟨_, rfl⟩ := pure_ok hp
    exact unpack_if bc h3
  | assign _ pl _ =>
    cases pl with
    | var _ x _ =>
      obtain ⟨st0, sa, hg, h1⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok hg
      obtain ⟨v, sb, hlu, h2⟩ := bind_ok h1; obtain ⟨rfl, _⟩ := lookupVar_ok hlu
      obtain ⟨bc, sc, hp, h3⟩ := bind_ok h2; obtain ⟨_, rfl⟩ := pure_ok hp
      exact unpack_if bc h3
    | _ =>
      obtain ⟨bc, sc, hp, h3⟩ := bind_ok h; obtain ⟨_, rfl⟩ := pure_ok hp
      exact unpack_if bc h3
  | _ =>
    obtain ⟨bc, sc, hp, h3⟩ := bind_ok h; obtain ⟨_, rfl⟩ := pure_ok hp
    exact unpack_if bc h3

/-- Soundness of `stmtsK` at budget `n + 1` on the full CPS fragment (`fragKSs`). -/
theorem psk_stmtsK {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) (cx : Ctx) (ss : List Stmt) :
    PSK1 C Tot sf G (n + 1) cx ss := by
  have ih0 := ih n (Nat.le_refl n)
  intro hP hcx hfss hndss k next s s' t hkS hnS h
  simp only [stmtsK] at h
  cases ss with
  | nil =>
    obtain ⟨kf, gs, htr⟩ := hnS s s' t h
    refine ⟨kf, gs, htr, ?_⟩
    intro K M brkNames RNext RRet RBrk _ hnSem A ρ O hN hnd hfd hG hρ hsc_m _ hok m _
    match m with
    | 0 => simp [CoreSem.execsK, OutK]
    | 1 => simp [CoreSem.execsK, OutK]
    | _ + 2 =>
      simp only [CoreSem.execsK, OutK]
      exact hnSem s s' t h A ρ O hN hnd hfd (Nat.le_refl _) hG hρ hsc_m hok
  | cons st rest =>
    simp only [fragKSs, noDollarSs, Bool.and_eq_true] at hfss hndss
    obtain ⟨hfst, hfrest⟩ := hfss
    obtain ⟨hndst, hndrest⟩ := hndss
    rcases hite_split_stmts h with ⟨hfast, h⟩ | ⟨hnfast, h⟩
    · -- Fast path: `!stmtK? cx.prog st && !(st matches .forRange ..)`
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfast
      have hfst_e : fragS G st = true := fragKE_of_not_k.2.2.2.1 st hfst hfast.1
      obtain ⟨u_st, s1, hst, h1⟩ := bind_ok h
      obtain ⟨st1, nc1, gs1, out1⟩ := ih0.s cx st hfst_e hP s s1 u_st hst
      -- Unify both branches of the checkpoint `if` into a single continuation spec from `s1` to `s'`
      have hcont : KF s1 s' ∧ GS C Tot sf cx.prog s1 s' ∧
          (∀ A, allOk C A s1.eff.toList = false → ev C A t = .trap) ∧
          ∀ K M brkNames RNext RRet RBrk,
            KSem C Tot sf cx K M k brkNames RRet RBrk →
            NextSem C Tot sf cx K M s1.fns.size next RNext →
            ∀ A ρ O, NC Tot s1 → NodupEnv s1 → FreshDollar s1 →
              GP C Tot sf cx.prog O s1 s' K M →
              EnvRel C K A ρ s1.env → HasScope cx.muts ρ → HasScope brkNames ρ →
              allOk C A s1.eff.toList = true →
              ∀ m ≤ M, OutK (fun _ ρ' x => RNext ρ' x) RRet RBrk (CoreSem.execsK m cx.prog ρ rest) (ev C A t) := by
        rcases fast_after_stmt h1 with hcp | hnocp
        · exact checkpoint_join_ok ih0 hP hcx hfrest hndrest hkS hnS hcp
        · exact ih0.sk cx rest hP hcx hfrest hndrest k next s1 s' t hkS hnS hnocp
      obtain ⟨kf2, gs2, htr2, hsem2⟩ := hcont
      refine ⟨st1.kf.trans kf2, GS.transK st1.kf kf2 gs1 gs2,
        fun A hbad => htr2 A (eff_trap_of_step st1 hbad), ?_⟩
      intro K M brkNames RNext RRet RBrk hkSem hnSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
      cases m with
      | zero => simp [CoreSem.execsK, OutK]
      | succ m' =>
        simp only [CoreSem.execsK]
        have hTP1 : TP Tot s1 := (hG.sub (KF.refl s) kf2).q.tp
        have hN1 : NC Tot s1 := nc1 hTP1 hN
        have hnd1 : NodupEnv s1 := (nodupEnv_frag (cx := cx) ih hP n (Nat.le_succ n)).2 st hfst_e s s1 u_st hst hnd
        have hlift := execK_lift_frag (p := cx.prog) (G := G) (n := m') (ρ := ρ) hfst_e
        have hout := out1 K A m' ρ O hN ((hG.sub (KF.refl s) kf2).mono (by omega)) hρ hok
        cases hsk : CoreSem.execK m' cx.prog ρ st with
        | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
        | trap =>
          rw [hsk] at hlift; rw [hlift] at hout
          simp only [Clever.Kernel.CoreSem.trap_bind, OutK]
          exact htr2 A hout
        | ok o1 =>
          rw [hsk] at hlift
          cases o1 with
          | ret _ _ | brk _ => exact hlift.elim
          | val _ ρ1 =>
            obtain ⟨ρ1', hex, hlu1⟩ := hlift
            rw [hex] at hout
            obtain ⟨hok1, hEnv1⟩ := hout
            have hEnv1' : EnvRel C K A ρ1 s1.env := envRel_of_lookup_eq hlu1 hEnv1
            have hdom1 : ∀ z, (ρ.lookup z).isSome = true → (ρ1.lookup z).isSome = true :=
              (evalK_dom_core cx.prog m').2.2.1 ρ st (.val _ ρ1) hsk
            have hdol1 : ∀ z, noDollar z = false → ρ1.lookup z = ρ.lookup z := by
              intro z hz
              have h1 := (noDollar_envEq_core cx.prog m').2.2.2.1 ρ ρ st (EnvEq.refl _) hndst
              rw [hex] at h1; rw [← hlu1 z]; exact h1.2 z hz
            have hfd1 : FreshDollar s1 :=
              freshDollar_of_envRel hnd hnd1 hfd st1.kf.fns.size hρ hEnv1' hdom1 hdol1
            have hsc_m1 : HasScope cx.muts ρ1 := hasScope_of_dom hsc_m hdom1
            have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b hdom1
            have hnSem1 : NextSem C Tot sf cx K M s1.fns.size next RNext :=
              fun s0 s1' t1 hn1 A1 ρ2 O1 hN0 hnd0 hfd0 hF0 =>
                hnSem s0 s1' t1 hn1 A1 ρ2 O1 hN0 hnd0 hfd0 (Nat.le_trans st1.kf.fns.size hF0)
            simp only [Clever.Kernel.CoreSem.ok_bind]
            exact hsem2 K M brkNames RNext RRet RBrk hkSem hnSem1 A ρ1 O hN1 hnd1 hfd1
              (hG.sub st1.kf (KF.refl s')) hEnv1' hsc_m1 hsc_b1 hok1 m' (by omega)
    · -- Non-fast path: `match st with ...`
      cases st with
      | ret _ e =>
        simp only [fragKS, noDollarS] at hfst hndst
        let kv_ret : TT → M Tm := fun v =>
          match k.ret with
          | some r => do r (← finalOf n cx v)
          | none => refuse "`return` outside a function"
        have hkvS : KvStruct C Tot sf cx kv_ret := by
          intro v s0 s1 t0 hkv0
          simp only [kv_ret] at hkv0
          cases hkr : k.ret with
          | none => simp only [hkr] at hkv0; exact absurd hkv0 refuse_ne
          | some kr =>
            simp only [hkr] at hkv0
            obtain ⟨fin, sa, hfin, hkr_ok⟩ := bind_ok hkv0
            obtain ⟨hsa, hfin_cb, hfin_tr, _⟩ := finalOf_ok (C := C) (Tot := Tot) hfin
            rw [hsa] at hkr_ok
            obtain ⟨kf1, gs1, _, htr_eff, htr_fin⟩ := hkS.1 kr hkr fin s0 s1 t0 hkr_ok
            exact ⟨kf1, gs1, htr_eff, fun A _ _ _ htr _ => htr_fin A (hfin_tr A htr)⟩
        obtain ⟨kf, gs, htr, hsem⟩ := ih0.ek cx e hP hcx hfst hndst k kv_ret s s' t hkS hkvS h
        refine ⟨kf, gs, htr, ?_⟩
        intro K M brkNames RNext RRet RBrk hkSem _ A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
        cases m with
        | zero => simp [CoreSem.execsK, OutK]
        | succ m' =>
          cases m' with
          | zero => simp [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.err_bind, OutK]
          | succ m'' =>
            simp only [CoreSem.execsK, CoreSem.execK]
            have hkvSem : KvSem C Tot sf cx K M s.fns.size kv_ret RRet := by
              intro v s0 s1 t0 hkv0 A0 ρ0 O0 hN0 _ _ _ hcb0 hG0 hρ0 _ hok0 dv hrel0
              simp only [kv_ret] at hkv0
              cases hkr : k.ret with
              | none => simp only [hkr] at hkv0; exact absurd hkv0 refuse_ne
              | some kr =>
                simp only [hkr] at hkv0
                obtain ⟨fin, sa, hfin, hkr_ok⟩ := bind_ok hkv0
                obtain ⟨hsa, hfin_cb, _, hfin_ev⟩ := finalOf_ok (C := C) (Tot := Tot) hfin
                rw [hsa] at hkr_ok
                have hkr_sem := hkSem.1 kr hkr fin s0 s1 t0 hkr_ok A0 O0 hN0 (hfin_cb hN0 hcb0) hG0 hok0 dv ρ0
                have hfe := hfin_ev K A0 ρ0 hρ0 dv hrel0
                cases hself : cx.self with
                | none =>
                  simp only [hself] at hkr_sem hfe
                  exact hkr_sem (hfe (hcx.2 hself))
                | some f =>
                  simp only [hself] at hkr_sem hfe
                  have hfe' := hfe (hcx.1 f hself).2.2
                  cases henc : encFinal cx.prog K (f.params.filter (·.mode == .refMut)) dv ρ0 with
                  | none => exact hkSem.2.2.2.2 (by simp [hkr]) f hself dv ρ0 _ henc
                  | some fv =>
                    simp only [henc] at hkr_sem hfe'
                    exact hkr_sem hfe'
            have hres := hsem K M brkNames RRet RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m'' (by omega)
            cases hek : CoreSem.evalK m'' cx.prog ρ e with
            | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
            | trap => rw [hek] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
            | ok oe =>
              rw [hek] at hres
              cases oe <;> simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hres
      | brk _ =>
        cases hkb : k.brk with
        | none => simp only [hkb] at h; exact absurd h refuse_ne
        | some kb =>
          simp only [hkb] at h
          obtain ⟨kf, gs, htr⟩ := hkS.2 kb hkb s s' t h
          refine ⟨kf, gs, htr, ?_⟩
          intro K M brkNames RNext RRet RBrk hkSem _ A ρ O hN _ _ hG hρ hsc_m hsc_b hok m _
          match m with
          | 0 => simp [CoreSem.execsK, OutK]
          | 1 => simp [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.err_bind, OutK]
          | _ + 2 =>
            simp only [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.ok_bind, pure, OutK]
            exact hkSem.2.1 kb hkb s s' t h A ρ O hN hG hρ hsc_m hsc_b hok
      | expr _ e =>
        simp only [fragKS, noDollarS] at hfst hndst
        let kv_e : TT → M Tm := fun v => do record v.tm; stmtsK n cx k rest next
        have hkvS : KvStruct C Tot sf cx kv_e := by
          intro v s0 s1 t0 hkv0
          obtain ⟨_, sa, hrec, hsk⟩ := bind_ok hkv0
          have hreq := record_fns hrec
          have kf0a : KF s0 sa := KF.of_eq hreq.2.2.1 hreq.1 hreq.2.1 hreq.2.2.2.2.1 hreq.2.2.2.2.2.1 hreq.2.2.2.2.2.2
          have gs0a : GS C Tot sf cx.prog s0 sa := GS.of_eq hreq.2.1
          obtain ⟨kfa1, gsa1, htra1, _⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sa s1 t0 hkS hnS hsk
          refine ⟨kf0a.trans kfa1, GS.transK kf0a kfa1 gs0a gsa1, ?_, ?_⟩
          · intro A hbad
            exact htra1 A (eff_trap_of_step (record_step hrec) hbad)
          · intro A hT _ hcb htr hmf
            have hT0 : TP Tot s0 := TP.of_step (record_step hrec) (TP.of_fp kfa1.fns hT)
            apply htra1 A
            rw [allOk_record hrec hT0 hcb, hmf, okR_ev.2 htr]; simp
        obtain ⟨kf, gs, htr, hsem⟩ := ih0.ek cx e hP hcx hfst hndst k kv_e s s' t hkS hkvS h
        refine ⟨kf, gs, htr, ?_⟩
        intro K M brkNames RNext RRet RBrk hkSem hnSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
        cases m with
        | zero => simp [CoreSem.execsK, OutK]
        | succ m' =>
          cases m' with
          | zero => simp [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.err_bind, OutK]
          | succ m'' =>
            simp only [CoreSem.execsK, CoreSem.execK]
            have hkvSem : KvSem C Tot sf cx K M s.fns.size kv_e
                (fun _ ρ1 x => HasScope brkNames ρ1 →
                  OutK (fun _ ρ2 y => RNext ρ2 y) RRet RBrk (CoreSem.execsK (m'' + 1) cx.prog ρ1 rest) x) := by
              intro v s0 s1 t0 hkv0 A0 ρ0 O0 hN0 hnd0 hfd0 hF0 hcb0 hG0 hρ0 hsc0 hok0 dv hrel0 hsc_b0
              obtain ⟨_, sa, hrec, hsk⟩ := bind_ok hkv0
              have hreq := record_fns hrec
              have kf0a : KF s0 sa := KF.of_eq hreq.2.2.1 hreq.1 hreq.2.1 hreq.2.2.2.2.1 hreq.2.2.2.2.2.1 hreq.2.2.2.2.2.2
              obtain ⟨kfa1, _, _, hsema1⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sa s1 t0 hkS hnS hsk
              have hTP0 : TP Tot s0 := (hG0.sub (KF.refl s0) (kf0a.trans kfa1)).q.tp
              have hNa : NC Tot sa := record_nc hrec hTP0 hN0 hcb0
              have hnda : NodupEnv sa := by simp only [NodupEnv, hreq.2.2.2.1]; exact hnd0
              have hfda : FreshDollar sa := by simp only [FreshDollar, hreq.2.2.2.1, hreq.1]; exact hfd0
              have hoka : allOk C A0 sa.eff.toList = true := by
                rw [allOk_record hrec hTP0 hcb0, hok0, okR_ok hrel0.1]; rfl
              have hnSem_a : NextSem C Tot sf cx K M sa.fns.size next RNext :=
                fun sx sy ty hny Ax ρx Ox hNx hndx hfdx hFx =>
                  hnSem sx sy ty hny Ax ρx Ox hNx hndx hfdx (Nat.le_trans hF0 (by rw [← hreq.1]; exact hFx))
              exact hsema1 K M brkNames RNext RRet RBrk hkSem hnSem_a A0 ρ0 O0 hNa hnda hfda
                (hG0.sub kf0a (KF.refl s1)) (by rw [hreq.2.2.2.1]; exact hρ0) hsc0 hsc_b0 hoka (m'' + 1) (by omega)
            have hres := hsem K M brkNames _ RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m'' (by omega)
            cases hek : CoreSem.evalK m'' cx.prog ρ e with
            | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
            | trap => rw [hek] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
            | ok oe =>
              rw [hek] at hres
              have hdom_e := (evalK_dom_core cx.prog m'').1 ρ e oe hek
              cases oe with
              | ret _ _ | brk _ => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hres
              | val _ ρ1 =>
                have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom_e z]; exact hz)
                simpa [Clever.Kernel.CoreSem.ok_bind, pure] using hres hsc_b1
      | «let» _ x _ _ e =>
        simp only [fragKS, noDollarS, Bool.and_eq_true] at hfst hndst
        obtain ⟨hndx, hnde⟩ := hndst
        let kv_let : TT → M Tm := fun v => do record v.tm; bindVar x v; stmtsK n cx k rest next
        have hkvS : KvStruct C Tot sf cx kv_let := by
          intro v s0 s1 t0 hkv0
          obtain ⟨_, sa, hrec, h1⟩ := bind_ok hkv0
          obtain ⟨_, sb, hbv, hsk⟩ := bind_ok h1
          have hreq := record_fns hrec
          have hsb := bindVar_ok hbv
          have kf0b : KF s0 sb := by
            rw [hsb]; exact KF.of_eq hreq.2.2.1 hreq.1 hreq.2.1 hreq.2.2.2.2.1 hreq.2.2.2.2.2.1 hreq.2.2.2.2.2.2
          have gs0b : GS C Tot sf cx.prog s0 sb := by rw [hsb]; exact GS.of_eq hreq.2.1
          obtain ⟨kfb1, gsb1, htrb1, _⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sb s1 t0 hkS hnS hsk
          refine ⟨kf0b.trans kfb1, GS.transK kf0b kfb1 gs0b gsb1, ?_, ?_⟩
          · intro A hbad
            exact htrb1 A (by rw [hsb]; exact eff_trap_of_step (record_step hrec) hbad)
          · intro A hT _ hcb htr hmf
            have hT0 : TP Tot s0 := TP.of_step (record_step hrec) (by
              have hTb := TP.of_fp kfb1.fns hT; rw [hsb] at hTb; exact hTb)
            apply htrb1 A
            rw [hsb]; simp only []; rw [allOk_record hrec hT0 hcb, hmf, okR_ev.2 htr]; simp
        obtain ⟨kf, gs, htr, hsem⟩ := ih0.ek cx e hP hcx hfst hnde k kv_let s s' t hkS hkvS h
        refine ⟨kf, gs, htr, ?_⟩
        intro K M brkNames RNext RRet RBrk hkSem hnSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
        cases m with
        | zero => simp [CoreSem.execsK, OutK]
        | succ m' =>
          cases m' with
          | zero => simp [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.err_bind, OutK]
          | succ m'' =>
            simp only [CoreSem.execsK, CoreSem.execK]
            have hkvSem : KvSem C Tot sf cx K M s.fns.size kv_let
                (fun dv ρ1 res => HasScope brkNames ρ1 →
                  OutK (fun _ ρ2 y => RNext ρ2 y) RRet RBrk
                    (CoreSem.execsK (m'' + 1) cx.prog (CoreSem.setVar ρ1 x dv) rest) res) := by
              intro v s0 s1 t0 hkv0 A0 ρ0 O0 hN0 hnd0 hfd0 hF0 hcb0 hG0 hρ0 hsc0 hok0 dv hrel0 hsc_b0
              obtain ⟨_, sa, hrec, h1⟩ := bind_ok hkv0
              obtain ⟨_, sb, hbv, hsk⟩ := bind_ok h1
              have hreq := record_fns hrec
              have hsb := bindVar_ok hbv
              have kf0b : KF s0 sb := by
                rw [hsb]; exact KF.of_eq hreq.2.2.1 hreq.1 hreq.2.1 hreq.2.2.2.2.1 hreq.2.2.2.2.2.1 hreq.2.2.2.2.2.2
              obtain ⟨kfb1, _, _, hsemb1⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sb s1 t0 hkS hnS hsk
              have hTP0 : TP Tot s0 := (hG0.sub (KF.refl s0) (kf0b.trans kfb1)).q.tp
              have hNa : NC Tot sa := record_nc hrec hTP0 hN0 hcb0
              have hNb : NC Tot sb := bindVar_nc hbv hNa (by rw [hreq.1]; exact hcb0)
              have hnda : NodupEnv sa := by simp only [NodupEnv, hreq.2.2.2.1]; exact hnd0
              have hndb : NodupEnv sb := nodupEnv_bindVar hbv hnda
              have hfda : FreshDollar sa := by simp only [FreshDollar, hreq.2.2.2.1, hreq.1]; exact hfd0
              have hfdb : FreshDollar sb := freshDollar_bindVar hbv hnda hfda (.inl hndx)
              have hokb : allOk C A0 sb.eff.toList = true := by
                rw [hsb]; simp only []; rw [allOk_record hrec hTP0 hcb0, hok0, okR_ok hrel0.1]; rfl
              have hρb : EnvRel C K A0 (CoreSem.setVar ρ0 x dv) sb.env := by
                rw [hsb]; exact (show EnvRel C K A0 ρ0 sa.env by rw [hreq.2.2.2.1]; exact hρ0).set hrel0
              have hnSem_b : NextSem C Tot sf cx K M sb.fns.size next RNext :=
                fun sx sy ty hny Ax ρx Ox hNx hndx hfdx hFx =>
                  hnSem sx sy ty hny Ax ρx Ox hNx hndx hfdx (Nat.le_trans hF0 (by rw [← hreq.1, ← (show sb.fns = sa.fns by rw [hsb])]; exact hFx))
              exact hsemb1 K M brkNames RNext RRet RBrk hkSem hnSem_b A0 (CoreSem.setVar ρ0 x dv) O0 hNb hndb hfdb
                (hG0.sub kf0b (KF.refl s1)) hρb (hasScope_setVar hsc0) (hasScope_setVar hsc_b0) hokb (m'' + 1) (by omega)
            have hres := hsem K M brkNames _ RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m'' (by omega)
            cases hek : CoreSem.evalK m'' cx.prog ρ e with
            | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
            | trap => rw [hek] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
            | ok oe =>
              rw [hek] at hres
              have hdom_e := (evalK_dom_core cx.prog m'').1 ρ e oe hek
              cases oe with
              | ret _ _ | brk _ => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hres
              | val dv ρ1 =>
                have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom_e z]; exact hz)
                simpa [Clever.Kernel.CoreSem.ok_bind, pure] using hres hsc_b1
      | assign _ pl e =>
        cases pl with
        | var ty_p x mode_p =>
          simp only [fragKS, noDollarS, noDollarPl, Bool.and_eq_true] at hfst hndst
          obtain ⟨hndx, hnde⟩ := hndst
          let kv_asg : TT → M Tm := fun v => do assignPlace n cx (.var ty_p x mode_p) v; stmtsK n cx k rest next
          have hkvS : KvStruct C Tot sf cx kv_asg := by
            intro v s0 s1 t0 hkv0
            obtain ⟨_, sb, hap, hsk⟩ := bind_ok hkv0
            cases n with
            | zero => simp only [assignPlace] at hap; exact absurd hap tooDeep_ne
            | succ n' =>
              simp only [assignPlace] at hap
              obtain ⟨_, sa, hrec, hbv⟩ := bind_ok hap
              have hreq := record_fns hrec
              have hsb := bindVar_ok hbv
              have kf0b : KF s0 sb := by
                rw [hsb]; exact KF.of_eq hreq.2.2.1 hreq.1 hreq.2.1 hreq.2.2.2.2.1 hreq.2.2.2.2.2.1 hreq.2.2.2.2.2.2
              have gs0b : GS C Tot sf cx.prog s0 sb := by rw [hsb]; exact GS.of_eq hreq.2.1
              obtain ⟨kfb1, gsb1, htrb1, _⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sb s1 t0 hkS hnS hsk
              refine ⟨kf0b.trans kfb1, GS.transK kf0b kfb1 gs0b gsb1, ?_, ?_⟩
              · intro A hbad
                exact htrb1 A (by rw [hsb]; exact eff_trap_of_step (record_step hrec) hbad)
              · intro A hT _ hcb htr hmf
                have hT0 : TP Tot s0 := TP.of_step (record_step hrec) (by
                  have hTb := TP.of_fp kfb1.fns hT; rw [hsb] at hTb; exact hTb)
                apply htrb1 A
                rw [hsb]; simp only []; rw [allOk_record hrec hT0 hcb, hmf, okR_ev.2 htr]; simp
          obtain ⟨kf, gs, htr, hsem⟩ := ih0.ek cx e hP hcx hfst hnde k kv_asg s s' t hkS hkvS h
          refine ⟨kf, gs, htr, ?_⟩
          intro K M brkNames RNext RRet RBrk hkSem hnSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
          cases m with
          | zero => simp [CoreSem.execsK, OutK]
          | succ m' =>
            cases m' with
            | zero => simp [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.err_bind, OutK]
            | succ m'' =>
              simp only [CoreSem.execsK, CoreSem.execK]
              have hkvSem : KvSem C Tot sf cx K M s.fns.size kv_asg
                  (fun dv ρ1 res => HasScope brkNames ρ1 →
                    OutK (fun _ ρ2 y => RNext ρ2 y) RRet RBrk
                      (CoreSem.execsK (m'' + 1) cx.prog (CoreSem.setVar ρ1 x dv) rest) res) := by
                intro v s0 s1 t0 hkv0 A0 ρ0 O0 hN0 hnd0 hfd0 hF0 hcb0 hG0 hρ0 hsc0 hok0 dv hrel0 hsc_b0
                obtain ⟨_, sb, hap, hsk⟩ := bind_ok hkv0
                cases n with
                | zero => simp only [assignPlace] at hap; exact absurd hap tooDeep_ne
                | succ n' =>
                  simp only [assignPlace] at hap
                  obtain ⟨_, sa, hrec, hbv⟩ := bind_ok hap
                  have hreq := record_fns hrec
                  have hsb := bindVar_ok hbv
                  have kf0b : KF s0 sb := by
                    rw [hsb]; exact KF.of_eq hreq.2.2.1 hreq.1 hreq.2.1 hreq.2.2.2.2.1 hreq.2.2.2.2.2.1 hreq.2.2.2.2.2.2
                  obtain ⟨kfb1, _, _, hsemb1⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sb s1 t0 hkS hnS hsk
                  have hTP0 : TP Tot s0 := (hG0.sub (KF.refl s0) (kf0b.trans kfb1)).q.tp
                  have hNa : NC Tot sa := record_nc hrec hTP0 hN0 hcb0
                  have hNb : NC Tot sb := bindVar_nc hbv hNa (by rw [hreq.1]; exact hcb0)
                  have hnda : NodupEnv sa := by simp only [NodupEnv, hreq.2.2.2.1]; exact hnd0
                  have hndb : NodupEnv sb := nodupEnv_bindVar hbv hnda
                  have hfda : FreshDollar sa := by simp only [FreshDollar, hreq.2.2.2.1, hreq.1]; exact hfd0
                  have hfdb : FreshDollar sb := freshDollar_bindVar hbv hnda hfda (.inl hndx)
                  have hokb : allOk C A0 sb.eff.toList = true := by
                    rw [hsb]; simp only []; rw [allOk_record hrec hTP0 hcb0, hok0, okR_ok hrel0.1]; rfl
                  have hρb : EnvRel C K A0 (CoreSem.setVar ρ0 x dv) sb.env := by
                    rw [hsb]; exact (show EnvRel C K A0 ρ0 sa.env by rw [hreq.2.2.2.1]; exact hρ0).set hrel0
                  have hnSem_b : NextSem C Tot sf cx K M sb.fns.size next RNext :=
                    fun sx sy ty hny Ax ρx Ox hNx hndx hfdx hFx =>
                      hnSem sx sy ty hny Ax ρx Ox hNx hndx hfdx (Nat.le_trans hF0 (by rw [← hreq.1, ← (show sb.fns = sa.fns by rw [hsb])]; exact hFx))
                  exact hsemb1 K M brkNames RNext RRet RBrk hkSem hnSem_b A0 (CoreSem.setVar ρ0 x dv) O0 hNb hndb hfdb
                    (hG0.sub kf0b (KF.refl s1)) hρb (hasScope_setVar hsc0) (hasScope_setVar hsc_b0) hokb (m'' + 1) (by omega)
              have hres := hsem K M brkNames _ RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m'' (by omega)
              cases hek : CoreSem.evalK m'' cx.prog ρ e with
              | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
              | trap => rw [hek] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
              | ok oe =>
                rw [hek] at hres
                have hdom_e := (evalK_dom_core cx.prog m'').1 ρ e oe hek
                cases oe with
                | ret _ _ | brk _ => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hres
                | val dv ρ1 =>
                  have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom_e z]; exact hz)
                  simpa [Clever.Kernel.CoreSem.ok_bind, pure] using hres hsc_b1
        | index t_idx pos_idx base i chk =>
          cases base with
          | var tyx x mx =>
            simp only [fragKS, noDollarS, noDollarPl, Bool.and_eq_true] at hfst hndst
            obtain ⟨hfi, hfe⟩ := hfst
            obtain ⟨⟨hndx, hndi⟩, hnde⟩ := hndst
            obtain ⟨⟨cur, pp, idxs⟩, s1, hemp, h1⟩ := bind_ok h
            cases n with
            | zero => simp only [evalMutPlace] at hemp; exact absurd hemp tooDeep_ne
            | succ n' =>
            obtain ⟨st1, hnd1, nc1, gs1, rfl, ii, rfl, out1⟩ :=
              evalMutPlace_index_ok (fun k hk => ih k (Nat.le_succ_of_le hk)) hP hfi hemp
            obtain ⟨_, s2, hrec, h2⟩ := bind_ok h1
            have hreq := record_fns hrec
            obtain ⟨st_g1, sg1, hg1, h3⟩ := bind_ok h2
            obtain ⟨hst_g1, hsg1⟩ := get_ok hg1; rw [hst_g1, hsg1] at h3
            obtain ⟨st_g2, sg2, hg2, h4⟩ := bind_ok h3
            obtain ⟨hst_g2, hsg2⟩ := get_ok hg2; rw [hst_g2, hsg2] at h4
            -- Unroll the single-element `for (idxTm, j) in [ii].zipIdx` loop
            simp only [List.nil_append, List.zipIdx_cons, List.zipIdx_nil, forIn, List.forIn',
              ForInStep.yield] at h4
            let tmp := s!"$idx{s2.fns.size}.{s2.env.length}.{0}"
            have hnodol_tmp : noDollar tmp = false := by
              have h1 : tmp = "$idx" ++ (toString s2.fns.size ++ ("." ++ (toString s2.env.length ++ ("." ++ toString 0)))) := by
                show (((((toString "$idx" ++ toString s2.fns.size) ++ toString ".") ++ toString s2.env.length) ++ toString ".") ++ toString 0) = _
                simp only [String.append_assoc]; rfl
              rw [h1]; exact noDollar_prefix "$idx" _ rfl
            obtain ⟨tmpNames, s3, hfor, h5⟩ := bind_ok h4
            simp only [forIn', List.forIn', List.forIn'.loop] at hfor
            obtain ⟨step, s3a, hstep, hfor_rest⟩ := bind_ok hfor
            obtain ⟨_, s3b, hbv, hstep_p⟩ := bind_ok hstep
            obtain ⟨rfl, hs3b⟩ := pure_ok hstep_p
            simp only [List.forIn'.loop] at hfor_rest
            obtain ⟨rfl, hs3a⟩ := pure_ok hfor_rest
            have hs3 : s3 = { s2 with env := (tmp, ⟨ii, .bv 64⟩) :: s2.env.filter (·.1 != tmp) } := by
              rw [hs3a, hs3b]; exact bindVar_ok hbv
            have hbv' : bindVar tmp ⟨ii, .bv 64⟩ s2 = .ok ((), s3) := by rw [hs3a, hs3b]; exact hbv
            simp only [List.nil_append] at h5
            let kv_idx : TT → M Tm := fun v => do
              let idxTms ← [tmp].mapM fun tm => do pure (← lookupVar tm).tm
              modify fun st => { st with env := st.env.filter fun (z, _) => ![tmp].contains z }
              assignPlacePath cx idxTms (.index (.var x) 0) v
              stmtsK (n' + 1) cx k rest next
            have hkvS : KvStruct C Tot sf cx kv_idx := by
              intro v s4 s5 t0 hkv0
              simp only [kv_idx, List.mapM_cons, List.mapM_nil] at hkv0
              obtain ⟨idxTms, s4a, hmap, hkv1⟩ := bind_ok hkv0
              obtain ⟨idxTm0, s4a1, hlu_m, hmap1⟩ := bind_ok hmap
              obtain ⟨idxTT, s4a2, hlu, hlu_p⟩ := bind_ok hlu_m
              obtain ⟨rfl, hs4a1⟩ := pure_ok hlu_p
              obtain ⟨hs4a2, hlu_eq⟩ := lookupVar_ok hlu
              rw [hs4a1, hs4a2] at hmap1
              obtain ⟨idxTms_tl, s4a3, hnil_p, hmap2⟩ := bind_ok hmap1
              obtain ⟨rfl, hs4a3⟩ := pure_ok hnil_p
              rw [hs4a3] at hmap2
              obtain ⟨rfl, hs4a⟩ := pure_ok hmap2
              rw [hs4a] at hkv1
              obtain ⟨_, s4b, hmod, hkv2⟩ := bind_ok hkv1
              have hs4b := modify_ok hmod
              obtain ⟨_, s4c, happ, hsk⟩ := bind_ok hkv2
              obtain ⟨st_ap, _, hnc_ap, gs_ap, htr_ap_eff, htr_ap_v, _⟩ := assignPlacePath_index_ok (C := C) (Tot := Tot) (sf := sf) happ
              obtain ⟨kf_sk, gs_sk, htr_sk, _⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next s4c s5 t0 hkS hnS hsk
              have kf4b : KF s4 s4b := by rw [hs4b]; exact KF.of_eq rfl rfl rfl
              have gs4b : GS C Tot sf cx.prog s4 s4b := by rw [hs4b]; exact GS.of_eq rfl
              refine ⟨kf4b.trans (st_ap.kf.trans kf_sk),
                GS.transK kf4b (st_ap.kf.trans kf_sk) gs4b (GS.transK st_ap.kf kf_sk gs_ap gs_sk),
                fun A hbad => htr_sk A (htr_ap_eff A (by rw [hs4b]; exact hbad)), ?_⟩
              intro A hT hN4 hcb_v htr_v hmf_v
              have hN4b : NC Tot s4b := by rw [hs4b]; exact nc_filter_env hN4
              have hT4c : TP Tot s4c := TP.of_fp kf_sk.fns hT
              have hcb_idx : cbelow s4b.fns.size ([idxTT.tm].getD 0 (u64 0)) = true := by
                rw [hs4b]; exact hN4.1 (tmp, idxTT) (mem_of_lookup hlu_eq)
              exact htr_sk A (htr_ap_v A hT4c hN4b (by rw [hs4b]; exact hcb_v) hcb_idx htr_v hmf_v)
            obtain ⟨kf3', gs3', htr3', hsem3'⟩ := ih0.ek cx e hP hcx hfe hnde k kv_idx s3 s' t hkS hkvS h5
            have kf12 : KF s1 s2 := KF.of_eq hreq.2.2.1 hreq.1 hreq.2.1 hreq.2.2.2.2.1 hreq.2.2.2.2.2.1 hreq.2.2.2.2.2.2
            have gs12 : GS C Tot sf cx.prog s1 s2 := GS.of_eq hreq.2.1
            have kf23 : KF s2 s3 := by rw [hs3]; exact KF.of_eq rfl rfl rfl
            have gs23 : GS C Tot sf cx.prog s2 s3 := by rw [hs3]; exact GS.of_eq rfl
            have kf03 : KF s s3 := st1.kf.trans (kf12.trans kf23)
            have gs03 : GS C Tot sf cx.prog s s3 :=
              GS.transK st1.kf (kf12.trans kf23) gs1 (GS.transK kf12 kf23 gs12 gs23)
            have htr03 : ∀ A, allOk C A s.eff.toList = false → allOk C A s3.eff.toList = false := by
              intro A hbad
              rw [hs3]; exact eff_trap_of_step (record_step hrec) (eff_trap_of_step st1 hbad)
            refine ⟨kf03.trans kf3', GS.transK kf03 kf3' gs03 gs3',
              fun A hbad => htr3' A (htr03 A hbad), ?_⟩
            intro K M brkNames RNext RRet RBrk hkSem hnSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
            cases m with
            | zero => simp [CoreSem.execsK, OutK]
            | succ m' =>
              cases m' with
              | zero => simp [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.err_bind, OutK]
              | succ m'' =>
                simp only [CoreSem.execsK, CoreSem.execK]
                have hTP1 : TP Tot s1 := (hG.sub (KF.refl s) (kf12.trans (kf23.trans kf3'))).q.tp
                obtain ⟨hN1, hcb_cur, ii', hii', hcb_ii⟩ := nc1 hTP1 hN
                have hii_eq : ii' = ii := by
                  simp only [List.nil_append] at hii'; exact (List.cons.inj hii').1.symm
                subst hii_eq
                have hN2 : NC Tot s2 := record_nc hrec hTP1 hN1 hcb_cur
                have hN3 : NC Tot s3 := bindVar_nc hbv' hN2 (by rw [hreq.1]; exact hcb_ii)
                have hnd1' : NodupEnv s1 := hnd1 hnd
                have hnd2 : NodupEnv s2 := by simp only [NodupEnv, hreq.2.2.2.1]; exact hnd1'
                have hnd3 : NodupEnv s3 := nodupEnv_bindVar hbv' hnd2
                have hout1 := out1 K A m'' ρ O hN ((hG.sub (KF.refl s) (kf12.trans (kf23.trans kf3'))).mono (by omega)) hρ hok
                cases hρx : ρ.lookup x with
                | none => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                | some vx =>
                  rw [hρx] at hout1
                  cases vx with
                  | seq ety xs =>
                    have hlift := evalK_lift_frag (p := cx.prog) (G := G) (n := m'') (ρ := ρ) hfi
                    cases hik : CoreSem.evalK m'' cx.prog ρ i with
                    | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                    | trap =>
                      rw [hik] at hlift; rw [hlift] at hout1
                      simp only [Clever.Kernel.CoreSem.trap_bind, OutK]
                      apply htr3' A
                      rw [hs3]; simp only []; rw [allOk_record hrec hTP1 hcb_cur]
                      rcases hout1 with hbad | ⟨htr_cur, hmf_cur⟩
                      · rw [hbad]; rfl
                      · rw [htr_cur, hmf_cur]; simp [okR]
                    | ok oi =>
                      rw [hik] at hlift
                      cases oi with
                      | ret _ _ | brk _ => exact hlift.elim
                      | val iv ρ1 =>
                        obtain ⟨ρ1', hev_i, hlu1⟩ := hlift
                        rw [hev_i] at hout1
                        obtain ⟨hok1, hEnv1, hout_k⟩ := hout1
                        have hEnv1' : EnvRel C K A ρ1 s1.env := envRel_of_lookup_eq hlu1 hEnv1
                        have hEnv2 : EnvRel C K A ρ1 s2.env := by rw [hreq.2.2.2.1]; exact hEnv1'
                        have hdom1_eq : ∀ z, (ρ1.lookup z).isSome = (ρ.lookup z).isSome := by
                          intro z; rw [← hlu1 z]; exact (eval_dom_eq cx.prog m'').1 ρ i iv ρ1' hev_i z
                        have hdol1 : ∀ z, noDollar z = false → ρ1.lookup z = ρ.lookup z := by
                          intro z hz
                          have h1 := (noDollar_envEq_core cx.prog m'').1 ρ ρ i (EnvEq.refl _) hndi
                          rw [hev_i] at h1; rw [← hlu1 z]; exact h1.2.2 z hz
                        have hfd1 : FreshDollar s1 :=
                          freshDollar_of_envRel hnd hnd1' hfd st1.kf.fns.size hρ hEnv1'
                            (fun z hz => by rw [hdom1_eq z]; exact hz) hdol1
                        have hfd2 : FreshDollar s2 := by
                          simp only [FreshDollar, hreq.2.2.2.1, hreq.1]; exact hfd1
                        have htmp_not : tmp ∉ s2.env.map (·.1) :=
                          freshDollar_not_mem_idx hfd2 (.inr ⟨rfl, Nat.le_refl _⟩)
                        have hfd3 : FreshDollar s3 :=
                          freshDollar_bindVar hbv' hnd2 hfd2
                            (.inr (.inr (.inr ⟨s2.fns.size, s2.env.length, 0, rfl, .inr ⟨rfl, by simp [htmp_not]⟩⟩)))
                        simp only [Clever.Kernel.CoreSem.ok_bind]
                        cases hidx : CoreSem.idxToNat iv with
                        | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                        | trap =>
                          rw [hidx] at hout_k
                          simp only [Clever.Kernel.CoreSem.trap_bind, OutK]
                          apply htr3' A
                          rw [hs3]; simp only []; rw [allOk_record hrec hTP1 hcb_cur, hout_k.1, hout_k.2]; simp [okR]
                        | ok kIdx =>
                          rw [hidx] at hout_k
                          obtain ⟨hii_ok, hk64, hout_get⟩ := hout_k
                          simp only [Clever.Kernel.CoreSem.ok_bind]
                          by_cases hlt : kIdx < xs.length
                          · simp only [hlt, ↓reduceIte]
                            have hget : xs[kIdx]? = some (xs[kIdx]'hlt) := List.getElem?_eq_getElem hlt
                            rw [hget] at hout_get
                            have hok3 : allOk C A s3.eff.toList = true := by
                              rw [hs3]; simp only []; rw [allOk_record hrec hTP1 hcb_cur, hok1, okR_ok hout_get.1]; rfl
                            let ρ1_ext := CoreSem.setVar ρ1 tmp (.word .w64 kIdx)
                            have hrel_tmp : Rel C K A (.word .w64 kIdx) ⟨ii', .bv 64⟩ :=
                              ⟨by simpa [enc, Width.bits] using hii_ok, ⟨rfl, hk64⟩⟩
                            have hEnv3 : EnvRel C K A ρ1_ext s3.env := by
                              rw [hs3]; exact hEnv2.set hrel_tmp
                            have hsc_m1 : HasScope cx.muts ρ1 := hasScope_of_dom hsc_m (fun z hz => by rw [hdom1_eq z]; exact hz)
                            have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom1_eq z]; exact hz)
                            have hsc_m_ext : HasScope cx.muts ρ1_ext := hasScope_setVar hsc_m1
                            have hsc_b_ext : HasScope brkNames ρ1_ext := hasScope_setVar hsc_b1
                            have htmp_not_m : tmp ∉ cx.muts := by
                              intro hm_in
                              have h1 := hsc_m1 tmp hm_in
                              rw [envRel_dom_iff hEnv2] at h1
                              exact htmp_not (env_mem_map_iff_lookup.2 h1)
                            have htmp_not_b : tmp ∉ brkNames := by
                              intro hm_in
                              have h1 := hsc_b1 tmp hm_in
                              rw [envRel_dom_iff hEnv2] at h1
                              exact htmp_not (env_mem_map_iff_lookup.2 h1)
                            let RVal_e : DV → VEnv → Res → Prop := fun dv ρ2_ext res =>
                              ∀ ρ2, EnvEq ρ2_ext ρ2 →
                                (∀ z, noDollar z = false → ρ2_ext.lookup z = ρ1_ext.lookup z) →
                                (∀ z, noDollar z = false → ρ2.lookup z = ρ1.lookup z) →
                                (∀ z, (ρ2.lookup z).isSome = (ρ1.lookup z).isSome) →
                                match ρ2.lookup x with
                                | some (.seq e' xs') =>
                                  if kIdx < xs'.length then
                                    if CoreSem.hasTy cx.prog e' dv = true then
                                      OutK (fun _ ρ3 y => RNext ρ3 y) RRet RBrk
                                        (CoreSem.execsK (m'' + 1) cx.prog (CoreSem.setVar ρ2 x (.seq e' (xs'.set kIdx dv))) rest) res
                                    else True
                                  else res = .trap
                                | _ => True
                            have hkv_eSem : KvSem C Tot sf cx K M s3.fns.size kv_idx RVal_e := by
                              intro v s4 s5 t0 hkv0 A1 ρ2_ext O1 hN4 hnd4 hfd4 hF4 hcb4 hG4 hρ4 hsc4 hok4 dv hrel_v
                              intro ρ2 heq2 h2dol h2dol_cur hdom2_eq
                              simp only [kv_idx, List.mapM_cons, List.mapM_nil] at hkv0
                              obtain ⟨idxTms, s4a, hmap, hkv1⟩ := bind_ok hkv0
                              obtain ⟨idxTm0, s4a1, hlu_m, hmap1⟩ := bind_ok hmap
                              obtain ⟨idxTT, s4a2, hlu, hlu_p⟩ := bind_ok hlu_m
                              obtain ⟨rfl, hs4a1⟩ := pure_ok hlu_p
                              obtain ⟨hs4a2, hlu_eq⟩ := lookupVar_ok hlu
                              rw [hs4a1, hs4a2] at hmap1
                              obtain ⟨idxTms_tl, s4a3, hnil_p, hmap2⟩ := bind_ok hmap1
                              obtain ⟨rfl, hs4a3⟩ := pure_ok hnil_p
                              rw [hs4a3] at hmap2
                              obtain ⟨rfl, hs4a⟩ := pure_ok hmap2
                              rw [hs4a] at hkv1
                              obtain ⟨_, s4b, hmod, hkv2⟩ := bind_ok hkv1
                              have hs4b := modify_ok hmod
                              obtain ⟨_, s4c, happ, hsk⟩ := bind_ok hkv2
                              obtain ⟨st_ap, hnd_ap, hnc_ap, gs_ap, htr_ap_eff, _, hout_ap⟩ :=
                                assignPlacePath_index_ok (C := C) (Tot := Tot) (sf := sf) happ
                              obtain ⟨kf_sk, _, htr_sk, hsem_sk⟩ :=
                                ih0.sk cx rest hP hcx hfrest hndrest k next s4c s5 t0 hkS hnS hsk
                              have hlu_tmp : ρ2_ext.lookup tmp = some (.word .w64 kIdx) := by
                                rw [h2dol tmp hnodol_tmp]; simp [ρ1_ext, lookup_setVar]
                              have hrel_idx : Rel C K A1 (.word .w64 kIdx) idxTT := by
                                have ht := hρ4 tmp; rw [hlu_tmp, hlu_eq] at ht; exact ht
                              have hidx_ev : ev C A1 ([idxTT.tm].getD 0 (u64 0)) = .ok (.bv 64 (BitVec.ofNat 64 kIdx)) := by
                                simpa [enc, Width.bits] using hrel_idx.1
                              have hN4b : NC Tot s4b := by rw [hs4b]; exact nc_filter_env hN4
                              have hnd4b : NodupEnv s4b := by
                                rw [hs4b]; exact nodupEnv_filter (fun z => ![tmp].contains z) hnd4
                              have hEnv4b : EnvRel C K A1 ρ2 s4b.env := by
                                intro z
                                rw [hs4b]; simp only []
                                by_cases hzt : z = tmp
                                · subst hzt
                                  have h1 : (ρ2.lookup tmp).isSome = false := by
                                    rw [hdom2_eq tmp, envRel_dom_iff hEnv2]
                                    cases hq : s2.env.lookup tmp with
                                    | none => rfl
                                    | some _ => exact absurd (env_mem_map_iff_lookup.2 (by rw [hq]; rfl)) htmp_not
                                  have hρ2_none : ρ2.lookup tmp = none := by
                                    cases hq : ρ2.lookup tmp with | none => rfl | some _ => rw [hq] at h1; cases h1
                                  have hf_none : (s4.env.filter fun p => ![tmp].contains p.1).lookup tmp = none := by
                                    have hct : ([tmp].contains tmp) = true := by simp [List.contains, List.elem]
                                    have hcf : ∀ a, a ≠ tmp → ([tmp].contains a) = false := fun a ha => by
                                      simp [List.contains, List.elem, beq_eq_false_iff_ne.2 ha]
                                    have aux : ∀ ls : List (String × TT), (ls.filter fun p => ![tmp].contains p.1).lookup tmp = none := by
                                      intro ls; induction ls with
                                      | nil => rfl
                                      | cons p ls' ih =>
                                        cases p with | mk pk pv =>
                                          simp only [List.filter_cons]
                                          by_cases hp : pk = tmp
                                          · rw [hp, hct]; simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using ih
                                          · have hb : (tmp == pk) = false := beq_eq_false_iff_ne.2 (Ne.symm hp)
                                            rw [hcf pk hp]; simp only [Bool.not_false, ↓reduceIte, List.lookup_cons, hb, ih]
                                    exact aux s4.env
                                  rw [hρ2_none, hf_none]; trivial
                                · have hfilt_eq : (s4.env.filter fun p => ![tmp].contains p.1).lookup z = s4.env.lookup z := by
                                    have hct : ([tmp].contains tmp) = true := by simp [List.contains, List.elem]
                                    have hcf : ∀ a, a ≠ tmp → ([tmp].contains a) = false := fun a ha => by
                                      simp [List.contains, List.elem, beq_eq_false_iff_ne.2 ha]
                                    have aux : ∀ ls : List (String × TT), (ls.filter fun p => ![tmp].contains p.1).lookup z = ls.lookup z := by
                                      intro ls; induction ls with
                                      | nil => rfl
                                      | cons p ls' ih =>
                                        cases p with | mk pk pv =>
                                          simp only [List.filter_cons, List.lookup_cons]
                                          by_cases hp : pk = tmp
                                          · have hne : (z == tmp) = false := beq_eq_false_iff_ne.2 hzt
                                            rw [hp, hct]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne, ih]
                                          · rw [hcf pk hp]; simp only [Bool.not_false, ↓reduceIte, List.lookup_cons, ih]
                                    exact aux s4.env
                                  rw [hfilt_eq]
                                  have hlu_eq2 : ρ2.lookup z = ρ2_ext.lookup z := by
                                    cases hndz : noDollar z with
                                    | true => exact (heq2 z hndz).symm
                                    | false =>
                                      rw [h2dol_cur z hndz, h2dol z hndz]
                                      simp [ρ1_ext, lookup_setVar, hzt]
                                  rw [hlu_eq2]; exact hρ4 z
                              have hF_s2_4b : s2.fns.size ≤ s4b.fns.size := by
                                rw [hs4b]; simpa [hs3] using hF4
                              have hfd4b : FreshDollar s4b := by
                                have hsub_s2 : ∀ z ∈ s2.env.map (·.1), z ∈ s4b.env.map (·.1) := by
                                  intro z hz
                                  have h1 : (ρ1.lookup z).isSome = true := by rw [envRel_dom_iff hEnv2]; exact env_mem_map_iff_lookup.1 hz
                                  have h2 : (ρ2.lookup z).isSome = true := by rw [hdom2_eq z]; exact h1
                                  rw [envRel_dom_iff hEnv4b] at h2; exact env_mem_map_iff_lookup.2 h2
                                have hlen_s2 : s2.env.length ≤ s4b.env.length := by
                                  have := nodupStr_length_le hnd2 hsub_s2
                                  simpa [List.length_map] using this
                                intro p hp
                                cases hndp : noDollar p.1 with
                                | true => exact .inl hndp
                                | false =>
                                  have h1 : (ρ2.lookup p.1).isSome = true := by
                                    rw [envRel_dom_iff hEnv4b]; exact env_mem_map_iff_lookup.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
                                  rw [h2dol_cur p.1 hndp] at h1
                                  rw [envRel_dom_iff hEnv2] at h1
                                  obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (env_mem_map_iff_lookup.2 h1)
                                  have hd := hfd2 q hq; rw [hqp] at hd
                                  exact dollarKeyOK_mono hF_s2_4b (.inr hlen_s2) hd
                              have kf4b : KF s4 s4b := by rw [hs4b]; exact KF.of_eq rfl rfl rfl
                              have hcb_idx : cbelow s4b.fns.size ([idxTT.tm].getD 0 (u64 0)) = true := by
                                rw [hs4b]; exact hN4.1 (tmp, idxTT) (mem_of_lookup hlu_eq)
                              have hap_res := hout_ap K A1 O1 ρ2 dv kIdx hN4b
                                ((hG4.sub kf4b kf_sk).mono (Nat.zero_le _))
                                (by rw [hs4b]; exact hcb4) hcb_idx hEnv4b (by rw [hs4b]; exact hok4)
                                hrel_v.1 hk64 hidx_ev
                              cases hlu_x2 : ρ2.lookup x with
                              | none => trivial
                              | some vx2 =>
                                rw [hlu_x2] at hap_res
                                cases vx2 with
                                | seq e' xs' =>
                                  by_cases hk2 : kIdx < xs'.length
                                  · simp only [hk2, ↓reduceIte] at hap_res ⊢
                                    obtain ⟨hok_c, hEnv_c⟩ := hap_res
                                    by_cases hty_v : CoreSem.hasTy cx.prog e' dv = true
                                    · simp only [hty_v, ↓reduceIte]
                                      have hT4c : TP Tot s4c := (hG4.sub kf4b kf_sk).q.tp
                                      have hN4c : NC Tot s4c := hnc_ap hT4c hN4b (by rw [hs4b]; exact hcb4) hcb_idx
                                      have hnd4c : NodupEnv s4c := hnd_ap hnd4b
                                      have hfd4c : FreshDollar s4c :=
                                        freshDollar_of_envRel hnd4b hnd4c hfd4b st_ap.kf.fns.size hEnv4b hEnv_c
                                          (fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz])
                                          (dollar_pres_setVar hndx _)
                                      have hsc_m2 : HasScope cx.muts ρ2 := hasScope_of_dom hsc_m1 (fun z hz => by rw [hdom2_eq z]; exact hz)
                                      have hsc_b2 : HasScope brkNames ρ2 := hasScope_of_dom hsc_b1 (fun z hz => by rw [hdom2_eq z]; exact hz)
                                      have hnSem_c : NextSem C Tot sf cx K M s4c.fns.size next RNext :=
                                        fun sx sy ty hny Ax ρx Ox hNx hndx hfdx hFx =>
                                          hnSem sx sy ty hny Ax ρx Ox hNx hndx hfdx
                                            (Nat.le_trans kf03.fns.size (Nat.le_trans hF4 (Nat.le_trans (by have := st_ap.kf.fns.size; rw [hs4b] at this; exact this) hFx)))
                                      exact hsem_sk K M brkNames RNext RRet RBrk hkSem hnSem_c A1
                                        (CoreSem.setVar ρ2 x (.seq e' (xs'.set kIdx dv))) O1 hN4c hnd4c hfd4c
                                        (hG4.sub (kf4b.trans st_ap.kf) (KF.refl s5)) hEnv_c
                                        (hasScope_setVar hsc_m2) (hasScope_setVar hsc_b2) hok_c (m'' + 1) (by omega)
                                    · simp only [hty_v, Bool.false_eq_true, ↓reduceIte]
                                  · simp only [hk2, ↓reduceIte] at hap_res ⊢
                                    exact htr_sk A1 hap_res
                                | _ => trivial
                            have he_res := hsem3' K M brkNames RVal_e RRet RBrk hkSem hkv_eSem A ρ1_ext O
                              hN3 hnd3 hfd3 (hG.sub kf03 (KF.refl s')) hEnv3 hsc_m_ext hsc_b_ext hok3 m'' (by omega)
                            have heq_ext : EnvEq ρ1_ext ρ1 := EnvEq.setVar_dollar hnodol_tmp (.word .w64 kIdx)
                            have hbr_e := (noDollar_envEq_core cx.prog m'').2.2.2.2.2.2.1 ρ1_ext ρ1 e heq_ext hnde
                            have hcur_e := (noDollar_envEq_core cx.prog m'').2.2.2.2.2.2.1 ρ1 ρ1 e (EnvEq.refl _) hnde
                            cases he1 : CoreSem.evalK m'' cx.prog ρ1_ext e with
                            | err =>
                              cases he2 : CoreSem.evalK m'' cx.prog ρ1 e with
                              | err => simp only [Clever.Kernel.CoreSem.err_bind, OutK]
                              | trap => rw [he1, he2] at hbr_e; simp [OutEq] at hbr_e
                              | ok _ => rw [he1, he2] at hbr_e; simp [OutEq] at hbr_e
                            | trap =>
                              cases he2 : CoreSem.evalK m'' cx.prog ρ1 e with
                              | trap => rw [he1] at he_res; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using he_res
                              | err => rw [he1, he2] at hbr_e; simp [OutEq] at hbr_e
                              | ok _ => rw [he1, he2] at hbr_e; simp [OutEq] at hbr_e
                            | ok o1 =>
                              cases he2 : CoreSem.evalK m'' cx.prog ρ1 e with
                              | err => rw [he1, he2] at hbr_e; cases o1 <;> simp [OutEq] at hbr_e
                              | trap => rw [he1, he2] at hbr_e; cases o1 <;> simp [OutEq] at hbr_e
                              | ok o2 =>
                                rw [he1, he2] at hbr_e
                                rw [he1] at he_res
                                rw [he2] at hcur_e
                                cases o1 <;> cases o2 <;> simp only [OutEq] at hbr_e hcur_e <;> try exact hbr_e.elim
                                · rename_i v1 ρ2_ext v2 ρ2
                                  obtain ⟨rfl, heq2, h2dol⟩ := hbr_e
                                  have h2dol_cur : ∀ z, noDollar z = false → ρ2.lookup z = ρ1.lookup z := hcur_e.2.2
                                  have hdom2_eq := (evalK_dom_core cx.prog m'').1 ρ1 e (.val v1 ρ2) he2
                                  have hgoal := he_res ρ2 heq2 h2dol h2dol_cur hdom2_eq
                                  cases hlu_x2 : ρ2.lookup x with
                                  | none => simp [Clever.Kernel.CoreSem.ok_bind, hlu_x2, OutK]
                                  | some vx2 =>
                                    rw [hlu_x2] at hgoal
                                    cases vx2 with
                                    | seq e' xs' =>
                                      by_cases hk2 : kIdx < xs'.length
                                      · simp only [Clever.Kernel.CoreSem.ok_bind, hlu_x2, hk2, ↓reduceIte] at hgoal ⊢
                                        by_cases hty_v : CoreSem.hasTy cx.prog e' v1 = true
                                        · simpa [hty_v, pure] using hgoal
                                        · simp [hty_v, OutK]
                                      · simpa [Clever.Kernel.CoreSem.ok_bind, hlu_x2, hk2, OutK] using hgoal
                                    | _ => simp [Clever.Kernel.CoreSem.ok_bind, hlu_x2, OutK]
                                · rename_i v1 ρ2_ext v2 ρ2
                                  obtain ⟨rfl, heq2, h2dol⟩ := hbr_e
                                  simp only [Clever.Kernel.CoreSem.ok_bind, pure, OutK]
                                  exact hkSem.2.2.1 v1 ρ2_ext ρ2 _ (fun y hy => by
                                    cases hndy : noDollar y with
                                    | true => exact heq2 y hndy
                                    | false =>
                                      have hy_ne : y ≠ tmp := fun h => htmp_not_m (h ▸ hy)
                                      rw [h2dol y hndy, hcur_e.2.2 y hndy]; simp [ρ1_ext, lookup_setVar, hy_ne]) he_res
                                · rename_i ρ2_ext ρ2
                                  obtain ⟨heq2, h2dol⟩ := hbr_e
                                  simp only [Clever.Kernel.CoreSem.ok_bind, pure, OutK]
                                  exact hkSem.2.2.2.1 ρ2_ext ρ2 _ (fun y hy => by
                                    cases hndy : noDollar y with
                                    | true => exact heq2 y hndy
                                    | false =>
                                      have hy_ne : y ≠ tmp := fun h => htmp_not_b (h ▸ hy)
                                      rw [h2dol y hndy, hcur_e.2 y hndy]; simp [ρ1_ext, lookup_setVar, hy_ne]) he_res
                          · simp only [hlt, ↓reduceIte, OutK]
                            have hget : xs[kIdx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
                            rw [hget] at hout_get
                            apply htr3' A
                            rw [hs3]; simp only []; rw [allOk_record hrec hTP1 hcb_cur, hout_get.1, hout_get.2]; simp [okR]
                  | _ => simp [Clever.Kernel.CoreSem.err_bind, OutK]
          | _ => simp [fragKS] at hfst
        | _ => simp [fragKS] at hfst
      | forRange pos x w lo hi body =>
        simp only [fragKS, noDollarS, Bool.and_eq_true] at hfst hndst
        obtain ⟨⟨hflo, hfhi⟩, hfbody⟩ := hfst
        obtain ⟨⟨⟨hndx, hndlo⟩, hndhi⟩, hndbody⟩ := hndst
        obtain ⟨a, s1, hlo, h1⟩ := bind_ok h
        obtain ⟨b, s2, hhi, h2⟩ := bind_ok h1
        rw [invAt_none_of_ctxOK hcx pos] at h2
        cases n with
        | zero => simp only [loopK] at h2; exact absurd h2 tooDeep_ne
        | succ n' =>
        have haS : NextStruct C Tot sf cx (stmtsK (n' + 1) cx k rest next) :=
          fun sx sy ty hsk =>
            let ⟨kf, gs, htr, _⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sx sy ty hkS hnS hsk
            ⟨kf, gs, htr⟩
        obtain ⟨st1, nc1, gs1, out1⟩ := ih0.e cx lo hflo hP s s1 a hlo
        obtain ⟨st2, nc2, gs2, out2⟩ := ih0.e cx hi hfhi hP s1 s2 b hhi
        obtain ⟨kf3, gs3, htr3_eff, htr3_ab, hloop_sem⟩ :=
          loopK_for_ok (ih n' (Nat.le_succ n')) hP hcx hndx hfbody hndbody hkS haS h2
        have st02 : Step s s2 := st1.trans st2
        have gs02 : GS C Tot sf cx.prog s s2 := GS.trans st1 st2 gs1 gs2
        refine ⟨st02.kf.trans kf3, GS.transK st02.kf kf3 gs02 gs3,
          fun A hbad => htr3_eff A (eff_trap_of_step st02 hbad), ?_⟩
        intro K M brkNames RNext RRet RBrk hkSem hnSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
        cases m with
        | zero => simp [CoreSem.execsK, OutK]
        | succ m' =>
          cases m' with
          | zero => simp [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.err_bind, OutK]
          | succ m'' =>
            simp only [CoreSem.execsK, CoreSem.execK]
            have hTP2 : TP Tot s2 := (hG.sub st1.kf kf3).q.tp
            have hTP1 : TP Tot s1 := TP.of_step st2 hTP2
            obtain ⟨hN1, hcb_a⟩ := nc1 hTP1 hN
            obtain ⟨hN2, hcb_b⟩ := nc2 hTP2 hN1
            have hnd1 : NodupEnv s1 := (nodupEnv_frag (cx := cx) ih hP (n' + 1) (Nat.le_succ (n' + 1))).1 lo hflo s s1 a hlo hnd
            have hnd2 : NodupEnv s2 := (nodupEnv_frag (cx := cx) ih hP (n' + 1) (Nat.le_succ (n' + 1))).1 hi hfhi s1 s2 b hhi hnd1
            have hout1 := out1 K A m'' ρ O hN ((hG.sub (KF.refl s) (st2.kf.trans kf3)).mono (by omega)) hρ hok
            cases hlo_ev : CoreSem.eval m'' cx.prog ρ lo with
            | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
            | trap =>
              rw [hlo_ev] at hout1
              simp only [Clever.Kernel.CoreSem.trap_bind, OutK]
              rcases hout1 with hbad | ⟨htr_a, _⟩
              · exact htr3_eff A (eff_trap_of_step st2 hbad)
              · exact htr3_ab A (.inl htr_a)
            | ok r1 =>
              obtain ⟨lv, ρ1⟩ := r1
              rw [hlo_ev] at hout1
              obtain ⟨hok1, hrel1, hEnv1⟩ := hout1
              have hout2 := out2 K A m'' ρ1 O hN1 ((hG.sub st1.kf kf3).mono (by omega)) hEnv1 hok1
              simp only [Clever.Kernel.CoreSem.ok_bind]
              cases hhi_ev : CoreSem.eval m'' cx.prog ρ1 hi with
              | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
              | trap =>
                rw [hhi_ev] at hout2
                simp only [Clever.Kernel.CoreSem.trap_bind, OutK]
                rcases hout2 with hbad | ⟨htr_b, _⟩
                · exact htr3_eff A hbad
                · exact htr3_ab A (.inr htr_b)
              | ok r2 =>
                obtain ⟨hv, ρ2⟩ := r2
                rw [hhi_ev] at hout2
                obtain ⟨hok2, hrel2, hEnv2⟩ := hout2
                simp only [Clever.Kernel.CoreSem.ok_bind]
                cases lv with
                | word wl aVal =>
                  cases hv with
                  | word wh bVal =>
                    by_cases hcond : wl = w ∧ wh = w ∧ (ρ2.lookup x).isNone = true
                    · obtain ⟨rfl, rfl, hx_none⟩ := hcond
                      simp only [true_and, hx_none, ↓reduceIte]
                      have hdom1 := (eval_dom_eq cx.prog m'').1 ρ lo (.word wh aVal) ρ1 hlo_ev
                      have hdom2 := (eval_dom_eq cx.prog m'').1 ρ1 hi (.word wh bVal) ρ2 hhi_ev
                      have hdol1 : ∀ z, noDollar z = false → ρ1.lookup z = ρ.lookup z := by
                        intro z hz; have h1 := (noDollar_envEq_core cx.prog m'').1 ρ ρ lo (EnvEq.refl _) hndlo
                        rw [hlo_ev] at h1; exact h1.2.2 z hz
                      have hdol2 : ∀ z, noDollar z = false → ρ2.lookup z = ρ1.lookup z := by
                        intro z hz; have h1 := (noDollar_envEq_core cx.prog m'').1 ρ1 ρ1 hi (EnvEq.refl _) hndhi
                        rw [hhi_ev] at h1; exact h1.2.2 z hz
                      have hfd1 : FreshDollar s1 :=
                        freshDollar_of_envRel hnd hnd1 hfd st1.kf.fns.size hρ hEnv1
                          (fun z hz => by rw [hdom1 z]; exact hz) hdol1
                      have hfd2 : FreshDollar s2 :=
                        freshDollar_of_envRel hnd1 hnd2 hfd1 st2.kf.fns.size hEnv1 hEnv2
                          (fun z hz => by rw [hdom2 z]; exact hz) hdol2
                      have hsc_m2 : HasScope cx.muts ρ2 := hasScope_of_dom hsc_m (fun z hz => by rw [hdom2 z, hdom1 z]; exact hz)
                      have hsc_b2 : HasScope brkNames ρ2 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom2 z, hdom1 z]; exact hz)
                      let RNext_loop : VEnv → Res → Prop := fun ρ3 res =>
                        HasScope brkNames ρ3 →
                        OutK (fun _ ρ4 y => RNext ρ4 y) RRet RBrk (CoreSem.execsK (m'' + 1) cx.prog ρ3 rest) res
                      have haSem : NextSem C Tot sf cx K M s2.fns.size (stmtsK (n' + 1) cx k rest next) RNext_loop := by
                        intro sx sy ty hsk Ax ρx Ox hNx hndx hfdx hFx hGx hρx hscx hokx hsc_bx
                        obtain ⟨_, _, _, hsem_sk⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sx sy ty hkS hnS hsk
                        have hnSem_x : NextSem C Tot sf cx K M sx.fns.size next RNext :=
                          fun sa sb tb hnb Aa ρa Oa hNa hnda hfda hFa =>
                            hnSem sa sb tb hnb Aa ρa Oa hNa hnda hfda (Nat.le_trans st02.kf.fns.size (Nat.le_trans hFx hFa))
                        exact hsem_sk K M brkNames RNext RRet RBrk hkSem hnSem_x Ax ρx Ox hNx hndx hfdx hGx hρx hscx hsc_bx hokx (m'' + 1) (by omega)
                      have hres := hloop_sem K M brkNames RNext_loop RRet RBrk hkSem haSem A ρ2 O aVal bVal
                        hN2 hnd2 hfd2 (hG.sub st02.kf (KF.refl s')) hEnv2 hsc_m2 hsc_b2 hok2
                        (cb_mono st2.fns.size _ hcb_a) hcb_b hrel1 hrel2 hx_none m'' (by omega)
                      cases hf_ev : CoreSem.evalFor m'' cx.prog ρ2 x wh aVal bVal body with
                      | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                      | trap => rw [hf_ev] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
                      | ok of_ =>
                        rw [hf_ev] at hres
                        have hdom_f := (evalK_dom_core cx.prog m'').2.2.2.1 ρ2 x wh aVal bVal body of_ hf_ev
                        cases of_ with
                        | ret _ _ | brk _ => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hres
                        | val _ ρ3 =>
                          have hsc_b3 : HasScope brkNames ρ3 := hasScope_of_dom hsc_b2 (fun z hz => by rw [hdom_f z]; exact hz)
                          simpa [Clever.Kernel.CoreSem.ok_bind, pure] using hres hsc_b3
                    · simp only [hcond, ↓reduceIte, Clever.Kernel.CoreSem.err_bind, OutK]
                  | _ => simp [Clever.Kernel.CoreSem.err_bind, OutK]
                | _ => simp [Clever.Kernel.CoreSem.err_bind, OutK]
      | «while» pos c meas body =>
        simp only [fragKS, noDollarS, Bool.and_eq_true] at hfst hndst
        obtain ⟨⟨hfc, hfm⟩, hfbody⟩ := hfst
        obtain ⟨⟨hndc, hndm⟩, hndbody⟩ := hndst
        dsimp only at h
        rw [invAt_none_of_ctxOK hcx pos] at h
        cases n with
        | zero => simp only [loopK] at h; exact absurd h tooDeep_ne
        | succ n' =>
        have haS : NextStruct C Tot sf cx (stmtsK (n' + 1) cx k rest next) :=
          fun sx sy ty hsk =>
            let ⟨kf, gs, htr, _⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sx sy ty hkS hnS hsk
            ⟨kf, gs, htr⟩
        obtain ⟨kf, gs, htr, hloop_sem⟩ :=
          loopK_while_ok (fun k hk => ih k (Nat.le_succ_of_le hk)) hP hcx hfc hndc
            (by cases meas with | none => trivial | some m => exact hfm) hndm hfbody hndbody hkS haS h
        refine ⟨kf, gs, htr, ?_⟩
        intro K M brkNames RNext RRet RBrk hkSem hnSem A ρ O hN hnd hfd hG hρ hsc_m hsc_b hok m hm
        cases m with
        | zero => simp [CoreSem.execsK, OutK]
        | succ m' =>
          cases m' with
          | zero => simp [CoreSem.execsK, CoreSem.execK, Clever.Kernel.CoreSem.err_bind, OutK]
          | succ m'' =>
            simp only [CoreSem.execsK, CoreSem.execK]
            let RNext_loop : VEnv → Res → Prop := fun ρ3 res =>
              HasScope brkNames ρ3 →
              OutK (fun _ ρ4 y => RNext ρ4 y) RRet RBrk (CoreSem.execsK (m'' + 1) cx.prog ρ3 rest) res
            have haSem : NextSem C Tot sf cx K M s.fns.size (stmtsK (n' + 1) cx k rest next) RNext_loop := by
              intro sx sy ty hsk Ax ρx Ox hNx hndx hfdx hFx hGx hρx hscx hokx hsc_bx
              obtain ⟨_, _, _, hsem_sk⟩ := ih0.sk cx rest hP hcx hfrest hndrest k next sx sy ty hkS hnS hsk
              have hnSem_x : NextSem C Tot sf cx K M sx.fns.size next RNext :=
                fun sa sb tb hnb Aa ρa Oa hNa hnda hfda hFa =>
                  hnSem sa sb tb hnb Aa ρa Oa hNa hnda hfda (Nat.le_trans hFx hFa)
              exact hsem_sk K M brkNames RNext RRet RBrk hkSem hnSem_x Ax ρx Ox hNx hndx hfdx hGx hρx hscx hsc_bx hokx (m'' + 1) (by omega)
            have hres := hloop_sem K M brkNames RNext_loop RRet RBrk hkSem haSem A ρ O
              hN hnd hfd hG hρ hsc_m hsc_b hok m'' (by omega)
            cases hw_ev : CoreSem.evalWhile m'' cx.prog ρ c meas true 0 body with
            | err => simp [Clever.Kernel.CoreSem.err_bind, OutK]
            | trap => rw [hw_ev] at hres; simpa [Clever.Kernel.CoreSem.trap_bind, OutK] using hres
            | ok ow =>
              rw [hw_ev] at hres
              have hdom_w := (evalK_dom_core cx.prog m'').2.2.2.2 ρ c meas true 0 body ow hw_ev
              cases ow with
              | ret _ _ | brk _ => simpa [Clever.Kernel.CoreSem.ok_bind, pure, OutK] using hres
              | val _ ρ1 =>
                have hsc_b1 : HasScope brkNames ρ1 := hasScope_of_dom hsc_b (fun z hz => by rw [hdom_w z]; exact hz)
                simpa [Clever.Kernel.CoreSem.ok_bind, pure] using hres hsc_b1
      | letTuple pos_lt names_lt init_lt =>
        -- `letTuple` has `stmtK? = false` when `fragKS` holds (`fragE G init_lt = true`), contradicting `hnfast`!
        simp only [fragKS] at hfst
        have hk_f : stmtK? cx.prog (.letTuple pos_lt names_lt init_lt) = false := by
          simp only [stmtK?, frag_k G cx.prog _ hfst]
        exfalso; apply hnfast; simp [hk_f]
      | forChunks _ _ _ _ _ => simp [fragKS] at hfst

end Clever.Kernel.Rec.FromCoreSound
