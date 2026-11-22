import Clever.Kernel.Rec.FromCoreSound.CPS

/-!
# Soundness of CPS translation (`callK`, `branchesK`, `loopK`, `exprK`, `stmtsK`)

Builds on the foundation in `CPS.lean` to prove:
1. `mkJoin` invariant & evaluation helpers (`nc_of_mkJoin`, `nodup_of_mkJoin`, `freshDollar_of_mkJoin`,
   `envRel_of_mkJoin`, `ev_localsTuple`, `ev_mkJoin_call`).
2. `&mut` place evaluation, argument evaluation, write-back, `callK_ok`, and `branchesK_ok`.
3. `loopK_ok` (runtime-bound `for` loops and `while` loops with/without `decreases` measures,
   with/without early `return` / `break`).
4. `pek_exprK` (`PEK1`) and `psk_stmtsK` (`PSK1`) for the full CPS fragment (`fragKE`/`fragKSs`).
-/

namespace Clever.Kernel.Rec.FromCoreSound

open Clever.Core
open Clever.Kernel.Rec
open Clever.Kernel.Rec.FromCore
open Clever.Kernel.Rec.CoreSem (DV VEnv Out)
open Clever.Kernel.CoreSem (R)

variable {C : Nat → Val → Res} [NoMore C] {Tot : Nat → Bool} {sf : St} {G : String → Bool}

/-! ## Section 1: `mkJoin` invariant & evaluation helpers -/

theorem proj_cb_var0 (N n j : Nat) : cbelow N (proj n j (.var 0)) = true :=
  proj_cb N n j (.var 0) rfl

theorem env'_map_fst (locals : List (String × TT)) (n : Nat) :
    (locals.zipIdx.map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT))).map (·.1) =
      locals.map (·.1) := by
  suffices ∀ k (l : List (String × TT)),
      ((l.zipIdx k).map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT))).map (·.1) = l.map (·.1) from
    this 0 locals
  intro k l
  induction l generalizing k with
  | nil => rfl
  | cons p ps ih => simp [List.zipIdx_cons, ih]

theorem env'_length (locals : List (String × TT)) (n : Nat) :
    (locals.zipIdx.map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT))).length = locals.length := by
  simp [List.length_zipIdx]

theorem env'_lookup_getElem (locals : List (String × TT)) (n : Nat) (hnd : nodupStr (locals.map (·.1)) = true) :
    ∀ k (j : Nat) (hj : j < locals.length),
      ((locals.zipIdx k).map fun ((x, v), idx) => (x, (⟨proj n idx (.var 0), v.ty⟩ : TT))).lookup
        locals[j].1 = some ⟨proj n (k + j) (.var 0), locals[j].2.ty⟩ := by
  induction locals with
  | nil => intro k j hj; simp at hj
  | cons p ps ih =>
    rcases p with ⟨x, v⟩
    simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    intro k j hj
    cases j with
    | zero => simp [List.zipIdx_cons, List.lookup]
    | succ j' =>
      have hj' : j' < ps.length := by simp at hj; omega
      simp only [List.zipIdx_cons, List.map_cons, List.lookup, List.getElem_cons_succ]
      have hne : ((ps[j']'hj').1 == x) = false := by
        cases hbe : ((ps[j']'hj').1 == x)
        · rfl
        · have heq : (ps[j']'hj').1 = x := by simpa using hbe
          have hmem : x ∈ ps.map (·.1) := by
            rw [← heq]; exact List.mem_map.2 ⟨ps[j']'hj', List.getElem_mem hj', rfl⟩
          have hc := List.contains_iff_mem.2 hmem
          rw [hc] at hnd; cases hnd.1
      simp only [hne]
      have := ih hnd.2 (k + 1) j' hj'
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this

theorem env'_lookup_none (locals : List (String × TT)) (n : Nat) (x : String)
    (hnot : x ∉ locals.map (·.1)) :
    (locals.zipIdx.map fun ((y, v), idx) => (y, (⟨proj n idx (.var 0), v.ty⟩ : TT))).lookup x = none := by
  suffices ∀ k, ((locals.zipIdx k).map fun ((y, v), idx) => (y, (⟨proj n idx (.var 0), v.ty⟩ : TT))).lookup x = none from
    this 0
  intro k
  induction locals generalizing k with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨y, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.zipIdx_cons, List.map_cons, List.lookup]
    have hne : (x == y) = false := by simpa using hnot.1
    rw [hne]; exact ih hnot.2 (k + 1)

theorem nc_of_mkJoin {s : St} {nm : String} {argT retT : RTy} {locals : List (String × TT)} {n : Nat}
    (hN : NC Tot s) :
    NC Tot { s with
      fns := s.fns.push (nm, { arg := argT, ret := retT, body := .trap retT }),
      env := locals.zipIdx.map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT)),
      eff := #[] } := by
  refine ⟨?_, by simp, by simp, fun e he => Nat.lt_trans (hN.2.2.2 e he) (by simp)⟩
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  exact proj_cb_var0 _ n q.2

theorem nodup_of_mkJoin {s : St} {nm : String} {argT retT : RTy} {locals : List (String × TT)} {n : Nat}
    (hnd : nodupStr (locals.map (·.1)) = true) :
    NodupEnv { s with
      fns := s.fns.push (nm, { arg := argT, ret := retT, body := .trap retT }),
      env := locals.zipIdx.map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT)),
      eff := #[] } := by
  simp only [NodupEnv, env'_map_fst]; exact hnd

theorem freshDollar_of_mkJoin {s : St} {nm : String} {argT retT : RTy} {n : Nat}
    (hfd : FreshDollar s) :
    FreshDollar { s with
      fns := s.fns.push (nm, { arg := argT, ret := retT, body := .trap retT }),
      env := s.env.zipIdx.map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT)),
      eff := #[] } := by
  intro p hp
  simp only [Array.size_push, env'_length]
  obtain ⟨⟨⟨x, v⟩, j⟩, hmem, rfl⟩ := List.mem_map.1 hp
  have hmem0 : (x, v) ∈ s.env := by
    have := List.mem_zipIdx hmem
    have hlt : j < s.env.length := by omega
    have hget : (x, v) = s.env[j] := by simpa using this.2.2
    rw [hget]; exact List.getElem_mem hlt
  exact dollarKeyOK_mono (Nat.le_succ _) (.inl (Nat.lt_succ_self _)) (hfd (x, v) hmem0)

theorem envRel_of_mkJoin {K : List CTy} {ρ : VEnv} {locals : List (String × TT)} {dvs : List DV}
    {extraVs : List Val} (hnd : nodupStr (locals.map (·.1)) = true)
    (hTys : Forall2 (fun p dv => TyOK K p.2.ty dv) locals dvs)
    (hLook : Forall2 (fun p dv => ρ.lookup p.1 = some dv) locals dvs)
    (hDom : ∀ x, (ρ.lookup x).isSome = true → x ∈ locals.map (·.1)) :
    let n := locals.length + extraVs.length
    let env' := locals.zipIdx.map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT))
    EnvRel C K (fun _ => tupV (encs K dvs ++ extraVs)) ρ env' := by
  intro n env' x
  have hlen : dvs.length = locals.length := by
    clear hLook hDom hnd
    induction locals generalizing dvs with
    | nil => cases dvs with | nil => rfl | cons _ _ => exact hTys.elim
    | cons _ ps ih => cases dvs with | nil => exact hTys.elim | cons _ ds => simp [ih hTys.2]
  have htot : (encs K dvs ++ extraVs).length = n := by simp [n, encs_length, hlen]
  by_cases hmem : x ∈ locals.map (·.1)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hp
    have hlu' : env'.lookup p.1 = some ⟨proj n j (.var 0), p.2.ty⟩ := by
      have := env'_lookup_getElem locals n hnd 0 j hj
      simpa [env', hget] using this
    rw [hlu']
    have hj_d : j < dvs.length := by omega
    have hget_look : ρ.lookup p.1 = some (dvs[j]'hj_d) ∧ TyOK K p.2.ty (dvs[j]'hj_d) := by
      clear hmem hp hlu' hnd hDom htot n env'
      induction locals generalizing dvs j with
      | nil => simp at hj
      | cons q qs ih =>
        cases dvs with
        | nil => exact hTys.elim
        | cons d ds =>
          cases j with
          | zero => simp only [List.getElem_cons_zero] at hget ⊢; subst hget; exact ⟨hLook.1, hTys.1⟩
          | succ j' =>
            simp only [List.getElem_cons_succ] at hget ⊢
            exact ih hTys.2 hLook.2 (by simp at hlen; omega) j' (by simp at hj; omega) hget (by simp at hj_d; omega)
    rw [hget_look.1]
    refine ⟨?_, hget_look.2⟩
    have hj_lt : j < (encs K dvs ++ extraVs).length := by omega
    have hev := ev_proj (C := C) (A := fun _ => tupV (encs K dvs ++ extraVs))
      (encs K dvs ++ extraVs) j (.var 0) hj_lt rfl
    rw [htot] at hev
    rw [hev]
    have hgetE : (encs K dvs ++ extraVs)[j]'hj_lt = enc K (dvs[j]'hj_d) := by
      rw [List.getElem_append_left (by rw [encs_length]; omega)]
      have h1 : (encs K dvs)[j]'(by rw [encs_length]; exact hj_d) = enc K (dvs[j]'hj_d) := by
        have := encs_getElem? K dvs j
        rw [List.getElem?_eq_getElem (by rw [encs_length]; exact hj_d), List.getElem?_eq_getElem hj_d] at this
        exact Option.some.inj this
      exact h1
    rw [hgetE]
  · rw [env'_lookup_none locals n x hmem]
    cases hρx : ρ.lookup x with
    | none => trivial
    | some _ => exact absurd (hDom x (by simp [hρx])) hmem

theorem forall2_locals_of_envRel {K : List CTy} {A : Env} {ρ : VEnv} {locals : List (String × TT)}
    (hnd : nodupStr (locals.map (·.1)) = true) (hρ : EnvRel C K A ρ locals) :
    ∃ dvs : List DV,
      Forall2 (fun p dv => Rel C K A dv p.2) locals dvs ∧
      Forall2 (fun p dv => ρ.lookup p.1 = some dv) locals dvs := by
  induction locals with
  | nil => exact ⟨[], trivial, trivial⟩
  | cons p ps ih =>
    rcases p with ⟨x, v⟩
    simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    have hx := hρ x
    simp only [List.lookup, beq_self_eq_true] at hx
    cases hρx : ρ.lookup x with
    | none => rw [hρx] at hx; exact hx.elim
    | some dv =>
      rw [hρx] at hx
      have hps : ∀ y ∈ ps, ∃ dv', ρ.lookup y.1 = some dv' ∧ Rel C K A dv' y.2 := by
        intro y hy
        have hyn : y.1 ≠ x := by
          intro heq
          have hm : x ∈ ps.map (·.1) := List.mem_map.2 ⟨y, hy, heq⟩
          have hc := List.contains_iff_mem.2 hm
          rw [hc] at hnd; cases hnd.1
        have hrel := hρ y.1
        have hbe : (y.1 == x) = false := by simpa using hyn
        simp only [List.lookup, hbe] at hrel
        have hly : ∀ (qs : List (String × TT)), nodupStr (qs.map (·.1)) = true → y ∈ qs → qs.lookup y.1 = some y.2 := by
          intro qs
          induction qs with
          | nil => intro _ hm; cases hm
          | cons q qs ihq =>
            intro hndq hm
            simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at hndq
            rcases List.mem_cons.1 hm with rfl | hm
            · simp [List.lookup]
            · have hne : (y.1 == q.1) = false := by
                cases hbe2 : (y.1 == q.1)
                · rfl
                · have heq : y.1 = q.1 := by simpa using hbe2
                  have hm' := List.mem_map.2 ⟨y, hm, heq⟩
                  rw [List.contains_iff_mem.2 hm'] at hndq; cases hndq.1
              simp only [List.lookup, hne]; exact ihq hndq.2 hm
        rw [hly ps hnd.2 hy] at hrel
        cases hρy : ρ.lookup y.1 with
        | none => rw [hρy] at hrel; exact hrel.elim
        | some dvy => rw [hρy] at hrel; exact ⟨dvy, rfl, hrel⟩
      have hrec : ∀ (qs : List (String × TT)),
          (∀ y ∈ qs, ∃ dv', ρ.lookup y.1 = some dv' ∧ Rel C K A dv' y.2) →
          ∃ dvs, Forall2 (fun p dv => Rel C K A dv p.2) qs dvs ∧
            Forall2 (fun p dv => ρ.lookup p.1 = some dv) qs dvs := by
        intro qs
        induction qs with
        | nil => intro _; exact ⟨[], trivial, trivial⟩
        | cons q qs' ihq =>
          intro hall
          obtain ⟨dq, hq1, hq2⟩ := hall q List.mem_cons_self
          obtain ⟨ds, hds1, hds2⟩ := ihq (fun y hy => hall y (List.mem_cons_of_mem _ hy))
          exact ⟨dq :: ds, ⟨hq2, hds1⟩, ⟨hq1, hds2⟩⟩
      obtain ⟨dvs, hd1, hd2⟩ := hrec ps hps
      exact ⟨dv :: dvs, ⟨hx, hd1⟩, ⟨hρx, hd2⟩⟩

omit [NoMore C] in
theorem ev_tupleTm_ok {A : Env} : ∀ {ts : List Tm} {vs : List Val},
    Forall2 (fun t v => ev C A t = .ok v) ts vs → ev C A (tupleTm ts) = .ok (tupV vs)
  | [], [], _ => rfl
  | [t], [v], ⟨h, _⟩ => h
  | t1 :: t2 :: ts, v1 :: v2 :: vs, ⟨h1, h2, hrest⟩ => by
    have ih := ev_tupleTm_ok (ts := t2 :: ts) (vs := v2 :: vs) ⟨h2, hrest⟩
    simp only [tupleTm, tupV, ev, denWith] at h1 ih ⊢
    rw [h1, ih]; rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h => h.2.elim

theorem forall2_map_left {α β γ} {f : α → β} {r : β → γ → Prop} :
    ∀ {xs : List α} {ys : List γ}, Forall2 (fun x y => r (f x) y) xs ys → Forall2 r (xs.map f) ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, forall2_map_left h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

omit [NoMore C] in
theorem forall2_encs {K : List CTy} {A : Env} :
    ∀ {ts : List TT} {dvs : List DV},
      Forall2 (fun t dv => Rel C K A dv t) ts dvs →
      Forall2 (fun tm v => ev C A tm = .ok v) (ts.map (·.tm)) (encs K dvs)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.1, forall2_encs h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem lookup_zip_eq {locals : List (String × TT)} (hnd : nodupStr (locals.map (·.1)) = true) :
    Forall2 (fun x v => locals.lookup x = some v) (locals.map (·.1)) (locals.map (·.2)) := by
  induction locals with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨x, v⟩
    simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    refine ⟨by simp [List.lookup], ?_⟩
    have hrec := ih hnd.2
    have hnot : x ∉ ps.map (·.1) := fun hm => by rw [List.contains_iff_mem.2 hm] at hnd; cases hnd.1
    have hsub : ∀ {ns : List String} {vs : List TT},
        (∀ y ∈ ns, y ≠ x) →
        Forall2 (fun y w => ps.lookup y = some w) ns vs →
        Forall2 (fun y w => ((x, v) :: ps).lookup y = some w) ns vs := by
      intro ns
      induction ns with
      | nil => intro vs _ h; cases vs <;> exact h
      | cons y ns' ihns =>
        intro vs hne' h
        cases vs with
        | nil => exact h.elim
        | cons w ws =>
          have hbe : (y == x) = false := by
            cases hb : (y == x)
            · rfl
            · exact absurd (by simpa using hb) (hne' y List.mem_cons_self)
          exact ⟨by simp [List.lookup, hbe, h.1], ihns (fun z hz => hne' z (List.mem_cons_of_mem _ hz)) h.2⟩
    exact hsub (fun z hz heq => hnot (heq ▸ hz)) hrec

theorem forall2_unique {α β} {f : α → Option β} :
    ∀ {xs : List α} {ys1 ys2 : List β},
      Forall2 (fun x y => f x = some y) xs ys1 →
      Forall2 (fun x y => f x = some y) xs ys2 → ys1 = ys2
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨h1, r1⟩, ⟨h2, r2⟩ => by
    dsimp only at h1 h2; rw [h1] at h2; cases h2; exact congrArg (_ :: ·) (forall2_unique r1 r2)
  | [], _ :: _, _, h, _ | [], _, _ :: _, _, h | _ :: _, [], _, h, _ | _ :: _, _, [], _, h => h.elim

theorem extras_rel_get {K : List CTy} {A : Env} {extraTys : List RTy} {extraVals : List Val}
    {localsLen : Nat} {dvsLen : Nat} {dvsVals : List Val}
    (hdlen : dvsVals.length = localsLen) (helen : extraVals.length = extraTys.length)
    (hA : A = fun _ => tupV (dvsVals ++ extraVals)) :
    let n := localsLen + extraTys.length
    let extras := extraTys.zipIdx.map fun (T, j) => (⟨proj n (localsLen + j) (.var 0), T⟩ : TT)
    ∀ (j : Nat) (hj : j < extraTys.length),
      ev C A (extras[j]'(by simp [extras, List.length_zipIdx, hj])).tm = .ok (extraVals[j]'(by omega)) := by
  intro n extras j hj
  have hlen : (dvsVals ++ extraVals).length = n := by simp [n, hdlen, helen]
  have hget : (extras[j]'(by simp [extras, List.length_zipIdx, hj])).tm = proj n (localsLen + j) (.var 0) := by
    simp [extras, List.getElem_zipIdx]
  rw [hget, hA]
  have hlt : localsLen + j < (dvsVals ++ extraVals).length := by omega
  have hev := ev_proj (C := C) (A := fun _ => tupV (dvsVals ++ extraVals))
    (dvsVals ++ extraVals) (localsLen + j) (.var 0) hlt rfl
  rw [hlen] at hev
  rw [hev, List.getElem_append_right (by omega)]
  simp [hdlen]

/-! ## Section 2: `&mut` places, `callRaw`, `assignPlacePath`, `callK_ok`, `branchesK_ok` -/

theorem hasScope_restore {dom : List String} {ρ0 ρ1 : VEnv}
    (h0 : HasScope dom ρ0) (_h1 : HasScope dom ρ1) : HasScope dom (CoreSem.restore ρ0 ρ1) := by
  intro x hx
  rw [lookup_restore]
  have h0x := h0 x hx
  cases hl0 : ρ0.lookup x with
  | none => rw [hl0] at h0x; cases h0x
  | some _ => simp

theorem hasScope_of_dom {dom : List String} {ρ0 ρ1 : VEnv}
    (h0 : HasScope dom ρ0) (hdom : ∀ x, (ρ0.lookup x).isSome = true → (ρ1.lookup x).isSome = true) :
    HasScope dom ρ1 := fun x hx => hdom x (h0 x hx)

theorem hasScope_filter_neq {dom : List String} {ρ : VEnv} {tmp : String}
    (h : HasScope dom ρ) (hnot : tmp ∉ dom) : HasScope dom (ρ.filter (·.1 != tmp)) := by
  intro x hx
  rw [lookup_filter]
  have hne : x ≠ tmp := fun he => hnot (he ▸ hx)
  simp [hne, h x hx]

theorem hasScope_setVar {dom : List String} {ρ : VEnv} {x : String} {v : DV}
    (h : HasScope dom ρ) : HasScope dom (CoreSem.setVar ρ x v) := by
  intro y hy
  rw [lookup_setVar]
  by_cases hyx : y = x <;> simp [hyx, h y hy]

theorem nc_restoreScope {s : St} {names : List String} (hN : NC Tot s) :
    NC Tot { s with env := s.env.filter fun (n, _) => names.contains n } :=
  ⟨fun p hp => hN.1 p (List.mem_filter.1 hp).1, hN.2.1, hN.2.2.1, hN.2.2.2⟩

theorem nc_filter_env {s : St} {P : String × TT → Bool} (hN : NC Tot s) :
    NC Tot { s with env := s.env.filter P } :=
  ⟨fun p hp => hN.1 p (List.mem_filter.1 hp).1, hN.2.1, hN.2.2.1, hN.2.2.2⟩

/-- Soundness of `evalMutPlace` on an indexed variable place `x[i]`. -/
theorem evalMutPlace_index_ok {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k)
    {cx : Ctx} (hP : FragG cx.prog G) {t : CTy} {pos : Pos} {tyx : CTy} {x : String} {mx : BorrowMode}
    {i : Expr} {chk : Bool} {idxs : List Tm}
    (hi : fragE G i = true) {s s' : St} {v : TT} {pp : PlacePath} {idxs' : List Tm}
    (h : evalMutPlace (n + 1) cx (.index t pos (.var tyx x mx) i chk) idxs s = .ok ((v, pp, idxs'), s')) :
    Step s s' ∧ (NodupEnv s → NodupEnv s') ∧
    (TP Tot s' → NC Tot s → NC Tot s' ∧ cbelow s'.fns.size v.tm = true ∧
      ∃ ii, idxs' = idxs ++ [ii] ∧ cbelow s'.fns.size ii = true) ∧
    GS C Tot sf cx.prog s s' ∧
    pp = .index (.var x) idxs.length ∧
    ∃ ii, idxs' = idxs ++ [ii] ∧
      (∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
        allOk C A s.eff.toList = true →
        match ρ.lookup x with
        | some (.seq ety xs) =>
          match CoreSem.eval m cx.prog ρ i with
          | .err => True
          | .trap => allOk C A s'.eff.toList = false ∨ (ev C A v.tm = .trap ∧ mayFail0 Tot v.tm = true)
          | .ok (iv, ρ1) =>
            allOk C A s'.eff.toList = true ∧ EnvRel C K A ρ1 s'.env ∧
            match CoreSem.idxToNat iv with
            | .err => True
            | .trap => ev C A v.tm = .trap ∧ mayFail0 Tot v.tm = true
            | .ok k =>
              ev C A ii = .ok (.bv 64 (BitVec.ofNat 64 k)) ∧ k < 2 ^ 64 ∧
              match xs[k]? with
              | none => ev C A v.tm = .trap ∧ mayFail0 Tot v.tm = true
              | some xval => ev C A v.tm = .ok (enc K xval) ∧ (CoreSem.hasTy cx.prog ety xval = true → Rel C K A xval v)
        | _ => True) := by
  simp only [evalMutPlace] at h
  obtain ⟨r0, s0, h0, h1⟩ := bind_ok h
  cases n with
  | zero => simp only [evalMutPlace] at h0; exact absurd h0 tooDeep_ne
  | succ n' =>
    simp only [evalMutPlace] at h0
    obtain ⟨b, s0a, hlu, hp0⟩ := bind_ok h0
    obtain ⟨hr0, hs0⟩ := pure_ok hp0; rw [hr0, hs0] at h1
    obtain ⟨hs0a, hlu⟩ := lookupVar_ok hlu; rw [hs0a] at h1
    obtain ⟨iv, s1, hi_ok, h2⟩ := bind_ok h1
    obtain ⟨de, s2, hle, h3⟩ := bind_ok h2
    obtain ⟨d, E⟩ := de
    obtain ⟨hs2, hbty, e_dat, hdat⟩ := listElem_ok hle; rw [hs2] at h3
    obtain ⟨ii, s3, hidx, h4⟩ := bind_ok h3
    obtain ⟨hs3, hidx_cb, hidx_trap, hidx_val⟩ := idx64_ok (C := C) (Tot := Tot) hidx; rw [hs3] at h4
    obtain ⟨gf, s4, hgf, h5⟩ := bind_ok h4
    obtain ⟨hp, hs'⟩ := pure_ok h5; rw [hs']
    obtain ⟨rfl, hp2⟩ := Prod.mk.inj hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp2
    obtain ⟨st1, nc1, gs1, out1⟩ := (ih (n' + 1) (Nat.le_refl _)).e cx i hi hP s s1 iv hi_ok
    have hnd1 : NodupEnv s → NodupEnv s1 :=
      (nodupEnv_frag ih hP (n' + 1) (by omega)).1 i hi s s1 iv hi_ok
    obtain ⟨hfo, hgf_mem, hgf_lt⟩ := helperFn_spec hgf
    have st4 : Step s1 s4 := hfo.step
    refine ⟨st1.trans st4, fun hn => by simp only [NodupEnv, hfo.1]; exact hnd1 hn,
      fun hT hN => ?_, GS.trans st1 st4 gs1 hfo.gs, rfl, ii, rfl,
      fun K A m ρ O hN hG hρ hok => ?_⟩
    · obtain ⟨n1, hiv_cb⟩ := nc1 (TP.of_step st4 hT) hN
      have n4 : NC Tot s4 := hfo.nc n1
      have hcb_b : cbelow s4.fns.size b.tm = true :=
        cb_mono (st1.trans st4).fns.size _ (hN.1 (x, b) (mem_of_lookup hlu))
      have hcb_ii : cbelow s4.fns.size ii = true :=
        hidx_cb s4.fns.size (cb_mono st4.fns.size _ hiv_cb)
      have hcb_v : cbelow s4.fns.size (.call gf (pairTm b.tm ii)) = true := by
        simp only [cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hgf_lt n1, hcb_b, hcb_ii⟩
      exact ⟨n4, hcb_v, ii, rfl, hcb_ii⟩
    · cases hρx : ρ.lookup x with
      | none => trivial
      | some vx =>
        cases vx with
        | seq ety xs =>
          have hrel_b : Rel C K A (.seq ety xs) b := by
            have hx := hρ x; rw [hρx, hlu] at hx; exact hx
          have hrb : ev C A b.tm = .ok (listLit (dIdx K (.buf ety)) (encs K xs)) := hrel_b.1
          obtain ⟨hd_eq, hE_ty⟩ := listElem_tyok (by simpa [hs2] using hle) hrel_b.2
            (KPre.of_step st4 hG.q.kpre) (hG.q.ext.of_fp st4.dext st4.fns) hG.dok
          have hgf_sf : (s!"$get{d}", gf) ∈ sf.helpers := helper_in_sf hgf_mem hG.q.ext
          obtain ⟨fn_g, E_g, hfn_g, -⟩ := (hG.hok _ _ hgf_sf).2.1 d rfl
          obtain ⟨n1, -⟩ := nc1 (TP.of_step st4 hG.q.tp) hN
          have hgf_tot : Tot gf = false :=
            helper_tot_false (totalHelper_get d) hfn_g (hgf_lt n1) hG.q.tp hG.q.ext
          have hmf_v : mayFail0 Tot (.call gf (pairTm b.tm ii)) = true := by
            simp [mayFail0, mayFailT, hgf_tot]
          have o1 := out1 K A m ρ O hN (hG.l st4) hρ hok
          cases hei : CoreSem.eval m cx.prog ρ i with
          | err => trivial
          | trap =>
            rw [hei] at o1
            rcases o1 with o1 | ⟨htr, hmf⟩
            · exact .inl (by rw [hfo.2.1]; exact o1)
            · obtain ⟨hii_tr, -⟩ := hidx_trap A ⟨htr, hmf⟩
              refine .inr ⟨ev_call_trap ?_, hmf_v⟩
              simp only [ev, denWith, pairTm] at hrb hii_tr ⊢; rw [hrb, hii_tr]; rfl
          | ok res =>
            obtain ⟨iv_d, ρ1⟩ := res
            rw [hei] at o1
            obtain ⟨hok1, hrel1, henv1⟩ := o1
            refine ⟨by rw [hfo.2.1]; exact hok1, by rw [hfo.1]; exact henv1, ?_⟩
            have hidx_e := hidx_val K A iv_d hrel1
            cases hk : CoreSem.idxToNat iv_d with
            | err => trivial
            | trap =>
              rw [hk] at hidx_e
              refine ⟨ev_call_trap ?_, hmf_v⟩
              have htr := hidx_e.1
              simp only [ev, denWith, pairTm] at hrb htr ⊢; rw [hrb, htr]; rfl
            | ok k =>
              rw [hk] at hidx_e
              obtain ⟨hii_ok, hk64⟩ := hidx_e
              refine ⟨hii_ok, hk64, ?_⟩
              have hget := getFn_eval (C := C) (sf := sf) (d := d) (i := gf) hG.hok hgf_sf (encs K xs) k hk64
              have hev_v : ev C A (.call gf (pairTm b.tm ii)) =
                  match xs[k]? with | some xval => .ok (enc K xval) | none => .trap := by
                simp only [ev, denWith, pairTm] at hrb hii_ok ⊢
                rw [hrb, hii_ok]
                simp only [Res.bind, Op2.eval, Res.ofOption, ← hd_eq]
                rw [hget, encs_getElem?]
                cases xs[k]? <;> rfl
              cases hxk : xs[k]? with
              | none =>
                rw [hxk] at hev_v
                exact ⟨hev_v, hmf_v⟩
              | some xval =>
                rw [hxk] at hev_v
                exact ⟨hev_v, fun htyx => ⟨hev_v, hE_ty xval htyx⟩⟩
        | _ => trivial

/-- Relation between a translated `&mut` place path `(pp, plTy)`, pre-evaluated index terms `idxs`,
and a Core `MutSlot`. -/
def SlotRel (C : Nat → Val → Res) (A : Env) (idxs : List Tm) (m : PlacePath × CTy) (slot : CoreSem.MutSlot) : Prop :=
  (∃ x, m.1 = .var x ∧ slot = .var m.2 x ∧ noDollar x = true) ∨
  (∃ x slotIdx k, m.1 = .index (.var x) slotIdx ∧ slot = .index x k ∧ noDollar x = true ∧
    k < 2 ^ 64 ∧ slotIdx < idxs.length ∧ ev C A (idxs.getD slotIdx (u64 0)) = .ok (.bv 64 (BitVec.ofNat 64 k)))

theorem slotRel_append {A : Env} {idxs extra : List Tm} {m : PlacePath × CTy} {slot : CoreSem.MutSlot}
    (h : SlotRel C A idxs m slot) : SlotRel C A (idxs ++ extra) m slot := by
  rcases h with ⟨x, h1, h2, h3⟩ | ⟨x, sidx, k, h1, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨x, h1, h2, h3⟩
  · refine .inr ⟨x, sidx, k, h1, h2, h3, h4, by simp; omega, ?_⟩
    have hget : (idxs ++ extra).getD sidx (u64 0) = idxs.getD sidx (u64 0) := by
      simp [List.getD, List.getElem?_append_left h5]
    rw [hget]; exact h6

theorem forall2_slotRel_append {A : Env} {idxs extra : List Tm}
    {muts : List (PlacePath × CTy)} {ms : List CoreSem.MutSlot}
    (h : Forall2 (SlotRel C A idxs) muts ms) : Forall2 (SlotRel C A (idxs ++ extra)) muts ms := by
  induction muts generalizing ms with
  | nil => cases ms with | nil => trivial | cons _ _ => exact h.elim
  | cons m muts ih =>
    cases ms with
    | nil => exact h.elim
    | cons sl ms => exact ⟨slotRel_append h.1, ih h.2⟩

/-- Soundness of the argument loop in `callRaw` over `fragKArgs` (supporting `&mut` variable and
indexed variable places). -/
theorem argsMut_ok {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx} (hP : FragG cx.prog G) :
    ∀ (args : List CallArg), fragKArgs G args = true → noDollarArgs args = true →
    ∀ (acc : List TT × List (PlacePath × CTy) × List Tm) (s s' : St) r,
    forIn args acc (argStep n cx) s = .ok (r, s') →
    ∃ vals muts newIdxs,
      r = (acc.1 ++ vals, acc.2.1 ++ muts, acc.2.2 ++ newIdxs) ∧
      Step s s' ∧ (NodupEnv s → NodupEnv s') ∧
      (TP Tot s' → NC Tot s → NC Tot s' ∧
        (∀ v ∈ vals, cbelow s'.fns.size v.tm = true) ∧
        (∀ idx ∈ newIdxs, cbelow s'.fns.size idx = true)) ∧
      GS C Tot sf cx.prog s s' ∧
      (∀ m ∈ muts, (∃ x, m.1 = .var x ∧ noDollar x = true) ∨
        (∃ x slotIdx, m.1 = .index (.var x) slotIdx ∧ noDollar x = true ∧ slotIdx < (acc.2.2 ++ newIdxs).length)) ∧
      ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
        allOk C A s.eff.toList = true →
        match CoreSem.evalArgsMut m cx.prog ρ args with
        | .ok (dvs, ms, ρ') =>
          allOk C A s'.eff.toList = true ∧ Forall2 (Rel C K A) dvs vals ∧
          Forall2 (SlotRel C A (acc.2.2 ++ newIdxs)) muts ms ∧
          (∀ idx ∈ newIdxs, ∃ k < 2 ^ 64, ev C A idx = .ok (.bv 64 (BitVec.ofNat 64 k))) ∧
          EnvRel C K A ρ' s'.env
        | .trap => allOk C A s'.eff.toList = false ∨ ∃ v ∈ vals, ev C A v.tm = .trap ∧ mayFail0 Tot v.tm = true
        | .err => True := by
  intro args
  induction args with
  | nil =>
    intro _ _ acc s s' r h
    simp only [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨[], [], [], by simp, Step.refl _, id, fun _ hn => ⟨hn, by simp, by simp⟩, GS.refl _,
      by simp, fun K A m ρ O _ _ hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m => exact ⟨hok, trivial, trivial, by simp, hρ⟩
  | cons a as iha =>
    intro hf hndol acc s s' r h
    simp only [fragKArgs, Bool.and_eq_true] at hf
    simp only [noDollarArgs, Bool.and_eq_true] at hndol
    rw [List.forIn_cons] at h
    obtain ⟨res, s1, h1, h2⟩ := bind_ok h
    have hval_case : ∀ (e : Expr), fragE G e = true →
        (do let v ← expr n cx e; pure (ForInStep.yield (acc.1 ++ [v], acc.2.1, acc.2.2))) s = .ok (res, s1) →
        ∃ vals muts newIdxs,
          r = (acc.1 ++ vals, acc.2.1 ++ muts, acc.2.2 ++ newIdxs) ∧
          Step s s' ∧ (NodupEnv s → NodupEnv s') ∧
          (TP Tot s' → NC Tot s → NC Tot s' ∧
            (∀ v ∈ vals, cbelow s'.fns.size v.tm = true) ∧
            (∀ idx ∈ newIdxs, cbelow s'.fns.size idx = true)) ∧
          GS C Tot sf cx.prog s s' ∧
          (∀ m ∈ muts, (∃ x, m.1 = .var x ∧ noDollar x = true) ∨
            (∃ x slotIdx, m.1 = .index (.var x) slotIdx ∧ noDollar x = true ∧ slotIdx < (acc.2.2 ++ newIdxs).length)) ∧
          ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
            allOk C A s.eff.toList = true →
            match (match m with
              | 0 => (R.err : R (List DV × List CoreSem.MutSlot × VEnv))
              | m' + 1 => do
                let (v, ρ1) ← CoreSem.eval m' cx.prog ρ e
                let (vs, ms, ρ2) ← CoreSem.evalArgsMut m' cx.prog ρ1 as
                pure (v :: vs, ms, ρ2)) with
            | R.ok (dvs, ms, ρ') =>
              allOk C A s'.eff.toList = true ∧ Forall2 (Rel C K A) dvs vals ∧
              Forall2 (SlotRel C A (acc.2.2 ++ newIdxs)) muts ms ∧
              (∀ idx ∈ newIdxs, ∃ k < 2 ^ 64, ev C A idx = .ok (.bv 64 (BitVec.ofNat 64 k))) ∧
              EnvRel C K A ρ' s'.env
            | R.trap => allOk C A s'.eff.toList = false ∨ ∃ v ∈ vals, ev C A v.tm = .trap ∧ mayFail0 Tot v.tm = true
            | R.err => True := by
      intro e hfe hstep
      obtain ⟨v, s1a, he, hp⟩ := bind_ok hstep
      obtain ⟨rfl, rfl⟩ := pure_ok hp
      dsimp only at h2
      obtain ⟨st1, nc1, gs1, out1⟩ := (ih n (Nat.le_refl _)).e cx e hfe hP s s1 v he
      have hnd1 : NodupEnv s → NodupEnv s1 := (nodupEnv_frag ih hP n (Nat.le_succ _)).1 e hfe s s1 v he
      obtain ⟨vals, muts, newIdxs, hr, st2, hnd2, nc2, gs2, hmuts, out2⟩ :=
        iha hf.2 hndol.2 (acc.1 ++ [v], acc.2.1, acc.2.2) s1 s' r h2
      refine ⟨v :: vals, muts, newIdxs, by simpa [List.append_assoc] using hr,
        st1.trans st2, fun hn => hnd2 (hnd1 hn), fun hT hN => ?_, GS.trans st1 st2 gs1 gs2, hmuts,
        fun K A m ρ O hN hG hρ hok => ?_⟩
      · obtain ⟨n1, hv⟩ := nc1 (TP.of_step st2 hT) hN
        obtain ⟨n2, hvs, his⟩ := nc2 hT n1
        refine ⟨n2, fun w hw => ?_, his⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact cb_mono st2.fns.size _ hv
        · exact hvs w hw
      · cases m with
        | zero => trivial
        | succ m' =>
          have o1 := out1 K A m' ρ O hN (hG.dn.l st2) hρ hok
          cases h1e : CoreSem.eval m' cx.prog ρ e with
          | err => simp only [h1e, Clever.Kernel.CoreSem.err_bind]
          | trap =>
            rw [h1e] at o1
            simp only [h1e, Clever.Kernel.CoreSem.trap_bind]
            rcases o1 with o1 | ⟨htr, hmf⟩
            · exact .inl (allOk_false_step st2 o1)
            · exact .inr ⟨v, List.mem_cons_self, htr, hmf⟩
          | ok r1 =>
            obtain ⟨dv, ρ1⟩ := r1
            rw [h1e] at o1
            obtain ⟨hok1, hrel1, henv1⟩ := o1
            simp only [h1e, Clever.Kernel.CoreSem.ok_bind]
            have n1 := (nc1 (TP.of_step st2 hG.q.tp) hN).1
            have o2 := out2 K A m' ρ1 O n1 (hG.dn.r st1) henv1 hok1
            cases h2a : CoreSem.evalArgsMut m' cx.prog ρ1 as with
            | err => simp only [Clever.Kernel.CoreSem.err_bind]
            | trap =>
              rw [h2a] at o2
              simp only [h2a, Clever.Kernel.CoreSem.trap_bind]
              rcases o2 with o2 | ⟨w, hw, htr, hmf⟩
              · exact .inl o2
              · exact .inr ⟨w, List.mem_cons_of_mem _ hw, htr, hmf⟩
            | ok r2 =>
              obtain ⟨dvs, ms, ρ2⟩ := r2
              rw [h2a] at o2
              obtain ⟨hok2, hrels, hslots, hidxs, henv2⟩ := o2
              simp only [h2a, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok]
              exact ⟨hok2, ⟨hrel1, hrels⟩, hslots, hidxs, henv2⟩
    cases a with
    | val e =>
      simp only [fragKArg] at hf; simp only [argStep] at h1
      obtain ⟨vals, muts, newIdxs, hr, st, hnd, nc, gs, hmuts, out⟩ := hval_case e hf.1 h1
      exact ⟨vals, muts, newIdxs, hr, st, hnd, nc, gs, hmuts, fun K A m ρ O hN hG hρ hok => by
        cases m <;> simpa [CoreSem.evalArgsMut] using out K A _ ρ O hN hG hρ hok⟩
    | refTemp e =>
      simp only [fragKArg] at hf; simp only [argStep] at h1
      obtain ⟨vals, muts, newIdxs, hr, st, hnd, nc, gs, hmuts, out⟩ := hval_case e hf.1 h1
      exact ⟨vals, muts, newIdxs, hr, st, hnd, nc, gs, hmuts, fun K A m ρ O hN hG hρ hok => by
        cases m <;> simpa [CoreSem.evalArgsMut] using out K A _ ρ O hN hG hρ hok⟩
    | ref pl =>
      simp only [fragKArg] at hf; simp only [argStep] at h1
      obtain ⟨v, s1a, hpl, hp⟩ := bind_ok h1
      obtain ⟨rfl, rfl⟩ := pure_ok hp
      dsimp only at h2
      obtain ⟨q1, hnc1, out1⟩ := place_ok (C := C) n cx pl hf.1 s s1 v hpl
      obtain ⟨vals, muts, newIdxs, hr, st2, hnd2, nc2, gs2, hmuts, out2⟩ :=
        iha hf.2 hndol.2 (acc.1 ++ [v], acc.2.1, acc.2.2) s1 s' r h2
      refine ⟨v :: vals, muts, newIdxs, by simpa [List.append_assoc] using hr,
        q1.step.trans st2, fun hn => hnd2 (by simp only [NodupEnv, q1.1]; exact hn),
        fun hT hN => ?_, GS.trans q1.step st2 q1.gs gs2, hmuts, fun K A m ρ O hN hG hρ hok => ?_⟩
      · have n1 := q1.nc hN
        obtain ⟨n2, hvs, his⟩ := nc2 hT n1
        refine ⟨n2, fun w hw => ?_, his⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact cb_mono st2.fns.size _ (by rw [q1.size]; exact hnc1 _ hN.1)
        · exact hvs w hw
      · cases m with
        | zero => trivial
        | succ m' =>
          simp only [CoreSem.evalArgsMut]
          cases hrp : CoreSem.readPlace cx.prog ρ pl with
          | err => simp only [Clever.Kernel.CoreSem.err_bind]
          | trap => exact absurd hrp (readPlace_ne_trap _ _ _)
          | ok dv =>
            simp only [Clever.Kernel.CoreSem.ok_bind]
            have hrel1 := out1 K A ρ dv (KPre.of_step st2 hG.q.kpre) hρ hrp
            have o2 := out2 K A m' ρ O (q1.nc hN) (hG.dn.r q1.step) (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok)
            cases h2a : CoreSem.evalArgsMut m' cx.prog ρ as with
            | err => simp only [Clever.Kernel.CoreSem.err_bind]
            | trap =>
              rw [h2a] at o2
              simp only [Clever.Kernel.CoreSem.trap_bind]
              rcases o2 with o2 | ⟨w, hw, htr, hmf⟩
              · exact .inl o2
              · exact .inr ⟨w, List.mem_cons_of_mem _ hw, htr, hmf⟩
            | ok r2 =>
              obtain ⟨dvs, ms, ρ2⟩ := r2
              rw [h2a] at o2
              obtain ⟨hok2, hrels, hslots, hidxs, henv2⟩ := o2
              simp only [Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok]
              exact ⟨hok2, ⟨hrel1, hrels⟩, hslots, hidxs, henv2⟩
    | refMut pl =>
      simp only [argStep] at h1
      obtain ⟨⟨v, pp, idxs1⟩, s1a, hemp, hp⟩ := bind_ok h1
      obtain ⟨rfl, rfl⟩ := pure_ok hp
      dsimp only at h2
      cases n with
      | zero => simp only [evalMutPlace] at hemp; exact absurd hemp tooDeep_ne
      | succ n' =>
        cases pl with
        | var plTy x mx =>
          simp only [noDollarArg, noDollarPl] at hndol
          simp only [evalMutPlace] at hemp
          obtain ⟨vv, s1b, hlu, hp0⟩ := bind_ok hemp
          obtain ⟨hpr, rfl⟩ := pure_ok hp0
          obtain ⟨hv_eq, hpr2⟩ := Prod.mk.inj hpr
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpr2
          obtain ⟨hs1b, hlu⟩ := lookupVar_ok hlu; rw [hs1b] at h2; rw [hv_eq] at h2
          obtain ⟨vals, muts, newIdxs, hr, st2, hnd2, nc2, gs2, hmuts, out2⟩ :=
            iha hf.2 hndol.2 (acc.1 ++ [vv], acc.2.1 ++ [(.var x, plTy)], acc.2.2) s s' r h2
          refine ⟨vv :: vals, (.var x, plTy) :: muts, newIdxs, by simpa [List.append_assoc] using hr,
            st2, hnd2, fun hT hN => ?_, gs2, ?_, fun K A m ρ O hN hG hρ hok => ?_⟩
          · obtain ⟨n2, hvs, his⟩ := nc2 hT hN
            refine ⟨n2, fun w hw => ?_, his⟩
            rcases List.mem_cons.1 hw with rfl | hw
            · exact cb_mono st2.fns.size _ (hN.1 (x, w) (mem_of_lookup hlu))
            · exact hvs w hw
          · intro mm hmm
            rcases List.mem_cons.1 hmm with rfl | hmm
            · exact .inl ⟨x, rfl, hndol.1⟩
            · exact hmuts mm hmm
          · cases m with
            | zero => trivial
            | succ m' =>
              simp only [CoreSem.evalArgsMut]
              cases hρx : ρ.lookup x with
              | none => trivial
              | some dv =>
                have hrel1 : Rel C K A dv vv := by
                  have hx := hρ x; rw [hρx, hlu] at hx; exact hx
                have o2 := out2 K A m' ρ O hN hG.dn hρ hok
                cases h2a : CoreSem.evalArgsMut m' cx.prog ρ as with
                | err => simp only [Clever.Kernel.CoreSem.err_bind]
                | trap =>
                  rw [h2a] at o2
                  simp only [Clever.Kernel.CoreSem.trap_bind]
                  rcases o2 with o2 | ⟨w, hw, htr, hmf⟩
                  · exact .inl o2
                  · exact .inr ⟨w, List.mem_cons_of_mem _ hw, htr, hmf⟩
                | ok r2 =>
                  obtain ⟨dvs, ms, ρ2⟩ := r2
                  rw [h2a] at o2
                  obtain ⟨hok2, hrels, hslots, hidxs, henv2⟩ := o2
                  simp only [Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok]
                  exact ⟨hok2, ⟨hrel1, hrels⟩, ⟨.inl ⟨x, rfl, rfl, hndol.1⟩, hslots⟩, hidxs, henv2⟩
        | index plTy pos base ie chk =>
          cases base with
          | var tyx x mx =>
            simp only [fragKArg] at hf
            simp only [noDollarArg, noDollarPl, Bool.and_eq_true] at hndol
            obtain ⟨st1, hnd1, nc1, gs1, rfl, ii, rfl, out1⟩ :=
              evalMutPlace_index_ok (fun k hk => ih k (by omega)) hP hf.1 hemp
            obtain ⟨vals, muts, newIdxs, hr, st2, hnd2, nc2, gs2, hmuts, out2⟩ :=
              iha hf.2 hndol.2 (acc.1 ++ [v], acc.2.1 ++ [(.index (.var x) acc.2.2.length, plTy)], acc.2.2 ++ [ii]) s1 s' r h2
            refine ⟨v :: vals, (.index (.var x) acc.2.2.length, plTy) :: muts, ii :: newIdxs,
              by simpa [List.append_assoc] using hr, st1.trans st2, fun hn => hnd2 (hnd1 hn),
              fun hT hN => ?_, GS.trans st1 st2 gs1 gs2, ?_, fun K A m ρ O hN hG hρ hok => ?_⟩
            · obtain ⟨n1, hv, ii', hii', hcb_ii⟩ := nc1 (TP.of_step st2 hT) hN
              have hii_eq : ii' = ii := by
                have := List.append_cancel_left hii'; exact (List.cons.inj this).1.symm
              subst hii_eq
              obtain ⟨n2, hvs, his⟩ := nc2 hT n1
              refine ⟨n2, fun w hw => ?_, fun idx hidx => ?_⟩
              · rcases List.mem_cons.1 hw with rfl | hw
                · exact cb_mono st2.fns.size _ hv
                · exact hvs w hw
              · rcases List.mem_cons.1 hidx with rfl | hidx
                · exact cb_mono st2.fns.size _ hcb_ii
                · exact his idx hidx
            · intro mm hmm
              rcases List.mem_cons.1 hmm with rfl | hmm
              · exact .inr ⟨x, acc.2.2.length, rfl, hndol.1.1, by simp⟩
              · rcases hmuts mm hmm with h | ⟨y, sidx, h1, h2, h3⟩
                · exact .inl h
                · exact .inr ⟨y, sidx, h1, h2, by simpa [List.append_assoc] using h3⟩
            · cases m with
              | zero => trivial
              | succ m' =>
                simp only [CoreSem.evalArgsMut]
                have o1 := out1 K A m' ρ O hN (hG.dn.l st2) hρ hok
                cases hρx : ρ.lookup x with
                | none => trivial
                | some vx =>
                  rw [hρx] at o1
                  cases vx with
                  | seq ety xs =>
                    cases hei : CoreSem.eval m' cx.prog ρ ie with
                    | err => simp only [Clever.Kernel.CoreSem.err_bind]
                    | trap =>
                      rw [hei] at o1
                      simp only [Clever.Kernel.CoreSem.trap_bind]
                      rcases o1 with o1 | ⟨htr, hmf⟩
                      · exact .inl (allOk_false_step st2 o1)
                      · exact .inr ⟨v, List.mem_cons_self, htr, hmf⟩
                    | ok r1 =>
                      obtain ⟨iv, ρ1⟩ := r1
                      rw [hei] at o1
                      obtain ⟨hok1, henv1, o1k⟩ := o1
                      simp only [Clever.Kernel.CoreSem.ok_bind]
                      cases hk : CoreSem.idxToNat iv with
                      | err => simp only [Clever.Kernel.CoreSem.err_bind]
                      | trap =>
                        rw [hk] at o1k
                        simp only [Clever.Kernel.CoreSem.trap_bind]
                        exact .inr ⟨v, List.mem_cons_self, o1k.1, o1k.2⟩
                      | ok k =>
                        rw [hk] at o1k
                        obtain ⟨hii_ok, hk64, o1g⟩ := o1k
                        simp only [Clever.Kernel.CoreSem.ok_bind]
                        cases hxk : xs[k]? with
                        | none =>
                          rw [hxk] at o1g
                          exact .inr ⟨v, List.mem_cons_self, o1g.1, o1g.2⟩
                        | some xval =>
                          rw [hxk] at o1g
                          by_cases htyx : (CoreSem.hasTy cx.prog ety xval && CoreSem.hasTy cx.prog plTy xval) = true
                          · simp only [htyx, ↓reduceIte]
                            have hrel1 := o1g.2 (by simp only [Bool.and_eq_true] at htyx; exact htyx.1)
                            have n1 := (nc1 (TP.of_step st2 hG.q.tp) hN).1
                            have o2 := out2 K A m' ρ1 O n1 (hG.dn.r st1) henv1 hok1
                            cases h2a : CoreSem.evalArgsMut m' cx.prog ρ1 as with
                            | err => simp only [Clever.Kernel.CoreSem.err_bind]
                            | trap =>
                              rw [h2a] at o2
                              simp only [Clever.Kernel.CoreSem.trap_bind]
                              rcases o2 with o2 | ⟨w, hw, htr, hmf⟩
                              · exact .inl o2
                              · exact .inr ⟨w, List.mem_cons_of_mem _ hw, htr, hmf⟩
                            | ok r2 =>
                              obtain ⟨dvs, ms, ρ2⟩ := r2
                              rw [h2a] at o2
                              obtain ⟨hok2, hrels, hslots, hidxs, henv2⟩ := o2
                              simp only [Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok]
                              have hslot1 : SlotRel C A (acc.2.2 ++ ii :: newIdxs) (.index (.var x) acc.2.2.length, plTy) (.index x k) := by
                                refine .inr ⟨x, acc.2.2.length, k, rfl, rfl, hndol.1.1, hk64, by simp, ?_⟩
                                simp [List.getD, List.getElem?_append_right (Nat.le_refl _), hii_ok]
                              have hslots' : Forall2 (SlotRel C A (acc.2.2 ++ ii :: newIdxs)) muts ms := by
                                simpa [List.append_assoc] using hslots
                              refine ⟨hok2, ⟨hrel1, hrels⟩, ⟨hslot1, hslots'⟩, fun idx hidx => ?_, henv2⟩
                              rcases List.mem_cons.1 hidx with rfl | hidx
                              · exact ⟨k, hk64, hii_ok⟩
                              · exact hidxs idx hidx
                          · simp only [htyx, Bool.false_eq_true, ↓reduceIte]
                  | _ => trivial
          | _ => simp [fragKArg] at hf
        | _ => simp [fragKArg] at hf

/-- Soundness of `assignPlacePath` on a variable path `.var x`. -/
theorem assignPlacePath_var_ok {cx : Ctx} {idxs : List Tm} {x : String} {v : TT} {s s' : St} {u : Unit}
    (h : assignPlacePath cx idxs (.var x) v s = .ok (u, s')) :
    Step s s' ∧ (NodupEnv s → NodupEnv s') ∧
    (TP Tot s' → NC Tot s → cbelow s.fns.size v.tm = true → NC Tot s') ∧
    GS C Tot sf cx.prog s s' ∧
    s'.fns = s.fns ∧ s'.datas = s.datas ∧
    (∀ A, allOk C A s.eff.toList = false → allOk C A s'.eff.toList = false) ∧
    (∀ A, TP Tot s' → cbelow s.fns.size v.tm = true →
      ev C A v.tm = .trap → mayFail0 Tot v.tm = true → allOk C A s'.eff.toList = false) ∧
    (∀ K A ρ dv, NC Tot s → TP Tot s' → cbelow s.fns.size v.tm = true →
      EnvRel C K A ρ s.env → allOk C A s.eff.toList = true → Rel C K A dv v →
      allOk C A s'.eff.toList = true ∧ EnvRel C K A (CoreSem.setVar ρ x dv) s'.env) := by
  simp only [assignPlacePath] at h
  obtain ⟨_, s1, hrec, hbv⟩ := bind_ok h
  have st1 := record_step hrec
  obtain ⟨rf1, ru1, rd1, he1, rh1, rc1, rm1⟩ := record_fns hrec
  have hs' := bindVar_ok hbv
  have st2 : Step s1 s' := by rw [hs']; exact ⟨DExt.refl _, ⟨[], by simp⟩, FP.of_eq rfl rfl⟩
  have hT1 : TP Tot s' → TP Tot s1 := fun hT => TP.of_step st2 hT
  have hT0 : TP Tot s' → TP Tot s := fun hT => TP.of_step st1 (hT1 hT)
  refine ⟨st1.trans st2, fun hn => nodupEnv_bindVar hbv (by simp only [NodupEnv, he1]; exact hn),
    fun hT hN hv => ?_, GS.trans st1 st2 (record_gs hrec) (by rw [hs']; exact GS.of_eq rfl),
    by rw [hs', rf1], by rw [hs', rd1],
    fun A hf => allOk_false_step (st1.trans st2) hf,
    fun A hT hv htr hmf => ?_,
    fun K A ρ dv hN hT hv hρ hok hdv => ?_⟩
  · have n1 := record_nc hrec (hT0 hT) hN hv
    rw [hs']
    refine ⟨fun p hp => ?_, by simpa using n1.2.1, by simpa using n1.2.2.1, by simpa using n1.2.2.2⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [rf1]; exact hv
    · exact n1.1 p (List.mem_filter.1 hp).1
  · rw [hs']; simp only []
    rw [allOk_record hrec (hT0 hT) hv, hmf, okR_ev.2 htr]; simp
  · refine ⟨by rw [hs']; simp only []; rw [allOk_record hrec (hT0 hT) hv, hok, okR_ok hdv.1]; rfl, ?_⟩
    rw [hs', he1]; exact hρ.set hdv

/-- Soundness of `assignPlacePath` on an indexed variable path `.index (.var x) slotIdx`. -/
theorem assignPlacePath_index_ok [Unf C sf] {cx : Ctx} {idxs : List Tm} {x : String} {slotIdx : Nat}
    {v : TT} {s s' : St} {u : Unit}
    (h : assignPlacePath cx idxs (.index (.var x) slotIdx) v s = .ok (u, s')) :
    Step s s' ∧ (NodupEnv s → NodupEnv s') ∧
    (TP Tot s' → NC Tot s → cbelow s.fns.size v.tm = true →
      cbelow s.fns.size (idxs.getD slotIdx (u64 0)) = true → NC Tot s') ∧
    GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → allOk C A s'.eff.toList = false) ∧
    (∀ A, TP Tot s' → NC Tot s → cbelow s.fns.size v.tm = true →
      cbelow s.fns.size (idxs.getD slotIdx (u64 0)) = true →
      ev C A v.tm = .trap → mayFail0 Tot v.tm = true → allOk C A s'.eff.toList = false) ∧
    (∀ K A O ρ dv k, NC Tot s → GP C Tot sf cx.prog O s s' K 0 →
      cbelow s.fns.size v.tm = true → cbelow s.fns.size (idxs.getD slotIdx (u64 0)) = true →
      EnvRel C K A ρ s.env → allOk C A s.eff.toList = true →
      ev C A v.tm = .ok (enc K dv) → k < 2 ^ 64 →
      ev C A (idxs.getD slotIdx (u64 0)) = .ok (.bv 64 (BitVec.ofNat 64 k)) →
      match ρ.lookup x with
      | some (.seq ety xs) =>
        if k < xs.length then
          allOk C A s'.eff.toList = true ∧ EnvRel C K A (CoreSem.setVar ρ x (.seq ety (xs.set k dv))) s'.env
        else allOk C A s'.eff.toList = false
      | _ => True) := by
  simp only [assignPlacePath, readPlacePath] at h
  obtain ⟨b, s0, hlu, h1⟩ := bind_ok h
  obtain ⟨hs0, hlu⟩ := lookupVar_ok hlu; rw [hs0] at h1
  obtain ⟨⟨d, E⟩, s1, hle, h2⟩ := bind_ok h1
  obtain ⟨hs1, hbty, -, -⟩ := listElem_ok hle; rw [hs1] at h2
  obtain ⟨sf_i, s2, hsf, h3⟩ := bind_ok h2
  obtain ⟨hfo, hsf_mem, hsf_lt⟩ := helperFn_spec hsf
  obtain ⟨_, s3, hrec, hbv⟩ := bind_ok h3
  have st1 : Step s s2 := hfo.step
  have st2 : Step s2 s3 := record_step hrec
  obtain ⟨rf2, ru2, rd2, he2, rh2, rc2, rm2⟩ := record_fns hrec
  have hs' := bindVar_ok hbv
  have st3 : Step s3 s' := by rw [hs']; exact ⟨DExt.refl _, ⟨[], by simp⟩, FP.of_eq rfl rfl⟩
  have st23 : Step s2 s' := st2.trans st3
  have hcb_set : ∀ (hN : NC Tot s), cbelow s.fns.size v.tm = true →
      cbelow s.fns.size (idxs.getD slotIdx (u64 0)) = true →
      cbelow s2.fns.size (.call sf_i (pairTm b.tm (pairTm (idxs.getD slotIdx (u64 0)) v.tm))) = true := by
    intro hN hv hidx
    simp only [cbelow, pairTm, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsf_lt hN, cb_mono st1.fns.size _ (hN.1 (x, b) (mem_of_lookup hlu)),
      cb_mono st1.fns.size _ hidx, cb_mono st1.fns.size _ hv⟩
  refine ⟨st1.trans st23,
    fun hn => nodupEnv_bindVar hbv (by simp only [NodupEnv, he2, hfo.1]; exact hn),
    fun hT hN hv hidx => ?_,
    GS.trans st1 st23 hfo.gs (GS.trans st2 st3 (record_gs hrec) (by rw [hs']; exact GS.of_eq rfl)),
    fun A hf => allOk_false_step (st1.trans st23) hf,
    fun A hT hN hv hidx htr hmf => ?_,
    fun K A O ρ dv k hN hG hv hidx hρ hok hdv hk64 hiok => ?_⟩
  · have hT2 : TP Tot s2 := TP.of_step st23 hT
    have n2 : NC Tot s2 := hfo.nc hN
    have n3 := record_nc hrec hT2 n2 (hcb_set hN hv hidx)
    rw [hs']
    refine ⟨fun p hp => ?_, by simpa using n3.2.1, by simpa using n3.2.2.1, by simpa using n3.2.2.2⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [rf2]; exact hcb_set hN hv hidx
    · exact n3.1 p (List.mem_filter.1 hp).1
  · have hT2 : TP Tot s2 := TP.of_step st23 hT
    have hmf_set : mayFail0 Tot (.call sf_i (pairTm b.tm (pairTm (idxs.getD slotIdx (u64 0)) v.tm))) = true := by
      simp [mayFail0, mayFailT, pairTm, hmf]
    have htr_set : ev C A (.call sf_i (pairTm b.tm (pairTm (idxs.getD slotIdx (u64 0)) v.tm))) = .trap :=
      ev_call_trap (ev_op2_trap (.inr (ev_op2_trap (.inr htr))))
    rw [hs']; simp only []
    rw [allOk_record hrec hT2 (hcb_set hN hv hidx), hmf_set, okR_ev.2 htr_set]; simp
  · cases hρx : ρ.lookup x with
    | none => trivial
    | some vx =>
      cases vx with
      | seq ety xs =>
        have hrel_b : Rel C K A (.seq ety xs) b := by
          have hx := hρ x; rw [hρx, hlu] at hx; exact hx
        have hrb : ev C A b.tm = .ok (listLit (dIdx K (.buf ety)) (encs K xs)) := hrel_b.1
        obtain ⟨hd_eq, -⟩ := listElem_tyok (by simpa [hs1] using hle) hrel_b.2
          (KPre.of_step (st1.trans st23) hG.q.kpre)
          (hG.q.ext.of_fp (st1.trans st23).dext (st1.trans st23).fns) hG.dok
        have hsf_sf : (s!"$set{d}", sf_i) ∈ sf.helpers :=
          helper_in_sf hsf_mem (hG.q.ext.of_fp st23.dext st23.fns)
        obtain ⟨fn_s, hfn_s, -⟩ := (hG.hok _ _ hsf_sf).2.2.1 d rfl
        have hT2 : TP Tot s2 := TP.of_step st23 hG.q.tp
        have hsf_tot : Tot sf_i = false :=
          helper_tot_false (totalHelper_set d) hfn_s (hsf_lt hN) hT2 (hG.q.ext.of_fp st23.dext st23.fns)
        have hmf_set : mayFail0 Tot (.call sf_i (pairTm b.tm (pairTm (idxs.getD slotIdx (u64 0)) v.tm))) = true := by
          simp [mayFail0, mayFailT, hsf_tot]
        have hset := setFn_eval (C := C) (sf := sf) (d := d) (i := sf_i) hG.hok hsf_sf
          (encs K xs) k (enc K dv) hk64
        have hev_set : ev C A (.call sf_i (pairTm b.tm (pairTm (idxs.getD slotIdx (u64 0)) v.tm))) =
            if k < xs.length then .ok (enc K (.seq ety (xs.set k dv))) else .trap := by
          simp only [ev, denWith, pairTm] at hrb hiok hdv ⊢
          rw [hrb, hiok, hdv]
          simp only [Res.bind, Op2.eval, Res.ofOption, ← hd_eq]
          rw [hset, encs_length, ← encs_set]
          split <;> simp [enc, ← hd_eq]
        by_cases hlt : k < xs.length
        · simp only [hlt, ↓reduceIte] at hev_set ⊢
          refine ⟨by rw [hs']; simp only []; rw [allOk_record hrec hT2 (hcb_set hN hv hidx), hfo.2.1, hok, okR_ok hev_set]; rfl, ?_⟩
          rw [hs', he2, hfo.1]
          exact hρ.set ⟨hev_set, hrel_b.2⟩
        · simp only [hlt, ↓reduceIte] at hev_set ⊢
          rw [hs']; simp only []
          rw [allOk_record hrec hT2 (hcb_set hN hv hidx), hmf_set, okR_ev.2 hev_set]; simp
      | _ => trivial

/-- Soundness of the `&mut` write-back loop in `callK`. -/
theorem assignPlacePaths_ok [Unf C sf] {cx : Ctx} {idxTms : List Tm} {res : Tm} {n : Nat} :
    ∀ (muts : List (PlacePath × CTy)) (off : Nat) (s s' : St) (u : PUnit),
      ForIn.forIn (m := M) (muts.zipIdx off) PUnit.unit
        (fun x _ => do
          let T ← tyOf cx.prog x.1.2
          assignPlacePath cx idxTms x.1.1 ⟨proj n (x.2 + 1) res, T⟩
          pure (ForInStep.yield PUnit.unit)) s = .ok (u, s') →
      (∀ m ∈ muts, (∃ x, m.1 = .var x ∧ noDollar x = true) ∨
        (∃ x slotIdx, m.1 = .index (.var x) slotIdx ∧ noDollar x = true ∧ slotIdx < idxTms.length)) →
      Step s s' ∧ (NodupEnv s → NodupEnv s') ∧
      (TP Tot s' → NC Tot s → cbelow s.fns.size res = true →
        (∀ idx ∈ idxTms, cbelow s.fns.size idx = true) → NC Tot s') ∧
      GS C Tot sf cx.prog s s' ∧
      (∀ A, allOk C A s.eff.toList = false → allOk C A s'.eff.toList = false) ∧
      (∀ K A O ρ ms mvs (allVals : List Val),
        NC Tot s → GP C Tot sf cx.prog O s s' K 0 →
        cbelow s.fns.size res = true → (∀ idx ∈ idxTms, cbelow s.fns.size idx = true) →
        EnvRel C K A ρ s.env → allOk C A s.eff.toList = true →
        allVals.length = n → ev C A res = .ok (tupV allVals) →
        Forall2 (SlotRel C A idxTms) muts ms →
        (∀ (j : Nat) (hj : j < mvs.length), ∃ hlt : off + j + 1 < allVals.length,
          allVals[off + j + 1]'hlt = enc K (mvs[j]'hj)) →
        match CoreSem.writeMuts cx.prog ρ ms mvs with
        | .err => True
        | .trap => allOk C A s'.eff.toList = false
        | .ok ρ' => allOk C A s'.eff.toList = true ∧ EnvRel C K A ρ' s'.env) := by
  intro muts
  induction muts with
  | nil =>
    intro off s s' u h _
    simp only [List.zipIdx_nil, List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Step.refl _, id, fun _ hN _ _ => hN, GS.refl _, fun _ hf => hf,
      fun K A O ρ ms mvs allVals _ _ _ _ hρ hok _ _ hslots _ => ?_⟩
    cases ms with
    | cons _ _ => exact hslots.elim
    | nil =>
      cases mvs with
      | nil => exact ⟨hok, hρ⟩
      | cons _ _ => trivial
  | cons m rest ih =>
    intro off s s' u h hmuts
    rcases m with ⟨pp, plTy⟩
    simp only [List.zipIdx_cons, List.forIn_cons] at h
    obtain ⟨st_step, s2, hstep, hrest⟩ := bind_ok h
    obtain ⟨plRTy, s1, hty, hstep2⟩ := bind_ok hstep
    obtain ⟨_, s2a, hass, hp⟩ := bind_ok hstep2
    obtain ⟨rfl, rfl⟩ := pure_ok hp
    dsimp only at hrest
    have q1 := tyOf_q' hty
    have hm0 := hmuts (pp, plTy) List.mem_cons_self
    have hmR : ∀ mm ∈ rest, (∃ x, mm.1 = .var x ∧ noDollar x = true) ∨
        (∃ x slotIdx, mm.1 = .index (.var x) slotIdx ∧ noDollar x = true ∧ slotIdx < idxTms.length) :=
      fun mm hmm => hmuts mm (List.mem_cons_of_mem _ hmm)
    obtain ⟨stR, hndR, ncR, gsR, htrR, outR⟩ := ih (off + 1) s2 s' u hrest hmR
    have hcb_proj : ∀ N, cbelow N res = true → cbelow N (proj n (off + 1) res) = true :=
      fun N hr => proj_cb N n (off + 1) res hr
    rcases hm0 with ⟨x, hpp, hndx⟩ | ⟨x, slotIdx, hpp, hndx, hslt⟩
    · dsimp only at hpp; subst hpp
      obtain ⟨st2, hnd2, nc2, gs2, -, -, htr2, -, out2⟩ := assignPlacePath_var_ok (C := C) (Tot := Tot) (sf := sf) hass
      have st02 : Step s s2 := q1.step.trans st2
      refine ⟨st02.trans stR, fun hn => hndR (hnd2 (by simp only [NodupEnv, q1.1]; exact hn)),
        fun hT hN hrc hic => ?_,
        GS.trans st02 stR (GS.trans q1.step st2 q1.gs gs2) gsR,
        fun A hf => htrR A (htr2 A (by rw [q1.2.1]; exact hf)),
        fun K A O ρ ms mvs allVals hN hG hrc hic hρ hok hall hres hslots hvals => ?_⟩
      · have n1 := q1.nc hN
        have n2 := nc2 (TP.of_step stR hT) n1 (by rw [q1.size]; exact hcb_proj _ hrc)
        exact ncR hT n2 (cb_mono st02.fns.size _ hrc) (fun idx hidx => cb_mono st02.fns.size _ (hic idx hidx))
      · cases ms with
        | nil => exact hslots.elim
        | cons sl ms' =>
          cases mvs with
          | nil => cases sl <;> simp [CoreSem.writeMuts]
          | cons mv mvs' =>
            obtain ⟨hsl0, hslR⟩ := hslots
            rcases hsl0 with ⟨x', hx', hsl_eq, _⟩ | ⟨x', sidx', k', hx', _, _, _, _, _⟩
            · dsimp only at hx' hsl_eq; cases hx'; subst hsl_eq
              simp only [CoreSem.writeMuts]
              by_cases hhas : CoreSem.hasTy cx.prog plTy mv = true
              · simp only [hhas, ↓reduceIte]
                have hmv_ty : TyOK K plRTy mv :=
                  tyOf_tyok' (KPre.of_step (st2.trans stR) hG.q.kpre) hhas hty
                have ⟨hlt0, hget0⟩ := hvals 0 (by simp)
                have hev_proj : ev C A (proj n (off + 1) res) = .ok (enc K mv) := by
                  have := ev_proj (C := C) (A := A) allVals (off + 1) res (by omega) hres
                  rw [hall] at this; rw [this]
                  simpa using congrArg Res.ok hget0
                have n1 := q1.nc hN
                have hT2 := TP.of_step stR hG.q.tp
                obtain ⟨hok2, henv2⟩ := out2 K A ρ mv n1 hT2 (by rw [q1.size]; exact hcb_proj _ hrc)
                  (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok) ⟨hev_proj, hmv_ty⟩
                have n2 := nc2 hT2 n1 (by rw [q1.size]; exact hcb_proj _ hrc)
                exact outR K A O (CoreSem.setVar ρ x mv) ms' mvs' allVals n2
                  (hG.r st02) (cb_mono st02.fns.size _ hrc)
                  (fun idx hidx => cb_mono st02.fns.size _ (hic idx hidx))
                  henv2 hok2 hall hres hslR
                  (fun j hj => by
                    obtain ⟨ha, hb⟩ := hvals (j + 1) (by simp; omega)
                    refine ⟨by omega, ?_⟩
                    simpa [Nat.add_assoc, Nat.add_comm 1 j] using hb)
              · simp only [hhas, Bool.false_eq_true, ↓reduceIte]
            · simp at hx'
    · dsimp only at hpp; subst hpp
      obtain ⟨st2, hnd2, nc2, gs2, htr2, -, out2⟩ := assignPlacePath_index_ok (C := C) (Tot := Tot) (sf := sf) hass
      have st02 : Step s s2 := q1.step.trans st2
      have hidx_mem : idxTms.getD slotIdx (u64 0) ∈ idxTms := by
        simp [List.getD, List.getElem?_eq_getElem hslt]
      refine ⟨st02.trans stR, fun hn => hndR (hnd2 (by simp only [NodupEnv, q1.1]; exact hn)),
        fun hT hN hrc hic => ?_,
        GS.trans st02 stR (GS.trans q1.step st2 q1.gs gs2) gsR,
        fun A hf => htrR A (htr2 A (by rw [q1.2.1]; exact hf)),
        fun K A O ρ ms mvs allVals hN hG hrc hic hρ hok hall hres hslots hvals => ?_⟩
      · have n1 := q1.nc hN
        have n2 := nc2 (TP.of_step stR hT) n1 (by rw [q1.size]; exact hcb_proj _ hrc)
          (by rw [q1.size]; exact hic _ hidx_mem)
        exact ncR hT n2 (cb_mono st02.fns.size _ hrc) (fun idx hidx => cb_mono st02.fns.size _ (hic idx hidx))
      · cases ms with
        | nil => exact hslots.elim
        | cons sl ms' =>
          cases mvs with
          | nil => cases sl <;> simp [CoreSem.writeMuts]
          | cons mv mvs' =>
            obtain ⟨hsl0, hslR⟩ := hslots
            rcases hsl0 with ⟨x', hx', _, _⟩ | ⟨x', sidx', k, hx', hsl_eq, _, hk64, _, hiok⟩
            · simp at hx'
            · dsimp only at hx' hsl_eq; cases hx'; subst hsl_eq
              simp only [CoreSem.writeMuts]
              by_cases hlen : (ms'.length != mvs'.length) = true
              · simp [hlen]
              · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
                have ⟨hlt0, hget0⟩ := hvals 0 (by simp)
                have hev_proj : ev C A (proj n (off + 1) res) = .ok (enc K mv) := by
                  have := ev_proj (C := C) (A := A) allVals (off + 1) res (by omega) hres
                  rw [hall] at this; rw [this]
                  simpa using congrArg Res.ok hget0
                have n1 := q1.nc hN
                have o2 := out2 K A O ρ mv k n1 ((hG.r q1.step).l stR)
                  (by rw [q1.size]; exact hcb_proj _ hrc) (by rw [q1.size]; exact hic _ hidx_mem)
                  (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok) hev_proj hk64 hiok
                cases hρx : ρ.lookup x with
                | none => trivial
                | some vx =>
                  rw [hρx] at o2
                  cases vx with
                  | seq ety xs =>
                    by_cases hlt : k < xs.length
                    · simp only [hlt, ↓reduceIte] at o2 ⊢
                      by_cases hhas : CoreSem.hasTy cx.prog ety mv = true
                      · simp only [hhas, ↓reduceIte]
                        have n2 := nc2 (TP.of_step stR hG.q.tp) n1
                          (by rw [q1.size]; exact hcb_proj _ hrc) (by rw [q1.size]; exact hic _ hidx_mem)
                        exact outR K A O (CoreSem.setVar ρ x (.seq ety (xs.set k mv))) ms' mvs' allVals n2
                          (hG.r st02) (cb_mono st02.fns.size _ hrc)
                          (fun idx hidx => cb_mono st02.fns.size _ (hic idx hidx))
                          o2.2 o2.1 hall hres hslR
                          (fun j hj => by
                            obtain ⟨ha, hb⟩ := hvals (j + 1) (by simp; omega)
                            refine ⟨by omega, ?_⟩
                            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hb)
                      · simp only [hhas, Bool.false_eq_true, ↓reduceIte]
                    · simp only [hlt, ↓reduceIte] at o2 ⊢
                      exact htrR A o2
                  | _ => trivial

/-- Soundness of `callK` (CPS function call with `&mut` state-passing via a join point). -/
theorem callK_ok {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx}
    {callee : String} {args : List CallArg}
    (hP : FragG cx.prog G) (hcx : CtxOK cx) (hg : G callee = true)
    (ha : fragKArgs G args = true) (hndol : noDollarArgs args = true)
    {k : K} {kv : TT → M Tm} {s s' : St} {t : Tm}
    (hkvS : KvStruct C Tot sf cx kv)
    (h : callK (n + 1) cx k callee args kv s = .ok (t, s')) :
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    ∀ K M RVal,
      KvSem C Tot sf cx K M s.fns.size kv RVal →
      ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ →
        allOk C A s.eff.toList = true → ∀ m ≤ M,
        OutK RVal (fun _ _ _ => False) (fun _ _ => False)
          (CoreSem.evalK m cx.prog ρ (.call .unit {} callee args)) (ev C A t) := by
  simp only [callK] at h
  obtain ⟨f, hfp, hfn, hff⟩ := hP callee hg
  simp only [fragFn, Bool.and_eq_true, Bool.not_eq_true'] at hff
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hdec⟩, -⟩, hntot⟩, -⟩, -⟩, -⟩, -⟩ := hff
  simp only [hfp] at h
  obtain ⟨raw, s2, hraw, h1⟩ := bind_ok h
  cases n with
  | zero => simp only [callRaw] at hraw; exact absurd hraw tooDeep_ne
  | succ n' =>
    simp only [callRaw, hfp] at hraw
    obtain ⟨acc, s1, hargs, hraw2⟩ := bind_ok hraw
    obtain ⟨vals, muts, idxs, hacc, st1, hnd1, nc1, gs1, hmuts_wf, out1⟩ :=
      argsMut_ok (fun j hj => ih j (by omega)) hP args ha hndol ([], [], []) s s1 acc hargs
    subst hacc
    simp only [List.nil_append] at hraw2 hmuts_wf out1
    obtain ⟨i, s2a, hfi, hraw3⟩ := bind_ok hraw2
    obtain ⟨kf2, he2, hf2, gs2, hlu2⟩ := (ih n' (by omega)).f cx callee hP hg s1 s2a i hfi
    obtain ⟨st2a, s2b, hg2a, hraw4⟩ := bind_ok hraw3
    obtain ⟨hst2a, hs2b⟩ := get_ok hg2a; rw [hst2a, hs2b] at hraw4
    cases hfn_i : s2a.fns[i]? with
    | none =>
      simp only [hfn_i] at hraw4
      obtain ⟨_, _, ht, _⟩ := bind_ok hraw4; exact absurd ht throw_ne
    | some e_i =>
      obtain ⟨nm_i, fn_i⟩ := e_i
      simp only [hfn_i] at hraw4
      obtain ⟨retRaw, s2c, hretRaw, hraw5⟩ := bind_ok hraw4
      obtain ⟨hretRaw', hs2c⟩ := pure_ok hretRaw; rw [hretRaw', hs2c] at hraw5
      have hraw_eq : raw = (⟨.call i (tupleTm (vals.map (·.tm))), fn_i.ret⟩, muts, idxs) ∧ s2 = s2a := by
        cases hself : cx.self with
        | none => simp only [hself] at hraw5; exact pure_ok hraw5
        | some self =>
          simp only [hself, hdec, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at hraw5
          exact pure_ok hraw5
      obtain ⟨hraw_r, hs2_eq⟩ := hraw_eq
      rw [hraw_r, hs2_eq] at h1
      dsimp only at h1
      obtain ⟨retT, s3, hretT, h2⟩ := bind_ok h1
      have q3 := tyOf_q' hretT
      obtain ⟨⟨j, ls⟩, s4, hmkj, h3⟩ := bind_ok h2
      obtain ⟨rfl, rfl, bTm, inner, hbody, hs4⟩ := mkJoin_ok (C := C) (sf := sf) hmkj
      obtain ⟨argTm, s5, hltup, h4⟩ := bind_ok h3
      obtain ⟨hs5, vs_l, hvs_l, rfl⟩ := localsTuple_ok hltup; rw [hs5] at h4
      obtain ⟨rfl, hs'⟩ := emit_ok h4
      -- Unpack body of mkJoin
      obtain ⟨_, sB1, hfor, hkv_ok⟩ := bind_ok hbody
      let rTT : TT := ⟨.call i (tupleTm (vals.map (·.tm))), fn_i.ret⟩
      let locals := visible s3.env
      let extraTys := rTT.ty :: idxs.map (fun _ => Ty.bv 64)
      let nArg := (locals.map (·.2.ty) ++ extraTys).length
      let nm := s!"{(cx.self.map (·.name) |>.getD "law")}${s3.fns.size}"
      let sPush : St := { s3 with fns := s3.fns.push (nm, { arg := tupleTy (locals.map (·.2.ty) ++ extraTys), ret := k.resTy, body := .trap k.resTy }) }
      let env' := locals.zipIdx.map fun ((x, v), jj) => (x, (⟨proj nArg jj (.var 0), v.ty⟩ : TT))
      let extras := extraTys.zipIdx.map fun (T, jj) => (⟨proj nArg (locals.length + jj) (.var 0), T⟩ : TT)
      let sBody0 : St := { sPush with env := env', eff := #[] }
      have hidxTms_len : ((extras.drop 1).map (·.tm)).length = idxs.length := by
        simp [extras, extraTys, List.length_zipIdx]
      have hmuts_wf' : ∀ m ∈ muts, (∃ x, m.1 = .var x ∧ noDollar x = true) ∨
          (∃ x slotIdx, m.1 = .index (.var x) slotIdx ∧ noDollar x = true ∧ slotIdx < ((extras.drop 1).map (·.tm)).length) := by
        rw [hidxTms_len]; exact hmuts_wf
      obtain ⟨stB1, hndB1, ncB1, gsB1, htrB1, outB1⟩ :=
        assignPlacePaths_ok (C := C) (Tot := Tot) (sf := sf)
          muts 0 sBody0 sB1 PUnit.unit hfor hmuts_wf'
      obtain ⟨kfB2, gsB2, htrB2, -⟩ := hkvS _ sB1 inner bTm hkv_ok
      have kfB : KF sBody0 inner := stB1.kf.trans kfB2
      have gsB : GS C Tot sf cx.prog sBody0 inner := GS.transK stB1.kf kfB2 gsB1 gsB2
      obtain ⟨kfJ, gsJ, hqJ⟩ := mkJoin_close hs4 kfB gsB
      have st2 : Step s1 s2a := ⟨kf2.dext, ⟨[], by simp [hf2]⟩, kf2.fns⟩
      have st03 : Step s s3 := (st1.trans st2).trans q3.step
      have kf4' : KF s4 s' := by rw [hs']; exact KF.of_eq rfl rfl rfl
      have kf0' : KF s s' := st03.kf.trans (kfJ.trans kf4')
      have gs03 : GS C Tot sf cx.prog s s3 := GS.trans (st1.trans st2) q3.step (GS.trans st1 st2 gs1 gs2) q3.gs
      have gs0' : GS C Tot sf cx.prog s s' := GS.transK st03.kf (kfJ.trans kf4') gs03
        (GS.transK kfJ kf4' gsJ (by rw [hs']; exact GS.of_eq rfl))
      have heff4 : s4.eff = s3.eff := by rw [hs4]
      refine ⟨kf0', gs0', fun A hfa => ?_, fun K M RVal hkvSem A ρ O hN hnd hfd hG hρ hsc hok m hm => ?_⟩
      · rw [ev_seqs, heff4, allOk_false_step st03 hfa]; rfl
      · cases m with
        | zero => trivial
        | succ m1 =>
          cases m1 with
          | zero => trivial
          | succ m' =>
          simp only [CoreSem.evalK, CoreSem.eval]
          have hG03 := hG.sub (KF.refl s) (kfJ.trans kf4')
          have hG1 := (hG03.l (st2.trans q3.step)).mono (by omega : m' ≤ M)
          have o1 := out1 K A m' ρ O hN hG1 hρ hok
          have hi2 : i < s2a.fns.size := (Array.getElem?_eq_some_iff.1 hfn_i).1
          have hnm_eq : nm_i = callee := by
            have hu := (hG03.q.sub (st1.trans st2).kf q3.step.kf).un callee i hlu2
            rw [hfn_i] at hu; simpa using hu
          have hT2a : TP Tot s2a := TP.of_step q3.step hG03.q.tp
          have htot_false : Tot i = false := by
            rw [← hT2a i hi2]; simp [totalIn, totalFn, hfn_i, hnm_eq, ← hfn, hntot]
          cases hargs_ev : CoreSem.evalArgsMut m' cx.prog ρ args with
          | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
          | trap =>
            rw [hargs_ev] at o1
            simp only [Clever.Kernel.CoreSem.trap_bind]
            rw [ev_seqs, heff4]
            rcases o1 with o1 | ⟨v, hv, htr, _⟩
            · rw [allOk_false_step (st2.trans q3.step) o1]; rfl
            · have htr_r : ev C A rTT.tm = .trap :=
                ev_call_trap (ev_tupleTm_trap _ ⟨v.tm, List.mem_map.2 ⟨v, hv, rfl⟩, htr⟩)
              have htr_call : ev C A (.call s3.fns.size (tupleTm (vs_l.map (·.tm) ++ rTT.tm :: idxs))) = .trap :=
                ev_call_trap (ev_tupleTm_trap _ ⟨rTT.tm, by simp, htr_r⟩)
              split <;> (first | exact htr_call | rfl)
          | ok r_args =>
            obtain ⟨dvs, ms, ρ1⟩ := r_args
            rw [hargs_ev] at o1
            obtain ⟨hok1, hrels, hslots, hidxs_ev, henv1⟩ := o1
            simp only [Clever.Kernel.CoreSem.ok_bind]
            have hok3 : allOk C A s3.eff.toList = true := by rw [q3.2.1, hf2]; exact hok1
            have henv3 : EnvRel C K A ρ1 s3.env := by rw [q3.1, he2]; exact henv1
            have hnd3 : NodupEnv s3 := by simp only [NodupEnv, q3.1, he2]; exact hnd1 hnd
            have hvis3 : locals = s3.env := visible_of_nodup hnd3
            have htup : ev C A (tupleTm (vals.map (·.tm))) = .ok (tupV (encs K dvs)) := tupleTm_ok hrels
            have hev_call : ev C A rTT.tm = C i (tupV (encs K dvs)) := by
              simp only [rTT, ev, denWith] at htup ⊢; rw [htup]; rfl
            have hcall := (hG03.l q3.step).call callee i hlu2 m' (by omega) dvs
            cases hc : CoreSem.callFnMut m' cx.prog callee dvs with
            | err =>
              cases ms <;> simp only [Clever.Kernel.CoreSem.err_bind, List.isEmpty_nil, List.isEmpty_cons,
                ↓reduceIte, Bool.false_eq_true] <;> trivial
            | trap =>
              rw [hc] at hcall
              have htr_r : ev C A rTT.tm = .trap := by rw [hev_call]; exact hcall
              have htr_call : ev C A (.call s3.fns.size (tupleTm (vs_l.map (·.tm) ++ rTT.tm :: idxs))) = .trap :=
                ev_call_trap (ev_tupleTm_trap _ ⟨rTT.tm, by simp, htr_r⟩)
              cases ms <;> simp only [Clever.Kernel.CoreSem.trap_bind, List.isEmpty_nil, List.isEmpty_cons,
                ↓reduceIte, Bool.false_eq_true] <;> (rw [ev_seqs, heff4, hok3]; exact htr_call)
            | ok r_call =>
              obtain ⟨dv_ret, mouts⟩ := r_call
              rw [hc] at hcall
              -- Compute final answer value `resDV` and write-back outcome
              have hdom1 : ∀ x, (ρ.lookup x).isSome = true → (ρ1.lookup x).isSome = true := fun x hx => by
                rw [((eval_dom_eq cx.prog m').2.2.1 ρ args dvs ms ρ1 hargs_ev).1 x]; exact hx
              have hpres1 : ∀ x, noDollar x = false → ρ1.lookup x = ρ.lookup x := by
                have := (noDollar_envEq_core cx.prog m').2.2.2.2.2.1 ρ ρ args (EnvEq.refl ρ) hndol
                rw [hargs_ev] at this; exact this.2.2.2.1
              have hsc1 : HasScope cx.muts ρ1 := hasScope_of_dom hsc hdom1
              have hfd3 : FreshDollar s3 :=
                freshDollar_of_envRel hnd hnd3 hfd st03.fns.size hρ henv3 hdom1 hpres1
              -- Extract `locals` values and `idxs` values
              obtain ⟨dvs_loc, hloc_rel, hloc_look⟩ :=
                forall2_locals_of_envRel (locals := locals) (by rw [hvis3]; exact hnd3) (by rw [hvis3]; exact henv3)
              have hvs_eq : vs_l = locals.map (·.2) := by
                have h1 := lookup_zip_eq (locals := locals) (by rw [hvis3]; exact hnd3)
                have h2 : Forall2 (fun x v => locals.lookup x = some v) (locals.map (·.1)) vs_l := by
                  rw [hvis3]; simpa [hs4, locals, hvis3] using hvs_l
                exact forall2_unique h2 h1
              have hidxs_vals : ∃ idxKs : List Nat,
                  Forall2 (fun idx k => k < 2 ^ 64 ∧ ev C A idx = .ok (.bv 64 (BitVec.ofNat 64 k))) idxs idxKs := by
                have aux : ∀ (l : List Tm),
                    (∀ idx ∈ l, ∃ k < 2 ^ 64, ev C A idx = .ok (.bv 64 (BitVec.ofNat 64 k))) →
                    ∃ ks : List Nat, Forall2 (fun idx k => k < 2 ^ 64 ∧ ev C A idx = .ok (.bv 64 (BitVec.ofNat 64 k))) l ks := by
                  intro l
                  induction l with
                  | nil => intro _; exact ⟨[], trivial⟩
                  | cons idx l' ihI =>
                    intro hall
                    obtain ⟨k0, hk0, hev0⟩ := hall idx List.mem_cons_self
                    obtain ⟨ks, hks⟩ := ihI (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                    exact ⟨k0 :: ks, ⟨⟨hk0, hev0⟩, hks⟩⟩
                exact aux idxs hidxs_ev
              obtain ⟨idxKs, hidxKs⟩ := hidxs_vals
              let idxVals : List Val := idxKs.map fun k => .bv 64 (BitVec.ofNat 64 k)
              have hidx_evs : Forall2 (fun t v => ev C A t = .ok v) idxs idxVals := by
                have aux : ∀ (l : List Tm) (ks : List Nat),
                    Forall2 (fun idx k => k < 2 ^ 64 ∧ ev C A idx = .ok (.bv 64 (BitVec.ofNat 64 k))) l ks →
                    Forall2 (fun t v => ev C A t = .ok v) l (ks.map fun k => .bv 64 (BitVec.ofNat 64 k)) := by
                  intro l
                  induction l with
                  | nil => intro ks h; cases ks with | nil => trivial | cons _ _ => exact h.elim
                  | cons idx l' ihI =>
                    intro ks h
                    cases ks with
                    | nil => exact h.elim
                    | cons k0 ks' => exact ⟨h.1.2, ihI ks' h.2⟩
                exact aux idxs idxKs hidxKs
              -- Helper to unfold call to join point `j` and run its body
              have hunf_j : ∀ (resVal : Val), ev C A rTT.tm = .ok resVal →
                  ev C A (seqs s4.eff.toList (.call s3.fns.size (tupleTm (vs_l.map (·.tm) ++ rTT.tm :: idxs)))) =
                  ev C (fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals)) bTm := by
                intro resVal hresVal
                rw [ev_seqs, heff4, hok3]
                have hloc_evs : Forall2 (fun t v => ev C A t = .ok v) (vs_l.map (·.tm)) (encs K dvs_loc) := by
                  rw [hvs_eq]
                  have hmap : Forall2 (fun t dv => Rel C K A dv t) (locals.map (·.2)) dvs_loc :=
                    forall2_map_left (f := Prod.snd) (r := fun t dv => Rel C K A dv t) hloc_rel
                  exact forall2_encs hmap
                have hall_evs : Forall2 (fun t v => ev C A t = .ok v)
                    (vs_l.map (·.tm) ++ rTT.tm :: idxs) (encs K dvs_loc ++ resVal :: idxVals) :=
                  forall2_append hloc_evs ⟨hresVal, hidx_evs⟩
                have harg_ev : ev C A (tupleTm (vs_l.map (·.tm) ++ rTT.tm :: idxs)) =
                    .ok (tupV (encs K dvs_loc ++ resVal :: idxVals)) := ev_tupleTm_ok hall_evs
                obtain ⟨-, hsf_j⟩ := hqJ K O (hG.q.sub st03.kf kf4')
                simp only [ev, denWith] at harg_ev ⊢
                rw [harg_ev]; dsimp only [Res.bind]
                rw [Unf.unf (C := C) (sf := sf), hsf_j]; rfl
              -- Common invariants inside `sBody0`
              have hN3 : NC Tot s3 := q3.nc (by
                obtain ⟨n1, -, -⟩ := nc1 (TP.of_step (st2.trans q3.step) hG03.q.tp) hN
                exact ⟨by rw [he2]; exact fun p hp => cb_mono st2.fns.size _ (n1.1 p hp),
                  by rw [hf2]; exact fun t ht => cb_mono st2.fns.size _ (n1.2.1 t ht),
                  by rw [hf2]; exact n1.2.2.1, st2.fns.hw n1.2.2.2⟩)
              have hN_B0 : NC Tot sBody0 := nc_of_mkJoin hN3
              have hnd_B0 : NodupEnv sBody0 := by simp only [NodupEnv, sBody0, env', env'_map_fst, hvis3]; exact hnd3
              have hfd_B0 : FreshDollar sBody0 := by
                have := freshDollar_of_mkJoin (nm := nm) (argT := tupleTy (locals.map (·.2.ty) ++ extraTys)) (retT := k.resTy) (n := nArg) hfd3
                simpa [sBody0, sPush, env', locals, hvis3] using this
              obtain ⟨hqB, -⟩ := hqJ K O (hG.q.sub st03.kf kf4')
              have hGP_B : GP C Tot sf cx.prog (s3.fns.size :: O) sBody0 inner K M :=
                ⟨hqB, by
                  have hc4 := hG.call.of_fp kf4'.fns
                  have huf : inner.userFns = s4.userFns := by rw [hs4]
                  intro g' i' hgi' m'' hm''
                  exact hc4 g' i' (by rw [← huf]; exact hgi') m'' hm'', hG.dok, hG.hok⟩
              have hcb_extras : ∀ x ∈ extras, cbelow sBody0.fns.size x.tm = true := by
                intro x hx
                obtain ⟨⟨T, jj⟩, -, rfl⟩ := List.mem_map.1 hx
                exact proj_cb_var0 _ _ _
              have hcb_res : cbelow sBody0.fns.size (extras.headD rTT).tm = true := by
                simp only [extras, extraTys, List.zipIdx_cons, List.map_cons, List.headD_cons]
                exact proj_cb_var0 _ _ _
              have hcb_idxTms : ∀ t ∈ (extras.drop 1).map (·.tm), cbelow sBody0.fns.size t = true := by
                intro t ht
                obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
                exact hcb_extras x (List.mem_of_mem_drop hx)
              have hdv_loc_len : (encs K dvs_loc).length = locals.length := by
                rw [encs_length, ← hloc_rel.length]
              have hidx_len : idxVals.length = idxs.length := by
                simp [idxVals, ← hidxKs.length]
              have hExtraLen : ∀ (resVal : Val), (resVal :: idxVals).length = extraTys.length := by
                intro _; simp [extraTys, hidx_len]
              have hEnvB0 : ∀ (resVal : Val),
                  EnvRel C K (fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals)) ρ1 sBody0.env := by
                intro resVal
                have hTys : Forall2 (fun p dv => TyOK K p.2.ty dv) locals dvs_loc := by
                  have aux : ∀ (ls0 : List (String × TT)) (ds : List DV),
                      Forall2 (fun p dv => Rel C K A dv p.2) ls0 ds → Forall2 (fun p dv => TyOK K p.2.ty dv) ls0 ds := by
                    intro ls0
                    induction ls0 with
                    | nil => intro ds h; cases ds with | nil => trivial | cons _ _ => exact h.elim
                    | cons _ _ ihL => intro ds h; cases ds with | nil => exact h.elim | cons _ _ => exact ⟨h.1.2, ihL _ h.2⟩
                  exact aux locals dvs_loc hloc_rel
                have hDom : ∀ x, (ρ1.lookup x).isSome = true → x ∈ locals.map (·.1) := by
                  intro x hx; rw [hvis3]; exact env_mem_map_iff_lookup.2 (by rw [← envRel_dom_iff henv3]; exact hx)
                have h1 := envRel_of_mkJoin (C := C) (K := K) (ρ := ρ1) (locals := locals) (dvs := dvs_loc) (extraVs := resVal :: idxVals)
                  (by rw [hvis3]; exact hnd3) hTys hloc_look hDom
                have hn_eq : nArg = locals.length + (resVal :: idxVals).length := by
                  simp [nArg, extraTys, hidx_len]
                rw [show sBody0.env = env' from rfl]
                simpa only [env', hn_eq] using h1
              have hResEv : ∀ (resVal : Val),
                  ev C (fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals)) (extras.headD rTT).tm = .ok resVal := by
                intro resVal
                have h0 := extras_rel_get (C := C) (K := K) (A := fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals))
                  (extraTys := extraTys) (extraVals := resVal :: idxVals) (localsLen := locals.length)
                  (dvsLen := dvs_loc.length) (dvsVals := encs K dvs_loc) hdv_loc_len (hExtraLen resVal) rfl 0 (by simp [extraTys])
                have hn_eq : nArg = locals.length + (idxs.length + 1) := by simp [nArg, extraTys]
                simpa [extras, extraTys, hn_eq] using h0
              have hIdxEv_j : ∀ (resVal : Val) (sidx : Nat) (hs : sidx < idxs.length),
                  ev C (fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals)) (((extras.drop 1).map (·.tm)).getD sidx (u64 0)) =
                  ev C A (idxs.getD sidx (u64 0)) := by
                intro resVal sidx hs
                have h1 := extras_rel_get (C := C) (K := K) (A := fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals))
                  (extraTys := extraTys) (extraVals := resVal :: idxVals) (localsLen := locals.length)
                  (dvsLen := dvs_loc.length) (dvsVals := encs K dvs_loc) hdv_loc_len (hExtraLen resVal) rfl (sidx + 1) (by simp [extraTys, hs])
                have hn_eq : nArg = locals.length + (idxs.length + 1) := by simp [nArg, extraTys]
                have hs1 : sidx + 1 < extras.length := by simp [extras, extraTys, List.length_zipIdx, hs]
                have hgetL : ((extras.drop 1).map (·.tm)).getD sidx (u64 0) = (extras[sidx + 1]'hs1).tm := by
                  have hlt : sidx < ((extras.drop 1).map (·.tm)).length := by rw [hidxTms_len]; exact hs
                  simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some,
                    List.getElem_map, List.getElem_drop, Nat.add_comm 1 sidx]
                rw [hgetL]
                have h1' : ev C (fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals)) (extras[sidx + 1]'hs1).tm =
                    .ok (idxVals[sidx]'(by omega)) := by
                  simpa [extras, extraTys, hn_eq] using h1
                rw [h1']
                have hgetR : idxs.getD sidx (u64 0) = idxs[sidx]'hs := by
                  simp [List.getD, List.getElem?_eq_getElem hs]
                rw [hgetR]
                have aux : ∀ (l : List Tm) (ks : List Nat)
                    (hf : Forall2 (fun idx k => k < 2 ^ 64 ∧ ev C A idx = .ok (.bv 64 (BitVec.ofNat 64 k))) l ks)
                    (j : Nat) (hj : j < l.length),
                      Res.ok ((ks.map fun k => Val.bv 64 (BitVec.ofNat 64 k))[j]'(by simp [← hf.length, hj])) = ev C A (l[j]'hj) := by
                  intro l
                  induction l with
                  | nil => intro _ _ j hj; simp at hj
                  | cons idx l' ihI =>
                    intro ks hf j hj
                    cases ks with
                    | nil => exact hf.elim
                    | cons k0 ks' =>
                      cases j with
                      | zero => exact hf.1.2.symm
                      | succ j' => exact ihI ks' hf.2 j' (by simp at hj; omega)
                exact aux idxs idxKs hidxKs sidx hs
              have hSlots_j : ∀ (resVal : Val),
                  Forall2 (SlotRel C (fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals)) ((extras.drop 1).map (·.tm))) muts ms := by
                intro resVal
                have hsub : ∀ {ms1 : List (PlacePath × CTy)} {ms2 : List CoreSem.MutSlot},
                    Forall2 (SlotRel C A idxs) ms1 ms2 →
                    Forall2 (SlotRel C (fun _ => tupV (encs K dvs_loc ++ resVal :: idxVals)) ((extras.drop 1).map (·.tm))) ms1 ms2 := by
                  intro ms1
                  induction ms1 with
                  | nil => intro ms2 h; cases ms2 with | nil => trivial | cons _ _ => exact h.elim
                  | cons m0 ms1' ihS =>
                    intro ms2 h
                    cases ms2 with
                    | nil => exact h.elim
                    | cons sl0 ms2' =>
                      refine ⟨?_, ihS h.2⟩
                      rcases h.1 with ⟨x, h1, h2, h3⟩ | ⟨x, sidx, kv0, h1, h2, h3, h4, h5, h6⟩
                      · exact .inl ⟨x, h1, h2, h3⟩
                      · exact .inr ⟨x, sidx, kv0, h1, h2, h3, h4, by rw [hidxTms_len]; exact h5, by rw [hIdxEv_j resVal sidx h5]; exact h6⟩
                exact hsub hslots
              -- Note `CoreSem.callFnMut` ensures `hasTy cx.prog f.ret dv_ret = true`!
              have hty_ret : CoreSem.hasTy cx.prog f.ret dv_ret = true := by
                cases m' with
                | zero => simp [CoreSem.callFnMut] at hc
                | succ m'' =>
                  simp only [CoreSem.callFnMut, hfp] at hc
                  cases hfb : f.body with
                  | none => simp [hfb] at hc
                  | some bd =>
                    simp only [hfb] at hc
                    split at hc
                    · simp at hc
                    · cases hcr : CoreSem.checkReqs m'' cx.prog (CoreSem.bindArgs f.params dvs []) f.requires with
                      | err => simp [hcr] at hc
                      | trap => simp [hcr] at hc
                      | ok ρc =>
                        simp only [hcr, Clever.Kernel.CoreSem.ok_bind] at hc
                        cases heb : CoreSem.evalK m'' cx.prog ρc bd with
                        | err => simp [heb] at hc
                        | trap => simp [heb] at hc
                        | ok ob =>
                          simp only [heb, Clever.Kernel.CoreSem.ok_bind] at hc
                          cases ob with
                          | brk _ => simp at hc
                          | val dv' ρ' | ret dv' ρ' =>
                            dsimp only at hc
                            cases hrm : CoreSem.readMutOuts cx.prog ρ' (f.params.filter (·.mode == .refMut)) with
                            | none => simp [hrm] at hc
                            | some mvs' =>
                              simp only [hrm] at hc
                              split at hc
                              · rename_i ht; cases hc; exact ht
                              · simp at hc
              have hRetTyOK : TyOK K retT dv_ret :=
                tyOf_tyok' (KPre.of_kf (kfJ.trans kf4') hG.q.kpre) hty_ret hretT
              -- Case split on `ms.isEmpty`
              by_cases hmse : ms.isEmpty = true
              · simp only [hmse, ↓reduceIte, Clever.Kernel.CoreSem.ok_bind]
                have hms_nil : ms = [] := List.isEmpty_iff.1 hmse
                subst hms_nil
                have hmuts_nil : muts = [] := by cases muts with | nil => rfl | cons _ _ => exact hslots.elim
                by_cases hme : mouts.isEmpty = true
                · simp only [hme, ↓reduceIte, pure, Clever.Kernel.CoreSem.pure_ok] at hcall ⊢
                  rw [hunf_j (enc K dv_ret) (by rw [hev_call]; exact hcall.1)]
                  have hB1 := outB1 K (fun _ => tupV (encs K dvs_loc ++ enc K dv_ret :: idxVals)) (s3.fns.size :: O)
                    ρ1 [] [] [enc K dv_ret] hN_B0 (hGP_B.mono (Nat.zero_le M) |>.sub (KF.refl sBody0) kfB2)
                    hcb_res hcb_idxTms (hEnvB0 (enc K dv_ret)) rfl (by simp [hmuts_nil]) (hResEv (enc K dv_ret))
                    (hSlots_j (enc K dv_ret)) (fun j hj => by simp at hj)
                  have hms_eq : mouts = [] := List.isEmpty_iff.1 hme
                  subst hms_eq
                  have hN_B1 := ncB1 (TP.of_fp kfB2.fns hGP_B.q.tp) hN_B0 hcb_res hcb_idxTms
                  have hnd_B1 := hndB1 hnd_B0
                  have hfd_B1 : FreshDollar sB1 :=
                    freshDollar_of_envRel hnd_B0 hnd_B1 hfd_B0 stB1.fns.size
                      (hEnvB0 (enc K dv_ret)) hB1.2 (fun _ h => h) (fun _ _ => rfl)
                  have hproj0 : ev C (fun _ => tupV (encs K dvs_loc ++ enc K dv_ret :: idxVals))
                      (proj (muts.length + 1) 0 (extras.headD rTT).tm) = .ok (enc K dv_ret) := by
                    simp only [hmuts_nil, List.length_nil, Nat.zero_add, proj]
                    exact hResEv (enc K dv_ret)
                  have hcb_p0 : cbelow sB1.fns.size (proj (muts.length + 1) 0 (extras.headD rTT).tm) = true :=
                    proj_cb _ _ _ _ (cb_mono stB1.fns.size _ hcb_res)
                  exact hkvSem _ sB1 inner bTm hkv_ok (fun _ => tupV (encs K dvs_loc ++ enc K dv_ret :: idxVals)) ρ1
                    (s3.fns.size :: O) hN_B1 hnd_B1 hfd_B1
                    (Nat.le_trans st03.fns.size (Nat.le_trans (by simp [sBody0, sPush]) stB1.fns.size))
                    hcb_p0 (hGP_B.sub stB1.kf (KF.refl inner)) hB1.2 hsc1 hB1.1 dv_ret ⟨hproj0, hRetTyOK⟩
                · simp only [hme, Bool.false_eq_true, ↓reduceIte]; trivial
              · simp only [hmse, Bool.false_eq_true, ↓reduceIte, Clever.Kernel.CoreSem.ok_bind]
                have hms_ne : ms ≠ [] := fun h => by simp [h] at hmse
                have hmuts_len : muts.length = ms.length := hslots.length
                have hwm_len : ∀ ms0 mvs0 ρ0, CoreSem.writeMuts cx.prog ρ0 ms0 mvs0 ≠ .err → ms0.length = mvs0.length := by
                  intro ms0
                  induction ms0 with
                  | nil => intro mvs0 ρ0 hne; cases mvs0 with | nil => rfl | cons _ _ => exact absurd rfl hne
                  | cons sl0 ms0' ihW =>
                    intro mvs0 ρ0 hne
                    cases mvs0 with
                    | nil => cases sl0 <;> exact absurd rfl hne
                    | cons mv0 mvs0' =>
                      cases sl0 with
                      | var ty x =>
                        simp only [CoreSem.writeMuts] at hne
                        by_cases ht : CoreSem.hasTy cx.prog ty mv0 = true
                        · simp only [ht, ↓reduceIte] at hne; simp [ihW mvs0' _ hne]
                        · simp only [ht, ↓reduceIte] at hne; exact absurd rfl hne
                      | index x k =>
                        simp only [CoreSem.writeMuts] at hne
                        by_cases hlen : (ms0'.length != mvs0'.length) = true
                        · simp [hlen] at hne
                        · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen; simp [hlen]
                have hres_pack : ∀ (hmouts_len : mouts.length = ms.length),
                    let allVals := enc K dv_ret :: encs K mouts
                    mouts.isEmpty = false ∧ allVals.length = muts.length + 1 ∧
                    ev C A rTT.tm = .ok (tupV allVals) ∧
                    (∀ (j : Nat) (hj : j < mouts.length), ∃ hlt : 0 + j + 1 < allVals.length,
                      allVals[0 + j + 1]'hlt = enc K (mouts[j]'hj)) := by
                  intro hmouts_len
                  have hne_mo : mouts.isEmpty = false := by
                    cases mouts with
                    | nil => cases ms with | nil => exact absurd rfl hms_ne | cons _ _ => simp at hmouts_len
                    | cons _ _ => rfl
                  simp only [hne_mo, Bool.false_eq_true, ↓reduceIte] at hcall
                  refine ⟨hne_mo, by simp [encs_length, hmouts_len, hmuts_len],
                    by rw [hev_call]; simpa [enc, encs] using hcall.1, fun j hj => ?_⟩
                  refine ⟨by simp [encs_length, hj], ?_⟩
                  simp only [Nat.zero_add, List.getElem_cons_succ]
                  have hget : (encs K mouts)[j]'(by rw [encs_length]; exact hj) = enc K (mouts[j]'hj) := by
                    have := encs_getElem? K mouts j
                    rw [List.getElem?_eq_getElem (by rw [encs_length]; exact hj),
                        List.getElem?_eq_getElem hj] at this
                    exact Option.some.inj this
                  exact hget
                cases hwm : CoreSem.writeMuts cx.prog ρ1 ms mouts with
                | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                | trap =>
                  simp only [Clever.Kernel.CoreSem.trap_bind]
                  have hmouts_len : mouts.length = ms.length := (hwm_len ms mouts ρ1 (by rw [hwm]; intro h; cases h)).symm
                  obtain ⟨-, hall_len, hres_ev, hvals_get⟩ := hres_pack hmouts_len
                  let allVals := enc K dv_ret :: encs K mouts
                  rw [hunf_j (tupV allVals) hres_ev]
                  have hB1 := outB1 K (fun _ => tupV (encs K dvs_loc ++ tupV allVals :: idxVals)) (s3.fns.size :: O)
                    ρ1 ms mouts allVals hN_B0 (hGP_B.mono (Nat.zero_le M) |>.sub (KF.refl sBody0) kfB2)
                    hcb_res hcb_idxTms (hEnvB0 (tupV allVals)) rfl hall_len (hResEv (tupV allVals))
                    (hSlots_j (tupV allVals)) hvals_get
                  rw [hwm] at hB1
                  exact htrB2 (fun _ => tupV (encs K dvs_loc ++ tupV allVals :: idxVals)) hB1
                | ok ρ2 =>
                  simp only [Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok]
                  have hmouts_len : mouts.length = ms.length := (hwm_len ms mouts ρ1 (by rw [hwm]; intro h; cases h)).symm
                  obtain ⟨-, hall_len, hres_ev, hvals_get⟩ := hres_pack hmouts_len
                  let allVals := enc K dv_ret :: encs K mouts
                  rw [hunf_j (tupV allVals) hres_ev]
                  have hB1 := outB1 K (fun _ => tupV (encs K dvs_loc ++ tupV allVals :: idxVals)) (s3.fns.size :: O)
                    ρ1 ms mouts allVals hN_B0 (hGP_B.mono (Nat.zero_le M) |>.sub (KF.refl sBody0) kfB2)
                    hcb_res hcb_idxTms (hEnvB0 (tupV allVals)) rfl hall_len (hResEv (tupV allVals))
                    (hSlots_j (tupV allVals)) hvals_get
                  rw [hwm] at hB1
                  have hN_B1 := ncB1 (TP.of_fp kfB2.fns hGP_B.q.tp) hN_B0 hcb_res hcb_idxTms
                  have hnd_B1 := hndB1 hnd_B0
                  have hdom_wm : ∀ x, (ρ1.lookup x).isSome = true → (ρ2.lookup x).isSome = true := fun x hx =>
                    HasScope.writeMuts (dom := [x]) hwm (fun y hy => by rw [List.mem_singleton.1 hy]; exact hx) x List.mem_cons_self
                  have hms_nd : ∀ m0 ∈ ms, match m0 with | .var _ x | .index x _ => noDollar x = true := by
                    clear hwm_len hres_pack hB1 hdom_wm
                    have aux : ∀ ms1 ms2, Forall2 (SlotRel C A idxs) ms1 ms2 →
                        ∀ m0 ∈ ms2, match m0 with | .var _ x | .index x _ => noDollar x = true := by
                      intro ms1
                      induction ms1 with
                      | nil => intro ms2 h; cases ms2 with | nil => intro _ hm; cases hm | cons _ _ => exact h.elim
                      | cons _ ms1' ihS =>
                        intro ms2 h
                        cases ms2 with
                        | nil => exact h.elim
                        | cons sl0 ms2' =>
                          intro m0 hm0
                          rcases List.mem_cons.1 hm0 with rfl | hm0
                          · rcases h.1 with ⟨x, -, rfl, hnd0⟩ | ⟨x, -, -, -, rfl, hnd0, -, -, -⟩ <;> exact hnd0
                          · exact ihS ms2' h.2 m0 hm0
                    exact aux muts ms hslots
                  have hpres_wm : ∀ x, noDollar x = false → ρ2.lookup x = ρ1.lookup x := by
                    have h1 := writeMuts_envEq (p := cx.prog) ms mouts ρ1 ρ1 hms_nd (EnvEq.refl ρ1)
                    rw [hwm] at h1; exact h1.2
                  have hfd_B1 : FreshDollar sB1 :=
                    freshDollar_of_envRel hnd_B0 hnd_B1 hfd_B0 stB1.fns.size
                      (hEnvB0 (tupV allVals)) hB1.2 hdom_wm hpres_wm
                  have hsc2 : HasScope cx.muts ρ2 := HasScope.writeMuts hwm hsc1
                  have hproj0 : ev C (fun _ => tupV (encs K dvs_loc ++ tupV allVals :: idxVals))
                      (proj (muts.length + 1) 0 (extras.headD rTT).tm) = .ok (enc K dv_ret) := by
                    have := ev_proj (C := C) (A := fun _ => tupV (encs K dvs_loc ++ tupV allVals :: idxVals))
                      allVals 0 (extras.headD rTT).tm (by simp [allVals]) (hResEv (tupV allVals))
                    rw [hall_len] at this; exact this
                  have hcb_p0 : cbelow sB1.fns.size (proj (muts.length + 1) 0 (extras.headD rTT).tm) = true :=
                    proj_cb _ _ _ _ (cb_mono stB1.fns.size _ hcb_res)
                  exact hkvSem _ sB1 inner bTm hkv_ok (fun _ => tupV (encs K dvs_loc ++ tupV allVals :: idxVals)) ρ2
                    (s3.fns.size :: O) hN_B1 hnd_B1 hfd_B1
                    (Nat.le_trans st03.fns.size (Nat.le_trans (by simp [sBody0, sPush]) stB1.fns.size))
                    hcb_p0 (hGP_B.sub stB1.kf (KF.refl inner)) hB1.2 hsc2 hB1.1 dv_ret ⟨hproj0, hRetTyOK⟩

/-- Pick the first arm whose condition evaluates to `true` under `A` (walking `arms` from head to tail). -/
def pickCond (C : Nat → Val → Res) (A : Env) : List (Tm × Expr) → Option Expr
  | [] => none
  | (c, b) :: rest => if ev C A c == .ok (.bool true) then some b else pickCond C A rest

private theorem pickCond_append (A : Env) (l1 l2 : List (Tm × Expr)) :
    pickCond C A (l1 ++ l2) = match pickCond C A l1 with | some b => some b | none => pickCond C A l2 := by
  induction l1 with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c, b⟩
    simp only [List.cons_append, pickCond]
    split
    · rfl
    · exact ih

theorem checkLocalTys_ok : ∀ {expected : List (String × RTy)} {s s' : St} {u : Unit},
    checkLocalTys expected s = .ok (u, s') →
    s' = s ∧ ∀ p ∈ expected, ∃ v, s.env.lookup p.1 = some v ∧ v.ty = p.2
  | [], _, _, _, h => by
    simp only [checkLocalTys] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, by simp⟩
  | (x, T) :: rest, s, s', u, h => by
    simp only [checkLocalTys] at h
    obtain ⟨v, s1, hlu, h1⟩ := bind_ok h
    obtain ⟨rfl, hlu⟩ := lookupVar_ok hlu
    by_cases hne : (v.ty != T) = true
    · simp only [hne, ↓reduceIte] at h1
      obtain ⟨_, _, ht, _⟩ := bind_ok h1; exact absurd ht throw_ne
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
      have hty : v.ty = T := by simpa using hne
      obtain ⟨rfl, hrest⟩ := checkLocalTys_ok h1
      refine ⟨rfl, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨v, hlu, hty⟩
      · exact hrest p hp

theorem envRel_restoreScope_dom {K : List CTy} {A : Env} {ρ0 ρ1 : VEnv} {env0 env1 : List (String × TT)}
    (hdom0 : ∀ x, (ρ0.lookup x).isSome = (env0.lookup x).isSome)
    (h1 : EnvRel C K A ρ1 env1)
    (hdom : ∀ x, (ρ0.lookup x).isSome = true → (ρ1.lookup x).isSome = true) :
    EnvRel C K A (CoreSem.restore ρ0 ρ1) (env1.filter fun (n, _) => (env0.map (·.1)).contains n) := by
  intro x
  rw [lookup_restore, lookup_filter_contains]
  have h0x := hdom0 x
  have h1x := h1 x
  cases hl0 : ρ0.lookup x with
  | none =>
    rw [hl0] at h0x
    have hne0 : (env0.lookup x).isSome = false := h0x.symm
    have hnc : (env0.map (·.1)).contains x = false := by
      cases hc : (env0.map (·.1)).contains x
      · rfl
      · have := env_mem_map_iff_lookup.1 (List.contains_iff_mem.1 hc)
        rw [this] at hne0; cases hne0
    simp only [hnc, Bool.false_eq_true, ↓reduceIte]
  | some v0 =>
    rw [hl0] at h0x
    have hc : (env0.map (·.1)).contains x = true := List.contains_iff_mem.2 (env_mem_map_iff_lookup.2 h0x.symm)
    simp only [hc, ↓reduceIte]
    have h1some : (ρ1.lookup x).isSome = true := hdom x (by simp [hl0])
    cases hl1 : ρ1.lookup x with
    | none => rw [hl1] at h1some; cases h1some
    | some v1 =>
      rw [hl1] at h1x
      cases he1 : env1.lookup x with
      | none => rw [he1] at h1x; exact h1x.elim
      | some t1 => rw [he1] at h1x; exact h1x

/-- Soundness of `branchesK` (both when `conts ≥ 2` via `mkJoin` and when `conts < 2` inline). -/
theorem branchesK_ok {n : Nat} [Unf C sf] (ih : All C Tot sf G n) {cx : Ctx}
    (hP : FragG cx.prog G) (hcx : CtxOK cx) {k : K} {T : RTy}
    {arms : List (Tm × Expr)} {dflt : Option Expr} {kv : TT → M Tm}
    (harms_f : ∀ p ∈ arms, fragKE G p.2 = true ∧ noDollarE p.2 = true)
    (hdflt_f : ∀ d, dflt = some d → fragKE G d = true ∧ noDollarE d = true)
    (hkS : KStruct C Tot sf cx k) (hkvS : KvStruct C Tot sf cx kv)
    {s s' : St} {t : Tm}
    (h : branchesK (n + 1) cx k T arms dflt kv s = .ok (t, s')) :
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    (∀ A c b, arms = [(c, b)] → ev C A c = .trap → ev C A t = .trap) ∧
    ∀ K M brkNames RVal RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      KvSem C Tot sf cx K M s.fns.size kv RVal →
      ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true →
        (∀ p ∈ arms, ∃ bv : Bool, ev C A p.1 = .ok (.bool bv)) →
        ∀ m ≤ M,
        match pickCond C A arms with
        | some b => OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ ρ') x) RRet RBrk
            (CoreSem.evalK m cx.prog ρ b) (ev C A t)
        | none =>
          match dflt with
          | some d => OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ ρ') x) RRet RBrk
              (CoreSem.evalK m cx.prog ρ d) (ev C A t)
          | none => ev C A t = .trap := by
  simp only [branchesK] at h
  obtain ⟨saved, s0, hg0, h1⟩ := bind_ok h
  obtain ⟨hsaved, hs0⟩ := get_ok hg0; rw [hsaved, hs0] at h1
  let names := s.env.map (·.1)
  let bodies := arms.map (·.2) ++ dflt.toList
  let conts := (bodies.filter fun b => !exprExits b).length
  -- Factor the post-`kv'` body of `branchesK` once for both `conts ≥ 2` and `conts < 2`
  have hbody_gen : ∀ (kv' : TT → M Tm) (s1 : St),
      KF s s1 → GS C Tot sf cx.prog s s1 → s1.env = s.env → s1.eff = s.eff →
      KvStruct C Tot sf cx kv' →
      (∀ K M RVal, KvSem C Tot sf cx K M s.fns.size kv RVal →
        ∀ A ρ_s O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s1 K M →
          EnvRel C K A ρ_s s.env → HasScope cx.muts ρ_s →
          KvSem C Tot sf cx K M s1.fns.size kv'
            (fun dv ρ' x => (∀ z, (ρ_s.lookup z).isSome = true → (ρ'.lookup z).isSome = true) →
              RVal dv (CoreSem.restore ρ_s ρ') x)) →
      (do
        let pre := (← get).eff
        let one (b : Expr) : M Tm := do
          modify fun st => { st with env := s.env, eff := #[] }
          exprK n cx k b kv'
        let mut out ← match dflt with
          | some d => one d
          | none => pure (.trap k.resTy)
        for (c, b) in arms.reverse do
          out := .ite c (← one b) out
        modify fun st => { st with eff := #[] }
        pure (seqs pre.toList out) : M Tm) s1 = .ok (t, s') →
      KF s s' ∧ GS C Tot sf cx.prog s s' ∧
      (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
      (∀ A c b, arms = [(c, b)] → ev C A c = .trap → ev C A t = .trap) ∧
      ∀ K M brkNames RVal RRet RBrk,
        KSem C Tot sf cx K M k brkNames RRet RBrk →
        KvSem C Tot sf cx K M s.fns.size kv RVal →
        ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s' K M →
          EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
          allOk C A s.eff.toList = true →
          (∀ p ∈ arms, ∃ bv : Bool, ev C A p.1 = .ok (.bool bv)) →
          ∀ m ≤ M,
          match pickCond C A arms with
          | some b => OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ ρ') x) RRet RBrk
              (CoreSem.evalK m cx.prog ρ b) (ev C A t)
          | none =>
            match dflt with
            | some d => OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ ρ') x) RRet RBrk
                (CoreSem.evalK m cx.prog ρ d) (ev C A t)
            | none => ev C A t = .trap := by
    intro kv' s1 kf01 gs01 hs1_env hs1_eff hkv'S hkv'Sem h2
    obtain ⟨pre, s1a, hg1, h3⟩ := bind_ok h2
    obtain ⟨hpre, hs1a⟩ := get_ok hg1; rw [hpre, hs1a] at h3
    -- Helper for `one b`
    have hone_ok : ∀ (b : Expr) (sa sb : St) (tb : Tm),
        fragKE G b = true → noDollarE b = true →
        (do modify fun st => { st with env := s.env, eff := #[] }; exprK n cx k b kv' : M Tm) sa = .ok (tb, sb) →
        KF sa sb ∧ GS C Tot sf cx.prog sa sb ∧
        ∀ K M brkNames RVal RRet RBrk,
          KSem C Tot sf cx K M k brkNames RRet RBrk →
          KvSem C Tot sf cx K M s.fns.size kv RVal →
          ∀ A ρ_s O, NC Tot s → NodupEnv s → FreshDollar s →
            s1.fns.size ≤ sa.fns.size →
            GP C Tot sf cx.prog O s s1 K M → GP C Tot sf cx.prog O sa sb K M →
            EnvRel C K A ρ_s s.env → HasScope cx.muts ρ_s → HasScope brkNames ρ_s →
            ∀ m ≤ M, OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ_s ρ') x) RRet RBrk
              (CoreSem.evalK m cx.prog ρ_s b) (ev C A tb) := by
      intro b sa sb tb hfb hnb hb
      obtain ⟨_, sa1, hm1, hex⟩ := bind_ok hb
      have hsa1 := modify_ok hm1; subst hsa1
      obtain ⟨kfb, gsb, -, outb⟩ := ih.ek cx b hP hcx hfb hnb k kv' _ sb tb hkS hkv'S hex
      have kfm : KF sa { sa with env := s.env, eff := #[] } := KF.of_eq rfl rfl rfl
      refine ⟨kfm.trans kfb, GS.transK kfm kfb (GS.of_eq rfl) gsb, ?_⟩
      intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ_s O hN hnd hfd hFsa hG1 hGab hρs hscs hscb m hm
      have hkv'Sem0 := hkv'Sem K M RVal hkvSem A ρ_s O hN hnd hfd hG1 hρs hscs
      have hkv'Sem_sa : KvSem C Tot sf cx K M sa.fns.size kv'
          (fun dv ρ' x => (∀ z, (ρ_s.lookup z).isSome = true → (ρ'.lookup z).isSome = true) →
            RVal dv (CoreSem.restore ρ_s ρ') x) :=
        fun v s0 s0' t0 h0 Aa ρa Oa hNa hnda hfda hF0 =>
          hkv'Sem0 v s0 s0' t0 h0 Aa ρa Oa hNa hnda hfda (Nat.le_trans hFsa hF0)
      have hN_sa1 : NC Tot { sa with env := s.env, eff := #[] } :=
        ⟨fun p hp => cb_mono (Nat.le_trans kf01.fns.size hFsa) _ (hN.1 p hp), by simp, by simp, hGab.q.hw⟩
      have hfd_sa1 : FreshDollar { sa with env := s.env, eff := #[] } :=
        fun p hp => dollarKeyOK_mono (Nat.le_trans kf01.fns.size hFsa) (.inr (Nat.le_refl _)) (hfd p hp)
      have o := outb K M brkNames
        (fun dv ρ' x => (∀ z, (ρ_s.lookup z).isSome = true → (ρ'.lookup z).isSome = true) →
          RVal dv (CoreSem.restore ρ_s ρ') x) RRet RBrk
        hkSem hkv'Sem_sa A ρ_s O hN_sa1 hnd hfd_sa1 (hGab.sub kfm (KF.refl sb))
        hρs hscs hscb rfl m hm
      cases hev : CoreSem.evalK m cx.prog ρ_s b with
      | err => trivial
      | trap => rw [hev] at o; exact o
      | ok ob =>
        rw [hev] at o
        cases ob with
        | val dv ρ' => exact o (fun z hz => by rw [(evalK_dom_core cx.prog m).1 ρ_s b (.val dv ρ') hev z]; exact hz)
        | ret dv ρ' => exact o
        | brk ρ' => exact o
    -- Loop over `arms.reverse`
    have hloop_gen : ∀ (rev : List (Tm × Expr)) (o0 : Tm) (sa sb : St) (ores : Tm),
        (∀ p ∈ rev, fragKE G p.2 = true ∧ noDollarE p.2 = true) →
        ForIn.forIn (m := M) rev o0
          (fun (x : Tm × Expr) acc => do
            let tb ← (do modify fun st => { st with env := s.env, eff := #[] }; exprK n cx k x.2 kv' : M Tm)
            pure (ForInStep.yield (.ite x.1 tb acc))) sa = .ok (ores, sb) →
        KF sa sb ∧ GS C Tot sf cx.prog sa sb ∧
        (∀ A c b, rev = [(c, b)] → ev C A c = .trap → ev C A ores = .trap) ∧
        ∀ K M brkNames RVal RRet RBrk,
          KSem C Tot sf cx K M k brkNames RRet RBrk →
          KvSem C Tot sf cx K M s.fns.size kv RVal →
          ∀ A ρ_s O, NC Tot s → NodupEnv s → FreshDollar s →
            s1.fns.size ≤ sa.fns.size →
            GP C Tot sf cx.prog O s s1 K M → GP C Tot sf cx.prog O sa sb K M →
            EnvRel C K A ρ_s s.env → HasScope cx.muts ρ_s → HasScope brkNames ρ_s →
            (∀ p ∈ rev, ∃ bv : Bool, ev C A p.1 = .ok (.bool bv)) →
            ∀ m ≤ M,
            match pickCond C A rev.reverse with
            | some b => OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ_s ρ') x) RRet RBrk
                (CoreSem.evalK m cx.prog ρ_s b) (ev C A ores)
            | none => ev C A ores = ev C A o0 := by
      intro rev
      induction rev with
      | nil =>
        intro o0 sa sb ores _ hl
        simp only [List.forIn_nil] at hl
        obtain ⟨rfl, rfl⟩ := pure_ok hl
        refine ⟨KF.refl _, GS.refl _, (fun _ _ _ h => by cases h),
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
      | cons p rest ihR =>
        intro o0 sa sb ores hrev hl
        rcases p with ⟨c, b⟩
        rw [List.forIn_cons] at hl
        obtain ⟨stepR, sa1, hst, hrest⟩ := bind_ok hl
        obtain ⟨tb, sa1a, htb, hp⟩ := bind_ok hst
        obtain ⟨rfl, rfl⟩ := pure_ok hp
        dsimp only at hrest
        obtain ⟨hfb, hnb⟩ := hrev (c, b) List.mem_cons_self
        obtain ⟨kfa, gsa, outa⟩ := hone_ok b sa sa1 tb hfb hnb htb
        obtain ⟨kfb, gsb, -, outb⟩ := ihR (.ite c tb o0) sa1 sb ores
          (fun q hq => hrev q (List.mem_cons_of_mem _ hq)) hrest
        refine ⟨kfa.trans kfb, GS.transK kfa kfb gsa gsb, fun A c' b' heq htr => ?_, ?_⟩
        · cases heq
          simp only [List.forIn_nil] at hrest
          obtain ⟨rfl, -⟩ := pure_ok hrest
          exact ev_ite_trap htr
        · intro K M brkNames RVal RRet RBrk hkSem hkvSem A ρ_s O hN hnd hfd hFsa hG1 hGab hρs hscs hscb hconds m hm
          have hFsa1 : s1.fns.size ≤ sa1.fns.size := Nat.le_trans hFsa kfa.fns.size
          have ob := outb K M brkNames RVal RRet RBrk hkSem hkvSem A ρ_s O hN hnd hfd hFsa1 hG1
            (hGab.sub kfa (KF.refl sb)) hρs hscs hscb (fun q hq => hconds q (List.mem_cons_of_mem _ hq)) m hm
          simp only [List.reverse_cons, pickCond_append]
          cases hpc : pickCond C A rest.reverse with
          | some b' => rw [hpc] at ob; exact ob
          | none =>
            rw [hpc] at ob
            rw [ob]
            obtain ⟨bv, hbv⟩ := hconds (c, b) List.mem_cons_self
            have hite_ev : ev C A (.ite c tb o0) = if bv then ev C A tb else ev C A o0 := by
              simp only [ev, denWith] at hbv ⊢; rw [hbv]; cases bv <;> rfl
            cases bv with
            | true =>
              have hpc1 : pickCond C A [(c, b)] = some b := by simp [pickCond, hbv]
              rw [hpc1, hite_ev]; simp only [↓reduceIte]
              exact outa K M brkNames RVal RRet RBrk hkSem hkvSem A ρ_s O hN hnd hfd hFsa hG1
                (hGab.sub (KF.refl sa) kfb) hρs hscs hscb m hm
            | false =>
              have hpc1 : pickCond C A [(c, b)] = none := by simp [pickCond, hbv]
              rw [hpc1, hite_ev]; rfl
    -- Finish after matching `dflt`
    have hfinish : ∀ (out0 : Tm) (s2 : St) (kf12 : KF s1 s2) (gs12 : GS C Tot sf cx.prog s1 s2),
        (∀ K M brkNames RVal RRet RBrk,
          KSem C Tot sf cx K M k brkNames RRet RBrk →
          KvSem C Tot sf cx K M s.fns.size kv RVal →
          ∀ A ρ_s O, NC Tot s → NodupEnv s → FreshDollar s →
            GP C Tot sf cx.prog O s s1 K M → GP C Tot sf cx.prog O s1 s2 K M →
            EnvRel C K A ρ_s s.env → HasScope cx.muts ρ_s → HasScope brkNames ρ_s →
            ∀ m ≤ M, match dflt with
              | some d => OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ_s ρ') x) RRet RBrk
                  (CoreSem.evalK m cx.prog ρ_s d) (ev C A out0)
              | none => ev C A out0 = .trap) →
        (do
          let __s ← ForIn.forIn (m := M) arms.reverse out0 fun (x : Tm × Expr) __s => do
            let tb ← (do modify fun st => { st with env := s.env, eff := #[] }; exprK n cx k x.2 kv' : M Tm)
            pure (ForInStep.yield (.ite x.1 tb __s))
          modify fun st => { st with eff := #[] }
          pure (seqs s1.eff.toList __s) : M Tm) s2 = .ok (t, s') →
        KF s s' ∧ GS C Tot sf cx.prog s s' ∧
        (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
        (∀ A c b, arms = [(c, b)] → ev C A c = .trap → ev C A t = .trap) ∧
        ∀ K M brkNames RVal RRet RBrk,
          KSem C Tot sf cx K M k brkNames RRet RBrk →
          KvSem C Tot sf cx K M s.fns.size kv RVal →
          ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s' K M →
            EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
            allOk C A s.eff.toList = true →
            (∀ p ∈ arms, ∃ bv : Bool, ev C A p.1 = .ok (.bool bv)) →
            ∀ m ≤ M,
            match pickCond C A arms with
            | some b => OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ ρ') x) RRet RBrk
                (CoreSem.evalK m cx.prog ρ b) (ev C A t)
            | none =>
              match dflt with
              | some d => OutK (fun dv ρ' x => RVal dv (CoreSem.restore ρ ρ') x) RRet RBrk
                  (CoreSem.evalK m cx.prog ρ d) (ev C A t)
              | none => ev C A t = .trap := by
      intro out0 s2 kf12 gs12 outd h4
      obtain ⟨out, s3, hloop, h5⟩ := bind_ok h4
      obtain ⟨_, s4, hmod, h6⟩ := bind_ok h5
      have hs4 := modify_ok hmod; rw [hs4] at h6
      obtain ⟨rfl, rfl⟩ := pure_ok h6
      obtain ⟨kf23, gs23, htr23, out23⟩ := hloop_gen arms.reverse out0 s2 s3 out
        (fun p hp => harms_f p (List.mem_reverse.1 hp)) hloop
      have kf34 : KF s3 { s3 with eff := #[] } := KF.of_eq rfl rfl rfl
      have gs34 : GS C Tot sf cx.prog s3 { s3 with eff := #[] } := GS.of_eq rfl
      have kf04 : KF s { s3 with eff := #[] } := kf01.trans (kf12.trans (kf23.trans kf34))
      have gs04 : GS C Tot sf cx.prog s { s3 with eff := #[] } :=
        GS.transK kf01 (kf12.trans (kf23.trans kf34)) gs01
          (GS.transK kf12 (kf23.trans kf34) gs12 (GS.transK kf23 kf34 gs23 gs34))
      refine ⟨kf04, gs04, fun A hf => by rw [ev_seqs, hs1_eff, hf]; rfl,
        fun A c b har htr => by
          rw [ev_seqs]; split
          · exact htr23 A c b (by rw [har]; rfl) htr
          · rfl,
        fun K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hscs hscb hok hconds m hm => ?_⟩
      rw [ev_seqs, hs1_eff, hok]
      have hG01 := hG.sub (KF.refl s) (kf12.trans (kf23.trans kf34))
      have hG12 := hG.sub kf01 (kf23.trans kf34)
      have hG23 := hG.sub (kf01.trans kf12) kf34
      have o23 := out23 K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd kf12.fns.size hG01 hG23
        hρ hscs hscb (fun p hp => hconds p (List.mem_reverse.1 hp)) m hm
      rw [List.reverse_reverse] at o23
      cases hpc : pickCond C A arms with
      | some b => rw [hpc] at o23; exact o23
      | none =>
        rw [hpc] at o23
        rw [o23]
        exact outd K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG01 hG12 hρ hscs hscb m hm
    cases dflt with
    | none =>
      obtain ⟨out0, s2, hp0, h4⟩ := bind_ok h3
      obtain ⟨hout0, hs2⟩ := pure_ok hp0; rw [hout0, hs2] at h4
      exact hfinish (.trap k.resTy) s1 (KF.refl _) (GS.refl _) (by intros; rfl) h4
    | some d =>
      obtain ⟨out0, s2, hd0, h4⟩ := bind_ok h3
      obtain ⟨hfd_d, hnd_d⟩ := hdflt_f d rfl
      obtain ⟨kf12, gs12, outd⟩ := hone_ok d s1 s2 out0 hfd_d hnd_d hd0
      exact hfinish out0 s2 kf12 gs12
        (fun K M brkNames RVal RRet RBrk hkSem hkvSem A ρ_s O hN hnd hfd0 hG1 hG12 hρs hscs hscb m hm =>
          outd K M brkNames RVal RRet RBrk hkSem hkvSem A ρ_s O hN hnd hfd0 (Nat.le_refl _) hG1 hG12 hρs hscs hscb m hm) h4
  -- Now dispatch on `conts ≥ 2`
  by_cases hc2 : conts ≥ 2
  · simp only [conts, bodies, hc2, ↓reduceIte] at h1
    obtain ⟨⟨j, ls⟩, s1, hmkj, h2⟩ := bind_ok h1
    obtain ⟨kv', s1', hp, h3⟩ := bind_ok h2
    obtain ⟨hkv'_eq, hs1'⟩ := pure_ok hp; rw [hkv'_eq, hs1'] at h3
    obtain ⟨rfl, rfl, bTm, inner, hbody, hs1⟩ := mkJoin_ok (C := C) (sf := sf) hmkj
    let locals := visible s.env
    let nArg := (locals.map (·.2.ty) ++ [T]).length
    let nm := s!"{(cx.self.map (·.name) |>.getD "law")}${s.fns.size}"
    let sPush : St := { s with fns := s.fns.push (nm, { arg := tupleTy (locals.map (·.2.ty) ++ [T]), ret := k.resTy, body := .trap k.resTy }) }
    let env' := locals.zipIdx.map fun ((x, v), jj) => (x, (⟨proj nArg jj (.var 0), v.ty⟩ : TT))
    let extras := ([T] : List RTy).zipIdx.map fun (Ty0, jj) => (⟨proj nArg (locals.length + jj) (.var 0), Ty0⟩ : TT)
    let sBody0 : St := { sPush with env := env', eff := #[] }
    obtain ⟨kfB, gsB, -, -⟩ := hkvS _ sBody0 inner bTm hbody
    obtain ⟨kfJ, gsJ, hqJ⟩ := mkJoin_close hs1 kfB gsB
    have hkv'S : KvStruct C Tot sf cx (fun v => do
        if v.ty != T then throw "kernel translation: branch type mismatch"
        restoreScope names
        checkLocalTys (s.env.map fun (x, t) => (x, t.ty))
        emit (.call s.fns.size (← localsTuple (locals.map (·.1)) [v.tm]))) := by
      intro v sa sb tb hb
      by_cases hty : (v.ty != T) = true
      · simp only [hty, ↓reduceIte] at hb
        obtain ⟨_, _, hth, _⟩ := bind_ok hb; exact absurd hth throw_ne
      · simp only [hty, Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨_, sa1, hrs, hb2⟩ := bind_ok hb
        have hsa1 := restoreScope_ok hrs; subst hsa1
        obtain ⟨_, sa1b, hchk, hb3⟩ := bind_ok hb2
        obtain ⟨hsa1b, -⟩ := checkLocalTys_ok hchk; rw [hsa1b] at hb3
        obtain ⟨argTm, sa2, hlt, hem⟩ := bind_ok hb3
        obtain ⟨hsa2, vs_l, -, rfl⟩ := localsTuple_ok hlt; rw [hsa2] at hem
        obtain ⟨rfl, rfl⟩ := emit_ok hem
        refine ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl,
          fun A hf => by rw [ev_seqs, hf]; rfl,
          fun A _ _ _ htr _ => by
            rw [ev_seqs]; split
            · exact ev_call_trap (ev_tupleTm_trap _ ⟨v.tm, by simp, htr⟩)
            · rfl⟩
    have hkv'Sem : ∀ K M RVal, KvSem C Tot sf cx K M s.fns.size kv RVal →
        ∀ A ρ_s O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s1 K M →
          EnvRel C K A ρ_s s.env → HasScope cx.muts ρ_s →
          KvSem C Tot sf cx K M s1.fns.size
            (fun v => do
              if v.ty != T then throw "kernel translation: branch type mismatch"
              restoreScope names
              checkLocalTys (s.env.map fun (x, t) => (x, t.ty))
              emit (.call s.fns.size (← localsTuple (locals.map (·.1)) [v.tm])))
            (fun dv ρ' x => (∀ z, (ρ_s.lookup z).isSome = true → (ρ'.lookup z).isSome = true) →
              RVal dv (CoreSem.restore ρ_s ρ') x) := by
      intro K M RVal hkvSem A ρ_s O hN hnd hfd hG1 hρs hscs
      intro v sa sb tb hb Aa ρa Oa hNa hnda hfda hFmin hcbv hGa hρa hsca hoka dv hdv hdom
      by_cases hty : (v.ty != T) = true
      · simp only [hty, ↓reduceIte] at hb
        obtain ⟨_, _, hth, _⟩ := bind_ok hb; exact absurd hth throw_ne
      · simp only [hty, Bool.false_eq_true, ↓reduceIte] at hb
        have hty_eq : v.ty = T := by simpa using hty
        obtain ⟨_, sa1, hrs, hb2⟩ := bind_ok hb
        have hsa1 := restoreScope_ok hrs; subst hsa1
        obtain ⟨_, sa1b, hchk, hb3⟩ := bind_ok hb2
        obtain ⟨hsa1b, hchk_tys⟩ := checkLocalTys_ok hchk; rw [hsa1b] at hb3
        obtain ⟨argTm, sa2, hlt, hem⟩ := bind_ok hb3
        obtain ⟨hsa2, vs_l, hvs_l, rfl⟩ := localsTuple_ok hlt; rw [hsa2] at hem
        obtain ⟨rfl, rfl⟩ := emit_ok hem
        have hvis : locals = s.env := visible_of_nodup hnd
        have hEnvR : EnvRel C K Aa (CoreSem.restore ρ_s ρa) (sa.env.filter fun (n, _) => names.contains n) :=
          envRel_restoreScope_dom (envRel_dom_iff hρs) hρa hdom
        obtain ⟨dvs_loc, hloc_rel, hloc_look⟩ := localsTuple_vals hEnvR hvs_l
        have hloc_evs : Forall2 (fun tm val => ev C Aa tm = .ok val) (vs_l.map (·.tm)) (encs K dvs_loc) :=
          forall2_encs (by
            have aux : ∀ (ts : List TT) (ds : List DV), Forall2 (Rel C K Aa) ds ts → Forall2 (fun t d => Rel C K Aa d t) ts ds := by
              intro ts
              induction ts with
              | nil => intro ds h; cases ds with | nil => trivial | cons _ _ => exact h.elim
              | cons _ _ ihL => intro ds h; cases ds with | nil => exact h.elim | cons _ _ => exact ⟨h.1, ihL _ h.2⟩
            exact aux vs_l dvs_loc hloc_rel)
        have hall_evs : Forall2 (fun tm val => ev C Aa tm = .ok val)
            (vs_l.map (·.tm) ++ [v.tm]) (encs K dvs_loc ++ [enc K dv]) :=
          forall2_append hloc_evs ⟨hdv.1, trivial⟩
        have harg_ev : ev C Aa (tupleTm (vs_l.map (·.tm) ++ [v.tm])) = .ok (tupV (encs K dvs_loc ++ [enc K dv])) :=
          ev_tupleTm_ok hall_evs
        obtain ⟨hqB, hsf_j⟩ := hqJ K O hG1.q
        have hcall_eq : ev C Aa (seqs sa.eff.toList (.call s.fns.size (tupleTm (vs_l.map (·.tm) ++ [v.tm])))) =
            ev C (fun _ => tupV (encs K dvs_loc ++ [enc K dv])) bTm := by
          rw [ev_seqs, hoka]
          simp only [ev, denWith] at harg_ev ⊢; rw [harg_ev]; dsimp only [Res.bind]
          rw [Unf.unf (C := C) (sf := sf), hsf_j]; rfl
        rw [hcall_eq]
        have hGP_B : GP C Tot sf cx.prog (s.fns.size :: O) sBody0 inner K M :=
          ⟨hqB, by
            have huf : inner.userFns = s1.userFns := by rw [hs1]
            intro g' i' hgi' m'' hm''
            exact hG1.call g' i' (by rw [← huf]; exact hgi') m'' hm'', hG1.dok, hG1.hok⟩
        have hTys : Forall2 (fun p dv0 => TyOK K p.2.ty dv0) locals dvs_loc := by
          have hchk_loc : ∀ p ∈ locals, ∃ w, (sa.env.filter fun (n, _) => names.contains n).lookup p.1 = some w ∧ w.ty = p.2.ty := by
            intro p hp
            rw [hvis] at hp
            exact hchk_tys (p.1, p.2.ty) (List.mem_map.2 ⟨p, hp, rfl⟩)
          have aux : ∀ (ls0 : List (String × TT)) (ts : List TT) (ds : List DV),
              Forall2 (fun x v => (sa.env.filter fun (n, _) => names.contains n).lookup x = some v) (ls0.map (·.1)) ts →
              (∀ p ∈ ls0, ∃ w, (sa.env.filter fun (n, _) => names.contains n).lookup p.1 = some w ∧ w.ty = p.2.ty) →
              Forall2 (Rel C K Aa) ds ts →
              Forall2 (fun p dv0 => TyOK K p.2.ty dv0) ls0 ds := by
            intro ls0
            induction ls0 with
            | nil =>
              intro ts ds h1 _ h2
              cases ts with
              | nil => cases ds with | nil => trivial | cons _ _ => exact h2.elim
              | cons _ _ => exact h1.elim
            | cons p ps ihL =>
              intro ts ds h1 hchk0 h2
              cases ts with
              | nil => exact h1.elim
              | cons w ws =>
                cases ds with
                | nil => exact h2.elim
                | cons d0 ds' =>
                  obtain ⟨w', hw', hty'⟩ := hchk0 p List.mem_cons_self
                  have heqw : w = w' := Option.some.inj (h1.1.symm.trans hw')
                  exact ⟨by dsimp only; rw [← hty', ← heqw]; exact h2.1.2,
                    ihL ws ds' h1.2 (fun q hq => hchk0 q (List.mem_cons_of_mem _ hq)) h2.2⟩
          exact aux locals vs_l dvs_loc hvs_l hchk_loc hloc_rel
        have hLook : Forall2 (fun p dv0 => (CoreSem.restore ρ_s ρa).lookup p.1 = some dv0) locals dvs_loc := by
          have aux : ∀ (ls0 : List (String × TT)) (ds : List DV),
              Forall2 (fun x dv0 => (CoreSem.restore ρ_s ρa).lookup x = some dv0) (ls0.map (·.1)) ds →
              Forall2 (fun p dv0 => (CoreSem.restore ρ_s ρa).lookup p.1 = some dv0) ls0 ds := by
            intro ls0
            induction ls0 with
            | nil => intro ds h; cases ds with | nil => trivial | cons _ _ => exact h.elim
            | cons _ _ ihL => intro ds h; cases ds with | nil => exact h.elim | cons _ _ => exact ⟨h.1, ihL _ h.2⟩
          exact aux locals dvs_loc hloc_look
        have hDom : ∀ x, ((CoreSem.restore ρ_s ρa).lookup x).isSome = true → x ∈ locals.map (·.1) := by
          intro x hx; rw [hvis]
          rw [lookup_restore_isSome] at hx
          exact env_mem_map_iff_lookup.2 (by rw [← envRel_dom_iff hρs]; exact hx)
        have hEnvB0 : EnvRel C K (fun _ => tupV (encs K dvs_loc ++ [enc K dv])) (CoreSem.restore ρ_s ρa) sBody0.env := by
          have h1 := envRel_of_mkJoin (C := C) (K := K) (ρ := CoreSem.restore ρ_s ρa) (locals := locals)
            (dvs := dvs_loc) (extraVs := [enc K dv]) (by rw [hvis]; exact hnd) hTys hLook hDom
          have hn_eq : locals.length + 1 = nArg := by simp [nArg]
          simpa [sBody0, sPush, env', hn_eq] using h1
        have hdv_loc_len : (encs K dvs_loc).length = locals.length := by
          rw [encs_length, ← hTys.length]
        have hEx0_ev : ev C (fun _ => tupV (encs K dvs_loc ++ [enc K dv])) (extras.headD ⟨.lit .unit, .unit⟩).tm = .ok (enc K dv) := by
          have h0 := extras_rel_get (C := C) (K := K) (A := fun _ => tupV (encs K dvs_loc ++ [enc K dv]))
            (extraTys := [T]) (extraVals := [enc K dv]) (localsLen := locals.length)
            (dvsLen := dvs_loc.length) (dvsVals := encs K dvs_loc) hdv_loc_len rfl rfl 0 (by simp)
          have hn_eq : locals.length + 1 = nArg := by simp [nArg]
          simpa [extras, hn_eq] using h0
        have hfdB0 : FreshDollar sBody0 := by
          have := freshDollar_of_mkJoin (nm := nm) (argT := tupleTy (locals.map (·.2.ty) ++ [T])) (retT := k.resTy) (n := nArg) hfd
          simpa [sBody0, sPush, env', locals, hvis] using this
        have hF_B0 : s.fns.size ≤ sBody0.fns.size := by simp [sBody0, sPush]
        have hEx0_rel : Rel C K (fun _ => tupV (encs K dvs_loc ++ [enc K dv])) dv (extras.headD ⟨.lit .unit, .unit⟩) :=
          ⟨hEx0_ev, by simp only [extras, List.zipIdx_cons, List.map_cons, List.headD_cons, ← hty_eq]; exact hdv.2⟩
        exact hkvSem _ sBody0 inner bTm hbody (fun _ => tupV (encs K dvs_loc ++ [enc K dv]))
          (CoreSem.restore ρ_s ρa) (s.fns.size :: O) (nc_of_mkJoin hN)
          (by simp only [NodupEnv, sBody0, env', env'_map_fst, hvis]; exact hnd)
          hfdB0 hF_B0 (by simp; exact proj_cb_var0 _ _ _) hGP_B hEnvB0
          (hasScope_restore hscs hsca) rfl dv hEx0_rel
    have hres := hbody_gen _ s1 kfJ gsJ (by rw [hs1]) (by rw [hs1]) hkv'S hkv'Sem h3
    refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hscs hscb hok hconds m hm => ?_⟩
    have := hres.2.2.2.2 K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hscs hscb hok hconds m hm
    cases hpc : pickCond C A arms with | some _ => rw [hpc] at this; exact this | none => rw [hpc] at this; cases dflt <;> exact this
  · simp only [conts, bodies, hc2, ↓reduceIte] at h1
    obtain ⟨kv', s1, hp, h3⟩ := bind_ok h1
    obtain ⟨hkv'_eq, hs1⟩ := pure_ok hp; rw [hkv'_eq, hs1] at h3
    have hkv'S : KvStruct C Tot sf cx (fun v => do restoreScope names; kv v) := by
      intro v sa sb tb hb
      obtain ⟨_, sa1, hrs, hkvb⟩ := bind_ok hb
      have hsa1 := restoreScope_ok hrs; subst hsa1
      obtain ⟨kfb, gsb, htr1, htr2⟩ := hkvS v _ sb tb hkvb
      have kfr : KF sa { sa with env := sa.env.filter fun (n, _) => names.contains n } := KF.of_eq rfl rfl rfl
      exact ⟨kfr.trans kfb, GS.transK kfr kfb (GS.of_eq rfl) gsb,
        fun A hf => htr1 A hf, fun A hT hNa hcbv htr hmf => htr2 A hT (nc_restoreScope hNa) hcbv htr hmf⟩
    have hkv'Sem : ∀ K M RVal, KvSem C Tot sf cx K M s.fns.size kv RVal →
        ∀ A ρ_s O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s K M →
          EnvRel C K A ρ_s s.env → HasScope cx.muts ρ_s →
          KvSem C Tot sf cx K M s.fns.size (fun v => do restoreScope names; kv v)
            (fun dv ρ' x => (∀ z, (ρ_s.lookup z).isSome = true → (ρ'.lookup z).isSome = true) →
              RVal dv (CoreSem.restore ρ_s ρ') x) := by
      intro K M RVal hkvSem A ρ_s O hN hnd hfd hG1 hρs hscs
      intro v sa sb tb hb Aa ρa Oa hNa hnda hfda hFmin hcbv hGa hρa hsca hoka dv hdv hdom
      obtain ⟨_, sa1, hrs, hkvb⟩ := bind_ok hb
      have hsa1 := restoreScope_ok hrs; subst hsa1
      have hsub : ∀ x ∈ s.env.map (·.1), x ∈ sa.env.map (·.1) := fun x hx =>
        env_mem_map_iff_lookup.2 (by rw [← envRel_dom_iff hρa]; exact hdom x (by rw [envRel_dom_iff hρs]; exact env_mem_map_iff_lookup.1 hx))
      have hnd_r : NodupEnv { sa with env := sa.env.filter fun (n, _) => names.contains n } :=
        nodupStr_filter_aux hnda
      have hfd_r : FreshDollar { sa with env := sa.env.filter fun (n, _) => names.contains n } :=
        freshDollar_restoreScope hnd hnda hfd hFmin hsub
      have kfr : KF sa { sa with env := sa.env.filter fun (n, _) => names.contains n } := KF.of_eq rfl rfl rfl
      exact hkvSem v _ sb tb hkvb Aa (CoreSem.restore ρ_s ρa) Oa (nc_restoreScope hNa) hnd_r hfd_r hFmin
        hcbv (hGa.sub kfr (KF.refl sb))
        (envRel_restoreScope_dom (envRel_dom_iff hρs) hρa hdom)
        (hasScope_restore hscs hsca) hoka dv hdv
    have hres := hbody_gen _ s (KF.refl _) (GS.refl _) rfl rfl hkv'S hkv'Sem h3
    refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hscs hscb hok hconds m hm => ?_⟩
    have := hres.2.2.2.2 K M brkNames RVal RRet RBrk hkSem hkvSem A ρ O hN hnd hfd hG hρ hscs hscb hok hconds m hm
    cases hpc : pickCond C A arms with | some _ => rw [hpc] at this; exact this | none => rw [hpc] at this; cases dflt <;> exact this

end Clever.Kernel.Rec.FromCoreSound
