import Clever.Kernel.Rec.FromCoreSound.CPSMain

/-!
# Soundness of `loopK`, `exprK`, and `stmtsK` (final CPS layer)

Completes Stage B soundness:
1. Helpers (`ev_tupleTm_trap`, `ev_localsTuple_trap`, `tyOfN_bv_width`, `execK_lift_frag`,
   `invAt_none_of_ctxOK`, `nodupStr_filter`, `bindState_ok`).
2. `loopK_after_ok`, `loopK_for_ok`, `loopK_while_ok` — soundness of runtime-bound `for` loops
   and `while` loops (with or without `decreases` measures, with `break` and early `return`).
3. `pek_exprK` (`PEK1`) and `psk_stmtsK` (`PSK1`) — soundness of `exprK` and `stmtsK` on the
   full CPS fragment (`fragKE`/`fragKSs`).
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

/-! ## Section 1: Helpers -/

theorem ev_tupleTm_trap_mem {A : Env} : ∀ {ts : List Tm} {t : Tm},
    t ∈ ts → ev C A t = .trap → ev C A (tupleTm ts) = .trap
  | [], _, h, _ => by simp at h
  | [x], t, h, ht => by simp only [List.mem_singleton] at h; subst h; simpa [tupleTm] using ht
  | x :: y :: rest, t, h, ht => by
    simp only [tupleTm, ev, denWith]
    simp only [List.mem_cons] at h
    rcases h with rfl | hrest
    · rw [show denWith C A t = .trap from ht]; rfl
    · have hrec : denWith C A (tupleTm (y :: rest)) = .trap := ev_tupleTm_trap_mem (List.mem_cons.2 hrest) ht
      rcases ev_cases (C := C) A x with hx | ⟨vx, hx⟩
      · rw [show denWith C A x = .trap from hx]; rfl
      · rw [show denWith C A x = .ok vx from hx]; simp only [Res.bind]; rw [hrec]

theorem ev_localsTuple_trap {names : List String} {extra : List Tm} {s s' : St} {t : Tm} {A : Env}
    (h : localsTuple names extra s = .ok (t, s'))
    (htrap : (∃ x ∈ names, ∃ v, s.env.lookup x = some v ∧ ev C A v.tm = .trap) ∨
             (∃ e ∈ extra, ev C A e = .trap)) :
    ev C A t = .trap := by
  obtain ⟨-, ts, hts, rfl⟩ := localsTuple_ok h
  rcases htrap with ⟨x, hx, v, hlu, hv⟩ | ⟨e, he, hev⟩
  · have aux : ∀ (ns : List String) (ys : List TT),
        Forall2 (fun nm tt => s.env.lookup nm = some tt) ns ys →
        x ∈ ns → v ∈ ys := by
      intro ns
      induction ns with
      | nil => intro _ _ h; simp at h
      | cons n0 ns' ihN =>
        intro ys hf hm
        cases ys with
        | nil => exact hf.elim
        | cons y0 ys' =>
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm'
          · have h1 := hf.1; dsimp only at h1; rw [hlu, Option.some.injEq] at h1; subst h1; simp
          · exact List.mem_cons_of_mem _ (ihN ys' hf.2 hm')
    exact ev_tupleTm_trap_mem (List.mem_append_left extra (List.mem_map.2 ⟨v, aux names ts hts hx, rfl⟩)) hv
  · exact ev_tupleTm_trap_mem (List.mem_append_right _ he) hev

private theorem map_ok' {α β} {f : α → β} {m : M α} {s s' : St} {b : β}
    (h : (f <$> m) s = .ok (b, s')) : ∃ a, m s = .ok (a, s') ∧ b = f a := by
  simp only [Functor.map, ExceptT.map, StateT.map, ExceptT.mk, StateT.run, Id.run] at h
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok p =>
    obtain ⟨a, sa⟩ := p
    rw [hm] at h; cases h
    exact ⟨a, rfl, rfl⟩

private theorem if_bind_ok {α β} {c : Bool} {m1 m2 : M α} {f1 f2 : α → M β} {s s' : St} {b : β}
    (hf : f1 = f2)
    (h : (if c = true then m1 >>= f1 else m2 >>= f2) s = .ok (b, s')) :
    ∃ a s1, (if c = true then m1 else m2) s = .ok (a, s1) ∧ f1 a s1 = .ok (b, s') := by
  subst hf
  cases c with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact bind_ok h
  | true => simp only [↓reduceIte] at h ⊢; exact bind_ok h

theorem tupleTy_eq_bv : ∀ {ts : List RTy} {w : Nat}, tupleTy ts = .bv w → ∃ T ∈ ts, T = .bv w
  | [], _, h => by simp [tupleTy] at h
  | [T], _, h => ⟨T, by simp, h⟩
  | _ :: _ :: _, _, h => by simp [tupleTy] at h

theorem tyOfN_bv_width {p : Program} : ∀ (fuel : Nat) (t0 : CTy) (s s' : St) (w : Nat),
    tyOfN fuel p t0 s = .ok (.bv w, s') → ∃ w0 : Width, w0.bits = w := by
  intro fuel
  induction fuel with
  | zero => intro t0 s s' w h; simp only [tyOfN] at h; exact absurd h tooDeep_ne
  | succ fu ih =>
    intro t0 s s' w h
    simp only [tyOfN] at h
    cases ht : eraseTyT t0 with
    | bool => simp only [ht] at h; obtain ⟨hc, _⟩ := pure_ok h; cases hc
    | unit => simp only [ht] at h; obtain ⟨hc, _⟩ := pure_ok h; cases hc
    | uint w0 => simp only [ht] at h; obtain ⟨hc, _⟩ := pure_ok h; cases hc; exact ⟨w0, rfl⟩
    | sint w0 => simp only [ht] at h; obtain ⟨hc, _⟩ := pure_ok h; cases hc; exact ⟨w0, rfl⟩
    | tuple ts =>
      simp only [ht] at h
      obtain ⟨rs, hm, heq⟩ := map_ok' h
      obtain ⟨T, hTm, hTbv⟩ := tupleTy_eq_bv heq.symm
      subst hTbv
      have aux : ∀ (ls : List CTy) (rs0 : List RTy) (sa sb : St),
          ls.mapM (tyOfN fu p) sa = .ok (rs0, sb) → .bv w ∈ rs0 → ∃ w0 : Width, w0.bits = w := by
        intro ls
        induction ls with
        | nil => intro rs0 sa sb h0 hmem; obtain ⟨rfl, _⟩ := pure_ok h0; simp at hmem
        | cons t1 ls' ihL =>
          intro rs0 sa sb h0 hmem
          rw [List.mapM_cons] at h0
          obtain ⟨r1, sa1, h1, h2⟩ := bind_ok h0
          obtain ⟨rs', sa2, h3, h4⟩ := bind_ok h2
          obtain ⟨rfl, _⟩ := pure_ok h4
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact ih t1 sa sa1 w h1
          · exact ihL rs' sa1 sa2 h3 hmem'
      exact aux ts rs s s' hm hTm
    | record nm =>
      simp only [ht] at h
      cases hfd : p.findData? nm with
      | none => simp only [hfd] at h; exact absurd h throw_ne
      | some rd =>
        simp only [hfd] at h
        obtain ⟨rs, hm, heq⟩ := map_ok' h
        obtain ⟨T, hTm, hTbv⟩ := tupleTy_eq_bv heq.symm
        subst hTbv
        have aux : ∀ (fs : List FieldDef) (rs0 : List RTy) (sa sb : St),
            fs.mapM (fun fl => tyOfN fu p fl.ty) sa = .ok (rs0, sb) → .bv w ∈ rs0 → ∃ w0 : Width, w0.bits = w := by
          intro fs
          induction fs with
          | nil => intro rs0 sa sb h0 hmem; obtain ⟨rfl, _⟩ := pure_ok h0; simp at hmem
          | cons f1 fs' ihF =>
            intro rs0 sa sb h0 hmem
            rw [List.mapM_cons] at h0
            obtain ⟨r1, sa1, h1, h2⟩ := bind_ok h0
            obtain ⟨rs', sa2, h3, h4⟩ := bind_ok h2
            obtain ⟨rfl, _⟩ := pure_ok h4
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact ih f1.ty sa sa1 w h1
            · exact ihF rs' sa1 sa2 h3 hmem'
        exact aux rd.fields rs s s' hm hTm
    | adt nm args =>
      simp only [ht] at h
      obtain ⟨st1, s1, hg1, h1⟩ := bind_ok h
      cases hfi : st1.datas.findIdx? (fun x => tyEq x.1 (.adt nm args)) with
      | some i => simp only [hfi] at h1; obtain ⟨hc, _⟩ := pure_ok h1; cases hc
      | none =>
        simp only [hfi] at h1
        cases hed : RecordEnv.enumDef? p.datas (.adt nm args) with
        | none => simp only [hed] at h1; exact absurd h1 refuse_ne
        | some dd =>
          simp only [hed] at h1
          obtain ⟨_, s2, _, h2⟩ := bind_ok h1
          obtain ⟨_, s3, _, h3⟩ := bind_ok h2
          obtain ⟨_, s4, _, h4⟩ := bind_ok h3
          obtain ⟨_, s5, _, h5⟩ := bind_ok h4
          obtain ⟨hc, _⟩ := pure_ok h5; cases hc
    | buf e =>
      simp only [ht] at h
      obtain ⟨st1, s1, hg1, h1⟩ := bind_ok h
      cases hfi : st1.datas.findIdx? (fun x => tyEq x.1 (.buf e)) with
      | some i => simp only [hfi] at h1; obtain ⟨hc, _⟩ := pure_ok h1; cases hc
      | none =>
        simp only [hfi] at h1
        obtain ⟨_, s2, _, h2⟩ := bind_ok h1
        obtain ⟨_, s3, _, h3⟩ := bind_ok h2
        obtain ⟨_, s4, _, h4⟩ := bind_ok h3
        obtain ⟨_, s5, _, h5⟩ := bind_ok h4
        obtain ⟨hc, _⟩ := pure_ok h5; cases hc
    | array e _ =>
      simp only [ht] at h
      obtain ⟨st1, s1, hg1, h1⟩ := bind_ok h
      cases hfi : st1.datas.findIdx? (fun x => tyEq x.1 (.buf e)) with
      | some i => simp only [hfi] at h1; obtain ⟨hc, _⟩ := pure_ok h1; cases hc
      | none =>
        simp only [hfi] at h1
        obtain ⟨_, s2, _, h2⟩ := bind_ok h1
        obtain ⟨_, s3, _, h3⟩ := bind_ok h2
        obtain ⟨_, s4, _, h4⟩ := bind_ok h3
        obtain ⟨_, s5, _, h5⟩ := bind_ok h4
        obtain ⟨hc, _⟩ := pure_ok h5; cases hc
    | slice e =>
      simp only [ht] at h
      obtain ⟨st1, s1, hg1, h1⟩ := bind_ok h
      cases hfi : st1.datas.findIdx? (fun x => tyEq x.1 (.buf e)) with
      | some i => simp only [hfi] at h1; obtain ⟨hc, _⟩ := pure_ok h1; cases hc
      | none =>
        simp only [hfi] at h1
        obtain ⟨_, s2, _, h2⟩ := bind_ok h1
        obtain ⟨_, s3, _, h3⟩ := bind_ok h2
        obtain ⟨_, s4, _, h4⟩ := bind_ok h3
        obtain ⟨_, s5, _, h5⟩ := bind_ok h4
        obtain ⟨hc, _⟩ := pure_ok h5; cases hc
    | float _ | str | vec _ _ | tvar _ | rawPtr =>
      simp only [ht] at h; exact absurd h refuse_ne

theorem execK_lift_frag {p : Program} {G : String → Bool} {n : Nat} {ρ : VEnv} {st : Stmt}
    (hf : fragS G st = true) :
    match CoreSem.execK n p ρ st with
    | .err => True
    | .trap => CoreSem.exec n p ρ st = .trap
    | .ok (.val _ ρ') => ∃ ρ'', CoreSem.exec n p ρ st = .ok ρ'' ∧ ∀ x, ρ''.lookup x = ρ'.lookup x
    | .ok (.ret _ _) | .ok (.brk _) => False := by
  have h := (evalK_lift_sub p G n).2.2.1 ρ ρ st (SubEnv.refl ρ) hf
  cases hk : CoreSem.execK n p ρ st with
  | err => trivial
  | trap => rw [hk] at h; exact h
  | ok o =>
    cases o with
    | ret _ _ | brk _ => rw [hk] at h; exact h.elim
    | val dv ρ' =>
      rw [hk] at h
      obtain ⟨_, ρ'', he, hsub⟩ := h
      have hdom : ∀ x, (ρ''.lookup x).isSome = (ρ'.lookup x).isSome := by
        cases n with
        | zero => cases hk
        | succ m =>
          cases st with
          | «let» _ y _ _ init =>
            simp only [CoreSem.execK] at hk
            simp only [CoreSem.exec] at he
            cases h1 : CoreSem.evalK m p ρ init with
            | err => simp [h1] at hk
            | trap => simp [h1] at hk
            | ok o1 =>
              cases o1 with
              | val v1 ρ1 =>
                simp only [h1, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok] at hk
                cases hk
                cases h2 : CoreSem.eval m p ρ init with
                | err => simp [h2] at he
                | trap => simp [h2] at he
                | ok r2 =>
                  obtain ⟨v2, ρ2⟩ := r2
                  simp only [h2, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok] at he
                  cases he
                  intro x; rw [lookup_setVar, lookup_setVar]
                  by_cases hxy : x = y
                  · simp [hxy]
                  · simp only [hxy, ↓reduceIte]
                    rw [(eval_dom_eq p m).1 ρ init v2 ρ2 h2 x, (evalK_dom_core p m).1 ρ init (.val v1 ρ1) h1 x]
              | ret _ _ | brk _ => simp [h1] at hk
          | assign _ pl value =>
            cases pl with
            | var _ y _ =>
              simp only [CoreSem.execK] at hk
              simp only [CoreSem.exec] at he
              cases h1 : CoreSem.evalK m p ρ value with
              | err => simp [h1] at hk
              | trap => simp [h1] at hk
              | ok o1 =>
                cases o1 with
                | val v1 ρ1 =>
                  simp only [h1, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok] at hk
                  cases hk
                  cases h2 : CoreSem.eval m p ρ value with
                  | err => simp [h2] at he
                  | trap => simp [h2] at he
                  | ok r2 =>
                    obtain ⟨v2, ρ2⟩ := r2
                    simp only [h2, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok] at he
                    cases he
                    intro x; rw [lookup_setVar, lookup_setVar]
                    by_cases hxy : x = y
                    · simp [hxy]
                    · simp only [hxy, ↓reduceIte]
                      rw [(eval_dom_eq p m).1 ρ value v2 ρ2 h2 x, (evalK_dom_core p m).1 ρ value (.val v1 ρ1) h1 x]
                | ret _ _ | brk _ => simp [h1] at hk
            | index _ _ base i _ =>
              cases base with
              | var _ y _ =>
                simp only [CoreSem.execK] at hk
                simp only [CoreSem.exec] at he
                cases hlu : ρ.lookup y with
                | none => simp [hlu] at hk
                | some vy =>
                  cases vy with
                  | seq _ xs =>
                    simp only [hlu] at hk he
                    cases hi1 : CoreSem.evalK m p ρ i with
                    | err => simp [hi1] at hk
                    | trap => simp [hi1] at hk
                    | ok oi =>
                      cases oi with
                      | val iv1 ρ1 =>
                        simp only [hi1, Clever.Kernel.CoreSem.ok_bind] at hk
                        cases hidx1 : CoreSem.idxToNat iv1 with
                        | err => simp [hidx1] at hk
                        | trap => simp [hidx1] at hk
                        | ok k1 =>
                          simp only [hidx1, Clever.Kernel.CoreSem.ok_bind] at hk
                          split at hk
                          · cases hv1 : CoreSem.evalK m p ρ1 value with
                            | err => simp [hv1] at hk
                            | trap => simp [hv1] at hk
                            | ok ov =>
                              cases ov with
                              | val v1 ρ2 =>
                                simp only [hv1, Clever.Kernel.CoreSem.ok_bind] at hk
                                cases hlu2 : ρ2.lookup y with
                                | none => simp [hlu2] at hk
                                | some vy2 =>
                                  cases vy2 with
                                  | seq e2 xs2 =>
                                    simp only [hlu2] at hk
                                    split at hk
                                    · split at hk
                                      · simp only [pure, Clever.Kernel.CoreSem.pure_ok] at hk
                                        cases hk
                                        have hd1 : ∀ z, ((CoreSem.setVar ρ2 y (.seq e2 (xs2.set k1 v1))).lookup z).isSome = (ρ.lookup z).isSome := by
                                          intro z; rw [lookup_setVar]
                                          by_cases hzy : z = y
                                          · subst hzy; simp [hlu]
                                          · simp only [hzy, ↓reduceIte]
                                            rw [(evalK_dom_core p m).1 ρ1 value (.val v1 ρ2) hv1 z,
                                                (evalK_dom_core p m).1 ρ i (.val iv1 ρ1) hi1 z]
                                        -- Same for `he`
                                        cases hi2 : CoreSem.eval m p ρ i with
                                        | err => simp [hi2] at he
                                        | trap => simp [hi2] at he
                                        | ok ri2 =>
                                          obtain ⟨iv2, ρ1b⟩ := ri2
                                          simp only [hi2, Clever.Kernel.CoreSem.ok_bind] at he
                                          cases hidx2 : CoreSem.idxToNat iv2 with
                                          | err => simp [hidx2] at he
                                          | trap => simp [hidx2] at he
                                          | ok k2 =>
                                            simp only [hidx2, Clever.Kernel.CoreSem.ok_bind] at he
                                            split at he
                                            · cases hv2 : CoreSem.eval m p ρ1b value with
                                              | err => simp [hv2] at he
                                              | trap => simp [hv2] at he
                                              | ok rv2 =>
                                                obtain ⟨v2, ρ2b⟩ := rv2
                                                simp only [hv2, Clever.Kernel.CoreSem.ok_bind] at he
                                                cases hlu2b : ρ2b.lookup y with
                                                | none => simp [hlu2b] at he
                                                | some vy2b =>
                                                  cases vy2b with
                                                  | seq e2b xs2b =>
                                                    simp only [hlu2b] at he
                                                    split at he
                                                    · split at he
                                                      · simp only [pure, Clever.Kernel.CoreSem.pure_ok] at he
                                                        cases he
                                                        intro z; rw [hd1 z, lookup_setVar]
                                                        by_cases hzy : z = y
                                                        · subst hzy; simp [hlu]
                                                        · simp only [hzy, ↓reduceIte]
                                                          rw [(eval_dom_eq p m).1 ρ1b value v2 ρ2b hv2 z,
                                                              (eval_dom_eq p m).1 ρ i iv2 ρ1b hi2 z]
                                                      · simp at he
                                                    · simp at he
                                                  | _ => simp [hlu2b] at he
                                            · simp at he
                                      · simp at hk
                                    · simp at hk
                                  | _ => simp [hlu2] at hk
                              | ret _ _ | brk _ => simp [hv1] at hk
                          · simp at hk
                      | ret _ _ | brk _ => simp [hi1] at hk
                  | _ => simp [hlu] at hk
              | _ => simp [fragS] at hf
            | _ => simp [fragS] at hf
          | expr _ e =>
            simp only [CoreSem.execK] at hk
            simp only [CoreSem.exec] at he
            cases h1 : CoreSem.evalK m p ρ e with
            | err => simp [h1] at hk
            | trap => simp [h1] at hk
            | ok o1 =>
              cases o1 with
              | val v1 ρ1 =>
                simp only [h1, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok] at hk
                cases hk
                cases h2 : CoreSem.eval m p ρ e with
                | err => simp [h2] at he
                | trap => simp [h2] at he
                | ok r2 =>
                  obtain ⟨v2, ρ2⟩ := r2
                  simp only [h2, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok] at he
                  cases he
                  intro x; rw [(eval_dom_eq p m).1 ρ e v2 ρ'' h2 x, (evalK_dom_core p m).1 ρ e (.val v1 ρ') h1 x]
              | ret _ _ | brk _ => simp [h1] at hk
          | letTuple pos ns e =>
            simp only [CoreSem.execK] at hk
            cases h1 : CoreSem.exec m p ρ (.letTuple pos ns e) with
            | err => simp [h1] at hk
            | trap => simp [h1] at hk
            | ok ρ1 =>
              simp only [h1, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok] at hk
              cases hk
              have hmono := (eval_mono_core p m (m + 1) (Nat.le_succ m)).2.2.2.1 ρ (.letTuple pos ns e) (by rw [h1]; exact fun h => by cases h)
              rw [h1, he] at hmono; cases hmono
              intro _; rfl
          | forRange _ x w lo hi body =>
            cases lo with
            | lit ta a =>
              cases hi with
              | lit tb b =>
                simp only [CoreSem.execK] at hk
                simp only [CoreSem.exec] at he
                cases hl : CoreSem.eval m p ρ (.lit ta a) with
                | err => simp [hl] at hk
                | trap => simp [hl] at hk
                | ok rl =>
                  obtain ⟨lv, ρ1⟩ := rl
                  simp only [hl, Clever.Kernel.CoreSem.ok_bind] at hk
                  cases hh : CoreSem.eval m p ρ1 (.lit tb b) with
                  | err => simp [hh] at hk
                  | trap => simp [hh] at hk
                  | ok rh =>
                    obtain ⟨hv, ρ2⟩ := rh
                    simp only [hh, Clever.Kernel.CoreSem.ok_bind] at hk
                    cases lv with
                    | word wl av =>
                      cases hv with
                      | word wh bv =>
                        simp only at hk
                        split at hk
                        · split at he
                          · cases hfor : CoreSem.evalForUnroll m p ρ x w a (b - a) body with
                            | err => simp [hfor] at he
                            | trap => simp [hfor] at he
                            | ok ρu =>
                              simp only [hfor, Clever.Kernel.CoreSem.ok_bind, pure, Clever.Kernel.CoreSem.pure_ok] at he
                              cases he
                              intro z
                              rw [lookup_restore_isSome, (evalK_dom_core p m).2.2.2.1 ρ2 x w av bv body (.val dv ρ') hk z,
                                (eval_dom_eq p m).1 ρ1 (.lit tb b) _ ρ2 hh z,
                                (eval_dom_eq p m).1 ρ (.lit ta a) _ ρ1 hl z]
                          · simp at he
                        · simp at hk
                      | _ => simp at hk
                    | _ => simp at hk
              | _ => simp [fragS] at hf
            | _ => simp [fragS] at hf
          | ret _ _ | brk _ | «while» _ _ _ _ | forChunks _ _ _ _ _ => simp [fragS] at hf
      refine ⟨ρ'', he, fun x => ?_⟩
      cases hl1 : ρ'.lookup x with
      | some w => exact hsub x w hl1
      | none =>
        have hnone : (ρ''.lookup x).isSome = false := by rw [hdom x, hl1]; rfl
        cases hl2 : ρ''.lookup x with | none => rfl | some _ => rw [hl2] at hnone; cases hnone

theorem invAt_none_of_ctxOK {cx : Ctx} (hcx : CtxOK cx) (pos : Pos) : invAt cx pos = none := by
  unfold invAt
  cases hs : cx.self with
  | none => rfl
  | some f =>
    have hli : f.loopInvs = [] := List.isEmpty_iff.1 (hcx.1 f hs).2.1
    simp [hli]

theorem nodupStr_filter : ∀ {xs : List String} (P : String → Bool),
    nodupStr xs = true → nodupStr (xs.filter P) = true
  | [], _, _ => rfl
  | x :: xs, P, h => by
    simp only [nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.filter_cons]
    split
    · simp only [nodupStr, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, nodupStr_filter P h.2⟩
      cases hc : (xs.filter P).contains x with
      | false => rfl
      | true =>
        have hmem := (List.mem_filter.1 (List.contains_iff_mem.1 hc)).1
        have h1 : xs.contains x = true := List.contains_iff_mem.2 hmem
        rw [h.1] at h1; cases h1
    · exact nodupStr_filter P h.2

theorem nodupStr_not_mem_of_head {x : String} {xs : List String}
    (h : nodupStr (x :: xs) = true) : x ∉ xs := by
  simp only [nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm
  have h1 : xs.contains x = true := List.contains_iff_mem.2 hm
  rw [h.1] at h1; cases h1

/-- Evaluating `proj n idx stTm` when `stTm` evaluates to `tupV vs` of length `n`. -/
theorem ev_proj_of_tupV {A : Env} {stTm : Tm} {vs : List Val}
    (hst : ev C A stTm = .ok (tupV vs)) :
    ∀ (idx : Nat) (hidx : idx < vs.length),
      ev C A (proj vs.length idx stTm) = .ok (vs[idx]'hidx) := by
  have aux : ∀ (l : List Val) (t : Tm), ev C A t = .ok (tupV l) →
      ∀ (idx : Nat) (hidx : idx < l.length), ev C A (proj l.length idx t) = .ok (l[idx]'hidx) := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons v0 l' ih =>
      intro t ht idx hidx
      cases l' with
      | nil =>
        have hi0 : idx = 0 := by simp at hidx; omega
        subst hi0
        simpa [proj, tupV] using ht
      | cons v1 l'' =>
        cases idx with
        | zero =>
          simp only [List.length_cons, proj, ev, denWith] at ht ⊢
          rw [show denWith C A t = .ok (Val.pair v0 (tupV (v1 :: l''))) from ht]
          rfl
        | succ idx' =>
          have ht_snd : ev C A (.op1 .snd t) = .ok (tupV (v1 :: l'')) := by
            simp only [ev, denWith] at ht ⊢
            rw [show denWith C A t = .ok (Val.pair v0 (tupV (v1 :: l''))) from ht]
            rfl
          have hstep := ih (.op1 .snd t) ht_snd idx' (by simp at hidx; omega)
          simpa [List.length_cons, proj] using hstep
  exact aux vs stTm hst

theorem proj_cb_of {N n j : Nat} {t : Tm} (ht : cbelow N t = true) :
    cbelow N (proj n j t) = true := by
  induction n generalizing j t with
  | zero => exact ht
  | succ n ih =>
    cases n with
    | zero => exact ht
    | succ n' =>
      cases j with
      | zero => simp [proj, cbelow, ht]
      | succ j' => exact ih (by simp [cbelow, ht])

/-- `bindState` inside `loopK`'s `$after` join point unpacks `stTm` into `ls.zip stateTys`,
then drops `hidden`, restoring `EnvRel`, `NodupEnv`, `FreshDollar`, and `NC` for the post-loop
continuation `after`. -/
theorem bindState_after_ok {K : List CTy} {A : Env} {sBase s0 : St}
    {ls hidden : List String} {stateTys : List RTy} {stTm : Tm} {dvs : List DV}
    {ρ_ext ρ_exit : VEnv}
    (hnd_base : NodupEnv sBase) (hfd_base : FreshDollar sBase)
    (hnd_ls : nodupStr ls = true)
    (hlen_tys : stateTys.length = ls.length)
    (hfilter_eq : ls.filter (fun x => !hidden.contains x) = sBase.env.map (·.1))
    (hst_cb : cbelow s0.fns.size stTm = true)
    (hst_ev : ev C A stTm = .ok (tupV (encs K dvs)))
    (hdvs_tys : Forall2 (fun T dv => TyOK K T dv) stateTys dvs)
    (hdvs_lu : Forall2 (fun x dv => ρ_ext.lookup x = some dv) ls dvs)
    (hdom_exit : ∀ x, (ρ_exit.lookup x).isSome = true ↔ x ∈ sBase.env.map (·.1))
    (hagree_exit : ∀ x ∈ sBase.env.map (·.1), ρ_exit.lookup x = ρ_ext.lookup x)
    (hF_le : sBase.fns.size ≤ s0.fns.size)
    (heff0 : s0.eff = #[]) (hhw0 : ∀ e ∈ s0.helpers, e.2 < s0.fns.size) :
    let rawEnv := (ls.zip stateTys).zipIdx.map fun ((x, T), j) => (x, (⟨proj ls.length j stTm, T⟩ : TT))
    let kept := rawEnv.map (·.1) |>.filter fun x => !hidden.contains x
    let finalEnv := rawEnv.filter fun p => kept.contains p.1
    let s1 : St := { s0 with env := finalEnv }
    NC Tot s1 ∧ NodupEnv s1 ∧ FreshDollar s1 ∧ EnvRel C K A ρ_exit s1.env := by
  intro rawEnv kept finalEnv s1
  have hraw_keys : rawEnv.map (·.1) = ls := by
    have aux : ∀ (xs : List String) (ts : List RTy) (k : Nat), ts.length = xs.length →
        (((xs.zip ts).zipIdx k).map fun ((x, T), j) => (x, (⟨proj ls.length j stTm, T⟩ : TT))).map (·.1) = xs := by
      intro xs
      induction xs with
      | nil => intro ts k hlen; cases ts with | nil => rfl | cons _ _ => simp at hlen
      | cons x xs' ih =>
        intro ts k hlen
        cases ts with
        | nil => simp at hlen
        | cons T ts' =>
          simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
          exact congrArg (x :: ·) (ih ts' (k + 1) (by simp at hlen; omega))
    exact aux ls stateTys 0 hlen_tys
  have hkept_eq : kept = sBase.env.map (·.1) := by
    simp only [kept, hraw_keys, hfilter_eq]
  have hfinal_keys : finalEnv.map (·.1) = sBase.env.map (·.1) := by
    have aux : ∀ (l : List (String × TT)), (l.filter fun p => kept.contains p.1).map (·.1) = (l.map (·.1)).filter fun x => kept.contains x := by
      intro l
      induction l with
      | nil => rfl
      | cons p l' ih =>
        by_cases hc : kept.contains p.1 = true
        · simp only [List.filter_cons, hc, ↓reduceIte, List.map_cons, ih]
        · have hcf : kept.contains p.1 = false := Bool.eq_false_iff.2 hc
          simp only [List.filter_cons, hcf, Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
    rw [aux rawEnv, hraw_keys, hkept_eq]
    have hsub : ∀ x ∈ ls, (sBase.env.map (·.1)).contains x = !hidden.contains x := by
      intro x hx
      cases hc : (sBase.env.map (·.1)).contains x with
      | true =>
        have hmem := List.contains_iff_mem.1 hc
        rw [← hfilter_eq, List.mem_filter] at hmem
        exact hmem.2.symm
      | false =>
        cases hh : (!hidden.contains x) with
        | false => rfl
        | true =>
          have hmem : x ∈ sBase.env.map (·.1) := by rw [← hfilter_eq]; exact List.mem_filter.2 ⟨hx, hh⟩
          have hc' : (sBase.env.map (·.1)).contains x = true := List.contains_iff_mem.2 hmem
          rw [hc] at hc'; cases hc'
    have hfe : ls.filter (fun x => (sBase.env.map (·.1)).contains x) = ls.filter (fun x => !hidden.contains x) :=
      List.filter_congr fun x hx => hsub x hx
    rw [hfe, hfilter_eq]
  have hnd1 : NodupEnv s1 := by
    simp only [NodupEnv, s1, hfinal_keys]; exact hnd_base
  have hlen1 : s1.env.length = sBase.env.length := by
    have := congrArg List.length hfinal_keys
    simpa [s1] using this
  have hfd1 : FreshDollar s1 := by
    intro p hp
    have hmem : p.1 ∈ sBase.env.map (·.1) := by
      rw [← hfinal_keys]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hmem
    have hd := hfd_base q hq
    rw [hqp] at hd
    exact dollarKeyOK_mono hF_le (.inr (by rw [hlen1]; exact Nat.le_refl _)) hd
  have hN1 : NC Tot s1 := by
    refine ⟨fun p hp => ?_, by simp [s1, heff0], by simp [s1, heff0], hhw0⟩
    have hmem_raw : p ∈ rawEnv := (List.mem_filter.1 hp).1
    obtain ⟨⟨⟨x, T⟩, j⟩, -, rfl⟩ := List.mem_map.1 hmem_raw
    exact proj_cb_of hst_cb
  -- Prove `EnvRel C K A ρ_exit finalEnv`
  have hdvs_len : dvs.length = ls.length := hdvs_lu.length.symm
  have hraw_lookup : ∀ (i : Nat) (hi : i < ls.length),
      rawEnv.lookup (ls[i]'hi) = some ⟨proj ls.length i stTm, stateTys[i]'(by omega)⟩ := by
    have aux : ∀ (xs : List String) (ts : List RTy) (k : Nat)
        (hlen : ts.length = xs.length) (hnd : nodupStr xs = true)
        (i : Nat) (hi : i < xs.length),
          (((xs.zip ts).zipIdx k).map fun ((x, T), j) => (x, (⟨proj ls.length j stTm, T⟩ : TT))).lookup (xs[i]'hi) =
            some ⟨proj ls.length (k + i) stTm, ts[i]'(by omega)⟩ := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ hi; simp at hi
      | cons x0 xs' ih =>
        intro ts k hlen hnd i hi
        cases ts with
        | nil => simp at hlen
        | cons T0 ts' =>
          simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
          cases i with
          | zero => simp [List.lookup_cons]
          | succ i' =>
            have hne : (xs'[i']'(by simp at hi; omega) == x0) = false := by
              have hnot := nodupStr_not_mem_of_head hnd
              cases heq : (xs'[i']'(by simp at hi; omega) == x0) with
              | false => rfl
              | true =>
                have h1 : xs'[i']'(by simp at hi; omega) = x0 := by simpa using heq
                exact absurd (h1 ▸ List.getElem_mem (by simp at hi; omega)) hnot
            simp only [List.getElem_cons_succ, List.lookup_cons, hne]
            have hrec := ih ts' (k + 1) (by simp at hlen; omega)
              (by simp only [nodupStr, Bool.and_eq_true] at hnd; exact hnd.2) i' (by simp at hi; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    intro i hi; simpa using aux ls stateTys 0 hlen_tys hnd_ls i hi
  have hty_get : ∀ (i : Nat) (hi : i < ls.length),
      TyOK K (stateTys[i]'(by omega)) (dvs[i]'(by omega)) := by
    have aux : ∀ (ts : List RTy) (ds : List DV) (hf : Forall2 (fun T dv => TyOK K T dv) ts ds),
        ∀ (i : Nat) (hi : i < ts.length), TyOK K (ts[i]'hi) (ds[i]'(by rw [← hf.length]; exact hi)) := by
      intro ts
      induction ts with
      | nil => intro _ _ _ hi; simp at hi
      | cons T0 ts' ih =>
        intro ds hf i hi
        cases ds with
        | nil => exact hf.elim
        | cons d0 ds' =>
          cases i with
          | zero => exact hf.1
          | succ i' => exact ih ds' hf.2 i' (by simp at hi; omega)
    intro i hi; exact aux stateTys dvs hdvs_tys i (by omega)
  have hlu_get : ∀ (i : Nat) (hi : i < ls.length),
      ρ_ext.lookup (ls[i]'hi) = some (dvs[i]'(by omega)) := by
    have aux : ∀ (xs : List String) (ds : List DV) (hf : Forall2 (fun x dv => ρ_ext.lookup x = some dv) xs ds),
        ∀ (i : Nat) (hi : i < xs.length), ρ_ext.lookup (xs[i]'hi) = some (ds[i]'(by rw [← hf.length]; exact hi)) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ hi; simp at hi
      | cons x0 xs' ih =>
        intro ds hf i hi
        cases ds with
        | nil => exact hf.elim
        | cons d0 ds' =>
          cases i with
          | zero => exact hf.1
          | succ i' => exact ih ds' hf.2 i' (by simp at hi; omega)
    intro i hi; exact aux ls dvs hdvs_lu i hi
  have henv1 : EnvRel C K A ρ_exit s1.env := by
    intro x
    show match ρ_exit.lookup x, finalEnv.lookup x with
      | some dv, some v => Rel C K A dv v
      | none, none => True
      | _, _ => False
    rw [lookup_filter_contains x, hkept_eq]
    by_cases hx : x ∈ sBase.env.map (·.1)
    · have hcont : (sBase.env.map (·.1)).contains x = true := List.contains_iff_mem.2 hx
      simp only [hcont, ↓reduceIte]
      have hx_ls : x ∈ ls := by rw [← hfilter_eq, List.mem_filter] at hx; exact hx.1
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx_ls
      rw [hraw_lookup i hi, hagree_exit _ hx, hlu_get i hi]
      have hlen_enc : (encs K dvs).length = ls.length := by rw [encs_length, hdvs_len]
      have hev_i : ev C A (proj ls.length i stTm) = .ok (enc K (dvs[i]'(by omega))) := by
        have h1 := ev_proj_of_tupV (C := C) hst_ev i (by omega)
        have hget : (encs K dvs)[i]'(by omega) = enc K (dvs[i]'(by omega)) := by
          have hopt := encs_getElem? K dvs i
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
          exact Option.some.inj hopt
        rw [hget] at h1
        simpa [hlen_enc] using h1
      exact ⟨hev_i, hty_get i hi⟩
    · have hcont : (sBase.env.map (·.1)).contains x = false := by
        cases hc : (sBase.env.map (·.1)).contains x with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.1 hc) hx
      simp only [hcont, Bool.false_eq_true, ↓reduceIte]
      cases hrx : ρ_exit.lookup x with
      | none => trivial
      | some _ => exact absurd ((hdom_exit x).1 (by rw [hrx]; rfl)) hx
  exact ⟨hN1, hnd1, hfd1, henv1⟩

/-! ## Section 2: Soundness of `loopK` (`for` and `while`) -/

/-- Outcome predicate for a `loopK` recursive function `lf` before the `$after` join point. -/
def LoopFnOK (C : Nat → Val → Res) (K : List CTy) (p : Program) (cx : Ctx)
    (ls hidden : List String) (stateTys : List RTy) (ctl : Option Nat)
    (o : R CoreSem.Out) (res : Res) : Prop :=
  match o with
  | .err => True
  | .trap => res = .trap
  | .ok (.brk _) => False
  | .ok (.ret dv ρ_ret) =>
    match ctl with
    | none => False
    | some d =>
      match cx.self with
      | some f =>
        match encFinal p K (f.params.filter (·.mode == .refMut)) dv ρ_ret with
        | some fv => res = .ok (.tag d 1 fv)
        | none => True
      | none => res = .ok (.tag d 1 (enc K dv))
  | .ok (.val _ ρ_exit) =>
    ∃ (ρ_ext : VEnv) (dvs : List DV),
      Forall2 (fun T dv => TyOK K T dv) stateTys dvs ∧
      Forall2 (fun x dv => ρ_ext.lookup x = some dv) ls dvs ∧
      (∀ x ∈ ls.filter (fun x => !hidden.contains x), ρ_exit.lookup x = ρ_ext.lookup x) ∧
      res = .ok (match ctl with
        | some d => .tag d 0 (tupV (encs K dvs))
        | none => tupV (encs K dvs))

/-- Soundness of the `$after` join point and final `emit (.call j (.call lf callTm))` at the end
of `loopK` (shared by `for` and `while` loops). -/
theorem loopK_after_ok [Unf C sf] {cx : Ctx} {k : K} {after : M Tm}
    {fname : String} {ls hidden : List String} {stateTys : List RTy} {ctl : Option Nat}
    {resTy : RTy} {lf : Nat}
    (hkS : KStruct C Tot sf cx k) (haS : NextStruct C Tot sf cx after)
    {sBase s_lf s' : St} {t : Tm}
    (h : (do
        let callTm ← localsTuple ls []
        let (j, _) ← mkJoin s!"{fname}$after" k.resTy false [resTy] fun _ xs => do
          let r := (xs.headD ⟨.lit .unit, .unit⟩).tm
          let n := ls.length
          let bindState (st : Tm) : M Unit := do
            let tys := stateTys
            modify fun s => { s with env := (ls.zip tys).zipIdx.map fun ((x, T), j) => (x, ⟨proj n j st, T⟩) }
            restoreScope ((← get).env.map (·.1) |>.filter fun x => !hidden.contains x)
          Option.casesOn (motive := fun _ => M Tm) ctl
            (do bindState r; after)
            (fun _ => do
              let retTm ← match k.ret with
                | some f => f (.op1 (.untag 1) r)
                | none => refuse "`return` outside a function"
              bindState (.op1 (.untag 0) r)
              let cont ← after
              pure (.ite (.op1 (.isTag 1) r) retTm cont))
        emit (.call j (.call lf callTm)) : M Tm) s_lf = .ok (t, s')) :
    KF s_lf s' ∧ GS C Tot sf cx.prog s_lf s' ∧
    (∀ A, allOk C A s_lf.eff.toList = false → ev C A t = .trap) ∧
    (∀ A callTm, localsTuple ls [] s_lf = .ok (callTm, s_lf) →
      ev C A callTm = .trap → ev C A t = .trap) ∧
    (nodupStr ls = true → stateTys.length = ls.length →
      ls.filter (fun x => !hidden.contains x) = sBase.env.map (·.1) →
      sBase.fns.size ≤ s_lf.fns.size → lf < s_lf.fns.size →
      resTy = Option.casesOn (motive := fun _ => RTy) ctl (tupleTy stateTys) (fun d => .data d) →
      ∀ K M brkNames RNext RRet RBrk,
        KSem C Tot sf cx K M k brkNames RRet RBrk →
        NextSem C Tot sf cx K M sBase.fns.size after RNext →
        ∀ A ρ_base O callTm callVal (o : R CoreSem.Out),
          NC Tot s_lf → NodupEnv sBase → FreshDollar sBase →
          GP C Tot sf cx.prog O s_lf s' K M →
          allOk C A s_lf.eff.toList = true →
          localsTuple ls [] s_lf = .ok (callTm, s_lf) →
          ev C A callTm = .ok callVal →
          HasScope cx.muts ρ_base →
          (∀ x, (ρ_base.lookup x).isSome = true ↔ x ∈ sBase.env.map (·.1)) →
          (∀ dv ρ', o = .ok (.val dv ρ') → ∀ x, (ρ'.lookup x).isSome = (ρ_base.lookup x).isSome) →
          LoopFnOK C K cx.prog cx ls hidden stateTys ctl o (C lf callVal) →
          OutK (fun _ ρ' x => RNext ρ' x) RRet RBrk o (ev C A t)) := by
  obtain ⟨callTm0, s1, hloc, h2⟩ := bind_ok h
  obtain ⟨hs1, _, _, _⟩ := localsTuple_ok hloc; subst s1
  obtain ⟨⟨j, ls_j⟩, s2, hmj, h3⟩ := bind_ok h2
  obtain ⟨hj_eq, _, bTm, inner, hbody, hs2⟩ := mkJoin_ok (C := C) (sf := sf) hmj
  obtain ⟨rfl, hs'⟩ := emit_ok h3
  -- Unpack `mkJoin` body frame
  let nm := s!"{s!"{fname}$after"}${s_lf.fns.size}"
  let sPush : St := { s_lf with fns := s_lf.fns.push (nm, { arg := tupleTy [resTy], ret := k.resTy, body := .trap k.resTy }) }
  let sBody0 : St := { sPush with env := [], eff := #[] }
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append, List.length_nil,
    List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.headD_cons, Nat.zero_add, proj,
    List.length_cons, hj_eq] at hbody hs2
  have hkf_emit : KF s2 s' := by rw [hs']; exact KF.of_eq rfl rfl rfl
  have hgs_emit : GS C Tot sf cx.prog s2 s' := by rw [hs']; exact GS.of_eq rfl
  have hs2_eff : s2.eff = s_lf.eff := by rw [hs2]
  have hs_after_setup : KF sBody0 inner ∧ GS C Tot sf cx.prog sBody0 inner ∧
      (nodupStr ls = true → stateTys.length = ls.length →
        ls.filter (fun x => !hidden.contains x) = sBase.env.map (·.1) →
        sBase.fns.size ≤ s_lf.fns.size →
        ∀ K M brkNames RNext RRet RBrk,
          KSem C Tot sf cx K M k brkNames RRet RBrk →
          NextSem C Tot sf cx K M sBase.fns.size after RNext →
          ∀ ρ_base O resVal (o : R CoreSem.Out),
            NC Tot s_lf → NodupEnv sBase → FreshDollar sBase →
            GP C Tot sf cx.prog (s_lf.fns.size :: O) sBody0 inner K M →
            HasScope cx.muts ρ_base →
            (∀ x, (ρ_base.lookup x).isSome = true ↔ x ∈ sBase.env.map (·.1)) →
            (∀ dv ρ', o = .ok (.val dv ρ') → ∀ x, (ρ'.lookup x).isSome = (ρ_base.lookup x).isSome) →
            LoopFnOK C K cx.prog cx ls hidden stateTys ctl o (.ok resVal) →
            OutK (fun _ ρ' x => RNext ρ' x) RRet RBrk o (ev C (fun _ => resVal) bTm)) ∧
      (∀ d, ctl = some d → k.ret.isSome = true) := by
    cases ctl with
    | none =>
      simp only [] at hbody
      obtain ⟨_, sB2, hbindSt, hbody3⟩ := bind_ok hbody
      obtain ⟨_, sB1, hm1, hbindSt1⟩ := bind_ok hbindSt
      have hsB1 := modify_ok hm1
      obtain ⟨stB1, sB1a, hg1, hbindSt2⟩ := bind_ok hbindSt1
      obtain ⟨hstB1, hsB1a⟩ := get_ok hg1; rw [hstB1, hsB1a] at hbindSt2
      have hsB2 := restoreScope_ok hbindSt2
      obtain ⟨kfA, gsA, _⟩ := haS _ _ _ hbody3
      have kf02 : KF sBody0 sB2 := by rw [hsB2, hsB1]; exact KF.of_eq rfl rfl rfl
      refine ⟨kf02.trans kfA, GS.transK kf02 kfA (by rw [hsB2, hsB1]; exact GS.of_eq rfl) gsA, ?_, fun d hd => by cases hd⟩
      intro hnd_ls hlen_tys hfilter_eq hF_base K M brkNames RNext RRet RBrk hkSem haSem ρ_base O resVal o hN_lf hnd_b hfd_b hGP_B hsc_b hdom_b hdom_o hloop
      cases o with
      | err => trivial
      | trap => simp [LoopFnOK] at hloop
      | ok out =>
        cases out with
        | brk _ => exact hloop.elim
        | ret _ _ => exact hloop.elim
        | val dv ρ_exit =>
          obtain ⟨ρ_ext, dvs, hdvs_tys, hdvs_lu, hagree, hres_eq⟩ := hloop
          simp only [Res.ok.injEq] at hres_eq
          have hst_ev : ev C (fun _ => resVal) (.var 0) = .ok (tupV (encs K dvs)) := by
            simp [ev, denWith, hres_eq]
          have hN_B0 : NC Tot sBody0 := ⟨by simp [sBody0], by simp [sBody0], by simp [sBody0],
            by simp only [sBody0, sPush]; exact fun e he => Nat.lt_trans (hN_lf.2.2.2 e he) (by simp)⟩
          have hdom_exit : ∀ x, (ρ_exit.lookup x).isSome = true ↔ x ∈ sBase.env.map (·.1) := by
            intro x; rw [hdom_o dv ρ_exit rfl x]; exact hdom_b x
          have hagree' : ∀ x ∈ sBase.env.map (·.1), ρ_exit.lookup x = ρ_ext.lookup x := by
            intro x hx; exact hagree x (by rw [hfilter_eq]; exact hx)
          have hF_le : sBase.fns.size ≤ sBody0.fns.size := Nat.le_trans hF_base (by simp [sBody0, sPush])
          obtain ⟨hN2, hnd2, hfd2, henv2⟩ := bindState_after_ok (C := C) (Tot := Tot)
            (sBase := sBase) (s0 := sBody0) (stTm := .var 0)
            hnd_b hfd_b hnd_ls hlen_tys hfilter_eq rfl hst_ev hdvs_tys hdvs_lu hdom_exit hagree' hF_le rfl hN_B0.2.2.2
          have hsB2_eq : sB2 = { sBody0 with env := (((ls.zip stateTys).zipIdx.map fun ((x, T), j) => (x, (⟨proj ls.length j (.var 0), T⟩ : TT))).filter fun p => (((ls.zip stateTys).zipIdx.map fun ((x, T), j) => (x, (⟨proj ls.length j (.var 0), T⟩ : TT))).map (·.1) |>.filter fun x => !hidden.contains x).contains p.1) } := by
            rw [hsB2, hsB1]
          have hsc_exit : HasScope cx.muts ρ_exit :=
            hasScope_of_dom hsc_b (fun x hx => by rw [hdom_o dv ρ_exit rfl x]; exact hx)
          exact haSem sB2 inner bTm hbody3 (fun _ => resVal) ρ_exit (s_lf.fns.size :: O)
            (by rw [hsB2_eq]; exact hN2) (by rw [hsB2_eq]; exact hnd2) (by rw [hsB2_eq]; exact hfd2)
            (by rw [hsB2_eq]; exact hF_le) (hGP_B.sub kf02 (KF.refl inner))
            (by rw [hsB2_eq]; exact henv2) hsc_exit (by rw [hsB2_eq]; rfl)
    | some d =>
      simp only [] at hbody
      cases hkr : k.ret with
      | none =>
        simp only [hkr] at hbody
        obtain ⟨_, _, href, _⟩ := bind_ok hbody; exact absurd href refuse_ne
      | some kr =>
        simp only [hkr] at hbody
        obtain ⟨retTm, sR, hret, hbody1⟩ := bind_ok hbody
        obtain ⟨kfR, gsR, hReff, -, -⟩ := hkS.1 kr hkr _ _ _ _ hret
        obtain ⟨_, sB2, hbindSt, hbody4⟩ := bind_ok hbody1
        obtain ⟨_, sB1, hm1, hbindSt1⟩ := bind_ok hbindSt
        have hsB1 := modify_ok hm1
        obtain ⟨stB1, sB1a, hg1, hbindSt2⟩ := bind_ok hbindSt1
        obtain ⟨hstB1, hsB1a⟩ := get_ok hg1; rw [hstB1, hsB1a] at hbindSt2
        have hsB2 := restoreScope_ok hbindSt2
        obtain ⟨contTm, sC, hcont, hbody5⟩ := bind_ok hbody4
        obtain ⟨hbTm, hsC⟩ := pure_ok hbody5; subst sC
        obtain ⟨kfA, gsA, _⟩ := haS _ _ _ hcont
        have kfR2 : KF sR sB2 := by rw [hsB2, hsB1]; exact KF.of_eq rfl rfl rfl
        refine ⟨kfR.trans (kfR2.trans kfA), GS.transK kfR (kfR2.trans kfA) gsR (GS.transK kfR2 kfA (by rw [hsB2, hsB1]; exact GS.of_eq rfl) gsA), ?_, fun _ _ => by simp [hkr]⟩
        intro hnd_ls hlen_tys hfilter_eq hF_base K M brkNames RNext RRet RBrk hkSem haSem ρ_base O resVal o hN_lf hnd_b hfd_b hGP_B hsc_b hdom_b hdom_o hloop
        have hN_B0 : NC Tot sBody0 := ⟨by simp [sBody0], by simp [sBody0], by simp [sBody0],
          by simp only [sBody0, sPush]; exact fun e he => Nat.lt_trans (hN_lf.2.2.2 e he) (by simp)⟩
        cases o with
        | err => trivial
        | trap => simp [LoopFnOK] at hloop
        | ok out =>
          cases out with
          | brk _ => exact hloop.elim
          | ret dv ρ_ret =>
            simp only [LoopFnOK] at hloop
            cases hself : cx.self with
            | none =>
              simp only [hself] at hloop
              have hres_eq : resVal = .tag d 1 (enc K dv) := Option.some.inj (by simpa using hloop)
              have hret_ev := hkSem.1 kr hkr (.op1 (.untag 1) (.var 0)) sBody0 sR retTm hret
                (fun _ => resVal) (s_lf.fns.size :: O) hN_B0 rfl
                (hGP_B.sub (KF.refl sBody0) (kfR2.trans kfA)) rfl dv ρ_ret
              simp only [hself] at hret_ev
              have huntag : ev C (fun _ => resVal) (.op1 (.untag 1) (.var 0)) = .ok (enc K dv) := by
                simp [ev, denWith, Res.bind, hres_eq, Op1.eval, Res.ofOption]
              rw [hbTm]
              have hite : ev C (fun _ => resVal) (.ite (.op1 (.isTag 1) (.var 0)) retTm contTm) =
                  ev C (fun _ => resVal) retTm := by
                simp [ev, denWith, Res.bind, hres_eq, Op1.eval, Res.ofOption, Res.sel]
              rw [hite]
              exact hret_ev huntag
            | some f =>
              simp only [hself] at hloop
              cases henc : encFinal cx.prog K (f.params.filter (·.mode == .refMut)) dv ρ_ret with
              | none =>
                exact hkSem.2.2.2.2 (by simp [hkr]) f hself dv ρ_ret _ henc
              | some fv =>
                simp only [henc, Res.ok.injEq] at hloop
                have hret_ev := hkSem.1 kr hkr (.op1 (.untag 1) (.var 0)) sBody0 sR retTm hret
                  (fun _ => resVal) (s_lf.fns.size :: O) hN_B0 rfl
                  (hGP_B.sub (KF.refl sBody0) (kfR2.trans kfA)) rfl dv ρ_ret
                simp only [hself, henc] at hret_ev
                have huntag : ev C (fun _ => resVal) (.op1 (.untag 1) (.var 0)) = .ok fv := by
                  simp [ev, denWith, Res.bind, hloop, Op1.eval, Res.ofOption]
                rw [hbTm]
                have hite : ev C (fun _ => resVal) (.ite (.op1 (.isTag 1) (.var 0)) retTm contTm) =
                    ev C (fun _ => resVal) retTm := by
                  simp [ev, denWith, Res.bind, hloop, Op1.eval, Res.ofOption, Res.sel]
                rw [hite]
                exact hret_ev huntag
          | val dv ρ_exit =>
            obtain ⟨ρ_ext, dvs, hdvs_tys, hdvs_lu, hagree, hres_eq⟩ := hloop
            simp only [Res.ok.injEq] at hres_eq
            have hst_ev : ev C (fun _ => resVal) (.op1 (.untag 0) (.var 0)) = .ok (tupV (encs K dvs)) := by
              simp [ev, denWith, Res.bind, hres_eq, Op1.eval, Res.ofOption]
            have hdom_exit : ∀ x, (ρ_exit.lookup x).isSome = true ↔ x ∈ sBase.env.map (·.1) := by
              intro x; rw [hdom_o dv ρ_exit rfl x]; exact hdom_b x
            have hagree' : ∀ x ∈ sBase.env.map (·.1), ρ_exit.lookup x = ρ_ext.lookup x := by
              intro x hx; exact hagree x (by rw [hfilter_eq]; exact hx)
            have hF_le : sBase.fns.size ≤ sR.fns.size :=
              Nat.le_trans hF_base (Nat.le_trans (by simp [sBody0, sPush]) kfR.fns.size)
            obtain ⟨hN2, hnd2, hfd2, henv2⟩ := bindState_after_ok (C := C) (Tot := Tot)
              (sBase := sBase) (s0 := sR) (stTm := .op1 (.untag 0) (.var 0))
              hnd_b hfd_b hnd_ls hlen_tys hfilter_eq rfl hst_ev hdvs_tys hdvs_lu hdom_exit hagree' hF_le hReff (kfR.fns.hw hN_B0.2.2.2)
            have hsB2_eq : sB2 = { sR with env := (((ls.zip stateTys).zipIdx.map fun ((x, T), j) => (x, (⟨proj ls.length j (.op1 (.untag 0) (.var 0)), T⟩ : TT))).filter fun p => (((ls.zip stateTys).zipIdx.map fun ((x, T), j) => (x, (⟨proj ls.length j (.op1 (.untag 0) (.var 0)), T⟩ : TT))).map (·.1) |>.filter fun x => !hidden.contains x).contains p.1) } := by
              rw [hsB2, hsB1]
            have hsc_exit : HasScope cx.muts ρ_exit :=
              hasScope_of_dom hsc_b (fun x hx => by rw [hdom_o dv ρ_exit rfl x]; exact hx)
            rw [hbTm]
            have hite : ev C (fun _ => resVal) (.ite (.op1 (.isTag 1) (.var 0)) retTm contTm) =
                ev C (fun _ => resVal) contTm := by
              simp [ev, denWith, Res.bind, hres_eq, Op1.eval, Res.ofOption, Res.sel]
            rw [hite]
            exact haSem sB2 inner contTm hcont (fun _ => resVal) ρ_exit (s_lf.fns.size :: O)
              (by rw [hsB2_eq]; exact hN2) (by rw [hsB2_eq]; exact hnd2) (by rw [hsB2_eq]; exact hfd2)
              (by rw [hsB2_eq]; exact hF_le) (hGP_B.sub (kfR.trans kfR2) (KF.refl inner))
              (by rw [hsB2_eq]; exact henv2) hsc_exit (by rw [hsB2_eq, hReff]; rfl)
  obtain ⟨kfB, gsB, hB_sem, hctl_ret⟩ := hs_after_setup
  obtain ⟨kfJ, gsJ, hqJ⟩ := mkJoin_close (C := C) (Tot := Tot) (sf := sf) (p := cx.prog)
    (s := s_lf) (s' := s2) (inner := inner) (nm := nm) (argT := tupleTy [resTy]) (retT := k.resTy)
    (bTm := bTm) (env' := []) hs2 kfB gsB
  refine ⟨kfJ.trans hkf_emit, GS.transK kfJ hkf_emit gsJ hgs_emit, ?_, ?_, ?_⟩
  · intro A hbad
    rw [ev_seqs, hs2_eff, hbad]; rfl
  · intro A callTm hloc' htrap
    have hct : callTm = callTm0 := by
      have h1 := hloc; rw [hloc', Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.1
    subst hct
    rw [ev_seqs]
    split
    · simp only [ev, denWith]; rw [show denWith C A callTm = .trap from htrap]; rfl
    · rfl
  · intro hnd_ls hlen_tys hfilter_eq hF_base hlf_lt hresTy K M brkNames RNext RRet RBrk hkSem haSem A ρ_base O callTm callVal o hN_lf hnd_b hfd_b hG hok hloc' hcall_ev hsc_b hdom_b hdom_o hloop
    have hct : callTm = callTm0 := by
      have h1 := hloc; rw [hloc', Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.1
    subst hct
    rw [ev_seqs, hs2_eff, ite_eq_left hok]
    obtain ⟨hqB, hsf_j⟩ := hqJ K O (hG.q.sub (KF.refl s_lf) hkf_emit)
    have hGP_B : GP C Tot sf cx.prog (s_lf.fns.size :: O) sBody0 inner K M :=
      ⟨hqB, fun g gi hgi hci m' hm => hG.call g gi (by rw [hs', hs2]; exact hgi) hci m' hm, hG.dok, hG.hok⟩
    cases o with
    | err => trivial
    | trap =>
      simp only [LoopFnOK] at hloop
      simp only [ev, denWith]
      rw [show denWith C A callTm = .ok callVal from hcall_ev]
      simp only [Res.bind]; rw [hloop]; rfl
    | ok out =>
      cases hcf : C lf callVal with
      | more => exact absurd hcf (NoMore.ne lf callVal)
      | trap =>
        cases out with
        | brk _ => exact hloop.elim
        | val _ _ => obtain ⟨_, _, _, _, _, heq⟩ := hloop; rw [hcf] at heq; cases heq
        | ret dv ρ_ret =>
          cases hctl : ctl with
          | none => simp [LoopFnOK, hctl] at hloop
          | some d =>
            simp only [LoopFnOK, hctl, hcf] at hloop
            cases hself : cx.self with
            | none => simp [hself] at hloop
            | some f =>
              simp only [hself] at hloop
              cases henc : encFinal cx.prog K (f.params.filter (·.mode == .refMut)) dv ρ_ret with
              | some fv => simp [henc] at hloop
              | none => exact hkSem.2.2.2.2 (hctl_ret d hctl) f hself dv ρ_ret _ henc
      | ok resVal =>
        have hev_j : ev C A (.call j (.call lf callTm)) = ev C (fun _ => resVal) bTm := by
          simp only [ev, denWith]
          rw [show denWith C A callTm = .ok callVal from hcall_ev]
          simp only [Res.bind, hcf, hj_eq]
          rw [Unf.unf (C := C) (sf := sf), hsf_j]
        rw [hev_j]
        exact hB_sem hnd_ls hlen_tys hfilter_eq hF_base K M brkNames RNext RRet RBrk hkSem haSem ρ_base O resVal (.ok out)
          hN_lf hnd_b hfd_b hGP_B hsc_b hdom_b hdom_o (by rw [hcf] at hloop; exact hloop)

/-- Helper for `done names` inside `loopK`. -/
theorem loopK_done_ok {names : List String} {stateTys : List RTy} {ctl : Option Nat}
    {s0 s1 : St} {t : Tm}
    (hlen : names.length = stateTys.length)
    (h : (do
        checkLocalTys (names.zip stateTys)
        let lt ← localsTuple names []
        emit (Option.casesOn (motive := fun _ => Tm) ctl lt (fun d => .op1 (.tag d 0) lt)) : M Tm) s0 = .ok (t, s1)) :
    s1 = { s0 with eff := #[] } ∧
    (∀ A, allOk C A s0.eff.toList = false → ev C A t = .trap) ∧
    ∀ K A ρ0, EnvRel C K A ρ0 s0.env → HasScope names ρ0 → allOk C A s0.eff.toList = true →
      ∃ dvs,
        Forall2 (fun T dv => TyOK K T dv) stateTys dvs ∧
        Forall2 (fun x dv => ρ0.lookup x = some dv) names dvs ∧
        ev C A t = .ok (match ctl with
          | some d => .tag d 0 (tupV (encs K dvs))
          | none => tupV (encs K dvs)) := by
  obtain ⟨_, sa, hchk, h1⟩ := bind_ok h
  obtain ⟨hsa, hty_ok⟩ := checkLocalTys_ok hchk; subst sa
  obtain ⟨lt, sb, hloc, h2⟩ := bind_ok h1
  obtain ⟨hsb, ts, hts, rfl⟩ := localsTuple_ok hloc; subst sb
  obtain ⟨rfl, rfl⟩ := emit_ok h2
  refine ⟨rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl, fun K A ρ0 hρ0 hsc hok => ?_⟩
  rw [ev_seqs, ite_eq_left hok]
  have aux : ∀ (ns : List String) (tys : List RTy) (ys : List TT),
      ns.length = tys.length →
      Forall2 (fun nm tt => s0.env.lookup nm = some tt) ns ys →
      (∀ p ∈ ns.zip tys, ∃ v, s0.env.lookup p.1 = some v ∧ v.ty = p.2) →
      (∀ x ∈ ns, (ρ0.lookup x).isSome = true) →
      ∃ dvs,
        Forall2 (fun T dv => TyOK K T dv) tys dvs ∧
        Forall2 (fun x dv => ρ0.lookup x = some dv) ns dvs ∧
        Forall2 (fun y dv => ev C A y.tm = .ok (enc K dv)) ys dvs := by
    intro ns
    induction ns with
    | nil =>
      intro tys ys hln hys _ _
      cases tys with
      | cons _ _ => simp at hln
      | nil =>
        cases ys with
        | cons _ _ => exact hys.elim
        | nil => exact ⟨[], trivial, trivial, trivial⟩
    | cons x0 ns' ih =>
      intro tys ys hln hys hty hsc0
      cases tys with
      | nil => simp at hln
      | cons T0 tys' =>
        cases ys with
        | nil => exact hys.elim
        | cons y0 ys' =>
          have hmem0 : (x0, T0) ∈ (x0 :: ns').zip (T0 :: tys') := by simp
          obtain ⟨v0, hv0_lu, hv0_ty⟩ := hty (x0, T0) hmem0
          dsimp only at hv0_lu hv0_ty
          have hy0_eq : y0 = v0 := by
            have h1 := hys.1; dsimp only at h1; rw [hv0_lu, Option.some.injEq] at h1; exact h1.symm
          subst hy0_eq
          have hr0 := hρ0 x0
          rw [hv0_lu] at hr0
          cases hrx : ρ0.lookup x0 with
          | none =>
            have h1 := hsc0 x0 (by simp); rw [hrx] at h1; cases h1
          | some dv0 =>
            rw [hrx] at hr0
            obtain ⟨dvs', h1, h2, h3⟩ := ih tys' ys' (by simp at hln; omega) hys.2
              (fun p hp => hty p (by simp [hp])) (fun z hz => hsc0 z (by simp [hz]))
            exact ⟨dv0 :: dvs', ⟨hv0_ty ▸ hr0.2, h1⟩, ⟨hrx, h2⟩, ⟨hr0.1, h3⟩⟩
  obtain ⟨dvs, h1, h2, h3⟩ := aux names stateTys ts hlen hts hty_ok hsc
  have hev_tup : ev C A (tupleTm (ts.map (·.tm) ++ [])) = .ok (tupV (encs K dvs)) := by
    simp only [List.append_nil]
    have h4 : Forall2 (fun t v => ev C A t = .ok v) (ts.map (·.tm)) (encs K dvs) := by
      have aux2 : ∀ (ys : List TT) (ds : List DV),
          Forall2 (fun y dv => ev C A y.tm = .ok (enc K dv)) ys ds →
          Forall2 (fun t v => ev C A t = .ok v) (ys.map (·.tm)) (encs K ds) := by
        intro ys
        induction ys with
        | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
        | cons y ys' ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
      exact aux2 ts dvs h3
    exact ev_tupleTm_ok h4
  refine ⟨dvs, h1, h2, ?_⟩
  cases ctl with
  | none => exact hev_tup
  | some d =>
    simp only [ev, denWith] at hev_tup ⊢
    rw [hev_tup]; rfl

/-- Helper for `again` inside `loopK`. -/
theorem loopK_again_ok {names : List String} {stateTys : List RTy} {me : Nat}
    {s0 s1 : St} {t : Tm}
    (hlen : names.length = stateTys.length)
    (h : (do
        restoreScope names
        checkLocalTys (names.zip stateTys)
        emit (.call me (← localsTuple names [])) : M Tm) s0 = .ok (t, s1)) :
    s1 = { s0 with env := s0.env.filter fun p => names.contains p.1, eff := #[] } ∧
    (∀ A, allOk C A s0.eff.toList = false → ev C A t = .trap) ∧
    ∀ K A ρ0, EnvRel C K A ρ0 s0.env → HasScope names ρ0 → allOk C A s0.eff.toList = true →
      ∃ dvs,
        Forall2 (fun T dv => TyOK K T dv) stateTys dvs ∧
        Forall2 (fun x dv => ρ0.lookup x = some dv) names dvs ∧
        ev C A t = C me (tupV (encs K dvs)) := by
  obtain ⟨_, sa, hrs, h1⟩ := bind_ok h
  have hsa := restoreScope_ok hrs; subst sa
  obtain ⟨_, sb, hchk, h2⟩ := bind_ok h1
  obtain ⟨hsb, hty_ok⟩ := checkLocalTys_ok hchk; subst sb
  obtain ⟨lt, sc, hloc, h3⟩ := bind_ok h2
  obtain ⟨hsc, ts, hts, rfl⟩ := localsTuple_ok hloc; subst sc
  obtain ⟨rfl, rfl⟩ := emit_ok h3
  refine ⟨rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl, fun K A ρ0 hρ0 hsc0 hok => ?_⟩
  rw [ev_seqs, ite_eq_left hok]
  have aux : ∀ (ns : List String) (tys : List RTy) (ys : List TT),
      ns.length = tys.length →
      Forall2 (fun nm tt => (s0.env.filter fun (n, _) => names.contains n).lookup nm = some tt) ns ys →
      (∀ p ∈ ns.zip tys, ∃ v, (s0.env.filter fun (n, _) => names.contains n).lookup p.1 = some v ∧ v.ty = p.2) →
      (∀ x ∈ ns, (ρ0.lookup x).isSome = true) →
      (∀ x ∈ ns, x ∈ names) →
      ∃ dvs,
        Forall2 (fun T dv => TyOK K T dv) tys dvs ∧
        Forall2 (fun x dv => ρ0.lookup x = some dv) ns dvs ∧
        Forall2 (fun y dv => ev C A y.tm = .ok (enc K dv)) ys dvs := by
    intro ns
    induction ns with
    | nil =>
      intro tys ys hln hys _ _ _
      cases tys with
      | cons _ _ => simp at hln
      | nil =>
        cases ys with
        | cons _ _ => exact hys.elim
        | nil => exact ⟨[], trivial, trivial, trivial⟩
    | cons x0 ns' ih =>
      intro tys ys hln hys hty hsc1 hsub
      cases tys with
      | nil => simp at hln
      | cons T0 tys' =>
        cases ys with
        | nil => exact hys.elim
        | cons y0 ys' =>
          have hmem0 : (x0, T0) ∈ (x0 :: ns').zip (T0 :: tys') := by simp
          obtain ⟨v0, hv0_lu, hv0_ty⟩ := hty (x0, T0) hmem0
          dsimp only at hv0_lu hv0_ty
          have hy0_eq : y0 = v0 := by
            have h1 := hys.1; dsimp only at h1; rw [hv0_lu, Option.some.injEq] at h1; exact h1.symm
          subst hy0_eq
          have hx0_in : names.contains x0 = true := List.contains_iff_mem.2 (hsub x0 (by simp))
          have hfilt_eq : (s0.env.filter fun (n, _) => names.contains n).lookup x0 = s0.env.lookup x0 := by
            have h1 := lookup_filter_contains (env := s0.env) (names := names) x0
            simp only [hx0_in, ↓reduceIte] at h1; exact h1
          rw [hfilt_eq] at hv0_lu
          have hr0 := hρ0 x0
          rw [hv0_lu] at hr0
          cases hrx : ρ0.lookup x0 with
          | none =>
            have h1 := hsc1 x0 (by simp); rw [hrx] at h1; cases h1
          | some dv0 =>
            rw [hrx] at hr0
            obtain ⟨dvs', h1, h2, h3⟩ := ih tys' ys' (by simp at hln; omega) hys.2
              (fun p hp => hty p (by simp [hp])) (fun z hz => hsc1 z (by simp [hz]))
              (fun z hz => hsub z (by simp [hz]))
            exact ⟨dv0 :: dvs', ⟨hv0_ty ▸ hr0.2, h1⟩, ⟨hrx, h2⟩, ⟨hr0.1, h3⟩⟩
  obtain ⟨dvs, h1, h2, h3⟩ := aux names stateTys ts hlen hts hty_ok hsc0 (fun _ h => h)
  have hev_tup : ev C A (tupleTm (ts.map (·.tm) ++ [])) = .ok (tupV (encs K dvs)) := by
    simp only [List.append_nil]
    have h4 : Forall2 (fun t v => ev C A t = .ok v) (ts.map (·.tm)) (encs K dvs) := by
      have aux2 : ∀ (ys : List TT) (ds : List DV),
          Forall2 (fun y dv => ev C A y.tm = .ok (enc K dv)) ys ds →
          Forall2 (fun t v => ev C A t = .ok v) (ys.map (·.tm)) (encs K ds) := by
        intro ys
        induction ys with
        | nil => intro ds h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
        | cons y ys' ih => intro ds h0; cases ds with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih _ h0.2⟩
      exact aux2 ts dvs h3
    exact ev_tupleTm_ok h4
  refine ⟨dvs, h1, h2, ?_⟩
  simp only [ev, denWith] at hev_tup ⊢
  rw [hev_tup]; rfl

/-- `KStruct` and `KSem` for the loop-body continuation `k'` inside `loopK`. -/
theorem loopK_k'_ok {cx : Ctx} {names hidden : List String} {stateTys : List RTy}
    {ctl : Option Nat} {resTy : RTy}
    (hcx : CtxOK cx) (hlen : names.length = stateTys.length) :
    let done (ls : List String) : M Tm := do
      checkLocalTys (ls.zip stateTys)
      let t ← localsTuple ls []
      emit (Option.casesOn (motive := fun _ => Tm) ctl t (fun d => .op1 (.tag d 0) t))
    let k' : K := {
      resTy
      brk := some (do restoreScope names; done names)
      ret := Option.casesOn (motive := fun _ => Option (Tm → M Tm)) ctl none (fun d => some fun fin => emit (.op1 (.tag d 1) fin)) }
    KStruct C Tot sf cx k' ∧
    ∀ K M, KSem C Tot sf cx K M k' names
      (fun dv ρ_r x => LoopFnOK C K cx.prog cx names hidden stateTys ctl (.ok (.ret dv ρ_r)) x)
      (fun ρ_b x => LoopFnOK C K cx.prog cx names hidden stateTys ctl (.ok (.val .unit ρ_b)) x) := by
  intro done k'
  refine ⟨⟨?_, ?_⟩, fun K M => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · -- KStruct.ret
    intro kr hkr fin s0 s1 t h0
    cases ctl with
    | none => simp [k'] at hkr
    | some d =>
      simp only [k', Option.some.injEq] at hkr; subst hkr
      obtain ⟨rfl, rfl⟩ := emit_ok h0
      refine ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, rfl,
        fun A hbad => by rw [ev_seqs, hbad]; rfl,
        fun A htrap => by
          rw [ev_seqs]; split
          · simp only [ev, denWith]; rw [show denWith C A fin = .trap from htrap]; rfl
          · rfl⟩
  · -- KStruct.brk
    intro kb hkb s0 s1 t h0
    simp only [k', Option.some.injEq] at hkb; subst hkb
    obtain ⟨_, sa, hrs, h1⟩ := bind_ok h0
    have hsa := restoreScope_ok hrs; subst sa
    obtain ⟨hs1, htrap, _⟩ := loopK_done_ok (C := C) hlen h1
    rw [hs1]
    exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, htrap⟩
  · -- KSem.ret
    intro kr hkr fin s0 s1 t h0 A O _ _ _ hok dv ρ2
    cases ctl with
    | none => simp [k'] at hkr
    | some d =>
      simp only [k', Option.some.injEq] at hkr; subst hkr
      obtain ⟨rfl, rfl⟩ := emit_ok h0
      simp only [LoopFnOK]
      cases hself : cx.self with
      | none =>
        intro hfin
        rw [ev_seqs, ite_eq_left hok]
        simp only [ev, denWith] at hfin ⊢
        rw [hfin]; rfl
      | some f =>
        simp only [hself]
        cases henc : encFinal cx.prog K (f.params.filter (·.mode == .refMut)) dv ρ2 with
        | none => trivial
        | some fv =>
          intro hfin
          rw [ev_seqs, ite_eq_left hok]
          simp only [ev, denWith] at hfin ⊢
          rw [hfin]; rfl
  · -- KSem.brk
    intro kb hkb s0 s1 t h0 A ρ0 O _ _ hρ0 _ hscb hok
    simp only [k', Option.some.injEq] at hkb; subst hkb
    obtain ⟨_, sa, hrs, h1⟩ := bind_ok h0
    have hsa := restoreScope_ok hrs; subst sa
    obtain ⟨-, -, hdone⟩ := loopK_done_ok (C := C) hlen h1
    let ρ_sub : VEnv := ρ0.filter fun p => names.contains p.1
    have hlu_sub : ∀ x, ρ_sub.lookup x = if names.contains x then ρ0.lookup x else none := by
      intro x
      have aux : ∀ (l : VEnv), (l.filter fun p => names.contains p.1).lookup x =
          if names.contains x then l.lookup x else none := by
        intro l
        induction l with
        | nil => simp
        | cons p l' ih =>
          obtain ⟨pk, pv⟩ := p
          simp only [List.filter_cons]
          cases hp : names.contains pk with
          | true =>
            simp only [↓reduceIte, List.lookup_cons]
            cases hx : (x == pk) with
            | true =>
              have hxp : x = pk := by simpa using hx
              rw [hxp, hp]; simp
            | false => exact ih
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
            cases hx : (x == pk) with
            | true =>
              have hxp : x = pk := by simpa using hx
              rw [ih, hxp, hp]; rfl
            | false => exact ih
      exact aux ρ0
    have hρa : EnvRel C K A ρ_sub ({ s0 with env := s0.env.filter fun (n, _) => names.contains n }).env := by
      intro x
      show match ρ_sub.lookup x, (s0.env.filter fun (n, _) => names.contains n).lookup x with
        | some dv, some v => Rel C K A dv v
        | none, none => True
        | _, _ => False
      rw [hlu_sub x, lookup_filter_contains x]
      cases hc : names.contains x with
      | true => simp only [↓reduceIte]; exact hρ0 x
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
    have hsc_sub : HasScope names ρ_sub := fun x hx => by
      simp only [hlu_sub x, List.contains_iff_mem.2 hx, ite_true]; exact hscb x hx
    obtain ⟨dvs, hd1, hd2, hd3⟩ := hdone K A ρ_sub hρa hsc_sub hok
    cases ctl with
    | none => exact ⟨ρ_sub, dvs, hd1, hd2, fun y hy => by simp only [hlu_sub y, List.contains_iff_mem.2 (List.mem_filter.1 hy).1, ite_true], hd3⟩
    | some d => exact ⟨ρ_sub, dvs, hd1, hd2, fun y hy => by simp only [hlu_sub y, List.contains_iff_mem.2 (List.mem_filter.1 hy).1, ite_true], hd3⟩
  · -- KSem.ret lookup congruence
    intro dv ρ1 ρ2 x hlu hr
    cases ctl with
    | none => exact hr.elim
    | some d =>
      simp only [LoopFnOK] at hr ⊢
      cases hself : cx.self with
      | none => simp only [hself] at hr ⊢; exact hr
      | some f =>
        simp only [hself] at hr ⊢
        have hrm_eq : ∀ (ps : List Param), (∀ q ∈ ps, ρ1.lookup q.name = ρ2.lookup q.name) →
            CoreSem.readMutOuts cx.prog ρ1 ps = CoreSem.readMutOuts cx.prog ρ2 ps := by
          intro ps
          induction ps with
          | nil => intro _; rfl
          | cons q qs ihP =>
            intro hq
            simp only [CoreSem.readMutOuts, hq q (by simp), ihP (fun q' hq' => hq q' (by simp [hq']))]
        have hmuts_eq : cx.muts = (f.params.filter (·.mode == .refMut)).map (·.name) := (hcx.1 f hself).2.2
        have henc_eq : encFinal cx.prog K (f.params.filter (·.mode == .refMut)) dv ρ1 =
            encFinal cx.prog K (f.params.filter (·.mode == .refMut)) dv ρ2 := by
          simp only [encFinal]
          split
          · rfl
          · rw [hrm_eq _ (fun q hq => hlu q.name (by rw [hmuts_eq]; exact List.mem_map.2 ⟨q, hq, rfl⟩))]
        rw [← henc_eq]; exact hr
  · -- KSem.brk lookup congruence
    intro ρ1 ρ2 x hlu hr
    obtain ⟨ρ_ext, dvs, h1, h2, h3, h4⟩ := hr
    refine ⟨ρ_ext, dvs, h1, h2, fun y hy => ?_, h4⟩
    rw [← hlu y (List.mem_filter.1 hy).1]
    exact h3 y hy
  · -- KSem.ret encFinal = none
    intro hsome f hself dv ρ2 x hnone
    cases ctl with
    | none => simp [k'] at hsome
    | some d => simp [LoopFnOK, hself, hnone]

theorem bv_ult_ofNat {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a).ult (BitVec.ofNat w b) = decide (a < b) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv_add_one_ofNat (w a : Nat) :
    BitVec.ofNat w a + BitVec.ofNat w 1 = BitVec.ofNat w (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

set_option maxHeartbeats 400000 in
/-- Core of `loopK_for_ok` after `ctlData` / `pure none`. -/
private theorem loopK_for_body {n : Nat} [Unf C sf] (ih : All C Tot sf G n) {cx : Ctx}
    (hP : FragG cx.prog G) (hcx : CtxOK cx) {k : K} {x : String} {w : Width} {a b : TT}
    {body : List Stmt} {after : M Tm}
    (hndx : noDollar x = true) (hfb : fragKSs G body = true) (hndb : noDollarSs body = true)
    (hkS : KStruct C Tot sf cx k) (haS : NextStruct C Tot sf cx after)
    {s s1 s2 s3 s' : St} {t : Tm} {u1 u2 : Unit} (ctl : Option Nat)
    (hbv1 : bindVar s!"$loop{s.fns.size}.i" a s = .ok (u1, s1))
    (hbv2 : bindVar s!"$loop{s.fns.size}.hi" b s1 = .ok (u2, s2))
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
               let i ← lookupVar s!"$loop{s.fns.size}.i"
               let hi ← lookupVar s!"$loop{s.fns.size}.hi"
               let pre := (← get).eff
               modify fun st => { st with eff := #[] }
               let saved := (← get).env
               bindVar x i
               let next : M Tm := do
                 let i' ← lookupVar s!"$loop{s.fns.size}.i"
                 bindVar s!"$loop{s.fns.size}.i" ⟨.op2 (.bin .add) i'.tm (.bvLit w.bits 1), .bv w.bits⟩
                 again
               let bodyTm ← stmtsK n cx k' body next
               modify fun st => { st with env := saved, eff := #[] }
               let exit ← done names
               pure (seqs pre.toList (.ite (.op2 (.cmp .ult) i.tm hi.tm) bodyTm exit))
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
    (∀ A, ev C A a.tm = .trap ∨ ev C A b.tm = .trap → ev C A t = .trap) ∧
    ∀ K M brkNames RNext RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      NextSem C Tot sf cx K M s.fns.size after RNext →
      ∀ A ρ O aVal bVal, NC Tot s → NodupEnv s → FreshDollar s →
        GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true →
        cbelow s.fns.size a.tm = true → cbelow s.fns.size b.tm = true →
        Rel C K A (.word w aVal) a → Rel C K A (.word w bVal) b →
        (ρ.lookup x).isNone = true →
        ∀ m ≤ M, OutK (fun _ ρ' res => RNext ρ' res) RRet RBrk
          (CoreSem.evalFor m cx.prog ρ x w aVal bVal body) (ev C A t) := by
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
  -- Basic facts about `s1`, `s2`, `s3`
  have hs2_fns : s2.fns = s.fns := by rw [hs2, hs1]
  have hs3_fns : s3.fns = s.fns := by rw [hctl_st.2.2.2.1, hs2_fns]
  have hs3_eff : s3.eff = s.eff := by rw [hctl_st.2.2.1, hs2, hs1]
  have hkf_02 : KF s s2 := by rw [hs2, hs1]; exact KF.of_eq rfl rfl rfl
  have hgs_02 : GS C Tot sf cx.prog s s2 := by rw [hs2, hs1]; exact GS.of_eq rfl
  have hkf_03 : KF s s3 := hkf_02.trans hctl_st.1.kf
  have hgs_03 : GS C Tot sf cx.prog s s3 :=
    GS.transK hkf_02 hctl_st.1.kf hgs_02 (GS.of_eq hctl_st.2.2.2.2.1)
  have hhI_ne_hHi : hI ≠ hHi := fun heq => by
    have h1 := congrArg (fun (s : String) => s.toList) heq
    simp only [hI, hHi, String.toList_append, List.append_cancel_left_eq] at h1
    cases h1
  have hnodol_hI : noDollar hI = false := by
    rw [show hI = "$loop" ++ (toString id ++ ".i") from String.append_assoc]
    exact noDollar_prefix "$loop" (toString id ++ ".i") rfl
  have hnodol_hHi : noDollar hHi = false := by
    rw [show hHi = "$loop" ++ (toString id ++ ".hi") from String.append_assoc]
    exact noDollar_prefix "$loop" (toString id ++ ".hi") rfl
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
  obtain ⟨iTT, sB0b, hlu_i, hb2⟩ := bind_ok hb1
  obtain ⟨hsB0b, hi_lu⟩ := lookupVar_ok hlu_i; rw [hsB0b] at hb2
  obtain ⟨hiTT, sB0c, hlu_hi, hb3⟩ := bind_ok hb2
  obtain ⟨hsB0c, hhi_lu⟩ := lookupVar_ok hlu_hi; rw [hsB0c] at hb3
  obtain ⟨stB0', sB0d, hgB0', hb4⟩ := bind_ok hb3
  obtain ⟨hstB0', hsB0d⟩ := get_ok hgB0'; rw [hstB0', hsB0d] at hb4
  obtain ⟨_, sB0e, hmB0, hb5⟩ := bind_ok hb4
  have hsB0e := modify_ok hmB0; rw [hsB0e] at hb5
  obtain ⟨stB0'', sB0f, hgB0'', hb6⟩ := bind_ok hb5
  obtain ⟨hstB0'', hsB0f⟩ := get_ok hgB0''; rw [hstB0'', hsB0f] at hb6
  obtain ⟨_, sB1, hbv_x, hb7⟩ := bind_ok hb6
  have hsB1 := bindVar_ok hbv_x
  obtain ⟨bodyTm, sB2, hsk_body, hb8⟩ := bind_ok hb7
  obtain ⟨_, sB3, hmB3, hb9⟩ := bind_ok hb8
  have hsB3 := modify_ok hmB3; rw [hsB3] at hb9
  obtain ⟨exitTm, sB4, hdone_exit, hb10⟩ := bind_ok hb9
  obtain ⟨hbTm_eq, hs_inner⟩ := pure_ok hb10; subst sB4
  -- Structural facts for `sBody0 -> inner_lf`
  have hlen_vis : ∀ (hnd3 : NodupEnv s3), names = ls ∧ names.length = stateTys.length := by
    intro hnd3
    have hvis3 : locals_lf = s3.env := visible_of_nodup hnd3
    have hnames_eq : names = locals_lf.map (·.1) := env'_map_fst locals_lf n_lf
    refine ⟨by rw [hnames_eq, hls_eq], ?_⟩
    rw [hnames_eq, hvis3, hctl_st.2.1]; simp [stateTys]
  -- Wait: we also need `KF sBody0 inner_lf` and `GS sBody0 inner_lf` WITHOUT `NodupEnv`!
  -- Notice `names.length = stateTys.length` isn't needed for `KF`/`GS` of `done` or `again`!
  have hdone_kf : ∀ {s0 s1 : St} {t0 : Tm},
      (do checkLocalTys (names.zip stateTys)
          let lt ← localsTuple names []
          emit (Option.casesOn (motive := fun _ => Tm) ctl lt (fun d => .op1 (.tag d 0) lt)) : M Tm) s0 = .ok (t0, s1) →
      s1 = { s0 with eff := #[] } ∧ (∀ A, allOk C A s0.eff.toList = false → ev C A t0 = .trap) := by
    intro s0 s1 t0 h0
    obtain ⟨_, sa, hchk, h1a⟩ := bind_ok h0
    obtain ⟨rfl, _⟩ := checkLocalTys_ok hchk
    obtain ⟨lt, sb, hloc, h2a⟩ := bind_ok h1a
    obtain ⟨rfl, _, _, _⟩ := localsTuple_ok hloc
    obtain ⟨rfl, rfl⟩ := emit_ok h2a
    exact ⟨rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl⟩
  have hagain_kf : ∀ {s0 s1 : St} {t0 : Tm},
      (do restoreScope names
          checkLocalTys (names.zip stateTys)
          emit (.call s3.fns.size (← localsTuple names [])) : M Tm) s0 = .ok (t0, s1) →
      KF s0 s1 ∧ GS C Tot sf cx.prog s0 s1 ∧ (∀ A, allOk C A s0.eff.toList = false → ev C A t0 = .trap) := by
    intro s0 s1 t0 h0
    obtain ⟨_, sa, hrs, h1a⟩ := bind_ok h0; have := restoreScope_ok hrs; subst this
    obtain ⟨_, sb, hchk, h2a⟩ := bind_ok h1a; obtain ⟨rfl, _⟩ := checkLocalTys_ok hchk
    obtain ⟨lt, sc, hloc, h3a⟩ := bind_ok h2a; obtain ⟨rfl, _, _, _⟩ := localsTuple_ok hloc
    obtain ⟨rfl, rfl⟩ := emit_ok h3a
    exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, fun A hbad => by rw [ev_seqs, hbad]; rfl⟩
  let done' : M Tm := do
    checkLocalTys (names.zip stateTys)
    let t ← localsTuple names []
    emit (Option.casesOn (motive := fun _ => Tm) ctl t (fun d => .op1 (.tag d 0) t))
  let k' : K := {
    resTy := resTy
    brk := some (do restoreScope names; done')
    ret := Option.casesOn (motive := fun _ => Option (Tm → M Tm)) ctl none (fun d => some fun fin => emit (.op1 (.tag d 1) fin)) }
  let next' : M Tm := do
    let i' ← lookupVar hI
    bindVar hI ⟨.op2 (.bin .add) i'.tm (.bvLit w.bits 1), .bv w.bits⟩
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
  have hnext'S : NextStruct C Tot sf cx next' := by
    intro s0 s1 t0 h0
    obtain ⟨i', sa, hlu, h1a⟩ := bind_ok h0; obtain ⟨hsa, _⟩ := lookupVar_ok hlu; subst sa
    obtain ⟨_, sb, hbv, h2a⟩ := bind_ok h1a; have hsb := bindVar_ok hbv
    obtain ⟨hkf_a, hgs_a, htrap_a⟩ := hagain_kf h2a
    have hkf_b : KF s0 sb := by rw [hsb]; exact KF.of_eq rfl rfl rfl
    have hgs_b : GS C Tot sf cx.prog s0 sb := by rw [hsb]; exact GS.of_eq rfl
    exact ⟨hkf_b.trans hkf_a, GS.transK hkf_b hkf_a hgs_b hgs_a,
      fun A hbad => htrap_a A (by rw [hsb]; exact hbad)⟩
  obtain ⟨kfB12, gsB12, htrapB12, hsemB12⟩ := ih.sk cx body hP hcx hfb hndb k' next' sB1 sB2 bodyTm hk'S hnext'S hsk_body
  obtain ⟨hs_exit, _⟩ := hdone_kf hdone_exit
  have kfB01 : KF sBody0 sB1 := by rw [hsB1]; exact KF.of_eq rfl rfl rfl
  have kfB24 : KF sB2 inner_lf := by rw [hs_exit]; exact KF.of_eq rfl rfl rfl
  have kfB_all : KF sBody0 inner_lf := kfB01.trans (kfB12.trans kfB24)
  have gsB_all : GS C Tot sf cx.prog sBody0 inner_lf :=
    GS.transK kfB01 (kfB12.trans kfB24) (by rw [hsB1]; exact GS.of_eq rfl)
      (GS.transK kfB12 kfB24 gsB12 (by rw [hs_exit]; exact GS.of_eq rfl))
  obtain ⟨kf_lf, gs_lf, hq_lf⟩ := mkJoin_close (C := C) (Tot := Tot) (sf := sf) (p := cx.prog)
    (s := s3) (s' := s4) (inner := inner_lf) (nm := nm_lf) (argT := tupleTy tys_lf) (retT := resTy)
    (bTm := bTm) (env' := env'_lf) hs4 kfB_all gsB_all
  -- Unpack `$after` via `loopK_after_ok`!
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
  refine ⟨hkf_all, hgs_all, fun A hbad => htrap4'_eff A (by rw [hs4_eff]; exact hbad), ?_, ?_⟩
  · -- Trap of `a.tm` or `b.tm`
    intro A htr
    have hlu_hHi : s4.env.lookup hHi = some b := by
      rw [hs4_env, hs2]; dsimp only; rw [List.lookup_cons, show (hHi == s!"$loop{s.fns.size}.hi") = true from beq_self_eq_true _]
    have hlu_hI : s4.env.lookup hI = some a := by
      rw [hs4_env, hs2, hs1]
      have hne : (hI == hHi) = false := beq_eq_false_iff_ne.2 hhI_ne_hHi
      have hne_b : (hI != hHi) = true := by simp only [bne, hne, Bool.not_false]
      dsimp only; rw [List.lookup_cons, hne]; dsimp only
      rw [List.filter_cons]; dsimp only; rw [hne_b]; simp only [↓reduceIte, List.lookup_cons]
      rw [show (hI == s!"$loop{s.fns.size}.i") = true from beq_self_eq_true _]
    have hhHi_in_ls : hHi ∈ ls := by
      rw [hls_eq]; simp only [locals_lf, hctl_st.2.1, hs2, visible, List.map_cons, List.mem_cons]; exact .inl rfl
    have hhI_in_ls : hI ∈ ls := by
      rw [hls_eq]
      have hne : (hI == hHi) = false := beq_eq_false_iff_ne.2 hhI_ne_hHi
      have hne_b : (hI != hHi) = true := by simp only [bne, hne, Bool.not_false]
      have hs2_eq : s2.env = (hHi, b) :: (hI, a) :: (s.env.filter (·.1 != hI)).filter (·.1 != hHi) := by
        rw [hs2, hs1]; dsimp only; rw [List.filter_cons]; dsimp only; rw [hne_b]; rfl
      simp only [locals_lf, hctl_st.2.1, hs2_eq, visible, List.filter_cons, hne_b, ↓reduceIte, List.map_cons]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    apply htrap4'_call A callTm0 hloc0
    apply ev_localsTuple_trap hloc0
    left
    rcases htr with ha_t | hb_t
    · exact ⟨hI, hhI_in_ls, a, hlu_hI, ha_t⟩
    · exact ⟨hHi, hhHi_in_ls, b, hlu_hHi, hb_t⟩
  · -- Semantic part
    intro K M brkNames RNext RRet RBrk hkSem haSem A ρ O aVal bVal hN hnd hfd hG hρ hsc_m hsc_b hok hcb_a hcb_b hrel_a hrel_b hx_none m hm
    -- Freshness of `hI`, `hHi`, `hFirst`, `hPrev` in `s.env`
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
    have hs1_eq : s1.env = (hI, a) :: s.env := by rw [hs1, env_filter_not_mem hhI_not]
    have hs2_eq : s2.env = (hHi, b) :: (hI, a) :: s.env := by
      have hhHi_not1 : hHi ∉ s1.env.map (·.1) := by
        rw [hs1_eq, List.map_cons, List.mem_cons, not_or]
        exact ⟨fun h => hhI_ne_hHi h.symm, hhHi_not⟩
      rw [hs2, env_filter_not_mem hhHi_not1, hs1_eq]
    have hnd1 : NodupEnv s1 := nodupEnv_bindVar hbv1 hnd
    have hnd2 : NodupEnv s2 := nodupEnv_bindVar hbv2 hnd1
    have hnd3 : NodupEnv s3 := by simp only [NodupEnv, hctl_st.2.1]; exact hnd2
    have hvis3 : locals_lf = s3.env := visible_of_nodup hnd3
    obtain ⟨hnames_eq, hlen_names⟩ := hlen_vis hnd3
    have hls_val : ls = hHi :: hI :: s.env.map (·.1) := by
      rw [hls_eq, show visible s3.env = s3.env from hvis3, hctl_st.2.1, hs2_eq]; simp
    have hnd_ls : nodupStr ls = true := by
      rw [hls_eq, show visible s3.env = s3.env from hvis3]; exact hnd3
    have hfilter_eq : ls.filter (fun z => !hidden.contains z) = s.env.map (·.1) := by
      rw [hls_val]
      have hnot_in : ∀ z ∈ s.env.map (·.1), (!hidden.contains z) = true := by
        intro z hz
        simp only [hidden, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h => hhI_not (h ▸ hz), fun h => hhHi_not (h ▸ hz),
          fun h => hhFirst_not (h ▸ hz), fun h => hhPrev_not (h ▸ hz)⟩
      have hhi_c : (!hidden.contains hHi) = false := by simp only [hidden, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true]
      have hi_c : (!hidden.contains hI) = false := by simp only [hidden, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true]
      simp only [List.filter_cons, hhi_c, hi_c, Bool.false_eq_true, ↓reduceIte]
      exact List.filter_eq_self.2 hnot_in
    -- Initial extended environment `ρ_init = setVar (setVar ρ hI (.word w aVal)) hHi (.word w bVal)`
    let ρ_init := CoreSem.setVar (CoreSem.setVar ρ hI (.word w aVal)) hHi (.word w bVal)
    have hρ_init : EnvRel C K A ρ_init s4.env := by
      rw [hs4_env]
      have h1 : EnvRel C K A (CoreSem.setVar ρ hI (.word w aVal)) s1.env := by
        rw [hs1]; exact hρ.set hrel_a
      rw [hs2]; exact h1.set hrel_b
    have hN3 : NC Tot s3 := by
      refine ⟨fun p hp => ?_, ?_, ?_, ?_⟩
      · rw [hctl_st.2.1, hs2_eq] at hp
        simp only [List.mem_cons] at hp
        rw [hs3_fns]
        rcases hp with rfl | rfl | hp'
        · exact hcb_b
        · exact hcb_a
        · exact hN.1 p hp'
      · rw [hs3_eff, hs3_fns]; exact hN.2.1
      · rw [hs3_eff]; exact hN.2.2.1
      · rw [hs3_fns, hctl_st.2.2.2.2.2.1, hs2, hs1]; exact hN.2.2.2
    have hN4 : NC Tot s4 := by
      have hsz34 : s3.fns.size ≤ s4.fns.size := kf_lf.fns.size
      refine ⟨fun p hp => cb_mono hsz34 _ (hN3.1 p (by rw [hctl_st.2.1, ← hs4_env]; exact hp)),
        fun t ht => cb_mono hsz34 _ (hN3.2.1 t (by rw [hs3_eff, ← hs4_eff]; exact ht)),
        by rw [hs4_eff, ← hs3_eff]; exact hN3.2.2.1,
        kf_lf.fns.hw hN3.2.2.2⟩
    -- Obtain `callVal = tupV (encs K dvs0)` from `localsTuple ls []`
    obtain ⟨dvs0, hdvs0_rel, hdvs0_lu⟩ := forall2_locals_of_envRel (C := C) (K := K) (A := A) (ρ := ρ_init) (locals := s4.env) (by rw [hs4_env]; exact hnd2) hρ_init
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
    -- Frame `GQ` and `GP` inside `lf`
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
      · exact .inr (.inl ⟨id, "hi", h1.trans hhHi_eq_s, hsz_lt⟩)
      · exact .inr (.inl ⟨id, "i", h1.trans hhI_eq_s, hsz_lt⟩)
      · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h1
        have hd := hfd q hq
        rw [hqp] at hd
        exact dollarKeyOK_mono (Nat.le_of_lt hsz_lt) (.inl hsz_lt) hd
    -- Unfolding lemma for `C s3.fns.size`
    have hunf_lf : ∀ (dvs : List DV), C s3.fns.size (tupV (encs K dvs)) = ev C (fun _ => tupV (encs K dvs)) bTm := by
      intro dvs
      rw [Unf.unf (C := C) (sf := sf) s3.fns.size (tupV (encs K dvs)), hsf_lf]
    -- Main induction on Core fuel `mf` for `LoopFnOK` of `C s3.fns.size`!
    have hfor_ind : ∀ (mf : Nat), mf ≤ M →
        ∀ (ρ_cur ρ_ext : VEnv) (iCur : Nat) (dvs : List DV),
          iCur < 2 ^ w.bits →
          EnvEq ρ_ext ρ_cur →
          ρ_ext.lookup hI = some (.word w iCur) →
          ρ_ext.lookup hHi = some (.word w bVal) →
          (∀ z, (ρ_cur.lookup z).isSome = true ↔ z ∈ s.env.map (·.1)) →
          (∀ z, (ρ_ext.lookup z).isSome = true ↔ z ∈ ls) →
          (∀ z ∈ s.env.map (·.1), ρ_ext.lookup z = ρ_cur.lookup z) →
          HasScope cx.muts ρ_cur →
          (ρ_cur.lookup x).isNone = true →
          Forall2 (fun T dv => TyOK K T dv) stateTys dvs →
          Forall2 (fun nm dv => ρ_ext.lookup nm = some dv) ls dvs →
          LoopFnOK C K cx.prog cx ls hidden stateTys ctl
            (CoreSem.evalFor mf cx.prog ρ_cur x w iCur bVal body) (C s3.fns.size (tupV (encs K dvs))) := by
      intro mf
      induction mf with
      | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
      | succ mf' ihF =>
        intro hmf ρ_cur ρ_ext iCur dvs hi_lt heq_cur hlu_I hlu_Hi hdom_cur hdom_ext hagree_cur hsc_cur hx_cur hdvs_tys hdvs_lu
        have hb_lt : bVal < 2 ^ w.bits := by
          have htb : TyOK K b.ty (.word w bVal) := hrel_b.2
          cases hbt : b.ty <;> simp [hbt, TyOK] at htb
          exact htb.2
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
        -- Evaluate `iTT` and `hiTT` at `Aa`
        have hrel_iTT : Rel C K Aa (.word w iCur) iTT := by
          have h1 := hEnvB0 hI; rw [hlu_I, hi_lu] at h1; exact h1
        have hrel_hiTT : Rel C K Aa (.word w bVal) hiTT := by
          have h1 := hEnvB0 hHi; rw [hlu_Hi, hhi_lu] at h1; exact h1
        have hult_ev : ev C Aa (.op2 (.cmp .ult) iTT.tm hiTT.tm) = .ok (.bool (decide (iCur < bVal))) := by
          simp only [ev, denWith]
          rw [show denWith C Aa iTT.tm = .ok (enc K (.word w iCur)) from hrel_iTT.1,
              show denWith C Aa hiTT.tm = .ok (enc K (.word w bVal)) from hrel_hiTT.1]
          simp only [Res.bind, enc, Op2.eval, dite_true, Res.ofOption, Clever.Kernel.COp.eval, bv_ult_ofNat hi_lt hb_lt]
        rw [hunf_lf dvs, hbTm_eq]
        simp only [sBody0, ev_seqs, allOk, List.all_nil, ite_true]
        simp only [CoreSem.evalFor]
        by_cases hlt : iCur < bVal
        · -- Loop continues (`iCur < bVal`)
          simp only [hlt, ↓reduceIte]
          have hite_ev : ev C Aa (.ite (.op2 (.cmp .ult) iTT.tm hiTT.tm) bodyTm exitTm) = ev C Aa bodyTm := by
            simp only [ev, denWith] at hult_ev ⊢
            rw [hult_ev, decide_eq_true hlt]; rfl
          rw [hite_ev]
          -- Set up `sB1` (`bindVar x iTT`)
          have hx_not_B0 : x ∉ sBody0.env.map (·.1) := by
            rw [show sBody0.env.map (·.1) = ls from hnames_eq, hls_val]
            simp only [List.mem_cons, not_or]
            refine ⟨(fun h => by rw [h] at hndx; rw [hnodol_hHi] at hndx; cases hndx),
              (fun h => by rw [h] at hndx; rw [hnodol_hI] at hndx; cases hndx),
              (fun hm => by
                have h1 := (hdom_cur x).2 hm; rw [Option.isNone_iff_eq_none.1 hx_cur] at h1; cases h1)⟩
          have hi_mem_B0 : (hI, iTT) ∈ sBody0.env := by
            have aux : ∀ (l : List (String × TT)), l.lookup hI = some iTT → (hI, iTT) ∈ l := by
              intro l
              induction l with
              | nil => intro h; simp at h
              | cons p l' ih =>
                cases p with
                | mk pk pv =>
                  intro h; simp only [List.lookup_cons] at h
                  cases hq : (hI == pk) with
                  | true =>
                    rw [hq] at h; simp only [Option.some.injEq] at h; subst h
                    have := beq_iff_eq.1 hq; subst this; simp
                  | false => rw [hq] at h; exact List.mem_cons_of_mem _ (ih h)
            exact aux sBody0.env hi_lu
          have hN_B1 : NC Tot sB1 := bindVar_nc hbv_x hN_B0 (hN_B0.1 (hI, iTT) hi_mem_B0)
          have hnd_B1 : NodupEnv sB1 := nodupEnv_bindVar hbv_x hnd_B0
          have hfd_B1 : FreshDollar sB1 := by
            intro p hp
            rw [hsB1] at hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact .inl hndx
            · have hp0 := (List.mem_filter.1 hp').1
              have hle : sBody0.env.length ≤ sB1.env.length := by
                rw [hsB1, env_filter_not_mem hx_not_B0]; simp
              exact dollarKeyOK_mono (by rw [hsB1]; exact Nat.le_refl _) (.inr hle) (hfd_B0 p hp0)
          have hEnvB1 : EnvRel C K Aa (CoreSem.setVar ρ_ext x (.word w iCur)) sB1.env := by
            rw [hsB1]; exact hEnvB0.set hrel_iTT
          have hsc_m1 : HasScope cx.muts (CoreSem.setVar ρ_ext x (.word w iCur)) := by
            intro y hy
            rw [lookup_setVar]
            by_cases hyx : y = x
            · simp [hyx]
            · simp only [hyx, ↓reduceIte]
              have h1 := hsc_cur y hy
              have h2 := (hdom_cur y).1 h1
              rw [hagree_cur y h2]; exact h1
          have hsc_n1 : HasScope names (CoreSem.setVar ρ_ext x (.word w iCur)) := by
            intro y hy
            rw [lookup_setVar]
            by_cases hyx : y = x
            · simp [hyx]
            · simp only [hyx, ↓reduceIte]
              rw [hnames_eq] at hy; exact (hdom_ext y).2 hy
          -- Obtain `KSem` for `k'` and `NextSem` for `next'`
          have hk'Sem := (loopK_k'_ok (C := C) (Tot := Tot) (sf := sf) (hidden := hidden) (ctl := ctl) (resTy := resTy) hcx hlen_names).2 K M
          have hNextSem : NextSem C Tot sf cx K M sB1.fns.size next'
              (fun ρ1_ext res =>
                ρ1_ext.lookup hI = some (.word w iCur) →
                ρ1_ext.lookup hHi = some (.word w bVal) →
                (∀ z, noDollar z = false → ρ1_ext.lookup z = ρ_ext.lookup z) →
                ∀ ρ1, EnvEq ρ1_ext ρ1 →
                  (∀ z, noDollar z = false → ρ1.lookup z = ρ_cur.lookup z) →
                  (∀ z, (ρ_cur.lookup z).isSome = true → (ρ1.lookup z).isSome = true) →
                  LoopFnOK C K cx.prog cx ls hidden stateTys ctl
                    (CoreSem.evalFor mf' cx.prog (CoreSem.restore ρ_cur ρ1) x w (iCur + 1) bVal body) res) := by
            intro sa sb t_n hn An ρ1_ext On hNa hnda hfda hFa hGPa hρa hsca hoka h1I h1Hi h1dol ρ1 heq1 h1dol_cur hdom1
            obtain ⟨i', sa1, hlu1, hn1⟩ := bind_ok hn; obtain ⟨rfl, hi'_lu⟩ := lookupVar_ok hlu1
            obtain ⟨_, sa2, hbv1', hn2⟩ := bind_ok hn1; have hsa2 := bindVar_ok hbv1'
            obtain ⟨-, -, hag⟩ := loopK_again_ok (C := C) hlen_names hn2
            have hrel_i' : Rel C K An (.word w iCur) i' := by
              have h1 := hρa hI; rw [h1I, hi'_lu] at h1; exact h1
            have hi1_lt : iCur + 1 < 2 ^ w.bits := by omega
            have hrel_i1 : Rel C K An (.word w (iCur + 1)) ⟨.op2 (.bin .add) i'.tm (.bvLit w.bits 1), .bv w.bits⟩ := by
              refine ⟨?_, by simp [TyOK, hi1_lt]⟩
              simp only [ev, denWith, Tm.bvLit]
              rw [show denWith C An i'.tm = .ok (enc K (.word w iCur)) from hrel_i'.1]
              simp [Res.bind, enc, Op2.eval, Res.ofOption, Clever.Kernel.BOp.eval, bv_add_one_ofNat]
            have hρ_next : EnvRel C K An (CoreSem.setVar ρ1_ext hI (.word w (iCur + 1))) sa2.env := by
              rw [hsa2]; exact hρa.set hrel_i1
            have hsc_next : HasScope names (CoreSem.setVar ρ1_ext hI (.word w (iCur + 1))) := by
              intro y hy
              rw [lookup_setVar]
              by_cases hyI : y = hI
              · simp [hyI]
              · simp only [hyI, ↓reduceIte]
                cases hndy : noDollar y with
                | false => rw [h1dol y hndy]; rw [hnames_eq] at hy; exact (hdom_ext y).2 hy
                | true =>
                  rw [heq1 y hndy]
                  have hy_s : y ∈ s.env.map (·.1) := by
                    rw [hnames_eq, hls_val] at hy
                    simp only [List.mem_cons] at hy
                    rcases hy with rfl | rfl | hy'
                    · rw [hnodol_hHi] at hndy; cases hndy
                    · rw [hnodol_hI] at hndy; cases hndy
                    · exact hy'
                  exact hdom1 y ((hdom_cur y).2 hy_s)
            obtain ⟨dvs_next, hntys, hnlu, hnev⟩ := hag K An _ hρ_next hsc_next (by rw [hsa2]; exact hoka)
            rw [hnev]
            -- Apply IH at `mf'`!
            let ρ_next_cur := CoreSem.restore ρ_cur ρ1
            let ρ_next_ext := CoreSem.setVar (CoreSem.restore ρ_ext ρ1_ext) hI (.word w (iCur + 1))
            have hdom_nc : ∀ z, (ρ_next_cur.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := by
              intro z; simp only [ρ_next_cur, lookup_restore_isSome]; exact hdom_cur z
            have hdom_ne : ∀ z, (ρ_next_ext.lookup z).isSome = true ↔ z ∈ ls := by
              intro z
              simp only [ρ_next_ext, lookup_setVar]
              by_cases hzI : z = hI
              · subst hzI; simp [hls_val]
              · simp only [hzI, ↓reduceIte, lookup_restore_isSome]; exact hdom_ext z
            have hlu_ne_eq : ∀ z ∈ ls, ρ_next_ext.lookup z = (CoreSem.setVar ρ1_ext hI (.word w (iCur + 1))).lookup z := by
              intro z hz
              simp only [ρ_next_ext, lookup_setVar]
              by_cases hzI : z = hI
              · simp [hzI]
              · simp only [hzI, ↓reduceIte, lookup_restore]
                cases hrz : ρ_ext.lookup z with
                | none => have h1 := (hdom_ext z).2 hz; rw [hrz] at h1; cases h1
                | some vz =>
                  cases hr1 : ρ1_ext.lookup z with
                  | none =>
                    have h1 := hsc_next z (by rw [hnames_eq]; exact hz)
                    simp only [lookup_setVar, hzI, ↓reduceIte, hr1] at h1; cases h1
                  | some v1 => rfl
            have hnlu' : Forall2 (fun nm dv => ρ_next_ext.lookup nm = some dv) ls dvs_next := by
              have aux : ∀ (ns : List String) (ds : List DV), (∀ z ∈ ns, z ∈ ls) →
                  Forall2 (fun nm dv => (CoreSem.setVar ρ1_ext hI (.word w (iCur + 1))).lookup nm = some dv) ns ds →
                  Forall2 (fun nm dv => ρ_next_ext.lookup nm = some dv) ns ds := by
                intro ns
                induction ns with
                | nil => intro ds _ h0; cases ds with | nil => trivial | cons _ _ => exact h0.elim
                | cons z0 ns' ih =>
                  intro ds hsub h0
                  cases ds with
                  | nil => exact h0.elim
                  | cons d0 ds' =>
                    exact ⟨by dsimp only; rw [hlu_ne_eq z0 (hsub z0 (by simp))]; exact h0.1, ih ds' (fun z hz => hsub z (by simp [hz])) h0.2⟩
              exact aux ls dvs_next (fun _ h => h) (by rw [← hnames_eq]; exact hnlu)
            have heq_next : EnvEq ρ_next_ext ρ_next_cur := by
              intro z hndz
              have hzI : z ≠ hI := fun h => by rw [h, hnodol_hI] at hndz; cases hndz
              simp only [ρ_next_ext, ρ_next_cur, lookup_setVar, hzI, ↓reduceIte]
              exact EnvEq.restore heq_cur heq1 z hndz
            have hagree_next : ∀ z ∈ s.env.map (·.1), ρ_next_ext.lookup z = ρ_next_cur.lookup z := by
              intro z hz
              have hzI : z ≠ hI := fun h => hhI_not (h ▸ hz)
              simp only [ρ_next_ext, ρ_next_cur, lookup_setVar, hzI, ↓reduceIte, lookup_restore]
              have hre := hagree_cur z hz
              rw [hre]
              cases hndz : noDollar z with
              | true => rw [heq1 z hndz]
              | false => rw [h1dol z hndz, h1dol_cur z hndz, hre]
            have hlu_next_Hi : ρ_next_ext.lookup hHi = some (.word w bVal) := by
              have hne : hHi ≠ hI := fun h => hhI_ne_hHi h.symm
              simp only [ρ_next_ext, lookup_setVar, hne, ↓reduceIte, lookup_restore]
              rw [hlu_Hi, h1Hi]; rfl
            have hsc_next_cur : HasScope cx.muts ρ_next_cur :=
              hasScope_of_dom hsc_cur (fun z hz => by simp only [ρ_next_cur, lookup_restore_isSome]; exact hz)
            have hx_next_cur : (ρ_next_cur.lookup x).isNone = true := by
              simp only [ρ_next_cur, lookup_restore]
              rw [Option.isNone_iff_eq_none.1 hx_cur]; rfl
            exact ihF (by omega) ρ_next_cur ρ_next_ext (iCur + 1) dvs_next hi1_lt heq_next
              (by simp [ρ_next_ext, lookup_setVar]) hlu_next_Hi hdom_nc hdom_ne hagree_next
              hsc_next_cur hx_next_cur hntys hnlu'
          -- Apply `hsemB12` on `body`!
          have hbody_sem := hsemB12 K M names _ _ _ hk'Sem hNextSem Aa (CoreSem.setVar ρ_ext x (.word w iCur))
            (s3.fns.size :: O) hN_B1 hnd_B1 hfd_B1 (hGP_B.sub kfB01 kfB24) hEnvB1 hsc_m1 hsc_n1 (by rw [hsB1]; rfl) mf' (by omega)
          -- Bridge `CoreSem.execsK mf' cx.prog (setVar ρ_ext x ..) body` and `CoreSem.execsK mf' cx.prog (setVar ρ_cur x ..) body` via `noDollar_envEq_core`!
          have hbridge := (noDollar_envEq_core cx.prog mf').2.2.2.2.2.2.2.1 (CoreSem.setVar ρ_ext x (.word w iCur))
            (CoreSem.setVar ρ_cur x (.word w iCur)) body (heq_cur.setVar x (.word w iCur)) hndb
          cases hbk : CoreSem.execsK mf' cx.prog (CoreSem.setVar ρ_cur x (.word w iCur)) body with
          | err => simp [Clever.Kernel.CoreSem.err_bind, LoopFnOK]
          | trap =>
            rw [hbk] at hbridge
            cases hbk_e : CoreSem.execsK mf' cx.prog (CoreSem.setVar ρ_ext x (.word w iCur)) body with
            | err => rw [hbk_e] at hbridge; exact hbridge.elim
            | ok a => rw [hbk_e] at hbridge; cases a <;> exact hbridge.elim
            | trap =>
              rw [hbk_e] at hbody_sem
              simpa [Clever.Kernel.CoreSem.trap_bind, LoopFnOK, OutK] using hbody_sem
          | ok o_b =>
            rw [hbk] at hbridge
            cases hbk_e : CoreSem.execsK mf' cx.prog (CoreSem.setVar ρ_ext x (.word w iCur)) body with
            | err => rw [hbk_e] at hbridge; exact hbridge.elim
            | trap => rw [hbk_e] at hbridge; exact hbridge.elim
            | ok o_e =>
              rw [hbk_e] at hbridge hbody_sem
              have hdom_bk := (evalK_dom_core cx.prog mf').2.1 (CoreSem.setVar ρ_cur x (.word w iCur)) body o_b hbk
              cases o_b with
              | val dv_b ρ1 =>
                cases o_e with
                | ret _ _ | brk _ => exact hbridge.elim
                | val dv_e ρ1_ext =>
                  obtain ⟨-, heq1, hdol1⟩ := hbridge
                  have hdol1' : ∀ z, noDollar z = false → ρ1_ext.lookup z = ρ_ext.lookup z := by
                    intro z hz
                    rw [hdol1 z hz, lookup_setVar]
                    have hzx : z ≠ x := fun h => by rw [h, hndx] at hz; cases hz
                    simp [hzx]
                  have hdol1_cur : ∀ z, noDollar z = false → ρ1.lookup z = ρ_cur.lookup z := by
                    intro z hz
                    have hdol_b := (noDollar_envEq_core cx.prog mf').2.2.2.2.2.2.2.1 (CoreSem.setVar ρ_cur x (.word w iCur))
                      (CoreSem.setVar ρ_cur x (.word w iCur)) body (EnvEq.refl _) hndb
                    rw [hbk] at hdol_b
                    rw [hdol_b.2.2 z hz, lookup_setVar]
                    have hzx : z ≠ x := fun h => by rw [h, hndx] at hz; cases hz
                    simp [hzx]
                  have hdom1 : ∀ z, (ρ_cur.lookup z).isSome = true → (ρ1.lookup z).isSome = true := by
                    intro z hz; exact hdom_bk z (by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz])
                  exact hbody_sem (by rw [hdol1' hI hnodol_hI]; exact hlu_I)
                    (by rw [hdol1' hHi hnodol_hHi]; exact hlu_Hi) hdol1' ρ1 heq1 hdol1_cur hdom1
              | brk ρ1 =>
                cases o_e with
                | val _ _ | ret _ _ => exact hbridge.elim
                | brk ρ1_ext =>
                  obtain ⟨heq1, hdol1⟩ := hbridge
                  simp only [Clever.Kernel.CoreSem.ok_bind, pure]
                  obtain ⟨ρ_x, dvs_x, h1, h2, h3, h4⟩ := hbody_sem
                  refine ⟨ρ_x, dvs_x, h1, by rw [← hnames_eq]; exact h2, fun y hy => ?_, h4⟩
                  have hy_s : y ∈ s.env.map (·.1) := by rw [← hfilter_eq]; exact hy
                  have hy_dom : (ρ_cur.lookup y).isSome = true := (hdom_cur y).2 hy_s
                  have hy_dom1 : (ρ1.lookup y).isSome = true :=
                    hdom_bk y (by rw [lookup_setVar]; by_cases hyx : y = x <;> simp [hyx, hy_dom])
                  have hy_rest : (CoreSem.restore ρ_cur ρ1).lookup y = ρ1.lookup y := by
                    rw [lookup_restore]
                    cases hrc : ρ_cur.lookup y with
                    | none => rw [hrc] at hy_dom; cases hy_dom
                    | some vc => cases hr1 : ρ1.lookup y with | none => rw [hr1] at hy_dom1; cases hy_dom1 | some v1 => rfl
                  rw [hy_rest]
                  have hy_eq : ρ1.lookup y = ρ1_ext.lookup y := by
                    cases hndy : noDollar y with
                    | true => exact (heq1 y hndy).symm
                    | false =>
                      have hne_x : y ≠ x := fun h => by rw [h, hndx] at hndy; cases hndy
                      rw [hdol1 y hndy, lookup_setVar]; simp only [hne_x, ↓reduceIte]
                      have hdol_b := (noDollar_envEq_core cx.prog mf').2.2.2.2.2.2.2.1 (CoreSem.setVar ρ_cur x (.word w iCur))
                        (CoreSem.setVar ρ_cur x (.word w iCur)) body (EnvEq.refl _) hndb
                      rw [hbk] at hdol_b
                      rw [hdol_b.2 y hndy, lookup_setVar]; simp only [hne_x, ↓reduceIte]
                      exact (hagree_cur y hy_s).symm
                  rw [hy_eq]; exact h3 y (by rw [hnames_eq]; exact hy)
              | ret dv_b ρ1 =>
                cases o_e with
                | val _ _ | brk _ => exact hbridge.elim
                | ret dv_e ρ1_ext =>
                  obtain ⟨rfl, heq1, hdol1⟩ := hbridge
                  simp only [Clever.Kernel.CoreSem.ok_bind, pure]
                  -- `RRet` lookup congruence from `ρ1_ext` to `restore ρ_cur ρ1`!
                  have hlu_m : ∀ y ∈ cx.muts, ρ1_ext.lookup y = (CoreSem.restore ρ_cur ρ1).lookup y := by
                    intro y hy
                    have hy_dom : (ρ_cur.lookup y).isSome = true := hsc_cur y hy
                    have hy_dom1 : (ρ1.lookup y).isSome = true :=
                      hdom_bk y (by rw [lookup_setVar]; by_cases hyx : y = x <;> simp [hyx, hy_dom])
                    have hy_rest : (CoreSem.restore ρ_cur ρ1).lookup y = ρ1.lookup y := by
                      rw [lookup_restore]
                      cases hrc : ρ_cur.lookup y with
                      | none => rw [hrc] at hy_dom; cases hy_dom
                      | some vc => cases hr1 : ρ1.lookup y with | none => rw [hr1] at hy_dom1; cases hy_dom1 | some v1 => rfl
                    rw [hy_rest]
                    cases hndy : noDollar y with
                    | true => exact heq1 y hndy
                    | false =>
                      have hne_x : y ≠ x := fun h => by rw [h, hndx] at hndy; cases hndy
                      rw [hdol1 y hndy, lookup_setVar]; simp only [hne_x, ↓reduceIte]
                      have hdol_b := (noDollar_envEq_core cx.prog mf').2.2.2.2.2.2.2.1 (CoreSem.setVar ρ_cur x (.word w iCur))
                        (CoreSem.setVar ρ_cur x (.word w iCur)) body (EnvEq.refl _) hndb
                      rw [hbk] at hdol_b
                      rw [hdol_b.2.2 y hndy, lookup_setVar]; simp only [hne_x, ↓reduceIte]
                      exact hagree_cur y ((hdom_cur y).1 (hsc_cur y hy))
                  have hret_congr := hk'Sem.2.2.1 dv_e ρ1_ext (CoreSem.restore ρ_cur ρ1) (ev C Aa bodyTm) hlu_m hbody_sem
                  simpa [hnames_eq] using hret_congr
        · -- Loop exits (`¬ (iCur < bVal)`)
          simp only [hlt, ↓reduceIte]
          have hite_ev : ev C Aa (.ite (.op2 (.cmp .ult) iTT.tm hiTT.tm) bodyTm exitTm) = ev C Aa exitTm := by
            simp only [ev, denWith] at hult_ev ⊢
            rw [hult_ev, decide_eq_false hlt]; rfl
          rw [hite_ev]
          obtain ⟨-, -, hdone_ev⟩ := loopK_done_ok (C := C) hlen_names hdone_exit
          have hsc_n : HasScope names ρ_ext := fun y hy => (hdom_ext y).2 (by rw [← hnames_eq]; exact hy)
          obtain ⟨dvs_ex, h1, h2, h3⟩ := hdone_ev K Aa ρ_ext hEnvB0 hsc_n rfl
          cases ctl with
          | none =>
            exact ⟨ρ_ext, dvs_ex, h1, by rw [← hnames_eq]; exact h2,
              fun y hy => (hagree_cur y (by rw [← hfilter_eq]; exact hy)).symm, h3⟩
          | some d =>
            exact ⟨ρ_ext, dvs_ex, h1, by rw [← hnames_eq]; exact h2,
              fun y hy => (hagree_cur y (by rw [← hfilter_eq]; exact hy)).symm, h3⟩
    -- Invoke `loopK_after_ok`!
    have ha_lt : aVal < 2 ^ w.bits := by
      have hta : TyOK K a.ty (.word w aVal) := hrel_a.2
      cases hat : a.ty <;> simp [hat, TyOK] at hta
      exact hta.2
    have hdom_ρ : ∀ z, (ρ.lookup z).isSome = true ↔ z ∈ s.env.map (·.1) := fun z => by
      rw [envRel_dom_iff hρ]; exact env_mem_map_iff_lookup.symm
    have hdom_init : ∀ z, (ρ_init.lookup z).isSome = true ↔ z ∈ ls := by
      intro z; rw [hls_val, envRel_dom_iff hρ_init, hs4_env, hs2_eq]
      simp only [← env_mem_map_iff_lookup, List.map_cons]
    have hagree_init : ∀ z ∈ s.env.map (·.1), ρ_init.lookup z = ρ.lookup z := by
      intro z hz
      have h1 : z ≠ hHi := fun h => hhHi_not (h ▸ hz)
      have h2 : z ≠ hI := fun h => hhI_not (h ▸ hz)
      simp [ρ_init, lookup_setVar, h1, h2]
    have heq_init : EnvEq ρ_init ρ :=
      (EnvEq.setVar_dollar hnodol_hHi _).trans (EnvEq.setVar_dollar hnodol_hI _)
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
    have hloop_res := hfor_ind m hm ρ ρ_init aVal dvs0 ha_lt heq_init
      (by simp [ρ_init, lookup_setVar, hhI_ne_hHi]) (by simp [ρ_init, lookup_setVar])
      hdom_ρ hdom_init hagree_init hsc_m hx_none hdvs0_tys hdvs0_lu'
    have hdom_for : ∀ dv ρ', CoreSem.evalFor m cx.prog ρ x w aVal bVal body = .ok (.val dv ρ') →
        ∀ z, (ρ'.lookup z).isSome = (ρ.lookup z).isSome :=
      fun dv ρ' hf => (evalK_dom_core cx.prog m).2.2.2.1 ρ x w aVal bVal body (.val dv ρ') hf
    have hlf_lt : s3.fns.size < s4.fns.size := by
      rw [hs4]; simp only [Array.set!, Array.size_setIfInBounds]
      exact Nat.lt_of_lt_of_le (show s3.fns.size < sBody0.fns.size by
        simp only [sBody0, sPush_lf, Array.size_push]; exact Nat.lt_succ_self _) kfB_all.fns.size
    have hafter := hafter_sem hnd_ls (by rw [← hnames_eq]; exact hlen_names.symm) hfilter_eq
      (Nat.le_trans hkf_03.fns.size kf_lf.fns.size) hlf_lt rfl
    exact hafter K M brkNames RNext RRet RBrk hkSem haSem A ρ O callTm0 (tupV (encs K dvs0))
      (CoreSem.evalFor m cx.prog ρ x w aVal bVal body) hN4 hnd hfd
      (hG.sub (hkf_03.trans kf_lf) (KF.refl s')) (by rw [hs4_eff]; exact hok)
      hloc0 hloc_ev hsc_m hdom_ρ hdom_for hloop_res

/-- Soundness of `loopK` for runtime-bound `for (x in lo until hi)` loops. -/
theorem loopK_for_ok {n : Nat} [Unf C sf] (ih : All C Tot sf G n) {cx : Ctx}
    (hP : FragG cx.prog G) (hcx : CtxOK cx) {k : K} {x : String} {w : Width} {a b : TT}
    {body : List Stmt} {after : M Tm}
    (hndx : noDollar x = true) (hfb : fragKSs G body = true) (hndb : noDollarSs body = true)
    (hkS : KStruct C Tot sf cx k) (haS : NextStruct C Tot sf cx after)
    {s s' : St} {t : Tm}
    (h : loopK (n + 1) cx k (some (x, w.bits, a, b)) none none body after s = .ok (t, s')) :
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    (∀ A, ev C A a.tm = .trap ∨ ev C A b.tm = .trap → ev C A t = .trap) ∧
    ∀ K M brkNames RNext RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      NextSem C Tot sf cx K M s.fns.size after RNext →
      ∀ A ρ O aVal bVal, NC Tot s → NodupEnv s → FreshDollar s →
        GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true →
        cbelow s.fns.size a.tm = true → cbelow s.fns.size b.tm = true →
        Rel C K A (.word w aVal) a → Rel C K A (.word w bVal) b →
        (ρ.lookup x).isNone = true →
        ∀ m ≤ M, OutK (fun _ ρ' res => RNext ρ' res) RRet RBrk
          (CoreSem.evalFor m cx.prog ρ x w aVal bVal body) (ev C A t) := by
  simp only [loopK] at h
  obtain ⟨st_g, s_g, hg0, h1⟩ := bind_ok h
  obtain ⟨hst_g, hs_g⟩ := get_ok hg0; rw [hst_g, hs_g] at h1
  obtain ⟨_, s1, hbv1, h2⟩ := bind_ok h1
  obtain ⟨_, s2, hbv2, h3⟩ := bind_ok h2
  obtain ⟨_, s2a, hp2, h4⟩ := bind_ok h3
  obtain ⟨-, hs2a⟩ := pure_ok hp2; rw [hs2a] at h4
  obtain ⟨st0, s2b, hg1, h5⟩ := bind_ok h4
  obtain ⟨hst0, hs2b⟩ := get_ok hg1; rw [hst0, hs2b] at h5
  cases hhr : body.any stmtRet with
  | false =>
    simp only [hhr, Bool.false_eq_true, ↓reduceIte] at h5
    obtain ⟨ctl, s3, hp, h6⟩ := bind_ok h5
    obtain ⟨rfl, hs3⟩ := pure_ok hp
    exact loopK_for_body ih hP hcx hndx hfb hndb hkS haS none hbv1 hbv2
      (by rw [hs3]; exact ⟨Step.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h6
  | true =>
    simp only [hhr, ↓reduceIte] at h5
    obtain ⟨ctl, s3, hcd_m, h6⟩ := bind_ok h5
    obtain ⟨d, hcd, rfl⟩ := map_ok' hcd_m
    exact loopK_for_body ih hP hcx hndx hfb hndb hkS haS (some d) hbv1 hbv2 (ctlData_step hcd) h6

end Clever.Kernel.Rec.FromCoreSound
