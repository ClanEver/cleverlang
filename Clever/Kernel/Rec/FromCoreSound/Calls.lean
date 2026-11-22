import Clever.Kernel.Rec.FromCoreSound.Base

/-!
# Clever.Kernel.Rec.FromCoreSound.Calls — calls in the data kernel's translation

The pieces of the proof for function calls (`CoreSem.callFn`), `requires`, `&` arguments and the
direct translation of function bodies (`fnBody`, `tailStmts`, `share`). See the module doc of
`FromCoreSound/Base.lean` for the invariants.

Proven here:

* `evalK_lift`: on code without `return`/`break`, `evalK` (`execK`, `execsK`) is `eval`
  (`exec`, `execs`) one fuel later — so the control-aware semantics of a function body agrees
  with the plain one the expression lemmas are proven against;
* `place_ok`, `readPlace_ne_trap`: a place read (`&` argument, `x.share()`, `ofPlace`);
* `args_ok`: a call's argument loop (`callRaw`'s `forIn`) against `evalArgs`;
* `joinEnv_envRel`, `joinEnv_rel`: inside a join point or a continuation (`share`, `mkJoin`)
  whose argument is the tuple of the visible locals and extra values, each projection means its
  value — the locals mean what they meant outside;
* `GQ.frame`: the global facts for the body of a frame (a function of the signature being made:
  `fnIndex`, `share`, `mkJoin`), its own entry open, from those of the whole step;
* `extendsSt_kf`: what the translation's check after a continuation-passing body
  (`FromCore.extendsSt`) gives — the step only extended the state;
* `Unf`, `cT_sig`: the final callee unfolds in the final signature.

Not yet proven (the statements `PF1`, `PT1` are in `Base.lean`, to be fields of `All` again,
with `all` by strong induction on the budget since `share` runs `tailStmts` two levels down):

1. `share` (`GQ.frame` with the entry at `s.fns.size`; the call `.call i (tuple)` evaluates by
   `Unf` + `Ext.same` to the body under `A' = tuple`, where `joinEnv_envRel` relates the locals
   and the bound value is component `N - 1`), then `PT1` for `tailStmts` by cases: `[]`,
   `[return v]`, a `val`/`var`/assignment (recorded and bound, or shared), an expression
   statement; `next` (shared when the locals grew large). Against `tailK`, using `evalK_lift`.
2. the `requires` loop against `checkReqs` (each clause's effects, then `assert c tt`).
3. `PF1` for `fnIndex`: found (`userFns`); new — the direct path (`requires`, `fnBody`), whose
   `Good` entry is `CallRel (m+1)` from `PT1` under `A' = args` with the parameters bound to
   `proj` (`joinEnv`-like), certified; or the continuation-passing fallback, uncertified, whose
   step facts come from `extendsSt_kf` (the inner entries are fresh, so not certified in `sf`
   by `cert` restored and `GQ.cw`); then the loop-invariant `forIn` (no invariant in the
   fragment: entries of `invs` are kept) and no measure.
4. the call case of `expr` (`memo = []` by `GQ.mem`; `args_ok`, `PF1`, `CallOK` at the callee's
   index, certified by `GQ.allc`; the callee's name is no helper's so the call may fail), and
   `ofPlace`/`x.share()` (`place_ok`); then `fragE` gets back its `.call`, `.ofPlace` and
   `.sliceOp .bufShare` cases.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Clever.Kernel.Rec.FromCoreSound

open Clever.Core
open Clever.Kernel.Rec
open Clever.Kernel.Rec.FromCore
open Clever.Kernel.Rec.CoreSem (DV VEnv Out)
open Clever.Kernel.CoreSem (R)

/-! ## `evalK` on code without `return` or `break` is `eval` -/

def liftV (r : R (DV × VEnv)) : R Out := r >>= fun (v, ρ) => pure (.val v ρ)
def liftS (r : R VEnv) : R Out := r >>= fun ρ => pure (.val .unit ρ)

theorem pick_mem : ∀ (arms : List CaseArm) (k : Nat) (b : Expr), CoreSem.pick arms k = some b →
    ∃ vs, CaseArm.mk vs b ∈ arms
  | [], _, _, h => by simp [CoreSem.pick] at h
  | .mk vs b' :: arms, k, b, h => by
    simp only [CoreSem.pick] at h
    split at h
    · cases h; exact ⟨vs, List.mem_cons_self⟩
    · obtain ⟨ws, hw⟩ := pick_mem arms k b h; exact ⟨ws, List.mem_cons_of_mem _ hw⟩

theorem armsCtl_mem : ∀ {arms : List CaseArm} {vs : List Nat} {b : Expr}, armsCtl arms = false →
    CaseArm.mk vs b ∈ arms → exprCtl b = false
  | [], _, _, _, h => by simp at h
  | .mk ws b' :: arms, vs, b, hc, hm => by
    simp only [armsCtl, Bool.or_eq_false_iff] at hc
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; exact hc.1
    · exact armsCtl_mem hc.2 hm

theorem evalK_binary {n : Nat} {p : Program} {ρ : VEnv} {t : CTy} {pos : Pos} {op : BinOp} {a b : Expr}
    (hop : op ≠ .and ∧ op ≠ .or) :
    CoreSem.evalK (n + 1) p ρ (.binary t pos op a b) = (do
      let o ← CoreSem.evalK n p ρ a
      match o with
      | .val x ρ1 => do
        let o2 ← CoreSem.evalK n p ρ1 b
        match o2 with
        | .val y ρ2 => do let r ← CoreSem.evalBin p a.ty op x y; pure (.val r ρ2)
        | o2 => pure o2
      | o => pure o) := by
  cases op <;> first | rfl | (exfalso; simp_all)

theorem eval_binary' {n : Nat} {p : Program} {ρ : VEnv} {t : CTy} {pos : Pos} {op : BinOp} {a b : Expr}
    (hop : op ≠ .and ∧ op ≠ .or) :
    CoreSem.eval (n + 1) p ρ (.binary t pos op a b) = (do
      let (x, ρ1) ← CoreSem.eval n p ρ a
      let (y, ρ2) ← CoreSem.eval n p ρ1 b
      let r ← CoreSem.evalBin p a.ty op x y
      pure (r, ρ2)) := by
  cases op <;> first | rfl | (exfalso; simp_all)

section Eqs
variable (n : Nat) (p : Program) (ρ : VEnv)

theorem evalK_block (t : CTy) (ss : List Stmt) (r : Expr) : CoreSem.evalK (n + 1) p ρ (.block t ss r) =
    (do let o ← CoreSem.execsK n p ρ ss
        match o with
        | .val _ ρ1 => do let o2 ← CoreSem.evalK n p ρ1 r; pure (o2.scope ρ)
        | o => pure (o.scope ρ)) := rfl

theorem eval_block (t : CTy) (ss : List Stmt) (r : Expr) : CoreSem.eval (n + 1) p ρ (.block t ss r) =
    (do let ρ1 ← CoreSem.execs n p ρ ss
        let (v, ρ2) ← CoreSem.eval n p ρ1 r
        pure (v, CoreSem.restore ρ ρ2)) := rfl

theorem evalK_ite (t : CTy) (c a b : Expr) : CoreSem.evalK (n + 1) p ρ (.ite t c a b) =
    (do let o ← CoreSem.evalK n p ρ c
        match o with
        | .val (.bool true) ρ1 => do let o2 ← CoreSem.evalK n p ρ1 a; pure (o2.scope ρ1)
        | .val (.bool false) ρ1 => do let o2 ← CoreSem.evalK n p ρ1 b; pure (o2.scope ρ1)
        | .val _ _ => .err
        | o => pure o) := rfl

theorem eval_ite (t : CTy) (c a b : Expr) : CoreSem.eval (n + 1) p ρ (.ite t c a b) =
    (do let (v, ρ1) ← CoreSem.eval n p ρ c
        match v with
        | .bool true => do let (r, ρ2) ← CoreSem.eval n p ρ1 a; pure (r, CoreSem.restore ρ1 ρ2)
        | .bool false => do let (r, ρ2) ← CoreSem.eval n p ρ1 b; pure (r, CoreSem.restore ρ1 ρ2)
        | _ => .err) := rfl

theorem evalK_cases (t : CTy) (sc : Expr) (arms : List CaseArm) (d : Option Expr) :
    CoreSem.evalK (n + 1) p ρ (.cases t sc arms d) =
    (do let o ← CoreSem.evalK n p ρ sc
        match o with
        | .val (.vnt _ k _) ρ1 =>
          match CoreSem.pick arms k with
          | some body => do let o ← CoreSem.evalK n p ρ1 body; pure (o.scope ρ1)
          | none =>
            match d with
            | some body => do let o ← CoreSem.evalK n p ρ1 body; pure (o.scope ρ1)
            | none => .err
        | _ => .err) := rfl

theorem eval_cases (t : CTy) (sc : Expr) (arms : List CaseArm) (d : Option Expr) :
    CoreSem.eval (n + 1) p ρ (.cases t sc arms d) =
    (do let (v, ρ1) ← CoreSem.eval n p ρ sc
        match v with
        | .vnt _ k _ =>
          match CoreSem.pick arms k with
          | some body => do let (r, ρ2) ← CoreSem.eval n p ρ1 body; pure (r, CoreSem.restore ρ1 ρ2)
          | none =>
            match d with
            | some body => do let (r, ρ2) ← CoreSem.eval n p ρ1 body; pure (r, CoreSem.restore ρ1 ρ2)
            | none => .err
        | _ => .err) := rfl

theorem evalK_and (t : CTy) (pos : Pos) (a b : Expr) : CoreSem.evalK (n + 1) p ρ (.binary t pos .and a b) =
    (do let o ← CoreSem.evalK n p ρ a
        let .val v ρ1 := o | .err
        match v with
        | .bool true => do
          let o ← CoreSem.evalK n p ρ1 b
          match o with
          | .val (.bool c) ρ2 => pure (.val (.bool c) (CoreSem.restore ρ1 ρ2))
          | .val _ _ => .err
          | o => pure (o.scope ρ1)
        | .bool false => pure (.val (.bool false) ρ1)
        | _ => .err) := rfl

theorem eval_and (t : CTy) (pos : Pos) (a b : Expr) : CoreSem.eval (n + 1) p ρ (.binary t pos .and a b) =
    (do let (v, ρ1) ← CoreSem.eval n p ρ a
        match v with
        | .bool true => do
          let (u, ρ2) ← CoreSem.eval n p ρ1 b
          match u with
          | .bool c => pure (.bool c, CoreSem.restore ρ1 ρ2)
          | _ => .err
        | .bool false => pure (.bool false, ρ1)
        | _ => .err) := rfl

theorem evalK_or (t : CTy) (pos : Pos) (a b : Expr) : CoreSem.evalK (n + 1) p ρ (.binary t pos .or a b) =
    (do let o ← CoreSem.evalK n p ρ a
        let .val v ρ1 := o | .err
        match v with
        | .bool false => do
          let o ← CoreSem.evalK n p ρ1 b
          match o with
          | .val (.bool c) ρ2 => pure (.val (.bool c) (CoreSem.restore ρ1 ρ2))
          | .val _ _ => .err
          | o => pure (o.scope ρ1)
        | .bool true => pure (.val (.bool true) ρ1)
        | _ => .err) := rfl

theorem eval_or (t : CTy) (pos : Pos) (a b : Expr) : CoreSem.eval (n + 1) p ρ (.binary t pos .or a b) =
    (do let (v, ρ1) ← CoreSem.eval n p ρ a
        match v with
        | .bool false => do
          let (u, ρ2) ← CoreSem.eval n p ρ1 b
          match u with
          | .bool c => pure (.bool c, CoreSem.restore ρ1 ρ2)
          | _ => .err
        | .bool true => pure (.bool true, ρ1)
        | _ => .err) := rfl

theorem execsK_cons (s : Stmt) (ss : List Stmt) : CoreSem.execsK (n + 1) p ρ (s :: ss) =
    (do let o ← CoreSem.execK n p ρ s
        match o with
        | .val _ ρ1 => CoreSem.execsK n p ρ1 ss
        | o => pure o) := by cases n <;> rfl

theorem execs_cons (s : Stmt) (ss : List Stmt) : CoreSem.execs (n + 1) p ρ (s :: ss) =
    (do let ρ1 ← CoreSem.exec n p ρ s; CoreSem.execs n p ρ1 ss) := rfl

end Eqs

theorem liftV_bind {r : R (DV × VEnv)} {f : DV × VEnv → R (DV × VEnv)} :
    liftV (r >>= f) = r >>= fun x => liftV (f x) := by
  cases r <;> rfl

/-- On an expression (statement) without `return`, `break` or loops not unrolled, `evalK`
(`execK`, `execsK`) is `eval` (`exec`, `execs`) one fuel later. -/
theorem evalK_lift (p : Program) : ∀ n,
    (∀ ρ e, exprCtl e = false → CoreSem.evalK (n + 1) p ρ e = liftV (CoreSem.eval n p ρ e)) ∧
    (∀ ρ s, stmtCtl s = false → CoreSem.execK (n + 1) p ρ s = liftS (CoreSem.exec n p ρ s)) ∧
    (∀ ρ ss, stmtsCtl ss = false → CoreSem.execsK (n + 1) p ρ ss = liftS (CoreSem.execs n p ρ ss)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun ρ e _ => ?_, fun ρ s _ => ?_, fun ρ ss _ => ?_⟩
    · cases e <;> first | rfl | (cases ‹BinOp› <;> rfl)
    · cases s with
      | ret pos e => simp [stmtCtl] at *
      | brk pos => simp [stmtCtl] at *
      | assign pos pl e => cases pl <;> rfl
      | _ => rfl
    · cases ss <;> rfl
  | succ n ih =>
    obtain ⟨ihe, ihs, ihss⟩ := ih
    refine ⟨fun ρ e hc => ?_, fun ρ s hc => ?_, fun ρ ss hc => ?_⟩
    · cases e with
      | block t ss r =>
        simp only [exprCtl, Bool.or_eq_false_iff] at hc
        rw [evalK_block, eval_block, ihss ρ ss hc.1]
        cases h1 : CoreSem.execs n p ρ ss with
        | err => rfl
        | trap => rfl
        | ok ρ1 =>
          show (do let o2 ← CoreSem.evalK (n + 1) p ρ1 r; pure (o2.scope ρ)) = _
          rw [ihe ρ1 r hc.2]
          simp only [Clever.Kernel.CoreSem.ok_bind]
          cases CoreSem.eval n p ρ1 r with
          | err => rfl
          | trap => rfl
          | ok res => obtain ⟨v, ρ2⟩ := res; rfl
      | ite t c a b =>
        simp only [exprCtl, Bool.or_eq_false_iff] at hc
        rw [evalK_ite, eval_ite, ihe ρ c hc.1.1]
        cases CoreSem.eval n p ρ c with
        | err => rfl
        | trap => rfl
        | ok res =>
          obtain ⟨v, ρ1⟩ := res
          cases v with
          | bool bb =>
            cases bb
            · show (do let o2 ← CoreSem.evalK (n + 1) p ρ1 b; pure (o2.scope ρ1)) = _
              rw [ihe ρ1 b hc.2]
              simp only [Clever.Kernel.CoreSem.ok_bind]
              cases CoreSem.eval n p ρ1 b with
              | err => rfl
              | trap => rfl
              | ok res => obtain ⟨v, ρ2⟩ := res; rfl
            · show (do let o2 ← CoreSem.evalK (n + 1) p ρ1 a; pure (o2.scope ρ1)) = _
              rw [ihe ρ1 a hc.1.2]
              simp only [Clever.Kernel.CoreSem.ok_bind]
              cases CoreSem.eval n p ρ1 a with
              | err => rfl
              | trap => rfl
              | ok res => obtain ⟨v, ρ2⟩ := res; rfl
          | _ => rfl
      | cases t sc arms d =>
        simp only [exprCtl, Bool.or_eq_false_iff] at hc
        rw [evalK_cases, eval_cases, ihe ρ sc hc.1.1]
        cases CoreSem.eval n p ρ sc with
        | err => rfl
        | trap => rfl
        | ok res =>
          obtain ⟨v, ρ1⟩ := res
          simp only [liftV, Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.pure_ok]
          cases v with
          | vnt t' k fs =>
            dsimp only
            cases hp : CoreSem.pick arms k with
            | some body =>
              obtain ⟨vs, hm⟩ := pick_mem arms k body hp
              dsimp only
              rw [ihe ρ1 body (armsCtl_mem hc.1.2 hm)]
              cases CoreSem.eval n p ρ1 body with
              | err => rfl
              | trap => rfl
              | ok res => obtain ⟨v, ρ2⟩ := res; rfl
            | none =>
              cases d with
              | none => rfl
              | some body =>
                simp only [optCtl] at hc
                dsimp only
                rw [ihe ρ1 body hc.2]
                cases CoreSem.eval n p ρ1 body with
                | err => rfl
                | trap => rfl
                | ok res => obtain ⟨v, ρ2⟩ := res; rfl
          | _ => rfl
      | binary t pos op a b =>
        simp only [exprCtl, Bool.or_eq_false_iff] at hc
        by_cases hao : op = .and ∨ op = .or
        · rcases hao with rfl | rfl
          · rw [evalK_and, eval_and, ihe ρ a hc.1]
            cases CoreSem.eval n p ρ a with
            | err => rfl
            | trap => rfl
            | ok res =>
              obtain ⟨v, ρ1⟩ := res
              cases v with
              | bool bb =>
                cases bb
                · rfl
                · show (do let o ← CoreSem.evalK (n + 1) p ρ1 b
                           match o with
                           | Out.val (.bool c) ρ2 => pure (Out.val (.bool c) (CoreSem.restore ρ1 ρ2))
                           | Out.val _ _ => .err
                           | o => pure (o.scope ρ1)) = _
                  rw [ihe ρ1 b hc.2]
                  simp only [Clever.Kernel.CoreSem.ok_bind]
                  cases CoreSem.eval n p ρ1 b with
                  | err => rfl
                  | trap => rfl
                  | ok res => obtain ⟨u, ρ2⟩ := res; cases u <;> rfl
              | _ => rfl
          · rw [evalK_or, eval_or, ihe ρ a hc.1]
            cases CoreSem.eval n p ρ a with
            | err => rfl
            | trap => rfl
            | ok res =>
              obtain ⟨v, ρ1⟩ := res
              cases v with
              | bool bb =>
                cases bb
                · show (do let o ← CoreSem.evalK (n + 1) p ρ1 b
                           match o with
                           | Out.val (.bool c) ρ2 => pure (Out.val (.bool c) (CoreSem.restore ρ1 ρ2))
                           | Out.val _ _ => .err
                           | o => pure (o.scope ρ1)) = _
                  rw [ihe ρ1 b hc.2]
                  simp only [Clever.Kernel.CoreSem.ok_bind]
                  cases CoreSem.eval n p ρ1 b with
                  | err => rfl
                  | trap => rfl
                  | ok res => obtain ⟨u, ρ2⟩ := res; cases u <;> rfl
                · rfl
              | _ => rfl
        · have hne : op ≠ .and ∧ op ≠ .or := ⟨fun e => hao (.inl e), fun e => hao (.inr e)⟩
          rw [evalK_binary hne, eval_binary' hne, ihe ρ a hc.1]
          cases CoreSem.eval n p ρ a with
          | err => rfl
          | trap => rfl
          | ok res =>
            obtain ⟨x, ρ1⟩ := res
            show (do let o2 ← CoreSem.evalK (n + 1) p ρ1 b
                     match o2 with
                     | Out.val y ρ2 => do let r ← CoreSem.evalBin p a.ty op x y; pure (Out.val r ρ2)
                     | o2 => pure o2) = _
            rw [ihe ρ1 b hc.2]
            simp only [Clever.Kernel.CoreSem.ok_bind]
            cases CoreSem.eval n p ρ1 b with
            | err => rfl
            | trap => rfl
            | ok res =>
              obtain ⟨y, ρ2⟩ := res
              show (do let r ← CoreSem.evalBin p a.ty op x y; pure (Out.val r ρ2)) = _
              cases hb : CoreSem.evalBin p a.ty op x y <;> simp [liftV, hb]
      | _ => rfl
    · cases s with
      | «let» pos x t mu init =>
        simp only [stmtCtl] at hc
        rw [show CoreSem.exec (n + 1) p ρ (.let pos x t mu init) =
          (do let (v, ρ1) ← CoreSem.eval n p ρ init; pure (CoreSem.setVar ρ1 x v)) from rfl]
        show (do let o ← CoreSem.evalK (n + 1) p ρ init
                 match o with
                 | Out.val v ρ1 => pure (Out.val .unit (CoreSem.setVar ρ1 x v))
                 | o => pure o) = _
        rw [ihe ρ init hc]
        cases CoreSem.eval n p ρ init with
        | err => rfl
        | trap => rfl
        | ok res => obtain ⟨v, ρ1⟩ := res; rfl
      | assign pos pl e =>
        simp only [stmtCtl] at hc
        cases pl with
        | var t x m =>
          rw [show CoreSem.exec (n + 1) p ρ (.assign pos (.var t x m) e) =
            (do let (v, ρ1) ← CoreSem.eval n p ρ e; pure (CoreSem.setVar ρ1 x v)) from rfl]
          show (do let o ← CoreSem.evalK (n + 1) p ρ e
                   match o with
                   | Out.val v ρ1 => pure (Out.val .unit (CoreSem.setVar ρ1 x v))
                   | o => pure o) = _
          rw [ihe ρ e hc]
          cases CoreSem.eval n p ρ e with
          | err => rfl
          | trap => rfl
          | ok res => obtain ⟨v, ρ1⟩ := res; rfl
        | _ => rfl
      | expr pos e =>
        simp only [stmtCtl] at hc
        rw [show CoreSem.exec (n + 1) p ρ (.expr pos e) =
          (do let (_, ρ1) ← CoreSem.eval n p ρ e; pure ρ1) from rfl]
        show (do let o ← CoreSem.evalK (n + 1) p ρ e
                 match o with
                 | Out.val _ ρ1 => pure (Out.val .unit ρ1)
                 | o => pure o) = _
        rw [ihe ρ e hc]
        cases CoreSem.eval n p ρ e with
        | err => rfl
        | trap => rfl
        | ok res => obtain ⟨v, ρ1⟩ := res; rfl
      | ret pos e => simp [stmtCtl] at hc
      | brk pos => simp [stmtCtl] at hc
      | _ => rfl
    · cases ss with
      | nil => rfl
      | cons s ss =>
        simp only [stmtsCtl, Bool.or_eq_false_iff] at hc
        rw [execsK_cons, execs_cons, ihs ρ s hc.1]
        cases CoreSem.exec n p ρ s with
        | err => rfl
        | trap => rfl
        | ok ρ1 => exact ihss ρ1 ss hc.2

/-! ## Places that are read -/

variable {C : Nat → Val → Res} [NoMore C] {Tot : Nat → Bool} {sf : St} {G : String → Bool}

/-- A constant: its term means `CoreSem.constVal`'s value, and translating it registers only
datatypes. -/
theorem const_ok {p : Program} {x : String} {c : Const} (hc : p.findConst? x = some c) {s s' : St} {r : TT}
    (h : constValueT p c.ty c.value s = .ok (r, s')) :
    TyQ s s' ∧ (∀ N, cbelow N r.tm = true) ∧
    ∀ K A v, CoreSem.constVal p x = .ok v → Rel C K A v r := by
  simp only [constValueT] at h
  cases hv : c.value with
  | bool b =>
    simp only [hv, constValue] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨TyQ.refl _, fun _ => rfl, fun K A v hv' => ?_⟩
    simp only [CoreSem.constVal, hc, hv] at hv'; cases hv'
    exact rel_bool.2 ⟨rfl, rfl⟩
  | uint w k =>
    simp only [hv, constValue] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨TyQ.refl _, fun _ => rfl, fun K A v hv' => ?_⟩
    simp only [CoreSem.constVal, hc, hv] at hv'
    split at hv'
    · rename_i hlt; cases hv'
      exact rel_word.2 ⟨rfl, _, rfl, by simp [Nat.mod_eq_of_lt hlt]⟩
    · cases hv'
  | _ =>
    simp only [hv] at h
    obtain ⟨v, s1, h1, h2⟩ := bind_ok h
    obtain ⟨T, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    refine ⟨(constVal_q _ _ _ _ _ _ _ (Nat.lt_succ_self _) h1).trans (tyOf_q' h3), fun _ => rfl,
      fun K A v' hv' => ?_⟩
    simp [CoreSem.constVal, hc, hv] at hv'

/-- A place of the fragment: its term means the value `readPlace` reads. -/
theorem place_ok : ∀ (n : Nat) (cx : Ctx) (pl : Place), fragPl pl = true → ∀ (s s' : St) (r : TT),
    place n cx pl s = .ok (r, s') →
    TyQ s s' ∧ (∀ N, (∀ q ∈ s.env, cbelow N q.2.tm = true) → cbelow N r.tm = true) ∧
    ∀ K A ρ v, KPre s' K → EnvRel C K A ρ s.env → CoreSem.readPlace cx.prog ρ pl = .ok v → Rel C K A v r := by
  intro n
  induction n with
  | zero => intro cx pl _ s s' r h; simp only [place] at h; exact absurd h tooDeep_ne
  | succ n ih =>
    intro cx pl hf s s' r h
    simp only [place] at h
    cases pl with
    | var t x m =>
      obtain ⟨rfl, hl⟩ := lookupVar_ok h
      refine ⟨TyQ.refl _, fun N hN => hN _ (mem_of_lookup hl), fun K A ρ v _ hρ hv => ?_⟩
      have := hρ x
      rw [hl] at this
      simp only [CoreSem.readPlace] at hv
      cases hx : ρ.lookup x with
      | none => rw [hx] at hv; cases hv
      | some w => rw [hx] at hv this; cases hv; exact this
    | const t x =>
      cases hc : cx.prog.findConst? x with
      | none => simp only [hc] at h; exact absurd h throw_ne
      | some c =>
        simp only [hc] at h
        obtain ⟨q, hnc, hrel⟩ := const_ok (C := C) hc h
        exact ⟨q, fun N _ => hnc N, fun K A ρ v _ _ hv => hrel K A v (by simpa [CoreSem.readPlace] using hv)⟩
    | field t base rn nm idx =>
      simp only [fragPl] at hf
      obtain ⟨v, s1, h1, h2⟩ := bind_ok h
      obtain ⟨k, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨T, s3, h5, h6⟩ := bind_ok h4
      obtain ⟨rfl, rfl⟩ := pure_ok h6
      obtain ⟨q1, nc1, out1⟩ := ih cx base hf s s1 v h1
      obtain ⟨rfl, d, hd, rfl⟩ := recordArity_ok h3
      have q3 := tyOf_q' h5
      refine ⟨q1.trans q3, fun N hN => proj_cb _ _ _ _ (nc1 N hN), fun K A ρ w hK hρ hw => ?_⟩
      simp only [CoreSem.readPlace] at hw
      cases hb : CoreSem.readPlace cx.prog ρ base with
      | err => rw [hb] at hw; cases hw
      | trap => rw [hb] at hw; cases hw
      | ok bv =>
        rw [hb] at hw
        have hrel := out1 K A ρ bv (KPre.of_step q3.step hK) hρ hb
        simp only [Clever.Kernel.CoreSem.ok_bind, hd] at hw
        cases bv with
        | tup vs =>
          simp only at hw
          split at hw
          · rename_i hlen
            cases hx : vs[idx]? with
            | none => rw [hx] at hw; cases hw
            | some x =>
              rw [hx] at hw
              simp only at hw
              split at hw
              · rename_i hty
                cases hw
                have hi : idx < vs.length := (List.getElem?_eq_some_iff.1 hx).1
                have hxi : vs[idx] = w := by
                  have := (List.getElem?_eq_some_iff.1 hx).2; exact this
                refine ⟨?_, tyOf_tyok' hty h5⟩
                have he := hrel.1
                simp only [enc] at he
                have := ev_proj_encs (C := C) hi he
                rw [hxi] at this; rw [← hlen]; exact this
              · cases hw
          · cases hw
        | _ => cases hw
    | variantField t base k fi =>
      simp only [fragPl] at hf
      obtain ⟨v, s1, h1, h2⟩ := bind_ok h
      obtain ⟨na, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨T, s3, h5, h6⟩ := bind_ok h4
      obtain ⟨rfl, rfl⟩ := pure_ok h6
      obtain ⟨q1, nc1, out1⟩ := ih cx base hf s s1 v h1
      obtain ⟨rfl, har⟩ := variantArity_ok h3
      have q3 := tyOf_q' h5
      refine ⟨q1.trans q3, fun N hN => proj_cb _ _ _ _ (by simp [cbelow, nc1 N hN]),
        fun K A ρ w hK hρ hw => ?_⟩
      simp only [CoreSem.readPlace] at hw
      cases hb : CoreSem.readPlace cx.prog ρ base with
      | err => rw [hb] at hw; cases hw
      | trap => rw [hb] at hw; cases hw
      | ok bv =>
        rw [hb] at hw
        have hrel := out1 K A ρ bv (KPre.of_step q3.step hK) hρ hb
        simp only [Clever.Kernel.CoreSem.ok_bind] at hw
        cases bv with
        | vnt t' j fs =>
          simp only at hw
          split at hw
          · rename_i hjk
            obtain ⟨rfl, har'⟩ := hjk
            rw [har] at har'; cases har'
            cases hx : fs[fi]? with
            | none => rw [hx] at hw; cases hw
            | some x =>
              rw [hx] at hw
              simp only at hw
              split at hw
              · rename_i hty
                cases hw
                have hi : fi < fs.length := (List.getElem?_eq_some_iff.1 hx).1
                have hxi : fs[fi] = w := (List.getElem?_eq_some_iff.1 hx).2
                refine ⟨?_, tyOf_tyok' hty h5⟩
                have he := hrel.1
                simp only [enc] at he
                have hu : ev C A (.op1 (.untag j) v.tm) = .ok (tupV (encs K fs)) := by
                  simp only [ev, denWith] at he ⊢; rw [he]; simp [Res.bind, Op1.eval, Res.ofOption]
                have := ev_proj_encs (C := C) hi hu
                rw [hxi] at this; exact this
              · cases hw
          · cases hw
        | _ => cases hw
    | _ => simp [fragPl] at hf

/-! ## The arguments of a call -/

/-- Reading a place never traps. -/
theorem readPlace_ne_trap (p : Program) (ρ : VEnv) : ∀ pl : Place, CoreSem.readPlace p ρ pl ≠ .trap
  | .var _ x _ => by simp only [CoreSem.readPlace]; split <;> simp
  | .const _ x => by simp only [CoreSem.readPlace]; exact constVal_ne_trap p x
  | .field t b r _ i => by
    simp only [CoreSem.readPlace]
    have ih := readPlace_ne_trap p ρ b
    cases hb : CoreSem.readPlace p ρ b with
    | ok v =>
      simp only [Clever.Kernel.CoreSem.ok_bind]
      split
      · split
        · split
          · split <;> simp
          · simp
        · simp
      · simp
    | trap => exact absurd hb ih
    | err => simp
  | .variantField t b k i => by
    simp only [CoreSem.readPlace]
    have ih := readPlace_ne_trap p ρ b
    cases hb : CoreSem.readPlace p ρ b with
    | ok v =>
      simp only [Clever.Kernel.CoreSem.ok_bind]
      split
      · split
        · split
          · split <;> simp
          · simp
        · simp
      · simp
    | trap => exact absurd hb ih
    | err => simp
  | .index .. | .sub .. | .records .. => by simp [CoreSem.readPlace]

/-- One step of `callRaw`'s loop over the arguments. -/
def argStep (fu : Nat) (cx : Ctx) (a : CallArg) (acc : List TT × List Place) :
    M (ForInStep (List TT × List Place)) :=
  match a with
  | .val e => do let x ← expr fu cx e; pure (ForInStep.yield (acc.fst ++ [x], acc.snd))
  | .refTemp e => do let x ← expr fu cx e; pure (ForInStep.yield (acc.fst ++ [x], acc.snd))
  | .ref pl => do let x ← place fu cx pl; pure (ForInStep.yield (acc.fst ++ [x], acc.snd))
  | .refMut pl => do let x ← place fu cx pl; pure (ForInStep.yield (acc.fst ++ [x], acc.snd ++ [pl]))

theorem evalArgs_cons (n : Nat) (p : Program) (ρ : VEnv) (a : CallArg) (as : List CallArg) :
    CoreSem.evalArgs (n + 1) p ρ (a :: as) = (do
      let (v, ρ1) ← CoreSem.evalArg n p ρ a
      let (vs, ρ2) ← CoreSem.evalArgs n p ρ1 as
      pure (v :: vs, ρ2)) := rfl

/-- The arguments translated left to right: their terms mean the values `evalArgs` gives. -/
theorem args_ok {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) :
    ∀ (args : List CallArg), fragArgs G args = true →
    ∀ (acc : List TT × List Place) (s s' : St) r, forIn args acc (argStep n cx) s = .ok (r, s') →
    ∃ vals, r = (acc.1 ++ vals, acc.2) ∧ Step s s' ∧
      (TP Tot s' → NC Tot s → NC Tot s' ∧ ∀ v ∈ vals, cbelow s'.fns.size v.tm = true) ∧
      GS C Tot sf cx.prog s s' ∧
      ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
        allOk C A s.eff.toList = true → OutEs C Tot K A (CoreSem.evalArgs m cx.prog ρ args) s' vals := by
  intro args
  induction args with
  | nil =>
    intro _ acc s s' r h
    simp only [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨[], by simp, Step.refl _, fun _ hn => ⟨hn, by simp⟩, GS.refl _, fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m => exact ⟨hok, trivial, hρ⟩
  | cons a as iha =>
    intro hf acc s s' r h
    simp only [fragArgs, Bool.and_eq_true] at hf
    simp only [List.forIn_cons] at h
    obtain ⟨st, s1, h1, h2⟩ := bind_ok h
    -- the first argument
    have one : ∃ x, st = .yield (acc.1 ++ [x], acc.2) ∧ Step s s1 ∧
        (TP Tot s1 → NC Tot s → NC Tot s1 ∧ cbelow s1.fns.size x.tm = true) ∧ GS C Tot sf cx.prog s s1 ∧
        ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s1 K m → EnvRel C K A ρ s.env →
          allOk C A s.eff.toList = true →
          match CoreSem.evalArg m cx.prog ρ a with
          | .ok (v, ρ') => allOk C A s1.eff.toList = true ∧ Rel C K A v x ∧ EnvRel C K A ρ' s1.env
          | .trap => allOk C A s1.eff.toList = false ∨ (ev C A x.tm = .trap ∧ mayFail0 Tot x.tm = true)
          | .err => True := by
      cases a with
      | val e | refTemp e =>
        simp only [fragArg] at hf
        simp only [argStep] at h1
        obtain ⟨x, s2, h3, h4⟩ := bind_ok h1
        obtain ⟨rfl, rfl⟩ := pure_ok h4
        obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx e hf.1 hP s _ x h3
        refine ⟨x, rfl, st1, nc1, gs1, fun K A m ρ O hN hG hρ hok => ?_⟩
        cases m with
        | zero => trivial
        | succ m => exact out1 K A m ρ O hN hG.dn hρ hok
      | ref pl =>
        simp only [fragArg] at hf
        simp only [argStep] at h1
        obtain ⟨x, s2, h3, h4⟩ := bind_ok h1
        obtain ⟨rfl, rfl⟩ := pure_ok h4
        obtain ⟨q, ncx, out⟩ := place_ok (C := C) n cx pl hf.1 s _ x h3
        refine ⟨x, rfl, q.step, fun _ hn => ⟨q.nc hn, by rw [q.size]; exact ncx _ hn.1⟩, q.gs,
          fun K A m ρ O hN hG hρ hok => ?_⟩
        cases m with
        | zero => trivial
        | succ m =>
        simp only [CoreSem.evalArg]
        cases hr : CoreSem.readPlace cx.prog ρ pl with
        | err => trivial
        | trap => exact absurd hr (readPlace_ne_trap _ _ _)
        | ok v =>
          exact ⟨by rw [q.2.1]; exact hok, out K A ρ v hG.q.kpre hρ hr, by rw [q.1]; exact hρ⟩
      | refMut pl => simp [fragArg] at hf
    obtain ⟨x, rfl, st1, nc1, gs1, out1⟩ := one
    simp only at h2
    obtain ⟨vals, hr, st2, nc2, gs2, out2⟩ := iha hf.2 _ s1 s' r h2
    refine ⟨x :: vals, by rw [hr]; simp, st1.trans st2, fun hT hn => ?_, GS.trans st1 st2 gs1 gs2,
      fun K A m ρ O hN hG hρ hok => ?_⟩
    · obtain ⟨n1, hx⟩ := nc1 (TP.of_step st2 hT) hn
      obtain ⟨n2, hv⟩ := nc2 hT n1
      refine ⟨n2, fun v hv' => ?_⟩
      simp only [List.mem_cons] at hv'
      rcases hv' with rfl | hv'
      · exact cb_mono st2.fns.size _ hx
      · exact hv v hv'
    · cases m with
      | zero => trivial
      | succ m =>
        rw [evalArgs_cons]
        have o1 := out1 K A m ρ O hN (hG.l st2 |>.mono (Nat.le_succ _)) hρ hok
        · cases he : CoreSem.evalArg m cx.prog ρ a with
          | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
          | trap =>
            rw [he] at o1
            simp only [Clever.Kernel.CoreSem.trap_bind]
            rcases o1 with o1 | o1
            · exact .inl (allOk_false_step st2 o1)
            · exact .inr ⟨x, List.mem_cons_self, o1⟩
          | ok res =>
            obtain ⟨dv, ρ1⟩ := res
            rw [he] at o1
            obtain ⟨hok1, hrel, henv⟩ := o1
            simp only [Clever.Kernel.CoreSem.ok_bind]
            have o2 := out2 K A m ρ1 O (nc1 (TP.of_step st2 hG.q.tp) hN).1
              ((hG.r st1).mono (Nat.le_succ _)) henv hok1
            cases he2 : CoreSem.evalArgs m cx.prog ρ1 as with
            | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
            | trap =>
              rw [he2] at o2
              simp only [Clever.Kernel.CoreSem.trap_bind]
              rcases o2 with o2 | ⟨y, hy, o2⟩
              · exact .inl o2
              · exact .inr ⟨y, List.mem_cons_of_mem _ hy, o2⟩
            | ok res2 =>
              obtain ⟨dvs, ρ2⟩ := res2
              rw [he2] at o2
              obtain ⟨hok2, hrel2, henv2⟩ := o2
              simp only [Clever.Kernel.CoreSem.ok_bind]
              exact ⟨hok2, ⟨hrel, hrel2⟩, henv2⟩

/-! ## Join points: the locals passed as one tuple -/

theorem visible_lookup : ∀ (env : List (String × TT)) (x : String), (visible env).lookup x = env.lookup x
  | [], _ => rfl
  | (y, t) :: rest, x => by
    simp only [visible, List.lookup_cons]
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simpa using h
      simp only [this, lookup_filter, h, ite_false]
      exact visible_lookup rest x

theorem visible_mem : ∀ {env : List (String × TT)} {q : String × TT}, q ∈ visible env → env.lookup q.1 = some q.2
  | [], _, h => by simp [visible] at h
  | (y, t) :: rest, q, h => by
    simp only [visible, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨hq, hne⟩
    · simp
    · have : (q.1 == y) = false := by simpa using hne
      simp only [List.lookup_cons, this]
      exact visible_mem hq

theorem visible_sub : ∀ {env : List (String × TT)} {q : String × TT}, q ∈ visible env → q ∈ env
  | [], _, h => by simp [visible] at h
  | (y, t) :: rest, q, h => by
    simp only [visible, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨hq, _⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (visible_sub hq)

/-- The values of the locals, in the order of `loc`. -/
def valsOf (ρ : VEnv) (loc : List (String × TT)) : List DV := loc.map fun q => (ρ.lookup q.1).getD .unit

/-- The locals inside a join point: component `j` of the argument. -/
def joinEnv (n : Nat) (loc : List (String × TT)) : List (String × TT) :=
  loc.zipIdx.map fun ((x, t), j) => (x, ⟨proj n j (.var 0), t.ty⟩)

theorem valsOf_rel {K : List CTy} {A : Env} {ρ : VEnv} {env : List (String × TT)} (h : EnvRel C K A ρ env) :
    ∀ loc : List (String × TT), (∀ q ∈ loc, env.lookup q.1 = some q.2) →
      Forall2 (Rel C K A) (valsOf ρ loc) (loc.map (·.2))
  | [], _ => trivial
  | q :: loc, hl => by
    refine ⟨?_, valsOf_rel h loc (fun q' hq => hl q' (List.mem_cons_of_mem _ hq))⟩
    have e := hl q List.mem_cons_self
    have := h q.1
    rw [e] at this
    cases hx : ρ.lookup q.1 with
    | none => rw [hx] at this; exact this.elim
    | some v => rw [hx] at this; simp only [valsOf, List.map_cons, hx, Option.getD_some]; exact this

theorem forall2_append {α β} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β} {xs' : List α} {ys' : List β},
    Forall2 r xs ys → Forall2 r xs' ys' → Forall2 r (xs ++ xs') (ys ++ ys')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h1, h2 => ⟨h1.1, forall2_append h1.2 h2⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

theorem forall2_getElem {α β} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β} (j : Nat) (hx : j < xs.length)
    (hy : j < ys.length), Forall2 r xs ys → r xs[j] ys[j]
  | _ :: _, _ :: _, 0, _, _, h => h.1
  | _ :: _, _ :: _, j + 1, hx, hy, h => forall2_getElem j (by simpa using hx) (by simpa using hy) h.2
  | [], _, _, hx, _, _ => by simp at hx
  | _ :: _, [], _, _, hy, _ => by simp at hy

/-- Inside a join point whose argument is the tuple of the locals `loc` (and `extra` after
them), with the values `dvs` related to them: the projections mean the values. -/
theorem joinEnv_rel {K : List CTy} {A : Env} {dvs : List DV} {parts : List TT}
    (hp : Forall2 (Rel C K A) dvs parts) :
    ∀ (j : Nat) (hj : j < parts.length),
      Rel C K (fun _ => tupV (encs K dvs)) (dvs[j]'(by rw [Forall2.length hp]; exact hj))
        ⟨proj parts.length j (.var 0), parts[j].ty⟩ := by
  intro j hj
  have hl := Forall2.length hp
  have hj' : j < dvs.length := by rw [hl]; exact hj
  have hr := forall2_getElem j hj' hj hp
  refine ⟨?_, hr.2⟩
  have h0 : ev C (fun _ => tupV (encs K dvs)) (.var 0) = .ok (tupV (encs K dvs)) := rfl
  have := ev_proj_encs (C := C) hj' h0
  have e : proj parts.length j (.var 0) = proj dvs.length j (.var 0) := by rw [hl]
  show ev C _ (proj parts.length j (.var 0)) = _
  rw [e]; exact this

/-- The locals inside a join point, from index `k`. -/
def joinEnvK (N : Nat) (loc : List (String × TT)) (k : Nat) : List (String × TT) :=
  (loc.zipIdx k).map fun ((y, t), j) => (y, (⟨proj N j (.var 0), t.ty⟩ : TT))

theorem joinEnvK_cons (N : Nat) (y : String) (t : TT) (rest : List (String × TT)) (k : Nat) :
    joinEnvK N ((y, t) :: rest) k = (y, ⟨proj N k (.var 0), t.ty⟩) :: joinEnvK N rest (k + 1) := rfl

theorem lookup_joinEnvK (N : Nat) : ∀ (loc : List (String × TT)) (k : Nat) (x : String),
    ((joinEnvK N loc k).lookup x = none ↔ loc.lookup x = none) ∧
    (∀ t, loc.lookup x = some t → ∃ j, j < loc.length ∧ loc[j]? = some (x, t) ∧
      (joinEnvK N loc k).lookup x = some ⟨proj N (k + j) (.var 0), t.ty⟩)
  | [], k, x => ⟨by simp [joinEnvK], fun t h => by simp at h⟩
  | (y, t0) :: rest, k, x => by
    rw [joinEnvK_cons]
    by_cases h : x = y
    · subst h
      refine ⟨by simp, fun t ht => ?_⟩
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at ht
      subst ht
      exact ⟨0, by simp, by simp, by simp⟩
    · have hb : (x == y) = false := by simpa using h
      have ih := lookup_joinEnvK N rest (k + 1) x
      rw [List.lookup_cons, List.lookup_cons, hb]
      refine ⟨ih.1, fun t ht => ?_⟩
      obtain ⟨j, hj, hl, he⟩ := ih.2 t ht
      refine ⟨j + 1, by simp; omega, by simpa using hl, ?_⟩
      rw [he, show k + 1 + j = k + (j + 1) by omega]

/-- The locals inside a join point mean their values outside, when the argument is the tuple
of the visible locals' values (and others after them). -/
theorem joinEnv_envRel {K : List CTy} {A : Env} {ρ : VEnv} {env : List (String × TT)}
    (h : EnvRel C K A ρ env) {extra : List TT} {dex : List DV} (hx : Forall2 (Rel C K A) dex extra) :
    let loc := visible env
    let parts := loc.map (·.2) ++ extra
    Forall2 (Rel C K A) (valsOf ρ loc ++ dex) parts ∧
    EnvRel C K (fun _ => tupV (encs K (valsOf ρ loc ++ dex))) ρ (joinEnvK parts.length loc 0) := by
  intro loc parts
  have hv := valsOf_rel h loc (fun q hq => visible_mem hq)
  have hp : Forall2 (Rel C K A) (valsOf ρ loc ++ dex) parts := forall2_append hv hx
  refine ⟨hp, fun x => ?_⟩
  have hρ := h x
  have hl := lookup_joinEnvK parts.length loc 0 x
  rw [← visible_lookup env x] at hρ
  cases hx' : loc.lookup x with
  | none =>
    rw [hl.1.2 hx']
    rw [hx'] at hρ
    cases hρx : ρ.lookup x with
    | none => trivial
    | some _ => rw [hρx] at hρ; exact hρ.elim
  | some t =>
    obtain ⟨j, hj, hlj, he⟩ := hl.2 t hx'
    rw [he]
    rw [hx'] at hρ
    cases hρx : ρ.lookup x with
    | none => rw [hρx] at hρ; exact hρ.elim
    | some v =>
      simp only [Nat.zero_add]
      have hjp : j < parts.length := by simp [parts]; omega
      have r := joinEnv_rel hp j hjp
      have e1 : (valsOf ρ loc ++ dex)[j]'(by rw [Forall2.length hp]; exact hjp) = v := by
        rw [List.getElem_append_left (by simp [valsOf]; exact hj)]
        simp only [valsOf, List.getElem_map]
        have : loc[j] = (x, t) := by
          have := (List.getElem?_eq_some_iff.1 hlj).2; exact this
        rw [this]; simp [hρx]
      have e2 : parts[j]'hjp = t := by
        simp only [parts]
        rw [List.getElem_append_left (by simp; exact hj)]
        simp only [List.getElem_map]
        have : loc[j] = (x, t) := (List.getElem?_eq_some_iff.1 hlj).2
        rw [this]
      rw [e1, e2] at r
      exact r

/-! ## A state that only extends another (`extendsSt`) -/

theorem lookup_some_mem {β} : ∀ {l : List (String × β)} {g : String} {i : β}, l.lookup g = some i →
    ∃ q ∈ l, q.1 = g
  | [], _, _, h => by simp at h
  | (y, b) :: l, g, i, h => by
    simp only [List.lookup_cons] at h
    by_cases hg : g = y
    · exact ⟨(y, b), List.mem_cons_self, hg.symm⟩
    · have : (g == y) = false := by simpa using hg
      simp only [this] at h
      obtain ⟨q, hq, hq1⟩ := lookup_some_mem h
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1⟩

/-- What the check gives: the step facts. -/
theorem extendsSt_kf {s s' : St} (h : extendsSt s s' = true) (hm : s'.memo = s.memo) : KF s s' := by
  simp only [extendsSt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hds, hdk⟩, hfs⟩, hfk⟩, hus⟩, hun⟩, hhe⟩, hce⟩, -⟩ := h
  refine ⟨?_, ⟨hfs, fun i hi => sameEntry_eq (hfk i hi), fun g i hg => ?_, ?_, fun g i hg => ?_, fun j hj => ?_, hm,
    fun g i hg => ?_⟩⟩
  · -- keys: the prefix is the old keys
    refine ⟨(keys s').drop s.datas.size, ?_⟩
    have hlen : (keys s).length = s.datas.size := by simp [keys]
    have htake : (keys s').take s.datas.size = keys s := by
      apply List.ext_getElem
      · simp [keys, hlen]; omega
      · intro k h1 h2
        have hk : k < s.datas.size := by rw [← hlen]; exact h2
        have := hdk k hk
        simp only [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hds)] at this
        simp only [keys, List.getElem_take, List.getElem_map, Array.getElem_toList]
        exact ((tyEq_iff _ _).1 this).symm
    rw [← htake, List.take_append_drop]
  · obtain ⟨q, hq, rfl⟩ := lookup_some_mem hg
    have := hus q hq
    simp only [beq_iff_eq] at this
    rw [this]; exact hg
  · refine ⟨s'.helpers.take (s'.helpers.length - s.helpers.length), ?_, ?_⟩
    · have e := hhe.1
      simp only [beq_iff_eq] at e
      calc s'.helpers = s'.helpers.take (s'.helpers.length - s.helpers.length) ++
            s'.helpers.drop (s'.helpers.length - s.helpers.length) := (List.take_append_drop _ _).symm
        _ = _ := by rw [e]
    · intro e he; exact hhe.2 e he
  · obtain ⟨q, hq, hq1⟩ := lookup_some_mem hg
    have := hun q hq
    rw [hq1, hg] at this
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with h1 | ⟨_, h2⟩
    · exact .inl h1
    · exact .inr h2
  · have := hce j hj
    simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · obtain ⟨q, hq, hq1⟩ := lookup_some_mem hg
    have := hun q hq
    rw [hq1, hg] at this
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with h1 | ⟨h2, _⟩
    · exact .inl h1
    · exact .inr h2

/-! ## Frames: a function made while its body is translated -/

/-- The callee of the final signature unfolds. -/
theorem cT_sig (sf : St) (f : Nat) (x : Val) :
    cT (sigOf sf) f x = match sf.fns[f]? with
      | some (_, fn) => denWith (cT (sigOf sf)) (fun _ => x) fn.body
      | none => .trap := by
  rw [cT_unfold]
  simp only [sigOf, List.getElem?_map, Array.getElem?_toList]
  cases sf.fns[f]? <;> rfl

/-- The callee unfolds in the final signature (`cT_sig`). -/
class Unf (C : Nat → Val → Res) (sf : St) : Prop where
  unf : ∀ f x, C f x = match sf.fns[f]? with
    | some (_, fn) => denWith C (fun _ => x) fn.body
    | none => .trap

instance (sf : St) : Unf (cT (sigOf sf)) sf := ⟨cT_sig sf⟩

/-- The step `s .. s'` of a frame: entry `i = s.fns.size` pushed (`sA` on), the body translated
(`sA .. sB`), then entry `i` set (`s'`). Inside, `i` is open. -/
theorem GQ.frame {T : Nat → Bool} {O : List Nat} {s sA sB s' : St} {K : List CTy} {X : String × Fn}
    (h : GQ T sf O s s' K) (hA : KF s sA) (hi : s.fns.size < sA.fns.size) (hB : KF sA sB)
    (hf : s'.fns = sB.fns.set! s.fns.size X) (hdat : s'.datas = sB.datas) (hu : s'.userFns = sB.userFns)
    (hh : s'.helpers = sB.helpers) (hc : s'.cert = sB.cert)
    (hX : (sB.fns[s.fns.size]?).map hd = some (hd X)) :
    GQ T sf (s.fns.size :: O) sA sB K := by
  have hiB : s.fns.size < sB.fns.size := Nat.lt_of_lt_of_le hi hB.fns.size
  have hsz : s'.fns.size = sB.fns.size := by rw [hf]; simp
  have hget : ∀ j, j ≠ s.fns.size → s'.fns[j]? = sB.fns[j]? := by
    intro j hj; rw [hf]; simp [Array.getElem?_setIfInBounds, Ne.symm hj]
  have hgeti : s'.fns[s.fns.size]? = some X := by
    rw [hf]; simp [Array.getElem?_setIfInBounds, hiB]
  have hext := h.ext
  have hheads' : ∀ j : Nat, (s'.fns[j]?).map FromCoreSound.hd = (sB.fns[j]?).map FromCoreSound.hd := by
    intro j
    by_cases hj : j = s.fns.size
    · subst hj; rw [hgeti, hX]; rfl
    · rw [hget j hj]
  have hheads : ∀ j : Nat, (s'.fns[j]?).map Prod.fst = (sB.fns[j]?).map Prod.fst := by
    intro j
    have := congrArg (Option.map Prod.fst) (hheads' j)
    simp only [Option.map_map] at this
    exact this
  obtain ⟨lh, ehl, bhl⟩ := hext.helpers
  refine ⟨fun j hj => ?_, ⟨by rw [← hsz]; exact hext.size, fun j hj hO => ?_, fun j hj => ?_,
    fun g j hg => hext.users g j (by rw [hu]; exact hg), ⟨lh, by rw [ehl, hh], fun e he => by
      rw [← hsz]; exact bhl e he⟩, fun j hj hcj => ?_⟩, ?_, fun f hfB => ?_,
    fun g j hg => h.allc g j (by rw [hu]; exact hg), fun g j hg => ?_, fun j hj => ?_, ?_⟩
  · simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact hi
    · exact Nat.lt_trans (h.open_lt j hj) hi
  · simp only [List.mem_cons, not_or] at hO
    rw [hext.same j (by rw [hsz]; exact hj) hO.2, hget j hO.1]
  · rw [hext.head j (by rw [hsz]; exact hj), hheads' j]
  · have := hext.cert j (by rw [hsz]; exact hj) hcj
    rw [hc] at this; exact this
  · obtain ⟨l, hl⟩ := h.kpre
    refine ⟨l, ?_⟩
    rw [hl]; simp only [keys, hdat]
  · rw [← totalIn_eq (s := sB) (s' := s') hfB (hheads f) ⟨[], by rw [hh]; rfl, by simp⟩]
    exact h.tp f (by rw [hsz]; exact hfB)
  · rcases hA.fns.uname g j hg with h' | h'
    · have := h.un g j h'
      have hj : j < s.fns.size := by
        cases hx : s.fns[j]? with
        | none => rw [hx] at this; cases this
        | some _ => exact (Array.getElem?_eq_some_iff.1 hx).1
      rw [hA.fns.same j hj]; exact this
    · exact h'
  · rcases hA.fns.cert j hj with h' | ⟨_, hb⟩
    · exact Nat.lt_of_lt_of_le (h.cw j h') hA.fns.size
    · exact hb
  · rw [hA.fns.memo]; exact h.mem

end Clever.Kernel.Rec.FromCoreSound
