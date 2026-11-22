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

/-- On an expression (statement) without `return`, `break` or loops, `evalK`
(`execK`, `execsK`) is `eval` (`exec`, `execs`) one fuel later. -/
theorem evalK_lift (p : Program) : ∀ n,
    (∀ ρ e, exprCtl e = false → noForE e = true → CoreSem.evalK (n + 1) p ρ e = liftV (CoreSem.eval n p ρ e)) ∧
    (∀ ρ s, stmtCtl s = false → noForS s = true → CoreSem.execK (n + 1) p ρ s = liftS (CoreSem.exec n p ρ s)) ∧
    (∀ ρ ss, stmtsCtl ss = false → noForSs ss = true → CoreSem.execsK (n + 1) p ρ ss = liftS (CoreSem.execs n p ρ ss)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun ρ e _ _ => ?_, fun ρ s _ hnf => ?_, fun ρ ss _ _ => ?_⟩
    · cases e <;> first | rfl | (cases ‹BinOp› <;> rfl)
    · cases s with
      | ret pos e => simp [stmtCtl] at *
      | brk pos => simp [stmtCtl] at *
      | forRange _ _ _ _ _ _ => simp [noForS] at hnf
      | «while» _ _ _ _ => simp [stmtCtl] at *
      | assign pos pl e =>
        cases pl with
        | index _ _ b _ _ =>
          cases b with
          | var _ x _ =>
            simp only [CoreSem.execK, CoreSem.exec, liftS]
            cases ρ.lookup x with | none => rfl | some vx => cases vx <;> rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    · cases ss <;> rfl
  | succ n ih =>
    obtain ⟨ihe, ihs, ihss⟩ := ih
    refine ⟨fun ρ e hc hnf => ?_, fun ρ s hc hnf => ?_, fun ρ ss hc hnf => ?_⟩
    · cases e with
      | block t ss r =>
        simp only [exprCtl, Bool.or_eq_false_iff] at hc
        simp only [noForE, Bool.and_eq_true] at hnf
        rw [evalK_block, eval_block, ihss ρ ss hc.1 hnf.1]
        cases h1 : CoreSem.execs n p ρ ss with
        | err => rfl
        | trap => rfl
        | ok ρ1 =>
          show (do let o2 ← CoreSem.evalK (n + 1) p ρ1 r; pure (o2.scope ρ)) = _
          rw [ihe ρ1 r hc.2 hnf.2]
          simp only [Clever.Kernel.CoreSem.ok_bind]
          cases CoreSem.eval n p ρ1 r with
          | err => rfl
          | trap => rfl
          | ok res => obtain ⟨v, ρ2⟩ := res; rfl
      | ite t c a b =>
        simp only [exprCtl, Bool.or_eq_false_iff] at hc
        simp only [noForE, Bool.and_eq_true] at hnf
        rw [evalK_ite, eval_ite, ihe ρ c hc.1.1 hnf.1.1]
        cases CoreSem.eval n p ρ c with
        | err => rfl
        | trap => rfl
        | ok res =>
          obtain ⟨v, ρ1⟩ := res
          cases v with
          | bool bb =>
            cases bb
            · show (do let o2 ← CoreSem.evalK (n + 1) p ρ1 b; pure (o2.scope ρ1)) = _
              rw [ihe ρ1 b hc.2 hnf.2]
              simp only [Clever.Kernel.CoreSem.ok_bind]
              cases CoreSem.eval n p ρ1 b with
              | err => rfl
              | trap => rfl
              | ok res => obtain ⟨v, ρ2⟩ := res; rfl
            · show (do let o2 ← CoreSem.evalK (n + 1) p ρ1 a; pure (o2.scope ρ1)) = _
              rw [ihe ρ1 a hc.1.2 hnf.1.2]
              simp only [Clever.Kernel.CoreSem.ok_bind]
              cases CoreSem.eval n p ρ1 a with
              | err => rfl
              | trap => rfl
              | ok res => obtain ⟨v, ρ2⟩ := res; rfl
          | _ => rfl
      | cases t sc arms d =>
        simp only [exprCtl, Bool.or_eq_false_iff] at hc
        simp only [noForE, Bool.and_eq_true] at hnf
        rw [evalK_cases, eval_cases, ihe ρ sc hc.1.1 hnf.1.1]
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
              rw [ihe ρ1 body (armsCtl_mem hc.1.2 hm) (noForArms_mem hnf.1.2 hm)]
              cases CoreSem.eval n p ρ1 body with
              | err => rfl
              | trap => rfl
              | ok res => obtain ⟨v, ρ2⟩ := res; rfl
            | none =>
              cases d with
              | none => rfl
              | some body =>
                simp only [optCtl] at hc
                simp only [noForOpt] at hnf
                dsimp only
                rw [ihe ρ1 body hc.2 hnf.2]
                cases CoreSem.eval n p ρ1 body with
                | err => rfl
                | trap => rfl
                | ok res => obtain ⟨v, ρ2⟩ := res; rfl
          | _ => rfl
      | binary t pos op a b =>
        simp only [exprCtl, Bool.or_eq_false_iff] at hc
        simp only [noForE, Bool.and_eq_true] at hnf
        by_cases hao : op = .and ∨ op = .or
        · rcases hao with rfl | rfl
          · rw [evalK_and, eval_and, ihe ρ a hc.1 hnf.1]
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
                  rw [ihe ρ1 b hc.2 hnf.2]
                  simp only [Clever.Kernel.CoreSem.ok_bind]
                  cases CoreSem.eval n p ρ1 b with
                  | err => rfl
                  | trap => rfl
                  | ok res => obtain ⟨u, ρ2⟩ := res; cases u <;> rfl
              | _ => rfl
          · rw [evalK_or, eval_or, ihe ρ a hc.1 hnf.1]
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
                  rw [ihe ρ1 b hc.2 hnf.2]
                  simp only [Clever.Kernel.CoreSem.ok_bind]
                  cases CoreSem.eval n p ρ1 b with
                  | err => rfl
                  | trap => rfl
                  | ok res => obtain ⟨u, ρ2⟩ := res; cases u <;> rfl
                · rfl
              | _ => rfl
        · have hne : op ≠ .and ∧ op ≠ .or := ⟨fun e => hao (.inl e), fun e => hao (.inr e)⟩
          rw [evalK_binary hne, eval_binary' hne, ihe ρ a hc.1 hnf.1]
          cases CoreSem.eval n p ρ a with
          | err => rfl
          | trap => rfl
          | ok res =>
            obtain ⟨x, ρ1⟩ := res
            show (do let o2 ← CoreSem.evalK (n + 1) p ρ1 b
                     match o2 with
                     | Out.val y ρ2 => do let r ← CoreSem.evalBin p a.ty op x y; pure (Out.val r ρ2)
                     | o2 => pure o2) = _
            rw [ihe ρ1 b hc.2 hnf.2]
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
        simp only [noForS] at hnf
        rw [show CoreSem.exec (n + 1) p ρ (.let pos x t mu init) =
          (do let (v, ρ1) ← CoreSem.eval n p ρ init; pure (CoreSem.setVar ρ1 x v)) from rfl]
        show (do let o ← CoreSem.evalK (n + 1) p ρ init
                 match o with
                 | Out.val v ρ1 => pure (Out.val .unit (CoreSem.setVar ρ1 x v))
                 | o => pure o) = _
        rw [ihe ρ init hc hnf]
        cases CoreSem.eval n p ρ init with
        | err => rfl
        | trap => rfl
        | ok res => obtain ⟨v, ρ1⟩ := res; rfl
      | assign pos pl e =>
        simp only [stmtCtl] at hc
        cases pl with
        | var t x m =>
          simp only [noForS] at hnf
          rw [show CoreSem.exec (n + 1) p ρ (.assign pos (.var t x m) e) =
            (do let (v, ρ1) ← CoreSem.eval n p ρ e; pure (CoreSem.setVar ρ1 x v)) from rfl]
          show (do let o ← CoreSem.evalK (n + 1) p ρ e
                   match o with
                   | Out.val v ρ1 => pure (Out.val .unit (CoreSem.setVar ρ1 x v))
                   | o => pure o) = _
          rw [ihe ρ e hc hnf]
          cases CoreSem.eval n p ρ e with
          | err => rfl
          | trap => rfl
          | ok res => obtain ⟨v, ρ1⟩ := res; rfl
        | index t1 w1 b i p1 =>
          cases b with
          | var t2 x m =>
            simp only [noForS, Bool.and_eq_true, Bool.not_eq_true'] at hnf
            obtain ⟨⟨hci, hnfi⟩, hnfe⟩ := hnf
            rw [show CoreSem.exec (n + 1) p ρ (.assign pos (.index t1 w1 (.var t2 x m) i p1) e) = (do
              match ρ.lookup x with
              | some (.seq _ xs) =>
                let (iv, ρ1) ← CoreSem.eval n p ρ i
                let k ← CoreSem.idxToNat iv
                if k < xs.length then
                  let (v, ρ2) ← CoreSem.eval n p ρ1 e
                  match ρ2.lookup x with
                  | some (.seq e' xs') =>
                    if k < xs'.length then
                      if CoreSem.hasTy p e' v then pure (CoreSem.setVar ρ2 x (.seq e' (xs'.set k v))) else .err
                    else .trap
                  | _ => .err
                else .trap
              | _ => .err) from rfl]
            show (do
              match ρ.lookup x with
              | some (.seq _ xs) =>
                let o0 ← CoreSem.evalK (n + 1) p ρ i
                match o0 with
                | Out.val iv ρ1 =>
                  let k ← CoreSem.idxToNat iv
                  if k < xs.length then
                    let o ← CoreSem.evalK (n + 1) p ρ1 e
                    match o with
                    | Out.val v ρ2 =>
                      match ρ2.lookup x with
                      | some (.seq e' xs') =>
                        if k < xs'.length then
                          if CoreSem.hasTy p e' v then pure (Out.val .unit (CoreSem.setVar ρ2 x (.seq e' (xs'.set k v)))) else .err
                        else .trap
                      | _ => .err
                    | o => pure o
                  else .trap
                | o0 => pure o0
              | _ => .err) = _
            cases hlu : ρ.lookup x with
            | none => rfl
            | some vx =>
              cases vx with
              | seq ety xs =>
                dsimp only
                rw [ihe ρ i hci hnfi]
                cases h1 : CoreSem.eval n p ρ i with
                | err => rfl
                | trap => rfl
                | ok resi =>
                  obtain ⟨iv, ρ1⟩ := resi
                  simp only [liftV, liftS, Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.pure_ok]
                  cases h2 : CoreSem.idxToNat iv with
                  | err => rfl
                  | trap => rfl
                  | ok k =>
                    simp only [Clever.Kernel.CoreSem.ok_bind]
                    split
                    · rw [ihe ρ1 e hc hnfe]
                      cases h3 : CoreSem.eval n p ρ1 e with
                      | err => rfl
                      | trap => rfl
                      | ok rese =>
                        obtain ⟨v, ρ2⟩ := rese
                        simp only [liftV, Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.pure_ok]
                        cases ρ2.lookup x with
                        | none => rfl
                        | some vx2 =>
                          cases vx2 with
                          | seq e' xs' =>
                            dsimp only
                            split
                            · split <;> rfl
                            · rfl
                          | _ => rfl
                    · rfl
              | _ => rfl
          | _ => rfl
        | _ => rfl
      | expr pos e =>
        simp only [stmtCtl] at hc
        simp only [noForS] at hnf
        rw [show CoreSem.exec (n + 1) p ρ (.expr pos e) =
          (do let (_, ρ1) ← CoreSem.eval n p ρ e; pure ρ1) from rfl]
        show (do let o ← CoreSem.evalK (n + 1) p ρ e
                 match o with
                 | Out.val _ ρ1 => pure (Out.val .unit ρ1)
                 | o => pure o) = _
        rw [ihe ρ e hc hnf]
        cases CoreSem.eval n p ρ e with
        | err => rfl
        | trap => rfl
        | ok res => obtain ⟨v, ρ1⟩ := res; rfl
      | ret pos e => simp [stmtCtl] at hc
      | brk pos => simp [stmtCtl] at hc
      | forRange _ _ _ _ _ _ => simp [noForS] at hnf
      | «while» _ _ _ _ => simp [stmtCtl] at hc
      | _ => rfl
    · cases ss with
      | nil => rfl
      | cons s ss =>
        simp only [stmtsCtl, Bool.or_eq_false_iff] at hc
        simp only [noForSs, Bool.and_eq_true] at hnf
        rw [execsK_cons, execs_cons, ihs ρ s hc.1 hnf.1]
        cases CoreSem.exec n p ρ s with
        | err => rfl
        | trap => rfl
        | ok ρ1 => exact ihss ρ1 ss hc.2 hnf.2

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
                refine ⟨?_, tyOf_tyok' hK hty h5⟩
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
                refine ⟨?_, tyOf_tyok' hK hty h5⟩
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
def argStep (fu : Nat) (cx : Ctx) (a : CallArg)
    (acc : List TT × List (PlacePath × CTy) × List Tm) :
    M (ForInStep (List TT × List (PlacePath × CTy) × List Tm)) :=
  match a with
  | .val e => do let x ← expr fu cx e; pure (ForInStep.yield (acc.1 ++ [x], acc.2.1, acc.2.2))
  | .refTemp e => do let x ← expr fu cx e; pure (ForInStep.yield (acc.1 ++ [x], acc.2.1, acc.2.2))
  | .ref pl => do let x ← place fu cx pl; pure (ForInStep.yield (acc.1 ++ [x], acc.2.1, acc.2.2))
  | .refMut pl => do
    let (v, pp, idxs') ← evalMutPlace fu cx pl acc.2.2
    pure (ForInStep.yield (acc.1 ++ [v], acc.2.1 ++ [(pp, pl.ty)], idxs'))

theorem evalArgsMut_cons_val (n : Nat) (p : Program) (ρ : VEnv) (e : Expr) (as : List CallArg) :
    CoreSem.evalArgsMut (n + 1) p ρ (.val e :: as) = (do
      let (v, ρ1) ← CoreSem.eval n p ρ e
      let (vs, ms, ρ2) ← CoreSem.evalArgsMut n p ρ1 as
      pure (v :: vs, ms, ρ2)) := rfl

theorem evalArgsMut_cons_refTemp (n : Nat) (p : Program) (ρ : VEnv) (e : Expr) (as : List CallArg) :
    CoreSem.evalArgsMut (n + 1) p ρ (.refTemp e :: as) = (do
      let (v, ρ1) ← CoreSem.eval n p ρ e
      let (vs, ms, ρ2) ← CoreSem.evalArgsMut n p ρ1 as
      pure (v :: vs, ms, ρ2)) := rfl

theorem evalArgsMut_cons_ref (n : Nat) (p : Program) (ρ : VEnv) (pl : Place) (as : List CallArg) :
    CoreSem.evalArgsMut (n + 1) p ρ (.ref pl :: as) = (do
      let v ← CoreSem.readPlace p ρ pl
      let (vs, ms, ρ2) ← CoreSem.evalArgsMut n p ρ as
      pure (v :: vs, ms, ρ2)) := rfl

/-- The arguments translated left to right: their terms mean the values `evalArgsMut` gives
(with empty `&mut` slots on the non-`&mut` fragment). -/
theorem args_ok {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) :
    ∀ (args : List CallArg), fragArgs G args = true →
    ∀ (acc : List TT × List (PlacePath × CTy) × List Tm) (s s' : St) r,
    forIn args acc (argStep n cx) s = .ok (r, s') →
    ∃ vals, r = (acc.1 ++ vals, acc.2.1, acc.2.2) ∧ Step s s' ∧
      (TP Tot s' → NC Tot s → NC Tot s' ∧ ∀ v ∈ vals, cbelow s'.fns.size v.tm = true) ∧
      GS C Tot sf cx.prog s s' ∧
      ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
        allOk C A s.eff.toList = true →
        match CoreSem.evalArgsMut m cx.prog ρ args with
        | .ok (dvs, ms, ρ') => ms = [] ∧ allOk C A s'.eff.toList = true ∧ Forall2 (Rel C K A) dvs vals ∧ EnvRel C K A ρ' s'.env
        | .trap => allOk C A s'.eff.toList = false ∨ ∃ v ∈ vals, ev C A v.tm = .trap ∧ mayFail0 Tot v.tm = true
        | .err => True := by
  intro args
  induction args with
  | nil =>
    intro _ acc s s' r h
    simp only [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨[], by simp, Step.refl _, fun _ hn => ⟨hn, by simp⟩, GS.refl _, fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m => exact ⟨rfl, hok, trivial, hρ⟩
  | cons a as iha =>
    intro hf acc s s' r h
    simp only [fragArgs, Bool.and_eq_true] at hf
    simp only [List.forIn_cons] at h
    obtain ⟨st, s1, h1, h2⟩ := bind_ok h
    have one : ∃ x, st = .yield (acc.1 ++ [x], acc.2.1, acc.2.2) ∧ Step s s1 ∧
        (TP Tot s1 → NC Tot s → NC Tot s1 ∧ cbelow s1.fns.size x.tm = true) ∧ GS C Tot sf cx.prog s s1 ∧
        ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s1 K m → EnvRel C K A ρ s.env →
          allOk C A s.eff.toList = true →
          match CoreSem.evalArg (m + 1) cx.prog ρ a with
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
        exact ⟨x, rfl, st1, nc1, gs1, fun K A m ρ O hN hG hρ hok => out1 K A m ρ O hN hG hρ hok⟩
      | ref pl =>
        simp only [fragArg] at hf
        simp only [argStep] at h1
        obtain ⟨x, s2, h3, h4⟩ := bind_ok h1
        obtain ⟨rfl, rfl⟩ := pure_ok h4
        obtain ⟨q, ncx, out⟩ := place_ok (C := C) n cx pl hf.1 s _ x h3
        refine ⟨x, rfl, q.step, fun _ hn => ⟨q.nc hn, by rw [q.size]; exact ncx _ hn.1⟩, q.gs,
          fun K A m ρ O hN hG hρ hok => ?_⟩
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
        have hstep1 : CoreSem.evalArgsMut (m + 1) cx.prog ρ (a :: as) = (do
            let (v, ρ1) ← CoreSem.evalArg (m + 1) cx.prog ρ a
            let (vs, ms, ρ2) ← CoreSem.evalArgsMut m cx.prog ρ1 as
            pure (v :: vs, ms, ρ2)) := by
          cases a with
          | val e => rfl
          | refTemp e => rfl
          | ref pl =>
            simp only [evalArgsMut_cons_ref, CoreSem.evalArg]
            cases CoreSem.readPlace cx.prog ρ pl <;> rfl
          | refMut _ => simp [fragArg] at hf
        rw [hstep1]
        have o1 := out1 K A m ρ O hN (hG.l st2 |>.mono (Nat.le_succ _)) hρ hok
        cases he : CoreSem.evalArg (m + 1) cx.prog ρ a with
        | err => simp only [Clever.Kernel.CoreSem.err_bind]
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
          cases he2 : CoreSem.evalArgsMut m cx.prog ρ1 as with
          | err => simp only [Clever.Kernel.CoreSem.err_bind]
          | trap =>
            rw [he2] at o2
            simp only [Clever.Kernel.CoreSem.trap_bind]
            rcases o2 with o2 | ⟨y, hy, o2⟩
            · exact .inl o2
            · exact .inr ⟨y, List.mem_cons_of_mem _ hy, o2⟩
          | ok res2 =>
            obtain ⟨dvs, ms, ρ2⟩ := res2
            rw [he2] at o2
            obtain ⟨hms, hok2, hrel2, henv2⟩ := o2
            simp only [Clever.Kernel.CoreSem.ok_bind]
            exact ⟨hms, hok2, ⟨hrel, hrel2⟩, henv2⟩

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
  · -- datas: the prefix is the old datas
    refine ⟨s'.datas.toList.drop s.datas.size, ?_⟩
    have htake : s'.datas.toList.take s.datas.size = s.datas.toList := by
      apply List.ext_getElem
      · simp; omega
      · intro k h1 h2
        have hk : k < s.datas.size := by simpa using h2
        have := hdk k hk
        simp only [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hds),
          Bool.and_eq_true, beq_iff_eq] at this
        simp only [List.getElem_take, Array.getElem_toList]
        exact Prod.ext ((tyEq_iff _ _).1 this.1).symm this.2.symm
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
(`sA .. sB`), then entry `i` set (`s'`), optionally certifying `i`. Inside, `i` is open. -/
theorem GQ.frame {T : Nat → Bool} {O : List Nat} {s sA sB s' : St} {K : List CTy} {X : String × Fn}
    (h : GQ T sf O s s' K) (hA : KF s sA) (hi : s.fns.size < sA.fns.size) (hB : KF sA sB)
    (hf : s'.fns = sB.fns.set! s.fns.size X) (hdat : s'.datas = sB.datas) (hu : s'.userFns = sB.userFns)
    (hh : s'.helpers = sB.helpers) (hc : s'.cert = sB.cert ∨ s'.cert = s.fns.size :: sB.cert)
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
      rw [← hsz]; exact bhl e he⟩, fun k hk => by
      rw [← hdat] at hk ⊢; exact hext.dsame k hk⟩, ?_, fun f hfB => ?_,
    fun g j hg => ?_, hA.fns.hw h.hw, ?_⟩
  · simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact hi
    · exact Nat.lt_trans (h.open_lt j hj) hi
  · simp only [List.mem_cons, not_or] at hO
    rw [hext.same j (by rw [hsz]; exact hj) hO.2, hget j hO.1]
  · rw [hext.head j (by rw [hsz]; exact hj), hheads' j]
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
  · rw [hA.fns.memo]; exact h.mem

/-! ## Frame closure, `share`, `tailStmts`, `requires`, `fnIndex`, and calls -/

theorem ev_tupleTm_trap {A : Env} : ∀ ts : List Tm, (∃ t ∈ ts, ev C A t = .trap) →
    ev C A (tupleTm ts) = .trap
  | [], ⟨_, h, _⟩ => by simp at h
  | [t], ⟨t', h, h1⟩ => by simp only [List.mem_singleton] at h; subst h; exact h1
  | t :: t' :: ts, ⟨x, hx, h1⟩ => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ev_op2_trap (.inl h1)
    · exact ev_op2_trap (.inr (ev_tupleTm_trap (t' :: ts) ⟨x, by simpa using hx, h1⟩))

theorem ev_call_trap {A : Env} {f : Nat} {a : Tm} (h : ev C A a = .trap) :
    ev C A (.call f a) = .trap := by
  simp only [ev, denWith] at h ⊢; rw [h]; rfl

/-- Closing a frame produces a `KF` step from before the push to after the set, even if
`memo` was temporarily cleared inside the frame and restored on exit. -/
theorem kf_frame_close {s sA sB s' : St} {X : String × Fn}
    (hdA : DExt s sA)
    (hszA : s.fns.size < sA.fns.size)
    (hsameA : ∀ j, j < s.fns.size → sA.fns[j]? = s.fns[j]?)
    (husersA : ∀ g j, s.userFns.lookup g = some j → sA.userFns.lookup g = some j)
    (hhelpA : ∃ l, sA.helpers = l ++ s.helpers ∧ ∀ e ∈ l, s.fns.size ≤ e.2 ∧ e.2 < sA.fns.size)
    (hunameA : ∀ g j, sA.userFns.lookup g = some j → s.userFns.lookup g = some j ∨ (sA.fns[j]?).map (·.1) = some g)
    (hcertA : ∀ j ∈ sA.cert, j ∈ s.cert ∨ (s.fns.size ≤ j ∧ j < sA.fns.size))
    (hufreshA : ∀ g j, sA.userFns.lookup g = some j → s.userFns.lookup g = some j ∨ s.fns.size ≤ j)
    (hB : KF sA sB)
    (hf : s'.fns = sB.fns.set! s.fns.size X) (hdat : s'.datas = sB.datas) (hu : s'.userFns = sB.userFns)
    (hh : s'.helpers = sB.helpers) (hc : s'.cert = sB.cert ∨ s'.cert = s.fns.size :: sB.cert)
    (hm : s'.memo = s.memo) (hX : (sB.fns[s.fns.size]?).map Prod.fst = some X.1) :
    KF s s' := by
  have hiB : s.fns.size < sB.fns.size := Nat.lt_of_lt_of_le hszA hB.fns.size
  have hsz' : s'.fns.size = sB.fns.size := by rw [hf]; simp
  have hget : ∀ j, j ≠ s.fns.size → s'.fns[j]? = sB.fns[j]? := by
    intro j hj; rw [hf]; simp [Array.getElem?_setIfInBounds, Ne.symm hj]
  have hgeti : s'.fns[s.fns.size]? = some X := by
    rw [hf]; simp [Array.getElem?_setIfInBounds, hiB]
  have hname : ∀ (j : Nat), (s'.fns[j]?).map Prod.fst = (sB.fns[j]?).map Prod.fst := by
    intro j
    by_cases hj : j = s.fns.size
    · subst hj; rw [hgeti, hX]; rfl
    · rw [hget j hj]
  obtain ⟨l1, e1, b1⟩ := hhelpA
  obtain ⟨l2, e2, b2⟩ := hB.fns.helpers
  refine ⟨hdA.trans (hB.dext.trans (DExt.of_eq hdat)),
    ⟨by rw [hsz']; exact Nat.le_of_lt hiB,
     fun j hj => by rw [hget j (Nat.ne_of_lt hj), hB.fns.same j (Nat.lt_trans hj hszA), hsameA j hj],
     fun g j hg => by rw [hu]; exact hB.fns.users g j (husersA g j hg),
     ⟨l2 ++ l1, by rw [hh, e2, e1, List.append_assoc], fun e he => by
       rcases List.mem_append.1 he with he | he
       · exact ⟨Nat.le_trans (Nat.le_of_lt hszA) (b2 e he).1, by rw [hsz']; exact (b2 e he).2⟩
       · exact ⟨(b1 e he).1, by rw [hsz']; exact Nat.lt_of_lt_of_le (b1 e he).2 hB.fns.size⟩⟩,
     fun g j hg => by
       rw [hu] at hg
       rcases hB.fns.uname g j hg with h1 | h1
       · rcases hunameA g j h1 with h2 | h2
         · exact .inl h2
         · right
           have hj : j < sA.fns.size := by
             cases hx : sA.fns[j]? with
             | none => rw [hx] at h2; cases h2
             | some _ => exact (Array.getElem?_eq_some_iff.1 hx).1
           rw [hname j, hB.fns.same j hj]; exact h2
       · exact .inr (by rw [hname j]; exact h1),
     fun j hj => by
       have hmem : j = s.fns.size ∨ j ∈ sB.cert := by
         rcases hc with hc | hc
         · rw [hc] at hj; exact .inr hj
         · rw [hc] at hj; exact List.mem_cons.1 hj
       rcases hmem with rfl | hmem
       · exact .inr ⟨Nat.le_refl _, by rw [hsz']; exact hiB⟩
       · rcases hB.fns.cert j hmem with h1 | ⟨ha, hb⟩
         · rcases hcertA j h1 with h2 | ⟨ha, hb⟩
           · exact .inl h2
           · exact .inr ⟨ha, by rw [hsz']; exact Nat.lt_of_lt_of_le hb hB.fns.size⟩
         · exact .inr ⟨Nat.le_trans (Nat.le_of_lt hszA) ha, by rw [hsz']; exact hb⟩,
     hm,
     fun g j hg => by
       rw [hu] at hg
       rcases hB.fns.ufresh g j hg with h1 | h1
       · exact hufreshA g j h1
       · exact .inr (Nat.le_trans (Nat.le_of_lt hszA) h1)⟩⟩

/-- Every registered Core function of a state starting a `GQ` has index below `s.fns.size`. -/
theorem GQ.user_lt {T : Nat → Bool} {O : List Nat} {s s' : St} {K : List CTy}
    (h : GQ T sf O s s' K) {g : String} {j : Nat} (hg : s.userFns.lookup g = some j) :
    j < s.fns.size := by
  have hu := h.un g j hg
  cases hx : s.fns[j]? with
  | none => rw [hx] at hu; cases hu
  | some _ => exact (Array.getElem?_eq_some_iff.1 hx).1

theorem Good.widen_open {p : Program} {K : List CTy} {O : List Nat} {s : St} {i : Nat}
    (hg : Good C sf p K O s) : Good C sf p K (i :: O) s :=
  fun g j hgi hO m hc => hg g j hgi (fun ho => hO (List.mem_cons_of_mem _ ho)) m hc

theorem Good.of_userFns {p : Program} {K : List CTy} {O : List Nat} {s s' : St}
    (hu : s'.userFns = s.userFns) (hg : Good C sf p K O s) : Good C sf p K O s' := by
  intro g j hgi hO m hc
  rw [hu] at hgi
  exact hg g j hgi hO m (fun g' j' h m' hm => hc g' j' (by rw [hu]; exact h) m' hm)

theorem Good.of_nonUser_frame {p : Program} {K : List CTy} {O : List Nat} {s sA sB s' : St}
    (hG : GQ Tot sf O s s' K) (hA : sA.userFns = s.userFns) (hsz : s.fns.size < sA.fns.size)
    (hB : KF sA sB) (hu : s'.userFns = sB.userFns)
    (hgoodB : Good C sf p K (s.fns.size :: O) sB) : Good C sf p K O s' := by
  intro g j hgi hO m hc
  have hne : j ≠ s.fns.size := by
    rw [hu] at hgi
    rcases hB.fns.ufresh g j hgi with h1 | h1
    · rw [hA] at h1
      exact Nat.ne_of_lt (hG.user_lt h1)
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hsz h1)
  have hO' : j ∉ s.fns.size :: O := by simp [hne, hO]
  exact hgoodB g j (by rw [← hu]; exact hgi) hO' m
    (fun g' j' h m' hm => hc g' j' (by rw [hu]; exact h) m' hm)

def tupleTys : RTy → Nat → List RTy
  | t, 0 => [t]
  | .pair a b, j + 1 => a :: tupleTys b j
  | t, _ => [t]

theorem tupleTys_tyok {K : List CTy} : ∀ (vs : List DV) (T : RTy) (j : Nat) (v : DV),
    TyOKs K T vs → vs[j]? = some v → TyOK K ((tupleTys T (vs.length - 1)).getD j .unit) v
  | [], _, _, _, _, h => by simp at h
  | [v0], T, j, v, hty, hv => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv; simpa [tupleTys, TyOKs] using hty
    | succ j' => simp at hv
  | v0 :: v1 :: vs, T, j, v, hty, hv => by
    obtain ⟨A, B, rfl, hA, hB⟩ := hty
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv; simpa [tupleTys] using hA
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hv
      have ih := tupleTys_tyok (v1 :: vs) B j' v hB hv
      simpa [tupleTys, List.length_cons] using ih

theorem bindTuple_forIn {cx : Ctx} {K : List CTy} {A : Env} {k : Nat} {v : TT} {ts : List RTy} :
    ∀ (names : List (Option String × CTy)) (j0 : Nat) (s s' : St),
    (forIn (names.zipIdx j0) PUnit.unit fun (x : (Option String × CTy) × Nat) (_ : PUnit) => do
      if let some nm := x.1.1 then bindVar nm ⟨proj k x.2 v.tm, ts.getD x.2 .unit⟩
      pure (ForInStep.yield PUnit.unit)) s = .ok (PUnit.unit, s') →
    Step s s' ∧ GS C Tot sf cx.prog s s' ∧ s'.eff = s.eff ∧ s'.fns = s.fns ∧ s'.userFns = s.userFns ∧
    (NC Tot s → cbelow s.fns.size v.tm = true → NC Tot s') ∧
    (∀ (ρ : VEnv) (vs vs0 : List DV),
      ev C A v.tm = .ok (tupV (encs K vs0)) →
      vs0.length = k →
      vs.length = names.length →
      (∀ i x, vs[i]? = some x → vs0[j0 + i]? = some x ∧ TyOK K (ts.getD (j0 + i) .unit) x) →
      EnvRel C K A ρ s.env →
      EnvRel C K A (CoreSem.bindTuple ρ names vs) s'.env) := by
  intro names
  induction names with
  | nil =>
    intro j0 s s' h
    simp only [List.zipIdx_nil, List.forIn_nil] at h
    obtain ⟨_, rfl⟩ := pure_ok h
    exact ⟨Step.refl _, GS.refl _, rfl, rfl, rfl, fun hn _ => hn,
      fun ρ vs _ _ _ _ _ hρ => by cases vs <;> exact hρ⟩
  | cons p rest ih =>
    intro j0 s s' h
    obtain ⟨nm, cty⟩ := p
    simp only [List.zipIdx_cons, List.forIn_cons] at h
    obtain ⟨step, s1, hstep, hrest⟩ := bind_ok h
    cases nm with
    | none =>
      obtain ⟨hstep_eq, hs1⟩ := pure_ok hstep; subst hstep_eq hs1
      obtain ⟨st, gs, heff, hfns, huf, hnc, hout⟩ := ih (j0 + 1) s1 s' hrest
      refine ⟨st, gs, heff, hfns, huf, hnc, fun ρ vs vs0 hev hlen0 hlen hvs hρ => ?_⟩
      cases vs with
      | nil => simp at hlen
      | cons w ws =>
        simp only [CoreSem.bindTuple]
        exact hout ρ ws vs0 hev hlen0 (by simpa using hlen)
          (fun i x hx => by
            have := hvs (i + 1) x (by simpa using hx)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) hρ
    | some x =>
      obtain ⟨_, s2, h1, h2⟩ := bind_ok hstep
      obtain ⟨hstep_eq, hs1⟩ := pure_ok h2; subst hstep_eq hs1
      have hs1 := bindVar_ok h1
      have st1 := bindVar_step h1
      obtain ⟨st2, gs2, heff2, hfns2, huf2, hnc2, hout2⟩ := ih (j0 + 1) s1 s' hrest
      refine ⟨st1.trans st2, GS.trans st1 st2 (bindVar_gs h1) gs2,
        by rw [heff2, hs1], by rw [hfns2, hs1], by rw [huf2, hs1],
        fun hn hv => hnc2 (bindVar_nc h1 hn (proj_cb _ _ _ _ hv)) (by rw [hs1]; exact hv),
        fun ρ vs vs0 hev hlen0 hlen hvs hρ => ?_⟩
      cases vs with
      | nil => simp at hlen
      | cons w ws =>
        simp only [CoreSem.bindTuple]
        obtain ⟨hw0, hwty⟩ := hvs 0 w rfl
        simp only [Nat.add_zero] at hw0 hwty
        have hjlt : j0 < vs0.length := (List.getElem?_eq_some_iff.1 hw0).1
        have hev_w : ev C A (proj k j0 v.tm) = .ok (enc K w) := by
          rw [← hlen0, ev_proj_encs hjlt hev]
          have hget : vs0[j0] = w := by rw [List.getElem?_eq_getElem hjlt] at hw0; exact Option.some.inj hw0
          rw [hget]
        have hρ1 : EnvRel C K A (CoreSem.setVar ρ x w) s1.env := by
          rw [hs1]; exact hρ.set ⟨hev_w, hwty⟩
        exact hout2 _ ws vs0 hev hlen0 (by simpa using hlen)
          (fun i y hy => by
            have := hvs (i + 1) y (by simpa using hy)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) hρ1

/-! ### `share` -/

theorem share_ok {n : Nat} [Unf C sf] {cx : Ctx} (hP : FragG cx.prog G)
    (hdec : ∀ f, cx.self = some f → f.decreases.isEmpty = true)
    {v : TT} {bind : TT → M Unit} {rest : List Stmt} {result : Expr}
    (ht : PT1 C Tot sf G n cx rest result) (hfr : fragTail G rest = true) (hfe : fragE G result = true)
    (hnfr : noForSs rest = true) (hnfe : noForE result = true)
    {s s' : St} {r : TT} (h : share (n + 1) cx v bind rest result s = .ok (r, s'))
    (fρ : VEnv → DV → VEnv) (P : DV → Prop := fun _ => True)
    (hbind : ∀ (t : TT) (s0 s1 : St) (u : Unit), bind t s0 = .ok (u, s1) →
      KF s0 s1 ∧ s1.eff = s0.eff ∧ s1.fns = s0.fns ∧ s1.userFns = s0.userFns ∧
      (NC Tot s0 → cbelow s0.fns.size t.tm = true → NC Tot s1) ∧
      GS C Tot sf cx.prog s0 s1 ∧
      ∀ K A ρ dv, P dv → EnvRel C K A ρ s0.env → Rel C K A dv t → EnvRel C K A (fρ ρ dv) s1.env) :
    Step s s' ∧ GS C Tot sf cx.prog s s' ∧ s'.eff = s.eff ∧
    (∃ i pre, r.tm = .call i (tupleTm (pre ++ [v.tm]))) ∧
    ∀ K A M ρ dv O, NC Tot s → GP C Tot sf cx.prog O s s' K M → EnvRel C K A ρ s.env →
      allOk C A s.eff.toList = true → Rel C K A dv v → P dv →
      ∀ m1 m2, m1 ≤ M → m2 ≤ M →
      Fin K (tailK m1 m2 cx.prog (fρ ρ dv) rest result) (ev C A (seqs s'.eff.toList r.tm)) := by
  simp only [share] at h
  obtain ⟨st, s0, h0, h1⟩ := bind_ok h
  obtain ⟨hst, hs0⟩ := get_ok h0; rw [hst, hs0] at h1
  cases hself : cx.self with
  | none => simp only [hself] at h1; exact absurd h1 throw_ne
  | some f =>
    have hfd : f.decreases.isEmpty = true := hdec f hself
    simp only [hself, hfd, Bool.not_true, Bool.false_eq_true, ite_false] at h1
    obtain ⟨ret, s1, hty, h2⟩ := bind_ok h1
    have q1 := tyOf_q' hty
    obtain ⟨_, s2, hpush, h3⟩ := bind_ok h2
    have hs2 := modify_ok hpush; rw [hs2] at h3
    obtain ⟨outer, s2', hget2, h4⟩ := bind_ok h3
    obtain ⟨hout, hs2'⟩ := get_ok hget2; rw [hout, hs2'] at h4
    obtain ⟨_, s3, hset3, h5⟩ := bind_ok h4
    have hs3 := set_ok hset3; rw [hs3] at h5
    obtain ⟨u, s4, hb, h6⟩ := bind_ok h5
    obtain ⟨r_in, inner, htail, h7⟩ := bind_ok h6
    obtain ⟨inner', s5, hget5, h8⟩ := bind_ok h7
    obtain ⟨hin', hs5⟩ := get_ok hget5; rw [hin', hs5] at h8
    obtain ⟨_, s6, hchk, h9⟩ := bind_ok h8
    have hs6 := checkSize_ok hchk; rw [hs6] at h9
    obtain ⟨_, s7, hset7, h10⟩ := bind_ok h9
    have hs7 := set_ok hset7; rw [hs7] at h10
    obtain ⟨hr, hs'⟩ := pure_ok h10
    rw [hr, hs']
    clear h h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hst hs0 hpush hs2 hget2 hout hs2' hset3 hs3 hget5 hin' hs5 hchk hs6 hset7 hs7 hr hs'
    let loc := visible s.env
    let parts : List TT := loc.map (·.2) ++ [v]
    let N := parts.length
    let arg := tupleTy (parts.map (·.ty))
    let nm := s!"{f.name}.k{s.fns.size}"
    let i := s.fns.size
    let env' : List (String × TT) := loc.zipIdx.map fun ((x, t), j) => (x, ⟨proj N j (.var 0), t.ty⟩)
    let sA0 : St := { s1 with fns := s1.fns.push (nm, { arg, ret, body := .trap ret }) }
    let sA : St := { sA0 with env := env', eff := #[] }
    have hi1 : s1.fns.size = i := congrArg Array.size q1.2.2.1.1
    have hparts_eq : (loc.map (·.2) ++ ([] : List (String × TT)).map (·.2) ++ [v]) = parts := by simp [parts]
    simp only [List.map_nil, List.append_nil] at hb htail ⊢
    obtain ⟨kfB0, heffB0, hfnsB0, huB0, hncB0, hgsB0, henvB0⟩ := hbind _ sA s4 u hb
    obtain ⟨stT, gsT, outT⟩ := ht hP hdec hfr hfe hnfr hnfe s4 inner r_in htail
    have kfA0 : KF s sA := by
      refine ⟨q1.step.dext, ⟨by simp [sA, sA0, hi1, i], fun j hj => ?_, fun g j hg => by
        simp [sA, sA0, q1.2.2.1.2.1, hg], ⟨[], by simp [sA, sA0, q1.2.2.1.2.2.1]⟩,
        fun g j hg => .inl (by simpa [sA, sA0, q1.2.2.1.2.1] using hg),
        fun j hj => .inl (by simpa [sA, sA0, q1.2.2.1.2.2.2.1] using hj),
        by simp [sA, sA0, q1.2.2.1.2.2.2.2],
        fun g j hg => .inl (by simpa [sA, sA0, q1.2.2.1.2.1] using hg)⟩⟩
      simp [sA, sA0, Array.getElem?_push, q1.2.2.1.1, hj, Nat.ne_of_lt hj]
    have kfA : KF s s4 := kfA0.trans kfB0
    have hszA : s.fns.size < s4.fns.size := by rw [hfnsB0]; simp [sA, sA0, hi1, i]
    have hAi : s4.fns[i]? = some (nm, { arg, ret, body := .trap ret }) := by
      rw [hfnsB0]; simp only [sA, sA0, ← hi1, Array.getElem?_push_size]
    have hBi : inner.fns[i]? = some (nm, { arg, ret, body := .trap ret }) := by
      rw [stT.fns.same i hszA, hAi]
    let sEnd : St := { inner with env := sA0.env, eff := sA0.eff, fns := inner.fns.set! i (nm, { arg, ret, body := seqs inner.eff.toList r_in.tm }) }
    have hkf : KF s sEnd :=
      kf_frame_close (X := (nm, { arg, ret, body := seqs inner.eff.toList r_in.tm }))
        kfA.dext hszA kfA.fns.same kfA.fns.users kfA.fns.helpers kfA.fns.uname
        kfA.fns.cert kfA.fns.ufresh stT.kf rfl rfl rfl rfl (.inl rfl)
        (by rw [stT.fns.memo, kfA.fns.memo]) (by rw [hBi]; rfl)
    have heff_eq : sA0.eff = s.eff := q1.2.1
    have hstep : Step s sEnd :=
      ⟨hkf.dext, ⟨[], by simp [sEnd, heff_eq]⟩, hkf.fns⟩
    have hgs : GS C Tot sf cx.prog s sEnd := by
      intro K O hq hdok hhok hgood
      have hqB : GQ Tot sf (i :: O) s4 inner K :=
        hq.frame (X := (nm, { arg, ret, body := seqs inner.eff.toList r_in.tm }))
          kfA hszA stT.kf rfl rfl rfl rfl (.inl rfl) (by rw [hBi]; rfl)
      have hg4 : Good C sf cx.prog K (i :: O) s4 :=
        Good.of_userFns (by rw [huB0]; exact q1.2.2.1.2.1) hgood.widen_open
      have hgB : Good C sf cx.prog K (i :: O) inner := gsT K (i :: O) hqB hdok hhok hg4
      exact Good.of_nonUser_frame hq (by rw [huB0]; exact q1.2.2.1.2.1) hszA stT.kf rfl hgB
    refine ⟨hstep, hgs, heff_eq, ⟨i, (loc.map (·.2)).map (·.tm), by simp [i, loc, parts, List.map_append, List.map_map]⟩,
      fun K A M ρ dv O hN hG hρ hok hdv hPdv m1 m2 hm1 hm2 => ?_⟩
    have hqB : GQ Tot sf (i :: O) s4 inner K :=
      hG.q.frame (X := (nm, { arg, ret, body := seqs inner.eff.toList r_in.tm }))
        kfA hszA stT.kf rfl rfl rfl rfl (.inl rfl) (by rw [hBi]; rfl)
    have hcB : CallOK C sf cx.prog K M inner := hG.call
    have hGB : GP C Tot sf cx.prog (i :: O) s4 inner K M := ⟨hqB, hcB, hG.dok, hG.hok⟩
    have hnotO : i ∉ O := fun ho => Nat.lt_irrefl i (hG.q.open_lt i ho)
    have hiB : i < inner.fns.size := Nat.lt_of_lt_of_le hszA stT.fns.size
    have hsf_i : sf.fns[i]? = some (nm, { arg, ret, body := seqs inner.eff.toList r_in.tm }) := by
      rw [hG.q.ext.same i (by simp [hiB]) hnotO]
      change (inner.fns.set! i (nm, { arg, ret, body := seqs inner.eff.toList r_in.tm }))[i]? = _
      simp [Array.getElem?_setIfInBounds, hiB]
    have hloc_rel := joinEnv_envRel (C := C) hρ (extra := [v]) (dex := [dv]) ⟨hdv, trivial⟩
    have hp_ok : ev C A (tupleTm (parts.map (·.tm))) =
        .ok (tupV (encs K (valsOf ρ loc ++ [dv]))) := tupleTm_ok hloc_rel.1
    let A' : Env := fun _ => tupV (encs K (valsOf ρ loc ++ [dv]))
    have hdv' : Rel C K A' dv ⟨proj N (N - 1) (.var 0), v.ty⟩ := by
      have hlen : loc.length < parts.length := by simp [parts]
      have hj := joinEnv_rel hloc_rel.1 loc.length hlen
      have hN : N - 1 = loc.length := by simp [N, parts]
      have hplen : parts.length = loc.length + 1 := by simp [parts]
      have e1 : (valsOf ρ loc ++ [dv])[loc.length]'(by rw [Forall2.length hloc_rel.1]; exact hlen) = dv := by
        simp [valsOf]
      have e2 : parts[loc.length]'hlen = v := by simp [parts]
      rw [e1, e2] at hj
      simpa [A', N, hN, hplen] using hj
    have henv4 : EnvRel C K A' (fρ ρ dv) s4.env :=
      henvB0 K A' ρ dv hPdv hloc_rel.2 hdv'
    have hncA : NC Tot sA := by
      refine ⟨fun p hp => ?_, by simp [sA], by simp [sA], fun e he => ?_⟩
      · simp only [sA, env', List.mem_map] at hp
        obtain ⟨_, -, rfl⟩ := hp
        exact proj_cb _ _ _ _ rfl
      · simp only [sA, sA0, q1.2.2.1.2.2.1] at he
        exact Nat.lt_trans (hN.2.2.2 e he) (by simp [sA, sA0, hi1, i])
    have hnc4 : NC Tot s4 := hncB0 hncA (proj_cb _ _ _ _ rfl)
    have hout := outT K A' M (fρ ρ dv) (i :: O) hnc4 hGB henv4 (by rw [heffB0]; rfl) m1 m2 hm1 hm2
    rw [ev_seqs, heff_eq, ite_eq_left hok]
    have hcall : ev C A (.call i (tupleTm (parts.map (·.tm)))) =
        ev C A' (seqs inner.eff.toList r_in.tm) := by
      simp only [ev, denWith] at hp_ok ⊢
      rw [hp_ok]; simp only [Res.bind]; rw [Unf.unf (C := C) (sf := sf), hsf_i]
    change Fin K _ (ev C A (.call i (tupleTm (parts.map (·.tm)))))
    rw [hcall]
    exact hout

/-! ### `tailStmts` -/

theorem tailK_nil (m1 m2 : Nat) (p : Program) (ρ : VEnv) (r : Expr) (hr : exprCtl r = false) (hnf : noForE r = true) :
    tailK (m1 + 2) (m2 + 1) p ρ [] r = (do let (v, _) ← CoreSem.eval m2 p ρ r; pure v) := by
  simp only [tailK, CoreSem.execsK, Clever.Kernel.CoreSem.ok_bind, (evalK_lift p m2).1 ρ r hr hnf, liftV]
  cases CoreSem.eval m2 p ρ r with
  | err => rfl
  | trap => rfl
  | ok res => obtain ⟨v, ρ1⟩ := res; rfl

theorem tailK_ret (m1 m2 : Nat) (p : Program) (ρ : VEnv) (pos : Pos) (v r : Expr)
    (hv : exprCtl v = false) (hnf : noForE v = true) :
    tailK (m1 + 3) m2 p ρ [.ret pos v] r = (do let (dv, _) ← CoreSem.eval m1 p ρ v; pure dv) := by
  simp only [tailK, execsK_cons]
  show (do let o ← (do let o ← CoreSem.evalK (m1 + 1) p ρ v
                       match o with
                       | Out.val dv ρ1 => pure (Out.ret dv ρ1)
                       | o => pure o)
           match o with
           | Out.val _ ρ1 => CoreSem.execsK (m1 + 2) p ρ1 []
           | o => pure o) >>= _ = _
  rw [(evalK_lift p m1).1 ρ v hv hnf]
  cases CoreSem.eval m1 p ρ v with
  | err => rfl
  | trap => rfl
  | ok res => obtain ⟨dv, ρ1⟩ := res; rfl

theorem tailK_cons (m1 m2 : Nat) (p : Program) (ρ : VEnv) (s : Stmt) (rest : List Stmt) (r : Expr)
    (hs : stmtCtl s = false) (hnf : noForS s = true) :
    tailK (m1 + 2) m2 p ρ (s :: rest) r = (do let ρ1 ← CoreSem.exec m1 p ρ s; tailK (m1 + 1) m2 p ρ1 rest r) := by
  simp only [tailK, execsK_cons, (evalK_lift p m1).2.1 ρ s hs hnf, liftS]
  cases CoreSem.exec m1 p ρ s <;> rfl

theorem fin_of_outE {K : List CTy} {A : Env} {r : R (DV × VEnv)} {s : St} {v : TT}
    (ho : OutE C Tot K A r s v) :
    Fin K (do let (dv, _) ← r; pure dv) (ev C A (seqs s.eff.toList v.tm)) := by
  cases r with
  | err => trivial
  | trap =>
    rw [ev_seqs]
    rcases ho with ho | ⟨ho, -⟩
    · rw [ho]; rfl
    · split <;> first | exact ho | rfl
  | ok res =>
    obtain ⟨dv, ρ1⟩ := res
    obtain ⟨hok, hrel, -⟩ := ho
    rw [ev_seqs, ite_eq_left hok]
    exact hrel.1

theorem pt_tailStmts {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx}
    {ss : List Stmt} {r : Expr} : PT1 C Tot sf G (n + 1) cx ss r := by
  intro hP hdec hfs hfe hnfs hnfr s s' v h
  simp only [tailStmts] at h
  cases ss with
  | nil =>
    obtain ⟨st, -, gs, out⟩ := (ih n (Nat.le_refl _)).e cx r hfe hP s s' v h
    refine ⟨st, gs, fun K A M ρ O hN hG hρ hok m1 m2 hm1 hm2 => ?_⟩
    cases m1 with
    | zero => simp [Fin, tailK, CoreSem.execsK]
    | succ m1 =>
      cases m1 with
      | zero => simp [Fin, tailK, CoreSem.execsK]
      | succ m1 =>
        cases m2 with
        | zero => simp [Fin, tailK, CoreSem.execsK, CoreSem.evalK]
        | succ m2 =>
          rw [tailK_nil m1 m2 cx.prog ρ r (frag_ctl G r hfe) hnfr]
          exact fin_of_outE (out K A m2 ρ O hN (hG.mono (by omega)) hρ hok)
  | cons st rest =>
    simp only [noForSs, Bool.and_eq_true] at hnfs
    obtain ⟨hnfst, hnfrest⟩ := hnfs
    -- distinguish `[.ret pos rv]` from a general `st :: rest`
    by_cases hret : ∃ pos rv, st = .ret pos rv ∧ rest = []
    · obtain ⟨pos, rv, rfl, rfl⟩ := hret
      simp only [fragTail] at hfs
      simp only [noForS] at hnfst
      obtain ⟨st1, -, gs1, out1⟩ := (ih n (Nat.le_refl _)).e cx rv hfs hP s s' v h
      refine ⟨st1, gs1, fun K A M ρ O hN hG hρ hok m1 m2 hm1 hm2 => ?_⟩
      match m1 with
      | 0 | 1 | 2 => simp [Fin, tailK, CoreSem.execsK, CoreSem.execK, CoreSem.evalK]
      | m1 + 3 =>
        rw [tailK_ret m1 m2 cx.prog ρ pos rv r (frag_ctl G rv hfs) hnfst]
        exact fin_of_outE (out1 K A m1 ρ O hN (hG.mono (by omega)) hρ hok)
    · -- not `[.ret _ _]`: so `fragS G st = true` and `fragTail G rest = true`
      have hfg : fragS G st = true ∧ fragTail G rest = true := by
        cases st <;> cases rest <;> simp_all [fragTail]
      obtain ⟨hfst, hfrest⟩ := hfg
      -- helper for the `next` continuation
      have next_ok : ∀ (s0 s1 : St) (u : TT),
          (do let large := (← (get : M St)).env.any fun (_, t) => sizeUpTo shareSize t.tm > shareSize
              if large && !(rest.isEmpty && isTrivialResult r) then
                share n cx ⟨.lit .unit, .unit⟩ (fun _ => pure ()) rest r
              else tailStmts n cx rest r) s0 = .ok (u, s1) →
          Step s0 s1 ∧ GS C Tot sf cx.prog s0 s1 ∧
          ∀ K A M ρ O, NC Tot s0 → GP C Tot sf cx.prog O s0 s1 K M → EnvRel C K A ρ s0.env →
            allOk C A s0.eff.toList = true → ∀ m1 m2, m1 ≤ M → m2 ≤ M →
            Fin K (tailK m1 m2 cx.prog ρ rest r) (ev C A (seqs s1.eff.toList u.tm)) := by
        intro s0 s1 u hn
        obtain ⟨lg, s0', hg0, hn'⟩ := bind_ok hn
        obtain ⟨hlg, hs0'⟩ := get_ok hg0; rw [hlg, hs0'] at hn'
        dsimp only at hn'
        split at hn'
        · cases n with
          | zero => simp only [share] at hn'; exact absurd hn' tooDeep_ne
          | succ n' =>
            obtain ⟨stN, gsN, -, -, outN⟩ := share_ok hP hdec ((ih n' (by omega)).t cx rest r)
              hfrest hfe hnfrest hnfr hn' (fun ρ _ => ρ) (fun _ => True)
              (fun _ s0 s1 _ h => by
                obtain ⟨-, rfl⟩ := pure_ok h
                exact ⟨KF.refl _, rfl, rfl, rfl, fun hn _ => hn, GS.refl _, fun _ _ _ _ _ hρ _ => hρ⟩)
            exact ⟨stN, gsN, fun K A M ρ O hN hG hρ hok m1 m2 hm1 hm2 =>
              outN K A M ρ .unit O hN hG hρ hok ⟨rfl, trivial⟩ trivial m1 m2 hm1 hm2⟩
        · exact (ih n (Nat.le_refl _)).t cx rest r hP hdec hfrest hfe hnfrest hnfr s0 s1 u hn'
      -- helper for a bound statement (`let` or `assign .var`)
      have bound_ok : ∀ (x : String) (init : Expr), fragE G init = true →
          (∀ m ρ, CoreSem.exec (m + 1) cx.prog ρ st =
            (do let (dv, ρ1) ← CoreSem.eval m cx.prog ρ init; pure (CoreSem.setVar ρ1 x dv))) →
          (do let iv ← expr n cx init
              if !(hasCall iv.tm || sizeUpTo shareSize iv.tm > shareSize) || (rest.isEmpty && isTrivialResult r) then
                record iv.tm; bindVar x iv
                let large := (← (get : M St)).env.any fun (_, t) => sizeUpTo shareSize t.tm > shareSize
                if large && !(rest.isEmpty && isTrivialResult r) then
                  share n cx ⟨.lit .unit, .unit⟩ (fun _ => pure ()) rest r
                else tailStmts n cx rest r
              else share n cx iv (fun v => bindVar x v) rest r) s = .ok (v, s') →
          Step s s' ∧ GS C Tot sf cx.prog s s' ∧
          ∀ K A M ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K M → EnvRel C K A ρ s.env →
            allOk C A s.eff.toList = true → ∀ m1 m2, m1 ≤ M → m2 ≤ M →
            Fin K (tailK m1 m2 cx.prog ρ (st :: rest) r) (ev C A (seqs s'.eff.toList v.tm)) := by
        intro x init hfi hex hb
        obtain ⟨iv, s1, he1, hb2⟩ := bind_ok hb
        obtain ⟨st1, nc1, gs1, out1⟩ := (ih n (Nat.le_refl _)).e cx init hfi hP s s1 iv he1
        split at hb2
        · -- direct: record, bindVar, next
          obtain ⟨_, s2, hrec, hb3⟩ := bind_ok hb2
          obtain ⟨_, s3, hbv, hb4⟩ := bind_ok hb3
          have st2 := record_step hrec
          have st3 := bindVar_step hbv
          obtain ⟨st4, gs4, out4⟩ := next_ok s3 s' v hb4
          have st24 := st2.trans (st3.trans st4)
          refine ⟨st1.trans st24,
            GS.trans st1 st24 gs1 (GS.trans st2 (st3.trans st4) (record_gs hrec)
              (GS.trans st3 st4 (bindVar_gs hbv) gs4)),
            fun K A M ρ O hN hG hρ hok m1 m2 hm1 hm2 => ?_⟩
          match m1 with
          | 0 | 1 => simp [Fin, tailK, CoreSem.execsK, CoreSem.execK]
          | 2 =>
            rw [tailK_cons 0 m2 cx.prog ρ st rest r (fragS_ctl G st hfst) hnfst]
            simp [Fin, CoreSem.exec]
          | m1 + 3 =>
            rw [tailK_cons (m1 + 1) m2 cx.prog ρ st rest r (fragS_ctl G st hfst) hnfst, hex]
            have hT1 := TP.of_step st24 hG.q.tp
            obtain ⟨n1, hiv⟩ := nc1 hT1 hN
            have hnc3 : NC Tot s3 := bindVar_nc hbv (record_nc hrec hT1 n1 hiv)
              (by rw [(record_fns hrec).1]; exact hiv)
            have o1 := out1 K A m1 ρ O hN ((hG.l st24).mono (by omega)) hρ hok
            have ob := out_bind o1 hrec hbv hT1 hiv
            cases he : CoreSem.eval m1 cx.prog ρ init with
            | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
            | trap =>
              rw [he] at ob
              simp only [Clever.Kernel.CoreSem.trap_bind, ev_seqs, allOk_false_step st4 ob]
              rfl
            | ok res =>
              obtain ⟨dv, ρ1⟩ := res
              rw [he] at ob
              obtain ⟨hok3, henv3⟩ := ob
              simp only [Clever.Kernel.CoreSem.ok_bind]
              exact out4 K A M (CoreSem.setVar ρ1 x dv) O hnc3 (hG.r (st1.trans (st2.trans st3)))
                henv3 hok3 (m1 + 2) m2 (by omega) hm2
        · -- shared: `share n cx iv (bindVar x) rest r`
          cases n with
          | zero => simp only [share] at hb2; exact absurd hb2 tooDeep_ne
          | succ n' =>
            obtain ⟨stS, gsS, heffS, ⟨ish, pre, hrtm⟩, outS⟩ :=
              share_ok hP hdec ((ih n' (by omega)).t cx rest r) hfrest hfe hnfrest hnfr hb2
                (fun ρ dv => CoreSem.setVar ρ x dv) (fun _ => True)
                (fun t s0 s1 _ hb => by
                  have hs1 := bindVar_ok hb
                  exact ⟨(bindVar_step hb).kf, by rw [hs1], by rw [hs1], by rw [hs1],
                    fun hn hc => bindVar_nc hb hn hc, bindVar_gs hb,
                    fun K A ρ dv _ hρ hdv => by rw [hs1]; exact hρ.set hdv⟩)
            refine ⟨st1.trans stS, GS.trans st1 stS gs1 gsS,
              fun K A M ρ O hN hG hρ hok m1 m2 hm1 hm2 => ?_⟩
            match m1 with
            | 0 | 1 => simp [Fin, tailK, CoreSem.execsK, CoreSem.execK]
            | 2 =>
              rw [tailK_cons 0 m2 cx.prog ρ st rest r (fragS_ctl G st hfst) hnfst]
              simp [Fin, CoreSem.exec]
            | m1 + 3 =>
              rw [tailK_cons (m1 + 1) m2 cx.prog ρ st rest r (fragS_ctl G st hfst) hnfst, hex]
              have hT1 := TP.of_step stS hG.q.tp
              obtain ⟨n1, -⟩ := nc1 hT1 hN
              have o1 := out1 K A m1 ρ O hN ((hG.l stS).mono (by omega)) hρ hok
              cases he : CoreSem.eval m1 cx.prog ρ init with
              | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
              | trap =>
                rw [he] at o1
                simp only [Clever.Kernel.CoreSem.trap_bind, ev_seqs, heffS]
                rcases o1 with o1 | ⟨o1, -⟩
                · rw [o1]; rfl
                · split
                  · rw [hrtm]; exact ev_call_trap (ev_tupleTm_trap _ ⟨iv.tm, by simp, o1⟩)
                  · rfl
              | ok res =>
                obtain ⟨dv, ρ1⟩ := res
                rw [he] at o1
                obtain ⟨hok1, hrel1, henv1⟩ := o1
                simp only [Clever.Kernel.CoreSem.ok_bind]
                exact outS K A M ρ1 dv O n1 (hG.r st1) henv1 hok1 hrel1 trivial (m1 + 2) m2 (by omega) hm2
      -- helper for any other fragment statement (`stmt n cx st; next`)
      have stmt_ok : (do
          stmt n cx st
          let large := (← (get : M St)).env.any fun (_, t) => sizeUpTo shareSize t.tm > shareSize
          if large && !(rest.isEmpty && isTrivialResult r) then
            share n cx ⟨.lit .unit, .unit⟩ (fun _ => pure ()) rest r
          else tailStmts n cx rest r) s = .ok (v, s') →
          Step s s' ∧ GS C Tot sf cx.prog s s' ∧
          ∀ K A M ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K M → EnvRel C K A ρ s.env →
            allOk C A s.eff.toList = true → ∀ m1 m2, m1 ≤ M → m2 ≤ M →
            Fin K (tailK m1 m2 cx.prog ρ (st :: rest) r) (ev C A (seqs s'.eff.toList v.tm)) := by
        intro hs0
        obtain ⟨u1, s1, hst1, hn2⟩ := bind_ok hs0
        cases u1
        obtain ⟨st1, nc1, gs1, out1⟩ := (ih n (Nat.le_refl _)).s cx st hfst hP s s1 () hst1
        obtain ⟨st2, gs2, out2⟩ := next_ok s1 s' v hn2
        refine ⟨st1.trans st2, GS.trans st1 st2 gs1 gs2,
          fun K A M ρ O hN hG hρ hok m1 m2 hm1 hm2 => ?_⟩
        match m1 with
        | 0 | 1 => simp [Fin, tailK, CoreSem.execsK, CoreSem.execK]
        | m1 + 2 =>
          rw [tailK_cons m1 m2 cx.prog ρ st rest r (fragS_ctl G _ hfst) hnfst]
          have hT1 := TP.of_step st2 hG.q.tp
          have o1 := out1 K A m1 ρ O hN ((hG.l st2).mono (by omega)) hρ hok
          cases he : CoreSem.exec m1 cx.prog ρ st with
          | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
          | trap =>
            rw [he] at o1
            simp only [Clever.Kernel.CoreSem.trap_bind, ev_seqs, allOk_false_step st2 o1]
            rfl
          | ok ρ1 =>
            rw [he] at o1
            obtain ⟨hok1, henv1⟩ := o1
            simp only [Clever.Kernel.CoreSem.ok_bind]
            exact out2 K A M ρ1 O (nc1 hT1 hN) (hG.r st1) henv1 hok1 (m1 + 1) m2 (by omega) hm2
      cases st with
      | «let» pos x t mu init =>
        simp only [fragS] at hfst
        exact bound_ok x init hfst (fun _ _ => rfl) h
      | assign pos pl e =>
        cases pl with
        | var t x mode =>
          simp only [fragS] at hfst
          exact bound_ok x e hfst (fun _ _ => rfl) h
        | _ => exact stmt_ok h
      | expr pos e => exact stmt_ok h
      | letTuple pos names init =>
        simp only [fragS] at hfst
        let bindT : TT → M Unit := fun vt => do
          let ts := tailStmts.tys vt.ty (names.length - 1)
          for ((nm, _), j) in names.zipIdx do
            if let some x := nm then bindVar x ⟨proj names.length j vt.tm, ts.getD j .unit⟩
        have hbindT : ∀ (t : TT) (s0 s1 : St) (u : Unit), bindT t s0 = .ok (u, s1) →
            KF s0 s1 ∧ s1.eff = s0.eff ∧ s1.fns = s0.fns ∧ s1.userFns = s0.userFns ∧
            (NC Tot s0 → cbelow s0.fns.size t.tm = true → NC Tot s1) ∧
            GS C Tot sf cx.prog s0 s1 ∧
            ∀ K A ρ dv, (∃ vs, dv = .tup vs ∧ vs.length = names.length) →
              EnvRel C K A ρ s0.env → Rel C K A dv t →
              EnvRel C K A (match dv with | .tup vs => CoreSem.bindTuple ρ names vs | _ => ρ) s1.env := by
          intro t s0 s1 u hb
          cases u
          obtain ⟨u4, sa, h4a, h4b⟩ := bind_ok hb
          cases u4
          obtain ⟨_, hsa⟩ := pure_ok h4b; subst sa
          have hts_eq : tailStmts.tys t.ty (names.length - 1) = tupleTys t.ty (names.length - 1) := by
            generalize names.length - 1 = k; generalize t.ty = T
            induction k generalizing T with
            | zero => simp [tailStmts.tys, tupleTys]
            | succ k ihk => cases T <;> simp [tailStmts.tys, tupleTys, ihk]
          have h4' : (forIn (names.zipIdx 0) PUnit.unit fun (x : (Option String × CTy) × Nat) (_ : PUnit) => do
              if let some nm := x.1.1 then bindVar nm ⟨proj names.length x.2 t.tm, (tupleTys t.ty (names.length - 1)).getD x.2 .unit⟩
              pure (ForInStep.yield PUnit.unit)) s0 = .ok (PUnit.unit, s1) := by
            rw [← hts_eq]
            have hfun : (fun (x : (Option String × CTy) × Nat) (_ : PUnit) => do
                if let some nm := x.1.1 then bindVar nm ⟨proj names.length x.2 t.tm, (tailStmts.tys t.ty (names.length - 1)).getD x.2 .unit⟩
                pure (ForInStep.yield PUnit.unit)) =
                (fun (x : (Option String × CTy) × Nat) (_ : PUnit) =>
                  match x with
                  | ((nm, _), j) => do
                    if let some x_1 := nm then
                      bindVar x_1 ⟨proj names.length j t.tm, (tailStmts.tys t.ty (names.length - 1)).getD j .unit⟩
                    pure (ForInStep.yield PUnit.unit)) := by
              funext ⟨⟨nm, _⟩, j⟩ _; cases nm <;> rfl
            rw [hfun]; exact h4a
          obtain ⟨stB, gsB, heffB, hfnsB, hufB, hncB, -⟩ :=
            bindTuple_forIn (C := C) (Tot := Tot) (sf := sf) (cx := cx) (K := []) (A := fun _ => .unit)
              (k := names.length) (v := t) (ts := tupleTys t.ty (names.length - 1)) names 0 s0 s1 h4'
          refine ⟨stB.kf, heffB, hfnsB, hufB, hncB, gsB, fun K A ρ dv ⟨vs, hdv_eq, hlen⟩ hρ hrel => ?_⟩
          subst hdv_eq
          exact (bindTuple_forIn (C := C) (Tot := Tot) (sf := sf) (cx := cx) (K := K) (A := A)
            (k := names.length) (v := t) (ts := tupleTys t.ty (names.length - 1)) names 0 s0 s1 h4').2.2.2.2.2.2
            ρ vs vs hrel.1 hlen hlen (fun i y hy => ⟨by simpa using hy, by
              have := tupleTys_tyok vs t.ty i y hrel.2 hy; simpa [hlen] using this⟩) hρ
        obtain ⟨iv, s1, he1, hb2⟩ := bind_ok h
        obtain ⟨st1, nc1, gs1, out1⟩ := (ih n (Nat.le_refl _)).e cx init hfst hP s s1 iv he1
        split at hb2
        · obtain ⟨_, s2, hrec, hb3⟩ := bind_ok hb2
          obtain ⟨u3, s3, hbv, hb4⟩ := bind_ok hb3
          have st2 := record_step hrec
          obtain ⟨kf3, heff3, hfns3, _, hnc3, gs3, hout3⟩ := hbindT iv s2 s3 u3 hbv
          have st3 : Step s2 s3 := ⟨kf3.dext, ⟨[], by simp [heff3]⟩, kf3.fns⟩
          obtain ⟨st4, gs4, out4⟩ := next_ok s3 s' v hb4
          have st24 := st2.trans (st3.trans st4)
          refine ⟨st1.trans st24,
            GS.trans st1 st24 gs1 (GS.trans st2 (st3.trans st4) (record_gs hrec)
              (GS.trans st3 st4 gs3 gs4)),
            fun K A M ρ O hN hG hρ hok m1 m2 hm1 hm2 => ?_⟩
          match m1 with
          | 0 | 1 => simp [Fin, tailK, CoreSem.execsK, CoreSem.execK]
          | 2 =>
            rw [tailK_cons 0 m2 cx.prog ρ (.letTuple pos names init) rest r (fragS_ctl G _ hfst) hnfst]
            simp [Fin, CoreSem.exec]
          | m1 + 3 =>
            rw [tailK_cons (m1 + 1) m2 cx.prog ρ (.letTuple pos names init) rest r (fragS_ctl G _ hfst) hnfst]
            simp only [CoreSem.exec]
            have hT1 := TP.of_step st24 hG.q.tp
            obtain ⟨n1, hiv⟩ := nc1 hT1 hN
            have hnc3' : NC Tot s3 := hnc3 (record_nc hrec hT1 n1 hiv) (by rw [(record_fns hrec).1]; exact hiv)
            have o1 := out1 K A m1 ρ O hN ((hG.l st24).mono (by omega)) hρ hok
            cases he : CoreSem.eval m1 cx.prog ρ init with
            | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
            | trap =>
              rw [he] at o1
              simp only [Clever.Kernel.CoreSem.trap_bind, ev_seqs]
              have hok2 : allOk C A s2.eff.toList = false := by
                rw [allOk_record hrec hT1 hiv]
                rcases o1 with o1 | ⟨ht, hm⟩
                · rw [o1]; rfl
                · rw [hm, okR_ev.2 ht]; simp
              rw [allOk_false_step (st3.trans st4) hok2]; rfl
            | ok res =>
              obtain ⟨dv, ρ1⟩ := res
              rw [he] at o1
              obtain ⟨hok1, hrel1, henv1⟩ := o1
              simp only [Clever.Kernel.CoreSem.ok_bind]
              cases dv with
              | tup vs =>
                by_cases hlen : vs.length = names.length
                · simp only [hlen, ite_true, pure, Clever.Kernel.CoreSem.ok_bind]
                  have hok3 : allOk C A s3.eff.toList = true := by
                    rw [heff3, allOk_record hrec hT1 hiv, hok1, okR_ok hrel1.1]; rfl
                  have henv3 : EnvRel C K A (CoreSem.bindTuple ρ1 names vs) s3.env :=
                    hout3 K A ρ1 (.tup vs) ⟨vs, rfl, hlen⟩ (by rw [(record_fns hrec).2.2.2.1]; exact henv1) hrel1
                  exact out4 K A M (CoreSem.bindTuple ρ1 names vs) O hnc3' (hG.r (st1.trans (st2.trans st3)))
                    henv3 hok3 (m1 + 2) m2 (by omega) hm2
                · simp [hlen, Fin]
              | _ => simp [Fin]
        · cases n with
          | zero => simp only [share] at hb2; exact absurd hb2 tooDeep_ne
          | succ n' =>
            obtain ⟨stS, gsS, heffS, ⟨ish, pre, hrtm⟩, outS⟩ :=
              share_ok hP hdec ((ih n' (by omega)).t cx rest r) hfrest hfe hnfrest hnfr hb2
                (fun ρ dv => match dv with | .tup vs => CoreSem.bindTuple ρ names vs | _ => ρ)
                (fun dv => ∃ vs, dv = .tup vs ∧ vs.length = names.length)
                hbindT
            refine ⟨st1.trans stS, GS.trans st1 stS gs1 gsS,
              fun K A M ρ O hN hG hρ hok m1 m2 hm1 hm2 => ?_⟩
            match m1 with
            | 0 | 1 => simp [Fin, tailK, CoreSem.execsK, CoreSem.execK]
            | 2 =>
              rw [tailK_cons 0 m2 cx.prog ρ (.letTuple pos names init) rest r (fragS_ctl G _ hfst) hnfst]
              simp [Fin, CoreSem.exec]
            | m1 + 3 =>
              rw [tailK_cons (m1 + 1) m2 cx.prog ρ (.letTuple pos names init) rest r (fragS_ctl G _ hfst) hnfst]
              simp only [CoreSem.exec]
              have hT1 := TP.of_step stS hG.q.tp
              obtain ⟨n1, -⟩ := nc1 hT1 hN
              have o1 := out1 K A m1 ρ O hN ((hG.l stS).mono (by omega)) hρ hok
              cases he : CoreSem.eval m1 cx.prog ρ init with
              | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
              | trap =>
                rw [he] at o1
                simp only [Clever.Kernel.CoreSem.trap_bind, ev_seqs, heffS]
                rcases o1 with o1 | ⟨o1, -⟩
                · rw [o1]; rfl
                · split
                  · rw [hrtm]; exact ev_call_trap (ev_tupleTm_trap _ ⟨iv.tm, by simp, o1⟩)
                  · rfl
              | ok res =>
                obtain ⟨dv, ρ1⟩ := res
                rw [he] at o1
                obtain ⟨hok1, hrel1, henv1⟩ := o1
                simp only [Clever.Kernel.CoreSem.ok_bind]
                cases dv with
                | tup vs =>
                  by_cases hlen : vs.length = names.length
                  · simp only [hlen, ite_true, pure, Clever.Kernel.CoreSem.ok_bind]
                    exact outS K A M ρ1 (.tup vs) O n1 (hG.r st1) henv1 hok1 hrel1 ⟨vs, rfl, hlen⟩
                      (m1 + 2) m2 (by omega) hm2
                  · simp [hlen, Fin]
                | _ => simp [Fin]
      | forRange _ _ _ _ _ _ => simp [noForS] at hnfst
      | ret _ _ | forChunks _ _ _ _ _ | «while» _ _ _ _ | brk _ =>
        simp [fragS] at hfst

/-! ### `requires`, `fnBody`, `fnIndex`, and calls -/

/-- The `requires` loop of `fnIndex` against `CoreSem.checkReqs`. -/
theorem requires_ok {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) :
    ∀ (reqs : List Requires), reqs.all (fun r => fragE G r.clause) = true →
    ∀ (s s' : St) (u : PUnit),
    (forIn reqs PUnit.unit (fun r _ => do
      let c ← expr n cx r.clause
      pushEff (.assert .bool (← asBool c) .tt)
      pure (ForInStep.yield PUnit.unit)) : M PUnit) s = .ok (u, s') →
    Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s') ∧ GS C Tot sf cx.prog s s' ∧
    ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
      allOk C A s.eff.toList = true → OutS C K A (CoreSem.checkReqs m cx.prog ρ reqs) s' := by
  intro reqs
  induction reqs with
  | nil =>
    intro _ s s' u h
    simp only [List.forIn_nil] at h
    obtain ⟨-, rfl⟩ := pure_ok h
    refine ⟨Step.refl _, fun _ hn => hn, GS.refl _, fun K A m ρ O _ _ hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m => exact ⟨hok, hρ⟩
  | cons r rs ihr =>
    intro hf s s' u h
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp only [List.forIn_cons] at h
    obtain ⟨st, s2, h1, h2⟩ := bind_ok h
    obtain ⟨c, s1, hc, h1b⟩ := bind_ok h1
    obtain ⟨ct, s1', hab, h1c⟩ := bind_ok h1b
    obtain ⟨hs1', hcty, hct⟩ := asBool_ok hab
    rw [hs1', hct] at h1c
    obtain ⟨_, s2', hpe, h1d⟩ := bind_ok h1c
    have hs2' := pushEff_ok hpe
    obtain ⟨hst, hs2⟩ := pure_ok h1d
    rw [hst, hs2] at h2
    obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx r.clause hf.1 hP s s1 c hc
    have stp : Step s1 s2' := by
      rw [hs2']; exact ⟨DExt.refl _, ⟨[.assert .bool c.tm .tt], by simp [Array.toList_push]⟩,
        FP.of_eq rfl rfl⟩
    have gsp : GS C Tot sf cx.prog s1 s2' := by rw [hs2']; exact GS.of_eq rfl
    obtain ⟨st2, nc2, gs2, out2⟩ := ihr hf.2 s2' s' u h2
    refine ⟨st1.trans (stp.trans st2), fun hT hn => ?_,
      GS.trans st1 (stp.trans st2) gs1 (GS.trans stp st2 gsp gs2),
      fun K A m ρ O hN hG hρ hok => ?_⟩
    · have t1 := TP.of_step (stp.trans st2) hT
      obtain ⟨n1, hc1⟩ := nc1 t1 hn
      apply nc2 hT
      rw [hs2']
      refine ⟨n1.1, fun x hx => ?_, fun x hx => ?_, n1.2.2.2⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact n1.2.1 x hx
        · simp [cbelow, Tm.assert, Tm.tt, hc1]
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact n1.2.2.1 x hx
        · exact mayFail0_assert _ _ _
    · cases m with
      | zero => trivial
      | succ m =>
        simp only [CoreSem.checkReqs]
        have t1 := TP.of_step (stp.trans st2) hG.q.tp
        obtain ⟨n1, hc1⟩ := nc1 t1 hN
        have n2' : NC Tot s2' := by
          rw [hs2']
          refine ⟨n1.1, fun x hx => ?_, fun x hx => ?_, n1.2.2.2⟩
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact n1.2.1 x hx
            · simp [cbelow, Tm.assert, Tm.tt, hc1]
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact n1.2.2.1 x hx
            · exact mayFail0_assert _ _ _
        have o1 := out1 K A m ρ O hN (hG.dn.l (stp.trans st2)) hρ hok
        cases he : CoreSem.eval m cx.prog ρ r.clause with
        | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
        | trap =>
          rw [he] at o1
          simp only [Clever.Kernel.CoreSem.trap_bind]
          apply allOk_false_step st2
          rw [hs2', allOk_push]
          rcases o1 with o1 | ⟨o1, -⟩
          · rw [o1]; rfl
          · have : ev C A (Tm.assert .bool c.tm .tt) = .trap := by
              simp only [Tm.assert, ev, denWith] at o1 ⊢; rw [o1]; rfl
            rw [okR_ev.2 this]; simp
        | ok res =>
          obtain ⟨v, ρ1⟩ := res
          rw [he] at o1
          obtain ⟨hok1, hrel1, henv1⟩ := o1
          simp only [Clever.Kernel.CoreSem.ok_bind]
          cases v with
          | bool b =>
            have hb := (rel_bool.1 hrel1).2
            cases b with
            | true =>
              have hok2 : allOk C A s2'.eff.toList = true := by
                rw [hs2', allOk_push, hok1, ev_assert hb]; rfl
              exact out2 K A m ρ1 O n2' (hG.dn.r (st1.trans stp)) (by rw [hs2']; exact henv1) hok2
            | false =>
              apply allOk_false_step st2
              rw [hs2', allOk_push, ev_assert hb]; simp [okR]
          | _ => trivial

theorem fragTail_not_k (G : String → Bool) (p : Program) : ∀ ss : List Stmt,
    fragTail G ss = true →
    (match ss.getLast? with
     | some (.ret _ v) => ss.dropLast.any (stmtK? p) || exprK? p v
     | _ => ss.any (stmtK? p)) = false
  | [], _ => rfl
  | [.ret _ v], h => by simp only [fragTail] at h; simp [frag_k G p v h]
  | [s], h => by
    cases s with
    | ret _ v => simp only [fragTail] at h; simp [frag_k G p v h]
    | _ => simp_all [fragTail, fragS_k G p]
  | s1 :: s2 :: ss, h => by
    have h1 : fragS G s1 = true ∧ fragTail G (s2 :: ss) = true := by
      simp only [fragTail, Bool.and_eq_true] at h; exact h
    have ih := fragTail_not_k G p (s2 :: ss) h1.2
    have hlast : (s1 :: s2 :: ss).getLast? = (s2 :: ss).getLast? := rfl
    rw [hlast]
    cases hg : (s2 :: ss).getLast? with
    | none => rw [hg] at ih; simp [fragS_k G p s1 h1.1, ih]
    | some st =>
      rw [hg] at ih
      cases st with
      | ret _ v =>
        simp only [List.dropLast_cons_of_ne_nil (by simp : s2 :: ss ≠ []), List.any_cons,
          fragS_k G p s1 h1.1, Bool.false_or]
        exact ih
      | _ => simp [fragS_k G p s1 h1.1, ih]

theorem fragBody_not_needsK (G : String → Bool) (p : Program) : ∀ b : Expr,
    fragBody G b = true → bodyNeedsK p b = false
  | .block _ ss r, h => by
    simp only [fragBody, Bool.and_eq_true] at h
    have ht := fragTail_not_k G p ss h.1
    simp only [bodyNeedsK]
    cases hg : ss.getLast? with
    | none => rw [hg] at ht; simp [ht, frag_k G p r h.2]
    | some st =>
      rw [hg] at ht
      cases st with
      | ret _ v => exact ht
      | _ => simp [ht, frag_k G p r h.2]
  | .lit .., h | .boolLit .., h | .unit _, h | .var .., h | .const .., h | .unary .., h
  | .binary .., h | .cast .., h | .intrinsic .., h | .call .., h | .ite .., h | .unreachable _, h
  | .unwrapFail .., h | .tuple .., h | .record .., h | .field .., h | .index .., h | .ofPlace .., h
  | .arrayLit .., h | .arrayRepeat .., h | .construct .., h | .variantField .., h | .cases .., h
  | .sliceOp .., h | .prim .., h => by
    simp only [fragBody] at h; simp only [bodyNeedsK]; exact frag_k G p _ h

/-- Relating `penv` (projections of `var 0`) to `CoreSem.bindArgs f.params vs []`. -/
theorem bindArgs_lookup_not_mem : ∀ (qs : List Param) (vs : List DV) (ρ : VEnv) (x : String),
    (qs.map (·.name)).contains x = false → (CoreSem.bindArgs qs vs ρ).lookup x = ρ.lookup x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | q :: qs, v :: vs, ρ, x, hc => by
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    rw [CoreSem.bindArgs, bindArgs_lookup_not_mem qs vs _ x hc.2, CoreSem.setVar, lookup_set,
      ite_eq_right hc.1]

theorem mapM_tyOf_tyok {p : Program} {K : List CTy} :
    ∀ {qs : List Param} {s s' : St} {Ts : List RTy},
    qs.mapM (fun q => tyOf p q.ty) s = .ok (Ts, s') → KPre s' K →
    Forall2 (fun (q : Param) T => ∀ v, CoreSem.hasTy p q.ty v = true → TyOK K T v) qs Ts
  | [], _, _, _, h, _ => by rw [List.mapM_nil] at h; obtain ⟨rfl, -⟩ := pure_ok h; trivial
  | q :: qs, s, s', Ts, h, hK => by
    rw [List.mapM_cons] at h
    obtain ⟨T, s1, h1, h2⟩ := bind_ok h
    obtain ⟨Ts', s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    have q2 := (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
      (fun q' s' b s'' h' => ⟨tyOf_q' h', trivial⟩) h3).1
    exact ⟨fun v hv => tyOf_tyok' (KPre.of_step q2.step hK) hv h1, mapM_tyOf_tyok h3 hK⟩

theorem bindArgs_penv {p : Program} {K : List CTy} {A : Env} {qs : List Param} {Ts : List RTy}
    {vs : List DV}
    (hA : ev C A (.var 0) = .ok (tupV (encs K vs)))
    (hnd : nodupStr (qs.map (·.name)) = true)
    (hty : Forall2 (fun (q : Param) T => ∀ v, CoreSem.hasTy p q.ty v = true → TyOK K T v) qs Ts)
    (hvs : CoreSem.hasTys p (qs.map (·.ty)) vs = true) :
    EnvRel C K A (CoreSem.bindArgs qs vs [])
      (((qs.zip Ts).zipIdx 0).map fun ((q, T), j) => (q.name, ⟨proj qs.length j (.var 0), T⟩)) := by
  have hlen : qs.length = vs.length := by
    have := hasTys_length hvs; simpa using this
  rw [hlen]
  -- direct induction on `k` with `ρ0 = []`
  have aux : ∀ (qs : List Param) (Ts : List RTy) (us : List DV) (k : Nat)
      (hkl : k + us.length = vs.length),
      (∀ j (hj : j < us.length), vs[k + j]'(by omega) = us[j]) →
      nodupStr (qs.map (·.name)) = true →
      Forall2 (fun (q : Param) T => ∀ v, CoreSem.hasTy p q.ty v = true → TyOK K T v) qs Ts →
      CoreSem.hasTys p (qs.map (·.ty)) us = true →
      EnvRel C K A (CoreSem.bindArgs qs us [])
        (((qs.zip Ts).zipIdx k).map fun ((q, T), j) => (q.name, ⟨proj vs.length j (.var 0), T⟩)) := by
    intro qs
    induction qs with
    | nil =>
      intro Ts us k _ _ _ _ _ x
      cases us <;> simp [CoreSem.bindArgs]
    | cons q qs ih =>
      intro Ts us k hkl hget hnd' hty' hvs'
      cases Ts with
      | nil => exact hty'.elim
      | cons T Ts =>
        cases us with
        | nil => simp [CoreSem.hasTys] at hvs'
        | cons u us =>
          simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at hnd'
          rw [List.map_cons, CoreSem.hasTys, Bool.and_eq_true] at hvs'
          simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, CoreSem.bindArgs]
          intro x
          by_cases hx : x = q.name
          · subst hx
            simp only [List.lookup_cons, beq_self_eq_true]
            rw [bindArgs_lookup_not_mem qs us _ q.name hnd'.1, CoreSem.setVar, lookup_set]
            simp only [ite_true]
            have hk : k < vs.length := by simp at hkl; omega
            have hev := ev_proj_encs (C := C) hk hA
            have hdv : vs[k] = u := by
              have h0 := hget 0 (Nat.zero_lt_succ _)
              simp only [Nat.add_zero] at h0
              exact h0
            rw [hdv] at hev
            exact ⟨hev, hty'.1 u hvs'.1⟩
          · have hb : (x == q.name) = false := by simpa using hx
            simp only [List.lookup_cons, hb]
            have heq : (CoreSem.bindArgs qs us (CoreSem.setVar [] q.name u)).lookup x =
                (CoreSem.bindArgs qs us []).lookup x := by
              have go : ∀ (qs' : List Param) (us' : List DV) (ρ1 ρ2 : VEnv),
                  ρ1.lookup x = ρ2.lookup x →
                  (CoreSem.bindArgs qs' us' ρ1).lookup x = (CoreSem.bindArgs qs' us' ρ2).lookup x := by
                intro qs'
                induction qs' with
                | nil => intro us' ρ1 ρ2 h; cases us' <;> exact h
                | cons q' qs' ih' =>
                  intro us' ρ1 ρ2 h
                  cases us' with
                  | nil => exact h
                  | cons u' us' =>
                    exact ih' us' _ _ (by simp only [CoreSem.setVar, lookup_set]; split <;> first | rfl | exact h)
              exact go qs us _ _ (by simp [CoreSem.setVar, lookup_set, hx])
            rw [heq]
            exact ih Ts us (k + 1) (by simp at hkl; omega)
              (fun j hj => by
                have := hget (j + 1) (by simp; omega)
                simpa [show k + (j + 1) = k + 1 + j by omega] using this)
              hnd'.2 hty'.2 hvs'.2 x
  exact aux qs Ts vs 0 (by simp) (fun j _ => by simp) hnd hty hvs

theorem tryCatch_ok {α} {x : M α} {h : String → M α} {s s' : St} {a : α}
    (ht : tryCatch x h s = .ok (a, s')) :
    x s = .ok (a, s') ∨ ∃ e, x s = .error e ∧ h e s = .ok (a, s') := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch] at ht
  cases hx : x s with
  | ok p => simp only [hx, Except.tryCatch] at ht; exact .inl ht
  | error e => simp only [hx, Except.tryCatch] at ht; exact .inr ⟨e, rfl, ht⟩

/-- The loop-invariant start-law loop at the end of `fnIndex` preserves `KF`, `env`, `eff`, `memo`,
and `GS` for any `invs` list when `f.requires` are in the fragment. -/
theorem invsLoop_ok {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G)
    {f : Func} (hreq : f.requires.all (fun r => fragE G r.clause) = true)
    {name : String} {ptys : List RTy} {pvars : Tm} {calls : List Tm} :
    ∀ (entries : List (InvGen × Nat)) (acc : Array InvGen) (s s' : St) (out : Array InvGen),
    (forIn entries acc (fun (ig, k) invs => do
      if ig.fname != name || ig.start.isSome then pure (ForInStep.yield invs)
      else
        match calls.findSome? fun | .call g a => if g == ig.lf then some a else none | _ => none with
        | some a =>
          let s0 ← get
          set { s0 with env := f.params.zipIdx.map (fun ((q : Param), j) => (q.name, (⟨.var j, (ptys[j]?).getD .unit⟩ : TT))), eff := #[] }
          let hs ← tryCatch (some <$> f.requires.mapM fun r => do
              let c ← expr n cx r.clause
              let t := seqs (← get).eff.toList c.tm
              modify fun st => { st with eff := #[] }
              pure t) (fun _ => pure none)
          let s1 ← get
          set { s1 with env := s0.env, eff := s0.eff, memo := s0.memo }
          match hs with
          | some hs =>
            let args := (a.subst [pvars]).norm
            let comps := (List.range ig.names.length).map fun j => (proj ig.names.length j args).norm
            pure (ForInStep.yield (invs.set! k { ig with start := some { tys := ptys, hyps := hs, claim := ig.inv.subst comps },
                                                          startNames := f.params.map (·.name) }))
          | _ => pure (ForInStep.yield invs)
        | _ => pure (ForInStep.yield invs)) : M (Array InvGen)) s = .ok (out, s') →
    KF s s' ∧ s'.env = s.env ∧ s'.eff = s.eff ∧ GS C Tot sf cx.prog s s' := by
  have hreqs : ∀ (rs : List Requires), rs.all (fun r => fragE G r.clause) = true →
      ∀ (s0 s1 : St) (ts : List Tm),
      (rs.mapM fun (r : Requires) => (do
        let c ← expr n cx r.clause
        let t := seqs (← (get : M St)).eff.toList c.tm
        modify fun st => { st with eff := #[] }
        pure t : M Tm)) s0 = .ok (ts, s1) →
      KF s0 s1 ∧ GS C Tot sf cx.prog s0 s1 := by
    intro rs
    induction rs with
    | nil =>
      intro _ s0 s1 ts h; simp only [List.mapM_nil] at h; obtain ⟨-, hs1⟩ := pure_ok h; subst hs1
      exact ⟨KF.refl _, GS.refl _⟩
    | cons r rs ihr =>
      intro hf s0 s1 ts h
      simp only [List.all_cons, Bool.and_eq_true] at hf
      rw [List.mapM_cons] at h
      obtain ⟨t, sa, h1, h2⟩ := bind_ok h
      obtain ⟨ts', sb, h3, h4⟩ := bind_ok h2
      obtain ⟨-, hsb⟩ := pure_ok h4; rw [hsb]
      obtain ⟨c, sc, hc, h1b⟩ := bind_ok h1
      obtain ⟨st_c, sc', hg, h1c⟩ := bind_ok h1b
      obtain ⟨hstc, hsc'⟩ := get_ok hg; rw [hstc, hsc'] at h1c
      obtain ⟨_, sd, hm, h1d⟩ := bind_ok h1c
      have hsd := modify_ok hm
      obtain ⟨-, hsd'⟩ := pure_ok h1d; rw [hsd'] at h3
      obtain ⟨stc, -, gsc, -⟩ := ih.e cx r.clause hf.1 hP s0 sc c hc
      have kfd : KF sc sd := by rw [hsd]; exact KF.of_eq rfl rfl rfl
      have gsd : GS C Tot sf cx.prog sc sd := by rw [hsd]; exact GS.of_eq rfl
      obtain ⟨kfr, gsr⟩ := ihr hf.2 sd sb ts' h3
      exact ⟨stc.kf.trans (kfd.trans kfr), GS.transK stc.kf (kfd.trans kfr) gsc (GS.transK kfd kfr gsd gsr)⟩
  intro entries
  induction entries with
  | nil =>
    intro acc s s' out h
    simp only [List.forIn_nil] at h; obtain ⟨-, hs'⟩ := pure_ok h; subst hs'
    exact ⟨KF.refl _, rfl, rfl, GS.refl _⟩
  | cons entry rest ihE =>
    intro acc s s' out h
    obtain ⟨ig, k⟩ := entry
    simp only [List.forIn_cons] at h
    obtain ⟨step, s1, h1, h2⟩ := bind_ok h
    have one : ∃ acc', step = .yield acc' ∧ KF s s1 ∧ s1.env = s.env ∧ s1.eff = s.eff ∧
        GS C Tot sf cx.prog s s1 := by
      cases hcond : (ig.fname != name || ig.start.isSome) with
      | true =>
        simp only [hcond, ite_true] at h1
        obtain ⟨hstp, hs1⟩ := pure_ok h1; subst hstp hs1
        exact ⟨acc, rfl, KF.refl _, rfl, rfl, GS.refl _⟩
      | false =>
        simp only [hcond, Bool.false_eq_true, ite_false] at h1
        cases hfind : calls.findSome? (fun | .call g a => if g == ig.lf then some a else none | _ => none) with
        | none =>
          simp only [hfind] at h1
          obtain ⟨hstp, hs1⟩ := pure_ok h1; subst hstp hs1
          exact ⟨acc, rfl, KF.refl _, rfl, rfl, GS.refl _⟩
        | some a =>
          simp only [hfind] at h1
          obtain ⟨s0, s0', hg0, h1b⟩ := bind_ok h1
          obtain ⟨hs0, hs0'⟩ := get_ok hg0; rw [hs0, hs0'] at h1b
          obtain ⟨_, sA, hsetA, h1c⟩ := bind_ok h1b
          have hsA := set_ok hsetA; subst hsA
          obtain ⟨hs, sB, htry, h1d⟩ := bind_ok h1c
          have hkfB : KF { s with env := f.params.zipIdx.map (fun ((q : Param), j) => (q.name, (⟨.var j, (ptys[j]?).getD .unit⟩ : TT))), eff := #[] } sB ∧
              GS C Tot sf cx.prog { s with env := f.params.zipIdx.map (fun ((q : Param), j) => (q.name, (⟨.var j, (ptys[j]?).getD .unit⟩ : TT))), eff := #[] } sB := by
            rcases tryCatch_ok htry with hmap | ⟨e, -, herr⟩
            · obtain ⟨ts, hts, -⟩ := map_ok hmap
              exact hreqs f.requires hreq _ _ ts hts
            · obtain ⟨-, hsB⟩ := pure_ok herr; rw [hsB]
              exact ⟨KF.refl _, GS.refl _⟩
          obtain ⟨s1', sB', hg1, h1e⟩ := bind_ok h1d
          obtain ⟨hs1', hsB'⟩ := get_ok hg1; rw [hs1', hsB'] at h1e
          obtain ⟨_, sC, hsetC, h1f⟩ := bind_ok h1e
          have hsC := set_ok hsetC; subst hsC
          have kf0 : KF s { s with env := f.params.zipIdx.map (fun ((q : Param), j) => (q.name, (⟨.var j, (ptys[j]?).getD .unit⟩ : TT))), eff := #[] } := KF.of_eq rfl rfl rfl
          have kfC : KF sB { sB with env := s.env, eff := s.eff, memo := s.memo } :=
            KF.of_eq rfl rfl rfl rfl rfl (by rw [hkfB.1.fns.memo])
          have kfall : KF s { sB with env := s.env, eff := s.eff, memo := s.memo } :=
            kf0.trans (hkfB.1.trans kfC)
          have gsall : GS C Tot sf cx.prog s { sB with env := s.env, eff := s.eff, memo := s.memo } :=
            GS.transK kf0 (hkfB.1.trans kfC) (GS.of_eq rfl) (GS.transK hkfB.1 kfC hkfB.2 (GS.of_eq rfl))
          cases hs with
          | none =>
            obtain ⟨hstp, hs1⟩ := pure_ok h1f; subst hstp hs1
            exact ⟨acc, rfl, kfall, rfl, rfl, gsall⟩
          | some hs' =>
            obtain ⟨hstp, hs1⟩ := pure_ok h1f; subst hstp hs1
            exact ⟨_, rfl, kfall, rfl, rfl, gsall⟩
    obtain ⟨acc', rfl, kf1, he1, hf1, gs1⟩ := one
    obtain ⟨kf2, he2, hf2, gs2⟩ := ihE acc' s1 s' out h2
    exact ⟨kf1.trans kf2, he2.trans he1, hf2.trans hf1, GS.transK kf1 kf2 gs1 gs2⟩

/-! ### `HasScope`, `NodupEnv`, `finalOf`, and `fnIndex` (direct + CPS) -/

theorem r_bind_ok {α β} {x : R α} {f : α → R β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | err => cases h | trap => cases h | ok a => exact ⟨a, rfl, h⟩

theorem r_pure_ok {α} {a b : α} (h : (pure a : R α) = .ok b) : a = b := by
  cases h; rfl

theorem r_err_ne {α} {x : α} (h : (R.err : R α) = .ok x) : False := by cases h
theorem r_trap_ne {α} {x : α} (h : (R.trap : R α) = .ok x) : False := by cases h

theorem HasScope.setVar {dom : List String} {ρ : VEnv} {x : String} {v : DV} (h : HasScope dom ρ) :
    HasScope dom (CoreSem.setVar ρ x v) := by
  intro y hy
  simp only [CoreSem.setVar, lookup_set]
  split
  · rfl
  · exact h y hy

theorem HasScope.restore {dom : List String} {ρ0 ρ1 : VEnv} (h : HasScope dom ρ0) :
    HasScope dom (CoreSem.restore ρ0 ρ1) := by
  intro y hy
  have h0 := h y hy
  cases hx : ρ0.lookup y with
  | none => rw [hx] at h0; cases h0
  | some v => rw [restoreV_lookup, hx]; rfl

theorem HasScope.bindTuple {dom : List String} : ∀ {ρ : VEnv} {ns : List (Option String × CTy)} {vs : List DV},
    HasScope dom ρ → HasScope dom (CoreSem.bindTuple ρ ns vs)
  | _, [], _, h => h
  | _, (some _, _) :: _, [], h => h
  | _, (none, _) :: _, [], h => h
  | ρ, (some x, _) :: ns, v :: vs, h => HasScope.bindTuple (ρ := CoreSem.setVar ρ x v) (ns := ns) (vs := vs) h.setVar
  | ρ, (none, _) :: ns, _ :: vs, h => HasScope.bindTuple (ρ := ρ) (ns := ns) (vs := vs) h

theorem HasScope.writeMuts {p : Program} {dom : List String} :
    ∀ {ρ ρ' : VEnv} {ms : List CoreSem.MutSlot} {vs : List DV},
    CoreSem.writeMuts p ρ ms vs = .ok ρ' → HasScope dom ρ → HasScope dom ρ'
  | _, _, [], [], h, hs => by cases h; exact hs
  | ρ, ρ', .var t x :: ms, v :: vs, h, hs => by
    simp only [CoreSem.writeMuts] at h
    split at h
    · exact HasScope.writeMuts (ρ := CoreSem.setVar ρ x v) (ρ' := ρ') (ms := ms) (vs := vs) h hs.setVar
    · cases h
  | ρ, ρ', .index x k :: ms, v :: vs, h, hs => by
    simp only [CoreSem.writeMuts] at h
    split at h; · cases h
    cases hlu : ρ.lookup x with
    | none => rw [hlu] at h; cases h
    | some vx =>
      rw [hlu] at h
      cases vx with
      | seq e xs =>
        dsimp only at h
        split at h
        · split at h
          · exact HasScope.writeMuts (ρ := CoreSem.setVar ρ x (.seq e (xs.set k v))) (ρ' := ρ') (ms := ms) (vs := vs) h hs.setVar
          · cases h
        · cases h
      | _ => cases h
  | _, _, [], _ :: _, h, _ | _, _, _ :: _, [], h, _ => by simp [CoreSem.writeMuts] at h

theorem HasScope.of_envRel {K : List CTy} {A : Env} {ρ : VEnv} {env : List (String × TT)}
    (hρ : EnvRel C K A ρ env) {dom : List String}
    (hdom : ∀ x ∈ dom, (env.lookup x).isSome = true) : HasScope dom ρ := by
  intro x hx
  have h1 := hdom x hx
  have h2 := hρ x
  cases he : env.lookup x with
  | none => rw [he] at h1; cases h1
  | some t =>
    rw [he] at h2
    cases hr : ρ.lookup x with
    | none => rw [hr] at h2; exact h2.elim
    | some _ => rfl

theorem hasScope_core (p : Program) (dom : List String) : ∀ n,
    (∀ ρ e v ρ', HasScope dom ρ → CoreSem.eval n p ρ e = .ok (v, ρ') → HasScope dom ρ') ∧
    (∀ ρ es vs ρ', HasScope dom ρ → CoreSem.evals n p ρ es = .ok (vs, ρ') → HasScope dom ρ') ∧
    (∀ ρ s ρ', HasScope dom ρ → CoreSem.exec n p ρ s = .ok ρ' → HasScope dom ρ') ∧
    (∀ ρ ss ρ', HasScope dom ρ → CoreSem.execs n p ρ ss = .ok ρ' → HasScope dom ρ') ∧
    (∀ ρ x w cur k body ρ', HasScope dom ρ → CoreSem.evalForUnroll n p ρ x w cur k body = .ok ρ' → HasScope dom ρ') ∧
    (∀ ρ args vs ms ρ', HasScope dom ρ → CoreSem.evalArgsMut n p ρ args = .ok (vs, ms, ρ') → HasScope dom ρ') ∧
    (∀ ρ reqs ρ', HasScope dom ρ → CoreSem.checkReqs n p ρ reqs = .ok ρ' → HasScope dom ρ') := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
      fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h),
      fun _ _ _ _ h => (by cases h)⟩
  | succ n ih =>
    obtain ⟨ihe, ihes, ihs, ihss, ihfu, iham, ihcr⟩ := ih
    have htyped : ∀ {t v ρ0 r ρ'}, CoreSem.typed p t v ρ0 = .ok (r, ρ') → ρ' = ρ0 := by
      intro t v ρ0 r ρ' h; simp only [CoreSem.typed] at h; split at h <;> cases h; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ρ e v ρ' hs h
      cases e with
      | lit t k =>
        simp only [CoreSem.eval] at h
        split at h
        · split at h
          · cases h; exact hs
          · exact (r_err_ne h).elim
        · split at h
          · cases h; exact hs
          · exact (r_err_ne h).elim
        · exact (r_err_ne h).elim
      | boolLit _ _ | unit _ => cases h; exact hs
      | var _ x _ =>
        simp only [CoreSem.eval] at h
        split at h
        · cases h; exact hs
        · exact (r_err_ne h).elim
      | const _ x =>
        simp only [CoreSem.eval] at h
        obtain ⟨_, -, h2⟩ := r_bind_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs
      | unreachable _ | unwrapFail _ _ | intrinsic _ _ _ | prim _ _ _ => cases h
      | ofPlace _ pl =>
        simp only [CoreSem.eval] at h
        obtain ⟨_, -, h2⟩ := r_bind_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs
      | unary _ op a =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        have hs1 := ihe _ _ _ _ hs h1
        split at h2
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs1
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs1
        · exact (r_err_ne h2).elim
      | cast t k a =>
        simp only [CoreSem.eval] at h
        split at h
        · exact (r_err_ne h).elim
        · obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
          obtain ⟨_, -, h3⟩ := r_bind_ok h2
          obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3)
          exact ihe _ _ _ _ hs h1
      | field t a r _ i =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        have hs1 := ihe _ _ _ _ hs h1
        split at h2
        · split at h2
          · split at h2
            · rw [htyped h2]; exact hs1
            · exact (r_err_ne h2).elim
          · exact (r_err_ne h2).elim
        · exact (r_err_ne h2).elim
      | variantField t a k i =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        have hs1 := ihe _ _ _ _ hs h1
        split at h2
        · split at h2
          · split at h2
            · rw [htyped h2]; exact hs1
            · exact (r_err_ne h2).elim
          · exact (r_err_ne h2).elim
        · exact (r_err_ne h2).elim
      | binary _ _ op a b =>
        by_cases hao : op = .and ∨ op = .or
        · rcases hao with rfl | rfl
          · rw [eval_and] at h
            obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
            have hs1 := ihe _ _ _ _ hs h1
            dsimp only at h2; split at h2
            · obtain ⟨⟨v2, ρ2⟩, -, h3⟩ := r_bind_ok h2
              dsimp only at h3; split at h3
              · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact hs1.restore
              · exact (r_err_ne h3).elim
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs1
            · exact (r_err_ne h2).elim
          · rw [eval_or] at h
            obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
            have hs1 := ihe _ _ _ _ hs h1
            dsimp only at h2; split at h2
            · obtain ⟨⟨v2, ρ2⟩, -, h3⟩ := r_bind_ok h2
              dsimp only at h3; split at h3
              · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact hs1.restore
              · exact (r_err_ne h3).elim
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs1
            · exact (r_err_ne h2).elim
        · have hne : op ≠ .and ∧ op ≠ .or := ⟨fun e => hao (.inl e), fun e => hao (.inr e)⟩
          rw [eval_binary' hne] at h
          obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
          obtain ⟨⟨v2, ρ2⟩, h3, h4⟩ := r_bind_ok h2
          obtain ⟨_, -, h5⟩ := r_bind_ok h4
          obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h5)
          exact ihe _ _ _ _ (ihe _ _ _ _ hs h1) h3
      | ite _ c a b =>
        rw [eval_ite] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        have hs1 := ihe _ _ _ _ hs h1
        dsimp only at h2; split at h2
        · obtain ⟨⟨_, _⟩, -, h3⟩ := r_bind_ok h2; obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact hs1.restore
        · obtain ⟨⟨_, _⟩, -, h3⟩ := r_bind_ok h2; obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact hs1.restore
        · exact (r_err_ne h2).elim
      | block _ ss r =>
        rw [eval_block] at h
        obtain ⟨ρ1, -, h2⟩ := r_bind_ok h
        obtain ⟨⟨_, _⟩, -, h3⟩ := r_bind_ok h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3)
        exact hs.restore
      | tuple _ es | record _ _ es | construct _ _ es =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨vs, ρ1⟩, h1, h2⟩ := r_bind_ok h
        rw [htyped h2]; exact ihes _ _ _ _ hs h1
      | arrayLit t es =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨vs, ρ1⟩, h1, h2⟩ := r_bind_ok h
        split at h2
        · rw [htyped h2]; exact ihes _ _ _ _ hs h1
        · exact (r_err_ne h2).elim
      | arrayRepeat t e k =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        split at h2
        · split at h2
          · rw [htyped h2]; exact ihe _ _ _ _ hs h1
          · exact (r_err_ne h2).elim
        · exact (r_err_ne h2).elim
      | index _ _ arr i _ =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        obtain ⟨⟨v2, ρ2⟩, h3, h4⟩ := r_bind_ok h2
        have hs2 := ihe _ _ _ _ (ihe _ _ _ _ hs h1) h3
        split at h4
        · obtain ⟨k, -, h5⟩ := r_bind_ok h4
          split at h5
          · split at h5
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h5); exact hs2
            · exact (r_err_ne h5).elim
          · exact (r_trap_ne h5).elim
        · exact (r_err_ne h4).elim
      | cases _ sc arms d =>
        rw [eval_cases] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        have hs1 := ihe _ _ _ _ hs h1
        dsimp only at h2; split at h2
        · split at h2
          · obtain ⟨⟨_, _⟩, -, h3⟩ := r_bind_ok h2; obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact hs1.restore
          · split at h2
            · obtain ⟨⟨_, _⟩, -, h3⟩ := r_bind_ok h2; obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact hs1.restore
            · exact (r_err_ne h2).elim
        · exact (r_err_ne h2).elim
      | call _ _ g args =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨vs, ms, ρ1⟩, h1, h2⟩ := r_bind_ok h
        have hs1 := iham _ _ _ _ _ hs h1
        split at h2
        · obtain ⟨⟨r, mouts⟩, -, h3⟩ := r_bind_ok h2
          split at h3
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact hs1
          · exact (r_err_ne h3).elim
        · obtain ⟨⟨r, mouts⟩, -, h3⟩ := r_bind_ok h2
          obtain ⟨ρ2, h4, h5⟩ := r_bind_ok h3
          obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h5)
          exact HasScope.writeMuts h4 hs1
      | sliceOp t _ op pls args _ =>
        simp only [CoreSem.eval] at h
        split at h
        · obtain ⟨_, -, h2⟩ := r_bind_ok h; obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs
        · obtain ⟨v1, -, h2⟩ := r_bind_ok h
          split at h2
          · split at h2
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs
            · exact (r_err_ne h2).elim
          · exact (r_err_ne h2).elim
        · split at h
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h); exact hs
          · exact (r_err_ne h).elim
        · obtain ⟨⟨_, ρ1⟩, h1, h2⟩ := r_bind_ok h
          split at h2
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact ihe _ _ _ _ hs h1
          · exact (r_err_ne h2).elim
        · split at h
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h); exact hs
          · exact (r_err_ne h).elim
        · obtain ⟨v1, -, h2⟩ := r_bind_ok h
          split at h2
          · split at h2
            · rw [htyped h2]; exact hs
            · exact (r_err_ne h2).elim
          · exact (r_err_ne h2).elim
        · obtain ⟨⟨nv, ρ1⟩, h1, h2⟩ := r_bind_ok h; obtain ⟨k, -, h3⟩ := r_bind_ok h2
          split at h3
          · split at h3
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact ihe _ _ _ _ hs h1
            · exact (r_err_ne h3).elim
          · exact (r_err_ne h3).elim
        · split at h
          · obtain ⟨⟨vv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            split at h2
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact (ihe _ _ _ _ hs h1).setVar
            · exact (r_err_ne h2).elim
          · exact (r_err_ne h).elim
        · split at h
          · obtain ⟨v2, -, h2⟩ := r_bind_ok h
            split at h2
            · split at h2
              · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs.setVar
              · exact (r_err_ne h2).elim
            · exact (r_err_ne h2).elim
          · exact (r_err_ne h).elim
        · split at h
          · obtain ⟨⟨nv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨k, -, h3⟩ := r_bind_ok h2; obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h3); exact (ihe _ _ _ _ hs h1).setVar
          · exact (r_err_ne h).elim
        · split at h
          · obtain ⟨⟨nv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨⟨fv, ρ2⟩, h3, h4⟩ := r_bind_ok h2; obtain ⟨k, -, h5⟩ := r_bind_ok h4
            split at h5
            · split at h5
              · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h5); exact (ihe _ _ _ _ (ihe _ _ _ _ hs h1) h3).setVar
              · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h5); exact (ihe _ _ _ _ (ihe _ _ _ _ hs h1) h3).setVar
            · exact (r_err_ne h5).elim
          · exact (r_err_ne h).elim
        · split at h
          · obtain ⟨⟨nv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨⟨fv, ρ2⟩, h3, h4⟩ := r_bind_ok h2; obtain ⟨k, -, h5⟩ := r_bind_ok h4
            split at h5
            · split at h5
              · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h5); exact (ihe _ _ _ _ (ihe _ _ _ _ hs h1) h3).setVar
              · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h5); exact (ihe _ _ _ _ (ihe _ _ _ _ hs h1) h3).setVar
            · exact (r_err_ne h5).elim
          · exact (r_err_ne h).elim
        · obtain ⟨_, -, h2⟩ := r_bind_ok h; obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs
        · split at h
          · obtain ⟨⟨iv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨⟨jv, ρ2⟩, h3, h4⟩ := r_bind_ok h2; obtain ⟨ii, -, h5⟩ := r_bind_ok h4; obtain ⟨jj, -, h6⟩ := r_bind_ok h5
            split at h6
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h6)
              exact (ihe _ _ _ _ (ihe _ _ _ _ hs h1) h3).setVar
            · exact (r_trap_ne h6).elim
          · exact (r_err_ne h).elim
        · split at h
          · obtain ⟨v2, -, h2⟩ := r_bind_ok h
            split at h2
            · split at h2
              · split at h2
                · split at h2
                  · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact hs.setVar
                  · exact (r_err_ne h2).elim
                · exact (r_trap_ne h2).elim
              · exact (r_err_ne h2).elim
            · exact (r_err_ne h2).elim
          · exact (r_err_ne h).elim
        · split at h
          · obtain ⟨⟨fv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            split at h2
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h2); exact (ihe _ _ _ _ hs h1).setVar
            · exact (r_err_ne h2).elim
          · exact (r_err_ne h).elim
        · exact (r_err_ne h).elim
    · intro ρ es vs ρ' hs h
      cases es with
      | nil => cases h; exact hs
      | cons e es =>
        simp only [CoreSem.evals] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        obtain ⟨⟨vs2, ρ2⟩, h3, h4⟩ := r_bind_ok h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (r_pure_ok h4)
        exact ihes _ _ _ _ (ihe _ _ _ _ hs h1) h3
    · intro ρ s ρ' hs h
      cases s with
      | «let» _ x _ _ e =>
        simp only [CoreSem.exec] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        rw [← r_pure_ok h2]; exact (ihe _ _ _ _ hs h1).setVar
      | assign _ pl e =>
        cases pl with
        | var _ x _ =>
          simp only [CoreSem.exec] at h
          obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
          rw [← r_pure_ok h2]; exact (ihe _ _ _ _ hs h1).setVar
        | index _ _ b i _ =>
          cases b with
          | var _ x _ =>
            simp only [CoreSem.exec] at h
            split at h
            · obtain ⟨⟨iv, ρ1⟩, h1, h2⟩ := r_bind_ok h
              obtain ⟨k, -, h3⟩ := r_bind_ok h2
              split at h3
              · obtain ⟨⟨v, ρ2⟩, h4, h5⟩ := r_bind_ok h3
                split at h5
                · split at h5
                  · split at h5
                    · rw [← r_pure_ok h5]; exact (ihe _ _ _ _ (ihe _ _ _ _ hs h1) h4).setVar
                    · exact (r_err_ne h5).elim
                  · exact (r_trap_ne h5).elim
                · exact (r_err_ne h5).elim
              · exact (r_trap_ne h3).elim
            · exact (r_err_ne h).elim
          | _ => exact (r_err_ne h).elim
        | _ => exact (r_err_ne h).elim
      | expr _ e =>
        simp only [CoreSem.exec] at h
        obtain ⟨⟨_, ρ1⟩, h1, h2⟩ := r_bind_ok h
        rw [← r_pure_ok h2]; exact ihe _ _ _ _ hs h1
      | letTuple _ ns e =>
        simp only [CoreSem.exec] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        split at h2
        · split at h2
          · rw [← r_pure_ok h2]; exact (ihe _ _ _ _ hs h1).bindTuple
          · exact (r_err_ne h2).elim
        · exact (r_err_ne h2).elim
      | forRange _ x w lo hi body =>
        cases lo <;> (try exact (r_err_ne h).elim)
        cases hi <;> (try exact (r_err_ne h).elim)
        simp only [CoreSem.exec] at h
        split at h
        · obtain ⟨ρ1, -, h2⟩ := r_bind_ok h
          rw [← r_pure_ok h2]; exact hs.restore
        · exact (r_err_ne h).elim
      | _ => exact (r_err_ne h).elim
    · intro ρ ss ρ' hs h
      cases ss with
      | nil => cases h; exact hs
      | cons s ss =>
        rw [execs_cons] at h
        obtain ⟨ρ1, h1, h2⟩ := r_bind_ok h
        exact ihss _ _ _ (ihs _ _ _ hs h1) h2
    · intro ρ x w cur k body ρ' hs h
      cases k with
      | zero => cases h; exact hs
      | succ k =>
        simp only [CoreSem.evalForUnroll] at h
        obtain ⟨ρ1, h1, h2⟩ := r_bind_ok h
        exact ihfu _ _ _ _ _ _ _ (ihss _ _ _ hs.setVar h1) h2
    · intro ρ args vs ms ρ' hs h
      cases args with
      | nil => cases h; exact hs
      | cons a as =>
        simp only [CoreSem.evalArgsMut] at h
        split at h
        · obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
          obtain ⟨⟨vs2, ms2, ρ2⟩, h3, h4⟩ := r_bind_ok h2
          obtain ⟨-, -, rfl⟩ := Prod.mk.inj (r_pure_ok h4)
          exact iham _ _ _ _ _ (ihe _ _ _ _ hs h1) h3
        · obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
          obtain ⟨⟨vs2, ms2, ρ2⟩, h3, h4⟩ := r_bind_ok h2
          obtain ⟨-, -, rfl⟩ := Prod.mk.inj (r_pure_ok h4)
          exact iham _ _ _ _ _ (ihe _ _ _ _ hs h1) h3
        · obtain ⟨_, -, h2⟩ := r_bind_ok h
          obtain ⟨⟨vs2, ms2, ρ2⟩, h3, h4⟩ := r_bind_ok h2
          obtain ⟨-, -, rfl⟩ := Prod.mk.inj (r_pure_ok h4)
          exact iham _ _ _ _ _ hs h3
        · split at h
          · obtain ⟨⟨vs2, ms2, ρ2⟩, h3, h4⟩ := r_bind_ok h
            obtain ⟨-, -, rfl⟩ := Prod.mk.inj (r_pure_ok h4)
            exact iham _ _ _ _ _ hs h3
          · exact (r_err_ne h).elim
        · split at h
          · obtain ⟨⟨iv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨k, -, h3⟩ := r_bind_ok h2
            split at h3
            · split at h3
              · obtain ⟨⟨vs2, ms2, ρ2⟩, h4, h5⟩ := r_bind_ok h3
                obtain ⟨-, -, rfl⟩ := Prod.mk.inj (r_pure_ok h5)
                exact iham _ _ _ _ _ (ihe _ _ _ _ hs h1) h4
              · exact (r_err_ne h3).elim
            · exact (r_trap_ne h3).elim
          · exact (r_err_ne h).elim
        · exact (r_err_ne h).elim
    · intro ρ reqs ρ' hs h
      cases reqs with
      | nil => cases h; exact hs
      | cons r rs =>
        simp only [CoreSem.checkReqs] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        split at h2
        · exact ihcr _ _ _ (ihe _ _ _ _ hs h1) h2
        · exact (r_trap_ne h2).elim
        · exact (r_err_ne h2).elim

theorem lookup_restore (saved cur : VEnv) (x : String) :
    (CoreSem.restore saved cur).lookup x =
      match saved.lookup x with
      | some v => some ((cur.lookup x).getD v)
      | none => none := by
  rw [restoreV_lookup]; cases saved.lookup x <;> rfl

theorem lookup_setVar (ρ : VEnv) (x : String) (v : DV) (y : String) :
    (CoreSem.setVar ρ x v).lookup y = if y = x then some v else ρ.lookup y :=
  lookup_set ρ x y v

theorem lookup_restore_isSome (saved cur : VEnv) (x : String) :
    ((CoreSem.restore saved cur).lookup x).isSome = (saved.lookup x).isSome := by
  rw [lookup_restore]
  cases saved.lookup x <;> rfl

theorem setVar_dom_eq {ρ : VEnv} {x : String} {v : DV} (hx : (ρ.lookup x).isSome = true) (y : String) :
    ((CoreSem.setVar ρ x v).lookup y).isSome = (ρ.lookup y).isSome := by
  rw [lookup_setVar]
  by_cases hxy : y = x
  · subst hxy; simp [hx]
  · simp [hxy]

theorem writeMuts_dom_eq {p : Program} {ms : List CoreSem.MutSlot} {vs : List DV} {ρ ρ' : VEnv}
    (hms : ∀ m ∈ ms, match m with | .var _ x | .index x _ => (ρ.lookup x).isSome = true)
    (h : CoreSem.writeMuts p ρ ms vs = .ok ρ') :
    ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome := by
  induction ms generalizing ρ vs with
  | nil =>
    cases vs with
    | nil => simp only [CoreSem.writeMuts, Clever.Kernel.CoreSem.R.ok.injEq] at h; subst h; intro; rfl
    | cons _ _ => simp [CoreSem.writeMuts] at h
  | cons m ms ih =>
    cases vs with
    | nil => cases m <;> simp [CoreSem.writeMuts] at h
    | cons v vs =>
      cases m with
      | var ty x =>
        simp only [CoreSem.writeMuts] at h
        split at h
        · have hx : (ρ.lookup x).isSome = true := hms (.var ty x) List.mem_cons_self
          have hdom : ∀ y, ((CoreSem.setVar ρ x v).lookup y).isSome = (ρ.lookup y).isSome := setVar_dom_eq hx
          have hms' : ∀ m' ∈ ms, match m' with | .var _ z | .index z _ => ((CoreSem.setVar ρ x v).lookup z).isSome = true := by
            intro m' hm'; have h0 := hms m' (List.mem_cons_of_mem _ hm')
            cases m' <;> simpa [hdom] using h0
          intro y; rw [ih hms' h y, hdom y]
        · cases h
      | index x k =>
        simp only [CoreSem.writeMuts] at h
        split at h; · cases h
        cases hlu : ρ.lookup x with
        | none => rw [hlu] at h; cases h
        | some vx =>
          cases vx with
          | seq e xs =>
            rw [hlu] at h; dsimp only at h
            split at h
            · split at h
              · have hx : (ρ.lookup x).isSome = true := by simp [hlu]
                have hdom : ∀ y, ((CoreSem.setVar ρ x (.seq e (xs.set k v))).lookup y).isSome = (ρ.lookup y).isSome := setVar_dom_eq hx
                have hms' : ∀ m' ∈ ms, match m' with | .var _ z | .index z _ => ((CoreSem.setVar ρ x (.seq e (xs.set k v))).lookup z).isSome = true := by
                  intro m' hm'; have h0 := hms m' (List.mem_cons_of_mem _ hm')
                  cases m' <;> simpa [hdom] using h0
                intro y; rw [ih hms' h y, hdom y]
              · cases h
            · cases h
          | _ => rw [hlu] at h; cases h

theorem eval_dom_eq (p : Program) : ∀ n,
    (∀ ρ e v ρ', CoreSem.eval n p ρ e = .ok (v, ρ') → ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome) ∧
    (∀ ρ es vs ρ', CoreSem.evals n p ρ es = .ok (vs, ρ') → ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome) ∧
    (∀ ρ args vs ms ρ', CoreSem.evalArgsMut n p ρ args = .ok (vs, ms, ρ') →
      (∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome) ∧
      (∀ m ∈ ms, match m with | .var _ x | .index x _ => (ρ'.lookup x).isSome = true)) ∧
    (∀ ρ rs ρ', CoreSem.checkReqs n p ρ rs = .ok ρ' → ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome) := by
  intro n
  induction n with
  | zero =>
    refine ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h),
      (fun _ _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | succ n ih =>
    obtain ⟨ihe, ihes, iham, ihcr⟩ := ih
    have he : ∀ ρ e v ρ', CoreSem.eval (n + 1) p ρ e = .ok (v, ρ') → ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome := by
      intro ρ e v ρ' h
      cases e with
      | unreachable _ | unwrapFail _ _ => simp only [CoreSem.eval] at h; cases h
      | boolLit _ _ | unit _ =>
        simp only [CoreSem.eval, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; intro; rfl
      | lit t k =>
        simp only [CoreSem.eval] at h
        cases t with
        | uint w | sint w =>
          dsimp only at h
          split at h
          · simp only [Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; intro; rfl
          · exact absurd h r_err_ne
        | _ => exact absurd h r_err_ne
      | var _ x _ =>
        simp only [CoreSem.eval] at h
        cases hlu : ρ.lookup x with
        | none => rw [hlu] at h; cases h
        | some v0 => rw [hlu] at h; simp only [Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; intro; rfl
      | const _ _ | ofPlace _ _ =>
        simp only [CoreSem.eval] at h
        obtain ⟨_, _, h2⟩ := r_bind_ok h
        simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2
        rw [← h2.2]; intro; rfl
      | unary _ op a =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        cases op <;> cases v1 <;> simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2 <;>
          first | exact absurd h2 r_err_ne | (rw [← h2.2]; exact ihe _ _ _ _ h1)
      | binary _ _ op a b =>
        cases op with
        | and | or =>
          simp only [CoreSem.eval] at h
          obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
          cases v1 <;> (try exact absurd h2 r_err_ne)
          rename_i bv; cases bv
          all_goals first
            | (simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; exact ihe _ _ _ _ h1)
            | (obtain ⟨⟨u, ρ2⟩, _, h3⟩ := r_bind_ok h2
               cases u <;> (try exact absurd h3 r_err_ne)
               simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3
               rw [← h3.2]; intro y; rw [lookup_restore_isSome, ihe _ _ _ _ h1 y])
        | _ =>
          simp only [CoreSem.eval] at h
          obtain ⟨⟨x, ρ1⟩, h1, h2⟩ := r_bind_ok h
          obtain ⟨⟨y, ρ2⟩, h3, h4⟩ := r_bind_ok h2
          obtain ⟨r, _, h5⟩ := r_bind_ok h4
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h5; rw [← h5.2]
          intro z; rw [ihe _ _ _ _ h3 z, ihe _ _ _ _ h1 z]
      | cast t k a =>
        simp only [CoreSem.eval] at h
        split at h
        · exact absurd h r_err_ne
        · obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
          obtain ⟨r, _, h3⟩ := r_bind_ok h2
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3; rw [← h3.2]; exact ihe _ _ _ _ h1
      | ite _ c a b =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        cases v1 <;> (try exact absurd h2 r_err_ne)
        rename_i bv; cases bv <;>
          (obtain ⟨⟨r, ρ2⟩, _, h3⟩ := r_bind_ok h2
           simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3
           rw [← h3.2]; intro y; rw [lookup_restore_isSome, ihe _ _ _ _ h1 y])
      | block _ ss r =>
        simp only [CoreSem.eval] at h
        obtain ⟨ρ1, _, h2⟩ := r_bind_ok h
        obtain ⟨⟨v2, ρ2⟩, _, h3⟩ := r_bind_ok h2
        simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3
        rw [← h3.2]; intro y; exact lookup_restore_isSome ρ ρ2 y
      | tuple _ es | record _ _ es | construct _ _ es =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨vs, ρ1⟩, h1, h2⟩ := r_bind_ok h
        simp only [CoreSem.typed] at h2; split at h2
        · simp only [Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; exact ihes _ _ _ _ h1
        · exact absurd h2 r_err_ne
      | field _ recv r _ i =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        cases v1 <;> (try exact absurd h2 r_err_ne)
        cases hd : p.findData? r with
        | none => rw [hd] at h2; exact absurd h2 r_err_ne
        | some d =>
          rw [hd] at h2; dsimp only at h2; split at h2
          · split at h2
            · simp only [CoreSem.typed] at h2; split at h2
              · simp only [Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; exact ihe _ _ _ _ h1
              · exact absurd h2 r_err_ne
            · exact absurd h2 r_err_ne
          · exact absurd h2 r_err_ne
      | variantField _ a k i =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        cases v1 <;> (try exact absurd h2 r_err_ne)
        dsimp only at h2; split at h2
        · split at h2
          · simp only [CoreSem.typed] at h2; split at h2
            · simp only [Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; exact ihe _ _ _ _ h1
            · exact absurd h2 r_err_ne
          · exact absurd h2 r_err_ne
        · exact absurd h2 r_err_ne
      | cases _ s arms d =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        cases v1 <;> (try exact absurd h2 r_err_ne)
        dsimp only at h2
        cases hpk : CoreSem.pick arms _ with
        | some body =>
          rw [hpk] at h2
          obtain ⟨⟨r, ρ2⟩, _, h3⟩ := r_bind_ok h2
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3
          rw [← h3.2]; intro y; rw [lookup_restore_isSome, ihe _ _ _ _ h1 y]
        | none =>
          rw [hpk] at h2
          cases d with
          | none => exact absurd h2 r_err_ne
          | some body =>
            obtain ⟨⟨r, ρ2⟩, _, h3⟩ := r_bind_ok h2
            simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3
            rw [← h3.2]; intro y; rw [lookup_restore_isSome, ihe _ _ _ _ h1 y]
      | call _ _ f args =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨vs, ms, ρ1⟩, h1, h2⟩ := r_bind_ok h
        obtain ⟨hd1, hms1⟩ := iham _ _ _ _ _ h1
        dsimp only at h2; split at h2
        · obtain ⟨⟨r, mouts⟩, _, h3⟩ := r_bind_ok h2
          dsimp only at h3; split at h3
          · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3; rw [← h3.2]; exact hd1
          · exact absurd h3 r_err_ne
        · obtain ⟨⟨r, mouts⟩, _, h3⟩ := r_bind_ok h2
          obtain ⟨ρ2, hwm, h4⟩ := r_bind_ok h3
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h4; rw [← h4.2]
          intro y; rw [writeMuts_dom_eq hms1 hwm y, hd1 y]
      | arrayLit t es =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨vs, ρ1⟩, h1, h2⟩ := r_bind_ok h
        split at h2
        · simp only [CoreSem.typed] at h2; split at h2
          · simp only [Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; exact ihes _ _ _ _ h1
          · exact absurd h2 r_err_ne
        · exact absurd h2 r_err_ne
      | arrayRepeat t e k =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        split at h2
        · split at h2
          · simp only [CoreSem.typed] at h2; split at h2
            · simp only [Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; exact ihe _ _ _ _ h1
            · exact absurd h2 r_err_ne
          · exact absurd h2 r_err_ne
        · exact absurd h2 r_err_ne
      | index t _ arr i _ =>
        simp only [CoreSem.eval] at h
        obtain ⟨⟨av, ρ1⟩, h1, h2⟩ := r_bind_ok h
        obtain ⟨⟨iv, ρ2⟩, h3, h4⟩ := r_bind_ok h2
        cases av <;> (try exact absurd h4 r_err_ne)
        rename_i ety xs
        obtain ⟨k, _, h5⟩ := r_bind_ok h4
        cases hxk : xs[k]? with
        | none => rw [hxk] at h5; exact absurd h5 r_trap_ne
        | some x =>
          rw [hxk] at h5; dsimp only at h5; split at h5
          · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h5; rw [← h5.2]
            intro y; rw [ihe _ _ _ _ h3 y, ihe _ _ _ _ h1 y]
          · exact absurd h5 r_err_ne
      | sliceOp t _ op pls args _ =>
        simp only [CoreSem.eval] at h
        split at h
        · obtain ⟨_, _, h2⟩ := r_bind_ok h; simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; intro; rfl
        · obtain ⟨v1, _, h2⟩ := r_bind_ok h; cases v1 <;> (try exact absurd h2 r_err_ne)
          dsimp only at h2; split at h2
          · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; intro; rfl
          · exact absurd h2 r_err_ne
        · split at h
          · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; intro; rfl
          · exact absurd h r_err_ne
        · obtain ⟨⟨_, ρ1⟩, h1, h2⟩ := r_bind_ok h
          split at h2
          · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; exact ihe _ _ _ _ h1
          · exact absurd h2 r_err_ne
        · split at h
          · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; intro; rfl
          · exact absurd h r_err_ne
        · obtain ⟨v1, _, h2⟩ := r_bind_ok h
          split at h2
          · split at h2
            · simp only [CoreSem.typed] at h2; split at h2
              · simp only [Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; intro; rfl
              · exact absurd h2 r_err_ne
            · exact absurd h2 r_err_ne
          · exact absurd h2 r_err_ne
        · obtain ⟨⟨nv, ρ1⟩, h1, h2⟩ := r_bind_ok h
          obtain ⟨k, _, h3⟩ := r_bind_ok h2
          split at h3
          · split at h3
            · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3; rw [← h3.2]; exact ihe _ _ _ _ h1
            · exact absurd h3 r_err_ne
          · exact absurd h3 r_err_ne
        · rename_i x _ _
          cases hlu : ρ.lookup x with
          | none => rw [hlu] at h; exact absurd h r_err_ne
          | some vx =>
            cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
            rw [hlu] at h; obtain ⟨⟨val, ρ1⟩, h1, h2⟩ := r_bind_ok h
            dsimp only at h2; split at h2
            · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]
              intro y; rw [setVar_dom_eq (by rw [ihe _ _ _ _ h1 x, hlu]; rfl), ihe _ _ _ _ h1 y]
            · exact absurd h2 r_err_ne
        · rename_i x _ _
          cases hlu : ρ.lookup x with
          | none => rw [hlu] at h; exact absurd h r_err_ne
          | some vx =>
            cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
            rw [hlu] at h; obtain ⟨v2, _, h2⟩ := r_bind_ok h
            cases v2 <;> (try exact absurd h2 r_err_ne)
            dsimp only at h2; split at h2
            · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]
              exact setVar_dom_eq (by simp [hlu])
            · exact absurd h2 r_err_ne
        · rename_i x _ _
          cases hlu : ρ.lookup x with
          | none => rw [hlu] at h; exact absurd h r_err_ne
          | some vx =>
            cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
            rw [hlu] at h; obtain ⟨⟨nv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨k, _, h3⟩ := r_bind_ok h2
            simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h3; rw [← h3.2]
            intro y; rw [setVar_dom_eq (by rw [ihe _ _ _ _ h1 x, hlu]; rfl), ihe _ _ _ _ h1 y]
        · rename_i x _ _ _
          cases hlu : ρ.lookup x with
          | none => rw [hlu] at h; exact absurd h r_err_ne
          | some vx =>
            cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
            rw [hlu] at h; obtain ⟨⟨nv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨⟨fv, ρ2⟩, h3, h4⟩ := r_bind_ok h2
            obtain ⟨k, _, h5⟩ := r_bind_ok h4
            dsimp only at h5; split at h5
            · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h5; rw [← h5.2]
              intro y; rw [setVar_dom_eq (by rw [ihe _ _ _ _ h3 x, ihe _ _ _ _ h1 x, hlu]; rfl), ihe _ _ _ _ h3 y, ihe _ _ _ _ h1 y]
            · exact absurd h5 r_err_ne
        · rename_i x _ _ _
          cases hlu : ρ.lookup x with
          | none => rw [hlu] at h; exact absurd h r_err_ne
          | some vx =>
            cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
            rw [hlu] at h; obtain ⟨⟨nv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨⟨fv, ρ2⟩, h3, h4⟩ := r_bind_ok h2
            obtain ⟨k, _, h5⟩ := r_bind_ok h4
            dsimp only at h5; split at h5
            · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h5; rw [← h5.2]
              intro y; rw [setVar_dom_eq (by rw [ihe _ _ _ _ h3 x, ihe _ _ _ _ h1 x, hlu]; rfl), ihe _ _ _ _ h3 y, ihe _ _ _ _ h1 y]
            · exact absurd h5 r_err_ne
        · obtain ⟨_, _, h2⟩ := r_bind_ok h; simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; intro; rfl
        · rename_i x _ _ _
          cases hlu : ρ.lookup x with
          | none => rw [hlu] at h; exact absurd h r_err_ne
          | some vx =>
            cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
            rename_i ety xs
            rw [hlu] at h; obtain ⟨⟨iv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            obtain ⟨⟨jv, ρ2⟩, h3, h4⟩ := r_bind_ok h2
            obtain ⟨ii, _, h5⟩ := r_bind_ok h4
            obtain ⟨jj, _, h6⟩ := r_bind_ok h5
            cases hii : xs[ii]? <;> (try (rw [hii] at h6; exact absurd h6 r_trap_ne))
            cases hjj : xs[jj]? <;> (try (rw [hii, hjj] at h6; exact absurd h6 r_trap_ne))
            rw [hii, hjj] at h6; simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h6; rw [← h6.2]
            intro y; rw [setVar_dom_eq (by rw [ihe _ _ _ _ h3 x, ihe _ _ _ _ h1 x, hlu]; rfl), ihe _ _ _ _ h3 y, ihe _ _ _ _ h1 y]
        · rename_i x _ _
          cases hlu : ρ.lookup x with
          | none => rw [hlu] at h; exact absurd h r_err_ne
          | some vx =>
            cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
            rw [hlu] at h; obtain ⟨v2, _, h2⟩ := r_bind_ok h
            cases v2 <;> (try exact absurd h2 r_err_ne)
            dsimp only at h2; split at h2
            · split at h2
              · split at h2
                · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]; exact setVar_dom_eq (by simp [hlu])
                · exact absurd h2 r_err_ne
              · exact absurd h2 r_trap_ne
            · exact absurd h2 r_err_ne
        · rename_i x _ _
          cases hlu : ρ.lookup x with
          | none => rw [hlu] at h; exact absurd h r_err_ne
          | some vx =>
            cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
            rw [hlu] at h; obtain ⟨⟨fv, ρ1⟩, h1, h2⟩ := r_bind_ok h
            dsimp only at h2; split at h2
            · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2]
              intro y; rw [setVar_dom_eq (by rw [ihe _ _ _ _ h1 x, hlu]; rfl), ihe _ _ _ _ h1 y]
            · exact absurd h2 r_err_ne
        · exact absurd h r_err_ne
      | intrinsic _ _ _ | prim _ _ _ => exact absurd h r_err_ne
    refine ⟨he, ?_, ?_, ?_⟩
    · intro ρ es vs ρ' h
      cases es with
      | nil => simp only [CoreSem.evals, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; intro; rfl
      | cons e es =>
        simp only [CoreSem.evals] at h
        obtain ⟨⟨v, ρ1⟩, h1, h2⟩ := r_bind_ok h
        obtain ⟨⟨vs1, ρ2⟩, h3, h4⟩ := r_bind_ok h2
        simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h4; rw [← h4.2]
        intro y; rw [ihes _ _ _ _ h3 y, ihe _ _ _ _ h1 y]
    · intro ρ args vs ms ρ' h
      cases args with
      | nil =>
        simp only [CoreSem.evalArgsMut, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2.1, ← h.2.2]; exact ⟨fun _ => rfl, fun _ hm => by cases hm⟩
      | cons a as =>
        simp only [CoreSem.evalArgsMut] at h
        cases a with
        | val e | refTemp e =>
          obtain ⟨⟨v, ρ1⟩, h1, h2⟩ := r_bind_ok h
          obtain ⟨⟨vs1, ms1, ρ2⟩, h3, h4⟩ := r_bind_ok h2
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h4; rw [← h4.2.1, ← h4.2.2]
          obtain ⟨hd3, hm3⟩ := iham _ _ _ _ _ h3
          exact ⟨fun y => by rw [hd3 y, ihe _ _ _ _ h1 y], hm3⟩
        | ref pl =>
          obtain ⟨v, _, h2⟩ := r_bind_ok h
          obtain ⟨⟨vs1, ms1, ρ2⟩, h3, h4⟩ := r_bind_ok h2
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h4; rw [← h4.2.1, ← h4.2.2]
          exact iham _ _ _ _ _ h3
        | refMut pl =>
          cases pl with
          | var _ x _ =>
            dsimp only at h
            cases hlu : ρ.lookup x with
            | none => rw [hlu] at h; exact absurd h r_err_ne
            | some v =>
              rw [hlu] at h
              obtain ⟨⟨vs1, ms1, ρ2⟩, h3, h4⟩ := r_bind_ok h
              simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h4; rw [← h4.2.1, ← h4.2.2]
              obtain ⟨hd3, hm3⟩ := iham _ _ _ _ _ h3
              refine ⟨hd3, fun m hm => ?_⟩
              rcases List.mem_cons.1 hm with rfl | hm'
              · dsimp only; rw [hd3 x, hlu]; rfl
              · exact hm3 m hm'
          | index _ _ base i _ =>
            cases base with
            | var _ x _ =>
              dsimp only at h
              cases hlu : ρ.lookup x with
              | none => rw [hlu] at h; exact absurd h r_err_ne
              | some vx =>
                cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
                rename_i ety xs
                rw [hlu] at h
                obtain ⟨⟨iv, ρ1⟩, h1, h2⟩ := r_bind_ok h
                obtain ⟨k, _, h3⟩ := r_bind_ok h2
                cases hxk : xs[k]? with
                | none => rw [hxk] at h3; exact absurd h3 r_trap_ne
                | some v =>
                  rw [hxk] at h3; dsimp only at h3; split at h3
                  · obtain ⟨⟨vs1, ms1, ρ2⟩, h4, h5⟩ := r_bind_ok h3
                    simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq, Prod.mk.injEq] at h5; rw [← h5.2.1, ← h5.2.2]
                    obtain ⟨hd4, hm4⟩ := iham _ _ _ _ _ h4
                    refine ⟨fun y => by rw [hd4 y, ihe _ _ _ _ h1 y], fun m hm => ?_⟩
                    rcases List.mem_cons.1 hm with rfl | hm'
                    · dsimp only; rw [hd4 x, ihe _ _ _ _ h1 x, hlu]; rfl
                    · exact hm4 m hm'
                  · exact absurd h3 r_err_ne
            | _ => exact absurd h r_err_ne
          | _ => exact absurd h r_err_ne
    · intro ρ rs ρ' h
      cases rs with
      | nil => simp only [CoreSem.checkReqs, Clever.Kernel.CoreSem.R.ok.injEq] at h; subst h; intro; rfl
      | cons r rs =>
        simp only [CoreSem.checkReqs] at h
        obtain ⟨⟨v, ρ1⟩, h1, h2⟩ := r_bind_ok h
        cases v <;> (try exact absurd h2 r_err_ne)
        rename_i bv; cases bv
        · exact absurd h2 r_trap_ne
        · intro y; rw [ihcr _ _ _ h2 y, ihe _ _ _ _ h1 y]

theorem mem_lookup_isSome {β} : ∀ {l : List (String × β)} {p : String × β}, p ∈ l → (l.lookup p.1).isSome = true
  | [], _, h => nomatch h
  | q :: qs, p, h => by
    simp only [List.lookup]
    by_cases heq : p.1 = q.1
    · simp [heq]
    · have : (p.1 == q.1) = false := by simpa using heq
      rw [this]
      rcases List.mem_cons.1 h with rfl | h'
      · exact absurd rfl heq
      · exact mem_lookup_isSome h'

theorem bindArgs_dom_mem (x : String) : ∀ (ps : List Param) (vs : List DV) (acc : VEnv),
    ((CoreSem.bindArgs ps vs acc).lookup x).isSome = true →
    (acc.lookup x).isSome = true ∨ ∃ q ∈ ps, q.name = x
  | [], _, acc, h => .inl h
  | _ :: _, [], acc, h => .inl h
  | q :: qs, v :: vs, acc, h => by
    simp only [CoreSem.bindArgs] at h
    rcases bindArgs_dom_mem x qs vs (CoreSem.setVar acc q.name v) h with h1 | ⟨q', hq', hqn⟩
    · rw [lookup_setVar] at h1
      by_cases heq : x = q.name
      · exact .inr ⟨q, List.mem_cons_self, heq.symm⟩
      · simp only [heq, ↓reduceIte] at h1; exact .inl h1
    · exact .inr ⟨q', List.mem_cons_of_mem _ hq', hqn⟩

theorem readMutOuts_restore {p : Program} :
    ∀ {muts : List Param} {ρ0 ρ1 : VEnv},
    HasScope (muts.map (·.name)) ρ0 → HasScope (muts.map (·.name)) ρ1 →
    CoreSem.readMutOuts p (CoreSem.restore ρ0 ρ1) muts = CoreSem.readMutOuts p ρ1 muts
  | [], _, _, _, _ => rfl
  | q :: qs, ρ0, ρ1, h0, h1 => by
    have hq0 := h0 q.name (by simp)
    have hq1 := h1 q.name (by simp)
    have hqs0 : HasScope (qs.map (·.name)) ρ0 := fun x hx => h0 x (by simp [hx])
    have hqs1 : HasScope (qs.map (·.name)) ρ1 := fun x hx => h1 x (by simp [hx])
    simp only [CoreSem.readMutOuts, readMutOuts_restore hqs0 hqs1]
    cases hx0 : ρ0.lookup q.name with
    | none => rw [hx0] at hq0; cases hq0
    | some v0 =>
      cases hx1 : ρ1.lookup q.name with
      | none => rw [hx1] at hq1; cases hq1
      | some v1 => simp [restoreV_lookup, hx0, hx1]

theorem readMutOuts_length {p : Program} {ρ : VEnv} :
    ∀ {muts : List Param} {mvs : List DV},
    CoreSem.readMutOuts p ρ muts = some mvs → mvs.length = muts.length
  | [], _, h => by simp [CoreSem.readMutOuts] at h; subst h; rfl
  | q :: qs, mvs, h => by
    simp only [CoreSem.readMutOuts] at h
    cases hx : ρ.lookup q.name with
    | none => rw [hx] at h; cases h
    | some v =>
      cases hr : CoreSem.readMutOuts p ρ qs with
      | none => rw [hx, hr] at h; cases h
      | some vs =>
        rw [hx, hr] at h
        dsimp only at h
        split at h
        · cases h; simp [readMutOuts_length hr]
        · cases h

theorem readMutOuts_tyok {p : Program} {K : List CTy} {ρ : VEnv} :
    ∀ {muts : List Param} {Ts : List RTy} {mvs : List DV},
    Forall2 (fun (q : Param) T => ∀ v, CoreSem.hasTy p q.ty v = true → TyOK K T v) muts Ts →
    CoreSem.readMutOuts p ρ muts = some mvs →
    Forall2 (TyOK K) Ts mvs
  | [], [], _, _, h => by simp [CoreSem.readMutOuts] at h; subst h; trivial
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | q :: qs, T :: Ts, mvs, hty, h => by
    simp only [CoreSem.readMutOuts] at h
    cases hx : ρ.lookup q.name with
    | none => rw [hx] at h; cases h
    | some v =>
      cases hr : CoreSem.readMutOuts p ρ qs with
      | none => rw [hx, hr] at h; cases h
      | some vs =>
        rw [hx, hr] at h
        dsimp only at h
        split at h
        · rename_i htv
          cases h
          exact ⟨hty.1 v htv, readMutOuts_tyok hty.2 hr⟩
        · cases h

theorem tyOKs_tupleTy {K : List CTy} : ∀ {Ts : List RTy} {vs : List DV},
    Forall2 (TyOK K) Ts vs → TyOKs K (tupleTy Ts) vs
  | [], [], _ => trivial
  | [_], [_], h => h.1
  | T :: T' :: Ts, v :: v' :: vs, h => ⟨T, tupleTy (T' :: Ts), rfl, h.1, tyOKs_tupleTy h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h => h.2.elim

theorem mapM_lookupVar_ok : ∀ {xs : List String} {s s' : St} {vs : List TT},
    xs.mapM lookupVar s = .ok (vs, s') →
    s' = s ∧ Forall2 (fun x v => s.env.lookup x = some v) xs vs
  | [], _, _, _, h => by rw [List.mapM_nil] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, trivial⟩
  | x :: xs, s, s', vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, s1, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, hlu⟩ := lookupVar_ok h1
    obtain ⟨vs', s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨rfl, hrest⟩ := mapM_lookupVar_ok h3
    exact ⟨rfl, hlu, hrest⟩

theorem finalOf_ok {n : Nat} {cx : Ctx} {v : TT} {s s' : St} {fin : Tm}
    (h : finalOf n cx v s = .ok (fin, s')) :
    s' = s ∧
    (NC Tot s → cbelow s.fns.size v.tm = true → cbelow s.fns.size fin = true) ∧
    (∀ A, ev C A v.tm = .trap → ev C A fin = .trap) ∧
    (∀ K A ρ, EnvRel C K A ρ s.env →
      ∀ dv, Rel C K A dv v →
        match cx.self with
        | some f =>
          let mutPs := f.params.filter (·.mode == .refMut)
          cx.muts = mutPs.map (·.name) →
          match encFinal cx.prog K mutPs dv ρ with
          | some fv => ev C A fin = .ok fv
          | none => True
        | none => cx.muts = [] → ev C A fin = .ok (enc K dv)) := by
  cases n with
  | zero => simp only [finalOf] at h; exact absurd h tooDeep_ne
  | succ n =>
    simp only [finalOf] at h
    by_cases hm : cx.muts.isEmpty = true
    · simp only [hm, ite_true] at h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨rfl, fun _ hv => hv, fun _ ht => ht, fun K A ρ _ dv hdv => ?_⟩
      cases cx.self with
      | none => intro _; exact hdv.1
      | some f =>
        intro hcm
        have hme : (f.params.filter (·.mode == .refMut)).isEmpty = true := by
          have := List.isEmpty_iff.1 hm
          rw [hcm, List.map_eq_nil_iff] at this
          simp [this]
        simp [encFinal, hme, hdv.1]
    · simp only [hm, Bool.false_eq_true, ite_false] at h
      obtain ⟨ms, s1, hms, h2⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      obtain ⟨rfl, hlu⟩ := mapM_lookupVar_ok hms
      refine ⟨rfl, fun hN hv => ?_, fun A ht => ev_tupleTm_trap _ ⟨v.tm, List.mem_cons_self, ht⟩,
        fun K A ρ hρ dv hdv => ?_⟩
      · apply tupleTm_cb
        intro t ht
        simp only [List.mem_cons, List.mem_map] at ht
        rcases ht with rfl | ⟨w, hw, rfl⟩
        · exact hv
        · have hmem : ∃ x, s'.env.lookup x = some w := by
            clear hv hm hms h2 h
            generalize cx.muts = xs at hlu
            induction xs generalizing ms with
            | nil => cases ms with | nil => simp at hw | cons _ _ => exact hlu.elim
            | cons x xs ih =>
              cases ms with
              | nil => exact hlu.elim
              | cons u us =>
                simp only [List.mem_cons] at hw
                rcases hw with rfl | hw
                · exact ⟨x, hlu.1⟩
                · exact ih us hw hlu.2
          obtain ⟨x, hx⟩ := hmem
          exact hN.1 (x, w) (mem_of_lookup hx)
      · cases cx.self with
        | none => intro hnil; simp [hnil] at hm
        | some f =>
          intro hcm
          have hne : (f.params.filter (·.mode == .refMut)).isEmpty = false := by
            cases hme : (f.params.filter (·.mode == .refMut)).isEmpty
            · rfl
            · have := List.isEmpty_iff.1 hme
              simp [hcm, this] at hm
          simp only [encFinal, hne, Bool.false_eq_true, ite_false]
          cases hrm : CoreSem.readMutOuts cx.prog ρ (f.params.filter (·.mode == .refMut)) with
          | none => trivial
          | some mvs =>
            simp only [Option.map_some]
            have hrel : Forall2 (Rel C K A) mvs ms := by
              rw [hcm] at hlu
              clear hne hcm hm hms hdv h2 h
              generalize f.params.filter (·.mode == .refMut) = mp at hrm hlu
              induction mp generalizing ms mvs with
              | nil =>
                simp only [CoreSem.readMutOuts, Option.some.injEq] at hrm; subst hrm
                rw [List.map_nil] at hlu
                cases ms with | nil => trivial | cons _ _ => exact hlu.elim
              | cons q qs ih =>
                rw [List.map_cons] at hlu
                cases ms with
                | nil => exact hlu.elim
                | cons u us =>
                  simp only [CoreSem.readMutOuts] at hrm
                  cases hq : ρ.lookup q.name with
                  | none => rw [hq] at hrm; cases hrm
                  | some vq =>
                    cases hr : CoreSem.readMutOuts cx.prog ρ qs with
                    | none => rw [hq, hr] at hrm; cases hrm
                    | some vs =>
                      rw [hq, hr] at hrm
                      dsimp only at hrm
                      split at hrm
                      · cases hrm
                        have hru := hρ q.name
                        rw [hq, hlu.1] at hru
                        exact ⟨hru, ih us vs hr hlu.2⟩
                      · cases hrm
            have hrel' : Forall2 (Rel C K A) (dv :: mvs) (v :: ms) := ⟨hdv, hrel⟩
            have := tupleTm_ok hrel'
            simpa [encs] using this

theorem nodupStr_filter_aux {P : String × TT → Bool} :
    ∀ {l : List (String × TT)}, nodupStr (l.map (·.1)) = true → nodupStr ((l.filter P).map (·.1)) = true
  | [], _ => rfl
  | (x, t) :: rest, h => by
    simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, nodupStr_filter_aux h.2⟩
      cases hc : ((rest.filter P).map (·.1)).contains x with
      | false => rfl
      | true =>
        rw [List.contains_iff_mem, List.mem_map] at hc
        obtain ⟨q, hq, hq1⟩ := hc
        rw [List.mem_filter] at hq
        have : x ∈ rest.map (·.1) := List.mem_map.2 ⟨q, hq.1, hq1⟩
        rw [← List.contains_iff_mem] at this
        rw [this] at h; cases h.1
    · exact nodupStr_filter_aux h.2

theorem nodupEnv_bindVar {x : String} {v : TT} {s s' : St} {u : Unit}
    (h : bindVar x v s = .ok (u, s')) (hn : NodupEnv s) : NodupEnv s' := by
  have hs := bindVar_ok h; subst hs
  simp only [NodupEnv, List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, nodupStr_filter_aux hn⟩
  cases hc : ((s.env.filter (·.1 != x)).map (·.1)).contains x with
  | false => rfl
  | true =>
    rw [List.contains_iff_mem, List.mem_map] at hc
    obtain ⟨q, hq, hq1⟩ := hc
    rw [List.mem_filter] at hq
    simp [hq1] at hq

theorem mergeEnv_keys {c : Tm} {ea eb : List (String × TT)} :
    ∀ {saved res : List (String × TT)} {s s' : St},
    mergeEnv c ea eb saved s = .ok (res, s') → res.map (·.1) = saved.map (·.1)
  | [], _, _, _, h => by simp only [mergeEnv] at h; obtain ⟨rfl, -⟩ := pure_ok h; rfl
  | (x, v0) :: rest, res, s, s', h => by
    simp only [mergeEnv] at h
    obtain ⟨m, s1, -, h2⟩ := bind_ok h
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, -⟩ := pure_ok h4
    simp only [List.map_cons, mergeEnv_keys h3]

theorem foldArms_keys {saved : List (String × TT)} :
    ∀ {out : List (Tm × TT × List (String × TT) × Array Tm)}
      {last r : TT × List (String × TT) × Tm × Bool} {s s' : St},
    last.2.1.map (·.1) = saved.map (·.1) →
    foldArms saved out last s = .ok (r, s') → r.2.1.map (·.1) = saved.map (·.1)
  | [], _, _, _, _, hl, h => by simp only [foldArms] at h; obtain ⟨rfl, -⟩ := pure_ok h; exact hl
  | (c, v, eA, fA) :: rest, last, r, s, s', hl, h => by
    simp only [foldArms] at h
    obtain ⟨r1, s1, h1, h2⟩ := bind_ok h
    obtain ⟨res', s2, -, h3⟩ := bind_ok h2
    obtain ⟨envR', s3, hm, h4⟩ := bind_ok h3
    obtain ⟨rfl, -⟩ := pure_ok h4
    exact mergeEnv_keys hm

theorem mapM_nodupEnv {α β} {f : α → M β} {P : α → Bool}
    (hf : ∀ a, P a = true → ∀ s s' r, f a s = .ok (r, s') → NodupEnv s → NodupEnv s') :
    ∀ {l : List α} {s s' : St} {rs : List β}, l.all P = true →
    l.mapM f s = .ok (rs, s') → NodupEnv s → NodupEnv s'
  | [], _, _, _, _, h, hn => by rw [List.mapM_nil] at h; obtain ⟨-, rfl⟩ := pure_ok h; exact hn
  | a :: l, s, s', rs, hp, h, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [List.mapM_cons] at h
    obtain ⟨b, s1, h1, h2⟩ := bind_ok h
    obtain ⟨bs, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨-, rfl⟩ := pure_ok h4
    exact mapM_nodupEnv hf hp.2 h3 (hf a hp.1 s s1 b h1 hn)

theorem nodupEnv_assignPlace_var {n : Nat} {cx : Ctx} {t : CTy} {x : String} {m : BorrowMode} {v : TT}
    {s s' : St} {u : Unit} (h : assignPlace n cx (.var t x m) v s = .ok (u, s')) (hn : NodupEnv s) :
    NodupEnv s' := by
  cases n with
  | zero => simp only [assignPlace] at h; exact absurd h tooDeep_ne
  | succ n =>
    simp only [assignPlace] at h
    obtain ⟨_, s1, hr, hb⟩ := bind_ok h
    have hre := (record_fns hr).2.2.2.1
    exact nodupEnv_bindVar hb (by simp only [NodupEnv, hre]; exact hn)

theorem nodupEnv_frag {n : Nat} (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx} (hP : FragG cx.prog G) :
    ∀ k ≤ n + 1,
      (∀ e, fragE G e = true → ∀ s s' r, expr k cx e s = .ok (r, s') → NodupEnv s → NodupEnv s') ∧
      (∀ st, fragS G st = true → ∀ s s' u, stmt k cx st s = .ok (u, s') → NodupEnv s → NodupEnv s') := by
  intro k
  refine Nat.strongRecOn k fun k ihStrong hle => ?_
  cases k with
  | zero =>
    exact ⟨fun _ _ _ _ _ h => by simp only [expr] at h; exact absurd h tooDeep_ne,
           fun _ _ _ _ _ h => by simp only [stmt] at h; exact absurd h tooDeep_ne⟩
  | succ k =>
    have ihk : ∀ j ≤ k,
        (∀ e, fragE G e = true → ∀ s s' r, expr j cx e s = .ok (r, s') → NodupEnv s → NodupEnv s') ∧
        (∀ st, fragS G st = true → ∀ s s' u, stmt j cx st s = .ok (u, s') → NodupEnv s → NodupEnv s') :=
      fun j hj => ihStrong j (by omega) (by omega)
    obtain ⟨ihe, ihs⟩ := ihk k (Nat.le_refl _)
    have hlist : ∀ es, fragEs G es = true → ∀ s s' rs, es.mapM (expr k cx) s = .ok (rs, s') →
        NodupEnv s → NodupEnv s' := by
      intro es hf s s' rs h hn
      have hall : es.all (fragE G) = true := by
        clear h
        induction es with
        | nil => rfl
        | cons e es ih => simp only [fragEs, List.all_cons, Bool.and_eq_true] at hf ⊢; exact ⟨hf.1, ih hf.2⟩
      exact mapM_nodupEnv ihe hall h hn
    have hstms : ∀ ss, fragSs G ss = true → ∀ s s' u,
        (forIn ss PUnit.unit fun st _ => do stmt k cx st; pure (.yield ())) s = .ok (u, s') →
        NodupEnv s → NodupEnv s' := by
      intro ss
      induction ss with
      | nil => intro _ s s' u h hn; simp only [List.forIn_nil] at h; obtain ⟨-, rfl⟩ := pure_ok h; exact hn
      | cons st ss ihss =>
        intro hf s s' u h hn
        simp only [fragSs, Bool.and_eq_true] at hf
        simp only [List.forIn_cons] at h
        obtain ⟨_, s1, h1, h2⟩ := bind_ok h
        obtain ⟨_, s1a, h1a, h1b⟩ := bind_ok h1
        obtain ⟨hy, rfl⟩ := pure_ok h1b; cases hy
        exact ihss hf.2 s1 s' u h2 (ihs st hf.1 s s1 () h1a hn)
    have hle_h : ∀ {s s' : St} {T : RTy} {r : Nat × RTy}, listElem T s = .ok (r, s') → s' = s := by
      intro s s' T r h; simp only [listElem] at h
      cases T with
      | data d =>
        obtain ⟨st, s1, hg, h2⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok hg
        cases hds : s1.datas[d]? with
        | none => simp only [hds] at h2; exact absurd h2 throw_ne
        | some e =>
          simp only [hds] at h2
          cases e with
          | mk k cs =>
            cases k <;> (try exact absurd h2 throw_ne)
            cases cs <;> (try exact absurd h2 throw_ne)
            rename_i a b; cases a <;> (try exact absurd h2 throw_ne)
            cases b with
            | nil => dsimp only at h2; exact absurd h2 throw_ne
            | cons c dd =>
              cases dd with
              | cons _ _ => simp only at h2; exact absurd h2 throw_ne
              | nil =>
                cases c with
                | pair e1 e2 =>
                  cases e2 with
                  | data d' =>
                    by_cases heq : (d' == d) = true
                    · simp only [heq, ite_true] at h2; exact (pure_ok h2).2
                    · simp only [heq, Bool.false_eq_true, ite_false] at h2; exact absurd h2 throw_ne
                  | _ => dsimp only at h2; exact absurd h2 throw_ne
                | _ => dsimp only at h2; exact absurd h2 throw_ne
      | _ => exact absurd h throw_ne
    have hidx_e : ∀ {s s' : St} {v : TT} {t : Tm}, idx64 v s = .ok (t, s') → s' = s := by
      intro s s' v t h; unfold idx64 at h
      rcases v with ⟨tm, ty⟩
      cases ty with
      | bv w =>
        dsimp only at h
        by_cases hw : w = 64
        · subst hw; exact (pure_ok h).2
        · have h2 : (if w < 64 then pure (Tm.op1 (.cast 64) tm)
              else pure (Tm.assert (.bv 64) (.op2 (.cmp .ult) tm (.bvLit w (2 ^ 64))) (.op1 (.cast 64) tm)) : FromCore.M Tm) s = .ok (t, s') := by
            cases w with
            | zero => exact h
            | succ w' =>
              have : (w' + 1) ≠ 64 := hw
              simpa [this] using h
          by_cases hlt : w < 64
          · simp only [hlt, ite_true] at h2; exact (pure_ok h2).2
          · simp only [hlt, ite_false] at h2; exact (pure_ok h2).2
      | _ => exact absurd h throw_ne
    have hreg_e : ∀ {s s' : St} {nm : String} {arg ret : RTy} {body : Nat → Tm} {i : Nat},
        helperFn nm arg ret body s = .ok (i, s') → s'.env = s.env := by
      intro s s' nm arg ret body i h
      simp only [helperFn] at h
      obtain ⟨st, s1, hg, h2⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok hg
      cases hl : s1.helpers.lookup nm with
      | some j => simp only [hl] at h2; obtain ⟨-, rfl⟩ := pure_ok h2; rfl
      | none =>
        simp only [hl] at h2
        obtain ⟨st2, s2, hg2, h3⟩ := bind_ok h2; obtain ⟨rfl, rfl⟩ := get_ok hg2
        obtain ⟨_, s3, hm, h4⟩ := bind_ok h3
        obtain ⟨-, rfl⟩ := pure_ok h4
        rw [modify_ok hm]
    have hlen_e : ∀ {s s' : St} {d : Nat} {t r : Tm}, lenTm d t s = .ok (r, s') → s'.env = s.env := by
      intro s s' d t r h; simp only [lenTm, lenFn] at h
      obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := pure_ok h2; exact hreg_e h1
    have happ_e : ∀ {s s' : St} {d : Nat} {a b r : Tm}, appTm d a b s = .ok (r, s') → s'.env = s.env := by
      intro s s' d a b r h; simp only [appTm, appFn] at h
      obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := pure_ok h2; exact hreg_e h1
    have hget_e : ∀ {s s' : St} {d : Nat} {E : RTy} {i : Nat}, getFn d E s = .ok (i, s') → s'.env = s.env :=
      fun h => hreg_e h
    have hset_e : ∀ {s s' : St} {d : Nat} {E : RTy} {i : Nat}, setFn d E s = .ok (i, s') → s'.env = s.env :=
      fun h => hreg_e h
    have htake_e : ∀ {s s' : St} {d : Nat} {i : Nat}, takeFn d s = .ok (i, s') → s'.env = s.env :=
      fun h => hreg_e h
    have hrep_e : ∀ {s s' : St} {d : Nat} {E : RTy} {i : Nat}, repFn d E s = .ok (i, s') → s'.env = s.env :=
      fun h => hreg_e h
    refine ⟨?_, ?_⟩
    · intro e hf s s' r h hn
      cases e with
      | lit _ _ =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨T, s1, h1, h2⟩ := bind_ok h
        have he1 := (tyOf_q' h1).1
        cases T <;> first | exact absurd h2 refuse_ne | (obtain ⟨-, rfl⟩ := pure_ok h2; simp only [NodupEnv, he1]; exact hn)
      | boolLit _ _ | unit _ | unreachable _ | unwrapFail _ _ =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        first
        | (obtain ⟨-, rfl⟩ := pure_ok h; exact hn)
        | (obtain ⟨T, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := pure_ok h2; simp only [NodupEnv, (tyOf_q' h1).1]; exact hn)
      | var _ _ _ =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨rfl, -⟩ := lookupVar_ok h; exact hn
      | const _ x =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        cases hc : cx.prog.findConst? x with
        | none => simp [hc] at h; exact absurd h throw_ne
        | some c =>
          simp only [hc] at h
          obtain ⟨q, -⟩ := const_ok (C := C) hc h
          simp only [NodupEnv, q.1]; exact hn
      | unary _ op a =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨v, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe a hf s s1 v h1 hn
        cases op <;> cases hty : v.ty <;> simp only [hty] at h2 <;>
          first | exact absurd h2 refuse_ne | (obtain ⟨-, rfl⟩ := pure_ok h2; exact hn1)
      | binary _ _ op a b =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        simp only [fragE, Bool.and_eq_true] at hf
        obtain ⟨va, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe a hf.1.2 s s1 va h1 hn
        by_cases hoa : (op == .and || op == .or) = true
        · simp only [hoa, ite_true] at h2
          obtain ⟨x, s2, h3, h4⟩ := bind_ok h2
          obtain ⟨rfl, -, -⟩ := asBool_ok h3
          obtain ⟨sv, s2', h5, h6⟩ := bind_ok h4; obtain ⟨rfl, rfl⟩ := get_ok h5
          obtain ⟨_, s3, h7, h8⟩ := bind_ok h6; have := set_ok h7; subst this
          obtain ⟨vb, s4, h9, h10⟩ := bind_ok h8
          obtain ⟨y, s5, h11, h12⟩ := bind_ok h10
          obtain ⟨st5, s5', h13, h14⟩ := bind_ok h12; obtain ⟨rfl, rfl⟩ := get_ok h13
          by_cases hand : (op == .and) = true
          · simp only [hand, ite_true] at h14
            obtain ⟨env, s6, h15, h16⟩ := bind_ok h14
            obtain ⟨_, s7, h17, h18⟩ := bind_ok h16; have := set_ok h17; subst this
            obtain ⟨-, rfl⟩ := pure_ok h18
            simp only [NodupEnv, mergeEnv_keys h15]; exact hn1
          · simp only [hand, Bool.false_eq_true, ite_false] at h14
            obtain ⟨env, s6, h15, h16⟩ := bind_ok h14
            obtain ⟨_, s7, h17, h18⟩ := bind_ok h16; have := set_ok h17; subst this
            obtain ⟨-, rfl⟩ := pure_ok h18
            simp only [NodupEnv, mergeEnv_keys h15]; exact hn1
        · simp only [hoa, Bool.false_eq_true, ite_false] at h2
          obtain ⟨vb, s2, h3, h4⟩ := bind_ok h2
          have hn2 := ihe b hf.2 s1 s2 vb h3 hn1
          have hnao : op ≠ .and ∧ op ≠ .or :=
            ⟨fun h => hoa (by subst h; rfl), fun h => hoa (by subst h; rfl)⟩
          obtain ⟨rfl, -⟩ := binop_ok (C := C) (Tot := Tot) [] cx.prog .unit h4 hf.1.1 hnao
          exact hn2
      | cast t k a =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        simp only [fragE, Bool.and_eq_true, Bool.not_eq_true'] at hf
        obtain ⟨v, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe a hf.2 s s1 v h1 hn
        obtain ⟨T, s2, h3, h4⟩ := bind_ok h2
        have hn2 : NodupEnv s2 := by simp only [NodupEnv, (tyOf_q' h3).1]; exact hn1
        cases T with
        | bv tw =>
          cases k with
          | boolToUInt =>
            cases hty : v.ty <;> simp only [hty] at h4
            all_goals first | exact absurd h4 refuse_ne | (obtain ⟨-, rfl⟩ := pure_ok h4; exact hn2)
          | zext | trunc =>
            cases hty : v.ty <;> simp only [hty] at h4
            all_goals first | exact absurd h4 refuse_ne | (obtain ⟨-, rfl⟩ := pure_ok h4; exact hn2)
          | sext => simp [castOK] at hf
          | checked =>
            cases hty : v.ty <;> simp only [hty] at h4
            all_goals first
              | exact absurd h4 refuse_ne
              | (rename_i fw; simp only [hf.1.2, Bool.false_eq_true, ite_false] at h4
                 by_cases hlt : tw < fw
                 · simp only [hlt, ite_true] at h4; obtain ⟨-, rfl⟩ := pure_ok h4; exact hn2
                 · simp only [hlt, ite_false] at h4; obtain ⟨-, rfl⟩ := pure_ok h4; exact hn2)
        | _ => exact absurd h4 refuse_ne
      | ite _ c a b =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        simp only [fragE, Bool.and_eq_true] at hf
        obtain ⟨cv, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe c hf.1.1 s s1 cv h1 hn
        obtain ⟨ct, s2, h3, h4⟩ := bind_ok h2; obtain ⟨rfl, -, -⟩ := asBool_ok h3
        obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
        have hn3 : NodupEnv s3 := by simp only [NodupEnv, (record_fns h5).2.2.2.1]; exact hn1
        obtain ⟨sv, s3', h7, h8⟩ := bind_ok h6; obtain ⟨rfl, rfl⟩ := get_ok h7
        obtain ⟨_, s4, h9, h10⟩ := bind_ok h8
        obtain ⟨va, s5, h11, h12⟩ := bind_ok h10
        obtain ⟨sa, s5', h13, h14⟩ := bind_ok h12
        obtain ⟨_, s6, h15, h16⟩ := bind_ok h14
        obtain ⟨vb, s7, h17, h18⟩ := bind_ok h16
        obtain ⟨sb, s7', h19, h20⟩ := bind_ok h18
        obtain ⟨env, s8, h21, h22⟩ := bind_ok h20
        obtain ⟨_, s9, h23, h24⟩ := bind_ok h22; have := set_ok h23; subst this
        obtain ⟨rfl, -⟩ := mkIte_ok h24
        simp only [NodupEnv, mergeEnv_keys h21]; exact hn3
      | block _ ss br =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        simp only [fragE, Bool.and_eq_true] at hf
        obtain ⟨sv, s0, h1, h2⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok h1
        obtain ⟨_, s1, h3, h4⟩ := bind_ok h2
        obtain ⟨v, s2, h5, h6⟩ := bind_ok h4
        obtain ⟨_, s3, h7, h8⟩ := bind_ok h6; have := modify_ok h7; subst this
        obtain ⟨-, rfl⟩ := pure_ok h8
        have hk : (s0.env.map fun x => (x.1, (s2.env.lookup x.1).getD x.2)).map (·.1) = s0.env.map (·.1) := by
          simp [List.map_map, Function.comp_def]
        simp only [NodupEnv, hk]; exact hn
      | tuple _ es | record _ _ es =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
        have hn1 := hlist es hf s s1 vs h1 hn
        obtain ⟨T, s2, h3, h4⟩ := bind_ok h2
        obtain ⟨-, rfl⟩ := pure_ok h4
        simp only [NodupEnv, (tyOf_q' h3).1]; exact hn1
      | construct _ _ es =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨T, s1, h1, h2⟩ := bind_ok h
        have hn1 : NodupEnv s1 := by simp only [NodupEnv, (tyOf_q' h1).1]; exact hn
        cases T with
        | data d =>
          obtain ⟨vs, s2, h3, h4⟩ := bind_ok h2
          obtain ⟨-, rfl⟩ := pure_ok h4
          exact hlist es hf s1 s' vs h3 hn1
        | _ => exact absurd h2 throw_ne
      | field _ a r _ i =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨v, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe a hf s s1 v h1 hn
        obtain ⟨ar, s2, h3, h4⟩ := bind_ok h2
        have hs2 : s2 = s1 := by
          simp only [recordArity] at h3
          cases hfd : cx.prog.findData? r with
          | none => simp only [hfd] at h3; exact absurd h3 throw_ne
          | some _ => simp only [hfd] at h3; exact (pure_ok h3).2
        subst hs2
        obtain ⟨T, s3, h5, h6⟩ := bind_ok h4
        obtain ⟨-, rfl⟩ := pure_ok h6
        simp only [NodupEnv, (tyOf_q' h5).1]; exact hn1
      | variantField _ a v _ =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨av, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe a hf s s1 av h1 hn
        obtain ⟨ar, s2, h3, h4⟩ := bind_ok h2
        have hs2 : s2 = s1 := by
          simp only [variantArity] at h3
          cases hed : RecordEnv.enumDef? cx.prog.datas a.ty with
          | none => simp only [hed] at h3; exact absurd h3 throw_ne
          | some dd =>
            simp only [hed] at h3
            cases hv : dd.variants[v]? with
            | none => simp only [hv] at h3; exact absurd h3 throw_ne
            | some _ => simp only [hv] at h3; exact (pure_ok h3).2
        subst hs2
        obtain ⟨T, s3, h5, h6⟩ := bind_ok h4
        obtain ⟨-, rfl⟩ := pure_ok h6
        simp only [NodupEnv, (tyOf_q' h5).1]; exact hn1
      | arrayLit _ es =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨T, s1, h1, h2⟩ := bind_ok h
        have hn1 : NodupEnv s1 := by simp only [NodupEnv, (tyOf_q' h1).1]; exact hn
        obtain ⟨p1, s2, h3, h4⟩ := bind_ok h2; have hs2 := hle_h h3; subst hs2
        obtain ⟨vs, s3, h5, h6⟩ := bind_ok h4
        obtain ⟨-, rfl⟩ := pure_ok h6
        exact hlist es hf s2 s' vs h5 hn1
      | arrayRepeat _ a _ =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨T, s1, h1, h2⟩ := bind_ok h
        have hn1 : NodupEnv s1 := by simp only [NodupEnv, (tyOf_q' h1).1]; exact hn
        obtain ⟨p1, s2, h3, h4⟩ := bind_ok h2; have hs2 := hle_h h3; subst hs2
        obtain ⟨v, s3, h5, h6⟩ := bind_ok h4
        have hn3 := ihe a hf s2 s3 v h5 hn1
        obtain ⟨fi, s4, h7, h8⟩ := bind_ok h6
        obtain ⟨-, rfl⟩ := pure_ok h8
        simp only [NodupEnv, hrep_e h7]; exact hn3
      | index _ _ a i _ =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        simp only [fragE, Bool.and_eq_true] at hf
        obtain ⟨va, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe a hf.1 s s1 va h1 hn
        obtain ⟨vi, s2, h3, h4⟩ := bind_ok h2
        have hn2 := ihe i hf.2 s1 s2 vi h3 hn1
        obtain ⟨p1, s3, h5, h6⟩ := bind_ok h4; have hs3 := hle_h h5; subst hs3
        obtain ⟨_, s3t, h5t, h6t⟩ := bind_ok h6
        have hn3t : NodupEnv s3t := by simp only [NodupEnv, (tyOf_q' h5t).1]; exact hn2
        obtain ⟨fi, s4, h7, h8⟩ := bind_ok h6t
        obtain ⟨ix, s5, h9, h10⟩ := bind_ok h8; have hs5 := hidx_e h9; subst hs5
        obtain ⟨-, rfl⟩ := pure_ok h10
        simp only [NodupEnv, hget_e h7]; exact hn3t
      | ofPlace _ pl =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        obtain ⟨q, -, -⟩ := place_ok (C := C) k cx pl hf s s' r h
        simp only [NodupEnv, q.1]; exact hn
      | cases _ sc arms d =>
        simp only [expr, Bool.false_eq_true, ite_false] at h
        simp only [fragE, Bool.and_eq_true] at hf
        obtain ⟨sv, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe sc hf.1.1.1.1 s s1 sv h1 hn
        obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
        have hn2 : NodupEnv s2 := by simp only [NodupEnv, (record_fns h3).2.2.2.1]; exact hn1
        obtain ⟨T, s3, h5, h6⟩ := bind_ok h4
        have hn3 : NodupEnv s3 := by simp only [NodupEnv, (tyOf_q' h5).1]; exact hn2
        obtain ⟨sv3, s3', h7, h8⟩ := bind_ok h6; obtain ⟨rfl, rfl⟩ := get_ok h7
        obtain ⟨out, s4, h9, h10⟩ := bind_ok h8
        cases d with
        | none =>
          obtain ⟨last, s5, h11, h12⟩ := bind_ok h10; obtain ⟨rfl, rfl⟩ := pure_ok h11
          obtain ⟨rf, s6, h13, h14⟩ := bind_ok h12
          obtain ⟨_, s7, h15, h16⟩ := bind_ok h14; have := modify_ok h15; subst this
          obtain ⟨-, rfl⟩ := pure_ok h16
          simp only [NodupEnv, foldArms_keys (saved := s3'.env) rfl h13]; exact hn3
        | some de =>
          obtain ⟨_, s4a, h11, h12⟩ := bind_ok h10
          obtain ⟨vd, sd, h13, h14⟩ := bind_ok h12
          obtain ⟨std, sd', h15, h16⟩ := bind_ok h14; obtain ⟨rfl, rfl⟩ := get_ok h15
          obtain ⟨last, sd'', h17, h18⟩ := bind_ok h16; obtain ⟨rfl, rfl⟩ := pure_ok h17
          obtain ⟨rf, s6, h19, h20⟩ := bind_ok h18
          obtain ⟨_, s7, h21, h22⟩ := bind_ok h20; have := modify_ok h21; subst this
          obtain ⟨-, rfl⟩ := pure_ok h22
          cases out with
          | nil =>
            cases arms with
            | nil => simp at hf
            | cons a arms' =>
              cases a
              simp only [armsE] at h9
              obtain ⟨_, _, _, h9a⟩ := bind_ok h9
              obtain ⟨_, _, _, h9b⟩ := bind_ok h9a
              obtain ⟨_, _, _, h9c⟩ := bind_ok h9b
              obtain ⟨_, _, _, h9d⟩ := bind_ok h9c
              obtain ⟨hnil, -⟩ := pure_ok h9d; cases hnil
          | cons e rest =>
            obtain ⟨c, v, eA, fA⟩ := e
            simp only [foldArms] at h19
            obtain ⟨r1, s6a, _, h19b⟩ := bind_ok h19
            obtain ⟨res', s6b, _, h19c⟩ := bind_ok h19b
            obtain ⟨envR', s6c, hm, h19d⟩ := bind_ok h19c
            obtain ⟨rfl, -⟩ := pure_ok h19d
            simp only [NodupEnv, mergeEnv_keys hm]; exact hn3
      | call t pos g args =>
        simp only [expr] at h
        simp only [fragE, Bool.and_eq_true] at hf
        obtain ⟨st0, s0, hg0, h1⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok hg0
        cases hm : s0.memo.lookup (.call t pos g args) with
        | some x => simp only [hm] at h1; obtain ⟨rfl, -⟩ := lookupVar_ok h1; exact hn
        | none =>
          simp only [hm] at h1
          cases k with
          | zero => simp only [call] at h1; exact absurd h1 tooDeep_ne
          | succ k1 =>
            simp only [call] at h1
            obtain ⟨f, hfp, -, hff⟩ := hP g hf.1
            simp only [hfp] at h1
            obtain ⟨raw, s2, hraw, h2⟩ := bind_ok h1
            cases k1 with
            | zero => simp only [callRaw] at hraw; exact absurd hraw tooDeep_ne
            | succ k2 =>
              simp only [callRaw, hfp] at hraw
              obtain ⟨acc, s1, hargs, hraw2⟩ := bind_ok hraw
              have hstep_eq : acc.2.1 = [] ∧ NodupEnv s1 := by
                have := args_ok (ih k2 (by omega)) hP args hf.2 ([], [], []) s0 s1 acc hargs
                obtain ⟨vals, hacc, -, -, -, -⟩ := this
                refine ⟨by rw [hacc], ?_⟩
                suffices ∀ as, fragArgs G as = true → ∀ acc0 s0 s1 acc1,
                    (forIn as acc0 (argStep k2 cx) : FromCore.M _) s0 = .ok (acc1, s1) → NodupEnv s0 → NodupEnv s1 from
                  this args hf.2 ([], [], []) s0 s1 acc hargs hn
                intro as
                induction as with
                | nil => intro _ _ _ _ _ h hn0; simp only [List.forIn_nil] at h; obtain ⟨-, rfl⟩ := pure_ok h; exact hn0
                | cons a as iha =>
                  intro hfa acc0 sa sb acc1 h hn0
                  simp only [fragArgs, Bool.and_eq_true] at hfa
                  simp only [List.forIn_cons] at h
                  obtain ⟨acc', sc, h1a, h2a⟩ := bind_ok h
                  have hstep' : ∃ acc'', acc' = .yield acc'' ∧ NodupEnv sc := by
                    cases a with
                    | val e | refTemp e =>
                      simp only [argStep] at h1a
                      obtain ⟨x, sx, hx, hp⟩ := bind_ok h1a
                      obtain ⟨rfl, rfl⟩ := pure_ok hp
                      exact ⟨_, rfl, (ihk k2 (by omega)).1 e hfa.1 sa sc x hx hn0⟩
                    | ref pl =>
                      simp only [argStep] at h1a
                      obtain ⟨x, sx, hx, hp⟩ := bind_ok h1a
                      obtain ⟨rfl, rfl⟩ := pure_ok hp
                      obtain ⟨q, -, -⟩ := place_ok (C := C) k2 cx pl hfa.1 sa sc x hx
                      exact ⟨_, rfl, by simp only [NodupEnv, q.1]; exact hn0⟩
                    | refMut _ => simp [fragArg] at hfa
                  obtain ⟨acc'', rfl, hn'⟩ := hstep'
                  exact iha hfa.2 acc'' sc sb acc1 h2a hn'
              obtain ⟨hmuts_nil, hn1⟩ := hstep_eq
              obtain ⟨i, s2a, hfi, hraw3⟩ := bind_ok hraw2
              obtain ⟨-, he2, -, -, -⟩ := (ih k2 (by omega)).f cx g hP hf.1 s1 s2a i hfi
              obtain ⟨st2a, s2b, hg2a, hraw4⟩ := bind_ok hraw3; obtain ⟨rfl, rfl⟩ := get_ok hg2a
              cases hfn_i : s2b.fns[i]? with
              | none => simp only [hfn_i] at hraw4; obtain ⟨_, _, ht, _⟩ := bind_ok hraw4; exact absurd ht throw_ne
              | some e_i =>
                simp only [hfn_i] at hraw4
                obtain ⟨ret, s2c, hret, hraw5⟩ := bind_ok hraw4
                obtain ⟨rfl, rfl⟩ := pure_ok hret
                simp only [fragFn, Bool.and_eq_true] at hff
                have hdec : f.decreases.isEmpty = true := hff.1.1.1.1.1.1.2
                have hraw_eq : raw.2.1 = [] ∧ s2 = s2c := by
                  cases hself : cx.self with
                  | none => simp only [hself] at hraw5; obtain ⟨rfl, rfl⟩ := pure_ok hraw5; exact ⟨hmuts_nil, rfl⟩
                  | some _ =>
                    simp only [hself, hdec, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at hraw5
                    obtain ⟨rfl, rfl⟩ := pure_ok hraw5; exact ⟨hmuts_nil, rfl⟩
                rw [hraw_eq.1, hraw_eq.2] at h2
                simp only [List.isEmpty_nil, ite_true] at h2
                obtain ⟨-, rfl⟩ := pure_ok h2
                simp only [NodupEnv, he2]; exact hn1
      | sliceOp t _ op pls args checked =>
        simp only [fragE] at hf
        unfold fragSliceOp at hf
        split at hf
        · -- bufShare
          rename_i pl
          simp only [expr, Bool.false_eq_true, ite_false] at h
          obtain ⟨q, -, -⟩ := place_ok (C := C) k cx pl hf s s' r h
          simp only [NodupEnv, q.1]; exact hn
        · -- len
          rename_i pl
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE, List.flatMap_nil, List.find?_nil] at h
          obtain ⟨b, s1, h1, h2⟩ := bind_ok h
          obtain ⟨q, -, -⟩ := place_ok (C := C) k1 cx pl hf s s1 b h1
          obtain ⟨p1, s2, h3, h4⟩ := bind_ok h2; have := hle_h h3; subst this
          obtain ⟨lt, s3, h5, h6⟩ := bind_ok h4
          obtain ⟨-, rfl⟩ := pure_ok h6
          simp only [NodupEnv, hlen_e h5, q.1]; exact hn
        · -- bufNew
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE, List.flatMap_nil, List.find?_nil] at h
          obtain ⟨lt, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := pure_ok h2
          obtain ⟨T, sa, ha, hb⟩ := bind_ok h1; obtain ⟨p1, sb, hc, hd⟩ := bind_ok hb; have := hle_h hc; subst this; obtain ⟨-, rfl⟩ := pure_ok hd
          simp only [NodupEnv, (tyOf_q' ha).1]; exact hn
        · -- bufWithCap
          rename_i e
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE] at h
          cases hfind : ([e].flatMap exprWrites).find? ([].flatMap fun pl => readLocals (.ofPlace t pl)).contains with
          | some _ => simp only [hfind] at h; obtain ⟨_, _, hrf, _⟩ := bind_ok h; exact absurd hrf refuse_ne
          | none =>
            simp only [hfind] at h
            obtain ⟨x, s1, h1, h2⟩ := bind_ok h
            have hn1 := (ihk k1 (by omega)).1 e hf s s1 x h1 hn
            obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
            obtain ⟨lt, s3, h5, h6⟩ := bind_ok h4; obtain ⟨-, rfl⟩ := pure_ok h6
            obtain ⟨T, sa, ha, hb⟩ := bind_ok h5; obtain ⟨p1, sb, hc, hd⟩ := bind_ok hb; have := hle_h hc; subst this; obtain ⟨-, rfl⟩ := pure_ok hd
            simp only [NodupEnv, (tyOf_q' ha).1, (record_fns h3).2.2.2.1]; exact hn1
        · -- bufLit
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE, List.flatMap_nil, List.find?_nil] at h
          obtain ⟨lt, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := pure_ok h2
          obtain ⟨T, sa, ha, hb⟩ := bind_ok h1; obtain ⟨p1, sb, hc, hd⟩ := bind_ok hb; have := hle_h hc; subst this; obtain ⟨-, rfl⟩ := pure_ok hd
          simp only [NodupEnv, (tyOf_q' ha).1]; exact hn
        · -- bufOfSlice
          rename_i pl
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE, List.flatMap_nil, List.find?_nil] at h
          obtain ⟨b, s1, h1, h2⟩ := bind_ok h
          obtain ⟨q, -, -⟩ := place_ok (C := C) k1 cx pl hf s s1 b h1
          obtain ⟨lt, s2, h3, h4⟩ := bind_ok h2; obtain ⟨-, rfl⟩ := pure_ok h4
          obtain ⟨T, sa, ha, hb⟩ := bind_ok h3; obtain ⟨p1, sb, hc, hd⟩ := bind_ok hb; have := hle_h hc; subst this; obtain ⟨-, rfl⟩ := pure_ok hd
          simp only [NodupEnv, (tyOf_q' ha).1, q.1]; exact hn
        · -- bufZeros
          rename_i e
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE] at h
          cases hfind : ([e].flatMap exprWrites).find? ([].flatMap fun pl => readLocals (.ofPlace t pl)).contains with
          | some _ => simp only [hfind] at h; obtain ⟨_, _, hrf, _⟩ := bind_ok h; exact absurd hrf refuse_ne
          | none =>
            simp only [hfind] at h
            obtain ⟨x, s1, h1, h2⟩ := bind_ok h
            have hn1 := (ihk k1 (by omega)).1 e hf s s1 x h1 hn
            obtain ⟨lt, s2, h3, h4⟩ := bind_ok h2
            have hn2 : NodupEnv s2 := by
              obtain ⟨T, sa, ha, hb⟩ := bind_ok h3; obtain ⟨p1, sb, hc, hd⟩ := bind_ok hb; have := hle_h hc; subst this; obtain ⟨-, rfl⟩ := pure_ok hd
              simp only [NodupEnv, (tyOf_q' ha).1]; exact hn1
            cases htye : lt.2.2 <;> simp only [htye] at h4
            all_goals first
              | (obtain ⟨_, _, hrf, _⟩ := bind_ok h4; exact absurd hrf refuse_ne)
              | (obtain ⟨z, s3, h5, h6⟩ := bind_ok h4
                 obtain ⟨rfl, rfl⟩ := pure_ok h5
                 obtain ⟨rf, s4, h7, h8⟩ := bind_ok h6
                 obtain ⟨ix, s5, h9, h10⟩ := bind_ok h8; have := hidx_e h9; subst this
                 obtain ⟨-, rfl⟩ := pure_ok h10
                 simp only [NodupEnv, hrep_e h7]; exact hn2)
        · -- bufPush
          rename_i t1 x1 m1 v
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE] at h
          cases hfind : ([v].flatMap exprWrites).find? ([Place.var t1 x1 m1].flatMap fun pl => readLocals (.ofPlace t pl)).contains with
          | some _ => simp only [hfind] at h; obtain ⟨_, _, hrf, _⟩ := bind_ok h; exact absurd hrf refuse_ne
          | none =>
            simp only [hfind] at h
            obtain ⟨b, s1, h1, h2⟩ := bind_ok h
            obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx (.var t1 x1 m1) rfl s s1 b h1
            obtain ⟨x, s2, h3, h4⟩ := bind_ok h2
            have hn2 := (ihk k1 (by omega)).1 v hf s1 s2 x h3 (by simp only [NodupEnv, q1.1]; exact hn)
            obtain ⟨p1, s3, h5, h6⟩ := bind_ok h4; have := hle_h h5; subst this
            obtain ⟨ap, s4, h7, h8⟩ := bind_ok h6
            obtain ⟨_, s5, h9, h10⟩ := bind_ok h8; obtain ⟨-, rfl⟩ := pure_ok h10
            exact nodupEnv_assignPlace_var h9 (by simp only [NodupEnv, happ_e h7]; exact hn2)
        · -- bufAppend
          rename_i t1 x1 m1 pl2
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE, List.flatMap_nil, List.find?_nil] at h
          obtain ⟨b, s1, h1, h2⟩ := bind_ok h
          obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx (.var t1 x1 m1) rfl s s1 b h1
          obtain ⟨c, s2, h3, h4⟩ := bind_ok h2
          obtain ⟨q2, -, -⟩ := place_ok (C := C) k1 cx pl2 hf s1 s2 c h3
          obtain ⟨p1, s3, h5, h6⟩ := bind_ok h4; have := hle_h h5; subst this
          obtain ⟨ap, s4, h7, h8⟩ := bind_ok h6
          obtain ⟨_, s5, h9, h10⟩ := bind_ok h8; obtain ⟨-, rfl⟩ := pure_ok h10
          exact nodupEnv_assignPlace_var h9 (by simp only [NodupEnv, happ_e h7, q2.1, q1.1]; exact hn)
        · -- bufTruncate
          rename_i t1 x1 m1 ne
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE] at h
          cases hfind : ([ne].flatMap exprWrites).find? ([Place.var t1 x1 m1].flatMap fun pl => readLocals (.ofPlace t pl)).contains with
          | some _ => simp only [hfind] at h; obtain ⟨_, _, hrf, _⟩ := bind_ok h; exact absurd hrf refuse_ne
          | none =>
            simp only [hfind] at h
            obtain ⟨b, s1, h1, h2⟩ := bind_ok h
            obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx (.var t1 x1 m1) rfl s s1 b h1
            obtain ⟨xv, s2, h3, h4⟩ := bind_ok h2
            have hn2 := (ihk k1 (by omega)).1 ne hf s1 s2 xv h3 (by simp only [NodupEnv, q1.1]; exact hn)
            obtain ⟨p1, s3, h5, h6⟩ := bind_ok h4; have := hle_h h5; subst this
            obtain ⟨tf, s4, h7, h8⟩ := bind_ok h6
            obtain ⟨ix, s5, h9, h10⟩ := bind_ok h8; have := hidx_e h9; subst this
            obtain ⟨_, s6, h11, h12⟩ := bind_ok h10; obtain ⟨-, rfl⟩ := pure_ok h12
            exact nodupEnv_assignPlace_var h11 (by simp only [NodupEnv, htake_e h7]; exact hn2)
        · -- bufResize
          rename_i t1 x1 m1 ne fe
          simp only [Bool.and_eq_true] at hf
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE] at h
          cases hfind : ([ne, fe].flatMap exprWrites).find? ([Place.var t1 x1 m1].flatMap fun pl => readLocals (.ofPlace t pl)).contains with
          | some _ => simp only [hfind] at h; obtain ⟨_, _, hrf, _⟩ := bind_ok h; exact absurd hrf refuse_ne
          | none =>
            simp only [hfind] at h
            obtain ⟨b, s1, h1, h2⟩ := bind_ok h
            obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx (.var t1 x1 m1) rfl s s1 b h1
            obtain ⟨xv, s2, h3, h4⟩ := bind_ok h2
            have hn2 := (ihk k1 (by omega)).1 ne hf.1 s1 s2 xv h3 (by simp only [NodupEnv, q1.1]; exact hn)
            obtain ⟨fv, s3, h5, h6⟩ := bind_ok h4
            have hn3 := (ihk k1 (by omega)).1 fe hf.2 s2 s3 fv h5 hn2
            obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
            obtain ⟨p1, s5, h9, h10⟩ := bind_ok h8; have := hle_h h9; subst this
            obtain ⟨nn, s6, h11, h12⟩ := bind_ok h10; have := hidx_e h11; subst this
            obtain ⟨l, s7, h13, h14⟩ := bind_ok h12
            obtain ⟨rf, s8, h15, h16⟩ := bind_ok h14
            obtain ⟨gr, s9, h17, h18⟩ := bind_ok h16
            obtain ⟨tf, s10, h19, h20⟩ := bind_ok h18
            obtain ⟨_, s11, h21, h22⟩ := bind_ok h20; obtain ⟨-, rfl⟩ := pure_ok h22
            exact nodupEnv_assignPlace_var h21
              (by simp only [NodupEnv, htake_e h19, happ_e h17, hrep_e h15, hlen_e h13, (record_fns h7).2.2.2.1]; exact hn3)
        · -- bufResizeUninit
          rename_i t1 x1 m1 ne fe
          simp only [Bool.and_eq_true] at hf
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE] at h
          cases hfind : ([ne, fe].flatMap exprWrites).find? ([Place.var t1 x1 m1].flatMap fun pl => readLocals (.ofPlace t pl)).contains with
          | some _ => simp only [hfind] at h; obtain ⟨_, _, hrf, _⟩ := bind_ok h; exact absurd hrf refuse_ne
          | none =>
            simp only [hfind] at h
            obtain ⟨b, s1, h1, h2⟩ := bind_ok h
            obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx (.var t1 x1 m1) rfl s s1 b h1
            obtain ⟨xv, s2, h3, h4⟩ := bind_ok h2
            have hn2 := (ihk k1 (by omega)).1 ne hf.1 s1 s2 xv h3 (by simp only [NodupEnv, q1.1]; exact hn)
            obtain ⟨fv, s3, h5, h6⟩ := bind_ok h4
            have hn3 := (ihk k1 (by omega)).1 fe hf.2 s2 s3 fv h5 hn2
            obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
            obtain ⟨p1, s5, h9, h10⟩ := bind_ok h8; have := hle_h h9; subst this
            obtain ⟨nn, s6, h11, h12⟩ := bind_ok h10; have := hidx_e h11; subst this
            obtain ⟨l, s7, h13, h14⟩ := bind_ok h12
            obtain ⟨rf, s8, h15, h16⟩ := bind_ok h14
            obtain ⟨gr, s9, h17, h18⟩ := bind_ok h16
            obtain ⟨tf, s10, h19, h20⟩ := bind_ok h18
            obtain ⟨_, s11, h21, h22⟩ := bind_ok h20; obtain ⟨-, rfl⟩ := pure_ok h22
            exact nodupEnv_assignPlace_var h21
              (by simp only [NodupEnv, htake_e h19, happ_e h17, hrep_e h15, hlen_e h13, (record_fns h7).2.2.2.1]; exact hn3)
        · -- bufSwap 0 args
          rename_i pl
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE, List.flatMap_nil, List.find?_nil] at h
          obtain ⟨b, s1, h1, h2⟩ := bind_ok h
          obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx pl hf s s1 b h1
          obtain ⟨_, s2, h3, h4⟩ := bind_ok h2; obtain ⟨-, rfl⟩ := pure_ok h4
          simp only [NodupEnv, (record_fns h3).2.2.2.1, q1.1]; exact hn
        · -- bufSwap 2 args
          rename_i t1 x1 m1 ie je
          simp only [Bool.and_eq_true] at hf
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE] at h
          cases hfind : ([ie, je].flatMap exprWrites).find? ([Place.var t1 x1 m1].flatMap fun pl => readLocals (.ofPlace t pl)).contains with
          | some _ => simp only [hfind] at h; obtain ⟨_, _, hrf, _⟩ := bind_ok h; exact absurd hrf refuse_ne
          | none =>
            simp only [hfind] at h
            obtain ⟨b, s1, h1, h2⟩ := bind_ok h
            obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx (.var t1 x1 m1) rfl s s1 b h1
            obtain ⟨iv, s2, h3, h4⟩ := bind_ok h2
            have hn2 := (ihk k1 (by omega)).1 ie hf.1 s1 s2 iv h3 (by simp only [NodupEnv, q1.1]; exact hn)
            obtain ⟨jv, s3, h5, h6⟩ := bind_ok h4
            have hn3 := (ihk k1 (by omega)).1 je hf.2 s2 s3 jv h5 hn2
            obtain ⟨p1, s4, h7, h8⟩ := bind_ok h6; have := hle_h h7; subst this
            obtain ⟨ii, s5, h9, h10⟩ := bind_ok h8; have := hidx_e h9; subst this
            obtain ⟨jj, s6, h11, h12⟩ := bind_ok h10; have := hidx_e h11; subst this
            obtain ⟨gf1, s7, h13, h14⟩ := bind_ok h12
            obtain ⟨gf2, s8, h15, h16⟩ := bind_ok h14
            obtain ⟨sf1, s9, h17, h18⟩ := bind_ok h16
            obtain ⟨sf2, s10, h19, h20⟩ := bind_ok h18
            obtain ⟨_, s11, h21, h22⟩ := bind_ok h20; obtain ⟨-, rfl⟩ := pure_ok h22
            exact nodupEnv_assignPlace_var h21
              (by simp only [NodupEnv, hset_e h19, hset_e h17, hget_e h15, hget_e h13]; exact hn3)
        · -- copyFrom
          rename_i t1 x1 m1 pl2
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE, List.flatMap_nil, List.find?_nil] at h
          obtain ⟨a, s1, h1, h2⟩ := bind_ok h
          obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx (.var t1 x1 m1) rfl s s1 a h1
          obtain ⟨b, s2, h3, h4⟩ := bind_ok h2
          obtain ⟨q2, -, -⟩ := place_ok (C := C) k1 cx pl2 hf s1 s2 b h3
          obtain ⟨p1, s3, h5, h6⟩ := bind_ok h4; have := hle_h h5; subst this
          obtain ⟨la, s4, h7, h8⟩ := bind_ok h6
          obtain ⟨lb, s5, h9, h10⟩ := bind_ok h8
          obtain ⟨_, s6, h11, h12⟩ := bind_ok h10
          obtain ⟨-, rfl⟩ := pure_ok h12
          exact nodupEnv_assignPlace_var h11 (by simp only [NodupEnv, hlen_e h9, hlen_e h7, q2.1, q1.1]; exact hn)
        · -- fill
          rename_i t1 x1 m1 v
          simp only [expr, Bool.false_eq_true, ite_false] at h
          cases k with | zero => exact absurd h tooDeep_ne | succ k1 =>
          simp only [sliceOpE] at h
          cases hfind : ([v].flatMap exprWrites).find? ([Place.var t1 x1 m1].flatMap fun pl => readLocals (.ofPlace t pl)).contains with
          | some _ => simp only [hfind] at h; obtain ⟨_, _, hrf, _⟩ := bind_ok h; exact absurd hrf refuse_ne
          | none =>
            simp only [hfind] at h
            obtain ⟨a, s1, h1, h2⟩ := bind_ok h
            obtain ⟨q1, -, -⟩ := place_ok (C := C) k1 cx (.var t1 x1 m1) rfl s s1 a h1
            obtain ⟨xv, s2, h3, h4⟩ := bind_ok h2
            have hn2 := (ihk k1 (by omega)).1 v hf s1 s2 xv h3 (by simp only [NodupEnv, q1.1]; exact hn)
            obtain ⟨p1, s3, h5, h6⟩ := bind_ok h4; have := hle_h h5; subst this
            obtain ⟨rf, s4, h7, h8⟩ := bind_ok h6
            obtain ⟨la, s5, h9, h10⟩ := bind_ok h8
            obtain ⟨_, s6, h11, h12⟩ := bind_ok h10
            obtain ⟨-, rfl⟩ := pure_ok h12
            exact nodupEnv_assignPlace_var h11 (by simp only [NodupEnv, hlen_e h9, hrep_e h7]; exact hn2)
        · cases hf
      | _ => simp [fragE] at hf
    · intro st hf s s' u h hn
      simp only [stmt] at h
      cases st with
      | «let» _ x _ _ e =>
        obtain ⟨v, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe e hf s s1 v h1 hn
        obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
        exact nodupEnv_bindVar h4 (by simp only [NodupEnv, (record_fns h3).2.2.2.1]; exact hn1)
      | expr _ e =>
        obtain ⟨v, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe e hf s s1 v h1 hn
        simp only [NodupEnv, (record_fns h2).2.2.2.1]; exact hn1
      | assign _ pl e =>
        cases pl with
        | var t x m =>
          obtain ⟨v, s1, h1, h2⟩ := bind_ok h
          exact nodupEnv_assignPlace_var h2 (ihe e hf s s1 v h1 hn)
        | index _ _ b i _ =>
          cases b with
          | var _ x _ =>
            simp only [fragS, Bool.and_eq_true] at hf
            obtain ⟨⟨cur, pp, idxs⟩, s1, h1, h2⟩ := bind_ok h
            cases k with
            | zero => simp only [evalMutPlace] at h1; exact absurd h1 tooDeep_ne
            | succ k1 =>
              simp only [evalMutPlace] at h1
              obtain ⟨⟨b0, bp, idxs0⟩, s1a, h1a, h1b⟩ := bind_ok h1
              have hpp0 : bp = .var x ∧ s1a = s := by
                cases k1 with
                | zero => simp only [evalMutPlace] at h1a; exact absurd h1a tooDeep_ne
                | succ _ =>
                  simp only [evalMutPlace] at h1a
                  obtain ⟨bv, sx, hlu, hp⟩ := bind_ok h1a
                  obtain ⟨rfl, -⟩ := lookupVar_ok hlu
                  obtain ⟨hmk, rfl⟩ := pure_ok hp
                  exact ⟨by injection hmk; rename_i h; injection h, rfl⟩
              obtain ⟨rfl, rfl⟩ := hpp0
              obtain ⟨iv, s1b, h1c, h1d⟩ := bind_ok h1b
              have hn1b := (ihk k1 (by omega)).1 i hf.1 s1a s1b iv h1c hn
              obtain ⟨p1, s1c, h1e, h1f⟩ := bind_ok h1d; have := hle_h h1e; subst this
              obtain ⟨ii, s1d, h1g, h1h⟩ := bind_ok h1f; have := hidx_e h1g; subst this
              obtain ⟨gf, s1e, h1i, h1j⟩ := bind_ok h1h
              obtain ⟨hmk2, rfl⟩ := pure_ok h1j
              have hpp_eq : pp = .index (.var x) idxs0.length := by
                have := congrArg (fun z => z.2.1) hmk2; simpa using this
              subst hpp_eq
              have hn1 : NodupEnv s1 := by simp only [NodupEnv, hget_e h1i]; exact hn1b
              obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
              have hn2 : NodupEnv s2 := by simp only [NodupEnv, (record_fns h3).2.2.2.1]; exact hn1
              obtain ⟨v, s3, h5, h6⟩ := bind_ok h4
              have hn3 := ihe e hf.2 s2 s3 v h5 hn2
              simp only [assignPlacePath, readPlacePath] at h6
              obtain ⟨bv, s4, h7, h8⟩ := bind_ok h6; obtain ⟨rfl, -⟩ := lookupVar_ok h7
              obtain ⟨p2, s5, h9, h10⟩ := bind_ok h8; have := hle_h h9; subst this
              obtain ⟨sf1, s6, h11, h12⟩ := bind_ok h10
              obtain ⟨_, s7, h13, h14⟩ := bind_ok h12
              exact nodupEnv_bindVar h14 (by simp only [NodupEnv, (record_fns h13).2.2.2.1, hset_e h11]; exact hn3)
          | _ => simp [fragS] at hf
        | _ => simp [fragS] at hf
      | letTuple _ ns e =>
        obtain ⟨v, s1, h1, h2⟩ := bind_ok h
        have hn1 := ihe e hf s s1 v h1 hn
        obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
        have hn2 : NodupEnv s2 := by simp only [NodupEnv, (record_fns h3).2.2.2.1]; exact hn1
        obtain ⟨_, s2a, h4a, h4b⟩ := bind_ok h4
        obtain ⟨-, rfl⟩ := pure_ok h4b
        suffices ∀ (l : List ((Option String × CTy) × Nat)) (ts : List RTy) s0 s1 u,
            (forIn l PUnit.unit (fun (x : (Option String × CTy) × Nat) (_ : PUnit) => do
              if let some nm := x.1.1 then bindVar nm ⟨proj ns.length x.2 v.tm, ts.getD x.2 .unit⟩
              pure (.yield PUnit.unit)) : FromCore.M PUnit) s0 = .ok (u, s1) → NodupEnv s0 → NodupEnv s1 from
          this (ns.zipIdx 0) _ s2 s' () h4a hn2
        intro l ts
        induction l with
        | nil => intro _ _ _ h hn0; simp only [List.forIn_nil] at h; obtain ⟨-, rfl⟩ := pure_ok h; exact hn0
        | cons p l ihl =>
          intro sa sb ub h hn0
          simp only [List.forIn_cons] at h
          obtain ⟨st, sc, h1a, h2a⟩ := bind_ok h
          have hstep : st = .yield () ∧ NodupEnv sc := by
            cases hp : p.1.1 with
            | none => simp only [hp] at h1a; obtain ⟨rfl, rfl⟩ := pure_ok h1a; exact ⟨rfl, hn0⟩
            | some x =>
              simp only [hp] at h1a
              obtain ⟨_, sc', h1b, h1c⟩ := bind_ok h1a
              obtain ⟨rfl, rfl⟩ := pure_ok h1c
              exact ⟨rfl, nodupEnv_bindVar h1b hn0⟩
          rw [hstep.1] at h2a
          exact ihl sc sb ub h2a hstep.2
      | forRange _ x w lo hi body =>
        cases lo with
        | lit _ a =>
          cases hi with
          | lit _ b =>
            simp only [fragS, Bool.and_eq_true, decide_eq_true_eq] at hf
            by_cases hgt : b > a + 64
            · omega
            · simp only [hgt, ite_false] at h
              obtain ⟨sv, s0, h1, h2⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok h1
              obtain ⟨_, s1, h3, h4⟩ := bind_ok h2
              have := modify_ok h4; subst this
              have hk : (s0.env.map fun p => (p.1, (s1.env.lookup p.1).getD p.2)).map (·.1) = s0.env.map (·.1) := by
                simp [List.map_map, Function.comp_def]
              simp only [NodupEnv, hk]; exact hn
          | _ => cases hf
        | _ => cases hf
      | ret _ _ | brk _ | «while» _ _ _ _ | forChunks _ _ _ _ _ => cases hf

theorem requires_nodupEnv {n : Nat} (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx} (hP : FragG cx.prog G) :
    ∀ (rs : List Requires), rs.all (fun r => fragE G r.clause) = true →
    ∀ s s' u,
      (forIn rs PUnit.unit (fun r _ => do
        let c ← expr n cx r.clause
        pushEff (.assert .bool (← asBool c) .tt)
        pure (ForInStep.yield PUnit.unit)) : FromCore.M PUnit) s = .ok (u, s') →
      NodupEnv s → NodupEnv s'
  | [], _, _, _, _, h, hn => by simp only [List.forIn_nil] at h; obtain ⟨-, rfl⟩ := pure_ok h; exact hn
  | r :: rs, hr, s, s', u, h, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simp only [List.forIn_cons] at h
    obtain ⟨st, s1, h1, h2⟩ := bind_ok h
    obtain ⟨c, s2, h3, h4⟩ := bind_ok h1
    obtain ⟨ct, s3, h5, h6⟩ := bind_ok h4; obtain ⟨rfl, -, -⟩ := asBool_ok h5
    obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
    have hs4 := pushEff_ok h7
    obtain ⟨hst, hs1⟩ := pure_ok h8
    rw [hst, hs1] at h2
    have hn2 := (nodupEnv_frag ih hP n (Nat.le_succ _)).1 r.clause hr.1 s s3 c h3 hn
    exact requires_nodupEnv ih hP rs hr.2 s4 s' u h2 (by rw [hs4]; exact hn2)

theorem pf_fnIndex {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx} {g : String} :
    PF1 C Tot sf G (n + 1) cx g := by
  intro hP hg s s' i h
  simp only [fnIndex] at h
  obtain ⟨st0, s0, hg0, h1⟩ := bind_ok h
  obtain ⟨hst0, hs0⟩ := get_ok hg0; rw [hst0, hs0] at h1
  cases hlu : s.userFns.lookup g with
  | some j =>
    simp only [hlu] at h1
    obtain ⟨hi, hs'⟩ := pure_ok h1; subst hi hs'
    exact ⟨KF.refl _, rfl, rfl, GS.refl _, hlu⟩
  | none =>
    simp only [hlu] at h1
    obtain ⟨f, hfp, hfn, hff⟩ := hP g hg
    simp only [fragFn, Bool.and_eq_true, Bool.not_eq_true'] at hff
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hex, hsu⟩, hdec⟩, hinv⟩, hntot⟩, hnd⟩, hndolp⟩, hreq0⟩, hbod⟩ := hff
    have hreq : f.requires.all (fun r => fragE G r.clause) = true := by
      rw [List.all_eq_true] at hreq0 ⊢
      intro r hr; exact ((Bool.and_eq_true _ _).mp (hreq0 r hr)).1
    cases hfb : f.body with
    | none => simp [hfb] at hbod
    | some body =>
      simp only [hfb, Bool.and_eq_true] at hbod
      obtain ⟨⟨hbod_ke, hbod_ndol⟩, hbod_dir⟩ := hbod
      simp only [hfp, hex, hsu, hfb, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
        ite_false] at h1
      obtain ⟨ptys, s1, hptys, h2⟩ := bind_ok h1
      have q1 : TyQ s s1 := (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
        (fun q s b s' h => ⟨tyOf_q' h, trivial⟩) hptys).1
      obtain ⟨ret0, s2, hret0, h3⟩ := bind_ok h2
      have q2 : TyQ s1 s2 := tyOf_q' hret0
      let muts := f.params.filter (·.mode == .refMut)
      obtain ⟨mutTys, s2m, hmutTys, h3m⟩ := bind_ok h3
      have q2m : TyQ s2 s2m := (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
        (fun q s b s' h => ⟨tyOf_q' h, trivial⟩) hmutTys).1
      have q12 : TyQ s s2m := (q1.trans q2).trans q2m
      let ret := if muts.isEmpty then ret0 else tupleTy (ret0 :: mutTys)
      obtain ⟨st2, s2', hg2, h4⟩ := bind_ok h3m
      obtain ⟨hst2, hs2'⟩ := get_ok hg2; rw [hst2, hs2'] at h4
      obtain ⟨_, s3, hmod3, h5⟩ := bind_ok h4
      have hs3 := modify_ok hmod3; subst hs3
      obtain ⟨outer, s3', hg3, h6⟩ := bind_ok h5
      obtain ⟨hout, hs3'⟩ := get_ok hg3; rw [hout, hs3'] at h6
      obtain ⟨_, s4, hset4, h7⟩ := bind_ok h6
      have hs4 := set_ok hset4; subst hs4
      let idx := s2m.fns.size
      let arg := tupleTy ptys
      let penv : List (String × TT) :=
        ((f.params.zip ptys).zipIdx).map fun ((q, T), j) => (q.name, ⟨proj f.params.length j (.var 0), T⟩)
      let cx' : Ctx := { cx with self := some f, selfEnv := penv, muts := muts.map (·.name), finalTy := ret }
      let sA0 : St := { s2m with fns := s2m.fns.push (g, { arg, ret, body := .trap ret }),
                                 userFns := (g, idx) :: s2m.userFns }
      let sA : St := { sA0 with env := penv, eff := #[], memo := [] }
      have hidx : idx = s.fns.size := congrArg Array.size q12.2.2.1.1
      have hdA : DExt s sA := q12.step.dext
      have hszA : s.fns.size < sA.fns.size := by simp [sA, sA0, q12.2.2.1.1]
      have hsameA : ∀ j, j < s.fns.size → sA.fns[j]? = s.fns[j]? := by
        intro j hj; simp [sA, sA0, Array.getElem?_push, q12.2.2.1.1, hj, Nat.ne_of_lt hj]
      have husersA : ∀ g' j, s.userFns.lookup g' = some j → sA.userFns.lookup g' = some j := by
        intro g' j hg'
        have hne : g' ≠ g := by intro he; subst he; rw [hlu] at hg'; cases hg'
        have hb : (g' == g) = false := by simpa using hne
        simp [sA, sA0, List.lookup_cons, hb, q12.2.2.1.2.1, hg']
      have hhelpA : ∃ l, sA.helpers = l ++ s.helpers ∧ ∀ e ∈ l, s.fns.size ≤ e.2 ∧ e.2 < sA.fns.size :=
        ⟨[], by simp [sA, sA0, q12.2.2.1.2.2.1]⟩
      have hunameA : ∀ g' j, sA.userFns.lookup g' = some j →
          s.userFns.lookup g' = some j ∨ (sA.fns[j]?).map (·.1) = some g' := by
        intro g' j hg'
        simp only [sA, sA0, List.lookup_cons] at hg'
        by_cases he : g' = g
        · subst he; simp at hg'; subst hg'; right; simp [sA, sA0, idx]
        · have hb : (g' == g) = false := by simpa using he
          simp only [hb, q12.2.2.1.2.1] at hg'; exact .inl hg'
      have hcertA : ∀ j ∈ sA.cert, j ∈ s.cert ∨ (s.fns.size ≤ j ∧ j < sA.fns.size) :=
        fun j hj => .inl (by simpa [sA, sA0, q12.2.2.1.2.2.2.1] using hj)
      have hufreshA : ∀ g' j, sA.userFns.lookup g' = some j →
          s.userFns.lookup g' = some j ∨ s.fns.size ≤ j := by
        intro g' j hg'
        simp only [sA, sA0, List.lookup_cons] at hg'
        by_cases he : g' = g
        · subst he; simp at hg'; subst hg'; exact .inr (by omega)
        · have hb : (g' == g) = false := by simpa using he
          simp only [hb, q12.2.2.1.2.1] at hg'; exact .inl hg'
      have hlen_ptys : f.params.length = ptys.length :=
        Forall2.length (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
          (fun _ _ _ _ h => ⟨tyOf_q' h, trivial⟩) hptys).2
      have hpenv_keys : penv.map (·.1) = f.params.map (·.name) := by
        have aux : ∀ (ps : List Param) (ts : List RTy) (k : Nat), ps.length = ts.length →
            (((ps.zip ts).zipIdx k).map fun ((q, T), j) => (q.name, (⟨proj f.params.length j (.var 0), T⟩ : TT))).map (·.1) =
            ps.map (·.name) := by
          intro ps; induction ps with
          | nil => intro ts k h; cases ts <;> simp at h ⊢
          | cons p ps ih => intro ts k h; cases ts with | nil => simp at h | cons t ts =>
            simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, ih ts (k + 1) (by simpa using h)]
        exact aux f.params ptys 0 hlen_ptys
      have hndA : NodupEnv sA := by simp only [NodupEnv, sA, hpenv_keys]; exact hnd
      have hncA : ∀ (O : List Nat) (sE : St) (K : List CTy), GQ Tot sf O sA sE K → NC Tot sA := by
        intro O sE K hqB
        refine ⟨fun p hp => ?_, by simp [sA], by simp [sA], hqB.hw⟩
        simp only [sA, penv, List.mem_map] at hp
        obtain ⟨_, -, rfl⟩ := hp
        exact proj_cb _ _ _ _ rfl
      -- Shared proof for the CPS translation branch (`cps { cx' with share := bsh }`)
      have cps_ok : ∀ (bsh : Bool) (bodyTm : Tm) (direct : Bool) (inner : St) (sR sE : St),
          (forIn f.requires PUnit.unit (fun r _ => do
            let c ← expr n { cx' with share := bsh } r.clause
            pushEff (.assert .bool (← asBool c) .tt)
            pure (.yield PUnit.unit)) : FromCore.M PUnit) sA = .ok ((), sR) →
          exprK n { cx' with share := bsh } { resTy := ret, ret := some emit } body
            (fun v => do emit (← finalOf n { cx' with share := bsh } v)) sR = .ok (bodyTm, sE) →
          direct = false →
          inner = { sE with cert := sA.cert, memo := sA.memo } →
          extendsSt sA inner = true →
          KF sA inner ∧
          GS C Tot sf cx.prog s
            ({ inner with
                env := sA0.env, eff := sA0.eff, memo := sA0.memo,
                fns := inner.fns.set! idx (g, { arg, ret, body := bodyTm }),
                cert := if direct then idx :: inner.cert else inner.cert } : St) := by
        intro bsh bodyTm direct inner sR sE hreqM hexprK hdir hinner hextSt
        subst hdir; subst hinner
        let cx_c : Ctx := { cx' with share := bsh }
        have kfBody : KF sA { sE with cert := sA.cert, memo := sA.memo } := extendsSt_kf hextSt rfl
        obtain ⟨stR, ncR, gsR, outR⟩ :=
          requires_ok (cx := cx_c) (ih n (Nat.le_refl _)) hP f.requires hreq sA sR () hreqM
        have hndR : NodupEnv sR := requires_nodupEnv (cx := cx_c) ih hP f.requires hreq sA sR () hreqM hndA
        have hcx_c : CtxOK cx_c := ⟨fun f' hf' => by
          simp only [cx_c, cx', Option.some.injEq] at hf'; subst hf'; exact ⟨hdec, hinv, rfl⟩,
          fun h => by simp [cx_c, cx'] at h⟩
        let kC : K := { resTy := ret, ret := some emit }
        let kvC : TT → M Tm := fun v => do emit (← finalOf n cx_c v)
        have hkStruct : KStruct C Tot sf cx_c kC :=
          ⟨fun kr hkr fin s0 s1 t0 h0 => by
             simp only [kC, Option.some.injEq] at hkr; subst hkr
             obtain ⟨rfl, hs1⟩ := emit_ok h0; subst hs1
             exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl, rfl,
               fun A hf => by rw [ev_seqs, hf]; rfl,
               fun A ht => by rw [ev_seqs]; split <;> (first | exact ht | rfl)⟩,
           fun _ h => by cases h⟩
        have hkvStruct : KvStruct C Tot sf cx_c kvC := by
          intro v s0 s1 t0 h0
          obtain ⟨fin, s0a, hfin, hemit⟩ := bind_ok h0
          obtain ⟨rfl, -, hfin_tr, -⟩ := finalOf_ok (C := C) (Tot := Tot) hfin
          obtain ⟨rfl, hs1⟩ := emit_ok hemit; subst hs1
          exact ⟨KF.of_eq rfl rfl rfl, GS.of_eq rfl,
            fun A hf => by rw [ev_seqs, hf]; rfl,
            fun A _ _ _ ht _ => by rw [ev_seqs]; split <;> (first | exact hfin_tr A ht | rfl)⟩
        obtain ⟨kfE, gsE, trapE, outE⟩ := (ih n (Nat.le_refl _)).ek cx_c body hP hcx_c hbod_ke hbod_ndol
          kC kvC sR sE bodyTm hkStruct hkvStruct hexprK
        refine ⟨kfBody, fun K O hq hdok hhok hgood => ?_⟩
        have kfA : KF s sA := ⟨hdA, ⟨Nat.le_of_lt hszA, hsameA, husersA, hhelpA, hunameA,
          hcertA, by simp [sA, hq.mem], hufreshA⟩⟩
        have hAi : ({ sE with cert := sA.cert, memo := sA.memo } : St).fns[s.fns.size]? =
            some (g, { arg, ret, body := .trap ret }) := by
          rw [kfBody.fns.same s.fns.size hszA]; simp only [sA, sA0, ← hidx, idx, Array.getElem?_push_size]
        have hqBodyM : GQ Tot sf (s.fns.size :: O) sA { sE with cert := sA.cert, memo := sA.memo } K :=
          hq.frame (X := (g, { arg, ret, body := bodyTm }))
            kfA hszA kfBody (by simp [hidx]) rfl rfl rfl (by simp) (by rw [hAi]; rfl)
        have hqBody : GQ Tot sf (s.fns.size :: O) sA sE K :=
          ⟨hqBodyM.open_lt,
           ⟨hqBodyM.ext.size, hqBodyM.ext.same, hqBodyM.ext.head, hqBodyM.ext.users,
            hqBodyM.ext.helpers, hqBodyM.ext.dsame⟩,
           hqBodyM.kpre, hqBodyM.tp, hqBodyM.un, hqBodyM.hw, hqBodyM.mem⟩
        have hgA : Good C sf cx.prog K (s.fns.size :: O) sA := by
          intro g' j hgi hO m hc
          simp only [List.mem_cons, not_or] at hO
          simp only [sA, sA0, List.lookup_cons] at hgi
          by_cases heg : g' = g
          · subst heg; simp at hgi; exact absurd (hgi.symm.trans hidx) hO.1
          · have hb : (g' == g) = false := by simpa using heg
            simp only [hb, q12.2.2.1.2.1] at hgi
            exact hgood g' j hgi hO.2 m (hc.of_fp kfA.fns)
        have hgE : Good C sf cx.prog K (s.fns.size :: O) sE :=
          GS.transK stR.kf kfE gsR gsE K (s.fns.size :: O) hqBody hdok hhok hgA
        intro g' j hgi hO m hc
        have hcE : CallOK C sf cx.prog K m sE := hc
        by_cases hji : j = s.fns.size
        · subst hji
          have heg : g' = g := by
            rcases (stR.kf.trans kfE).fns.ufresh g' s.fns.size hgi with h1 | h1
            · simp only [sA, sA0, List.lookup_cons] at h1
              by_cases he : g' = g
              · exact he
              · have hb : (g' == g) = false := by simpa using he
                simp only [hb, q12.2.2.1.2.1] at h1
                exact absurd (hq.user_lt h1) (Nat.lt_irrefl _)
            · omega
          subst g'
          intro vs
          simp only [CoreSem.callFnMut, hfp, hex, hsu, hdec, Bool.not_true, Bool.false_or, hfb]
          by_cases hbad : (f.params.length != vs.length || !CoreSem.hasTys cx.prog (f.params.map (·.ty)) vs) = true
          · simp [hbad]
          · simp only [hbad, Bool.false_eq_true, ite_false]
            have htyvs : CoreSem.hasTys cx.prog (f.params.map (·.ty)) vs = true := by
              cases ht : CoreSem.hasTys cx.prog (f.params.map (·.ty)) vs
              · simp [ht] at hbad
              · rfl
            have hiE : s.fns.size < sE.fns.size := Nat.lt_of_lt_of_le hszA (stR.kf.trans kfE).fns.size
            have hsf_i : sf.fns[s.fns.size]? = some (g, { arg, ret, body := bodyTm }) := by
              rw [hq.ext.same s.fns.size (by simp [hiE]) hO]
              simp [hidx, Array.getElem?_setIfInBounds, hiE]
            have hretOf : retOf sf s.fns.size = ret := by simp [retOf, hsf_i]
            let A' : Env := fun _ => tupV (encs K vs)
            have hunf : C s.fns.size (tupV (encs K vs)) = ev C A' bodyTm := by
              rw [Unf.unf (C := C) (sf := sf), hsf_i]
            have hKA : KPre sA K := KPre.of_kf (stR.kf.trans kfE) hqBody.kpre
            have hK2m : KPre s2m K := hKA
            have hK2 : KPre s2 K := KPre.of_step q2m.step hK2m
            have hK1 : KPre s1 K := KPre.of_step q2.step hK2
            have hρ0 : EnvRel C K A' (CoreSem.bindArgs f.params vs []) sA.env :=
              bindArgs_penv rfl hnd (mapM_tyOf_tyok hptys hK1) htyvs
            have hsc0 : HasScope cx_c.muts (CoreSem.bindArgs f.params vs []) := by
              apply HasScope.of_envRel hρ0
              intro x hx
              simp only [cx_c, cx', muts, List.mem_map, List.mem_filter] at hx
              obtain ⟨q, ⟨hqm, -⟩, rfl⟩ := hx
              have hmem : q.name ∈ sA.env.map (·.1) := by
                rw [show sA.env = penv from rfl, hpenv_keys]; exact List.mem_map.2 ⟨q, hqm, rfl⟩
              rw [List.mem_map] at hmem
              obtain ⟨⟨y, ty⟩, hym, hy1⟩ := hmem
              dsimp only at hy1; subst hy1
              have : ∀ (l : List (String × TT)) (x : String), (∃ t, (x, t) ∈ l) → (l.lookup x).isSome = true := by
                intro l x; induction l with
                | nil => rintro ⟨_, h⟩; cases h
                | cons hd tl ihl =>
                  rcases hd with ⟨h1, h2⟩
                  rintro ⟨t0, ht⟩
                  simp only [List.lookup_cons]
                  by_cases he : x = h1
                  · simp [he]
                  · have hb : (x == h1) = false := by simpa using he
                    simp only [hb]
                    simp only [List.mem_cons] at ht
                    rcases ht with h1' | h1'
                    · exact absurd (congrArg Prod.fst h1') he
                    · exact ihl ⟨t0, h1'⟩
              exact this sA.env q.name ⟨ty, hym⟩
            have hGP_Body : GP C Tot sf cx.prog (s.fns.size :: O) sA sE K m :=
              GP.mk hqBody hcE hdok hhok
            have hGP_R : GP C Tot sf cx.prog (s.fns.size :: O) sA sR K m :=
              hGP_Body.sub (KF.refl sA) kfE
            have oR := outR K A' m (CoreSem.bindArgs f.params vs []) (s.fns.size :: O)
              (hncA _ _ _ hqBody) hGP_R hρ0 (by simp [sA, allOk])
            let RFin : DV → VEnv → Res → Prop := fun dv ρ2 x =>
              match encFinal cx.prog K muts dv ρ2 with
              | some fv => x = .ok fv
              | none => True
            have hkSem : KSem C Tot sf cx_c K m kC [] RFin (fun _ _ => False) := by
              refine ⟨fun kr hkr fin s0 s1 t0 h0 A0 O0 _ _ _ ht dv ρ2 => ?_,
                (fun _ h => by cases h),
                fun dv ρ1 ρ2 x hlu hr => ?_,
                fun _ _ _ _ hf => hf.elim,
                fun _ f0 hf0 dv ρ2 x hnone => ?_⟩
              · simp only [kC, Option.some.injEq] at hkr; subst hkr
                obtain ⟨rfl, -⟩ := emit_ok h0
                simp only [cx_c, cx', RFin, muts]
                cases henc : encFinal cx.prog K (f.params.filter (·.mode == .refMut)) dv ρ2 with
                | none => trivial
                | some fv => intro hfin; rw [ev_seqs, ht]; exact hfin
              · simp only [RFin, encFinal] at hr ⊢
                by_cases hm : muts.isEmpty = true
                · simp only [hm, ite_true] at hr ⊢; exact hr
                · simp only [hm, ite_false] at hr ⊢
                  have hrm_eq : ∀ (ps : List Param), (∀ q ∈ ps, ρ1.lookup q.name = ρ2.lookup q.name) →
                      CoreSem.readMutOuts cx.prog ρ1 ps = CoreSem.readMutOuts cx.prog ρ2 ps := by
                    intro ps
                    induction ps with
                    | nil => intro _; rfl
                    | cons q qs ihP =>
                      intro hq
                      simp only [CoreSem.readMutOuts, hq q (by simp), ihP (fun q' hq' => hq q' (by simp [hq']))]
                  rw [← hrm_eq muts (fun q hq => hlu q.name (by
                    have h1 : q.name ∈ muts.map (·.name) := List.mem_map.2 ⟨q, hq, rfl⟩
                    simpa [cx_c, cx', muts] using h1))]
                  exact hr
              · simp only [cx_c, cx', Option.some.injEq] at hf0; subst hf0
                dsimp only [cx_c, cx'] at hnone
                simp only [RFin, muts, hnone]
            have hkvSem : KvSem C Tot sf cx_c K m sR.fns.size kvC RFin := by
              intro v s0 s1 t0 h0 A0 ρ0 O0 hN0 _ _ _ hcb0 _ hρ0 hsc ht dv hdv
              obtain ⟨fin, s0a, hfin, hemit⟩ := bind_ok h0
              obtain ⟨rfl, -, -, hfin_ev⟩ := finalOf_ok (C := C) (Tot := Tot) hfin
              obtain ⟨rfl, -⟩ := emit_ok hemit
              have hf1 := hfin_ev K A0 ρ0 hρ0 dv hdv
              dsimp only [cx_c, cx', muts] at hf1
              have hok := hf1 rfl
              simp only [RFin, muts]
              cases henc : encFinal cx.prog K (f.params.filter (·.mode == .refMut)) dv ρ0 with
              | none => trivial
              | some fv =>
                rw [henc] at hok
                rw [ev_seqs, ht]; exact hok
            have hncR := ncR (TP.of_fp kfE.fns hqBody.tp) (hncA _ _ _ hqBody)
            cases hcr : CoreSem.checkReqs m cx.prog (CoreSem.bindArgs f.params vs []) f.requires with
            | err => simp [Clever.Kernel.CoreSem.err_bind]
            | trap =>
              rw [hcr] at oR
              simp only [Clever.Kernel.CoreSem.trap_bind]
              rw [hunf]; exact trapE A' oR
            | ok ρ1 =>
              rw [hcr] at oR
              obtain ⟨hokR, henvR⟩ := oR
              simp only [Clever.Kernel.CoreSem.ok_bind]
              have hsc1 : HasScope cx_c.muts ρ1 := (hasScope_core cx.prog cx_c.muts m).2.2.2.2.2.2 _ _ _ hsc0 hcr
              have hfdR : FreshDollar sR := by
                intro p hp
                left
                have hlu_sR : (sR.env.lookup p.1).isSome = true := mem_lookup_isSome hp
                have hρ1_some : (ρ1.lookup p.1).isSome = true := by
                  have hr := henvR p.1
                  cases hl1 : sR.env.lookup p.1 with
                  | none => rw [hl1] at hlu_sR; cases hlu_sR
                  | some _ =>
                    rw [hl1] at hr
                    cases hl2 : ρ1.lookup p.1 with
                    | none => rw [hl2] at hr; exact hr.elim
                    | some _ => rfl
                have hρ0_some : ((CoreSem.bindArgs f.params vs []).lookup p.1).isSome = true := by
                  rw [← (eval_dom_eq cx.prog m).2.2.2 _ _ _ hcr p.1]; exact hρ1_some
                rcases bindArgs_dom_mem p.1 f.params vs [] hρ0_some with h0 | ⟨q, hqm, hqn⟩
                · simp at h0
                · rw [← hqn]; exact List.all_eq_true.1 hndolp q hqm
              have oEm := outE K m [] RFin RFin (fun _ _ => False) hkSem hkvSem A' ρ1 (s.fns.size :: O)
                hncR hndR hfdR (hGP_Body.sub stR.kf (KF.refl sE)) henvR hsc1 (fun _ h => by cases h) hokR m (Nat.le_refl m)
              cases hevB : CoreSem.evalK m cx.prog ρ1 body with
              | err => simp [Clever.Kernel.CoreSem.err_bind]
              | trap =>
                rw [hevB] at oEm
                simp only [Clever.Kernel.CoreSem.trap_bind]
                rw [hunf]; exact oEm
              | ok o =>
                rw [hevB] at oEm
                simp only [Clever.Kernel.CoreSem.ok_bind]
                cases o with
                | brk _ => exact oEm.elim
                | val dv ρ2 | ret dv ρ2 =>
                  by_cases htyr : CoreSem.hasTy cx.prog f.ret dv = true
                  · simp only [htyr, ite_true]
                    cases hrm : CoreSem.readMutOuts cx.prog ρ2 muts with
                    | none => simp [muts, hrm]
                    | some mvs =>
                      simp only [muts, hrm, pure, Clever.Kernel.CoreSem.pure_ok]
                      have hlen_m : mvs.length = muts.length := readMutOuts_length hrm
                      by_cases hme : muts.isEmpty = true
                      · have hm_nil : muts = [] := List.isEmpty_iff.1 hme
                        have hmvs_nil : mvs = [] := by rw [hm_nil] at hlen_m; exact List.eq_nil_of_length_eq_zero hlen_m
                        simp only [OutK, RFin, encFinal, hme, ite_true] at oEm
                        simp only [hmvs_nil, List.isEmpty_nil, ite_true]
                        refine ⟨by rw [hunf]; exact oEm, ?_⟩
                        rw [hretOf]; simp only [ret, hme, ite_true]
                        exact tyOf_tyok' hK2 htyr hret0
                      · have hme_f : muts.isEmpty = false := Bool.eq_false_iff.2 hme
                        have hmvs_f : mvs.isEmpty = false := by
                          cases h : mvs.isEmpty
                          · rfl
                          · have := List.isEmpty_iff.1 h; rw [this] at hlen_m
                            have : muts = [] := List.eq_nil_of_length_eq_zero hlen_m.symm
                            simp [this] at hme_f
                        simp only [OutK, RFin, encFinal, hme_f, Bool.false_eq_true, ite_false, hrm, Option.map_some] at oEm
                        simp only [hmvs_f, Bool.false_eq_true, ite_false]
                        refine ⟨by rw [hunf]; simpa [enc, encs] using oEm, ?_⟩
                        rw [hretOf]; simp only [ret, hme_f, Bool.false_eq_true, ite_false, TyOK]
                        exact tyOKs_tupleTy ⟨tyOf_tyok' hK2 htyr hret0,
                          readMutOuts_tyok (mapM_tyOf_tyok hmutTys hK2m) hrm⟩
                  · simp [htyr]
        · exact hgE g' j hgi (by simp [hji, hO]) m hcE
      -- Now dispatch on the `if !muts.isEmpty || bodyNeedsK p body || !f.loopInvs.isEmpty` in `fnIndex`
      have hdec_nil : f.decreases = [] := List.isEmpty_iff.1 hdec
      simp only [hinv, Bool.not_true, Bool.or_false, sharePlain, Bool.and_false] at h7
      have hpost : ∀ (bodyTm : Tm) (direct : Bool) (inner s8 : St) (invs' : Array InvGen),
          let sClose : St := { inner with
            env := sA0.env, eff := sA0.eff, memo := sA0.memo,
            fns := inner.fns.set! idx (g, { arg, ret, body := bodyTm }),
            cert := if direct then idx :: inner.cert else inner.cert }
          KF sA inner → GS C Tot sf cx.prog s sClose →
          KF sClose s8 → s8.env = sClose.env → s8.eff = sClose.eff → GS C Tot sf cx.prog sClose s8 →
          s' = { s8 with invs := invs' } → i = idx →
          KF s s' ∧ s'.env = s.env ∧ s'.eff = s.eff ∧ GS C Tot sf cx.prog s s' ∧ s'.userFns.lookup g = some i := by
        intro bodyTm direct inner s8 invs' sClose kfBody hgsClose kfInv heInv hfInv gsInv hs' hi
        subst hi; rw [hs']
        have hAi : inner.fns[s.fns.size]? = some (g, { arg, ret, body := .trap ret }) := by
          rw [kfBody.fns.same s.fns.size hszA]; simp only [sA, sA0, ← hidx, idx, Array.getElem?_push_size]
        have hkfClose : KF s sClose :=
          kf_frame_close (X := (g, { arg, ret, body := bodyTm }))
            hdA hszA hsameA husersA hhelpA hunameA hcertA hufreshA kfBody
            (by simp [sClose, hidx]) rfl rfl rfl
            (by cases direct <;> simp [sClose, hidx])
            (by simp [sClose, sA0, q12.2.2.1.2.2.2.2]) (by rw [hAi]; rfl)
        have kfEnd : KF s8 { s8 with invs := invs' } := KF.of_eq rfl rfl rfl
        have gsEnd : GS C Tot sf cx.prog s8 { s8 with invs := invs' } := GS.of_eq rfl
        refine ⟨hkfClose.trans (kfInv.trans kfEnd), by simp [heInv, sClose, sA0, q12.1],
          by simp [hfInv, sClose, sA0, q12.2.1],
          GS.transK hkfClose (kfInv.trans kfEnd) hgsClose (GS.transK kfInv kfEnd gsInv gsEnd), ?_⟩
        show ({ s8 with invs := invs' } : St).userFns.lookup g = some idx
        have hgiA : sA.userFns.lookup g = some idx := by simp [sA, sA0]
        exact (kfInv.trans kfEnd).fns.users g idx (kfBody.fns.users g idx hgiA)
      by_cases hcond : (!(f.params.filter (·.mode == .refMut)).isEmpty || bodyNeedsK cx.prog body) = true
      · simp only [hcond, ite_true] at h7
        obtain ⟨⟨bodyTm, direct⟩, inner, hbodyM, h8⟩ := bind_ok h7
        obtain ⟨pre, sA', hg_pre, hc1⟩ := bind_ok hbodyM; obtain ⟨rfl, rfl⟩ := get_ok hg_pre
        simp only [hdec, Bool.not_true, Bool.false_eq_true, ite_false] at hc1
        obtain ⟨_, sR, hreqM, hc2⟩ := bind_ok hc1
        obtain ⟨t, sE, hexprK, hc3⟩ := bind_ok hc2
        obtain ⟨_, sM, hmodM, hc4⟩ := bind_ok hc3; rw [modify_ok hmodM] at hc4
        obtain ⟨stM, sM', hgM, hc5⟩ := bind_ok hc4; obtain ⟨rfl, rfl⟩ := get_ok hgM
        have ⟨kfBody, hgsClose⟩ : KF sA inner ∧ GS C Tot sf cx.prog s { inner with
            env := sA0.env, eff := sA0.eff, memo := sA0.memo,
            fns := inner.fns.set! idx (g, { arg, ret, body := bodyTm }),
            cert := if direct then idx :: inner.cert else inner.cert } := by
          cases hext : extendsSt sA { sE with cert := sA.cert, memo := sA.memo }
          · have hext' : extendsSt sA { sE with cert := sA.cert, memo := sA.memo } = false := hext
            simp only [sA, sA0, idx, arg, ret, muts, penv] at hext'
            rw [hext'] at hc5
            simp only [Bool.false_eq_true, ite_false] at hc5
            obtain ⟨_, _, hth, _⟩ := bind_ok hc5; exact absurd hth throw_ne
          · have hext' : extendsSt sA { sE with cert := sA.cert, memo := sA.memo } = true := hext
            simp only [sA, sA0, idx, arg, ret, muts, penv] at hext'
            rw [hext'] at hc5
            simp only [ite_true] at hc5
            obtain ⟨hpair, hs_in⟩ := pure_ok hc5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            exact cps_ok (exprLetsCall body) bodyTm false inner sR sE hreqM hexprK rfl hs_in (by rw [hs_in]; exact hext)
        obtain ⟨inner', s5, hg5, h9⟩ := bind_ok h8; obtain ⟨hin', hs5⟩ := get_ok hg5; rw [hin', hs5] at h9
        obtain ⟨_, s6, hchk, h10⟩ := bind_ok h9; rw [checkSize_ok hchk] at h10
        obtain ⟨_, s7, hset7, h11⟩ := bind_ok h10; rw [set_ok hset7] at h11
        obtain ⟨st2', s7', hg7, h12⟩ := bind_ok h11; obtain ⟨hst2', hs7'⟩ := get_ok hg7; rw [hst2', hs7'] at h12
        obtain ⟨invs', s8, hinvs, h13⟩ := bind_ok h12
        dsimp only at hinvs
        obtain ⟨kfInv, heInv, hfInv, gsInv⟩ := invsLoop_ok (cx := cx') (name := g) (ptys := ptys)
          (pvars := tupleTm ((List.range f.params.length).map Tm.var))
          (calls := fnIndex.strict bodyTm)
          (ih n (Nat.le_refl _)) hP hreq _ _ _ s8 invs' hinvs
        obtain ⟨_, s9, hmod9, h14⟩ := bind_ok h13; rw [modify_ok hmod9] at h14
        simp only [hdec_nil] at h14
        obtain ⟨hi, hs'⟩ := pure_ok h14
        exact hpost bodyTm direct inner s8 invs' kfBody hgsClose kfInv heInv hfInv gsInv hs' hi
      · have hcond_f : (!(f.params.filter (·.mode == .refMut)).isEmpty || bodyNeedsK cx.prog body) = false :=
          Bool.eq_false_iff.2 hcond
        simp only [hcond_f, Bool.false_eq_true, ite_false] at h7
        obtain ⟨⟨bodyTm, direct⟩, inner, hbodyM, h8⟩ := bind_ok h7
        let sClose : St := { inner with
          env := sA0.env, eff := sA0.eff, memo := sA0.memo,
          fns := inner.fns.set! idx (g, { arg, ret, body := bodyTm }),
          cert := if direct then idx :: inner.cert else inner.cert }
        have hbranch : KF sA inner ∧ GS C Tot sf cx.prog s sClose := by
          have hmut_empty : muts.isEmpty = true := by
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond_f; exact hcond_f.1
          have hmut_nil : muts = [] := List.isEmpty_iff.1 hmut_empty
          have hnoK : bodyNeedsK cx.prog body = false := by
            simp only [Bool.or_eq_false_iff] at hcond_f; exact hcond_f.2
          have hmut_any : f.params.any (·.mode == .refMut) = false := by
            cases ha : f.params.any (·.mode == .refMut)
            · rfl
            · rw [List.any_eq_true] at ha
              obtain ⟨q, hqm, hq⟩ := ha
              have : q ∈ muts := List.mem_filter.2 ⟨hqm, hq⟩
              rw [hmut_nil] at this; cases this
          simp only [hmut_any, hnoK, Bool.or_self, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hbod_dir
          obtain ⟨hbod_f, hnf_bod⟩ := hbod_dir
          rcases tryCatch_ok hbodyM with hdir | ⟨e, -, htry⟩
          · -- Direct path
            obtain ⟨_, sR, hreqM, hdir2⟩ := bind_ok hdir
            obtain ⟨v, inner0, hfbM, hdir3⟩ := bind_ok hdir2
            obtain ⟨inner1, inner2, hg_in, hdir4⟩ := bind_ok hdir3
            obtain ⟨rfl, rfl⟩ := get_ok hg_in
            obtain ⟨_, inner3, hchk_in, hdir5⟩ := bind_ok hdir4
            have hchk_eq := checkSize_ok hchk_in; rw [hchk_eq] at hdir5
            obtain ⟨hpair, hinner_eq⟩ := pure_ok hdir5
            rw [← hinner_eq] at hfbM hpair
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            obtain ⟨stR, ncR, gsR, outR⟩ :=
              requires_ok (cx := cx') (ih n (Nat.le_refl _)) hP f.requires hreq sA sR () hreqM
            have hbody : Step sR inner ∧ GS C Tot sf cx.prog sR inner ∧
                ∀ K A M ρ O, NC Tot sR → GP C Tot sf cx.prog O sR inner K M → EnvRel C K A ρ sR.env →
                  allOk C A sR.eff.toList = true → ∀ m, m ≤ M →
                  match CoreSem.evalK m cx.prog ρ body with
                  | .ok (.val dv _) | .ok (.ret dv _) => ev C A (seqs inner.eff.toList v.tm) = .ok (enc K dv)
                  | .trap => ev C A (seqs inner.eff.toList v.tm) = .trap
                  | _ => True := by
              cases n with
              | zero => simp only [fnBody] at hfbM; exact absurd hfbM tooDeep_ne
              | succ n' =>
                simp only [fnBody] at hfbM
                cases body with
                | block t ss br =>
                  simp only [fragBody, Bool.and_eq_true] at hbod_f
                  simp only [noForBody, Bool.and_eq_true] at hnf_bod
                  obtain ⟨stB, gsB, outB⟩ := (ih n' (by omega)).t cx' ss br hP
                    (fun f' hf' => by simp only [cx', Option.some.injEq] at hf'; subst hf'; exact hdec)
                    hbod_f.1 hbod_f.2 hnf_bod.1 hnf_bod.2 sR inner v hfbM
                  refine ⟨stB, gsB, fun K A M ρ O hN hG hρ hok m hm => ?_⟩
                  cases m with
                  | zero => simp [CoreSem.evalK]
                  | succ m =>
                    have hfin := outB K A M ρ O hN hG hρ hok m m (by omega) (by omega)
                    simp only [evalK_block]
                    simp only [tailK, cx'] at hfin
                    cases he1 : CoreSem.execsK m cx.prog ρ ss with
                    | err => simp [he1]
                    | trap => simp only [he1, Clever.Kernel.CoreSem.trap_bind, Fin] at hfin ⊢; exact hfin
                    | ok o1 =>
                      simp only [he1, Clever.Kernel.CoreSem.ok_bind] at hfin ⊢
                      cases o1 with
                      | ret dv ρ1 => simpa [Out.scope, Fin] using hfin
                      | brk ρ1 => simp [Out.scope]
                      | val _ ρ1 =>
                        cases he2 : CoreSem.evalK m cx.prog ρ1 br with
                        | err => simp [he2]
                        | trap => simp only [he2, Clever.Kernel.CoreSem.trap_bind, Fin] at hfin ⊢; exact hfin
                        | ok o2 =>
                          simp only [he2, Clever.Kernel.CoreSem.ok_bind] at hfin ⊢
                          cases o2 with
                          | val dv ρ2 | ret dv ρ2 => simpa [Out.scope, Fin] using hfin
                          | brk ρ2 => simp [Out.scope]
                | _ =>
                  simp only [fragBody] at hbod_f
                  simp only [noForBody] at hnf_bod
                  obtain ⟨stB, -, gsB, outB⟩ := (ih n' (by omega)).e cx' _ hbod_f hP sR inner v hfbM
                  refine ⟨stB, gsB, fun K A M ρ O hN hG hρ hok m hm => ?_⟩
                  cases m with
                  | zero => simp [CoreSem.evalK]
                  | succ m =>
                    rw [(evalK_lift cx.prog m).1 ρ _ (frag_ctl G _ hbod_f) hnf_bod, liftV]
                    have o := fin_of_outE (outB K A m ρ O hN (hG.mono (by omega)) hρ hok)
                    simp only [cx'] at o
                    cases he : CoreSem.eval m cx.prog ρ _ with
                    | err => simp [he]
                    | trap => simp only [he, Clever.Kernel.CoreSem.trap_bind, Fin] at o ⊢; exact o
                    | ok res =>
                      obtain ⟨dv, ρ1⟩ := res
                      simp only [he, Clever.Kernel.CoreSem.ok_bind, Fin] at o ⊢
                      exact o
            obtain ⟨stB, gsB, outB⟩ := hbody
            have kfBody : KF sA inner := stR.kf.trans stB.kf
            refine ⟨kfBody, fun K O hq hdok hhok hgood => ?_⟩
            have kfA : KF s sA := ⟨hdA, ⟨Nat.le_of_lt hszA, hsameA, husersA, hhelpA, hunameA,
              hcertA, by simp [sA, hq.mem], hufreshA⟩⟩
            have hAi : inner.fns[s.fns.size]? = some (g, { arg, ret, body := .trap ret }) := by
              rw [kfBody.fns.same s.fns.size hszA]; simp only [sA, sA0, ← hidx, idx, Array.getElem?_push_size]
            have hqBody : GQ Tot sf (s.fns.size :: O) sA inner K :=
              hq.frame (X := (g, { arg, ret, body := seqs inner.eff.toList v.tm }))
                kfA hszA kfBody (by simp [sClose, hidx]) rfl rfl rfl
                (by simp [sClose, hidx]) (by rw [hAi]; rfl)
            have hgA : Good C sf cx.prog K (s.fns.size :: O) sA := by
              intro g' j hgi hO m hc
              simp only [List.mem_cons, not_or] at hO
              simp only [sA, sA0, List.lookup_cons] at hgi
              by_cases heg : g' = g
              · subst heg; simp at hgi; exact absurd (hgi.symm.trans hidx) hO.1
              · have hb : (g' == g) = false := by simpa using heg
                simp only [hb, q12.2.2.1.2.1] at hgi
                exact hgood g' j hgi hO.2 m (hc.of_fp kfA.fns)
            have hgInner : Good C sf cx.prog K (s.fns.size :: O) inner :=
              GS.transK stR.kf stB.kf gsR gsB K (s.fns.size :: O) hqBody hdok hhok hgA
            intro g' j hgi hO m hc
            have hcInner : CallOK C sf cx.prog K m inner := hc
            by_cases hji : j = s.fns.size
            · subst hji
              have heg : g' = g := by
                rcases kfBody.fns.ufresh g' s.fns.size hgi with h1 | h1
                · simp only [sA, sA0, List.lookup_cons] at h1
                  by_cases he : g' = g
                  · exact he
                  · have hb : (g' == g) = false := by simpa using he
                    simp only [hb, q12.2.2.1.2.1] at h1
                    exact absurd (hq.user_lt h1) (Nat.lt_irrefl _)
                · omega
              subst g'
              intro vs
              simp only [CoreSem.callFnMut, hfp, hex, hsu, hdec, Bool.not_true, Bool.false_or, hfb]
              by_cases hbad : (f.params.length != vs.length || !CoreSem.hasTys cx.prog (f.params.map (·.ty)) vs) = true
              · simp [hbad]
              · simp only [hbad, Bool.false_eq_true, ite_false]
                have htyvs : CoreSem.hasTys cx.prog (f.params.map (·.ty)) vs = true := by
                  cases ht : CoreSem.hasTys cx.prog (f.params.map (·.ty)) vs
                  · simp [ht] at hbad
                  · rfl
                have hiB : s.fns.size < inner.fns.size := Nat.lt_of_lt_of_le hszA kfBody.fns.size
                have hsf_i : sf.fns[s.fns.size]? =
                    some (g, { arg, ret, body := seqs inner.eff.toList v.tm }) := by
                  rw [hq.ext.same s.fns.size (by simp [sClose, hiB]) hO]
                  simp [sClose, hidx, Array.getElem?_setIfInBounds, hiB]
                have hretOf : retOf sf s.fns.size = ret := by simp [retOf, hsf_i]
                let A' : Env := fun _ => tupV (encs K vs)
                have hunf : C s.fns.size (tupV (encs K vs)) = ev C A' (seqs inner.eff.toList v.tm) := by
                  rw [Unf.unf (C := C) (sf := sf), hsf_i]
                have hKA : KPre sA K := KPre.of_kf kfBody hqBody.kpre
                have hK2m : KPre s2m K := hKA
                have hK2 : KPre s2 K := KPre.of_step q2m.step hK2m
                have hK1 : KPre s1 K := KPre.of_step q2.step hK2
                have hρ0 : EnvRel C K A' (CoreSem.bindArgs f.params vs []) sA.env :=
                  bindArgs_penv rfl hnd (mapM_tyOf_tyok hptys hK1) htyvs
                have hGP_R : GP C Tot sf cx.prog (s.fns.size :: O) sA sR K m :=
                  (GP.mk hqBody hcInner hdok hhok).l stB
                have oR := outR K A' m (CoreSem.bindArgs f.params vs []) (s.fns.size :: O)
                  (hncA _ _ _ hqBody) hGP_R hρ0 (by simp [sA, allOk])
                cases hcr : CoreSem.checkReqs m cx.prog (CoreSem.bindArgs f.params vs []) f.requires with
                | err => simp [Clever.Kernel.CoreSem.err_bind]
                | trap =>
                  rw [hcr] at oR
                  simp only [Clever.Kernel.CoreSem.trap_bind]
                  rw [hunf, ev_seqs, allOk_false_step stB oR]; rfl
                | ok ρ1 =>
                  rw [hcr] at oR
                  obtain ⟨hokR, henvR⟩ := oR
                  simp only [Clever.Kernel.CoreSem.ok_bind]
                  have hncR := ncR (TP.of_step stB hqBody.tp) (hncA _ _ _ hqBody)
                  have oB := outB K A' m ρ1 (s.fns.size :: O) hncR
                    ((GP.mk hqBody hcInner hdok hhok).r stR) henvR hokR m (Nat.le_refl m)
                  cases hevB : CoreSem.evalK m cx.prog ρ1 body with
                  | err => simp [Clever.Kernel.CoreSem.err_bind]
                  | trap =>
                    rw [hevB] at oB
                    simp only [Clever.Kernel.CoreSem.trap_bind]
                    rw [hunf]; exact oB
                  | ok o =>
                    rw [hevB] at oB
                    simp only [Clever.Kernel.CoreSem.ok_bind]
                    cases o with
                    | brk _ => trivial
                    | val dv ρ2 | ret dv ρ2 =>
                      simp only [show f.params.filter (·.mode == .refMut) = [] from hmut_nil,
                        CoreSem.readMutOuts] at oB ⊢
                      by_cases htyr : CoreSem.hasTy cx.prog f.ret dv = true
                      · simp only [htyr, ite_true, pure, Clever.Kernel.CoreSem.pure_ok, List.isEmpty_nil]
                        exact ⟨by rw [hunf]; exact oB, by
                          rw [hretOf]; simp only [ret, hmut_empty, ite_true]; exact tyOf_tyok' hK2 htyr hret0⟩
                      · simp [htyr]
            · exact hgInner g' j hgi (by simp [hji, hO]) m hcInner
          · -- Size overflow fallback to CPS
            split at htry
            · obtain ⟨pre, sA', hg_pre, hc1⟩ := bind_ok htry; obtain ⟨rfl, rfl⟩ := get_ok hg_pre
              simp only [hdec, Bool.not_true, Bool.false_eq_true, ite_false] at hc1
              obtain ⟨⟨⟩, sR, hreqM, hc2⟩ := bind_ok hc1
              obtain ⟨t, sE, hexprK, hc3⟩ := bind_ok hc2
              obtain ⟨_, sM, hmodM, hc4⟩ := bind_ok hc3; rw [modify_ok hmodM] at hc4
              obtain ⟨stM, sM', hgM, hc5⟩ := bind_ok hc4; obtain ⟨rfl, rfl⟩ := get_ok hgM
              have hret_eq : ret = ret0 := by simp [ret, hmut_empty]
              cases hext : extendsSt sA { sE with cert := sA.cert, memo := sA.memo }
              · have hext' : extendsSt sA { sE with cert := sA.cert, memo := sA.memo } = false := hext
                simp only [sA, sA0, idx, arg, hret_eq, penv] at hext'
                rw [hext'] at hc5
                simp only [Bool.false_eq_true, ite_false] at hc5
                obtain ⟨_, _, hth, _⟩ := bind_ok hc5; exact absurd hth throw_ne
              · have hext' : extendsSt sA { sE with cert := sA.cert, memo := sA.memo } = true := hext
                simp only [sA, sA0, idx, arg, hret_eq, penv] at hext'
                rw [hext'] at hc5
                simp only [ite_true] at hc5
                obtain ⟨hpair, hs_in⟩ := pure_ok hc5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                exact cps_ok true bodyTm false inner sR sE
                  (by simpa [sA, sA0, cx', idx, arg, hret_eq, penv] using hreqM)
                  (by simpa [cx', hret_eq] using hexprK)
                  rfl hs_in
                  (by rw [hs_in]; exact hext)
            · exact absurd htry throw_ne
        obtain ⟨inner', s5, hg5, h9⟩ := bind_ok h8; obtain ⟨hin', hs5⟩ := get_ok hg5; rw [hin', hs5] at h9
        obtain ⟨_, s6, hchk, h10⟩ := bind_ok h9; rw [checkSize_ok hchk] at h10
        obtain ⟨_, s7, hset7, h11⟩ := bind_ok h10; rw [set_ok hset7] at h11
        obtain ⟨st2', s7', hg7, h12⟩ := bind_ok h11; obtain ⟨hst2', hs7'⟩ := get_ok hg7; rw [hst2', hs7'] at h12
        obtain ⟨invs', s8, hinvs, h13⟩ := bind_ok h12
        dsimp only at hinvs
        obtain ⟨kfInv, heInv, hfInv, gsInv⟩ := invsLoop_ok (cx := cx') (name := g) (ptys := ptys)
          (pvars := tupleTm ((List.range f.params.length).map Tm.var))
          (calls := fnIndex.strict bodyTm)
          (ih n (Nat.le_refl _)) hP hreq _ _ _ s8 invs' hinvs
        obtain ⟨_, s9, hmod9, h14⟩ := bind_ok h13; rw [modify_ok hmod9] at h14
        simp only [hdec_nil] at h14
        obtain ⟨hi, hs'⟩ := pure_ok h14
        exact hpost bodyTm direct inner s8 invs' hbranch.1 hbranch.2 kfInv heInv hfInv gsInv hs' hi

/-! ### `call`, `ofPlace`, and `bufShare` -/

theorem pe_call {n : Nat} [Unf C sf] (ih : ∀ k ≤ n, All C Tot sf G k) {cx : Ctx}
    {t : CTy} {pos : Pos} {callee : String} {args : List CallArg}
    (hg : G callee = true) (ha : fragArgs G args = true) :
    PE1 C Tot sf G (n + 1) cx (.call t pos callee args) := by
  intro hP s s' r h
  simp only [expr] at h
  obtain ⟨st0, s0, hg0, h1⟩ := bind_ok h
  obtain ⟨hst0, hs0⟩ := get_ok hg0; rw [hst0, hs0] at h1
  cases hm : s.memo.lookup (.call t pos callee args) with
  | some x =>
    simp only [hm] at h1
    obtain ⟨rfl, hl⟩ := lookupVar_ok h1
    refine ⟨Step.refl _, fun _ hn => ⟨hn, hn.1 _ (mem_of_lookup hl)⟩, GS.refl _,
      fun K A m ρ O _ hG _ _ => ?_⟩
    rw [hG.q.mem] at hm; simp at hm
  | none =>
    simp only [hm] at h1
    cases n with
    | zero => simp only [call] at h1; exact absurd h1 tooDeep_ne
    | succ n1 =>
      simp only [call] at h1
      obtain ⟨f, hfp, hfn, hff⟩ := hP callee hg
      simp only [fragFn, Bool.and_eq_true, Bool.not_eq_true'] at hff
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hdec⟩, -⟩, hntot⟩, -⟩, -⟩, -⟩, -⟩ := hff
      simp only [hfp] at h1
      obtain ⟨raw, s2, hraw, h2⟩ := bind_ok h1
      cases n1 with
      | zero => simp only [callRaw] at hraw; exact absurd hraw tooDeep_ne
      | succ n2 =>
        simp only [callRaw, hfp] at hraw
        obtain ⟨acc, s1, hargs, hraw2⟩ := bind_ok hraw
        obtain ⟨vals, hacc, st1, nc1, gs1, out1⟩ :=
          args_ok (ih n2 (by omega)) hP args ha ([], [], []) s s1 acc hargs
        subst hacc
        simp only [List.nil_append] at hraw2
        obtain ⟨i, s2a, hfi, hraw3⟩ := bind_ok hraw2
        obtain ⟨kf2, he2, hf2, gs2, hlu2⟩ := (ih n2 (by omega)).f cx callee hP hg s1 s2a i hfi
        obtain ⟨st2a, s2b, hg2a, hraw4⟩ := bind_ok hraw3
        obtain ⟨hst2a, hs2b⟩ := get_ok hg2a; rw [hst2a, hs2b] at hraw4
        cases hfn_i : s2a.fns[i]? with
        | none =>
          simp only [hfn_i] at hraw4
          obtain ⟨_, _, ht, _⟩ := bind_ok hraw4
          exact absurd ht throw_ne
        | some e_i =>
          obtain ⟨nm_i, fn_i⟩ := e_i
          simp only [hfn_i] at hraw4
          obtain ⟨ret, s2c, hret, hraw5⟩ := bind_ok hraw4
          obtain ⟨hret', hs2c⟩ := pure_ok hret; rw [hret', hs2c] at hraw5
          have hraw_eq : raw = (⟨.call i (tupleTm (vals.map (·.tm))), fn_i.ret⟩, [], []) ∧ s2 = s2a := by
            cases hself : cx.self with
            | none => simp only [hself] at hraw5; exact pure_ok hraw5
            | some self =>
              simp only [hself, hdec, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at hraw5
              exact pure_ok hraw5
          obtain ⟨hraw_r, hraw_s⟩ := hraw_eq
          rw [hraw_r, hraw_s] at h2
          simp only [List.isEmpty_nil, ite_true] at h2
          obtain ⟨hr, hs'⟩ := pure_ok h2; subst hr; rw [hs']
          clear h h1 h2 hraw hraw2 hraw3 hraw4 hraw5
          have hi2 : i < s2a.fns.size := (Array.getElem?_eq_some_iff.1 hfn_i).1
          have st2 : Step s1 s2a := ⟨kf2.dext, ⟨[], by simp [hf2]⟩, kf2.fns⟩
          refine ⟨st1.trans st2, fun hT hn => ?_, GS.trans st1 st2 gs1 gs2,
            fun K A m ρ O hN hG hρ hok => ?_⟩
          · obtain ⟨n1, hvals⟩ := nc1 (TP.of_step st2 hT) hn
            refine ⟨⟨by rw [he2]; exact fun p hp => cb_mono st2.fns.size _ (n1.1 p hp),
              by rw [hf2]; exact fun t ht => cb_mono st2.fns.size _ (n1.2.1 t ht),
              by rw [hf2]; exact n1.2.2.1, st2.fns.hw n1.2.2.2⟩, ?_⟩
            simp only [cbelow, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hi2, tupleTm_cb _ _ fun x hx => ?_⟩
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
            exact cb_mono st2.fns.size _ (hvals v hv)
          · cases m with
            | zero => trivial
            | succ m =>
              simp only [CoreSem.eval]
              have o1 := out1 K A m ρ O hN (hG.dn.l st2) hρ hok
              have hnm_eq : nm_i = callee := by
                have hu := (hG.q.sub (st1.trans st2).kf (KF.refl s2a)).un callee i hlu2
                rw [hfn_i] at hu; simpa using hu
              have htot_false : Tot i = false := by
                rw [← hG.q.tp i hi2]
                simp [totalIn, totalFn, hfn_i, hnm_eq, ← hfn, hntot]
              have hmf_call : mayFail0 Tot (.call i (tupleTm (vals.map (·.tm)))) = true := by
                simp [mayFail0, mayFailT, htot_false]
              cases he : CoreSem.evalArgsMut m cx.prog ρ args with
              | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
              | trap =>
                rw [he] at o1
                simp only [Clever.Kernel.CoreSem.trap_bind]
                rcases o1 with o1 | ⟨v, hv, htr, _⟩
                · exact .inl (by rw [hf2]; exact o1)
                · exact .inr ⟨ev_call_trap (ev_tupleTm_trap _ ⟨v.tm, List.mem_map.2 ⟨v, hv, rfl⟩, htr⟩),
                    hmf_call⟩
              | ok res =>
                obtain ⟨dvs, ms, ρ1⟩ := res
                rw [he] at o1
                obtain ⟨rfl, hok1, hrel, henv⟩ := o1
                simp only [Clever.Kernel.CoreSem.ok_bind, List.isEmpty_nil, ite_true]
                have htup : ev C A (tupleTm (vals.map (·.tm))) = .ok (tupV (encs K dvs)) := tupleTm_ok hrel
                have hcall := hG.call callee i hlu2 m (Nat.le_succ m) dvs
                have hret_eq : retOf sf i = fn_i.ret := by
                  have hh := hG.q.ext.head i hi2
                  rw [hfn_i] at hh
                  simp only [retOf]
                  cases hsf : sf.fns[i]? with
                  | none => rw [hsf] at hh; cases hh
                  | some e =>
                    rw [hsf] at hh
                    simp only [Option.map_some, Option.some.injEq, hd, Prod.mk.injEq] at hh
                    exact hh.2.2
                have hev_call : ev C A (.call i (tupleTm (vals.map (·.tm)))) =
                    C i (tupV (encs K dvs)) := by
                  simp only [ev, denWith] at htup ⊢; rw [htup]; rfl
                cases hc : CoreSem.callFnMut m cx.prog callee dvs with
                | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
                | trap =>
                  rw [hc] at hcall
                  simp only [Clever.Kernel.CoreSem.trap_bind]
                  exact .inr ⟨by rw [hev_call]; exact hcall, hmf_call⟩
                | ok res2 =>
                  obtain ⟨v, mouts⟩ := res2
                  rw [hc] at hcall
                  simp only [Clever.Kernel.CoreSem.ok_bind]
                  by_cases hme : mouts.isEmpty = true
                  · simp only [hme, ite_true] at hcall ⊢
                    exact ⟨by rw [hf2]; exact hok1, ⟨by rw [hev_call]; exact hcall.1,
                      by rw [← hret_eq]; exact hcall.2⟩, by rw [he2]; exact henv⟩
                  · simp only [hme, Bool.false_eq_true, ite_false]; trivial

theorem pe_ofPlace {n : Nat} {cx : Ctx} {t : CTy} {pl : Place} (hf : fragPl pl = true) :
    PE1 C Tot sf G (n + 1) cx (.ofPlace t pl) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨q, hnc, out⟩ := place_ok (C := C) n cx pl hf s s' r h
  refine ⟨q.step, fun _ hn => ⟨q.nc hn, by rw [q.size]; exact hnc _ hn.1⟩, q.gs,
    fun K A m ρ O _ hG hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    simp only [CoreSem.eval]
    cases hr : CoreSem.readPlace cx.prog ρ pl with
    | err => trivial
    | trap => exact absurd hr (readPlace_ne_trap _ _ _)
    | ok v =>
      exact ⟨by rw [q.2.1]; exact hok, out K A ρ v hG.q.kpre hρ hr, by rw [q.1]; exact hρ⟩

theorem pe_bufShare {n : Nat} {cx : Ctx} {t : CTy} {pos : Pos} {pl : Place} {chk : Bool}
    (hf : fragPl pl = true) :
    PE1 C Tot sf G (n + 1) cx (.sliceOp t pos .bufShare [pl] [] chk) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨q, hnc, out⟩ := place_ok (C := C) n cx pl hf s s' r h
  refine ⟨q.step, fun _ hn => ⟨q.nc hn, by rw [q.size]; exact hnc _ hn.1⟩, q.gs,
    fun K A m ρ O _ hG hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    simp only [CoreSem.eval]
    cases hr : CoreSem.readPlace cx.prog ρ pl with
    | err => trivial
    | trap => exact absurd hr (readPlace_ne_trap _ _ _)
    | ok v =>
      exact ⟨by rw [q.2.1]; exact hok, out K A ρ v hG.q.kpre hρ hr, by rw [q.1]; exact hρ⟩

end Clever.Kernel.Rec.FromCoreSound
