import Clever.Kernel.Rec.FromCoreSound.Base

/-!
# Clever.Kernel.Rec.FromCoreSound.Calls — calls in the data kernel's translation

Function calls, `requires`, `&` arguments and the direct translation of function bodies
(`fnBody`, `tailStmts`, `share`), proven against `CoreSem.callFn`. See the module doc of
`FromCoreSound/Base.lean` for the invariants.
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

end Clever.Kernel.Rec.FromCoreSound
