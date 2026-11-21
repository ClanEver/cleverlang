import Clever.Flow.Interp
import Std.Data.TreeMap

/-!
# Clever.Flow.ValidateSem — a total semantics of Flow for the validator's proofs

`FlowSem.exec` is a big-step evaluator of Flow instruction lists, total by fuel, written
from the semantics `Clever/Flow/IR.lean` documents and `Clever/Flow/Interp.lean` runs:
values are naturals (a `bv w` value below `2^w`, a pointer its address), every operation is
the interpreter's own `Interp.binNat` / `Interp.notNat` / `Interp.sextNat` (truncation keeps
the low bits), a condition is true iff it is not 0, and control flow is the structured
control of `IR.lean` (`block`, `loop`, `ite`, `br`, `brIf`, `ret`, `trap`).

Every run ends in a fallthrough, a branch to a label, a return, a trap, or `err`. `err`
means "not described here": reading a local that was never written (an interpreter error),
a violated `assume` (an interpreter error), running out of fuel, or an instruction outside
the part of Flow this file describes yet (memory, calls, primitives, the heap, `par`):
`Clever/Flow/ValidateSound.lean` proves the validator sound for functions made of the
instructions described here, and says nothing about a run that is `err`.

Why a semantics of its own: the interpreter's machine (`Interp.exec`, `Interp.runLoop`,
`Interp.callF`) is a `partial def`, so Lean cannot reason about it. As for
`Clever/Kernel/CoreSem.lean`, that this file agrees with the interpreter on the part it
describes is a reading of the same definitions, not a theorem; it uses no other operation
on values than the interpreter's.

Types are not checked here: like the interpreter, which rejects an ill-typed module before
running it, the soundness theorem assumes both functions are well typed (`WellTyped`), so
every operand of a `bv w` operation is below `2^w`.
-/

namespace Clever.Flow.FlowSem

open Clever.Flow

/-- The locals written so far and their values. -/
abbrev Env := Std.TreeMap Nat Nat

structure State where
  env : Env := {}

def State.set (σ : State) (x : LocalId) (v : Nat) : State := { σ with env := σ.env.insert x v }

/-- How running a list of instructions ends. -/
inductive Out where
  /-- Control fell off the end of the list. -/
  | next (σ : State)
  /-- `br l` to an enclosing `block` or `loop`. -/
  | br (l : String) (σ : State)
  | ret (vs : List Nat) (σ : State)
  | trap (r : TrapReason) (σ : State)
  /-- Not described (see the module doc). -/
  | err

/-- The value of an operand: an immediate, or a local that was written. -/
def opnd (σ : State) : Operand → Option Nat
  | .imm _ n => some n
  | .local x => σ.env[x]?

/-- Truncation to `t`: the low `t.bits` bits. -/
def truncNat (t : W) (n : Nat) : Nat := n % t.modulus

/-- The value of a unary operation (`k`: 0 not, 1 zext, 2 trunc, otherwise sext), as the
validator's term graph numbers them. -/
def unNat (k : Nat) (fw tw : W) (n : Nat) : Nat :=
  match k with
  | 0 => Interp.notNat tw n
  | 1 => n
  | 2 => truncNat tw n
  | _ => Interp.sextNat fw tw n

/-- Run `xs` from `σ` with `fuel`. Each instruction costs a unit of fuel, and so does each
iteration of a loop. -/
def exec : Nat → List Inst → State → Out
  | 0, _, _ => .err
  | _ + 1, [], σ => .next σ
  | fuel + 1, i :: rest, σ =>
    match i with
    | .bin d op w a b =>
      match opnd σ a, opnd σ b with
      | some x, some y => exec fuel rest (σ.set d (Interp.binNat op w x y))
      | _, _ => .err
    | .not d w a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d (Interp.notNat w x))
      | none => .err
    | .zext d _ _ a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d x)
      | none => .err
    | .trunc d _ t a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d (truncNat t x))
      | none => .err
    | .sext d f t a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d (Interp.sextNat f t x))
      | none => .err
    | .select d _ c a b =>
      -- all three are operands: each is read
      match opnd σ c, opnd σ a, opnd σ b with
      | some vc, some va, some vb => exec fuel rest (σ.set d (if vc ≠ 0 then va else vb))
      | _, _, _ => .err
    | .mov d a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d x)
      | none => .err
    | .assume c _ =>
      match opnd σ c with
      | some v => if v ≠ 0 then exec fuel rest σ else .err
      | none => .err
    | .ite c t e =>
      match opnd σ c with
      | some v =>
        match exec fuel (if v ≠ 0 then t else e) σ with
        | .next σ' => exec fuel rest σ'
        | o => o
      | none => .err
    | .block l body =>
      match exec fuel body σ with
      | .next σ' => exec fuel rest σ'
      | .br l' σ' => if l' = l then exec fuel rest σ' else .br l' σ'
      | o => o
    | .loop l body =>
      -- falling off the end of the body leaves the loop; `br l` starts it again
      match exec fuel body σ with
      | .next σ' => exec fuel rest σ'
      | .br l' σ' => if l' = l then exec fuel (i :: rest) σ' else .br l' σ'
      | o => o
    | .br l => .br l σ
    | .brIf c l =>
      match opnd σ c with
      | some v => if v ≠ 0 then .br l σ else exec fuel rest σ
      | none => .err
    | .ret vs =>
      match vs.mapM (opnd σ) with
      | some xs => .ret xs σ
      | none => .err
    | .trap r _ => .trap r σ
    | _ => .err

/-- What a call of a function does: it returns values or traps. -/
inductive Res where
  | ret (vs : List Nat)
  | trap (r : TrapReason)
  deriving DecidableEq, Repr

/-- The types of `f`'s locals (the first declaration of each id), as the validator reads
them (`Validate.checkFunc`). -/
def tyMap (f : Func) : Std.HashMap LocalId VTy :=
  f.locals.foldl (fun m l => if m.contains l.id then m else m.insert l.id l.ty) {}

/-- A value of type `t`: below `2^w` for `bv w`, an address below `2^64` for a pointer. -/
def TyVal : Option VTy → Nat → Prop
  | some (.bv w), v => v < w.modulus
  | some .ptr, v => v < 2 ^ 64
  | _, _ => False

instance (t : Option VTy) (v : Nat) : Decidable (TyVal t v) := by
  unfold TyVal; split <;> infer_instance

/-- Arguments of the parameters' types, one per parameter. -/
def argsOk (f : Func) (args : List Nat) : Bool :=
  args.length == f.params.length &&
    (f.params.zip args).all fun (p, v) => decide (TyVal ((tyMap f).get? p) v)

/-- Call `f` with `args`: `none` for `err` (ill-typed arguments, falling off the end of a
function with results, or a run that is not described). -/
def run (fuel : Nat) (f : Func) (args : List Nat) : Option Res :=
  if !argsOk f args then none else
  let σ : State := { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} }
  match exec fuel f.body σ with
  | .ret vs _ => some (.ret vs)
  | .trap r _ => some (.trap r)
  | .next _ => if f.results.isEmpty then some (.ret []) else none
  | _ => none

/-- `g` refines `f`: whenever `f` returns or traps, `g` does the same (with enough fuel).
A run of `f` that is `err` constrains nothing. -/
def Refines (f g : Func) : Prop :=
  ∀ (args : List Nat) (fuel : Nat) (r : Res), run fuel f args = some r →
    ∃ fuel', run fuel' g args = some r

/-! ## Well-typed functions

The typing rules of `IR.lean` that the soundness proof uses, for the instructions this file
describes (exact and relaxed forms): each operand of a `bv w` operation is a `bv w` local or
an immediate below `2^w`, each destination has the type of its value. -/

/-- Operand `o` has type `t` under the local types `tm`. -/
def OpTy (tm : Std.HashMap LocalId VTy) (o : Operand) (t : VTy) : Prop :=
  match o with
  | .imm w n => t = .bv w ∧ n < w.modulus
  | .local x => tm.get? x = some t

def InstTy (tm : Std.HashMap LocalId VTy) (results : List VTy) : Inst → Prop
  | .bin d op w a b => OpTy tm a (.bv w) ∧ OpTy tm b (.bv w) ∧
      (if op.isComparison then ∃ v, tm.get? d = some (.bv v) else tm.get? d = some (.bv w))
  | .not d w a => OpTy tm a (.bv w) ∧ tm.get? d = some (.bv w)
  | .zext d f t a => OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t) ∧ f.bits ≤ t.bits
  | .trunc d f t a => OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t)
  | .sext d f t a => OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t)
  | .select d ty c a b => (∃ v, OpTy tm c (.bv v)) ∧ OpTy tm a ty ∧ OpTy tm b ty ∧
      tm.get? d = some ty
  | .mov d a => ∃ t, OpTy tm a t ∧ tm.get? d = some t
  | .ret vs => vs.length = results.length ∧ ∀ p ∈ vs.zip results, OpTy tm p.1 p.2
  | _ => True

/-- Every instruction of `xs` (at any depth) is well typed. -/
def AllTy (tm : Std.HashMap LocalId VTy) (results : List VTy) : List Inst → Prop
  | [] => True
  | i :: rest => InstTy tm results i ∧ AllTy tm results rest ∧
      match i with
      | .block _ b | .loop _ b => AllTy tm results b
      | .ite _ t e => AllTy tm results t ∧ AllTy tm results e
      | _ => True

def WellTyped (f : Func) : Prop := AllTy (tyMap f) f.results f.body

/-! ## Fuel -/

/-- More fuel does not change a run that is not `err`. -/
theorem exec_mono : ∀ (n m : Nat) (xs : List Inst) (σ : State), exec n xs σ ≠ .err →
    exec (n + m) xs σ = exec n xs σ := by
  intro n
  induction n with
  | zero => intro m xs σ h; simp [exec] at h
  | succ n ih =>
    intro m xs σ h
    rw [show n + 1 + m = (n + m) + 1 by omega]
    cases xs with
    | nil => rfl
    | cons i rest =>
      have one : ∀ (o : Option Nat) (f : Nat → State),
          (match o with | some x => exec n rest (f x) | none => Out.err) ≠ .err →
          (match o with | some x => exec (n + m) rest (f x) | none => Out.err) =
            (match o with | some x => exec n rest (f x) | none => Out.err) := by
        intro o f h; cases o with
        | none => exact absurd rfl h
        | some x => exact ih m _ _ h
      cases i with
      | bin d op w a b =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> cases hb : opnd σ b <;> simp only [ha, hb] at h ⊢ <;>
          first | exact absurd rfl h | exact ih m _ _ h
      | not d w a => exact one (opnd σ a) _ h
      | zext d f t a => exact one (opnd σ a) _ h
      | trunc d f t a => exact one (opnd σ a) _ h
      | sext d f t a => exact one (opnd σ a) _ h
      | mov d a => exact one (opnd σ a) _ h
      | select d ty c a b =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c <;> cases ha : opnd σ a <;> cases hb : opnd σ b <;>
          simp only [hc, ha, hb] at h ⊢ <;> first | exact absurd rfl h | exact ih m _ _ h
      | assume c o =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          split
          · next hv => simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
      | ite c t e =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          have hb : exec n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih m _ _ hb]
          cases hx : exec n (if v ≠ 0 then t else e) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
          | _ => rfl
      | block l body =>
        simp only [exec] at h ⊢
        have hb : exec n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih m _ _ hb]
        cases hx : exec n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
        | _ => rfl
      | loop l body =>
        simp only [exec] at h ⊢
        have hb : exec n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih m _ _ hb]
        cases hx : exec n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
        | _ => rfl
      | brIf c l =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          split
          · rfl
          · next hv => simp only [hv, ↓reduceIte] at h; exact ih m _ _ h
      | ret vs => simp only [exec]
      | trap r k => simp only [exec]
      | br l => simp only [exec]
      | _ => simp [exec] at h

end Clever.Flow.FlowSem
