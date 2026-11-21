import Clever.Kernel.CoreSem
import Clever.Kernel.Rec.CoreTy

/-!
# Clever.Kernel.Rec.CoreSem — a total reference semantics of Core's data fragment

The meaning the data kernel's translation (`Clever/Kernel/Rec/FromCore.lean`) is proven to
preserve (`Clever/Kernel/Rec/FromCoreSound.lean`). It extends the scalar semantics of the word
kernel (`Clever/Kernel/CoreSem.lean`, whose outcome monad `R`, binary operators and casts it
reuses unchanged) with the values of data:

* `Bool`, `U8`..`U128` and `I8`..`I128` (a signed value is its two's-complement bits, as in
  Core's `Value.sint`);
* `Unit`;
* a **tuple or a record**: the list of its components, in declaration order;
* a value of an **enum** (also `T?` and `Result`): its type, its variant number (as Core's
  `Expr.construct` and `Expr.cases` name variants) and its fields in order.

An outcome is a value, a **trap** (checked arithmetic, division by zero, a shift amount out of
range, a failed checked cast, `unreachable`, a failed `!!`), or `err`: "not described here" — a
construct outside the fragment (calls, loops, `return`, `break`, arrays, slices, heap values,
primitives, intrinsics, signed arithmetic and signed conversions), ill-typed Core (a value that
is not of the type Core gives it, where the meaning depends on the type), or running out of fuel.
The preservation theorem says nothing about an `err` run.

Equality of two values of one type compares them structurally: variant numbers and fields, the
components of tuples and records. `String` is `Bytes` (`Strings.erase`, `eraseTyT`): a type is
read after erasure, as every pass after the front end reads it.

Scoping is that of the word semantics: a block, a branch of an `if`, an arm of a `when` and the
right operand of `&&`/`||` keep the locals in scope before them, with their new values; the
locals they declare go out of scope (`restore`).
-/

namespace Clever.Kernel.Rec.CoreSem

open Clever.Core
open Clever.Kernel.CoreSem (R)

/-- Values of the data fragment. -/
inductive DV where
  | bool (b : Bool)
  | word (w : Width) (n : Nat)
  | unit
  /-- A tuple or a record: its components. -/
  | tup (vs : List DV)
  /-- Variant `k` of the enum type `t`, its fields. -/
  | vnt (t : Ty) (k : Nat) (fs : List DV)
  deriving Inhabited

/-- The values of the locals in scope. -/
abbrev VEnv := List (String × DV)

def setVar (ρ : VEnv) (x : String) (v : DV) : VEnv := (x, v) :: ρ.filter (·.1 != x)

/-- Leaving a scope. -/
def restore (saved ρ : VEnv) : VEnv := saved.map fun (x, v0) => (x, (ρ.lookup x).getD v0)

mutual
/-- Equality of two values of one type: variant numbers and fields, components. -/
def DV.beq : DV → DV → Bool
  | .bool a, .bool b => a == b
  | .word w a, .word w' b => decide (w = w') && a == b
  | .unit, .unit => true
  | .tup as, .tup bs => DV.beqs as bs
  | .vnt _ k as, .vnt _ j bs => k == j && DV.beqs as bs
  | _, _ => false
def DV.beqs : List DV → List DV → Bool
  | [], [] => true
  | a :: as, b :: bs => DV.beq a b && DV.beqs as bs
  | _, _ => false
end

mutual
/-- `v` is a value of type `t` (read after erasure). Record fields and enum payloads are the
program's declarations. -/
def hasTy (p : Program) : Ty → DV → Bool
  | t, .bool _ => match eraseTyT t with
    | .bool => true
    | _ => false
  | t, .word w n => match eraseTyT t with
    | .uint w' | .sint w' => decide (w' = w) && decide (n < 2 ^ w.bits)
    | _ => false
  | t, .unit => match eraseTyT t with
    | .unit => true
    | _ => false
  | t, .tup vs => match eraseTyT t with
    | .tuple ts => hasTys p ts vs
    | .record r => match p.findData? r with
      | some d => hasTys p (d.fields.map (·.ty)) vs
      | none => false
    | _ => false
  | t, .vnt t' k fs => match eraseTyT t with
    | .adt n as =>
      tyEq (eraseTyT t') (.adt n as) &&
      match RecordEnv.enumDef? p.datas (.adt n as) with
      | some dd => match dd.variants[k]? with
        | some vd => hasTys p (vd.fields.map (·.ty)) fs
        | none => false
      | none => false
    | _ => false
def hasTys (p : Program) : List Ty → List DV → Bool
  | [], [] => true
  | t :: ts, v :: vs => hasTy p t v && hasTys p ts vs
  | _, _ => false
end

/-- A scalar value as the word semantics has it. -/
def DV.scalar : DV → Option Value
  | .bool b => some (.bool b)
  | .word w n => some (.uint w n)
  | _ => none

def ofValue : Value → R DV
  | .bool b => .ok (.bool b)
  | .uint w n => .ok (.word w n)
  | _ => .err

/-- A binary operator; `t` is the type of the operands (for equality). Equality is defined on
every type; the other operators are the word semantics' (`CoreSem.evalBin`, unsigned and
Boolean: a signed operator is not described). -/
def evalBin (p : Program) (t : Ty) (op : BinOp) (x y : DV) : R DV :=
  match op with
  | .eq => if hasTy p t x && hasTy p t y then .ok (.bool (DV.beq x y)) else .err
  | .ne => if hasTy p t x && hasTy p t y then .ok (.bool (!DV.beq x y)) else .err
  | op => match x.scalar, y.scalar with
    | some a, some b => Clever.Kernel.CoreSem.evalBin op a b >>= ofValue
    | _, _ => .err

/-- A conversion of a scalar (`CoreSem.evalCast`). -/
def evalCast (t : Ty) (k : CastKind) (v : DV) : R DV :=
  match v.scalar with
  | some a => Clever.Kernel.CoreSem.evalCast t k a >>= ofValue
  | none => .err

/-- A constant's value, if it is a `Bool` or an unsigned word. -/
def constVal (p : Program) (x : String) : R DV :=
  match p.findConst? x with
  | some c => match c.value with
    | .bool b => .ok (.bool b)
    | .uint w n => if n < 2 ^ w.bits then .ok (.word w n) else .err
    | _ => .err
  | none => .err

/-- A value checked against the type Core gives it. -/
def typed (p : Program) (t : Ty) (v : DV) (ρ : VEnv) : R (DV × VEnv) :=
  if hasTy p t v then .ok (v, ρ) else .err

/-- The number of fields of variant `k` of enum type `t`. -/
def arity? (p : Program) (t : Ty) (k : Nat) : Option Nat :=
  match RecordEnv.enumDef? p.datas t with
  | some dd => dd.variants[k]?.map (·.fields.length)
  | none => none

/-- The body of the first arm of a `when` that matches variant `k`. -/
def pick : List CaseArm → Nat → Option Expr
  | [], _ => none
  | .mk vs b :: arms, k => if vs.contains k then some b else pick arms k

mutual

/-- Evaluate an expression: its value and the locals after it. -/
def eval : Nat → Program → VEnv → Expr → R (DV × VEnv)
  | 0, _, _, _ => .err
  | n + 1, p, ρ, e =>
  match e with
  | .lit t k =>
    match t with
    | .uint w | .sint w => if k < 2 ^ w.bits then .ok (.word w k, ρ) else .err
    | _ => .err
  | .boolLit _ b => .ok (.bool b, ρ)
  | .unit _ => .ok (.unit, ρ)
  | .var _ x _ =>
    match ρ.lookup x with
    | some v => .ok (v, ρ)
    | none => .err
  | .const _ x => do let v ← constVal p x; pure (v, ρ)
  | .unary _ op a => do
    let (v, ρ1) ← eval n p ρ a
    match op, v with
    | .bnot, .word w x => pure (.word w (2 ^ w.bits - 1 - x), ρ1)
    | .not, .bool b => pure (.bool !b, ρ1)
    | _, _ => .err
  | .binary _ _ .and a b => do
    let (v, ρ1) ← eval n p ρ a
    match v with
    | .bool true => do
      let (u, ρ2) ← eval n p ρ1 b
      match u with
      | .bool c => pure (.bool c, restore ρ1 ρ2)
      | _ => .err
    | .bool false => pure (.bool false, ρ1)
    | _ => .err
  | .binary _ _ .or a b => do
    let (v, ρ1) ← eval n p ρ a
    match v with
    | .bool false => do
      let (u, ρ2) ← eval n p ρ1 b
      match u with
      | .bool c => pure (.bool c, restore ρ1 ρ2)
      | _ => .err
    | .bool true => pure (.bool true, ρ1)
    | _ => .err
  | .binary _ _ op a b => do
    let (x, ρ1) ← eval n p ρ a
    let (y, ρ2) ← eval n p ρ1 b
    let r ← evalBin p a.ty op x y
    pure (r, ρ2)
  | .cast t k a =>
    if a.ty.isSInt || t.isSInt then .err else do
    let (v, ρ1) ← eval n p ρ a
    let r ← evalCast t k v
    pure (r, ρ1)
  | .ite _ c a b => do
    let (v, ρ1) ← eval n p ρ c
    match v with
    | .bool true => do let (r, ρ2) ← eval n p ρ1 a; pure (r, restore ρ1 ρ2)
    | .bool false => do let (r, ρ2) ← eval n p ρ1 b; pure (r, restore ρ1 ρ2)
    | _ => .err
  | .block _ ss r => do
    let ρ1 ← execs n p ρ ss
    let (v, ρ2) ← eval n p ρ1 r
    pure (v, restore ρ ρ2)
  | .unreachable _ => .trap
  | .unwrapFail _ _ => .trap
  | .tuple t es => do
    let (vs, ρ1) ← evals n p ρ es
    typed p t (.tup vs) ρ1
  | .record t _ es => do
    let (vs, ρ1) ← evals n p ρ es
    typed p t (.tup vs) ρ1
  | .field t recv r _ i => do
    let (v, ρ1) ← eval n p ρ recv
    match v, p.findData? r with
    | .tup vs, some d =>
      if vs.length = d.fields.length then
        match vs[i]? with
        | some x => typed p t x ρ1
        | none => .err
      else .err
    | _, _ => .err
  | .construct t k es => do
    let (vs, ρ1) ← evals n p ρ es
    typed p t (.vnt t k vs) ρ1
  | .variantField t a k i => do
    let (v, ρ1) ← eval n p ρ a
    match v with
    | .vnt _ j fs =>
      if j = k ∧ arity? p a.ty k = some fs.length then
        match fs[i]? with
        | some x => typed p t x ρ1
        | none => .err
      else .err
    | _ => .err
  | .cases _ s arms d => do
    let (v, ρ1) ← eval n p ρ s
    match v with
    | .vnt _ k _ =>
      match pick arms k with
      | some body => do let (r, ρ2) ← eval n p ρ1 body; pure (r, restore ρ1 ρ2)
      | none =>
        match d with
        | some body => do let (r, ρ2) ← eval n p ρ1 body; pure (r, restore ρ1 ρ2)
        | none => .err
    | _ => .err
  | _ => .err

/-- Expressions left to right. -/
def evals : Nat → Program → VEnv → List Expr → R (List DV × VEnv)
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ([], ρ)
  | n + 1, p, ρ, e :: es => do
    let (v, ρ1) ← eval n p ρ e
    let (vs, ρ2) ← evals n p ρ1 es
    pure (v :: vs, ρ2)

def execs : Nat → Program → VEnv → List Stmt → R VEnv
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ρ
  | n + 1, p, ρ, s :: ss => do
    let ρ1 ← exec n p ρ s
    execs n p ρ1 ss

def exec : Nat → Program → VEnv → Stmt → R VEnv
  | 0, _, _, _ => .err
  | n + 1, p, ρ, s =>
  match s with
  | .let _ x _ _ init => do
    let (v, ρ1) ← eval n p ρ init
    pure (setVar ρ1 x v)
  | .assign _ (.var _ x _) value => do
    let (v, ρ1) ← eval n p ρ value
    pure (setVar ρ1 x v)
  | .expr _ e => do
    let (_, ρ1) ← eval n p ρ e
    pure ρ1
  | .letTuple _ names init => do
    let (v, ρ1) ← eval n p ρ init
    match v with
    | .tup vs => if vs.length = names.length then pure (bindTuple ρ1 names vs) else .err
    | _ => .err
  | _ => .err

/-- `val (a, _, c) = (x, y, z)`: each named component bound in order. -/
def bindTuple : VEnv → List (Option String × Ty) → List DV → VEnv
  | ρ, (some x, _) :: ns, v :: vs => bindTuple (setVar ρ x v) ns vs
  | ρ, (none, _) :: ns, _ :: vs => bindTuple ρ ns vs
  | ρ, _, _ => ρ

end

/-- The fuel `law` is run with by the tests. -/
def fuel : Nat := 100000

/-- Bind a law's parameters to argument values, in order. -/
def bindArgs : List Param → List DV → VEnv → VEnv
  | q :: qs, v :: vs, ρ => bindArgs qs vs (setVar ρ q.name v)
  | _, _, ρ => ρ

/-- Evaluate the claim of a law at argument values, each of its parameter's type. -/
def law (n : Nat) (p : Program) (l : Clever.Core.Law) (args : List DV) : R Bool :=
  if l.params.length = args.length ∧ hasTys p (l.params.map (·.ty)) args then
    match eval n p (bindArgs l.params args []) l.claim with
    | .ok (.bool b, _) => .ok b
    | .ok _ => .err
    | .trap => .trap
    | .err => .err
  else .err

end Clever.Kernel.Rec.CoreSem
