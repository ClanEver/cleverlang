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
range, a failed checked cast, `unreachable`, a failed `!!`, a false `requires`), or `err`: "not
described here" — a construct outside the fragment (loops, `&mut` arguments, arrays, slices,
heap values, primitives, intrinsics, signed arithmetic and signed conversions, functions with a
`decreases` measure), ill-typed Core (a value that is not of the type Core gives it, where the
meaning depends on the type), or running out of fuel. The preservation theorem says nothing
about an `err` run.

**Calls** (`callFn`) are those of the word semantics (`Clever/Kernel/CoreSem.lean`): the
arguments left to right (a `&` argument reads its place, `readPlace`), the parameters bound, the
`requires` checked in order, then the body. A body may `return` from inside a block, a branch or
an arm (`evalK`, `execsK`: an outcome is a value, a `return` or a `break`, `Out`); `eval` is the
meaning of an expression with no `return` or `break` inside, which `evalK` agrees with.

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

/-- The value at a place that is read (a `&` argument, `x.share()`, `Expr.ofPlace`): a local,
a constant, a field of a record or of a variant at a place. Reading evaluates nothing. -/
def readPlace (p : Program) (ρ : VEnv) : Place → R DV
  | .var _ x _ =>
    match ρ.lookup x with
    | some v => .ok v
    | none => .err
  | .const _ x => constVal p x
  | .field t base r _ i => do
    let v ← readPlace p ρ base
    match v, p.findData? r with
    | .tup vs, some d =>
      if vs.length = d.fields.length then
        match vs[i]? with
        | some x => if hasTy p t x then .ok x else .err
        | none => .err
      else .err
    | _, _ => .err
  | .variantField t base k i => do
    let v ← readPlace p ρ base
    match v with
    | .vnt _ j fs =>
      if j = k ∧ arity? p base.ty k = some fs.length then
        match fs[i]? with
        | some x => if hasTy p t x then .ok x else .err
        | none => .err
      else .err
    | _ => .err
  | _ => .err

/-- Bind a function's or a law's parameters to argument values, in order. -/
def bindArgs : List Param → List DV → VEnv → VEnv
  | q :: qs, v :: vs, ρ => bindArgs qs vs (setVar ρ q.name v)
  | _, _, ρ => ρ

/-- How an expression or a statement list ends when it may `return` or `break`: normally with
a value (a statement's is `unit`) and the locals, by a `return` with the function's result,
or by a `break` with the locals. -/
inductive Out where
  | val (v : DV) (ρ : VEnv)
  | ret (v : DV)
  | brk (ρ : VEnv)
  deriving Inhabited

/-- Leaving a scope on every way out of it. -/
def Out.scope (saved : VEnv) : Out → Out
  | .val v ρ => .val v (restore saved ρ)
  | .ret v => .ret v
  | .brk ρ => .brk (restore saved ρ)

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
  | .call _ _ f args => do
    let (vs, ρ1) ← evalArgs n p ρ args
    let r ← callFn n p f vs
    pure (r, ρ1)
  | .ofPlace _ pl => do let v ← readPlace p ρ pl; pure (v, ρ)
  | .sliceOp _ _ .bufShare [pl] [] _ => do let v ← readPlace p ρ pl; pure (v, ρ)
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

/-- Call arguments left to right. -/
def evalArgs : Nat → Program → VEnv → List CallArg → R (List DV × VEnv)
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ([], ρ)
  | n + 1, p, ρ, a :: as => do
    let (v, ρ1) ← evalArg n p ρ a
    let (vs, ρ2) ← evalArgs n p ρ1 as
    pure (v :: vs, ρ2)

/-- One argument: by value, or a shared borrow of a place (its value: it cannot change during
the call). -/
def evalArg : Nat → Program → VEnv → CallArg → R (DV × VEnv)
  | 0, _, _, _ => .err
  | n + 1, p, ρ, a =>
    match a with
    | .val e | .refTemp e => eval n p ρ e
    | .ref pl => do let v ← readPlace p ρ pl; pure (v, ρ)
    | .refMut _ => .err

/-- Call `f` on argument values, each of its parameter's type: its parameters bound, its
`requires` checked in order (a false one traps), then its body; a `return` returns. The result
is checked against the function's type. A function with a `decreases` measure (whose calls
inside its recursive group are guarded, `recMeasure`) is not described here. -/
def callFn : Nat → Program → String → List DV → R DV
  | 0, _, _, _ => .err
  | n + 1, p, f, vs =>
    match p.findFunc? f with
    | none => .err
    | some fn =>
      if fn.isExtern || fn.isSuspend || fn.params.any (·.mode == .refMut) ||
          !fn.decreases.isEmpty || fn.params.length != vs.length ||
          !hasTys p (fn.params.map (·.ty)) vs then .err
      else match fn.body with
        | none => .err
        | some body => do
          let ρ ← checkReqs n p (bindArgs fn.params vs []) fn.requires
          let o ← evalK n p ρ body
          match o with
          | .val v _ | .ret v => if hasTy p fn.ret v then pure v else .err
          | .brk _ => .err

def checkReqs : Nat → Program → VEnv → List Requires → R VEnv
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ρ
  | n + 1, p, ρ, r :: rs => do
    let (v, ρ1) ← eval n p ρ r.clause
    match v with
    | .bool true => checkReqs n p ρ1 rs
    | .bool false => .trap
    | _ => .err

/-- Evaluate an expression that may `return` or `break` inside (in a block, a branch, an arm,
an operand). On an expression without them it is `eval`'s, one fuel later at every node
(`evalK_lift` in `Clever/Kernel/Rec/FromCoreSound/Calls.lean`): each construct here spends its
fuel as `eval` does, and every other one is `eval` with the fuel left. -/
def evalK : Nat → Program → VEnv → Expr → R Out
  | 0, _, _, _ => .err
  | n + 1, p, ρ, e =>
  match e with
  | .block _ ss r => do
    let o ← execsK n p ρ ss
    match o with
    | .val _ ρ1 => do let o2 ← evalK n p ρ1 r; pure (o2.scope ρ)
    | o => pure (o.scope ρ)
  | .ite _ c a b => do
    let o ← evalK n p ρ c
    match o with
    | .val (.bool true) ρ1 => do let o2 ← evalK n p ρ1 a; pure (o2.scope ρ1)
    | .val (.bool false) ρ1 => do let o2 ← evalK n p ρ1 b; pure (o2.scope ρ1)
    | .val _ _ => .err
    | o => pure o
  | .cases _ s arms d => do
    let o ← evalK n p ρ s
    match o with
    | .val (.vnt _ k _) ρ1 =>
      match pick arms k with
      | some body => do let o ← evalK n p ρ1 body; pure (o.scope ρ1)
      | none =>
        match d with
        | some body => do let o ← evalK n p ρ1 body; pure (o.scope ρ1)
        | none => .err
    | _ => .err
  | .binary _ _ .and a b => do
    let o ← evalK n p ρ a
    let .val v ρ1 := o | .err
    match v with
    | .bool true => do
      let o ← evalK n p ρ1 b
      match o with
      | .val (.bool c) ρ2 => pure (.val (.bool c) (restore ρ1 ρ2))
      | .val _ _ => .err
      | o => pure (o.scope ρ1)
    | .bool false => pure (.val (.bool false) ρ1)
    | _ => .err
  | .binary _ _ .or a b => do
    let o ← evalK n p ρ a
    let .val v ρ1 := o | .err
    match v with
    | .bool false => do
      let o ← evalK n p ρ1 b
      match o with
      | .val (.bool c) ρ2 => pure (.val (.bool c) (restore ρ1 ρ2))
      | .val _ _ => .err
      | o => pure (o.scope ρ1)
    | .bool true => pure (.val (.bool true) ρ1)
    | _ => .err
  | .binary _ _ op a b => do
    let o ← evalK n p ρ a
    match o with
    | .val x ρ1 => do
      let o2 ← evalK n p ρ1 b
      match o2 with
      | .val y ρ2 => do let r ← evalBin p a.ty op x y; pure (.val r ρ2)
      | o2 => pure o2
    | o => pure o
  | e => do let (v, ρ1) ← eval n p ρ e; pure (.val v ρ1)

/-- Statements that may `return` or `break`; a statement list ends normally with `unit`. -/
def execsK : Nat → Program → VEnv → List Stmt → R Out
  | 0, _, _, _ => .err
  | 1, _, _, [] => .err
  | _ + 2, _, ρ, [] => .ok (.val .unit ρ)
  | n + 1, p, ρ, s :: ss => do
    let o ← execK n p ρ s
    match o with
    | .val _ ρ1 => execsK n p ρ1 ss
    | o => pure o

def execK : Nat → Program → VEnv → Stmt → R Out
  | 0, _, _, _ => .err
  | n + 1, p, ρ, s =>
  match s with
  | .let _ x _ _ init => do
    let o ← evalK n p ρ init
    match o with
    | .val v ρ1 => pure (.val .unit (setVar ρ1 x v))
    | o => pure o
  | .assign _ (.var _ x _) value => do
    let o ← evalK n p ρ value
    match o with
    | .val v ρ1 => pure (.val .unit (setVar ρ1 x v))
    | o => pure o
  | .expr _ e => do
    let o ← evalK n p ρ e
    match o with
    | .val _ ρ1 => pure (.val .unit ρ1)
    | o => pure o
  | .ret _ e => do
    let o ← evalK n p ρ e
    match o with
    | .val v _ => pure (.ret v)
    | o => pure o
  | .brk _ => pure (.brk ρ)
  | s => do let ρ1 ← exec n p ρ s; pure (.val .unit ρ1)

end

/-- The fuel `law` is run with by the tests. -/
def fuel : Nat := 100000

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
