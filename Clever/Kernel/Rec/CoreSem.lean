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
  /-- A sequence (`Array<T, n>`, `Slice<T>`, `Buf<T>` / `Bytes`): its element type and elements. -/
  | seq (elemTy : Ty) (xs : List DV)
  deriving Inhabited

/-- The values of the locals in scope. -/
abbrev VEnv := List (String × DV)

def setVar (ρ : VEnv) (x : String) (v : DV) : VEnv := (x, v) :: ρ.filter (·.1 != x)

/-- Leaving a scope. -/
def restore (saved ρ : VEnv) : VEnv := saved.map fun (x, v0) => (x, (ρ.lookup x).getD v0)

mutual
/-- Equality of two values of one type: variant numbers and fields, components, elements. -/
def DV.beq : DV → DV → Bool
  | .bool a, .bool b => a == b
  | .word w a, .word w' b => decide (w = w') && a == b
  | .unit, .unit => true
  | .tup as, .tup bs => DV.beqs as bs
  | .vnt _ k as, .vnt _ j bs => k == j && DV.beqs as bs
  | .seq _ as, .seq _ bs => DV.beqs as bs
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
  | t, .seq ety xs => match eraseTyT t with
    | .buf e | .slice e => tyEq (eraseTyT ety) e && hasTyAll p e xs
    | .array e k => tyEq (eraseTyT ety) e && decide (xs.length = k) && hasTyAll p e xs
    | _ => false
def hasTys (p : Program) : List Ty → List DV → Bool
  | [], [] => true
  | t :: ts, v :: vs => hasTy p t v && hasTys p ts vs
  | _, _ => false
def hasTyAll (p : Program) (e : Ty) : List DV → Bool
  | [] => true
  | v :: vs => hasTy p e v && hasTyAll p e vs
end

/-- Convert a word index to `Nat`; a word wider than 64 bits traps when `≥ 2^64`. -/
def idxToNat : DV → R Nat
  | .word w n => if w.bits ≤ 64 then .ok n else if n < 2 ^ 64 then .ok n else .trap
  | _ => .err

/-- The zero value of a scalar type (for `Buf.zeros`). -/
def zeroOfTy : Ty → Option DV
  | .uint w | .sint w => some (.word w 0)
  | .bool => some (.bool false)
  | _ => none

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
a value (a statement's is `unit`) and the locals, by a `return` with the function's result and
the locals at the return (for `&mut` parameters), or by a `break` with the locals. -/
inductive Out where
  | val (v : DV) (ρ : VEnv)
  | ret (v : DV) (ρ : VEnv)
  | brk (ρ : VEnv)
  deriving Inhabited

/-- Leaving a scope on every way out of it. -/
def Out.scope (saved : VEnv) : Out → Out
  | .val v ρ => .val v (restore saved ρ)
  | .ret v ρ => .ret v (restore saved ρ)
  | .brk ρ => .brk (restore saved ρ)

/-- A resolved `&mut` place for write-back after a call: a local variable or an indexed slot
whose index was evaluated before the call. -/
inductive MutSlot where
  | var (ty : Ty) (x : String)
  | index (x : String) (k : Nat)
  deriving Inhabited

/-- Write back a list of `&mut` outputs to their pre-evaluated slots in order. -/
def writeMuts (p : Program) (ρ : VEnv) : List MutSlot → List DV → R VEnv
  | [], [] => .ok ρ
  | .var ty x :: ss, v :: vs =>
    if hasTy p ty v then writeMuts p (setVar ρ x v) ss vs else .err
  | .index x k :: ss, v :: vs =>
    if ss.length != vs.length then .err else
    match ρ.lookup x with
    | some (.seq e xs) =>
      if k < xs.length then
        if hasTy p e v then writeMuts p (setVar ρ x (.seq e (xs.set k v))) ss vs else .err
      else .trap
    | _ => .err
  | _, _ => .err

/-- Read the final values of a function's `&mut` parameters from `ρ`, checking their types. -/
def readMutOuts (p : Program) (ρ : VEnv) : List Param → Option (List DV)
  | [] => some []
  | q :: qs =>
    match ρ.lookup q.name, readMutOuts p ρ qs with
    | some v, some vs => if hasTy p q.ty v then some (v :: vs) else none
    | _, _ => none

/-- `val (a, _, c) = (x, y, z)`: each named component bound in order. -/
def bindTuple : VEnv → List (Option String × Ty) → List DV → VEnv
  | ρ, (some x, _) :: ns, v :: vs => bindTuple (setVar ρ x v) ns vs
  | ρ, (none, _) :: ns, _ :: vs => bindTuple ρ ns vs
  | ρ, _, _ => ρ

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
    let (vs, ms, ρ1) ← evalArgsMut n p ρ args
    if ms.isEmpty then
      let (r, mouts) ← callFnMut n p f vs
      if mouts.isEmpty then pure (r, ρ1) else .err
    else
      let (r, mouts) ← callFnMut n p f vs
      let ρ2 ← writeMuts p ρ1 ms mouts
      pure (r, ρ2)
  | .ofPlace _ pl => do let v ← readPlace p ρ pl; pure (v, ρ)
  | .arrayLit t es => do
    let (vs, ρ1) ← evals n p ρ es
    match eraseTyT t with
    | .array e _ => typed p t (.seq e vs) ρ1
    | _ => .err
  | .arrayRepeat t e k => do
    let (v, ρ1) ← eval n p ρ e
    match eraseTyT t with
    | .array ety _ => if k < 2 ^ 64 then typed p t (.seq ety (List.replicate k v)) ρ1 else .err
    | _ => .err
  | .index t _ arr i _ => do
    let (av, ρ1) ← eval n p ρ arr
    let (iv, ρ2) ← eval n p ρ1 i
    match av with
    | .seq ety xs =>
      let k ← idxToNat iv
      match xs[k]? with
      | some x => if hasTy p ety x && hasTy p t x then pure (x, ρ2) else .err
      | none => .trap
    | _ => .err
  | .sliceOp t _ op pls args _ =>
    match op, pls, args with
    | .bufShare, [pl], [] => do let v ← readPlace p ρ pl; pure (v, ρ)
    | .len, [pl], [] => do
      let v ← readPlace p ρ pl
      match v with
      | .seq _ xs => if xs.length < 2 ^ 64 then pure (.word .w64 xs.length, ρ) else .err
      | _ => .err
    | .bufNew, [], [] =>
      match eraseTyT t with
      | .buf e => pure (.seq e [], ρ)
      | _ => .err
    | .bufWithCap, [], [e] => do
      let (_, ρ1) ← eval n p ρ e
      match eraseTyT t with
      | .buf ety => pure (.seq ety [], ρ1)
      | _ => .err
    | .bufLit bytes, [], [] =>
      match eraseTyT t with
      | .buf .u8 => pure (.seq .u8 (bytes.map fun b => .word .w8 (b % 256)), ρ)
      | _ => .err
    | .bufOfSlice, [pl], [] => do
      let v ← readPlace p ρ pl
      match v, eraseTyT t with
      | .seq e0 xs, .buf e => if tyEq (eraseTyT e0) e then typed p t (.seq e xs) ρ else .err
      | _, _ => .err
    | .bufZeros, [], [e] => do
      let (nv, ρ1) ← eval n p ρ e
      let k ← idxToNat nv
      match eraseTyT t with
      | .buf ety =>
        match zeroOfTy ety with
        | some z => pure (.seq ety (List.replicate k z), ρ1)
        | none => .err
      | _ => .err
    | .bufPush, [.var _ x _], [v] => do
      match ρ.lookup x with
      | some (.seq e xs) =>
        let (val, ρ1) ← eval n p ρ v
        if hasTy p e val then pure (.unit, setVar ρ1 x (.seq e (xs ++ [val]))) else .err
      | _ => .err
    | .bufAppend, [.var _ x _, pl2], [] => do
      match ρ.lookup x with
      | some (.seq e xs) =>
        let v2 ← readPlace p ρ pl2
        match v2 with
        | .seq e2 ys =>
          if tyEq (eraseTyT e2) (eraseTyT e) && hasTyAll p e ys then
            pure (.unit, setVar ρ x (.seq e (xs ++ ys)))
          else .err
        | _ => .err
      | _ => .err
    | .bufTruncate, [.var _ x _], [e] => do
      match ρ.lookup x with
      | some (.seq e' xs) =>
        let (nv, ρ1) ← eval n p ρ e
        let k ← idxToNat nv
        pure (.unit, setVar ρ1 x (.seq e' (xs.take k)))
      | _ => .err
    | .bufResize, [.var _ x _], [ne, fe] | .bufResizeUninit, [.var _ x _], [ne, fe] => do
      match ρ.lookup x with
      | some (.seq e xs) =>
        let (nv, ρ1) ← eval n p ρ ne
        let (fv, ρ2) ← eval n p ρ1 fe
        let k ← idxToNat nv
        if xs.length < 2 ^ 64 && hasTy p e fv then
          let xs' := if k ≤ xs.length then xs.take k else xs ++ List.replicate (k - xs.length) fv
          pure (.unit, setVar ρ2 x (.seq e xs'))
        else .err
      | _ => .err
    | .bufSwap, [pl], [] => do
      let _ ← readPlace p ρ pl
      pure (.unit, ρ)
    | .bufSwap, [.var _ x _], [ie, je] => do
      match ρ.lookup x with
      | some (.seq e xs) =>
        let (iv, ρ1) ← eval n p ρ ie
        let (jv, ρ2) ← eval n p ρ1 je
        let ii ← idxToNat iv
        let jj ← idxToNat jv
        match xs[ii]?, xs[jj]? with
        | some vx, some vy => pure (.unit, setVar ρ2 x (.seq e ((xs.set ii vy).set jj vx)))
        | _, _ => .trap
      | _ => .err
    | .copyFrom, [.var _ x _, pl2], [] => do
      match ρ.lookup x with
      | some (.seq e xs) =>
        let v2 ← readPlace p ρ pl2
        match v2 with
        | .seq e2 ys =>
          if tyEq (eraseTyT e2) (eraseTyT e) && xs.length < 2 ^ 64 && ys.length < 2 ^ 64 then
            if xs.length == ys.length then
              if hasTyAll p e ys then pure (.unit, setVar ρ x (.seq e ys)) else .err
            else .trap
          else .err
        | _ => .err
      | _ => .err
    | .fill, [.var _ x _], [fe] => do
      match ρ.lookup x with
      | some (.seq e xs) =>
        let (fv, ρ1) ← eval n p ρ fe
        if xs.length < 2 ^ 64 && hasTy p e fv then
          pure (.unit, setVar ρ1 x (.seq e (List.replicate xs.length fv)))
        else .err
      | _ => .err
    | _, _, _ => .err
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
  | .assign _ (.index _ _ (.var _ x _) i _) value => do
    match ρ.lookup x with
    | some (.seq _ xs) =>
      let (iv, ρ1) ← eval n p ρ i
      let k ← idxToNat iv
      if k < xs.length then
        let (v, ρ2) ← eval n p ρ1 value
        match ρ2.lookup x with
        | some (.seq e' xs') =>
          if k < xs'.length then
            if hasTy p e' v then pure (setVar ρ2 x (.seq e' (xs'.set k v))) else .err
          else .trap
        | _ => .err
      else .trap
    | _ => .err
  | .expr _ e => do
    let (_, ρ1) ← eval n p ρ e
    pure ρ1
  | .letTuple _ names init => do
    let (v, ρ1) ← eval n p ρ init
    match v with
    | .tup vs => if vs.length = names.length then pure (bindTuple ρ1 names vs) else .err
    | _ => .err
  | .forRange _ x w (.lit _ a) (.lit _ b) body =>
    if b ≤ a + 64 && b < 2 ^ w.bits then do
      let ρ1 ← evalForUnroll n p ρ x w a (b - a) body
      pure (restore ρ ρ1)
    else .err
  | _ => .err

/-- Unrolled `for (x in a until a + count)` (no `return`/`break`). -/
def evalForUnroll : Nat → Program → VEnv → String → Width → Nat → Nat → List Stmt → R VEnv
  | 0, _, _, _, _, _, _, _ => .err
  | _ + 1, _, ρ, _, _, _, 0, _ => .ok ρ
  | n + 1, p, ρ, x, w, cur, k + 1, body => do
    let ρ1 ← execs n p (setVar ρ x (.word w cur)) body
    evalForUnroll n p ρ1 x w (cur + 1) k body
termination_by structural n _ _ _ _ _ _ _ => n

/-- Call arguments left to right (without `&mut`). -/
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

/-- Call arguments left to right, including `&mut` arguments (recording their write-back slots). -/
def evalArgsMut : Nat → Program → VEnv → List CallArg → R (List DV × List MutSlot × VEnv)
  | 0, _, _, _ => .err
  | _ + 1, _, ρ, [] => .ok ([], [], ρ)
  | n + 1, p, ρ, a :: as => do
    match a with
    | .val e | .refTemp e =>
      let (v, ρ1) ← eval n p ρ e
      let (vs, ms, ρ2) ← evalArgsMut n p ρ1 as
      pure (v :: vs, ms, ρ2)
    | .ref pl =>
      let v ← readPlace p ρ pl
      let (vs, ms, ρ2) ← evalArgsMut n p ρ as
      pure (v :: vs, ms, ρ2)
    | .refMut (.var t x _) =>
      match ρ.lookup x with
      | some v =>
        let (vs, ms, ρ2) ← evalArgsMut n p ρ as
        pure (v :: vs, .var t x :: ms, ρ2)
      | none => .err
    | .refMut (.index t _ (.var _ x _) i _) =>
      match ρ.lookup x with
      | some (.seq ety xs) =>
        let (iv, ρ1) ← eval n p ρ i
        let k ← idxToNat iv
        match xs[k]? with
        | some v =>
          if hasTy p ety v && hasTy p t v then
            let (vs, ms, ρ2) ← evalArgsMut n p ρ1 as
            pure (v :: vs, .index x k :: ms, ρ2)
          else .err
        | none => .trap
      | _ => .err
    | .refMut _ => .err

/-- Call `f` on argument values, returning its result and the final values of its `&mut`
parameters (empty when `f` has none). -/
def callFnMut : Nat → Program → String → List DV → R (DV × List DV)
  | 0, _, _, _ => .err
  | n + 1, p, f, vs =>
    match p.findFunc? f with
    | none => .err
    | some fn =>
      if fn.isExtern || fn.isSuspend || !fn.decreases.isEmpty || fn.params.length != vs.length ||
          !hasTys p (fn.params.map (·.ty)) vs then .err
      else match fn.body with
        | none => .err
        | some body => do
          let ρ ← checkReqs n p (bindArgs fn.params vs []) fn.requires
          let o ← evalK n p ρ body
          let muts := fn.params.filter (·.mode == .refMut)
          match o with
          | .val v ρ' | .ret v ρ' =>
            if hasTy p fn.ret v then
              match readMutOuts p ρ' muts with
              | some mvs => pure (v, mvs)
              | none => .err
            else .err
          | .brk _ => .err

/-- Call `f` without `&mut` parameters. -/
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
          | .val v _ | .ret v _ => if hasTy p fn.ret v then pure v else .err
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
  | .assign _ (.index _ _ (.var _ x _) i _) value => do
    match ρ.lookup x with
    | some (.seq _ xs) =>
      let o0 ← evalK n p ρ i
      match o0 with
      | .val iv ρ1 =>
        let k ← idxToNat iv
        if k < xs.length then
          let o ← evalK n p ρ1 value
          match o with
          | .val v ρ2 =>
            match ρ2.lookup x with
            | some (.seq e' xs') =>
              if k < xs'.length then
                if hasTy p e' v then pure (.val .unit (setVar ρ2 x (.seq e' (xs'.set k v)))) else .err
              else .trap
            | _ => .err
          | o => pure o
        else .trap
      | o0 => pure o0
    | _ => .err
  | .expr _ e => do
    let o ← evalK n p ρ e
    match o with
    | .val _ ρ1 => pure (.val .unit ρ1)
    | o => pure o
  | .ret _ e => do
    let o ← evalK n p ρ e
    match o with
    | .val v ρ1 => pure (.ret v ρ1)
    | o => pure o
  | .brk _ => pure (.brk ρ)
  | .forRange _ x w lo hi body => do
    let (lv, ρ1) ← eval n p ρ lo
    let (hv, ρ2) ← eval n p ρ1 hi
    match lv, hv with
    | .word wl a, .word wh b =>
      if wl = w ∧ wh = w ∧ (ρ2.lookup x).isNone then
        evalFor n p ρ2 x w a b body
      else .err
    | _, _ => .err
  | .while _ c meas body => evalWhile n p ρ c meas true 0 body
  | s => do let ρ1 ← exec n p ρ s; pure (.val .unit ρ1)

/-- Runtime-bound `for (x in i until hi)` (may `break` or `return`). -/
def evalFor : Nat → Program → VEnv → String → Width → Nat → Nat → List Stmt → R Out
  | 0, _, _, _, _, _, _, _ => .err
  | n + 1, p, ρ, x, w, i, hi, body =>
    if i < hi then do
      let o ← execsK n p (setVar ρ x (.word w i)) body
      match o with
      | .val _ ρ1 => evalFor n p (restore ρ ρ1) x w (i + 1) hi body
      | .brk ρ1 => pure (.val .unit (restore ρ ρ1))
      | .ret v ρ1 => pure (.ret v (restore ρ ρ1))
    else pure (.val .unit ρ)

/-- `while (c) decreases (meas)` (may `break` or `return`; traps if measure does not decrease). -/
def evalWhile : Nat → Program → VEnv → Expr → Option Expr → Bool → Nat → List Stmt → R Out
  | 0, _, _, _, _, _, _, _ => .err
  | n + 1, p, ρ, c, meas, first, prev, body => do
    let (cv, ρ1) ← eval n p ρ c
    match cv with
    | .bool false => pure (.val .unit ρ1)
    | .bool true =>
      match meas with
      | none => do
        let o ← execsK n p ρ1 body
        match o with
        | .val _ ρ2 => evalWhile n p (restore ρ1 ρ2) c none false 0 body
        | .brk ρ2 => pure (.val .unit (restore ρ1 ρ2))
        | .ret v ρ2 => pure (.ret v (restore ρ1 ρ2))
      | some m => do
        let (mv, ρ2) ← eval n p ρ1 m
        match mv with
        | .word _ cur =>
          if first || cur < prev then do
            let o ← execsK n p ρ2 body
            match o with
            | .val _ ρ3 => evalWhile n p (restore ρ2 ρ3) c (some m) false cur body
            | .brk ρ3 => pure (.val .unit (restore ρ2 ρ3))
            | .ret v ρ3 => pure (.ret v (restore ρ2 ρ3))
          else .trap
        | _ => .err
    | _ => .err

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

/-- Evaluate the claim of a law that may contain loops or `&mut` calls (`evalK`), at typed
argument values. -/
def lawK (n : Nat) (p : Program) (l : Clever.Core.Law) (args : List DV) : R Bool :=
  if l.params.length = args.length ∧ hasTys p (l.params.map (·.ty)) args then
    match evalK n p (bindArgs l.params args []) l.claim with
    | .ok (.val (.bool b) _) => .ok b
    | .ok _ => .err
    | .trap => .trap
    | .err => .err
  else .err

end Clever.Kernel.Rec.CoreSem
