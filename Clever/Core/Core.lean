import Clever.Syntax.Token
import Clever.Core.Types

/-!
# Clever.Core.Core — typed Core IR

Produced by `Elab.elabProgram`, checked by `Ownership.checkProgram`, consumed by
`Flow.Lower.lowerProgram` and `Backend.LeanModel.emitLeanModel`.

## Invariants Elab guarantees (later passes may rely on them)
1. **Every `Expr` carries its type** (first constructor argument, read with `Expr.ty`).
2. **Names are resolved.** `var` refers to a parameter, a `let`, or a `for` variable of the
   enclosing function; `const` to a top-level constant; `call` to a `Func`; record names to a
   `DataDef`. Inside one function, **every binder name is unique** (Elab alpha-renames shadowed
   bindings), so later passes need no scope handling. Names may contain characters that are not
   valid identifiers in C/wasm/Lean (Elab uses `x'1` for renamed binders); backends mangle.
3. **Operands are well typed.** Binary arithmetic/bitwise/comparison operands have the same
   type (`uint w`, or `bool` for `eq`/`ne`/`and`/`or`/`band`/`bor`/`bxor`). Shift and rotate
   amounts have the **same type as the shifted value** (Elab zero-extends narrower amounts and
   types integer literals from context; a wider amount is a type error).
4. **No implicit conversions remain.** Every width change is an explicit `cast`.
5. **Literals are in range** for their type.
6. **Desugaring done by Elab:**
   * `when { c1 -> e1 … else -> e }` ⇒ nested `ite`.
   * `-e` ⇒ `binary (subChecked) (lit 0) e` (traps unless `e = 0`; v0 integers are unsigned).
   * Compound assignment `x op= e` ⇒ `assign x (binary op x e)` (the place is a variable or an
     index whose index expression Elab first binds to a temporary if it has effects).
   * `r.copy(f = v)` ⇒ `block [let tmp = r] (record R [tmp.f1, v, …])`.
   * Record construction with named arguments ⇒ fields in **declaration order**; if the source
     order differs, Elab first binds the arguments to temporaries in source order, so
     evaluation stays strictly left-to-right.
   * `if` without `else` (statement form) ⇒ `ite unit c t (block unit [] unit)`.
   * Expression-bodied functions `fun f(..): T = e` ⇒ `body = some e`.
7. **Check elision.** Every runtime check has exactly one representation, and Elab is the
   only pass that decides to drop one in Core. Flow optimizations may subsequently prove
   explicit guard branches unreachable; they must preserve every reachable trap. A trapping op (`BinOp.canTrap`) or an
   `index`/`Place.index` with `checked = true` traps at runtime on failure. Elab may replace a
   trapping op by its non-trapping form `BinOp.elide op` (`addChecked ↦ addWrap`,
   `subChecked ↦ subWrap`, `mulChecked ↦ mulWrap`, `udivChecked ↦ udivNZ`,
   `uremChecked ↦ uremNZ`, `shlChecked ↦ shlInRange`, `lshrChecked ↦ lshrInRange`), or set
   `checked = false`, **only** when it has proved the check cannot fail (v0: constant operands,
   a nonzero literal divisor, a literal shift amount `< w`, literal indices `< length`, `for`
   variables whose constant bounds fit). Lower never re-derives elision: it emits a check for
   every trapping op / `checked = true` node and none for the others. The Lean model treats
   both forms identically (the proved precondition makes them equal).
8. **Divergence.** `Expr.unreachable ty` marks a point Elab has proved control never reaches
   (every path before it executed `Stmt.ret`). Elab uses it (a) as the tail of a block whose
   every path returns, when the block must have a non-`unit` type `ty` (e.g. a function body
   `{ if (c) { return 1 } else { return 2 } }` ⇒ `block U64 [ite … ] (unreachable U64)`), and
   (b) as the tail of a diverging `ite` branch, so both branches have type `ty`
   (`if (c) { return 0 } else { 5 }` ⇒ `ite U64 c (block U64 [ret 0] (unreachable U64)) (lit 5)`).
   It never appears where control can reach it. Lower emits `trap .unreachable`; the Lean
   model treats it as dead code (any value of `ty`, e.g. `default`).
9. **Borrow arguments.** Call sites borrow implicitly (the surface has no `&e`). For a `ref`
   parameter Elab emits `CallArg.ref p` when the argument is a place (a variable, an index /
   field of one, or a top-level `const` via `Place.const`), and `CallArg.refTemp e` otherwise.
   For a `refMut` parameter the argument must be a place whose root is a `var` local or a
   `&mut` parameter (`CallArg.refMut p`). No argument hoisting is needed: every argument kind
   is evaluated in its own position (see Evaluation order).

## Evaluation order
Strict, left to right: operands of `binary` (except `and`/`or`, which short-circuit), call
arguments, array/record literal elements, then the operation itself. `index` evaluates the
array, then the index, then checks bounds.

**Places** are evaluated root first, then outward: for `a[i][j]` the root is resolved, then
`i` is evaluated and (if checked) bounds-checked, then `j` is evaluated and bounds-checked.
`Place.field` and `Place.var` / `Place.const` evaluate nothing.

**`Stmt.assign place value`**: (1) evaluate the place (its index expressions and bounds checks,
as above), (2) evaluate `value`, (3) store. So in `a[i] = e`, an out-of-bounds `i` traps
before `e` is evaluated, and `outOfBounds` is reported even if `e` would overflow.

**Call arguments**, each fully in its position, left to right: `val e` evaluates `e`;
`ref p` / `refMut p` evaluate the place `p` (index expressions + bounds checks) at that
position; `refTemp e` evaluates `e` at that position into a fresh caller-owned temporary.
After all arguments, the call happens.
-/

namespace Clever.Core

open Clever (Pos)

/-- How a parameter (and the matching call argument) is passed.
* `own` — by value; aggregates are copied.
* `ref` — `&T`: read-only borrow, passed by pointer.
* `refMut` — `&mut T`: exclusive borrow, passed by pointer; writes are visible to the caller. -/
inductive BorrowMode where
  | own | ref | refMut
  deriving Repr, BEq, Inhabited, DecidableEq

def BorrowMode.toString : BorrowMode → String
  | .own => "" | .ref => "&" | .refMut => "&mut "

/-- Binary operators. All integer ops are on unsigned values of one width `w`. -/
inductive BinOp where
  /-- `+ - *`: trap (`overflow`) if the exact result is ≥ 2^w (or < 0 for `sub`). -/
  | addChecked | subChecked | mulChecked
  /-- `+% -% *%`: result modulo 2^w. -/
  | addWrap | subWrap | mulWrap
  /-- `/ %`: unsigned; trap (`divByZero`) if the divisor is 0. -/
  | udivChecked | uremChecked
  /-- `/ %` whose divisor Elab proved nonzero (invariant 7); never trap, no check emitted.
  Not surface syntax. -/
  | udivNZ | uremNZ
  /-- `& | ^`: bitwise on `uint w`, or logical (non-short-circuit) on `bool`. -/
  | band | bor | bxor
  /-- `<< >>` (logical right shift): trap (`badShift`) if the amount ≥ w. -/
  | shlChecked | lshrChecked
  /-- `<< >>` whose amount Elab proved `< w` (invariant 7); never trap, no check emitted.
  Not surface syntax. -/
  | shlInRange | lshrInRange
  /-- Comparisons, result `bool`. `eq`/`ne` also on `bool`. Ordering is unsigned. -/
  | eq | ne | ult | ule | ugt | uge
  /-- `&& ||` on `bool`, short-circuit. -/
  | and | or
  deriving Repr, BEq, Inhabited, DecidableEq

namespace BinOp

def isComparison : BinOp → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | _ => false

/-- Ops that can trap at runtime. -/
def canTrap : BinOp → Bool
  | .addChecked | .subChecked | .mulChecked | .udivChecked | .uremChecked
  | .shlChecked | .lshrChecked => true
  | _ => false

def isShortCircuit : BinOp → Bool
  | .and | .or => true
  | _ => false

/-- The non-trapping form Elab may substitute once it has proved the check cannot fail
(invariant 7). Identity on ops that cannot trap. -/
def elide : BinOp → BinOp
  | .addChecked => .addWrap | .subChecked => .subWrap | .mulChecked => .mulWrap
  | .udivChecked => .udivNZ | .uremChecked => .uremNZ
  | .shlChecked => .shlInRange | .lshrChecked => .lshrInRange
  | op => op

/-- Surface spelling. -/
def toString : BinOp → String
  | .addChecked => "+" | .subChecked => "-" | .mulChecked => "*"
  | .addWrap => "+%" | .subWrap => "-%" | .mulWrap => "*%"
  | .udivChecked => "/" | .uremChecked => "%"
  | .udivNZ => "/" | .uremNZ => "%"
  | .band => "&" | .bor => "|" | .bxor => "^"
  | .shlChecked => "<<" | .lshrChecked => ">>"
  | .shlInRange => "<<" | .lshrInRange => ">>"
  | .eq => "==" | .ne => "!=" | .ult => "<" | .ule => "<=" | .ugt => ">" | .uge => ">="
  | .and => "&&" | .or => "||"

end BinOp

/-- Unary operators (negation is desugared, see invariant 6). -/
inductive UnOp where
  /-- `~x` bitwise complement on `uint w`. -/
  | bnot
  /-- `!b` on `bool`. -/
  | not
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Explicit conversions. The result type is the `Expr.cast` node's type. -/
inductive CastKind where
  /-- `x.toUN()` with N ≥ width(x): zero extension (N = width is the identity). -/
  | zext
  /-- `x.truncUN()` with N ≤ width(x): keep the low N bits. -/
  | trunc
  /-- `b.toUN()` for `b : Bool`: `false ↦ 0`, `true ↦ 1`. -/
  | boolToUInt
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Built-in operations with fixed semantics (never trap). For width `w`:
* `mulHi a b : uint w` — high `w` bits of the exact `2w`-bit product. Elab accepts
  `w ∈ {8, 16, 32, 64}` (the v0 surface types it at `w = 64`) and **rejects `U128`**, so Flow
  never needs a 256-bit product.
* `mulWide a b : uint (2w)` — the exact product (`w ∈ {8, 16, 32, 64}`).
* `rotl x k`, `rotr x k : uint w` — rotation by `k mod w` (no trap). -/
inductive Intrinsic where
  | mulHi | mulWide | rotl | rotr
  deriving Repr, BEq, Inhabited, DecidableEq

def Intrinsic.name : Intrinsic → String
  | .mulHi => "mulHi" | .mulWide => "mulWide" | .rotl => "rotl" | .rotr => "rotr"

def Intrinsic.ofName? : String → Option Intrinsic
  | "mulHi" => some .mulHi | "mulWide" => some .mulWide
  | "rotl" => some .rotl | "rotr" => some .rotr
  | _ => none

mutual
/-- Typed expressions. The first argument of every constructor is the expression's type. -/
inductive Expr where
  /-- Integer literal: `ty = uint w`, `value < 2^w`. -/
  | lit (ty : Ty) (value : Nat)
  /-- `true` / `false` (`ty = bool`). -/
  | boolLit (ty : Ty) (value : Bool)
  /-- `()` (`ty = unit`). -/
  | unit (ty : Ty)
  /-- Read of a parameter / local / `for` variable. `mode` is the binder's borrow mode
  (`own` for locals); for `ref`/`refMut` parameters `ty` is the pointee type and the read
  copies the pointee. -/
  | var (ty : Ty) (name : String) (mode : BorrowMode)
  /-- Reference to a top-level `const`. -/
  | const (ty : Ty) (name : String)
  | unary (ty : Ty) (op : UnOp) (arg : Expr)
  /-- `pos` is used in trap messages and diagnostics. -/
  | binary (ty : Ty) (pos : Pos) (op : BinOp) (lhs rhs : Expr)
  /-- Explicit conversion of `arg` to `ty`. -/
  | cast (ty : Ty) (kind : CastKind) (arg : Expr)
  | intrinsic (ty : Ty) (op : Intrinsic) (args : List Expr)
  /-- Call of a user (or `extern`) function. `args` match the callee's parameters in order
  and mode. -/
  | call (ty : Ty) (pos : Pos) (callee : String) (args : List CallArg)
  /-- `recv.field` — `index` is the field's position in the record's declaration. -/
  | field (ty : Ty) (recv : Expr) (record : String) (name : String) (index : Nat)
  /-- `arr[idx]`; `idx` is any `uint`. If `checked`, traps (`outOfBounds`) when
  `idx ≥ length`. -/
  | index (ty : Ty) (pos : Pos) (arr : Expr) (idx : Expr) (checked : Bool)
  /-- `R(f1, f2, …)`: all fields, declaration order. -/
  | record (ty : Ty) (name : String) (fields : List Expr)
  /-- `[e1, …, en]` (`ty = array elem n`). -/
  | arrayLit (ty : Ty) (elems : List Expr)
  /-- `[e; n]`: `elem` evaluated **once**, then copied `n` times (`ty = array elem n`). -/
  | arrayRepeat (ty : Ty) (elem : Expr) (count : Nat)
  /-- `if (cond) thenE else elseE` (both branches have type `ty`). -/
  | ite (ty : Ty) (cond : Expr) (thenE elseE : Expr)
  /-- `{ stmts; result }` — `result`'s type is `ty`; `unit` when the block has no tail. -/
  | block (ty : Ty) (stmts : List Stmt) (result : Expr)
  /-- A point Elab proved unreachable (invariant 8), typed `ty` so that it can stand where a
  value of `ty` is required. Lower: `trap .unreachable`. -/
  | unreachable (ty : Ty)

/-- A call argument, matching the callee parameter's `BorrowMode`. -/
inductive CallArg where
  /-- By value (`own`). -/
  | val (e : Expr)
  /-- `&place` for a `ref` parameter. -/
  | ref (p : Place)
  /-- `&mut place` for a `refMut` parameter (root: a `var` local or a `&mut` parameter;
  never `Place.const`). -/
  | refMut (p : Place)
  /-- `&(e)` for a `ref` parameter when the argument is not a place (invariant 9): `e` is
  evaluated in its argument position into a fresh caller-owned temporary, which is borrowed
  for the duration of the call. -/
  | refTemp (e : Expr)

/-- A memory location: the target of an assignment or a borrow. -/
inductive Place where
  /-- A variable: a `var` local (`own`), or a borrowed parameter (`ref` for reading/
  re-borrowing as `&`, `refMut` for writing). -/
  | var (ty : Ty) (name : String) (mode : BorrowMode)
  /-- A top-level `const` (read-only; Lower maps an aggregate const to its data segment,
  `dataAddr`). Valid only under `CallArg.ref` (`&RC`, `&RC[r]`); never the root of an
  assignment or of a `CallArg.refMut`. `rootMode` reports it as `ref`. -/
  | const (ty : Ty) (name : String)
  /-- `base[idx]`; bounds-checked when `checked`. -/
  | index (ty : Ty) (pos : Pos) (base : Place) (idx : Expr) (checked : Bool)
  /-- `base.name` (field number `index` of `record`). Not assignable in v0 (fields are `val`)
  but may appear in borrows (`&r.f`). -/
  | field (ty : Ty) (base : Place) (record : String) (name : String) (index : Nat)

/-- Statements. -/
inductive Stmt where
  /-- `val name: ty = init` (`mutable = false`) or `var name: ty = init` (`mutable = true`). -/
  | «let» (pos : Pos) (name : String) (ty : Ty) (mutable : Bool) (init : Expr)
  /-- `place = value` (the place's root is a `var` local or a `&mut` parameter, never a
  `const`). Evaluation: place, then `value`, then the store (see Evaluation order). -/
  | assign (pos : Pos) (place : Place) (value : Expr)
  /-- `for (var in lo until hi) body`: `lo` and `hi` (type `uint w`, `w ∈ {32, 64}`) are
  evaluated once, in that order; the body runs for `var = lo, lo+1, …, hi-1` (no iterations
  if `lo ≥ hi`). `var` is immutable inside the body. -/
  | forRange (pos : Pos) (var : String) (w : Width) (lo hi : Expr) (body : List Stmt)
  /-- `return value` (`unit` expression for a bare `return`). -/
  | ret (pos : Pos) (value : Expr)
  /-- Expression evaluated for its effects (calls, traps, nested assignments). -/
  | expr (pos : Pos) (e : Expr)
end

deriving instance Repr for Expr, CallArg, Place, Stmt
deriving instance BEq for Expr, CallArg, Place, Stmt

instance : Inhabited Expr := ⟨.unit .unit⟩
instance : Inhabited CallArg := ⟨.val default⟩
instance : Inhabited Place := ⟨.var .unit "" .own⟩
instance : Inhabited Stmt := ⟨.expr {} default⟩

/-- The type of an expression. -/
def Expr.ty : Expr → Ty
  | .lit t .. | .boolLit t .. | .unit t | .var t .. | .const t .. | .unary t .. | .binary t ..
  | .cast t .. | .intrinsic t .. | .call t .. | .field t .. | .index t .. | .record t ..
  | .arrayLit t .. | .arrayRepeat t .. | .ite t .. | .block t .. | .unreachable t => t

/-- The type stored at a place. -/
def Place.ty : Place → Ty
  | .var t .. | .const t .. | .index t .. | .field t .. => t

/-- The variable (or `const`) at the root of a place (`a` in `a[i][j]`). -/
def Place.root : Place → String
  | .var _ n _ => n
  | .const _ n => n
  | .index _ _ b _ _ | .field _ b _ _ _ => b.root

/-- Borrow mode of the root: the binder's mode for a variable, `ref` (read-only) for a
`const`. -/
def Place.rootMode : Place → BorrowMode
  | .var _ _ m => m
  | .const .. => .ref
  | .index _ _ b _ _ | .field _ b _ _ _ => b.rootMode

/-- Whether the root is a top-level `const` (such a place is never assignable). -/
def Place.isConstRoot : Place → Bool
  | .var .. => false
  | .const .. => true
  | .index _ _ b _ _ | .field _ b _ _ _ => b.isConstRoot

def CallArg.mode : CallArg → BorrowMode
  | .val _ => .own | .ref _ => .ref | .refMut _ => .refMut | .refTemp _ => .ref

def Stmt.pos : Stmt → Pos
  | .let p .. | .assign p .. | .forRange p .. | .ret p .. | .expr p .. => p

/-- Convenience constructors. -/
def Expr.u64 (n : Nat) : Expr := .lit Ty.u64 n
def Expr.litW (w : Width) (n : Nat) : Expr := .lit (.uint w) n
def Expr.tt : Expr := .boolLit .bool true
def Expr.ff : Expr := .boolLit .bool false
def Expr.unitE : Expr := .unit .unit

/-! ## Declarations -/

/-- A function parameter. For `ref`/`refMut`, `ty` is the pointee type. -/
structure Param where
  pos  : Pos := {}
  name : String
  ty   : Ty
  mode : BorrowMode := .own
  deriving Repr, BEq, Inhabited

/-- A function. `body = none` iff `isExtern`. Every control path either reaches the end of
`body` (whose value is the result) or executes `Stmt.ret`; a body whose every path returns
ends in `Expr.unreachable ret` (invariant 8). -/
structure Func where
  pos      : Pos := {}
  name     : String
  params   : List Param
  ret      : Ty
  body     : Option Expr
  /-- `export fun`: visible as a C symbol / wasm export under its source name. -/
  isExport : Bool := false
  /-- `extern fun`: imported (C `extern`, wasm import from module `"env"`). -/
  isExtern : Bool := false
  deriving Repr, BEq, Inhabited

/-- A law: `∀ params, claim = true`. Parameters are all `own`. `proof` is raw Lean tactic text
(emitted verbatim after `by` in the Lean model); `none` means the law is stated without a
proof. How an unproved law is emitted (e.g. a `def` of the proposition plus a test, or a
`sorry` listed in `PROOF_STATUS.md`) is decided by the LeanModel backend. -/
structure Law where
  pos      : Pos := {}
  name     : String
  params   : List Param
  claim    : Expr
  proof    : Option String := none
  proofPos : Pos := {}
  deriving Repr, BEq, Inhabited

/-- A top-level constant. `value` is the folded value (Elab evaluates the initializer at
compile time; it must not trap); `init` keeps the elaborated initializer for the Lean model. -/
structure Const where
  pos   : Pos := {}
  name  : String
  ty    : Ty
  init  : Expr
  value : Value
  deriving Repr, BEq, Inhabited

/-- An elaborated program. Each list is in source order. Names are unique across
`consts`, `datas`, `funcs` and `laws`. -/
structure Program where
  consts : List Const := []
  datas  : List DataDef := []
  funcs  : List Func := []
  laws   : List Law := []
  deriving Repr, BEq, Inhabited

namespace Program

def recordEnv (p : Program) : RecordEnv := p.datas

def findFunc? (p : Program) (n : String) : Option Func := p.funcs.find? (·.name == n)
def findConst? (p : Program) (n : String) : Option Const := p.consts.find? (·.name == n)
def findData? (p : Program) (n : String) : Option DataDef := p.datas.find? (·.name == n)
def findLaw? (p : Program) (n : String) : Option Law := p.laws.find? (·.name == n)

def exports (p : Program) : List Func := p.funcs.filter (·.isExport)
def externs (p : Program) : List Func := p.funcs.filter (·.isExtern)

end Program

end Clever.Core
