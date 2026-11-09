import Clever.Prim.Base

/-!
# Clever.Prim.Scalar — carry arithmetic and scalar builtins (SPEC-v1 §5)

Owner: Core. `addCarry`, `subBorrow`, `byteSwap`, `select`. `eval` is the reference
semantics; `emitC`, `emitLean` and `expand?` are tested against it (`Clever/Tests/Carry.lean`).
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand BinOp)
open Clever.Prim

/-- The scalar primitives. -/
inductive ScalarPrim where
  /-- `addCarry(a, b, c)`: `(W, W, Bool) → (W, Bool)`, `W` is `U32` or `U64`. -/
  | addCarry (w : W)
  /-- `subBorrow(a, b, c)`: `(W, W, Bool) → (W, Bool)`. -/
  | subBorrow (w : W)
  /-- `byteSwap(x)` at `U16`, `U32` or `U64`. -/
  | byteSwap (w : W)
  /-- `select(c, x, y)`: `x` if `c` else `y`; both operands are already evaluated. -/
  | select (ty : VTy)
  deriving Repr, BEq, Inhabited

namespace ScalarPrim

/-- Surface names (reserved like `mulHi`). -/
def names : List String := ["addCarry", "subBorrow", "byteSwap", "select"]

def name : ScalarPrim → String
  | .addCarry _ => "addCarry" | .subBorrow _ => "subBorrow" | .byteSwap _ => "byteSwap"
  | .select _ => "select"

private def firstTy (as : List ArgInfo) : Option Core.Ty := as.findSome? (·.ty)

/-- Type an application (`none`: not a scalar primitive). -/
def typeOf (name : String) (form : Form) (args : List ArgInfo) :
    Option (Except String (Typing ScalarPrim)) :=
  if form != .call || !names.contains name then none else some <|
  match name with
  | "addCarry" | "subBorrow" =>
    if args.length != 3 then .error s!"`{name}` takes 3 arguments, got {args.length}" else
    match firstTy (args.take 2) with
    | some (.uint w) =>
      if w == .w32 || w == .w64 then
        let p := if name == "addCarry" then addCarry (wOf w) else subBorrow (wOf w)
        .ok { prim := p, argTys := [.uint w, .uint w, .bool], constArgs := [false, false, false],
              ret := .tuple [.uint w, .bool] }
      else .error s!"`{name}` needs U32 or U64 operands, found {Core.Ty.uint w}"
    | some t => .error s!"`{name}` needs U32 or U64 operands, found {t}"
    | none => .error s!"cannot infer the operand type of `{name}`; add a suffix (e.g. `0u64`)"
  | "byteSwap" =>
    if args.length != 1 then .error s!"`byteSwap` takes 1 argument, got {args.length}" else
    match firstTy args with
    | some (.uint w) =>
      if w == .w16 || w == .w32 || w == .w64 then
        .ok { prim := byteSwap (wOf w), argTys := [.uint w], constArgs := [false], ret := .uint w }
      else .error s!"`byteSwap` needs U16, U32 or U64, found {Core.Ty.uint w}"
    | some t => .error s!"`byteSwap` needs U16, U32 or U64, found {t}"
    | none => .error "cannot infer the operand type of `byteSwap`; add a suffix (e.g. `1u32`)"
  | _ =>
    if args.length != 3 then .error s!"`select` takes 3 arguments, got {args.length}" else
    match firstTy (args.drop 1) with
    | some t =>
      match vtyOf? t with
      | some vt => .ok { prim := select vt, argTys := [.bool, t, t],
                         constArgs := [false, false, false], ret := t }
      | none => .error s!"`select` needs scalar or Vec operands, found {t}"
    | none => .error "cannot infer the operand type of `select`; add a suffix to a literal"

def flowSig : ScalarPrim → Sig
  | .addCarry w | .subBorrow w => ⟨[.bv w, .bv w, .bv .w1], [.bv w, .bv .w1]⟩
  | .byteSwap w => ⟨[.bv w], [.bv w]⟩
  | .select t => ⟨[.bv .w1, t, t], [t]⟩

/-- Reverse the `k` low bytes of `n`. -/
def swapBytes (k n : Nat) : Nat :=
  (List.range k).foldl (fun acc i => acc ||| (((n >>> (8 * i)) % 256) <<< (8 * (k - 1 - i)))) 0

/-- **Reference semantics.** Ill-typed argument lists give `[]` (the interpreter's checker
rules them out). -/
def eval : ScalarPrim → List PVal → List PVal
  | .addCarry w, [.bv _ a, .bv _ b, .bv _ c] =>
    let t := a + b + c
    [.bv w (t % w.modulus), .bv .w1 (if t ≥ w.modulus then 1 else 0)]
  | .subBorrow w, [.bv _ a, .bv _ b, .bv _ c] =>
    [.bv w ((a + 2 * w.modulus - b - c) % w.modulus), .bv .w1 (if a < b + c then 1 else 0)]
  | .byteSwap w, [.bv _ a] => [.bv w (swapBytes w.bytes a)]
  | .select _, [.bv _ c, x, y] => [if c != 0 then x else y]
  | _, _ => []

/-- C statements computing `dsts` from `args` (both are C expressions of the Flow types; in
the `wasm32` dialect a `Bool` is a `uint32_t` holding 0 or 1, so nothing here depends on the
C type of a `Bool`). -/
def emitC (p : ScalarPrim) (_wasm : Bool) (dsts args : List String) : Except String (List String) :=
  match p, dsts, args with
  | .addCarry w, [s, co], [a, b, c] | .subBorrow w, [s, co], [a, b, c] =>
    let op := if p matches .addCarry _ then "add" else "sub"
    let (fn, ty) := if w == .w64 then (s!"__builtin_{op}cll", "unsigned long long")
      else (s!"__builtin_{op}c", "unsigned int")
    .ok [s!"\{ {ty} clv_co; {s} = {fn}({a}, {b}, {c}, &clv_co); {co} = clv_co != 0; }"]
  | .byteSwap w, [d], [a] => .ok [s!"{d} = __builtin_bswap{w.bits}({a});"]
  | .select _, [d], [c, a, b] => .ok [s!"{d} = CLV_SELECT({c}, {a}, {b});"]
  | _, _, _ => .error s!"C backend: primitive {p.name}: wrong number of operands"

/-- C definitions the emitted statements need. `select` is a conditional move the programmer
asked for (the branching form is `if`): the condition is marked unpredictable so that clang
keeps it a `csel` instead of turning a group of selects on one condition into a branch (the
final subtraction of a Montgomery multiplication). This is a hint, not a constant-time
guarantee; secret conditions go through `ctSelect` (SPEC-v1 §9.5). -/
def cPrelude (_wasm : Bool) (used : List ScalarPrim) : List String :=
  if used.any (· matches .select _) then
    ["#if defined(__clang__)",
     "#define CLV_SELECT(c, a, b) (__builtin_unpredictable(c) ? (a) : (b))",
     "#else",
     "#define CLV_SELECT(c, a, b) ((c) ? (a) : (b))",
     "#endif"]
  else []

private def leanU (w : W) : String := s!"UInt{w.bits}"

/-- Model term for an application; its Lean type is the model type of the result (a product
for two results). -/
def emitLean (p : ScalarPrim) (args : List String) : String :=
  match p, args with
  | .addCarry w, [a, b, c] => s!"(addCarry{w.bits} {a} {b} {c})"
  | .subBorrow w, [a, b, c] => s!"(subBorrow{w.bits} {a} {b} {c})"
  | .byteSwap w, [a] => s!"(byteSwap{w.bits} {a})"
  | .select _, [c, a, b] => s!"(if {c} then {a} else {b})"
  | _, _ => "sorry"

/-- Model prelude lines for the primitives a program uses. The definitions use only
fixed-width operations, so `bv_decide` applies after `simp`. -/
def leanPrelude (used : List ScalarPrim) : List String :=
  let carry (w : W) : List String :=
    let u := leanU w
    [s!"@[simp] def addCarry{w.bits} (a b : {u}) (c : Bool) : {u} × Bool :=",
     s!"  let s := a + b",
     s!"  let t := s + (if c then 1 else 0)",
     s!"  (t, decide (s < a) || decide (t < s))"]
  let borrow (w : W) : List String :=
    let u := leanU w
    [s!"@[simp] def subBorrow{w.bits} (a b : {u}) (c : Bool) : {u} × Bool :=",
     s!"  let d := a - b",
     s!"  let t := d - (if c then 1 else 0)",
     s!"  (t, decide (a < b) || decide (d < (if c then 1 else 0)))"]
  let swap (w : W) : List String :=
    let u := leanU w
    let k := w.bytes
    let terms := (List.range k).map fun i =>
      s!"(((x >>> {8 * i}) &&& 0xFF) <<< {8 * (k - 1 - i)})"
    [s!"@[simp] def byteSwap{w.bits} (x : {u}) : {u} :=",
     "  " ++ " ||| ".intercalate terms]
  let ws := [W.w16, W.w32, W.w64]
  (ws.flatMap fun w => if used.contains (.addCarry w) then carry w else []) ++
  (ws.flatMap fun w => if used.contains (.subBorrow w) then borrow w else []) ++
  (ws.flatMap fun w => if used.contains (.byteSwap w) then swap w else [])

/-- Rewrite into plain scalar Flow (used for both wasm routes). -/
def expand? (p : ScalarPrim) (dsts : List LocalId) (args : List Operand) (fresh : LocalId) :
    Option Expansion :=
  let b : XB := { next := fresh }
  match p, dsts, args with
  | .addCarry w, [s, co], [x, y, c] =>
    let (b, t) := b.bin .add w x y
    let (b, c1) := b.bin .ult w t x
    let (b, cz) := b.temp (.bv w)
    let b := b.push (.zext cz .w1 w c)
    let b := b.push (.bin s .add w t (.local cz))
    let (b, c2) := b.bin .ult w (.local s) t
    some (b.push (.bin co .or .w1 c1 c2)).done
  | .subBorrow w, [s, bo], [x, y, c] =>
    let (b, d) := b.bin .sub w x y
    let (b, b1) := b.bin .ult w x y
    let (b, cz) := b.temp (.bv w)
    let b := b.push (.zext cz .w1 w c)
    let (b, b2) := b.bin .ult w d (.local cz)
    let b := b.push (.bin s .sub w d (.local cz))
    some (b.push (.bin bo .or .w1 b1 b2)).done
  | .byteSwap w, [d], [x] =>
    let k := w.bytes
    let step (st : XB × Operand) (i : Nat) : XB × Operand :=
      let (b, acc) := st
      let (b, sh) := if i == 0 then (b, x) else b.bin .lshr w x (.imm w (8 * i))
      let (b, m) := b.bin .and w sh (.imm w 0xFF)
      let up := 8 * (k - 1 - i)
      let (b, l) := if up == 0 then (b, m) else b.bin .shl w m (.imm w up)
      b.bin .or w acc l
    let (b, r) := (List.range k).foldl step (b, .imm w 0)
    some (b.push (.mov d r)).done
  | .select t, [d], [c, x, y] => some (b.push (.select d t c x y)).done
  | _, _, _ => none

end ScalarPrim
end Clever
