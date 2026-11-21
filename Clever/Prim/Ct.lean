import Clever.Prim.Base

/-!
# Clever.Prim.Ct — constant-time primitives (SPEC-v1 §9.5)

Owner: Safety/Parallel. Three primitives:

* `declassify(e)`: the only surface one. The identity; `Core/Secrecy.lean` drops the secret
  label and removes the node, so no later stage sees it.
* `ctBool(c) : Bool → U64`: the value barrier. Reference semantics: `0` or `1`. In C the
  bit passes through an empty `asm` statement, after which LLVM knows neither where it
  came from nor that it is 0 or 1. The result **stays a 64-bit integer**: converting it
  back to a C `bool` would be an `icmp ne`, i.e. an `i1` again, and LLVM folds a mask built
  from an `i1` back into a `select` (which loop unswitching and select-to-branch
  conversion may turn into a branch).
* `ctSelect(m, a, b)`: `b ^ ((a ^ b) & (0 - m))` at the operand width, `m : U64` being a
  `ctBool` result. This formula **is** the reference semantics, for every `m` (for `m` in
  `{0, 1}` it is `if m = 1 then a else b`), so the C text, the model term and the wasm
  expansion are the same function as `eval` and not merely equal on the values that occur.
  For `Bool` operands only bit 0 of `m` is used.

Neither `ctBool` nor `ctSelect` can be written in a program: `Secrecy` inserts them, and
`typeOf` rejects the names.
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand BinOp)
open Clever.Prim

/-- The constant-time primitives. -/
inductive CtPrim where
  /-- `declassify(e)`: identity at `ty`. Removed by `Secrecy`. -/
  | declassify (ty : VTy)
  /-- `Bool → U64`: 0 or 1 behind a value barrier. -/
  | ctBool
  /-- `(U64, ty, ty) → ty`: the masked select. -/
  | ctSelect (ty : VTy)
  deriving Repr, BEq, Inhabited

namespace CtPrim

/-- Reserved surface names. `ctBool` and `ctSelect` are reserved so that no user function
can be mistaken for the inserted primitives in reports and generated code. -/
def names : List String := ["declassify", "ctBool", "ctSelect"]

def name : CtPrim → String
  | .declassify _ => "declassify" | .ctBool => "ctBool" | .ctSelect _ => "ctSelect"

/-- Is this the value barrier? (`Legalize` keeps it for the wasm C dialect.) -/
def isBarrier : CtPrim → Bool
  | .ctBool => true
  | _ => false

/-- Only `declassify` is surface syntax. -/
def typeOf (name : String) (form : Form) (args : List ArgInfo) :
    Option (Except String (Typing CtPrim)) :=
  if form != .call then none else
  match name with
  | "declassify" => some <|
    match args with
    | [a] =>
      match a.ty with
      | some t =>
        match vtyOf? t with
        | some vt => .ok { prim := .declassify vt, argTys := [t], constArgs := [false], ret := t }
        | none => .error s!"`declassify` takes a scalar or a Vec, found {t} (declassify the elements)"
      | none => .error "`declassify` of a literal: a literal is already public"
    | _ => .error s!"`declassify` takes 1 argument, got {args.length}"
  | "ctBool" | "ctSelect" => some <|
    .error s!"`{name}` is inserted by the compiler for secret conditions; write `select`"
  | _ => none

def flowSig : CtPrim → Sig
  | .declassify t => ⟨[t], [t]⟩
  | .ctBool => ⟨[.bv .w1], [.bv .w64]⟩
  | .ctSelect t => ⟨[.bv .w64, t, t], [t]⟩

/-- The mask `(0 - m) mod 2^w` (`m mod 2` at `w1`). -/
def maskOf (w : W) (m : Nat) : Nat :=
  if w == .w1 then m % 2 else (w.modulus - m % w.modulus) % w.modulus

/-- `b ^ ((a ^ b) & mask)`. -/
def maskedSel (mask a b : Nat) : Nat := b ^^^ ((a ^^^ b) &&& mask)

/-- **Reference semantics.** -/
def eval : CtPrim → List PVal → List PVal
  | .declassify _, [x] => [x]
  | .ctBool, [.bv _ c] => [.bv .w64 (if c != 0 then 1 else 0)]
  | .ctSelect _, [.bv _ m, .bv w a, .bv _ b] => [.bv w (maskedSel (maskOf w m) a b)]
  | .ctSelect _, [.bv _ m, .vec l as, .vec _ bs] =>
    [.vec l ((as.zip bs).map fun (a, b) => maskedSel (maskOf l m) a b)]
  | _, _ => []

private def cTy : W → String
  | .w1 => "bool" | .w8 => "uint8_t" | .w16 => "uint16_t" | .w32 => "uint32_t"
  | .w64 => "uint64_t" | .w128 => "unsigned __int128"

/-- C statements. `ctBool` is the only one that reaches the wasm32 dialect (`ctSelect` is
expanded for wasm, see `expand?`); there a `Bool` is a `uint32_t` holding 0 or 1. -/
def emitC (p : CtPrim) (_wasm : Bool) (dsts args : List String) : Except String (List String) :=
  match p, dsts, args with
  | .declassify _, [d], [a] => .ok [s!"{d} = {a};"]
  | .ctBool, [d], [c] => .ok [s!"{d} = clv_ct_bool((uint64_t)({c}));"]
  | .ctSelect (.bv .w1), [d], [m, a, b] =>
    .ok [s!"{d} = (bool)((((uint64_t)({b})) ^ ((((uint64_t)({a})) ^ ((uint64_t)({b}))) & ({m}))) & 1u);"]
  | .ctSelect (.bv w), [d], [m, a, b] =>
    .ok [s!"{d} = ({cTy w})(({b}) ^ ((({a}) ^ ({b})) & ({cTy w})(({cTy w})0 - ({cTy w})({m}))));"]
  | .ctSelect (.vec l _), [d], [m, a, b] =>
    -- the scalar mask is splatted to every lane by the vector extension
    .ok [s!"{d} = ({b}) ^ ((({a}) ^ ({b})) & ({cTy l})(({cTy l})0 - ({cTy l})({m})));"]
  | _, _, _ => .error s!"C backend: primitive {p.name}: wrong operands"

/-- The barrier (SPEC-v1 §9.5). The empty `asm` has `c` as an in/out register operand, so
the compiler must assume any value comes back. clang accepts the form for wasm32. Other
compilers get the plain function: the masked select is still branch-free source, but
nothing stops the optimizer from recognizing it. -/
def cPrelude (_wasm : Bool) (used : List CtPrim) : List String :=
  if used.any isBarrier then
    ["#if defined(__clang__) || defined(__GNUC__)",
     "static inline __attribute__((always_inline)) uint64_t clv_ct_bool(uint64_t c) { __asm__ volatile(\"\" : \"+r\"(c)); return c; }",
     "#else",
     "static inline uint64_t clv_ct_bool(uint64_t c) { return c; }",
     "#endif"]
  else []

private def leanU : W → String
  | .w1 => "Bool" | w => s!"UInt{w.bits}"

/-- Model terms: applications of the prelude definitions below. -/
def emitLean (p : CtPrim) (args : List String) : String :=
  match p, args with
  | .declassify _, [a] => a
  | .ctBool, [c] => s!"(ctBool {c})"
  | .ctSelect (.bv w), [m, a, b] => s!"(ctSelect{w.bits} {m} {a} {b})"
  | _, _ => "sorry"

/-- Model prelude: `ctBool` is the 0/1 word, `ctSelectN` the mask formula in fixed-width
operations, so `bv_decide` applies after `simp`. -/
def leanPrelude (used : List CtPrim) : List String :=
  let sel (w : W) : List String :=
    if w == .w1 then
      ["@[simp] def ctSelect1 (m : UInt64) (a b : Bool) : Bool :=",
       "  b ^^ ((a ^^ b) && (m &&& 1 == 1))"]
    else
      let u := if w == .w128 then "(BitVec 128)" else leanU w
      let mask := if w == .w64 then "(0 - m)"
        else if w == .w128 then "(0 - m.toBitVec.setWidth 128)" else s!"(0 - m.to{u})"
      [s!"@[simp] def ctSelect{w.bits} (m : UInt64) (a b : {u}) : {u} :=",
       s!"  b ^^^ ((a ^^^ b) &&& {mask})"]
  (if used.contains .ctBool then
     ["@[simp] def ctBool (c : Bool) : UInt64 := if c then 1 else 0"] else []) ++
  ([W.w1, .w8, .w16, .w32, .w64, .w128].flatMap fun w =>
    if used.contains (.ctSelect (.bv w)) then sel w else [])

/-- Rewrite into plain scalar Flow, for both wasm routes. `ctBool` has no rewrite here:
`Legalize` keeps it for the wasm C dialect and turns it into a zero extension for the
direct emitter. A `Vec` select has none either (no vectors in wasm). -/
def expand? (p : CtPrim) (dsts : List LocalId) (args : List Operand) (fresh : LocalId) :
    Option Expansion :=
  let b : XB := { next := fresh }
  match p, dsts, args with
  | .declassify _, [d], [x] => some (b.push (.mov d x)).done
  | .ctSelect (.bv w), [d], [m, x, y] =>
    -- the mask at width `w`
    let (b, mask) : XB × Operand :=
      if w == .w1 then
        let (b, t) := b.temp (.bv .w1)
        (b.push (.trunc t .w64 .w1 m), .local t)
      else if w == .w64 then b.bin .sub .w64 (.imm .w64 0) m
      else if w == .w128 then
        let (b, t) := b.temp (.bv .w128)
        (b.push (.zext t .w64 .w128 m)).bin .sub .w128 (.imm .w128 0) (.local t)
      else
        let (b, t) := b.temp (.bv w)
        (b.push (.trunc t .w64 w m)).bin .sub w (.imm w 0) (.local t)
    let (b, d1) := b.bin .xor w x y
    let (b, d2) := b.bin .and w d1 mask
    some (b.push (.bin d .xor w y d2)).done
  | _, _, _ => none

end CtPrim
end Clever
