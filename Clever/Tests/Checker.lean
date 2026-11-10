import Clever.Core.Elab
import Clever.Core.Ownership
import Clever.Syntax.Parser

/-!
# Checker tests (Elab + Ownership)

Not imported by the pipeline. Run with
`lake env lean Clever/Tests/Checker.lean` (every `#guard` must hold; no output means success
apart from the `#eval` summaries).

The parser is written concurrently, so programs are built as ASTs with the small DSL below,
elaborated, ownership-checked, and then *executed* with `Elab.Eval.runFunction` (a Core
evaluator) to check the semantics of the desugarings. Core shapes (elision, renaming,
borrow arguments) are inspected directly.
-/

namespace Clever.Tests.Checker

open Clever
open Clever.Core (Ty Value Width)

abbrev SE := Syntax.Expr
abbrev SS := Syntax.Stmt
abbrev SD := Syntax.Decl
abbrev ST := Syntax.TypeExpr

/-! ## AST DSL -/

def p0 : Pos := ⟨1, 1⟩
def at_ (l c : Nat) : Pos := ⟨l, c⟩

def n (v : Nat) : SE := .intLit p0 v none
def u8 (v : Nat) : SE := .intLit p0 v (some .u8)
def u32 (v : Nat) : SE := .intLit p0 v (some .u32)
def u64 (v : Nat) : SE := .intLit p0 v (some .u64)
def u128 (v : Nat) : SE := .intLit p0 v (some .u128)
def v (x : String) : SE := .ident p0 x
def tt : SE := .boolLit p0 true
def ff : SE := .boolLit p0 false
def bin (op : Syntax.BinOp) (a b : SE) : SE := .binary p0 op a b
def add := bin .add
def sub := bin .sub
def mul := bin .mul
def addW := bin .addWrap
def subW := bin .subWrap
def mulW := bin .mulWrap
def dv := bin .div
def rm := bin .rem
def band := bin .band
def bor := bin .bor
def bxor := bin .bxor
def shl := bin .shl
def shr := bin .shr
def eq := bin .eq
def ne := bin .ne
def lt := bin .lt
def le := bin .le
def gt := bin .gt
def ge := bin .ge
def land := bin .and
def lor := bin .or
def neg (a : SE) : SE := .unary p0 .neg a
def lnot (a : SE) : SE := .unary p0 .not a
def bnot (a : SE) : SE := .unary p0 .bnot a
def call (f : String) (args : List SE) : SE := .call p0 f (args.map (.mk p0 none ·))
def callN (f : String) (args : List (String × SE)) : SE :=
  .call p0 f (args.map fun (k, e) => .mk p0 (some k) e)
def meth (r : SE) (m : String) (args : List SE := []) : SE :=
  .methodCall p0 r m (args.map (.mk p0 none ·))
def copyE (r : SE) (args : List (String × SE)) : SE :=
  .methodCall p0 r "copy" (args.map fun (k, e) => .mk p0 (some k) e)
def fld (r : SE) (f : String) : SE := .field p0 r f
def idx (a i : SE) : SE := .index p0 a i
def ite (c t e : SE) : SE := .ifE p0 c t (some e)
def blk (ss : List SS) : SE := .block p0 ss
def arr (es : List SE) : SE := .arrayLit p0 es
def rep (e : SE) (k : Nat) : SE := .arrayRepeat p0 e (.lit k)
def whenE (arms : List (SE × SE)) (el : Option SE) : SE :=
  .whenE p0 (arms.map fun (c, b) => .mk p0 c b) el

def ty (s : String) : ST := .named p0 s
def tU8 := ty "U8"
def tU16 := ty "U16"
def tU32 := ty "U32"
def tU64 := ty "U64"
def tU128 := ty "U128"
def tBool := ty "Bool"
def tArr (t : ST) (k : Nat) : ST := .array p0 t (.lit k)
def tArrN (t : ST) (k : String) : ST := .array p0 t (.name p0 k)

def val_ (x : String) (e : SE) : SS := .valDecl p0 x none e
def valT (x : String) (t : ST) (e : SE) : SS := .valDecl p0 x (some t) e
def var_ (x : String) (e : SE) : SS := .varDecl p0 x none e
def varT (x : String) (t : ST) (e : SE) : SS := .varDecl p0 x (some t) e
def set (x : String) (e : SE) : SS := .assign p0 (.var p0 x) none e
def setI (x : String) (i e : SE) : SS := .assign p0 (.index p0 (.var p0 x) i) none e
def cset (op : Syntax.BinOp) (x : String) (e : SE) : SS := .assign p0 (.var p0 x) (some op) e
def csetI (op : Syntax.BinOp) (x : String) (i e : SE) : SS :=
  .assign p0 (.index p0 (.var p0 x) i) (some op) e
def for_ (i : String) (lo hi : SE) (body : List SS) : SS := .forRange p0 i none lo hi body
def forT (i : String) (t : ST) (lo hi : SE) (body : List SS) : SS :=
  .forRange p0 i (some t) lo hi body
def ret (e : SE) : SS := .ret p0 (some e)
def ex (e : SE) : SS := .expr p0 e

def own (x : String) (t : ST) : Syntax.Param := { pos := p0, name := x, ty := t }
def ref (x : String) (t : ST) : Syntax.Param := { pos := p0, name := x, ty := t, mode := .ref }
def mutR (x : String) (t : ST) : Syntax.Param :=
  { pos := p0, name := x, ty := t, mode := .refMut }

def fn (name : String) (ps : List Syntax.Param) (r : Option ST) (body : List SS) : SD :=
  .func { pos := p0, name, params := ps, ret := r, body := .block p0 body }
def fnE (name : String) (ps : List Syntax.Param) (r : Option ST) (e : SE) : SD :=
  .func { pos := p0, name, params := ps, ret := r, body := .expr e }
def externFn (name : String) (ps : List Syntax.Param) (r : Option ST) : SD :=
  .func { pos := p0, name, params := ps, ret := r, body := .none, isExtern := true }
def const_ (name : String) (t : ST) (e : SE) : SD :=
  .const { pos := p0, name, ty := t, value := e }
def data_ (name : String) (fs : List (String × ST)) : SD :=
  .data { pos := p0, name, fields := fs.map fun (f, t) => { pos := p0, name := f, ty := t } }
def law_ (name : String) (ps : List Syntax.Param) (claim : SE) : SD :=
  .law { pos := p0, name, params := ps, claim, proof := some "decide" }

/-! ## Harness -/

def elabP (ds : List SD) : Except String Core.Program := do
  let p ← Core.Elab.elabProgram { decls := ds }
  Core.Ownership.checkProgram p
  pure p

def errOf (ds : List SD) : String :=
  match elabP ds with
  | .error e => e
  | .ok _ => "ok"

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

def hasErr (ds : List SD) (sub : String) : Bool := contains (errOf ds) sub

def ok (ds : List SD) : Bool := errOf ds == "ok"

def U (w : Width) (x : Nat) : Value := .uint w x
def U64 (x : Nat) : Value := .uint .w64 x

/-- Run `f` and render the result (plus final `&mut` parameter values). -/
def run (ds : List SD) (f : String) (args : List Value) : String :=
  match elabP ds with
  | .error e => "error: " ++ e
  | .ok p => match Core.Elab.Eval.runFunction p f args with
    | .ok (r, []) => r.render
    | .ok (r, outs) => r.render ++ " " ++ " ".intercalate (outs.map (·.render))
    | .error e => e

def funcBody (ds : List SD) (f : String) : Option Core.Expr :=
  match elabP ds with
  | .ok p => (p.findFunc? f).bind (·.body)
  | .error _ => none

mutual
partial def opsE : Core.Expr → List Core.BinOp
  | .binary _ _ op a b => op :: (opsE a ++ opsE b)
  | .unary _ _ a | .cast _ _ a => opsE a
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as => as.flatMap opsE
  | .call _ _ _ args => args.flatMap opsA
  | .field _ r .. => opsE r
  | .index _ _ a i _ => opsE a ++ opsE i
  | .arrayRepeat _ e _ => opsE e
  | .ite _ c a b => opsE c ++ opsE a ++ opsE b
  | .block _ ss r => ss.flatMap opsS ++ opsE r
  | _ => []
partial def opsA : Core.CallArg → List Core.BinOp
  | .val e | .refTemp e => opsE e
  | .ref p | .refMut p => opsP p
partial def opsP : Core.Place → List Core.BinOp
  | .index _ _ b i _ => opsP b ++ opsE i
  | .field _ b .. => opsP b
  | _ => []
partial def opsS : Core.Stmt → List Core.BinOp
  | .let _ _ _ _ e | .ret _ e | .expr _ e => opsE e
  | .assign _ p e => opsP p ++ opsE e
  | .forRange _ _ _ lo hi body => opsE lo ++ opsE hi ++ body.flatMap opsS
  | _ => []
end

mutual
/-- `checked` flags of every index (expression or place), in order. -/
partial def idxE : Core.Expr → List Bool
  | .index _ _ a i c => idxE a ++ idxE i ++ [c]
  | .binary _ _ _ a b => idxE a ++ idxE b
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .arrayRepeat _ a _ => idxE a
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as => as.flatMap idxE
  | .call _ _ _ args => args.flatMap fun a => match a with
    | .val e | .refTemp e => idxE e
    | .ref p | .refMut p => idxP p
  | .ite _ c a b => idxE c ++ idxE a ++ idxE b
  | .block _ ss r => ss.flatMap idxS ++ idxE r
  | _ => []
partial def idxP : Core.Place → List Bool
  | .index _ _ b i c => idxP b ++ idxE i ++ [c]
  | .field _ b .. => idxP b
  | _ => []
partial def idxS : Core.Stmt → List Bool
  | .let _ _ _ _ e | .ret _ e | .expr _ e => idxE e
  | .assign _ p e => idxP p ++ idxE e
  | .forRange _ _ _ lo hi body => idxE lo ++ idxE hi ++ body.flatMap idxS
  | _ => []
end

mutual
/-- All binder names (lets and for variables). -/
partial def bindersE : Core.Expr → List String
  | .block _ ss r => ss.flatMap bindersS ++ bindersE r
  | .ite _ c a b => bindersE c ++ bindersE a ++ bindersE b
  | .binary _ _ _ a b => bindersE a ++ bindersE b
  | .call _ _ _ args => args.flatMap fun a => match a with
    | .val e | .refTemp e => bindersE e
    | _ => []
  | .record _ _ es | .arrayLit _ es => es.flatMap bindersE
  | _ => []
partial def bindersS : Core.Stmt → List String
  | .let _ x _ _ e => x :: bindersE e
  | .forRange _ x _ lo hi body => x :: (bindersE lo ++ bindersE hi ++ body.flatMap bindersS)
  | .ret _ e | .expr _ e | .assign _ _ e => bindersE e
  | _ => []
end

def opsOf (ds : List SD) (f : String) : List Core.BinOp := ((funcBody ds f).map opsE).getD []
def idxOf (ds : List SD) (f : String) : List Bool := ((funcBody ds f).map idxE).getD []

/-! ## Goldilocks field (end-to-end: consts, mulHi, wrapping ops, ifs, expression bodies) -/

def P : Nat := 0xFFFFFFFF00000001
def EPS : Nat := 0xFFFFFFFF

def goldilocks : List SD := [
  const_ "P" tU64 (n P),
  const_ "EPSILON" tU64 (n EPS),
  -- fun add(a: U64, b: U64): U64 { val s = a +% b; val c = s < a;
  --   var r = s; if (c) { r = r +% EPSILON }; if (r >= P) { r = r -% P }; r }
  fn "add" [own "a" tU64, own "b" tU64] (some tU64) [
    val_ "s" (addW (v "a") (v "b")),
    var_ "r" (v "s"),
    ex (.ifE p0 (lt (v "s") (v "a")) (blk [set "r" (addW (v "r") (v "EPSILON"))]) none),
    ex (.ifE p0 (ge (v "r") (v "P")) (blk [set "r" (subW (v "r") (v "P"))]) none),
    ex (v "r")],
  fn "sub" [own "a" tU64, own "b" tU64] (some tU64) [
    ex (ite (ge (v "a") (v "b")) (blk [ex (sub (v "a") (v "b"))])
      (blk [ex (subW (subW (v "a") (v "b")) (v "EPSILON"))]))],
  fn "reduce" [own "lo" tU64, own "hi" tU64] (some tU64) [
    val_ "hh" (shr (v "hi") (n 32)),
    val_ "hl" (band (v "hi") (n EPS)),
    var_ "t0" (subW (v "lo") (v "hh")),
    ex (.ifE p0 (lt (v "lo") (v "hh")) (blk [cset .subWrap "t0" (v "EPSILON")]) none),
    val_ "t1" (mulW (v "hl") (v "EPSILON")),
    var_ "r" (addW (v "t0") (v "t1")),
    ex (.ifE p0 (lt (v "r") (v "t1")) (blk [cset .addWrap "r" (v "EPSILON")]) none),
    ex (.ifE p0 (ge (v "r") (v "P")) (blk [cset .subWrap "r" (v "P")]) none),
    ret (v "r")],
  -- expression body, return type inferred, uses `reduce` declared earlier and `mulHi`
  fnE "mul" [own "a" tU64, own "b" tU64] none
    (call "reduce" [mulW (v "a") (v "b"), call "mulHi" [v "a", v "b"]]),
  -- `square` is declared before `mul2` but calls a later function with an inferred type
  fnE "square" [own "a" tU64] (some tU64) (call "mul2" [v "a", v "a"]),
  fnE "mul2" [own "a" tU64, own "b" tU64] none (call "mul" [v "a", v "b"])
]

#guard ok goldilocks

def gl (f : String) (a b : Nat) : String := run goldilocks f [U64 a, U64 b]

def samples : List Nat :=
  [0, 1, 2, 3, EPS, EPS + 1, P - 1, P - 2, 0x123456789ABCDEF0 % P, 0xDEADBEEFCAFEBABE % P,
   2 ^ 63, 2 ^ 32, 0x8000000080000000]

#guard samples.all fun a => samples.all fun b => gl "add" a b == s!"{(a + b) % P}"
#guard samples.all fun a => samples.all fun b => gl "sub" a b == s!"{(a + P - b) % P}"
#guard samples.all fun a => samples.all fun b => gl "mul" a b == s!"{(a * b) % P}"
#guard run goldilocks "square" [U64 (P - 1)] == "1"

/-! ## Literal typing -/

#guard ok [fn "f" [] (some tU8) [valT "x" tU8 (n 255), ex (v "x")]]
#guard hasErr [fn "f" [] (some tU8) [valT "x" tU8 (n 256), ex (v "x")]]
  "integer literal 256 does not fit in U8 (max 255)"
#guard hasErr [fn "f" [] none [val_ "x" (n 5)]] "cannot infer the type of integer literal `5`"
#guard hasErr [fn "f" [] none [val_ "x" (add (n 1) (n 2))]] "cannot infer the type"
#guard run [fn "f" [] (some tU32) [val_ "x" (u32 7), ex (add (n 1) (v "x"))]] "f" [] == "8"
-- literal on the left gets its type from the right operand
#guard (match funcBody [fn "f" [own "x" tU16] (some tBool) [ex (lt (n 3) (v "x"))]] "f" with
  | some (.block _ [] (.binary .bool _ .ult (.lit (.uint .w16) 3) _)) => true | _ => false)
#guard hasErr [fn "f" [own "x" tU32, own "y" tU64] none [val_ "z" (add (v "x") (v "y"))]]
  "type mismatch: expected U32, found U64"
#guard hasErr [fn "f" [] (some tU64) [ex (u32 3)]] "type mismatch: expected U64, found U32"
#guard hasErr [fn "f" [] (some tBool) [ex (n 1)]] "expected Bool, found an integer literal"
-- `1 << 70` at U64: literal shift amount ≥ width is a runtime trap (checked shift kept)
#guard run [fn "f" [] (some tU64) [ex (shl (n 1) (n 70))]] "f" [] == "trap: badShift"
#guard run [fn "f" [] (some tU64) [ex (shl (n 1) (n 63))]] "f" [] == s!"{2^63}"
-- array literal element type from the typed element
#guard run [fn "f" [] (some tU8) [val_ "a" (arr [n 1, u8 2, n 3]), ex (idx (v "a") (n 2))]]
  "f" [] == "3"
#guard hasErr [fn "f" [] none [val_ "a" (arr [n 1, n 2])]] "cannot infer the type"
#guard hasErr [fn "f" [] (some tU64) [ex (idx (arr [u64 1, u64 2]) (n 0))], fn "g" [] none [val_ "a" (arr [])]]
  "empty array literal"

/-! ## Arithmetic semantics, traps -/

def arith : List SD := [
  fnE "add" [own "a" tU64, own "b" tU64] (some tU64) (add (v "a") (v "b")),
  fnE "sub8" [own "a" tU8, own "b" tU8] (some tU8) (sub (v "a") (v "b")),
  fnE "mul" [own "a" tU64, own "b" tU64] (some tU64) (mul (v "a") (v "b")),
  fnE "div" [own "a" tU64, own "b" tU64] (some tU64) (dv (v "a") (v "b")),
  fnE "rem" [own "a" tU64, own "b" tU64] (some tU64) (rm (v "a") (v "b")),
  fnE "shl" [own "a" tU64, own "k" tU8] (some tU64) (shl (v "a") (v "k")),
  fnE "shr" [own "a" tU32, own "k" tU32] (some tU32) (shr (v "a") (v "k")),
  fnE "neg" [own "a" tU64] (some tU64) (neg (v "a")),
  fnE "bnot" [own "a" tU8] (some tU8) (bnot (v "a")),
  fnE "wrap" [own "a" tU8, own "b" tU8] (some tU8) (addW (v "a") (v "b")),
  fnE "wsub" [own "a" tU8, own "b" tU8] (some tU8) (subW (v "a") (v "b")),
  fnE "wmul" [own "a" tU8, own "b" tU8] (some tU8) (mulW (v "a") (v "b")),
  fnE "u128" [own "a" tU128, own "b" tU128] (some tU128) (mul (v "a") (v "b"))
]
#guard ok arith
#guard run arith "add" [U64 (2^64 - 1), U64 1] == "trap: overflow"
#guard run arith "add" [U64 (2^64 - 2), U64 1] == s!"{2^64 - 1}"
#guard run arith "sub8" [U .w8 3, U .w8 4] == "trap: overflow"
#guard run arith "sub8" [U .w8 4, U .w8 4] == "0"
#guard run arith "mul" [U64 (2^32), U64 (2^32)] == "trap: overflow"
#guard run arith "div" [U64 7, U64 0] == "trap: divByZero"
#guard run arith "rem" [U64 7, U64 3] == "1"
#guard run arith "shl" [U64 1, U .w8 64] == "trap: badShift"
#guard run arith "shl" [U64 3, U .w8 2] == "12"
#guard run arith "shr" [U .w32 0x80000000, U .w32 31] == "1"
#guard run arith "shr" [U .w32 1, U .w32 32] == "trap: badShift"
#guard run arith "neg" [U64 0] == "0"
#guard run arith "neg" [U64 1] == "trap: overflow"
#guard run arith "bnot" [U .w8 0x0F] == "240"
#guard run arith "wrap" [U .w8 200, U .w8 100] == "44"
#guard run arith "wsub" [U .w8 1, U .w8 2] == "255"
#guard run arith "wmul" [U .w8 16, U .w8 17] == "16"
#guard run arith "u128" [U .w128 (2^64), U .w128 (2^63)] == s!"{2^127}"
#guard run arith "u128" [U .w128 (2^64), U .w128 (2^64)] == "trap: overflow"
-- shift amount of a narrower type is zero-extended in Core
#guard (match funcBody arith "shl" with
  | some (.binary _ _ .shlChecked _ (.cast (.uint .w64) .zext _)) => true | _ => false)
#guard hasErr [fnE "f" [own "a" tU32, own "k" tU64] (some tU32) (shl (v "a") (v "k"))]
  "shift amount of type U64 is wider"
#guard hasErr [fnE "f" [own "a" tBool, own "b" tBool] (some tBool) (add (v "a") (v "b"))]
  "`+` needs integers, found Bool"
#guard hasErr [fnE "f" [own "a" tBool, own "b" tBool] (some tBool) (lt (v "a") (v "b"))]
  "`<` needs integers"

/-! ## Bool ops -/

def bools : List SD := [
  fnE "f" [own "a" tBool, own "b" tBool] (some tBool)
    (lor (land (v "a") (lnot (v "b"))) (eq (bxor (v "a") (v "b")) ff)),
  -- short circuit: `false && (1/0 == 0)` must not trap
  fnE "sc" [own "z" tU64] (some tBool) (land ff (eq (dv (u64 1) (v "z")) (n 0))),
  fnE "sc2" [own "z" tU64] (some tBool) (lor tt (eq (dv (u64 1) (v "z")) (n 0))),
  fnE "nsc" [own "z" tU64] (some tBool) (band ff (eq (dv (u64 1) (v "z")) (n 0)))
]
#guard ok bools
#guard run bools "f" [.bool true, .bool false] == "true"
#guard run bools "f" [.bool false, .bool true] == "false"
#guard run bools "f" [.bool true, .bool true] == "true"
#guard run bools "sc" [U64 0] == "false"
#guard run bools "sc2" [U64 0] == "true"
#guard run bools "nsc" [U64 0] == "trap: divByZero"

/-! ## Check elision -/

def el (body : List SS) (ps : List Syntax.Param := [own "x" tU64, own "a" (tArr tU64 8)])
    (r : ST := tU64) : List SD :=
  [const_ "K" tU64 (n 5), const_ "Z" tU64 (n 0), fn "f" ps (some r) body]

-- constants: literal + literal and const + literal elided; anything with a parameter checked
#guard opsOf (el [ex (add (u64 1) (u64 2))]) "f" == [.addWrap]
#guard opsOf (el [ex (add (v "K") (n 2))]) "f" == [.addWrap]
#guard opsOf (el [ex (add (v "x") (n 2))]) "f" == [.addChecked]
#guard opsOf (el [ex (add (n (2^64 - 1)) (n 1))]) "f" == [.addChecked]
#guard opsOf (el [ex (sub (v "K") (n 5))]) "f" == [.subWrap]
#guard opsOf (el [ex (sub (v "K") (n 6))]) "f" == [.subChecked]
#guard opsOf (el [ex (mul (n (2^32 - 1)) (n (2^32 + 1)))]) "f" == [.mulWrap]
#guard opsOf (el [ex (mul (n (2^32)) (n (2^32)))]) "f" == [.mulChecked]
-- nonzero literal divisor
#guard opsOf (el [ex (dv (v "x") (n 3))]) "f" == [.udivNZ]
#guard opsOf (el [ex (rm (v "x") (v "K"))]) "f" == [.uremNZ]
#guard opsOf (el [ex (dv (v "x") (v "Z"))]) "f" == [.udivChecked]
#guard opsOf (el [ex (dv (v "x") (v "x"))]) "f" == [.udivChecked]
-- literal shift amounts
#guard opsOf (el [ex (shl (v "x") (n 63))]) "f" == [.shlInRange]
#guard opsOf (el [ex (shr (v "x") (n 64))]) "f" == [.lshrChecked]
#guard opsOf (el [ex (shr (v "x") (v "x"))]) "f" == [.lshrChecked]
-- unary minus of literal 0 / of a parameter
#guard opsOf (el [ex (neg (n 0))]) "f" == [.subWrap]
#guard opsOf (el [ex (neg (v "x"))]) "f" == [.subChecked]
-- literal indices
#guard idxOf (el [ex (idx (v "a") (n 7))]) "f" == [false]
#guard idxOf (el [ex (idx (v "a") (n 8))]) "f" == [true]
#guard run (el [ex (idx (v "a") (n 8))]) "f" [U64 0, .array .u64 ((List.range 8).map U64)]
  == "trap: outOfBounds"
#guard idxOf (el [ex (idx (v "a") (v "x"))]) "f" == [true]
-- for variables with constant bounds
#guard idxOf (el [var_ "s" (u64 0), for_ "i" (n 0) (n 8) [cset .add "s" (idx (v "a") (v "i"))],
  ex (v "s")]) "f" == [false]
#guard idxOf (el [var_ "s" (u64 0), for_ "i" (n 0) (n 9) [cset .add "s" (idx (v "a") (v "i"))],
  ex (v "s")]) "f" == [true]
#guard idxOf (el [var_ "s" (u64 0), for_ "i" (n 0) (v "x") [cset .add "s" (idx (v "a") (v "i"))],
  ex (v "s")]) "f" == [true]
-- `i + 1` with i < 7 stays in bounds and cannot overflow
#guard (let ds := el [var_ "s" (u64 0),
    for_ "i" (n 0) (n 7) [cset .addWrap "s" (idx (v "a") (add (v "i") (n 1)))], ex (v "s")]
  idxOf ds "f" == [false] && (opsOf ds "f").contains .addWrap && !(opsOf ds "f").contains .addChecked)
-- `i + 1` with a non-constant bound `x`: i ≤ 2^64 - 2, so `i + 1` cannot overflow
#guard (opsOf (el [for_ "i" (n 0) (v "x") [val_ "j" (add (v "i") (n 1))], ex (u64 0)]) "f")
  == [.addWrap]
-- a `var` loses its range; a `val` keeps it
#guard idxOf (el [var_ "k" (u64 3), ex (idx (v "a") (v "k"))]) "f" == [true]
#guard idxOf (el [val_ "k" (u64 3), ex (idx (v "a") (v "k"))]) "f" == [false]
#guard idxOf (el [val_ "k" (band (v "x") (n 7)), ex (idx (v "a") (v "k"))]) "f" == [false]
#guard idxOf (el [ex (idx (v "a") (band (v "x") (n 15)))]) "f" == [true]
#guard idxOf (el [ex (idx (v "a") (rm (v "x") (n 8)))]) "f" == [false]
#guard idxOf (el [ex (idx (v "a") (shr (v "x") (n 61)))]) "f" == [false]
-- elided programs still compute the right thing (the evaluator fails loudly on an elided
-- check that would fail)
#guard run (el [var_ "s" (u64 0),
    for_ "i" (n 0) (n 8) [cset .add "s" (idx (v "a") (band (add (v "i") (v "x")) (n 7)))],
    ex (v "s")]) "f" [U64 3, .array .u64 ((List.range 8).map U64)] == "28"

/-! ## Unique binder names, shadowing -/

def shadow : List SD := [
  fn "f" [own "x" tU64] (some tU64) [
    val_ "y" (blk [val_ "x" (add (v "x") (n 1)), ex (v "x")]),  -- inner x = outer x + 1
    val_ "z" (blk [val_ "x" (mul (v "x") (n 10)), ex (v "x")]),  -- uses outer (param) x
    for_ "i" (n 0) (n 2) [val_ "y" (v "i")],
    for_ "i" (n 0) (n 2) [val_ "y" (v "i")],
    ex (add (add (v "x") (v "y")) (v "z"))]
]
#guard run shadow "f" [U64 1] == "13"
#guard (match funcBody shadow "f" with
  | some b => let bs := "x" :: bindersE b; bs.eraseDups.length == bs.length
  | _ => false)
#guard (match funcBody shadow "f" with
  | some b => bindersE b == ["y", "x'1", "z", "x'2", "i", "y'3", "i'4", "y'5"]
  | _ => false)
#guard hasErr [fn "f" [] none [val_ "x" (u64 1), val_ "x" (u64 2)]] "`x` is already declared in this scope"
#guard hasErr [fn "f" [own "x" tU64, own "x" tU64] none []] "duplicate parameter `x`"
#guard hasErr [fn "f" [] none [ex (v "nope")]] "unknown name `nope`"

/-! ## Control flow: if / when / return / divergence -/

def ctl : List SD := [
  fn "sign" [own "x" tU64] (some tU64) [
    ex (whenE [(eq (v "x") (n 0), n 0), (lt (v "x") (n 10), n 1)] (some (n 2)))],
  fn "early" [own "x" tU64] (some tU64) [
    ex (.ifE p0 (eq (v "x") (n 0)) (blk [ret (n 100)]) none),
    val_ "y" (ite (gt (v "x") (n 5)) (blk [ret (n 5)]) (blk [ex (v "x")])),
    ex (add (v "y") (n 1))],
  fn "both" [own "x" tU64] (some tU64) [
    ex (ite (eq (v "x") (n 0)) (blk [ret (n 1)]) (blk [ret (n 2)]))],
  fn "loopret" [own "x" tU64] (some tU64) [
    for_ "i" (n 0) (n 10) [ex (.ifE p0 (eq (v "i") (v "x")) (blk [ret (mul (v "i") (n 2))]) none)],
    ret (n 999)],
  fn "stmtIf" [own "x" tU64] (some tU64) [
    var_ "r" (u64 0),
    ex (ite (gt (v "x") (n 1)) (blk [set "r" (n 1), ex (v "x")]) (blk [ex (call "sign" [v "x"])])),
    ex (whenE [(eq (v "x") (n 3), blk [set "r" (n 3)])] none),
    ex (v "r")]
]
#guard ok ctl
#guard [0, 1, 9, 10, 1000].map (fun x => run ctl "sign" [U64 x]) == ["0", "1", "1", "2", "2"]
#guard [0, 3, 6].map (fun x => run ctl "early" [U64 x]) == ["100", "4", "5"]
#guard [0, 1].map (fun x => run ctl "both" [U64 x]) == ["1", "2"]
#guard (match funcBody [fnE "g" [own "x" tU64] (some tU64) (ite (eq (v "x") (n 0)) (blk [ret (n 1)]) (blk [ret (n 2)]))] "g" with
  | some (.block _ [.expr _ (.ite ..)] (.unreachable (.uint .w64))) => true | _ => false)
#guard run [fnE "g" [own "x" tU64] (some tU64) (ite (eq (v "x") (n 0)) (blk [ret (n 1)]) (blk [ret (n 2)]))] "g" [U64 3] == "2"
#guard [0, 4, 20].map (fun x => run ctl "loopret" [U64 x]) == ["0", "8", "999"]
#guard [0, 2, 3].map (fun x => run ctl "stmtIf" [U64 x]) == ["0", "1", "3"]
-- `both` ends in `unreachable U64` (invariant 8)
#guard (match funcBody ctl "both" with
  | some (.block _ [_] (.unreachable (.uint .w64))) => true | _ => false)
-- the diverging `then` branch of `early` is retyped with an unreachable tail
#guard (match funcBody ctl "early" with
  | some (.block _ [_, .let _ _ _ _ (.ite _ _ (.block (.uint .w64) [.ret ..] (.unreachable _)) _)] _) => true
  | _ => false)
#guard hasErr [fn "f" [own "x" tU64] (some tU64) [ex (.ifE p0 (eq (v "x") (n 0)) (blk [ret (n 1)]) none)]]
  "this block must produce a value of type U64"
#guard hasErr [fn "f" [own "x" tU64] (some tU64) [val_ "y" (.ifE p0 tt (v "x") none), ex (v "y")]]
  "`if` without `else` has no value"
#guard hasErr [fnE "f" [own "x" tU64] none (blk [ret (v "x")])] "`return` needs a declared return type"
#guard hasErr [fn "f" [] none [ret (u64 1)]] "type mismatch: expected Unit, found U64"
#guard hasErr [fn "f" [] (some tU64) [.ret p0 none]] "`return` without a value"
#guard hasErr [fn "f" [own "x" tU64] (some tU64) [ex (ite tt (v "x") (blk [ex tt]))]]
  "expected U64, found Bool"
#guard hasErr [fn "f" [own "x" tU64] none [val_ "y" (ite tt (v "x") (blk [ex tt]))]]
  "expected U64, found Bool"
-- an operand that diverges with no type of its own (an all-`return` `if`) takes its type
-- from the other operand, whichever side it is on (fuzz regression
-- elab_diverging_if_left_operand); if nothing gives it one, the operation diverges untyped
def allRet (a b : SE) : SE := ite (v "c") (blk [ret a]) (blk [ret b])
def dvg : List SD := [
  fnE "cmpLeft" [own "c" tBool, own "x" tU32] (some tBool) (lt (allRet tt ff) (v "x")),
  fnE "cmpRight" [own "c" tBool, own "x" tU32] (some tBool) (gt (v "x") (allRet tt ff)),
  fn "addLeft" [own "c" tBool, own "x" tU32] (some tU32)
    [val_ "y" (add (allRet (n 1) (n 2)) (v "x")), ex (v "y")],
  fnE "cmpBoth" [own "c" tBool] (some tBool) (eq (allRet tt ff) (allRet ff tt)),
  fnE "addBoth" [own "c" tBool] (some tU32) (add (allRet (n 1) (n 2)) (allRet (n 3) (n 4))),
  fnE "amount" [own "c" tBool, own "x" tU64] (some tU64) (shl (v "x") (allRet (n 5) (n 6))),
  fnE "cast" [own "c" tBool] (some tU64) (meth (allRet (n 7) (n 8)) "toU64"),
  fnE "index" [own "c" tBool, own "a" (tArr tU64 2)] (some tU64) (idx (v "a") (allRet (n 9) (n 1))),
  fnE "negUntyped" [own "c" tBool, own "x" tU32] (some tU32) (add (neg (allRet (n 1) (n 2))) (v "x")),
  fn "bounds" [own "c" tBool] (some tU32)
    [for_ "i" (allRet (n 3) (n 4)) (allRet (n 5) (n 6)) [], ex (u32 0)]]
#guard ok dvg
#guard [true, false].map (fun b => run dvg "cmpLeft" [.bool b, U .w32 4]) == ["true", "false"]
#guard [true, false].map (fun b => run dvg "addLeft" [.bool b, U .w32 4]) == ["1", "2"]
#guard [true, false].map (fun b => run dvg "addBoth" [.bool b]) == ["1", "2"]
#guard run dvg "cmpBoth" [.bool true] == "true"
#guard run dvg "amount" [.bool false, U64 1] == "6"
#guard run dvg "cast" [.bool true] == "7"
#guard run dvg "index" [.bool true, .array .u64 [U64 0, U64 0]] == "9"
#guard run dvg "negUntyped" [.bool false, U .w32 0] == "2"
#guard run dvg "bounds" [.bool true] == "3"
-- the diverging left operand is retyped to U32 (invariant 8), like a diverging branch
#guard (match funcBody dvg "cmpLeft" with
  | some (.block _ [.expr _ (.binary .bool _ .ult (.ite (.uint .w32) ..) (.var (.uint .w32) ..))] _) => true
  | _ => false)
-- an untyped field / index receiver takes the expected type of the read
#guard run [data_ "P" [("a", tU32)], fn "f" [own "c" tBool, own "x" tU32] (some tU32)
    [valT "y" tU32 (fld (allRet (n 1) (n 2)) "a"), ex (add (v "y") (v "x"))]] "f" [.bool false, U .w32 0] == "2"
-- a non-diverging Unit operand is still rejected next to an untyped one
#guard hasErr [fn "u" [] none [], fnE "f" [own "c" tBool] (some tBool) (eq (allRet tt ff) (call "u" []))]
  "cannot compare values of type Unit"
-- an untyped operand never supplies a literal's type
#guard hasErr [fnE "f" [own "c" tBool] (some tBool) (lt (allRet tt ff) (n 4))]
  "cannot infer the type of integer literal `4`"
#guard hasErr [fnE "f" [own "c" tBool] (some tBool) (lt (n 4) (allRet tt ff))]
  "cannot infer the type of integer literal `4`"
-- Unit function: last expression value is discarded
#guard run [fnE "g" [] (some tU64) (u64 4), fn "f" [] none [ex (call "g" [])]] "f" [] == "()"
-- statements after a `return` are dropped
#guard run [fn "f" [] (some tU64) [ret (u64 1), ex (call "f2" [])], fnE "f2" [] (some tU64) (u64 2)]
  "f" [] == "1"

/-! ## Assignment, compound assignment -/

def asg : List SD := [
  fn "f" [own "x" tU64] (some tU64) [
    var_ "a" (v "x"),
    cset .add "a" (n 2),
    cset .shl "a" (u8 1),
    cset .bxor "a" (n 1),
    cset .subWrap "a" (n 100),
    ex (v "a")],
  fn "arr" [] (some (tArr tU64 4)) [
    var_ "a" (rep (u64 0) 4),
    for_ "i" (n 0) (n 4) [setI "a" (v "i") (mul (v "i") (v "i"))],
    csetI .add "a" (n 1) (n 10),
    -- index with effects (a call) is hoisted into a temporary
    csetI .mul "a" (call "pick" [n 3]) (n 2),
    ex (v "a")],
  fnE "pick" [own "k" tU64] (some tU64) (v "k"),
  fn "oob" [own "i" tU64] none [
    var_ "a" (rep (u64 0) 4),
    -- place is evaluated (and bounds-checked) before the value: OOB wins over overflow
    setI "a" (v "i") (add (u64 (2^64 - 1)) (v "i"))]
]
#guard ok asg
#guard run asg "f" [U64 5] == s!"{(((5 + 2) * 2) ^^^ 1) + 2^64 - 100}"
#guard run asg "arr" [] == "[0, 11, 4, 18]"
#guard run asg "oob" [U64 4] == "trap: outOfBounds"
#guard run asg "oob" [U64 1] == "trap: overflow"
#guard (match funcBody asg "arr" with
  | some (.block _ ss _) => ss.any fun s => match s with
    | .let _ t _ _ (.call ..) => (t.splitOn "'").headD "" == "tmp" | _ => false
  | _ => false)
#guard hasErr [fn "f" [] none [val_ "a" (u64 1), set "a" (n 2)]]
  "cannot assign to `a`: it is a `val`"
#guard hasErr [fn "f" [own "p" tU64] none [set "p" (n 2)]] "cannot assign to `p`: it is a by-value parameter"
#guard hasErr [fn "f" [ref "p" tU64] none [set "p" (n 2)]] "cannot assign to `p`: it is a `&` (read-only) parameter"
#guard hasErr [fn "f" [] none [for_ "i" (n 0) (n 2) [set "i" (n 0)]]] "cannot assign to `i`: it is a `for` loop variable"
#guard hasErr [const_ "C" tU64 (n 1), fn "f" [] none [set "C" (n 0)]] "cannot assign to constant `C`"
#guard hasErr [fn "f" [] none [val_ "a" (arr [u64 1]), setI "a" (n 0) (n 2)]] "cannot assign to `a`: it is a `val`"
#guard hasErr [data_ "R" [("x", tU64)], fn "f" [] none [var_ "r" (call "R" [n 1]),
  .assign p0 (.field p0 (.var p0 "r") "x") none (n 2)]] "record fields are immutable"
#guard hasErr [fn "f" [] none [var_ "a" (u64 1), cset .add "a" tt]] "type mismatch: expected U64, found Bool"

/-! ## Records: construction, named args, copy -/

def recs : List SD := [
  data_ "R" [("a", tU64), ("b", tU64), ("c", tU8)],
  fn "pos" [] (some (ty "R")) [ex (call "R" [n 1, n 2, n 3])],
  fn "named" [] (some (ty "R")) [ex (callN "R" [("c", n 3), ("a", n 1), ("b", n 2)])],
  -- source order matters: `b` is evaluated first and overflows before `a` divides by zero
  fn "order" [own "z" tU64] (some (ty "R")) [
    ex (callN "R" [("b", sub (u64 1) (n 2)), ("a", dv (u64 1) (v "z")), ("c", n 0)])],
  fn "cp" [own "r" (ty "R")] (some (ty "R")) [ex (copyE (v "r") [("c", n 9), ("a", fld (v "r") "b")])],
  fn "cp2" [own "r" (ty "R")] (some (ty "R")) [ex (copyE (v "r") [("b", n 7)])],
  fn "sum" [own "r" (ty "R")] (some tU64) [
    ex (add (add (fld (v "r") "a") (fld (v "r") "b")) (meth (fld (v "r") "c") "toU64"))]
]
#guard ok recs
def Rv (a b c : Nat) : Value := .record "R" [U64 a, U64 b, U .w8 c]
#guard run recs "pos" [] == "R(1, 2, 3)"
#guard run recs "named" [] == "R(1, 2, 3)"
#guard run recs "order" [U64 0] == "trap: overflow"
#guard run recs "cp" [Rv 1 2 3] == "R(2, 2, 9)"
#guard run recs "cp2" [Rv 1 2 3] == "R(1, 7, 3)"
#guard run recs "sum" [Rv 1 2 3] == "6"
-- out-of-order named construction binds temporaries (in source order)
#guard (match funcBody recs "named" with
  | some (.block _ [] (.block _ [.let .., .let .., .let ..] (.record _ "R" [.var .., .var .., .var ..]))) => true
  | _ => false)
#guard (match funcBody recs "pos" with
  | some (.block _ [] (.record _ "R" [.lit .., .lit .., .lit ..])) => true | _ => false)
#guard hasErr (recs ++ [fn "bad" [] (some (ty "R")) [ex (call "R" [n 1, n 2])]]) "missing argument(s) for record `R`: `c`"
#guard hasErr (recs ++ [fn "bad" [] (some (ty "R")) [ex (callN "R" [("a", n 1), ("a", n 2), ("c", n 3)])]])
  "argument `a` of record `R` is given twice"
#guard hasErr (recs ++ [fn "bad" [] (some (ty "R")) [ex (callN "R" [("a", n 1), ("q", n 2), ("c", n 3)])]])
  "has no parameter or field named `q`"
#guard hasErr (recs ++ [fn "bad" [own "r" (ty "R")] (some tU64) [ex (fld (v "r") "zz")]])
  "record `R` has no field `zz`"
#guard hasErr (recs ++ [fn "bad" [own "r" (ty "R")] (some (ty "R")) [ex (meth (v "r") "copy" [n 1])]])
  "`copy` arguments must be named"
#guard hasErr [data_ "A" [("b", ty "B")], data_ "B" [("a", tArr (ty "A") 2)]] "contains itself"
#guard hasErr [data_ "A" [("x", tU64), ("x", tU8)]] "duplicate field `x`"
#guard ok [data_ "A" [("b", ty "B")], data_ "B" [("x", tU8)], fn "f" [own "a" (ty "A")] (some tU8) [ex (fld (fld (v "a") "b") "x")]]

/-! ## Casts and intrinsics -/

def casts : List SD := [
  fnE "widen" [own "x" tU8] (some tU128) (meth (v "x") "toU128"),
  fnE "trunc" [own "x" tU64] (some tU8) (meth (v "x") "truncU8"),
  fnE "b2u" [own "b" tBool] (some tU64) (meth (v "b") "toU64"),
  fnE "same" [own "x" tU64] (some tU64) (meth (v "x") "toU64"),
  fnE "lit" [] (some tU64) (meth (n 5) "toU64"),
  fnE "hi" [own "a" tU64, own "b" tU64] (some tU64) (call "mulHi" [v "a", v "b"]),
  fnE "wide" [own "a" tU64, own "b" tU64] (some tU128) (call "mulWide" [v "a", v "b"]),
  fnE "wide32" [own "a" tU32] (some tU64) (call "mulWide" [v "a", n 3]),
  fnE "rl" [own "x" tU64, own "k" tU32] (some tU64) (call "rotl" [v "x", v "k"]),
  fnE "rr" [own "x" tU8] (some tU8) (call "rotr" [v "x", n 1])
]
#guard ok casts
#guard run casts "widen" [U .w8 200] == "200"
#guard run casts "trunc" [U64 0x1234] == "52"
#guard run casts "b2u" [.bool true] == "1"
#guard run casts "same" [U64 9] == "9"
#guard run casts "lit" [] == "5"
#guard run casts "hi" [U64 (2^64 - 1), U64 (2^64 - 1)] == s!"{2^64 - 2}"
#guard run casts "wide" [U64 (2^64 - 1), U64 (2^64 - 1)] == s!"{(2^64 - 1) * (2^64 - 1)}"
#guard run casts "wide32" [U .w32 (2^32 - 1)] == s!"{(2^32 - 1) * 3}"
#guard run casts "rl" [U64 (2^63 + 1), U .w32 1] == "3"
#guard run casts "rl" [U64 5, U .w32 64] == "5"
#guard run casts "rr" [U .w8 1] == "128"
#guard (match funcBody casts "same" with | some (.var ..) => true | _ => false)
#guard (match funcBody casts "widen" with | some (.cast (.uint .w128) .zext _) => true | _ => false)
#guard (match funcBody casts "rl" with
  | some (.intrinsic _ .rotl [_, .cast (.uint .w64) .zext _]) => true | _ => false)
#guard hasErr [fnE "f" [own "x" tU64] (some tU8) (meth (v "x") "toU8")] "would narrow U64 to U8"
#guard hasErr [fnE "f" [own "x" tU8] (some tU64) (meth (v "x") "truncU64")] "cannot widen U8"
#guard hasErr [fnE "f" [own "x" tU128] (some tU128) (call "mulHi" [v "x", v "x"])] "not supported on U128"
#guard hasErr [fnE "f" [own "x" tU64] (some tU64) (meth (v "x") "frob")] "unknown method `frob`"
#guard hasErr [fnE "f" [own "x" tU64] (some tU64) (call "toU64" [v "x"])] "is a method"
#guard hasErr [fnE "mulHi" [own "x" tU64] (some tU64) (v "x")] "built-in intrinsic"

/-! ## Borrows: implicit borrows at call sites -/

def borrows : List SD := [
  const_ "TBL" (tArr tU64 4) (arr [n 10, n 20, n 30, n 40]),
  fn "inc" [mutR "x" tU64] none [cset .add "x" (n 1)],
  fn "sum" [ref "a" (tArr tU64 4)] (some tU64) [
    var_ "s" (u64 0), for_ "i" (n 0) (n 4) [cset .add "s" (idx (v "a") (v "i"))], ex (v "s")],
  fn "get" [ref "a" (tArr tU64 4), own "i" tU64] (some tU64) [ex (idx (v "a") (v "i"))],
  fn "bump" [mutR "a" (tArr tU64 4)] none [
    for_ "i" (n 0) (n 4) [csetI .add "a" (v "i") (n 1)], ex (call "inc" [idx (v "a") (n 0)])],
  fn "swap" [mutR "x" tU64, mutR "y" tU64] none [
    val_ "t" (v "x"), set "x" (v "y"), set "y" (v "t")],
  fn "main" [own "k" tU64] (some tU64) [
    var_ "a" (arr [u64 1, n 2, n 3, n 4]),
    ex (call "bump" [v "a"]),                               -- a = [3,3,4,5]
    ex (call "inc" [idx (v "a") (v "k")]),                  -- a[k] += 1
    ex (call "swap" [idx (v "a") (n 0), idx (v "a") (n 3)]) |> fun _ => ex (u64 0),
    val_ "s1" (call "sum" [v "a"]),
    val_ "s2" (call "sum" [v "TBL"]),                       -- borrow a const
    val_ "s3" (call "sum" [arr [n 1, n 1, n 1, n 1]]),      -- borrow a temporary
    val_ "g" (call "get" [v "TBL", n 2]),
    ex (add (add (add (v "s1") (v "s2")) (v "s3")) (v "g"))],
  fn "sw" [] (some (tArr tU64 2)) [
    var_ "x" (u64 1), var_ "y" (u64 2), ex (call "swap" [v "x", v "y"]),
    ex (arr [v "x", v "y"])]
]
#guard ok borrows
#guard run borrows "main" [U64 1] == s!"{(3 + 4 + 4 + 5) + 100 + 4 + 30}"
#guard run borrows "main" [U64 4] == "trap: outOfBounds"
#guard run borrows "sw" [] == "[2, 1]"
#guard run borrows "inc" [U64 41] == "() 42"
#guard (match funcBody borrows "main" with
  | some (.block _ ss _) =>
    let calls := ss.filterMap fun s => match s with
      | .let _ _ _ _ (.call _ _ "sum" [a]) => some a | _ => none
    match calls with
    | [Core.CallArg.ref (.var _ "a" .own), Core.CallArg.ref (.const _ "TBL"), Core.CallArg.refTemp (.arrayLit ..)] => true
    | _ => false
  | _ => false)
#guard (match funcBody borrows "main" with
  | some (.block _ ss _) => ss.any fun s => match s with
    | .expr _ (.call _ _ "inc" [.refMut (.index _ _ (.var _ "a" .own) _ true)]) => true | _ => false
  | _ => false)
-- a `&mut` parameter re-borrowed as `&mut` (element of it): `bump` calls inc(a[0])
#guard (match funcBody borrows "bump" with
  | some (.block _ ss _) => ss.any (fun s => s matches .expr _ (.call _ _ "inc" [.refMut (.index _ _ (.var _ "a" .refMut) _ false)]))
  | _ => false)

/-! ## Ownership errors -/

#guard hasErr (borrows ++ [fn "bad" [] none [val_ "c" (u64 1), ex (call "inc" [v "c"])]])
  "cannot pass `c` as `&mut` to `inc`: it is a `val`"
#guard hasErr (borrows ++ [fn "bad" [] none [ex (call "bump" [v "TBL"])]])
  "cannot pass `TBL` as `&mut` to `bump`: it is a constant"
#guard hasErr (borrows ++ [fn "bad" [] none [for_ "i" (n 0) (n 3) [ex (call "inc" [v "i"])]]])
  "it is a `for` loop variable"
#guard hasErr (borrows ++ [fn "bad" [ref "p" tU64] none [ex (call "inc" [v "p"])]])
  "it is a `&` (read-only) parameter"
#guard hasErr (borrows ++ [fn "bad" [own "p" tU64] none [ex (call "inc" [v "p"])]])
  "it is a by-value parameter"
#guard hasErr (borrows ++ [fn "bad" [] none [ex (call "inc" [u64 3])]])
  "must be a `var` (or an element of one)"
-- aliasing within one call
#guard hasErr (borrows ++ [fn "bad" [] none [var_ "x" (u64 1), ex (call "swap" [v "x", v "x"])]])
  "`x` is passed as `&mut` to `swap` and also passed as `&mut` in another argument"
#guard hasErr (borrows ++ [fn "bad" [] none [var_ "a" (rep (u64 0) 4),
    ex (call "swap" [idx (v "a") (n 0), idx (v "a") (n 1)])]])
  "`a` is passed as `&mut` to `swap`"
-- v2 §4.2 rule 1: a by-value argument may read the root of a `&mut` argument (the read
-- completes before the call) but not write it
#guard ok (borrows ++ [
    fn "mix" [mutR "a" (tArr tU64 4), own "x" tU64] none [],
    fn "fine" [] none [var_ "a" (rep (u64 0) 4), ex (call "mix" [v "a", idx (v "a") (n 0)])]])
#guard hasErr (borrows ++ [
    fn "mix" [mutR "a" (tArr tU64 4), own "x" tU64] none [],
    fn "zap" [mutR "a" (tArr tU64 4)] (some tU64) [ex (u64 0)],
    fn "bad" [] none [var_ "a" (rep (u64 0) 4), ex (call "mix" [v "a", call "zap" [v "a"]])]])
  "`a` is passed as `&mut` to `mix` and modified by another argument of the same call"
#guard hasErr (borrows ++ [
    fn "mix" [ref "b" (tArr tU64 4), mutR "a" (tArr tU64 4)] none [],
    fn "bad" [] none [var_ "a" (rep (u64 0) 4), ex (call "mix" [v "a", v "a"])]])
  "and also borrowed in another argument"
-- reading inside a nested `&` call in a by-value argument is a completed read too
#guard ok (borrows ++ [
    fn "mix" [mutR "a" (tArr tU64 4), own "x" tU64] none [],
    fn "fine" [] none [var_ "a" (rep (u64 0) 4), ex (call "mix" [v "a", call "sum" [v "a"]])]])
-- the &mut argument's own index may read the root; different variables are fine
#guard ok (borrows ++ [fn "fine" [] none [var_ "a" (rep (u64 0) 4), var_ "b" (rep (u64 1) 4),
    ex (call "inc" [idx (v "a") (idx (v "a") (n 0))]),
    ex (call "swap" [idx (v "a") (n 0), idx (v "b") (n 0)])]])

-- a `&` argument whose root is written by a later argument of the same call
def refLater : List SD := [
  fnE "f" [ref "x" (tArr tU64 2), own "y" tU64] (some tU64) (idx (v "x") (n 0)),
  fnE "fr" [own "y" tU64, ref "x" (tArr tU64 2)] (some tU64) (idx (v "x") (n 0)),
  fnE "f2" [ref "x" (tArr tU64 2), ref "z" (tArr tU64 2)] (some tU64) (idx (v "x") (n 0)),
  fn "h" [mutR "x" (tArr tU64 2)] (some tU64) [setI "x" (n 0) (u64 9), ex (u64 0)],
  fn "rd" [ref "x" (tArr tU64 2)] (some tU64) [ex (idx (v "x") (n 1))]]
-- (1) assignment inside a block argument
#guard hasErr (refLater ++ [fn "bad" [] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    ex (call "f" [v "a", blk [setI "a" (n 0) (u64 9), ex (u64 0)]])]])
  "`a` is borrowed by `f` and modified by a later argument of the same call"
-- (2) nested call passing the root as `&mut`
#guard hasErr (refLater ++ [fn "bad" [] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    ex (call "f" [v "a", call "h" [v "a"]])]])
  "`a` is borrowed by `f` and modified by a later argument"
-- nested deeper (inside an `if` and a binary op)
#guard hasErr (refLater ++ [fn "bad" [own "c" tBool] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    var_ "b" (arr [u64 1, u64 2]),
    ex (call "f" [v "a", add (n 1) (ite (v "c") (call "h" [v "b"]) (call "h" [v "a"]))])]])
  "`a` is borrowed by `f` and modified"
-- a write inside a `for` loop of a block argument
#guard hasErr (refLater ++ [fn "bad" [] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    ex (call "f" [v "a", blk [for_ "i" (n 0) (n 2) [setI "a" (v "i") (u64 9)], ex (u64 0)]])]])
  "`a` is borrowed by `f`"
-- an earlier write is fine (evaluated before the borrow is taken): result sees it
#guard ok (refLater ++ [fn "m" [] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    ex (call "fr" [call "h" [v "a"], v "a"])]])
#guard run (refLater ++ [fn "m" [] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    ex (call "fr" [call "h" [v "a"], v "a"])]]) "m" [] == "9"
#guard run (refLater ++ [fn "m" [] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    ex (call "fr" [blk [setI "a" (n 0) (u64 7), ex (u64 0)], v "a"])]]) "m" [] == "7"
-- later arguments that only read the root (by value, `&`, or a nested `&` call) are fine
#guard ok (refLater ++ [fn "m" [] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    ex (add (call "f" [v "a", idx (v "a") (n 1)])
      (add (call "f2" [v "a", v "a"]) (call "f" [v "a", call "rd" [v "a"]])))]])
-- writing a different variable in a later argument is fine
#guard run (refLater ++ [fn "m" [] (some tU64) [var_ "a" (arr [u64 1, u64 2]),
    var_ "b" (arr [u64 1, u64 2]),
    ex (call "f" [v "a", call "h" [v "b"]])]]) "m" [] == "1"

/-! ## Ownership on hand-built Core (bypassing Elab) -/

open Core in
def handCore (body : Core.Expr) (extra : List Func := []) : Except String Unit :=
  Ownership.checkProgram { funcs := extra ++ [
    { name := "inc", params := [{ name := "x", ty := .u64, mode := .refMut }], ret := .unit,
      body := some (.unit .unit) },
    { name := "two", params := [{ name := "x", ty := .u64, mode := .refMut },
                                { name := "y", ty := .u64, mode := .ref }], ret := .unit,
      body := some (.unit .unit) },
    { name := "f", params := [{ name := "p", ty := .u64, mode := .ref }], ret := .unit,
      body := some body }] }

def errS : Except String Unit → String
  | .ok _ => "ok"
  | .error e => e

-- two range views of one root (v2 §4.2): accepted only right after their overlap check
open Core in
def subV (o : Nat) : Place :=
  .sub (.slice .u64) {} (.var (.slice .u64) "s" .refMut) (.u64 o) (.u64 2) false
open Core in
def viewsCore (check : Option (Place × Place)) (call : Expr) : Except String Unit :=
  let chk := check.toList.map fun (a, b) =>
    Stmt.expr {} (.sliceOp .unit {} .disjoint [a, b] [.u64 0, .u64 2, .u64 2, .u64 2] true)
  Ownership.checkProgram { funcs := [
    { name := "sw", params := [{ name := "a", ty := .slice .u64, mode := .refMut },
                               { name := "b", ty := .slice .u64, mode := .ref }], ret := .unit,
      body := some (.unit .unit) },
    { name := "g", params := [{ name := "s", ty := .slice .u64, mode := .refMut }],
      ret := .unit, body := some (.block .unit chk call) }] }
open Core in
def swCall : Expr := .call .unit ⟨7, 1⟩ "sw" [.refMut (subV 0), .ref (subV 2)]
#guard errS (viewsCore (some (subV 0, subV 2)) swCall) == "ok"
#guard errS (viewsCore (some (subV 2, subV 0)) swCall) == "ok"
#guard contains (errS (viewsCore none swCall)) "borrowed twice by `sw` (at least once as `&mut`) without an overlap check"
-- the check must name these two views
#guard contains (errS (viewsCore (some (subV 0, subV 4)) swCall)) "without an overlap check"
-- a check does not license the whole root
open Core in
#guard contains (errS (viewsCore (some (subV 0, subV 2))
    (.call .unit ⟨7, 1⟩ "sw" [.refMut (subV 0), .ref (.var (.slice .u64) "s" .refMut)])))
  "passes all of `s` while borrowing part of it"
-- nor does a check of two other views
open Core in
#guard contains (errS (viewsCore (some (subV 0, subV 2))
    (.call .unit ⟨7, 1⟩ "sw" [.refMut (subV 4), .ref (subV 6)])))
  "without an overlap check"

open Core in
#guard contains (errS (handCore (.block .unit [.let ⟨2, 3⟩ "v" .u64 false (.u64 1),
    .expr ⟨3, 3⟩ (.call .unit ⟨3, 3⟩ "inc" [.refMut (.var .u64 "v" .own)])] (.unit .unit))))
  "3:3: cannot pass as `&mut` to `inc` `v`: it is a `val`"
open Core in
#guard contains (errS (handCore (.block .unit [
    .assign ⟨4, 1⟩ (.var .u64 "p" .ref) (.u64 1)] (.unit .unit))))
  "4:1: cannot assign to `p`: it is a `&` (read-only) parameter"
open Core in
#guard contains (errS (handCore (.block .unit [
    .expr ⟨5, 1⟩ (.call .unit ⟨5, 1⟩ "inc" [.refMut (.const .u64 "K")])] (.unit .unit))))
  "cannot pass constant `K` as `&mut`"
open Core in
#guard contains (errS (handCore (.block .unit [.let {} "v" .u64 true (.u64 1),
    .expr ⟨6, 1⟩ (.call .unit ⟨6, 2⟩ "two" [.refMut (.var .u64 "v" .own), .ref (.var .u64 "v" .own)])]
    (.unit .unit))))
  "6:2: `v` is passed as `&mut` to `two` and also borrowed"
open Core in
#guard contains (errS (handCore (.block .unit [.let {} "v" .u64 true (.u64 1),
    .expr ⟨6, 1⟩ (.call .unit ⟨6, 2⟩ "two" [.ref (.var .u64 "v" .own), .ref (.var .u64 "v" .own)])]
    (.unit .unit))))
  "wrong borrow mode"
open Core in
#guard contains (errS (handCore (.var .u64 "p" .own))) "borrow mode mismatch for parameter `p`"
open Core in
#guard errS (handCore (.block .unit [.let {} "v" .u64 true (.var .u64 "p" .ref),
    .expr {} (.call .unit {} "two" [.refMut (.var .u64 "v" .own), .ref (.var .u64 "p" .ref)])]
    (.unit .unit))) == "ok"

-- hand-built Core: `&` argument, then a later block argument that assigns its root
open Core in
#guard contains (errS (handCore (.block .unit [.let {} "v" .u64 true (.u64 1),
    .expr {} (.call .unit ⟨7, 2⟩ "rv" [.ref (.var .u64 "v" .own),
      .val (.block .u64 [.assign {} (.var .u64 "v" .own) (.u64 9)] (.u64 0))])] (.unit .unit))
    [{ name := "rv", params := [{ name := "x", ty := .u64, mode := .ref },
                                { name := "y", ty := .u64, mode := .own }], ret := .u64,
       body := some (.var .u64 "x" .ref) }]))
  "7:2: `v` is borrowed by `rv` and modified by a later argument of the same call"
-- ... and a later `refTemp` argument whose expression calls `inc(v)`
open Core in
#guard contains (errS (handCore (.block .unit [.let {} "v" .u64 true (.u64 1),
    .expr {} (.call .unit {} "rr" [.ref (.var .u64 "v" .own),
      .refTemp (.block .u64 [.expr {} (.call .unit {} "inc" [.refMut (.var .u64 "v" .own)])]
        (.u64 0))])] (.unit .unit))
    [{ name := "rr", params := [{ name := "x", ty := .u64, mode := .ref },
                                { name := "y", ty := .u64, mode := .ref }], ret := .u64,
       body := some (.var .u64 "x" .ref) }]))
  "`v` is borrowed by `rr` and modified"

/-! ## Named arguments to functions -/

def namedFn : List SD := [
  fnE "f" [own "a" tU64, own "b" tU64] (some tU64) (sub (v "a") (v "b")),
  fnE "g" [] (some tU64) (callN "f" [("b", n 3), ("a", n 10)]),
  -- source order: `b` (traps: overflow) before `a` (divByZero)
  fnE "h" [own "z" tU64] (some tU64) (callN "f" [("b", sub (u64 0) (n 1)), ("a", dv (u64 1) (v "z"))]),
  fnE "k" [] (some tU64) (.call p0 "f" [.mk p0 none (n 10), .mk p0 (some "b") (n 4)])
]
#guard run namedFn "g" [] == "7"
#guard run namedFn "h" [U64 0] == "trap: overflow"
#guard run namedFn "k" [] == "6"
#guard hasErr (namedFn ++ [fnE "q" [] (some tU64) (call "f" [n 1])]) "missing argument(s) for `f`: `b`"
#guard hasErr (namedFn ++ [fnE "q" [] (some tU64) (call "f" [n 1, n 2, n 3])]) "too many arguments"

/-! ## Constants, array lengths -/

def consts : List SD := [
  fn "f" [own "a" (tArrN tU64 "N")] (some tU64) [ex (idx (v "a") (v "LAST"))],
  const_ "LAST" tU64 (sub (v "N") (n 1)),
  const_ "N" tU32 (n 4),
  const_ "T" (tArrN tU64 "N") (arr [n 1, n 2, n 3, shl (n 1) (n 40)]),
  const_ "R" (tArr tU8 3) (rep (band (n 0xF7) (n 0x3F)) 3),
  const_ "B" tBool (land (lt (v "N") (n 5)) (ne (idx (v "T") (n 3)) (n 0))),
  fn "g" [] (some tU64) [ex (add (idx (v "T") (n 3)) (meth (idx (v "R") (n 0)) "toU64"))]
]
#guard hasErr consts "type mismatch: expected U64, found U32"
def consts2 : List SD := consts.map fun d => match d with
  | .const c => if c.name == "LAST" then const_ "LAST" tU64 (sub (meth (v "N") "toU64") (n 1)) else d
  | d => d
#guard ok consts2
#guard run consts2 "g" [] == s!"{2^40 + 0x37}"
#guard run consts2 "f" [.array .u64 [U64 5, U64 6, U64 7, U64 8]] == "8"
#guard (match elabP consts2 with
  | .ok p => (p.consts.map (·.name)) == ["LAST", "N", "T", "R", "B"] &&
      (p.findConst? "B").map (·.value) == some (.bool true) &&
      (p.findConst? "LAST").map (·.value) == some (U64 3)
  | .error _ => false)
-- the index `a[LAST]` is a constant 3 < 4: elided
#guard idxOf consts2 "f" == [false]
#guard hasErr [const_ "X" tU8 (add (n 255) (n 1))] "cannot evaluate constant `X` at compile time: trap: overflow"
#guard hasErr [const_ "X" tU64 (v "Y"), const_ "Y" tU64 (v "X")] "defined in terms of itself"
#guard hasErr [fnE "f" [] (some tU64) (u64 1), const_ "X" tU64 (call "f" [])]
  "function calls are not allowed in constant initializers"
#guard hasErr [fn "f" [own "a" (tArrN tU64 "B")] none [], const_ "B" tBool tt]
  "array length `B` must be an integer constant"

/-! ## Recursion, duplicates, laws, externs -/

#guard hasErr [fnE "f" [own "x" tU64] (some tU64) (call "f" [v "x"])] "`f` calls itself"
#guard hasErr [fnE "f" [own "x" tU64] (some tU64) (call "g" [v "x"]),
               fnE "g" [own "x" tU64] (some tU64) (call "f" [v "x"])] "recursive cycle"
#guard hasErr [fnE "f" [own "x" tU64] none (call "g" [v "x"]),
               fnE "g" [own "x" tU64] none (call "f" [v "x"])] "cannot infer the return type"
#guard hasErr [fnE "f" [] (some tU64) (u64 1), const_ "f" tU64 (n 1)] "duplicate declaration `f`"
#guard hasErr [data_ "U64" [("x", tU8)]] "built-in type name"

def lawsP : List SD := [
  fnE "add" [own "a" tU64, own "b" tU64] (some tU64) (addW (v "a") (v "b")),
  law_ "comm" [own "x" tU64, own "y" tU64] (eq (call "add" [v "x", v "y"]) (call "add" [v "y", v "x"])),
  externFn "ext" [own "x" tU64, mutR "o" tU64] (some tU64),
  fn "useExt" [] (some tU64) [var_ "o" (u64 0), ex (call "ext" [n 1, v "o"])]
]
#guard ok lawsP
#guard (match elabP lawsP with
  | .ok p => p.laws.length == 1 && (p.laws.head?.map (·.proof)) == some (some "decide") &&
      (p.findFunc? "ext").map (fun f => f.isExtern && f.body.isNone) == some true
  | .error _ => false)
#guard hasErr [law_ "l" [own "x" tU64] (v "x")] "type mismatch: expected Bool, found U64"
#guard hasErr [law_ "l" [ref "x" tU64] tt] "must be passed by value"
#guard hasErr [law_ "l" [own "x" tU64] (blk [ret tt])] "`return` is only allowed inside a function body"

/-! ## Error positions -/

#guard errOf [fn "f" [] none [.valDecl ⟨3, 5⟩ "x" none (.intLit ⟨3, 13⟩ 7 none)]] ==
  "3:13: cannot infer the type of integer literal `7`; add a suffix (e.g. `7u64`) or a type annotation"
#guard errOf [fn "f" [] none [.varDecl p0 "a" none (u64 1),
    .assign ⟨7, 2⟩ (.var ⟨7, 2⟩ "b") none (n 1)]] == "7:2: unknown variable `b`"
#guard (errOf [fn "f" [] none [.expr p0 (.call ⟨9, 4⟩ "nope" [])]]).startsWith "9:4: unknown function"

/-! ## A Poseidon2-shaped kernel: nested loops over a `&mut` state with a const table -/

def rc : List Nat := (List.range 12).map fun i => (i * 0x9E3779B97F4A7C15) % P
def kernel : List SD := goldilocks ++ [
  const_ "W" tU64 (n 12),
  const_ "RC" (tArrN tU64 "W") (arr (rc.map n)),
  fn "sbox" [own "x" tU64] (some tU64) [
    val_ "x2" (call "mul" [v "x", v "x"]),
    val_ "x4" (call "mul" [v "x2", v "x2"]),
    val_ "x3" (call "mul" [v "x", v "x2"]),
    ex (call "mul" [v "x3", v "x4"])],
  fn "round" [mutR "s" (tArrN tU64 "W")] none [
    for_ "i" (n 0) (v "W") [setI "s" (v "i") (call "sbox" [call "add" [idx (v "s") (v "i"), idx (v "RC") (v "i")]])],
    var_ "sum" (u64 0),
    for_ "i" (n 0) (v "W") [set "sum" (call "add" [v "sum", idx (v "s") (v "i")])],
    for_ "i" (n 0) (v "W") [setI "s" (v "i") (call "add" [idx (v "s") (v "i"), v "sum"])]],
  export_ "permute" [mutR "s" (tArrN tU64 "W")] [
    for_ "r" (u32 0) (u32 3) [ex (call "round" [v "s"])]]
]
where export_ (name : String) (ps : List Syntax.Param) (body : List SS) : SD :=
  .func { pos := p0, name, params := ps, ret := none, body := .block p0 body, isExport := true }

def glAdd (a b : Nat) : Nat := (a + b) % P
def glMul (a b : Nat) : Nat := (a * b) % P
def sboxN (x : Nat) : Nat := glMul (glMul x (glMul x x)) (glMul (glMul x x) (glMul x x))
def roundN (s : List Nat) : List Nat :=
  let s := (s.zip rc).map fun (x, c) => sboxN (glAdd x c)
  let sum := s.foldl glAdd 0
  s.map (glAdd · sum)
def permuteN (s : List Nat) : List Nat := roundN (roundN (roundN s))

#guard ok kernel
#guard run kernel "permute" [.array .u64 ((List.range 12).map U64)] ==
  "() [" ++ ", ".intercalate ((permuteN (List.range 12)).map toString) ++ "]"
-- every index in the kernel loops is provably in bounds (i < W = 12)
#guard (idxOf kernel "round").all (· == false)
#guard (match elabP kernel with
  | .ok p => (p.findFunc? "permute").map (·.isExport) == some true | .error _ => false)

/-! ## From source (active once the real parser is integrated)

Against the parser stub every check below yields `"skip"` and passes trivially; with the real
lexer/parser they parse, elaborate, ownership-check and run `.clv` text. -/

def isStub (e : String) : Bool := contains e "not implemented"

def srcElab (src : String) : Except String Core.Program := do
  let ast ← Syntax.Parser.parseProgram src
  let p ← Core.Elab.elabProgram ast
  Core.Ownership.checkProgram p
  pure p

/-- `"skip"` with the parser stub, else the first error (or `"ok"`). -/
def srcErr (src : String) : String :=
  match Syntax.Parser.parseProgram src with
  | .error e => if isStub e then "skip" else "parse error: " ++ e
  | .ok _ => match srcElab src with
    | .ok _ => "ok"
    | .error e => e

def srcRun (src : String) (f : String) (args : List Value) : String :=
  match Syntax.Parser.parseProgram src with
  | .error e => if isStub e then "skip" else "parse error: " ++ e
  | .ok _ => match srcElab src with
    | .error e => "error: " ++ e
    | .ok p => match Core.Elab.Eval.runFunction p f args with
      | .ok (r, []) => r.render
      | .ok (r, outs) => r.render ++ " " ++ " ".intercalate (outs.map (·.render))
      | .error e => e

def skipOr (got expected : String) : Bool := got == "skip" || got == expected
def skipOrHas (got sub : String) : Bool := got == "skip" || contains got sub

def glSrc : String := r#"
// Goldilocks field p = 2^64 - 2^32 + 1
const P: U64 = 0xFFFF_FFFF_0000_0001
const EPSILON: U64 = 0xFFFF_FFFF
const W: U32 = 12

data Pair(val lo: U64, val hi: U64)

fun add(a: U64, b: U64): U64 {
  val s = a +% b
  var r = s
  if (s < a) { r = r +% EPSILON }
  if (r >= P) { r -%= P }
  r
}

fun sub(a: U64, b: U64): U64 = if (a >= b) { a - b } else { a -% b -% EPSILON }

fun reduce(lo: U64, hi: U64): U64 {
  val hh = hi >> 32
  val hl = hi & 0xFFFF_FFFF
  var t0 = lo -% hh
  if (lo < hh) {
    t0 -%= EPSILON
  }
  val t1 = hl *% EPSILON
  var r = t0 +% t1
  if (r < t1) { r += EPSILON }
  return if (r >= P) { r -% P } else { r }
}

export fun mul(a: U64, b: U64): U64 = reduce(a *% b, mulHi(a, b))

fun canonical(x: U64): U64 = when {
  x >= P -> x - P
  else -> x
}

fun split(x: U128): Pair = Pair(hi = (x >> 64).truncU64(), lo = x.truncU64())

fun sum(s: &Array<U64, W>): U64 {
  var acc = 0u64
  for (i in 0 until 12) {
    acc = add(acc, s[i])
  }
  acc
}

export fun permute(s: &mut Array<U64, W>) {
  val t = sum(s)
  for (i in 0u32 until W) {
    s[i] = mul(add(s[i], t), s[i])
  }
}

law add_comm(x: U64, y: U64): add(x, y) == add(y, x)
  proof by decide
"#

#guard skipOr (srcErr glSrc) "ok"
#guard samples.all fun a => samples.all fun b =>
  skipOr (srcRun glSrc "mul" [U64 a, U64 b]) s!"{(a * b) % P}"
#guard samples.all fun a => samples.all fun b =>
  skipOr (srcRun glSrc "add" [U64 a, U64 b]) s!"{(a + b) % P}"
#guard samples.all fun a => samples.all fun b =>
  skipOr (srcRun glSrc "sub" [U64 a, U64 b]) s!"{(a + P - b) % P}"
#guard skipOr (srcRun glSrc "canonical" [U64 (P + 5)]) "5"
#guard skipOr (srcRun glSrc "split" [U .w128 (2^64 * 7 + 9)]) "Pair(9, 7)"
#guard (let s := (List.range 12)
  let t := s.foldl (fun a b => (a + b) % P) 0
  skipOr (srcRun glSrc "permute" [.array .u64 (s.map U64)])
    ("() [" ++ ", ".intercalate (s.map fun x => toString ((((x + t) % P) * x) % P)) ++ "]"))

#guard skipOr (srcErr "fun f(): U64 {\n  val x = 5\n  x\n}\n")
  "2:11: cannot infer the type of integer literal `5`; add a suffix (e.g. `5u64`) or a type annotation"
#guard skipOr (srcErr "fun inc(x: &mut U64) { x += 1 }\nfun f() {\n  val a = 1u64\n  inc(a)\n}\n")
  "4:7: cannot pass `a` as `&mut` to `inc`: it is a `val` (declare it with `var` to make it mutable)"
#guard skipOrHas (srcErr "fun swap(x: &mut U64, y: &mut U64) {\n  val t = x\n  x = y\n  y = t\n}\nfun f() {\n  var a = 1u64\n  swap(a, a)\n}\n")
  "8:3: `a` is passed as `&mut` to `swap` and also passed as `&mut`"
#guard skipOrHas (srcErr "fun f(x: U64): U64 {\n  if (x > 0u64) { return 1 }\n}\n")
  "this block must produce a value of type U64"
#guard skipOr (srcErr "const C: U8 = 200 + 100\n")
  "1:1: cannot evaluate constant `C` at compile time: trap: overflow"
#guard skipOr (srcErr "fun f(a: Array<U64, 4>): U64 {\n  for (i in 0 until 4) {\n    i = 2\n  }\n  a[0]\n}\n")
  "3:5: cannot assign to `i`: it is a `for` loop variable"
#guard skipOrHas (srcErr "fun g(n: U64): U64 = g(n)\n") "`g` calls itself"
-- the error is on the cycle, at the call made by its member declared first: not on `main`,
-- which only calls into the cycle and is elaborated last, and not on `isOdd`, which is
-- elaborated first (on demand, to infer its result type)
#guard skipOr (srcErr "fun isEven(n: U32): U32 = if (n == 0) { 1u32 } else { isOdd(n - 1) }\nfun isOdd(n: U32) = if (n == 0) { 0u32 } else { isEven(n - 1) }\nfun main(n: U32): U32 = isEven(n)\n")
  "1:55: call from `isEven` to `isOdd` is part of a recursive cycle (`isEven` → `isOdd` → `isEven`); a recursive function needs a structural argument or `decreases (..)`, or must be a `partial fun` (SPEC-v3 §3.7)"
#guard hasErr [fnE "a" [own "x" tU64] (some tU64) (call "b" [v "x"]),
               fnE "b" [own "x" tU64] (some tU64) (add (call "c" [v "x"]) (call "d" [v "x"])),
               fnE "c" [own "x" tU64] (some tU64) (v "x"),
               fnE "d" [own "x" tU64] (some tU64) (call "e" [v "x"]),
               fnE "e" [own "x" tU64] (some tU64) (call "b" [v "x"])]
  "call from `b` to `d` is part of a recursive cycle (`b` → `d` → `e` → `b`)"
#guard skipOrHas (srcErr "data R(val a: U64)\nfun f(r: R): R {\n  var q = r\n  q.a = 1\n  q\n}\n")
  "4:3: cannot assign to field `a`"
#guard skipOr (srcRun "data R(val a: U64, val b: U64)\nfun f(r: R): R = r.copy(b = r.a + 1)\n" "f"
  [.record "R" [U64 4, U64 0]]) "R(4, 5)"
#guard skipOr (srcRun "fun f(x: U64): U64 {\n  var y = x\n  y <<= 2u8\n  y |= 1\n  -y +% 0u64 + 0\n}\n" "f"
  [U64 0]) "trap: overflow"

#eval s!"checker tests done"

end Clever.Tests.Checker
