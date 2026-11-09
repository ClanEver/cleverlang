import Clever.Backend.LeanModel

/-!
# Tests for `Clever.Backend.LeanModel`

Not part of the main pipeline (imported by nothing). Run from the repo root:

```
lake env lean Clever/Tests/LeanModel.lean        # emits tests/leanmodel/*.lean, runs #guards
tests/leanmodel/check.sh                          # the above + checks every emitted model
```

Programs are hand-built Core (the frontend is developed in parallel). Each emitted model gets
`#guard` lines (built with `emitGuardCall`) whose expected strings are the `clever run` outputs
computed by hand from the interpreter semantics, plus laws proven with `decide`, `bv_decide`,
`simp` and `omega`.
-/

namespace Clever.Tests.LeanModel

open Clever.Core
open Clever.Backend.LeanModel

/-! ## Core construction helpers -/

def u8 := Ty.u8
def u32 := Ty.u32
def u64 := Ty.u64
def u128 := Ty.u128
def arr (t : Ty) (n : Nat) : Ty := .array t n

def var (n : String) (t : Ty := u64) (m : BorrowMode := .own) : Expr := .var t n m
def lit (n : Nat) (t : Ty := u64) : Expr := .lit t n
def bin (op : BinOp) (l r : Expr) : Expr :=
  .binary (if op.isComparison then .bool else l.ty) {} op l r
def andE (l r : Expr) : Expr := .binary .bool {} .and l r
def call (t : Ty) (f : String) (args : List CallArg) : Expr := .call t {} f args
def idx (a : Expr) (i : Expr) (checked : Bool := true) : Expr :=
  match a.ty with
  | .array e _ => .index e {} a i checked
  | _ => .index .unit {} a i checked
def pvar (n : String) (t : Ty) (m : BorrowMode := .own) : Place := .var t n m
def pidx (p : Place) (i : Expr) (checked : Bool := true) : Place :=
  match p.ty with
  | .array e _ => .index e {} p i checked
  | _ => .index .unit {} p i checked
def letS (n : String) (t : Ty) (init : Expr) (mutable := false) : Stmt := .let {} n t mutable init
def assign (p : Place) (v : Expr) : Stmt := .assign {} p v
def forS (v : String) (w : Width) (lo hi : Expr) (body : List Stmt) : Stmt :=
  .forRange {} v w lo hi body
def ret (e : Expr) : Stmt := .ret {} e
def exprS (e : Expr) : Stmt := .expr {} e
def block (t : Ty) (ss : List Stmt) (r : Expr) : Expr := .block t ss r
def ite (t : Ty) (c a b : Expr) : Expr := .ite t c a b
def param (n : String) (t : Ty) (m : BorrowMode := .own) : Param := { name := n, ty := t, mode := m }
def func (n : String) (ps : List Param) (r : Ty) (body : Expr) (export_ := false) : Func :=
  { name := n, params := ps, ret := r, body := some body, isExport := export_ }
def law (n : String) (ps : List Param) (claim : Expr) (proof : Option String) : Law :=
  { name := n, params := ps, claim, proof }
def cast (t : Ty) (k : CastKind) (e : Expr) : Expr := .cast t k e
def uintV (w : Width) (n : Nat) : Value := .uint w n
def arrV (t : Ty) (xs : List Nat) : Value :=
  .array t (xs.map fun n => match t with | .uint w => .uint w n | _ => .unit)

def maxU64 : Nat := 2 ^ 64 - 1

/-! ## Program 1: Goldilocks-style scalar code, checked arithmetic, laws -/

def P : Nat := 2 ^ 64 - 2 ^ 32 + 1

/-- `fun canonical(x: U64): U64 = if (x >= P) x -% P else x` -/
def gCanonical : Func :=
  func "canonical" [param "x" u64] u64
    (ite u64 (bin .uge (var "x") (.const u64 "P")) (bin .subWrap (var "x") (.const u64 "P")) (var "x"))

/-- `fun addMod(a: U64, b: U64): U64` — Goldilocks addition, all wrapping, with an
`unreachable` tail exercising early returns. -/
def gAddMod : Func :=
  func "addMod" [param "a" u64, param "b" u64] u64
    (block u64 [
      letS "s" u64 (bin .addWrap (var "a") (var "b")),
      -- overflow: s < a  ⇒ s + (2^32 - 1) (wraps to the right value)
      exprS (ite .unit (bin .ult (var "s") (var "a"))
        (block .unit [ret (call u64 "canonical" [.val (bin .addWrap (var "s") (lit 0xFFFFFFFF))])] (.unit .unit))
        (block .unit [] (.unit .unit))),
      ret (call u64 "canonical" [.val (var "s")])
    ] (.unreachable u64))

/-- `fun mulParts(a: U64, b: U64): U64 = mulHi(a, b) ^ (a *% b)` -/
def gMulParts : Func :=
  func "mulParts" [param "a" u64, param "b" u64] u64
    (bin .bxor (.intrinsic u64 .mulHi [var "a", var "b"]) (bin .mulWrap (var "a") (var "b")))

/-- `fun addChk(a: U64, b: U64): U64 = a + b` (checked) -/
def gAddChk : Func :=
  func "addChk" [param "a" u64, param "b" u64] u64 (bin .addChecked (var "a") (var "b"))

/-- `fun subChk(a: U32, b: U32): U32 = a - b` -/
def gSubChk : Func :=
  func "subChk" [param "a" u32, param "b" u32] u32 (bin .subChecked (var "a" u32) (var "b" u32))

/-- `fun mulChk(a: U8, b: U8): U8 = a * b` -/
def gMulChk : Func :=
  func "mulChk" [param "a" u8, param "b" u8] u8 (bin .mulChecked (var "a" u8) (var "b" u8))

/-- `fun div(a: U64, b: U64): U64 = a / b` -/
def gDiv : Func := func "div" [param "a" u64, param "b" u64] u64 (bin .udivChecked (var "a") (var "b"))

/-- `fun rem(a: U64, b: U64): U64 = a % b` -/
def gRem : Func := func "rem" [param "a" u64, param "b" u64] u64 (bin .uremChecked (var "a") (var "b"))

/-- `fun shl(a: U32, b: U32): U32 = a << b` -/
def gShl : Func := func "shl" [param "a" u32, param "b" u32] u32 (bin .shlChecked (var "a" u32) (var "b" u32))

/-- `fun safeDiv(a: U64, b: U64): Bool = b != 0 && a / b > 1` (short-circuit: no trap). -/
def gSafeDiv : Func :=
  func "safeDiv" [param "a" u64, param "b" u64] .bool
    (andE (bin .ne (var "b") (lit 0)) (bin .ugt (bin .udivChecked (var "a") (var "b")) (lit 1)))

/-- `fun neg(x: U64): U64 = -x` ⇒ `0 - x` (checked). -/
def gNeg : Func := func "neg" [param "x" u64] u64 (bin .subChecked (lit 0) (var "x"))

/-- `fun rot(x: U32, k: U32): U32 = rotl(x, k) ^ rotr(x, k)` -/
def gRot : Func :=
  func "rot" [param "x" u32, param "k" u32] u32
    (bin .bxor (.intrinsic u32 .rotl [var "x" u32, var "k" u32]) (.intrinsic u32 .rotr [var "x" u32, var "k" u32]))

/-- `fun sel(c: Bool, x: U16): U16 = when { c -> x  else -> c.toU16() +% ~x }` -/
def gSel : Func :=
  func "sel" [param "c" .bool, param "x" Ty.u16] Ty.u16
    (ite Ty.u16 (var "c" .bool) (var "x" Ty.u16)
      (bin .addWrap (cast Ty.u16 .boolToUInt (var "c" .bool)) (.unary Ty.u16 .bnot (var "x" Ty.u16))))

def goldProg : Program := {
  consts := [{ name := "P", ty := u64, init := lit P, value := .uint .w64 P }]
  funcs := [gAddMod, gCanonical, gMulParts, gAddChk, gSubChk, gMulChk, gDiv, gRem, gShl,
            gSafeDiv, gNeg, gRot, gSel]
  laws := [
    law "canonical_lt" [param "x" u64]
      (bin .ult (call u64 "canonical" [.val (var "x")]) (.const u64 "P"))
      (some "simp [canonical, P]\n    bv_decide"),
    law "addMod_comm" [param "a" u64, param "b" u64]
      (bin .eq (call u64 "addMod" [.val (var "a"), .val (var "b")])
               (call u64 "addMod" [.val (var "b"), .val (var "a")]))
      (some "simp [addMod, canonical, P]\n  bv_decide"),
    law "addMod_example" []
      (bin .eq (call u64 "addMod" [.val (lit (P - 1)), .val (lit 5)]) (lit 4))
      (some "decide"),
    -- the claim traps for some inputs (checked add) — stated over Except
    law "addChk_ge" [param "a" u32, param "b" u32]
      (bin .uge (call u64 "addChk" [.val (cast u64 .zext (var "a" u32)), .val (cast u64 .zext (var "b" u32))])
                (cast u64 .zext (var "a" u32)))
      (some "simp [addChk]\n  split <;> simp <;> bv_decide"),
    law "zext_lt" [param "x" u32]
      (bin .ult (cast u64 .zext (var "x" u32)) (lit 4294967296))
      (some "simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64]\n  have := x.toNat_lt\n  simp only [UInt64.reduceToNat]\n  omega"),
    law "safeDiv_zero" [param "a" u64]
      (bin .eq (call .bool "safeDiv" [.val (var "a"), .val (lit 0)]) (.boolLit .bool false))
      (some "simp [safeDiv]"),
    law "rot_zero" [param "x" u32]
      (bin .eq (call u32 "rot" [.val (var "x" u32), .val (lit 0 u32)]) (lit 0 u32))
      (some "simp only [rot, U32.rotl, U32.rotr]\n  bv_decide"),
    law "mulParts_one" [param "a" u64]
      (bin .eq (call u64 "mulParts" [.val (var "a"), .val (lit 1)]) (var "a"))
      (some "simp only [mulParts, U64.mulHi]\n  bv_decide"),
    law "unproved_assoc" [param "a" u64, param "b" u64, param "c" u64]
      (bin .eq (call u64 "addMod" [.val (call u64 "addMod" [.val (var "a"), .val (var "b")]), .val (var "c")])
               (call u64 "addMod" [.val (var "a"), .val (call u64 "addMod" [.val (var "b"), .val (var "c")])]))
      none
  ]
}

/-- (function, arguments, expected `clever run` output) -/
def goldCalls : List (String × List Value × String) := [
  ("canonical", [uintV .w64 P], "0"),
  ("canonical", [uintV .w64 5], "5"),
  ("addMod", [uintV .w64 (P - 1), uintV .w64 5], "4"),
  ("addMod", [uintV .w64 (P - 1), uintV .w64 (P - 1)], toString (P - 2)),
  ("addMod", [uintV .w64 3, uintV .w64 4], "7"),
  ("mulParts", [uintV .w64 maxU64, uintV .w64 maxU64],
     toString (((maxU64 * maxU64) / 2 ^ 64) ^^^ ((maxU64 * maxU64) % 2 ^ 64))),
  ("addChk", [uintV .w64 maxU64, uintV .w64 1], "trap: overflow"),
  ("addChk", [uintV .w64 (maxU64 - 1), uintV .w64 1], toString maxU64),
  ("subChk", [uintV .w32 1, uintV .w32 2], "trap: overflow"),
  ("subChk", [uintV .w32 2, uintV .w32 2], "0"),
  ("mulChk", [uintV .w8 16, uintV .w8 16], "trap: overflow"),
  ("mulChk", [uintV .w8 15, uintV .w8 17], "255"),
  ("div", [uintV .w64 7, uintV .w64 0], "trap: division by zero"),
  ("div", [uintV .w64 7, uintV .w64 2], "3"),
  ("rem", [uintV .w64 7, uintV .w64 0], "trap: division by zero"),
  ("rem", [uintV .w64 7, uintV .w64 4], "3"),
  ("shl", [uintV .w32 1, uintV .w32 32], "trap: shift amount out of range"),
  ("shl", [uintV .w32 1, uintV .w32 31], "2147483648"),
  ("safeDiv", [uintV .w64 7, uintV .w64 0], "false"),
  ("safeDiv", [uintV .w64 7, uintV .w64 2], "true"),
  ("neg", [uintV .w64 0], "0"),
  ("neg", [uintV .w64 1], "trap: overflow"),
  -- rotl(0x80000001, 33) = rotl by 1 = 0x00000003; rotr by 1 = 0xC0000000
  ("rot", [uintV .w32 0x80000001, uintV .w32 33], toString (0x00000003 ^^^ 0xC0000000)),
  ("rot", [uintV .w32 0x12345678, uintV .w32 0], "0"),
  ("sel", [.bool true, uintV .w16 9], "9"),
  ("sel", [.bool false, uintV .w16 9], toString (65535 - 9))
]

/-! ## Emission and checks -/

def models : List (String × Program × List (String × List Value × String)) :=
  [("Gold", goldProg, goldCalls)]

/-- The emitted model followed by the `#guard`s for its calls and its law checks. -/
def modelWithTests (name : String) (p : Program) (calls : List (String × List Value × String)) :
    Except String String := do
  let src ← emitLeanModel p name
  let guards ← calls.mapM fun (fn, args, exp) => emitGuardCall p name fn args exp
  let evals ← (calls.take 2).mapM fun (fn, args, _) => emitEvalCall p name fn args
  return src ++ "\n-- Tests appended by Clever/Tests/LeanModel.lean\n" ++
    "\n".intercalate (guards ++ evals) ++ "\n"

def isOk : Except String α → Bool
  | .ok _ => true
  | .error _ => false

def contains (s pat : String) : Bool := (s.splitOn pat).length > 1

-- every model emits
#guard models.all fun (n, p, _) => isOk (emitLeanModel p n)

-- trap analysis: pure functions are plain Lean functions, trapping ones use Except
#guard match emitLeanModel goldProg "Gold" with
  | .ok s => contains s "def canonical (x : UInt64) : UInt64 :=" &&
             contains s "def addChk (a : UInt64) (b : UInt64) : Except Trap UInt64 :=" &&
             contains s "def safeDiv (a : UInt64) (b : UInt64) : Except Trap Bool :=" &&
             contains s "theorem canonical_lt (x : UInt64) : (decide ((canonical x) < P)) = true := by" &&
             contains s "theorem unproved_assoc" && contains s "  sorry" &&
             contains s "def unprovedLaws : List String := [\"unproved_assoc\"]"
  | .error _ => false

-- recursion is rejected
#guard !isOk (emitLeanModel { funcs := [func "f" [param "x" u64] u64 (call u64 "f" [.val (var "x")])] } "M")
#guard !isOk (emitLeanModel { funcs := [func "f" [] u64 (call u64 "g" [])] } "M")

-- proof text re-indentation
#guard proofLines "simp [f]\n      bv_decide\n        <;> omega\n" == ["simp [f]", "bv_decide", "  <;> omega"]
#guard proofLines "  decide  " == ["decide"]
#guard proofLines "" == ["sorry"]

-- identifiers
#guard quoteIdent "x'1" == "x'1"
#guard quoteIdent "end" == "«end»"
#guard quoteIdent "a b" == "«a b»"

-- proof status
#guard unprovedLaws goldProg == ["unproved_assoc"]
#guard unprovedLaws { laws := [law "blank" [] Expr.tt (some "  \n ")] } == ["blank"]
#guard contains (proofStatus goldProg "Gold") "| `unproved_assoc` | **sorry** |"

-- call helpers
#guard (emitGuardCall goldProg "Gold" "addChk" [uintV .w64 1, uintV .w64 2] "3").toOption ==
  some "open Gold in\n#guard (Gold.addChk.run (1 : UInt64) (2 : UInt64)) == \"3\""

/-- Write `tests/leanmodel/<Name>.lean` for every model (run from the repo root). -/
def writeModels : IO Unit := do
  for (name, p, calls) in models do
    match modelWithTests name p calls with
    | .ok s => IO.FS.writeFile s!"tests/leanmodel/{name}.lean" s
    | .error e => throw (IO.userError s!"{name}: {e}")
    let st := proofStatus p name
    IO.FS.writeFile s!"tests/leanmodel/{name}.PROOF_STATUS.md" st

#eval writeModels

end Clever.Tests.LeanModel
