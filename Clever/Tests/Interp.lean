import Clever.Flow.Interp

/-!
# Tests for `Clever.Flow.Interp`

Not part of the main pipeline. Run from the repository root with

```
lake env lean Clever/Tests/Interp.lean
```

(each `#eval` throws on a failed expectation, so the command fails). Covers:
* the fast `UInt64` op paths against the `Nat` specification `binNat`/`notNat` (all ops, all
  widths, edge and pseudo-random operands);
* the static checks of hand-built Flow modules (typing rules, labels, single-definition temps).
-/

namespace Clever.Tests.Interp

open Clever.Flow Clever.Flow.Interp

/-! ## Harness -/

def strContains (s sub : String) : Bool := (s.splitOn sub).length > 1

def expect (name got want : String) : IO Unit := do
  unless got == want do
    throw (IO.userError s!"FAIL {name}:\n  got:  {got}\n  want: {want}")

def expectHas (name got sub : String) : IO Unit := do
  unless strContains got sub do
    throw (IO.userError s!"FAIL {name}:\n  got:  {got}\n  want substring: {sub}")

def lc (id : Nat) (ty : VTy) (mutable := false) : Local :=
  { id, name := s!"v{id}", ty, mutable }

def o (id : Nat) : Operand := .local id
def k64 (n : Nat) : Operand := .imm .w64 n
def k32 (n : Nat) : Operand := .imm .w32 n

def mkFn (name : String) (params : List LocalId) (results : List VTy) (locals : List Local)
    (body : List Inst) (sret := false) : Func :=
  { name, params, results, locals, body, sret }

/-! ## Ops agree with the specification -/

def edgeValues (w : W) : List Nat :=
  let m := w.modulus
  let lcg := (List.range 12).foldl (fun (acc : List Nat × Nat) _ =>
    let x := (acc.2 * 6364136223846793005 + 1442695040888963407) % 2 ^ 128
    (acc.1 ++ [x % m], x)) ([], 12345)
  ([0, 1, 2, 3, 7, m - 1, m - 2, m / 2, m / 2 - 1, m / 2 + 1, w.bits, w.bits - 1, w.bits + 1,
    0x5555555555555555555555555555555 % m, 0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA % m] ++ lcg.1).map
    (· % m)

def allOps : List BinOp :=
  [.add, .sub, .mul, .mulhiU, .udiv, .urem, .and, .or, .xor, .shl, .lshr, .rotl, .rotr,
   .eq, .ne, .ult, .ule, .ugt, .uge]

def allWidths : List W := [.w1, .w8, .w16, .w32, .w64, .w128]

/-- Mismatches between the machine ops and the spec, as readable strings. -/
def opMismatches : List String := Id.run do
  let mut bad := []
  for w in allWidths do
    let vs := edgeValues w
    for op in allOps do
      if op.validAt w then
        for a in vs do
          for b in vs do
            let ra := RV.ofNat a
            let rb := RV.ofNat b
            let got := match ra, rb with
              | .v alo ahi, .v blo bhi => (binRV op w alo ahi blo bhi).toNat
              | _, _ => 0
            let want := binNat op w a b
            if got != want && bad.length < 10 then
              bad := bad ++ [s!"{op.mnemonic} {w} {a} {b}: got {got} want {want}"]
    for a in vs do
      match RV.ofNat a with
      | .v lo hi =>
        if (notRV w lo hi).toNat != notNat w a then bad := bad ++ [s!"not {w} {a}"]
        for t in allWidths do
          if t.bits ≤ w.bits && (truncRV t lo hi).toNat != a % t.modulus then
            bad := bad ++ [s!"trunc {w}->{t} {a}"]
      | .undef => pure ()
  bad

#eval show IO Unit from do
  expect "ops agree with binNat/notNat" (toString opMismatches) "[]"
  -- a few spot checks of the spec itself (SMT-LIB conventions)
  expect "udiv by zero" (toString (binNat .udiv .w8 7 0)) "255"
  expect "urem by zero" (toString (binNat .urem .w8 7 0)) "7"
  expect "shl too far" (toString (binNat .shl .w32 1 32)) "0"
  expect "rotl" (toString (binNat .rotl .w8 0x81 1)) "3"
  expect "rotr mod w" (toString (binNat .rotr .w8 0x81 9)) "192"
  expect "mulhi64" (toString (binNat .mulhiU .w64 (2^64-1) (2^64-1))) (toString (2^64 - 2))
  IO.println "ops: ok"

/-! ## Static checks -/

def illFormed (f : Func) : String :=
  match compileModule {} { funcs := [f] } .empty with
  | .ok _ => "ok"
  | .error e => e

#eval show IO Unit from do
  expectHas "width mismatch" (illFormed (mkFn "f" [0] [] [lc 0 .i32, lc 1 .i64]
    [.bin 1 .add .w64 (o 0) (k64 1)])) "ill-formed"
  expectHas "temp written twice" (illFormed (mkFn "f" [] [] [lc 0 .i64]
    [.mov 0 (k64 1), .mov 0 (k64 2)])) "written 2 times"
  expectHas "unknown label" (illFormed (mkFn "f" [] [] [] [.block "a" [.br "b"]]))
    "not an enclosing label"
  expectHas "duplicate label" (illFormed (mkFn "f" [] [] [] [.block "a" [], .block "a" []]))
    "duplicate label"
  expectHas "mulhiU w128" (illFormed (mkFn "f" [] [] [lc 0 (.bv .w128)]
    [.bin 0 .mulhiU .w128 (.imm .w128 1) (.imm .w128 1)])) "not valid at i128"
  expectHas "immediate range" (illFormed (mkFn "f" [] [] [lc 0 .i32]
    [.mov 0 (k32 (2^32))])) "does not fit"
  expectHas "ret arity" (illFormed (mkFn "f" [] [.i64] [] [.ret []])) "ret of 0 values"
  expectHas "unknown local" (illFormed (mkFn "f" [] [] [] [.mov 3 (k64 0)])) "unknown local 3"
  IO.println "static checks: ok"

end Clever.Tests.Interp
