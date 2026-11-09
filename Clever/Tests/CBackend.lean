import Clever.Backend.C

/-!
# Tests for the C backend (`Clever.Backend.C`)

Not part of the main pipeline (nothing imports this file). Run from the repo root:

```
lake build && lake env lean Clever/Tests/CBackend.lean      # #guard checks
```

Elaborating this file checks the printer's output and error handling with `#guard`.
-/

namespace Clever.Tests.CBackend

open Clever.Flow
open Clever.Backend.C

def mkLocal (id : Nat) (name : String) (ty : VTy) (mutable : Bool := false) : Local :=
  { id, name, ty, mutable }

def u64 : VTy := .bv .w64
def u32 : VTy := .bv .w32
def u128 : VTy := .bv .w128
def bool_ : VTy := .bv .w1
def lc (id : Nat) : Operand := .local id
def i64 (n : Nat) : Operand := .imm .w64 n
def i32 (n : Nat) : Operand := .imm .w32 n

def fn (name : String) (params : List Nat) (results : List VTy) (locals : List Local)
    (body : List Inst) (export_ : Bool := true) (sret := false) : Func :=
  { name, params, results, locals, body, export_ := if export_ then some name else none, sret }

/-! ## `#guard` checks -/

def isOk (m : Module) : Bool := match emitC m with | .ok _ => true | .error _ => false

def errOf (m : Module) : String := match emitC m with | .ok _ => "" | .error e => e

def outOf (m : Module) : String := match emitC m with | .ok s => s | .error e => "ERROR " ++ e

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

def one (f : Func) : Module := { funcs := [f], target := some .c }

-- error handling
def badLocal : Func := fn "f" [0] [u64] [mkLocal 0 "a" u64] [.ret [lc 7]]
#guard contains (errOf (one badLocal)) "unknown local 7"

def badWidth : Func := fn "f" [0] [u64] [mkLocal 0 "a" u64, mkLocal 1 "r" u64]
  [.bin 1 .add .w64 (lc 0) (i32 1), .ret [lc 1]]
#guard contains (errOf (one badWidth)) "right operand has type i32, expected i64"

def badImm : Func := fn "f" [] [.bv .w8] [] [.ret [.imm .w8 256]]
#guard contains (errOf (one badImm)) "immediate 256 does not fit"

def badRet : Func := fn "f" [] [u64] [] [.ret []]
#guard contains (errOf (one badRet)) "ret with 0 values"

end Clever.Tests.CBackend
