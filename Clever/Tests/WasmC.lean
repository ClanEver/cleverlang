import Clever.Driver

/-!
# Tests for the LLVM wasm route (`clever wasm`, the default route)

Not part of the main build. Run from the repository root:
```
lake build && lake env lean Clever/Tests/WasmC.lean
```
`#guard`s on `Legalize.legalizeWasmC` and on the `wasm32` dialect of the C printer
(`Backend.C.emitCWith .wasm32`): no 128-bit C type or `__int128` arithmetic, `mulhiU 64` through
the `clv_mulhi64` helper, wasm export / import names as attributes, and the same export-name
rules as the direct backend. Running the linked modules is the job of the differential suite
(`tests/run.sh --targets wasm`).
-/

open Clever Clever.Flow

namespace WasmCTest

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

def cOf (src : String) (optimize : Bool := true) : String :=
  match Driver.compileWasmC src optimize with
  | .ok s => s
  | .error e => "ERROR " ++ e

def flowOf (src : String) (k : Module → Except String Module) : Except String Module := do
  let core ← Driver.frontend src
  k (← Flow.Lower.lowerProgram core false)

partial def countMulhi64 (is : List Inst) : Nat :=
  is.foldl (fun n i => n + match i with
    | .bin _ .mulhiU .w64 _ _ => 1
    | .block _ b | .loop _ b => countMulhi64 b
    | .ite _ t e => countMulhi64 t + countMulhi64 e
    | _ => 0) 0

def mulhiCount (m : Except String Module) : Nat :=
  match m with
  | .ok m => m.funcs.foldl (fun n f => n + countMulhi64 f.body) 0
  | .error _ => 1000

def wide : String := "
export fun hi(a: U64, b: U64): U64 = mulHi(a, b)
export fun wide(a: U64, b: U64): U128 = mulWide(a, b)
export fun sq(a: U128): U128 = a *% a
export fun quot(a: U128, b: U128): U128 = if (b == 0u128) { 0u128 } else { a / b }
pure extern fun host(x: U64): U64
export fun callHost(x: U64): U64 = host(x) +% 1
"

-- Legalize: the LLVM route keeps `mulhiU 64` (once per mulHi / mulWide / 128-bit multiply);
-- the direct wasm route expands every one of them.
#guard mulhiCount (flowOf wide Legalize.legalizeWasmC) == 3
#guard mulhiCount (flowOf wide (Legalize.legalize .wasm)) == 0
#guard match flowOf wide Legalize.legalizeWasmC with
  | .ok m => m.target == some .wasm
  | .error _ => false

-- the printed C: no 128-bit type, the mulhi helper, wasm names as attributes, multi-value
-- results as structs
#guard !contains (cOf wide) "__int128"
#guard !contains (cOf wide) "clv_u128"
#guard contains (cOf wide) "clv_mulhi64(v0_a, v1_b)"
#guard contains (cOf wide) "__attribute__((export_name(\"hi\"))) uint64_t clv_f0_hi(uint64_t v0_a, uint64_t v1_b);"
#guard contains (cOf wide) "__attribute__((export_name(\"wide\"))) struct clv_ret_u64_u64 clv_f1_wide("
#guard contains (cOf wide) "__attribute__((import_module(\"env\"), import_name(\"host\"))) extern uint64_t clv_i0_host(uint64_t a0);"
#guard contains (cOf wide) "clv_i0_host("
#guard contains (cOf wide) "void *memcpy(void *d, const void *s, size_t n)"
#guard contains (cOf wide) "struct clv_multi3 __multi3(uint64_t alo, uint64_t ahi, uint64_t blo, uint64_t bhi)"
#guard contains (cOf wide (optimize := false)) "clv_mulhi64("
#guard !contains (cOf wide (optimize := false)) "__int128"

-- export names follow the wasm rules, not C's: a C keyword is a fine export name, the names
-- the linker exports itself are not
#guard !contains (cOf "export fun int(a: U32): U32 = a") "ERROR"
#guard contains (cOf "export fun int(a: U32): U32 = a") "export_name(\"int\")"
#guard contains (cOf "export fun memory(a: U32): U32 = a") "duplicate export `memory`"

-- the dialect checks the target
def tiny : Module := {
  funcs := [{ name := "f", params := [0], results := [.bv .w64],
              locals := [{ id := 0, name := "a", ty := .bv .w64 }], body := [.ret [.local 0]],
              export_ := some "f" }] }

def errOf (d : Backend.C.Dialect) (m : Module) : String :=
  match Backend.C.emitCWith d m with | .ok _ => "" | .error e => e

#guard contains (errOf .wasm32 { tiny with target := some .c }) "not legalized for target wasm"
#guard contains (errOf .wasm32 { tiny with target := none }) "not legalized for target wasm"
#guard errOf .wasm32 { tiny with target := some .wasm } == ""
#guard contains (errOf .native { tiny with target := some .wasm }) "not legalized for target c"
#guard contains (errOf .wasm32 { tiny with
    target := some .wasm, funcs := tiny.funcs.map ({ · with export_ := some "a\"b" }) })
  "not printable"

-- the native dialect is `emitC`
#guard (Backend.C.emitCWith .native { tiny with target := some .c }).toOption ==
  (Backend.C.emitC { tiny with target := some .c }).toOption

end WasmCTest
