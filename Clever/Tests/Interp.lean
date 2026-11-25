import Clever.Flow.Interp
import Lean.Data.Json

/-!
# Tests for `Clever.Flow.Interp`

Not part of the main pipeline. Run from the repository root with

```
lake env lean Clever/Tests/Interp.lean
```

(each `#eval` throws on a failed expectation, so the command fails). Covers:
* the fast `UInt64` op paths against the `Nat` specification `binNat`/`notNat` (all ops, all
  widths, edge and pseudo-random operands);
* hand-built Flow modules: checked arithmetic and traps, loops/blocks/branches, memory (alloca
  zero-fill, little-endian loads/stores, memmove, memset, 128-bit accesses, freed frames,
  alignment), calls with sret and multiple results, data segments (read-only), externs
  (default error and a host handler), fuel, relaxed (legalized) forms, static checks;
* `runFunction` marshalling (scalars, `&`, `&mut` arrays, records, sret, Bool/U128 through
  wasm-style legalized signatures);
* Poseidon2 (width 12, Goldilocks) written in Flow, bit-exact against
  `tests/vectors/poseidon2_perm_vectors.txt` (`perm 1`, `perm 2`; `benchPoseidon` runs `perm 1000`
  compiled: call it from an executable `main`; measured ~0.33 s for 1000 permutations, ~70M
  Flow steps/s on an M-series Mac).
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
def at_ (base : Nat) (offset := 0) : Addr := { base := o base, offset }

def mkFn (name : String) (params : List LocalId) (results : List VTy) (locals : List Local)
    (body : List Inst) (sret := false) : Func :=
  { name, params, results, locals, body, sret }

def showCall (m : Module) (fn : String) (args : List Val) (mem := ByteArray.empty)
    (fuel := 1000000) : String :=
  match callFunc m fn args mem fuel with
  | .ok (out, _) => toString out
  | .error e => s!"error: {e}"

def bv64 (n : Nat) : Val := .bv .w64 n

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
      | _ => pure ()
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

/-! ## Basic functions -/

/-- `addc(a, b)`: checked 64-bit add. -/
def fAddc : Func :=
  mkFn "addc" [0, 1] [.i64] [lc 0 .i64, lc 1 .i64, lc 2 .i64, lc 3 .i1]
    [.bin 2 .add .w64 (o 0) (o 1), .bin 3 .ult .w64 (o 2) (o 0),
     .ite (o 3) [.trap .overflow 0] [], .ret [o 2]]

/-- `sum(n) = 0 + 1 + … + (n-1)` with a block/loop/brIf. -/
def fSum : Func :=
  mkFn "sum" [0] [.i64]
    [lc 0 .i64, lc 1 .i64 true, lc 2 .i64 true, lc 3 .i1, lc 4 .i64, lc 5 .i64]
    [.mov 1 (k64 0), .mov 2 (k64 0),
     .block "exit" [.loop "top" [
        .bin 3 .uge .w64 (o 1) (o 0), .brIf (o 3) "exit",
        .bin 4 .add .w64 (o 2) (o 1), .mov 2 (o 4),
        .bin 5 .add .w64 (o 1) (k64 1), .mov 1 (o 5), .br "top"]],
     .ret [o 2]]

/-- Memory: LE layout, memmove overlap, memset, 128-bit load; three results. -/
def fMem : Func :=
  mkFn "memt" [] [.bv .w8, .i64, .bv .w128]
    [lc 0 .ptr, lc 1 (.bv .w8), lc 2 .i64, lc 3 (.bv .w128)]
    [.alloca 0 64 16,
     .store .w64 (at_ 0) (k64 0x0807060504030201),
     .load 1 .w8 (at_ 0 1),
     .store .w16 (at_ 0 8) (.imm .w16 0xBEEF),
     .memcpy (at_ 0 2) (at_ 0 0) 8,
     .load 2 .w64 (at_ 0 0),
     .memset (at_ 0 16) 0xAB 16,
     .load 3 .w128 (at_ 0 16),
     .ret [o 1, o 2, o 3]]

/-- Writes garbage into its frame. -/
def fDirty : Func :=
  mkFn "dirty" [] [] [lc 0 .ptr]
    [.alloca 0 32 16, .memset (at_ 0) 0xFF 32]

/-- `alloca` after a call that dirtied the same stack bytes must be zero-filled. -/
def fZero : Func :=
  mkFn "zf" [] [.i64, .i64] [lc 0 .ptr, lc 1 .i64, lc 2 .i64]
    [.call .direct [] "dirty" [], .alloca 0 32 16, .load 1 .w64 (at_ 0 0),
     .load 2 .w64 (at_ 0 24), .ret [o 1, o 2]]

/-- Returns a pointer into its own (freed) frame. -/
def fLeak : Func :=
  mkFn "leak" [] [.ptr] [lc 0 .ptr] [.alloca 0 16 16, .ret [o 0]]

def fUseLeak : Func :=
  mkFn "useleak" [] [.i64] [lc 0 .ptr, lc 1 .i64]
    [.call .direct [0] "leak" [], .load 1 .w64 (at_ 0), .ret [o 1]]

/-- sret callee: writes `(x, x+1)` to `dst`. -/
def fMk : Func :=
  mkFn "mk" [0, 1] [] [lc 0 .ptr, lc 1 .i64, lc 2 .i64]
    [.store .w64 (at_ 0 0) (o 1), .bin 2 .add .w64 (o 1) (k64 1),
     .store .w64 (at_ 0 8) (o 2), .ret []] (sret := true)

/-- Multiple results. -/
def fPair : Func :=
  mkFn "pair" [0] [.i64, .i64] [lc 0 .i64, lc 1 .i64]
    [.bin 1 .mul .w64 (o 0) (k64 2), .ret [o 1, o 0]]

def fUseMk : Func :=
  mkFn "usemk" [0] [.i64, .i64, .i64]
    [lc 0 .i64, lc 1 .ptr, lc 2 .i64, lc 3 .i64, lc 4 .i64, lc 5 .i64]
    [.alloca 1 16 8, .call .direct [] "mk" [o 1, o 0],
     .load 2 .w64 (at_ 1 0), .load 3 .w64 (at_ 1 8),
     .call .direct [4, 5] "pair" [o 3], .ret [o 2, o 4, o 5]]

def leBytes (n bytes : Nat) : List UInt8 :=
  (List.range bytes).map fun i => ((n >>> (8 * i)) % 256).toUInt8

def segK : DataSeg := { name := "K", bytes := (leBytes 10 8 ++ leBytes 20 8 ++ leBytes 30 8).toArray, align := 8 }

def fKget : Func :=
  mkFn "kget" [0] [.i64] [lc 0 .i64, lc 1 .ptr, lc 2 .i64]
    [.dataAddr 1 "K", .load 2 .w64 { base := o 1, index := some (o 0), scale := 8 }, .ret [o 2]]

def fKset : Func :=
  mkFn "kset" [] [] [lc 0 .ptr] [.dataAddr 0 "K", .store .w64 (at_ 0 8) (k64 1)]

def impExt : Import := { name := "ext", params := [.i64], results := [.i64] }

def fCallExt : Func :=
  mkFn "callext" [0] [.i64] [lc 0 .i64, lc 1 .i64, lc 2 .i64]
    [.call .extern [1] "ext" [o 0], .bin 2 .add .w64 (o 1) (k64 1), .ret [o 2]]

def fForever : Func :=
  mkFn "forever" [] [] [] [.loop "l" [.br "l"]]

/-- Relaxed (wasm-legalized) forms: `bv 32` comparison results and conditions, narrow loads
and stores with `bv 32` values, `w1` memory with a widened boolean. -/
def fRelaxed : Func :=
  mkFn "rel" [0, 1] [.i32, .i32, .i32, .i32]
    [lc 0 .i32, lc 1 .i32, lc 2 .i32, lc 3 .ptr, lc 4 .i32, lc 5 .i32, lc 6 .i32 true]
    [.bin 2 .ult .w32 (o 0) (o 1),               -- comparison into i32
     .alloca 3 16 16,
     .store .w8 (at_ 3 0) (k32 0x1FF),           -- truncating store
     .load 4 .w8 (at_ 3 0),                      -- zero-extending load into i32
     .store .w1 (at_ 3 1) (k32 3),               -- w1 store of a wide value: v mod 2
     .load 5 .w1 (at_ 3 1),
     .mov 6 (k32 0),
     .block "b" [.brIf (o 2) "b", .mov 6 (k32 77)],
     .ret [o 2, o 4, o 5, o 6]]

def baseModule : Module :=
  { funcs := [fAddc, fSum, fMem, fDirty, fZero, fLeak, fUseLeak, fMk, fPair, fUseMk, fKget,
              fKset, fCallExt, fForever, fRelaxed]
    imports := [impExt], datas := [segK] }

#eval show IO Unit from do
  let m := baseModule
  expect "addc" (showCall m "addc" [bv64 1, bv64 2]) "returned [3:i64]"
  expect "addc overflow" (showCall m "addc" [bv64 (2^64 - 1), bv64 1]) "trap: overflow"
  expect "sum 10" (showCall m "sum" [bv64 10]) "returned [45:i64]"
  expect "sum 0" (showCall m "sum" [bv64 0]) "returned [0:i64]"
  expect "memt" (showCall m "memt" [])
    s!"returned [2:i8, {0x0605040302010201}:i64, {(2^128 - 1) / 255 * 0xAB}:i128]"
  expect "alloca zero-fills" (showCall m "zf" []) "returned [0:i64, 0:i64]"
  expectHas "freed frame" (showCall m "useleak" []) "invalid memory load"
  expect "sret + multiple results" (showCall m "usemk" [bv64 5]) "returned [5:i64, 12:i64, 6:i64]"
  expect "data segment" (showCall m "kget" [bv64 2]) "returned [30:i64]"
  expectHas "data segment is read-only" (showCall m "kset" []) "invalid memory store"
  expectHas "extern: default host" (showCall m "callext" [bv64 4]) "no host function"
  let host : ExternFn := fun n args mem =>
    match n, args with
    | "ext", [.bv .w64 x] => .ok (.returned [.bv .w64 (x * 3 % 2^64)], mem)
    | _, _ => .error "bad extern"
  match callFuncWith { host } m "callext" [bv64 4] .empty with
  | .ok r => expect "extern: host" (toString r.outcome) "returned [13:i64]"
  | .error e => throw (IO.userError e)
  let trapHost : ExternFn := fun _ _ mem => .ok (.trapped .divByZero, mem)
  match callFuncWith { host := trapHost } m "callext" [bv64 4] .empty with
  | .ok r => expect "extern: host trap" (toString r.outcome) "trap: division by zero"
  | .error e => throw (IO.userError e)
  let badHost : ExternFn := fun _ _ mem => .ok (.returned [.bv .w32 1], mem)
  expectHas "extern: ill-typed host result"
    (match callFuncWith { host := badHost } m "callext" [bv64 4] .empty with
     | .ok r => toString r.outcome | .error e => e) "expected types"
  expectHas "fuel" (showCall m "forever" [] (fuel := 10000)) "out of fuel"
  expect "fuel exact" (showCall m "sum" [bv64 3] (fuel := 31)) "returned [3:i64]"
  expectHas "fuel exact - 1" (showCall m "sum" [bv64 3] (fuel := 30)) "out of fuel"
  expect "relaxed forms" (showCall m "rel" [.bv .w32 1, .bv .w32 2])
    "returned [1:i32, 255:i32, 1:i32, 0:i32]"
  expect "relaxed forms 2" (showCall m "rel" [.bv .w32 2, .bv .w32 1])
    "returned [0:i32, 255:i32, 1:i32, 77:i32]"
  expectHas "bad arg type" (showCall m "addc" [.bv .w32 1, bv64 2]) "does not have type"
  expectHas "bad arg range" (showCall m "addc" [.bv .w64 (2^64), bv64 2]) "does not have type"
  expectHas "unknown fn" (showCall m "nope" []) "no Flow function"
  match callFuncWith {} m "sum" [bv64 1000] .empty with
  | .ok r => expect "steps" (toString r.steps) (toString (3 + 1000 * 8 + 3 + 1))
  | .error e => throw (IO.userError e)

/-! ## Caller memory through `callFunc` -/

/-- `inc(p)`: `*p += 1` on a u64 in the caller's buffer. -/
def fInc : Func :=
  mkFn "inc" [0] [] [lc 0 .ptr, lc 1 .i64, lc 2 .i64]
    [.load 1 .w64 (at_ 0), .bin 2 .add .w64 (o 1) (k64 1), .store .w64 (at_ 0) (o 2)]

#eval show IO Unit from do
  let mem := ByteArray.mk ((leBytes 0 8 ++ leBytes 41 8).toArray)
  match callFunc { funcs := [fInc] } "inc" [.ptr 8] mem with
  | .ok (out, mem') =>
    expect "inc outcome" (toString out) "returned []"
    expect "inc memory" (toString mem'.toList) (toString (leBytes 0 8 ++ leBytes 42 8))
  | .error e => throw (IO.userError e)

/-! ## Static checks and run-time errors -/

def illFormed (f : Func) (fn : String := f.name) (args : List Val := []) : String :=
  showCall { funcs := [f] } fn args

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
  expectHas "call arity" (illFormed (mkFn "f" [] [] [] [.call .direct [] "f" [k64 1]]))
    "1 arguments, expected 0"
  expectHas "ret arity" (illFormed (mkFn "f" [] [.i64] [] [.ret []])) "ret of 0 values"
  expectHas "load too narrow" (illFormed (mkFn "f" [] [] [lc 0 .ptr, lc 1 .i32]
    [.alloca 0 8 8, .load 1 .w64 (at_ 0)])) "narrower"
  expectHas "uninitialized read" (illFormed (mkFn "f" [] [.i64] [lc 0 .i64] [.ret [o 0]]))
    "read of uninitialized local v0#0"
  expectHas "fell off the end" (illFormed (mkFn "f" [] [.i64] [] [])) "fell off the end"
  -- v1: no access has an alignment requirement (IR.lean, Memory)
  expectHas "unaligned load is fine" (illFormed (mkFn "f" [] [] [lc 0 .ptr, lc 1 .i64]
    [.alloca 0 16 16, .load 1 .w64 (at_ 0 4)])) "returned []"
  expectHas "out of stack" (illFormed (mkFn "f" [] [] [lc 0 .ptr, lc 1 .i64]
    [.alloca 0 16 16, .load 1 .w64 (at_ 0 16)])) "invalid memory load"
  expectHas "i1 byte" (illFormed (mkFn "f" [] [] [lc 0 .ptr, lc 1 .i1]
    [.alloca 0 16 16, .store .w8 (at_ 0) (.imm .w8 2), .load 1 .w1 (at_ 0)])) "not 0/1"
  expectHas "unknown data" (illFormed (mkFn "f" [] [] [lc 0 .ptr] [.dataAddr 0 "Q"]))
    "unknown data segment"
  expectHas "unknown local" (illFormed (mkFn "f" [] [] [] [.mov 3 (k64 0)])) "unknown local 3"
  expect "depth limit" (illFormed (mkFn "f" [] [] [] [.call .direct [] "f" []]))
    "trap: stack overflow"
  expect "trap reason" (illFormed (mkFn "f" [] [] [] [.trap .outOfBounds 0])) "trap: index out of bounds"
  expect "unreachable" (illFormed (mkFn "f" [] [.i64] [] [.trap .unreachable 0, .ret [k64 1]]))
    "trap: unreachable"
  -- 128-bit: wraparound add, udiv by zero (SMT-LIB), shifts
  expect "i128 ops" (illFormed (mkFn "f" [] [.bv .w128, .bv .w128, .bv .w128, .i64]
      [lc 0 (.bv .w128), lc 1 (.bv .w128), lc 2 (.bv .w128), lc 3 (.bv .w128), lc 4 .i64]
      [.bin 0 .add .w128 (.imm .w128 (2^128 - 1)) (.imm .w128 2),
       .bin 1 .udiv .w128 (.imm .w128 5) (.imm .w128 0),
       .bin 2 .shl .w128 (.imm .w128 3) (.imm .w128 100),
       .trunc 4 .w128 .w64 (o 2),
       .ret [o 0, o 1, o 2, o 4]]))
    s!"returned [1:i128, {2^128 - 1}:i128, {3 * 2^100 % 2^128}:i128, 0:i64]"

/-! ## `runFunction`: Core-level marshalling -/

open Clever.Core in
def coreFn (name : String) (params : List Param) (ret : Ty) : Core.Func :=
  { name, params, ret, body := some (.unit .unit) }

open Clever.Core in
def recP : DataDef :=
  { name := "P", fields := [{ name := "a", ty := Ty.u8 }, { name := "b", ty := Ty.u64 },
                            { name := "c", ty := .bool }] }

open Clever.Core in
def coreProg : Core.Program :=
  { datas := [recP]
    funcs := [
      coreFn "addc" [{ name := "a", ty := Ty.u64 }, { name := "b", ty := Ty.u64 }] Ty.u64,
      coreFn "bump" [{ name := "s", ty := .array Ty.u64 3, mode := .refMut },
                     { name := "k", ty := Ty.u64 }] .unit,
      coreFn "twist" [{ name := "p", ty := .record "P" }] (.record "P"),
      coreFn "get" [{ name := "x", ty := Ty.u64, mode := .ref }] Ty.u64,
      coreFn "isz" [{ name := "x", ty := Ty.u64 }, { name := "f", ty := .bool }] .bool,
      coreFn "add128" [{ name := "a", ty := Ty.u128 }, { name := "b", ty := Ty.u128 }] Ty.u128,
      coreFn "keep" [{ name := "ps", ty := .array (.record "P") 2, mode := .refMut },
                     { name := "bs", ty := .array .bool 3, mode := .refMut },
                     { name := "w", ty := .array Ty.u128 1, mode := .refMut }] .unit] }

/-- `bump(s: &mut Array<U64, 3>, k: U64)`: `s[j] +%= k`. -/
def fBump : Func :=
  mkFn "bump" [0, 1] []
    [lc 0 .ptr, lc 1 .i64, lc 2 .i64 true, lc 3 .i1, lc 4 .i64, lc 5 .i64, lc 6 .i64]
    [.mov 2 (k64 0),
     .block "x" [.loop "l" [
       .bin 3 .uge .w64 (o 2) (k64 3), .brIf (o 3) "x",
       .load 4 .w64 { base := o 0, index := some (o 2), scale := 8 },
       .bin 5 .add .w64 (o 4) (o 1),
       .store .w64 { base := o 0, index := some (o 2), scale := 8 } (o 5),
       .bin 6 .add .w64 (o 2) (k64 1), .mov 2 (o 6), .br "l"]]]

/-- `twist(p: P): P = P(p.a +% 1, p.b *% 2, !p.c)` (sret; `P` = `a@0 b@8 c@16`, size 24). -/
def fTwist : Func :=
  mkFn "twist" [0, 1] []
    [lc 0 .ptr, lc 1 .ptr, lc 2 (.bv .w8), lc 3 .i64, lc 4 .i1, lc 5 (.bv .w8), lc 6 .i64,
     lc 7 .i1]
    [.load 2 .w8 (at_ 1 0), .load 3 .w64 (at_ 1 8), .load 4 .w1 (at_ 1 16),
     .bin 5 .add .w8 (o 2) (.imm .w8 1), .bin 6 .mul .w64 (o 3) (k64 2), .not 7 .w1 (o 4),
     .store .w8 (at_ 0 0) (o 5), .store .w64 (at_ 0 8) (o 6), .store .w1 (at_ 0 16) (o 7)]
    (sret := true)

def fGet : Func :=
  mkFn "get" [0] [.i64] [lc 0 .ptr, lc 1 .i64] [.load 1 .w64 (at_ 0), .ret [o 1]]

def fIsz : Func :=
  mkFn "isz" [0, 1] [.i1] [lc 0 .i64, lc 1 .i1, lc 2 .i1, lc 3 .i1]
    [.bin 2 .eq .w64 (o 0) (k64 0), .bin 3 .xor .w1 (o 2) (o 1), .ret [o 3]]

def fAdd128 : Func :=
  mkFn "add128" [0, 1] [.bv .w128] [lc 0 (.bv .w128), lc 1 (.bv .w128), lc 2 (.bv .w128), lc 3 .i1]
    [.bin 2 .add .w128 (o 0) (o 1), .bin 3 .ult .w128 (o 2) (o 0),
     .ite (o 3) [.trap .overflow 0] [], .ret [o 2]]

def fKeep : Func := mkFn "keep" [0, 1, 2] [] [lc 0 .ptr, lc 1 .ptr, lc 2 .ptr] []

def coreFlow : Module :=
  { funcs := [fAddc, fBump, fTwist, fGet, fIsz, fAdd128, fKeep] }

/-- The same functions as a wasm legalizer would produce them: `Bool` as `bv 32`
(comparison results and xor in i32), `U128` split into `(lo, hi)` `bv 64` pairs. -/
def fIszW : Func :=
  mkFn "isz" [0, 1] [.i32] [lc 0 .i64, lc 1 .i32, lc 2 .i32, lc 3 .i32]
    [.bin 2 .eq .w64 (o 0) (k64 0), .bin 3 .xor .w32 (o 2) (o 1), .ret [o 3]]

def fAdd128W : Func :=
  mkFn "add128" [0, 1, 2, 3] [.i64, .i64]
    [lc 0 .i64, lc 1 .i64, lc 2 .i64, lc 3 .i64, lc 4 .i64, lc 5 .i32, lc 6 .i64, lc 7 .i64,
     lc 8 .i32, lc 9 .i64, lc 10 .i32, lc 11 .i32]
    [.bin 4 .add .w64 (o 0) (o 2), .bin 5 .ult .w64 (o 4) (o 0), .zext 6 .w32 .w64 (o 5),
     .bin 7 .add .w64 (o 1) (o 3), .bin 8 .ult .w64 (o 7) (o 1),
     .bin 9 .add .w64 (o 7) (o 6), .bin 10 .ult .w64 (o 9) (o 7),
     .bin 11 .or .w32 (o 8) (o 10),
     .ite (o 11) [.trap .overflow 0] [], .ret [o 4, o 9]]

def fTwistW : Func :=
  mkFn "twist" [0, 1] []
    [lc 0 .ptr, lc 1 .ptr, lc 2 .i32, lc 3 .i64, lc 4 .i32, lc 5 .i32, lc 6 .i32, lc 7 .i64,
     lc 8 .i32]
    [.load 2 .w8 (at_ 1 0), .load 3 .w64 (at_ 1 8), .load 4 .w1 (at_ 1 16),
     .bin 5 .add .w32 (o 2) (k32 1), .bin 6 .and .w32 (o 5) (k32 0xFF),
     .bin 7 .mul .w64 (o 3) (k64 2), .bin 8 .xor .w32 (o 4) (k32 1),
     .store .w8 (at_ 0 0) (o 6), .store .w64 (at_ 0 8) (o 7), .store .w1 (at_ 0 16) (o 8)]
    (sret := true)

def coreFlowWasm : Module :=
  { funcs := [fAddc, fBump, fTwistW, fGet, fIszW, fAdd128W, fKeep], target := some .wasm }

open Clever.Core in
def showRun (m : Module) (fn : String) (args : List Value) : String :=
  match runFunction coreProg m fn args with
  | .ok r => r.render
  | .error e => s!"error: {e}"

open Clever.Core in
#eval show IO Unit from do
  let u64 (n : Nat) : Value := .uint .w64 n
  let u128 (n : Nat) : Value := .uint .w128 n
  let pv (a b : Nat) (c : Bool) : Value := .record "P" [.uint .w8 a, .uint .w64 b, .bool c]
  for (tgt, m) in [("interp", coreFlow), ("wasm", coreFlowWasm)] do
    let t (s : String) := s!"{s} [{tgt}]"
    expect (t "run addc") (showRun m "addc" [u64 2, u64 40]) "42"
    expect (t "run addc trap") (showRun m "addc" [u64 (2^64-1), u64 1]) "trap: overflow"
    expect (t "run bump") (showRun m "bump" [.array Ty.u64 [u64 1, u64 2, u64 (2^64-1)], u64 10])
      "()\ns = [11, 12, 9]"
    expect (t "run twist") (showRun m "twist" [pv 255 (2^63 + 5) false]) "P(0, 10, true)"
    expect (t "run get") (showRun m "get" [u64 7]) "7"
    expect (t "run isz") (showRun m "isz" [u64 0, .bool false]) "true"
    expect (t "run isz 2") (showRun m "isz" [u64 3, .bool false]) "false"
    expect (t "run isz 3") (showRun m "isz" [u64 3, .bool true]) "true"
    expect (t "run add128") (showRun m "add128" [u128 (2^64 - 1), u128 (2^64 + 1)])
      (toString (2^65))
    expect (t "run add128 big") (showRun m "add128" [u128 (2^127 + 3), u128 (2^126 + 2^64 - 1)])
      (toString (2^127 + 2^126 + 2^64 + 2))
    expect (t "run add128 trap") (showRun m "add128" [u128 (2^127), u128 (2^127)])
      "trap: overflow"
    expect (t "run keep (layout roundtrip)") (showRun m "keep"
        [.array (.record "P") [pv 1 2 true, pv 3 (2^64-1) false],
         .array .bool [.bool true, .bool false, .bool true],
         .array Ty.u128 [u128 (2^128 - 2)]])
      s!"()\nps = [P(1, 2, true), P(3, {2^64-1}, false)]\nbs = [true, false, true]\nw = [{2^128-2}]"
    expectHas (t "run ill-typed") (showRun m "addc" [u64 1, .bool true]) "does not have type"
    expectHas (t "run arity") (showRun m "addc" [u64 1]) "takes 2 arguments"
    expectHas (t "run unknown") (showRun m "zzz" []) "no function named"
  IO.println "runFunction: ok (interp and wasm-style signatures)"

/-! ## Poseidon2 over Goldilocks, written in Flow

Mirrors `tests/models/poseidon2_ref.py` (Plonky3's width-12 Goldilocks instance):
`gl_add`/`gl_mul` are Flow functions (canonical inputs and outputs), `permute(s)` is
straight-line code over a `&mut Array<U64, 12>`, `perms(s, n)` applies it `n` times. -/

def P_GL : Nat := 2^64 - 2^32 + 1
def EPS : Nat := 2^32 - 1

/-- `gl_add(a, b)`: `a + b mod p` for canonical `a b`. -/
def fGlAdd : Func :=
  mkFn "gl_add" [0, 1] [.i64]
    [lc 0 .i64, lc 1 .i64, lc 2 .i64, lc 3 .i1, lc 4 .i64, lc 5 .i64, lc 6 .i1, lc 7 .i64,
     lc 8 .i64]
    [.bin 2 .add .w64 (o 0) (o 1), .bin 3 .ult .w64 (o 2) (o 0),
     .bin 4 .add .w64 (o 2) (k64 EPS), .select 5 .i64 (o 3) (o 4) (o 2),
     .bin 6 .uge .w64 (o 5) (k64 P_GL), .bin 7 .sub .w64 (o 5) (k64 P_GL),
     .select 8 .i64 (o 6) (o 7) (o 5), .ret [o 8]]

/-- `gl_mul(a, b)`: `a · b mod p` (128-bit product via `mul`/`mulhiU`, then reduction). -/
def fGlMul : Func :=
  mkFn "gl_mul" [0, 1] [.i64]
    ([lc 0 .i64, lc 1 .i64] ++ ((List.range 16).map fun i =>
      lc (i + 2) (if i ∈ [5, 10, 13] then .i1 else .i64)))
    [.bin 2 .mul .w64 (o 0) (o 1), .bin 3 .mulhiU .w64 (o 0) (o 1),
     .bin 4 .lshr .w64 (o 3) (k64 32), .bin 5 .and .w64 (o 3) (k64 EPS),
     .bin 6 .sub .w64 (o 2) (o 4), .bin 7 .ult .w64 (o 2) (o 4),
     .bin 8 .sub .w64 (o 6) (k64 EPS), .select 9 .i64 (o 7) (o 8) (o 6),
     .bin 10 .mul .w64 (o 5) (k64 EPS),
     .bin 11 .add .w64 (o 9) (o 10), .bin 12 .ult .w64 (o 11) (o 9),
     .bin 13 .add .w64 (o 11) (k64 EPS), .select 14 .i64 (o 12) (o 13) (o 11),
     .bin 15 .uge .w64 (o 14) (k64 P_GL), .bin 16 .sub .w64 (o 14) (k64 P_GL),
     .select 17 .i64 (o 15) (o 16) (o 14),
     .ret [o 17]]

structure PB where
  locals : Array Local
  insts  : Array Inst
  n      : Nat

abbrev PM := StateM PB

def tmp : PM Nat :=
  modifyGet fun s => (s.n, { s with n := s.n + 1, locals := s.locals.push (lc s.n .i64) })

def emit (i : Inst) : PM Unit := modify fun s => { s with insts := s.insts.push i }

def call1 (f : String) (args : List Operand) : PM Operand := do
  let d ← tmp
  emit (.call .direct [d] f args)
  pure (o d)

def gadd (x y : Operand) : PM Operand := call1 "gl_add" [x, y]
def gmul (x y : Operand) : PM Operand := call1 "gl_mul" [x, y]

def exp7 (x : Operand) : PM Operand := do
  let x2 ← gmul x x
  let x3 ← gmul x2 x
  let x4 ← gmul x2 x2
  gmul x3 x4

def mat4 (x : Array Operand) : PM (Array Operand) := do
  let t01 ← gadd x[0]! x[1]!
  let t23 ← gadd x[2]! x[3]!
  let t0123 ← gadd t01 t23
  let t01123 ← gadd t0123 x[1]!
  let t01233 ← gadd t0123 x[3]!
  let y3 ← gadd t01233 (← gadd x[0]! x[0]!)
  let y1 ← gadd t01123 (← gadd x[2]! x[2]!)
  let y0 ← gadd t01123 t01
  let y2 ← gadd t01233 t23
  pure #[y0, y1, y2, y3]

def extLinear (s : Array Operand) : PM (Array Operand) := do
  let s := (← mat4 (s.extract 0 4)) ++ (← mat4 (s.extract 4 8)) ++ (← mat4 (s.extract 8 12))
  let mut sums := #[]
  for k in [0:4] do
    sums := sums.push (← gadd (← gadd s[k]! s[k + 4]!) s[k + 8]!)
  let mut out := #[]
  for i in [0:12] do
    out := out.push (← gadd s[i]! sums[i % 4]!)
  pure out

def intLinear (diag : Array Nat) (s : Array Operand) : PM (Array Operand) := do
  let mut acc := s[0]!
  for i in [1:12] do
    acc ← gadd acc s[i]!
  let mut out := #[]
  for i in [0:12] do
    out := out.push (← gadd (← gmul s[i]! (k64 diag[i]!)) acc)
  pure out

structure PConsts where
  internal : Array Nat
  diag     : Array Nat
  initial  : Array (Array Nat)
  terminal : Array (Array Nat)

def extRound (rc : Array Nat) (s : Array Operand) : PM (Array Operand) := do
  let mut t := #[]
  for i in [0:12] do
    t := t.push (← exp7 (← gadd s[i]! (k64 rc[i]!)))
  extLinear t

def intRound (diag : Array Nat) (rc : Nat) (s : Array Operand) : PM (Array Operand) := do
  let s0 ← exp7 (← gadd s[0]! (k64 rc))
  intLinear diag (s.set! 0 s0)

def permuteBody (c : PConsts) : PM Unit := do
  let mut s := #[]
  for i in [0:12] do
    let d ← tmp
    emit (.load d .w64 (at_ 0 (8 * i)))
    s := s.push (o d)
  s ← extLinear s
  for r in c.initial do s ← extRound r s
  for r in c.internal do s ← intRound c.diag r s
  for r in c.terminal do s ← extRound r s
  for i in [0:12] do
    emit (.store .w64 (at_ 0 (8 * i)) s[i]!)

def fPermute (c : PConsts) : Func :=
  let (_, b) := (permuteBody c).run { locals := #[lc 0 .ptr], insts := #[], n := 1 }
  mkFn "permute" [0] [] b.locals.toList b.insts.toList

def fPerms : Func :=
  mkFn "perms" [0, 1] [] [lc 0 .ptr, lc 1 .i64, lc 2 .i64 true, lc 3 .i1, lc 4 .i64]
    [.mov 2 (k64 0),
     .block "x" [.loop "l" [
       .bin 3 .uge .w64 (o 2) (o 1), .brIf (o 3) "x",
       .call .direct [] "permute" [o 0],
       .bin 4 .add .w64 (o 2) (k64 1), .mov 2 (o 4), .br "l"]]]

def poseidonModule (c : PConsts) : Module :=
  { funcs := [fGlAdd, fGlMul, fPermute c, fPerms] }

open Clever.Core in
def poseidonCore : Core.Program :=
  { funcs := [coreFn "perms" [{ name := "s", ty := .array Ty.u64 12, mode := .refMut },
                              { name := "n", ty := Ty.u64 }] .unit,
              coreFn "gl_mul" [{ name := "a", ty := Ty.u64 }, { name := "b", ty := Ty.u64 }] Ty.u64,
              coreFn "gl_add" [{ name := "a", ty := Ty.u64 }, { name := "b", ty := Ty.u64 }] Ty.u64] }

def loadConsts (path : System.FilePath) : IO PConsts := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let arr (k : String) : IO (Array Nat) := do
    let a ← IO.ofExcept ((j.getObjValD k).getArr?)
    a.mapM fun x => do pure ((← IO.ofExcept x.getNat?) % P_GL)
  let rows (xs : Array Nat) : Array (Array Nat) :=
    (Array.range (xs.size / 12)).map fun r => xs.extract (12 * r) (12 * r + 12)
  pure { internal := ← arr "INTERNAL_CONSTANTS", diag := ← arr "MATRIX_DIAG"
         initial := rows (← arr "INITIAL_EXTERNAL_CONSTANTS")
         terminal := rows (← arr "TERMINAL_EXTERNAL_CONSTANTS") }

/-- `perm N` lines of the reference vectors, as rendered `Array<U64, 12>` values. -/
def loadVectors (path : System.FilePath) : IO (List (Nat × String)) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  pure <| lines.filterMap fun l =>
    match l.splitOn ":" with
    | [h, rest] =>
      let n := (h.drop 5).toString.toNat!
      let ws := (rest.splitOn " ").filter (· != "")
      some (n, "[" ++ ", ".intercalate ws ++ "]")
    | _ => none

open Clever.Core in
def runPerms (m : Module) (n : Nat) (fuel := runFuel) : Except String RunResult :=
  runFunctionWith { fuel } poseidonCore m "perms"
    [.array Ty.u64 ((List.range 12).map (.uint .w64 ·)), .uint .w64 n]

/-- Check `perm n` against the vectors; returns the step count. -/
def checkPerm (m : Module) (vecs : List (Nat × String)) (n : Nat) : IO Unit := do
  let some want := vecs.lookup n | throw (IO.userError s!"no vector perm {n}")
  match runPerms m n with
  | .ok r => expect s!"poseidon2 perm {n}" r.render s!"()\ns = {want}"
  | .error e => throw (IO.userError e)

open Clever.Core in
#eval show IO Unit from do
  let c ← loadConsts "tests/vectors/poseidon2_constants.json"
  let m := poseidonModule c
  -- Goldilocks primitives against Nat arithmetic
  let xs := [0, 1, 2, EPS, 2^32, P_GL - 1, P_GL - 2, 2^63, 12345678901234567890 % P_GL,
             0xFFFFFFFF00000000, 0x123456789ABCDEF % P_GL]
  for a in xs do
    for b in xs do
      for (fn, want) in [("gl_mul", a * b % P_GL), ("gl_add", (a + b) % P_GL)] do
        match runFunction poseidonCore m fn [.uint .w64 a, .uint .w64 b] with
        | .ok r => expect s!"{fn} {a} {b}" r.render (toString want)
        | .error e => throw (IO.userError e)
  let vecs ← loadVectors "tests/vectors/poseidon2_perm_vectors.txt"
  checkPerm m vecs 1
  checkPerm m vecs 2
  checkPerm m vecs 10
  IO.println "poseidon2: gl_add/gl_mul and perm 1, 2, 10 bit-exact"

/-- Compiled benchmark entry point (used from a scratch executable): `perm 1000`, with
timing. Run with the repository root as the working directory. -/
def benchPoseidon (n : Nat := 1000) : IO Unit := do
  let c ← loadConsts "tests/vectors/poseidon2_constants.json"
  let m := poseidonModule c
  let vecs ← loadVectors "tests/vectors/poseidon2_perm_vectors.txt"
  let t0 ← IO.monoMsNow
  match runPerms m n with
  | .ok r =>
    let t1 ← IO.monoMsNow
    IO.println s!"perms {n}: {t1 - t0} ms"
    match vecs.lookup n with
    | some want => expect s!"poseidon2 perm {n}" r.render s!"()\ns = {want}"; IO.println "match"
    | none => IO.println r.render
  | .error e => throw (IO.userError e)
  -- steps per second, raw machine
  let mem := ByteArray.mk (Array.replicate 96 0)
  let t2 ← IO.monoMsNow
  match callFuncWith { fuel := runFuel } m "perms" [.ptr 0, .bv .w64 n] mem with
  | .ok r =>
    let t3 ← IO.monoMsNow
    IO.println s!"steps {r.steps} in {t3 - t2} ms ({r.steps * 1000 / max 1 (t3 - t2)} steps/s)"
  | .error e => throw (IO.userError e)

end Clever.Tests.Interp
