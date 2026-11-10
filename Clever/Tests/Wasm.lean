import Clever.Backend.Wasm

/-!
# Tests for the wasm backend (`Clever/Backend/Wasm.lean`)

Not part of the main build. Run from the repository root:
```
lake build && lake env lean Clever/Tests/Wasm.lean
```
* `#guard`s check the LEB128 encoders, the layout and the emitter's error paths;
* the final `#eval` emits hand-built Flow modules (legalized for wasm) to `tests/wasm/out/`,
  validates each with `wasm-validate` restricted to MVP + multi-value, checks the structure with
  `wasm-objdump -x`, runs batches of calls with Node (`tests/wasm/run.mjs --batch`) and compares
  every output with values computed here in Lean (`Nat` arithmetic, independent of the
  emitter). Any mismatch makes the `#eval` (and so `lean`) fail.
-/

open Clever.Flow Clever.Backend.Wasm

namespace WasmTest

/-! ## Encoders -/

#guard Enc.ulebList 0 == [0]
#guard Enc.ulebList 127 == [0x7F]
#guard Enc.ulebList 128 == [0x80, 0x01]
#guard Enc.ulebList 624485 == [0xE5, 0x8E, 0x26]
#guard Enc.ulebList (2 ^ 32 - 1) == [0xFF, 0xFF, 0xFF, 0xFF, 0x0F]
#guard Enc.slebList 0 == [0]
#guard Enc.slebList 63 == [0x3F]
#guard Enc.slebList 64 == [0xC0, 0x00]
#guard Enc.slebList (-1) == [0x7F]
#guard Enc.slebList (-64) == [0x40]
#guard Enc.slebList (-65) == [0xBF, 0x7F]
#guard Enc.slebList (-123456) == [0xC0, 0xBB, 0x78]
#guard Enc.slebList (-(2 ^ 63)) == [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7F]
#guard Enc.slebList (2 ^ 63 - 1) == [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x00]
#guard Enc.toSigned 32 0xFFFFFFFF == -1
#guard Enc.toSigned 32 0x7FFFFFFF == 0x7FFFFFFF
#guard Enc.toSigned 64 (2 ^ 63) == -(2 ^ 63)
#guard chunks 15 == [(0, 8), (8, 4), (12, 2), (14, 1)]
#guard chunks 0 == []
#guard bytePattern 0xAB 3 == 0xABABAB

/-! ## Building Flow by hand -/

def lo (i : Nat) : Operand := .local i
def c32 (n : Nat) : Operand := .imm .w32 n
def c64 (n : Nat) : Operand := .imm .w64 n
def i32t : VTy := .bv .w32
def i64t : VTy := .bv .w64

def mkFn (name : String) (params : List (Nat × VTy)) (results : List VTy)
    (locals : List (Nat × VTy)) (body : List Inst) (exported := true) (sret := false) : Func :=
  { name, params := params.map (·.1), results,
    locals := (params ++ locals).map fun (i, t) =>
      { id := i, name := s!"v{i}", ty := t, mutable := true },
    body, export_ := if exported then some name else none, sret }

def wasmMod (funcs : List Func) (imports : List Import := []) (datas : List DataSeg := []) :
    Module :=
  { funcs, imports, datas, target := some .wasm }

def leBytes (width n : Nat) : List UInt8 :=
  (List.range width).map fun k => (n / 256 ^ k % 256).toUInt8

def fmtList (xs : List Nat) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

def isErr : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-! ## Error paths -/

#guard isErr (emitWasm {})                       -- not legalized
#guard isErr (emitWasm { target := some .c })
#guard !isErr (emitWasm (wasmMod []))
#guard isErr (emitWasm (wasmMod [mkFn "f" [(0, .bv .w8)] [] [] []]))          -- i8 local
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [.bv .w128] [] [.trap .unreachable 0]]))
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [] [] [.br "nowhere"]]))
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [i64t] [] [.ret []]]))
#guard isErr (emitWasm (wasmMod [mkFn "f" [(0, i64t)] [i32t] [] [.ret [lo 0]]]))  -- type
#guard isErr (emitWasm (wasmMod [mkFn "memory" [] [] [] []]))                  -- export clash
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [] [] [], mkFn "f" [] [] [] []]))
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [] [] [.call .direct [] "g" []]]))
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [] [(1, i32t)] [.dataAddr 1 "nope"]]))
#guard isErr (emitWasm (wasmMod [mkFn "f" [(0, i32t)] [] [(1, i32t)]
  [.bin 1 .add .w8 (lo 0) (lo 0)]]))

/-! ## Reference semantics for the op tests (plain `Nat`) -/

def refBin (op : BinOp) (bits a b : Nat) : Nat :=
  let m := 2 ^ bits
  let bool (c : Bool) := if c then 1 else 0
  match op with
  | .add => (a + b) % m
  | .sub => (a + m - b) % m
  | .mul => a * b % m
  | .mulhiU => a * b / m
  | .udiv => a / b
  | .urem => a % b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => (a <<< b) % m
  | .lshr => a >>> b
  | .rotl => let k := b % bits; ((a <<< k) ||| (a >>> (bits - k))) % m
  | .rotr => let k := b % bits; ((a >>> k) ||| (a <<< (bits - k))) % m
  | .eq => bool (a == b)
  | .ne => bool (a != b)
  | .ult => bool (a < b)
  | .ule => bool (a ≤ b)
  | .ugt => bool (a > b)
  | .uge => bool (a ≥ b)
  -- signed (SPEC-v2 §2.4: `div_s rem_s shr_s lt_s ..`), on the two's-complement values
  | .sdiv | .srem | .ashr | .slt | .sle | .sgt | .sge | .mulhiS =>
    let sv (x : Nat) : Int := if x < m / 2 then x else (x : Int) - m
    let bits (i : Int) : Nat := (i % (m : Int)).toNat
    match op with
    | .sdiv => bits ((sv a).tdiv (sv b))
    | .srem => bits ((sv a).tmod (sv b))
    | .ashr => bits ((sv a) / (2 ^ b : Int))
    | .slt => bool (sv a < sv b)
    | .sle => bool (sv a ≤ sv b)
    | .sgt => bool (sv a > sv b)
    | .sge => bool (sv a ≥ sv b)
    | _ => bits ((sv a * sv b) / (m : Int))

/-- Every op the emitter takes (`mulhiS` never reaches it: Legalize rewrites it). -/
def allOps : List BinOp :=
  [.add, .sub, .mul, .mulhiU, .udiv, .urem, .and, .or, .xor, .shl, .lshr, .rotl, .rotr,
   .eq, .ne, .ult, .ule, .ugt, .uge, .sdiv, .srem, .ashr, .slt, .sle, .sgt, .sge]

def vals64 : List Nat :=
  [0, 1, 2, 3, 31, 63, 64, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000,
   2 ^ 64 - 1, 0x123456789ABCDEF0, 0xFEDCBA9876543211, 0xFFFFFFFF00000001]

def vals32 : List Nat :=
  [0, 1, 2, 3, 5, 31, 32, 0xFFFF, 0x10000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x12345678,
   0xDEADBEEF]

def opFnName (op : BinOp) (bits : Nat) : String := s!"{op.mnemonic}{bits}"

/-- One function per (op, width): `(a, b) -> a op b`. -/
def opFn (op : BinOp) (w : W) : Func :=
  let t : VTy := .bv w
  let rt := if op.isComparison then i32t else t
  mkFn (opFnName op w.bits) [(0, t), (1, t)] [rt] [(2, rt)]
    [.bin 2 op w (lo 0) (lo 1), .ret [lo 2]]

def opCalls (op : BinOp) (bits : Nat) (vs : List Nat) : List (String × List String) :=
  vs.flatMap fun a => vs.filterMap fun b =>
    let b' := if op == .shl || op == .lshr || op == .ashr then b % bits else b
    -- a signed division by 0 or of `MIN` by `-1` is never emitted (Lower checks first)
    if (op == .sdiv || op == .srem) && (b == 0 || (a == 2 ^ (bits - 1) && b == 2 ^ bits - 1)) then
      none
    else if (op == .udiv || op == .urem) && b == 0 then
      some (s!"{opFnName op bits} {a} 0",
        [if op == .udiv then "trap: divide by zero" else "trap: remainder by zero"])
    else some (s!"{opFnName op bits} {a} {b'}", [toString (refBin op bits a b')])

/-- Conversions and `not`. -/
def convFns : List Func :=
  [ mkFn "not32" [(0, i32t)] [i32t] [(1, i32t)] [.not 1 .w32 (lo 0), .ret [lo 1]],
    mkFn "not64" [(0, i64t)] [i64t] [(1, i64t)] [.not 1 .w64 (lo 0), .ret [lo 1]],
    mkFn "zext32to64" [(0, i32t)] [i64t] [(1, i64t)] [.zext 1 .w32 .w64 (lo 0), .ret [lo 1]],
    mkFn "sext32to64" [(0, i32t)] [i64t] [(1, i64t)] [.sext 1 .w32 .w64 (lo 0), .ret [lo 1]],
    mkFn "zext8to64" [(0, i32t)] [i64t] [(1, i64t)] [.zext 1 .w8 .w64 (lo 0), .ret [lo 1]],
    mkFn "zext16to32" [(0, i32t)] [i32t] [(1, i32t)] [.zext 1 .w16 .w32 (lo 0), .ret [lo 1]],
    mkFn "trunc64to32" [(0, i64t)] [i32t] [(1, i32t)] [.trunc 1 .w64 .w32 (lo 0), .ret [lo 1]],
    mkFn "trunc64to16" [(0, i64t)] [i32t] [(1, i32t)] [.trunc 1 .w64 .w16 (lo 0), .ret [lo 1]],
    mkFn "trunc64to8" [(0, i64t)] [i32t] [(1, i32t)] [.trunc 1 .w64 .w8 (lo 0), .ret [lo 1]],
    mkFn "trunc32to1" [(0, i32t)] [i32t] [(1, i32t)] [.trunc 1 .w32 .w1 (lo 0), .ret [lo 1]],
    mkFn "trunc64to64" [(0, i64t)] [i64t] [(1, i64t)] [.trunc 1 .w64 .w64 (lo 0), .ret [lo 1]],
    mkFn "immMix" [] [i64t, i32t, i64t] [(0, i64t), (1, i32t), (2, i64t)]
      [.mov 0 (c64 (2 ^ 64 - 1)), .mov 1 (.imm .w8 200), .bin 2 .add .w64 (c64 (2 ^ 63)) (c64 5),
       .ret [lo 0, lo 1, lo 2]] ]

def convCalls : List (String × List String) :=
  (vals64.map fun v => (s!"not64 {v}", [toString (2 ^ 64 - 1 - v)])) ++
  (vals32.map fun v => (s!"not32 {v}", [toString (2 ^ 32 - 1 - v)])) ++
  (vals32.map fun v => (s!"zext32to64 {v}", [toString v])) ++
  (vals32.map fun v =>
    (s!"sext32to64 {v}", [toString (if v < 2 ^ 31 then v else v + (2 ^ 64 - 2 ^ 32))])) ++
  [("zext8to64 255", ["255"]), ("zext16to32 65535", ["65535"])] ++
  (vals64.flatMap fun v =>
    [(s!"trunc64to32 {v}", [toString (v % 2 ^ 32)]),
     (s!"trunc64to16 {v}", [toString (v % 2 ^ 16)]),
     (s!"trunc64to8 {v}", [toString (v % 2 ^ 8)]),
     (s!"trunc64to64 {v}", [toString v])]) ++
  (vals32.map fun v => (s!"trunc32to1 {v}", [toString (v % 2)])) ++
  [("immMix", [toString (2 ^ 64 - 1), "200", toString (2 ^ 63 + 5)])]

def arithModule : Module :=
  wasmMod (allOps.flatMap (fun op => [opFn op .w32, opFn op .w64]) ++ convFns)

def arithCalls : List (String × List String) :=
  allOps.flatMap (fun op => opCalls op 32 vals32 ++ opCalls op 64 vals64) ++ convCalls

/-! ## Control flow -/

def controlModule : Module := wasmMod [
  -- sum of 0..n-1 with block/loop/brIf/br
  mkFn "sumTo" [(0, i64t)] [i64t] [(1, i64t), (2, i64t), (3, i32t)]
    [.mov 1 (c64 0), .mov 2 (c64 0),
     .block "exit" [.loop "top" [
        .bin 3 .uge .w64 (lo 2) (lo 0), .brIf (lo 3) "exit",
        .bin 1 .add .w64 (lo 1) (lo 2), .bin 2 .add .w64 (lo 2) (c64 1), .br "top"]],
     .ret [lo 1]],
  -- nested blocks, branches to an outer label
  mkFn "classify" [(0, i32t)] [i32t] [(1, i32t), (2, i32t)]
    [.block "a" [
       .block "b" [
         .bin 1 .eq .w32 (lo 0) (c32 0), .brIf (lo 1) "b",
         .bin 2 .eq .w32 (lo 0) (c32 1), .brIf (lo 2) "a",
         .ret [c32 30]],
       .ret [c32 10]],
     .ret [c32 20]],
  -- ite without else, ret inside branches, fall-through after a loop (loop exits at its end)
  mkFn "popcount" [(0, i64t)] [i64t] [(1, i64t), (2, i64t), (3, i64t), (4, i32t)]
    [.mov 1 (lo 0), .mov 2 (c64 0),
     .loop "l" [
        .bin 3 .and .w64 (lo 1) (c64 1),
        .bin 2 .add .w64 (lo 2) (lo 3),
        .bin 1 .lshr .w64 (lo 1) (c64 1),
        .brIf (lo 1) "l"],                         -- i64 condition
     .ret [lo 2]],
  mkFn "max32" [(0, i32t), (1, i32t)] [i32t] [(2, i32t), (3, i32t)]
    [.bin 2 .ugt .w32 (lo 0) (lo 1), .select 3 i32t (lo 2) (lo 0) (lo 1), .ret [lo 3]],
  mkFn "selWide" [(0, i64t), (1, i64t), (2, i64t)] [i64t] [(3, i64t)]
    [.select 3 i64t (lo 0) (lo 1) (lo 2), .ret [lo 3]],
  mkFn "condWide" [(0, i64t)] [i32t] []
    [.ite (lo 0) [.ret [c32 7]] [.ret [c32 9]]],
  mkFn "condImm" [] [i32t] [] [.ite (c32 0) [.ret [c32 1]] [], .ite (c32 5) [.ret [c32 2]] []],
  mkFn "cmpWide" [(0, i64t), (1, i64t)] [i64t] [(2, i64t)]
    [.bin 2 .ult .w64 (lo 0) (lo 1), .ret [lo 2]],
  -- checked add: trap on overflow
  mkFn "addChecked" [(0, i64t), (1, i64t)] [i64t] [(2, i64t), (3, i32t)]
    [.bin 2 .add .w64 (lo 0) (lo 1), .bin 3 .ult .w64 (lo 2) (lo 0),
     .ite (lo 3) [.trap .overflow 0] [], .ret [lo 2]],
  -- unit function: falls off its end
  mkFn "nothing" [(0, i32t)] [] [] [.ite (lo 0) [.ret []] []],
  mkFn "deadTail" [] [i32t] [] [.ret [c32 4], .trap .unreachable 0] ]

def controlCalls : List (String × List String) :=
  [("sumTo 0", ["0"]), ("sumTo 10", ["45"]), ("sumTo 100000", ["4999950000"]),
   ("classify 0", ["10"]), ("classify 1", ["20"]), ("classify 2", ["30"]),
   ("max32 3 4294967295", ["4294967295"]), ("max32 7 2", ["7"]),
   ("selWide 4294967296 1 2", ["1"]), ("selWide 0 1 2", ["2"]),
   ("condWide 4294967296", ["7"]), ("condWide 0", ["9"]), ("condImm", ["2"]),
   ("cmpWide 1 2", ["1"]), ("cmpWide 18446744073709551615 2", ["0"]),
   ("addChecked 1 2", ["3"]),
   ("addChecked 18446744073709551615 1", ["trap: unreachable"]),
   ("addChecked 9223372036854775808 9223372036854775807", ["18446744073709551615"]),
   ("nothing 0", []), ("nothing 1", []), ("deadTail", ["4"])] ++
  ([0, 1, 0xFF, 2 ^ 64 - 1, 0x8000000000000001, 0x123456789ABCDEF0].map fun v =>
    (s!"popcount {v}", [toString ((Nat.toDigits 2 v).filter (· == '1')).length]))

/-! ## Memory -/

def tblVals : List Nat := [10, 20, 30, 2 ^ 64 - 1]

def memDatas : List DataSeg :=
  [{ name := "tbl", bytes := (tblVals.flatMap (leBytes 8)).toArray, align := 8 },
   { name := "bytes", bytes := #[1, 2, 3], align := 1 },
   { name := "tbl2", bytes := ([7, 0xFFFFFFFF].flatMap (leBytes 4)).toArray, align := 4 },
   { name := "empty", bytes := #[], align := 16 }]

def p0 : Addr := { base := lo 0 }

def memModule : Module := wasmMod (datas := memDatas) [
  -- narrow loads/stores with zero extension / truncation
  mkFn "narrow" [] [i32t, i32t, i64t, i64t, i32t, i64t]
    [(0, .ptr), (1, i32t), (2, i32t), (3, i64t), (4, i64t), (5, i32t), (6, i64t), (7, i32t),
     (8, i64t)]
    [.alloca 0 32 8,
     .store .w64 p0 (c64 0x1122334455667788),
     .load 1 .w8 { p0 with offset := 1 },
     .load 2 .w16 { p0 with offset := 2 },
     .load 3 .w32 { p0 with offset := 4 },
     .store .w8 { p0 with offset := 8 } (lo 2),
     .store .w16 { p0 with offset := 10 } (lo 1),
     .store .w1 { p0 with offset := 12 } (c32 3),
     .mov 7 (c32 3),
     .store .w1 { p0 with offset := 13 } (lo 7),
     .load 4 .w64 { p0 with offset := 8 },
     .mov 8 (c64 0xAABBCCDDEEFF0011),
     .store .w32 { p0 with offset := 16 } (lo 8),
     .store .w16 { p0 with offset := 20 } (lo 8),
     .store .w8 { p0 with offset := 22 } (lo 8),
     .load 5 .w32 { p0 with offset := 16 },
     .load 6 .w64 { p0 with offset := 16 },
     .ret [lo 1, lo 2, lo 3, lo 4, lo 5, lo 6]],
  -- alloca zero-fill: `dirty` and `fresh` get the same frame address when called in turn
  mkFn "dirty" [] [] [(0, .ptr)] [.alloca 0 48 8, .memset p0 0xFF 48] (exported := false),
  mkFn "fresh" [] [i64t] [(0, .ptr), (1, i64t)]
    [.alloca 0 48 8, .load 1 .w64 { p0 with offset := 40 }, .ret [lo 1]] (exported := false),
  mkFn "dirtyBig" [] [] [(0, .ptr)] [.alloca 0 200 8, .memset p0 0xFF 200] (exported := false),
  mkFn "freshBig" [] [i64t] [(0, .ptr), (1, i64t)]
    [.alloca 0 200 8, .load 1 .w64 { p0 with offset := 192 }, .ret [lo 1]] (exported := false),
  mkFn "peekDirty" [] [i64t] [(0, .ptr), (1, i64t)]
    [.alloca 0 48 8, .memset p0 0xFF 48, .load 1 .w64 { p0 with offset := 40 }, .ret [lo 1]],
  mkFn "zeroFill" [] [i64t, i64t] [(0, i64t), (1, i64t)]
    [.call .direct [] "dirty" [], .call .direct [0] "fresh" [],
     .call .direct [] "dirtyBig" [], .call .direct [1] "freshBig" [], .ret [lo 0, lo 1]],
  -- data segments, indexed loads (i64 index, i32 index, immediate index)
  mkFn "tblGet" [(0, i64t)] [i64t] [(1, .ptr), (2, i64t)]
    [.dataAddr 1 "tbl", .load 2 .w64 { base := lo 1, index := some (lo 0), scale := 8 },
     .ret [lo 2]],
  mkFn "tblImm" [] [i64t] [(1, .ptr), (2, i64t)]
    [.dataAddr 1 "tbl", .load 2 .w64 { base := lo 1, index := some (c32 2), scale := 8 },
     .ret [lo 2]],
  mkFn "tbl2Get" [(0, i32t)] [i32t] [(1, .ptr), (2, i32t)]
    [.dataAddr 1 "tbl2", .load 2 .w32 { base := lo 1, index := some (lo 0), scale := 4 },
     .ret [lo 2]],
  mkFn "bytesGet" [(0, i32t)] [i32t] [(1, .ptr), (2, i32t)]
    [.dataAddr 1 "bytes", .load 2 .w8 { base := lo 1, index := some (lo 0), scale := 1 },
     .ret [lo 2]],
  mkFn "addrOf" [] [i32t, i32t, i32t] [(1, .ptr), (2, .ptr), (3, .ptr)]
    [.dataAddr 1 "tbl", .dataAddr 2 "bytes",
     .addr 3 { base := lo 1, index := some (c32 3), scale := 8, offset := 1 },
     .ret [lo 1, lo 2, lo 3]],
  -- pointer parameter (&mut): add 1 to four u64 at p
  mkFn "incAll" [(0, .ptr)] [] [(1, i32t), (2, i32t), (3, i64t)]
    [.mov 1 (c32 0),
     .block "done" [.loop "next" [
       .bin 2 .uge .w32 (lo 1) (c32 4), .brIf (lo 2) "done",
       .load 3 .w64 { base := lo 0, index := some (lo 1), scale := 8 },
       .bin 3 .add .w64 (lo 3) (c64 1),
       .store .w64 { base := lo 0, index := some (lo 1), scale := 8 } (lo 3),
       .bin 1 .add .w32 (lo 1) (c32 1), .br "next"]]],
  -- sret: aggregate result written through the hidden first parameter
  { mkFn "mkPair" [(0, .ptr), (1, i64t)] [] [(2, i64t)]
      [.store .w64 p0 (lo 1), .bin 2 .add .w64 (lo 1) (c64 1),
       .store .w64 { p0 with offset := 8 } (lo 2), .ret []] with sret := true },
  -- memmove / memset, inline and via helpers, with overlap in both directions
  mkFn "mmBack" [(0, .ptr)] [] [] [.memcpy { p0 with offset := 1 } p0 100],
  mkFn "mmFwd" [(0, .ptr)] [] [] [.memcpy p0 { p0 with offset := 1 } 100],
  mkFn "mmSmallBack" [(0, .ptr)] [] [] [.memcpy { p0 with offset := 1 } p0 23],
  mkFn "mmSmallFwd" [(0, .ptr)] [] [] [.memcpy p0 { p0 with offset := 3 } 23],
  mkFn "mmIdx" [(0, .ptr), (1, i32t)] [] []
    [.memcpy { base := lo 0, index := some (lo 1), scale := 8, offset := 2 } p0 13],
  mkFn "mmFar" [(0, .ptr)] [] [] [.memcpy { p0 with offset := 60 } p0 50],
  mkFn "msBig" [(0, .ptr)] [] [] [.memset { p0 with offset := 3 } 0xAB 77],
  mkFn "msSmall" [(0, .ptr)] [] [] [.memset { p0 with offset := 1 } 0x15A 13],
  mkFn "msIdx" [(0, .ptr), (1, i32t)] [] []
    [.memset { base := lo 0, index := some (lo 1), scale := 4, offset := 1 } 0xCC 70],
  -- non-power-of-two stride with an i64 index (e.g. an array of 24-byte records)
  mkFn "strideGet" [(0, .ptr), (1, i64t)] [i64t] [(2, i64t)]
    [.load 2 .w64 { base := lo 0, index := some (lo 1), scale := 24, offset := 8 },
     .ret [lo 2]],
  -- constant offsets ≥ 2^32 (a constant index past the end, as behind an always-taken
  -- bounds check): no memarg can hold them and the access always traps, so it is emitted
  -- as `unreachable` (load; store with a field offset; an inline memcpy's stores)
  mkFn "farLoad" [(0, .ptr)] [i64t] [(1, i64t)]
    [.load 1 .w64 { base := lo 0, index := some (c32 (2 ^ 29)), scale := 8 }, .ret [lo 1]],
  mkFn "farStore" [(0, .ptr)] [] []
    [.store .w64 { base := lo 0, index := some (c32 (2 ^ 31)), scale := 4, offset := 8 } (c64 1)],
  mkFn "farCopy" [(0, .ptr)] [] []
    [.memcpy { base := lo 0, index := some (c32 (2 ^ 32 - 1)), scale := 1, offset := 4 } p0 16] ]

def memInit : List Nat := (List.range 120).map fun k => (k * 7 + 3) % 256

def memmoveRef (mem : List Nat) (d s n : Nat) : List Nat :=
  (List.range mem.length).map fun i => if d ≤ i && i < d + n then mem[s + (i - d)]! else mem[i]!

def memsetRef (mem : List Nat) (d b n : Nat) : List Nat :=
  (List.range mem.length).map fun i => if d ≤ i && i < d + n then b else mem[i]!

def memCall (fn : String) (extra : String) (expected : List Nat) : String × List String :=
  (s!"{fn} heap{extra} --write heap:u8:{",".intercalate (memInit.map toString)} --read heap:u8:120",
   [fmtList expected])

def memCalls : List (String × List String) :=
  let narrowBytes8 := 0x66 + 0x77 * 2 ^ 16 + 2 ^ 32 + 2 ^ 40
  [("narrow", ["119", toString 0x5566, toString 0x11223344, toString narrowBytes8,
               toString 0xEEFF0011, toString (0xEEFF0011 + 0x0011 * 2 ^ 32 + 0x11 * 2 ^ 48)]),
   ("peekDirty", [toString (2 ^ 64 - 1)]),
   ("zeroFill", ["0", "0"]),
   ("tblGet 0", ["10"]), ("tblGet 3", [toString (2 ^ 64 - 1)]), ("tblImm", ["30"]),
   ("tbl2Get 0", ["7"]), ("tbl2Get 1", ["4294967295"]),
   ("bytesGet 0", ["1"]), ("bytesGet 2", ["3"]),
   ("addrOf", ["1024", "1056", toString (1024 + 25)]),
   ("incAll heap --write heap:u64:1,2,3,18446744073709551615 --read heap:u64:4",
     ["[2, 3, 4, 0]"]),
   ("mkPair heap+16 41 --read heap+16:u64:2", ["[41, 42]"]),
   memCall "mmBack" "" (memmoveRef memInit 1 0 100),
   memCall "mmFwd" "" (memmoveRef memInit 0 1 100),
   memCall "mmSmallBack" "" (memmoveRef memInit 1 0 23),
   memCall "mmSmallFwd" "" (memmoveRef memInit 0 3 23),
   memCall "mmIdx" " 3" (memmoveRef memInit 26 0 13),
   memCall "mmFar" "" (memmoveRef memInit 60 0 50),
   memCall "msBig" "" (memsetRef memInit 3 0xAB 77),
   memCall "msSmall" "" (memsetRef memInit 1 0x5A 13),
   memCall "msIdx" " 5" (memsetRef memInit 21 0xCC 70),
   ("strideGet heap 2 --write heap:u64:0,1,2,3,4,5,6,7,8,9", ["7"]),
   ("farLoad heap", ["trap: unreachable"]), ("farStore heap", ["trap: unreachable"]),
   ("farCopy heap", ["trap: unreachable"])]

-- data-segment layout used above
#guard (layoutOf memModule).dataAddrs ==
  [("tbl", 1024), ("bytes", 1056), ("tbl2", 1060), ("empty", 1072)]
#guard (layoutOf memModule).dataEnd == 1072
#guard (layoutOf memModule).heapBase == 1072 + 65536

/-! ## Calls, multi-value, frames, imports -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def callModule : Module := wasmMod
  (imports := [{ name := "hostDouble", params := [i64t], results := [i64t] },
               { name := "hostPair", params := [i32t], results := [i32t, i32t] }])
  [ -- i128 split into (lo, hi): multi-value params and results
    mkFn "add128" [(0, i64t), (1, i64t), (2, i64t), (3, i64t)] [i64t, i64t]
      [(4, i64t), (5, i32t), (6, i64t), (7, i64t), (8, i64t)]
      [.bin 4 .add .w64 (lo 0) (lo 2), .bin 5 .ult .w64 (lo 4) (lo 0),
       .zext 6 .w32 .w64 (lo 5), .bin 7 .add .w64 (lo 1) (lo 3), .bin 8 .add .w64 (lo 7) (lo 6),
       .ret [lo 4, lo 8]],
    mkFn "add128swap" [(0, i64t), (1, i64t), (2, i64t), (3, i64t)] [i64t, i64t]
      [(4, i64t), (5, i64t)]
      [.call .direct [4, 5] "add128" [lo 0, lo 1, lo 2, lo 3], .ret [lo 5, lo 4]],
    -- recursion with a frame: n is kept in stack memory across the recursive call
    mkFn "fact" [(0, i64t)] [i64t] [(1, .ptr), (2, i32t), (3, i64t), (4, i64t), (5, i64t),
                                    (6, i64t)]
      [.alloca 1 8 8, .store .w64 { base := lo 1 } (lo 0),
       .bin 2 .eq .w64 (lo 0) (c64 0), .ite (lo 2) [.ret [c64 1]] [],
       .bin 3 .sub .w64 (lo 0) (c64 1), .call .direct [4] "fact" [lo 3],
       .load 5 .w64 { base := lo 1 }, .bin 6 .mul .w64 (lo 5) (lo 4), .ret [lo 6]],
    -- frame address (16-aligned alloca): equal before and after other calls ⇒ sp restored
    mkFn "spProbe" [] [i32t] [(0, .ptr)] [.alloca 0 16 16, .ret [lo 0]],
    mkFn "bigAlign" [] [i32t] [(0, .ptr), (1, .ptr), (2, i32t)]
      [.alloca 0 4 4, .alloca 1 8 64, .bin 2 .and .w32 (lo 1) (c32 63), .ret [lo 2]],
    mkFn "inner" [(0, i32t)] [i32t] [(1, i32t)]
      [.bin 1 .mul .w32 (lo 0) (c32 3), .ret [lo 1]] (exported := false),
    mkFn "outer" [(0, i32t)] [i32t] [(1, i32t)]
      [.call .direct [1] "inner" [lo 0], .ret [lo 1]],
    mkFn "callHost" [(0, i64t)] [i64t] [(1, i64t), (2, i64t)]
      [.call .extern [1] "hostDouble" [lo 0], .bin 2 .add .w64 (lo 1) (c64 1), .ret [lo 2]],
    mkFn "callPair" [(0, i32t)] [i32t] [(1, i32t), (2, i32t), (3, i32t)]
      [.call .extern [1, 2] "hostPair" [lo 0], .bin 3 .sub .w32 (lo 2) (lo 1), .ret [lo 3]] ]

def callCalls (lay : Layout) : List (String × List String) :=
  let probe := toString (lay.stackTop - 16)
  [("add128 18446744073709551615 0 1 0", ["0", "1"]),
   ("add128 5 7 6 8", ["11", "15"]),
   ("add128swap 18446744073709551615 18446744073709551615 1 0", ["0", "0"]),
   ("add128swap 1 2 3 4", ["6", "4"]),
   ("spProbe", [probe]),
   ("fact 0", ["1"]), ("fact 5", ["120"]), ("fact 20", [toString (fact 20)]),
   ("fact 30", [toString (fact 30 % 2 ^ 64)]),
   ("spProbe", [probe]),
   ("bigAlign", ["0"]),
   ("outer 14", ["42"]),
   ("callHost 20", ["41"]),
   ("callHost 9223372036854775808", ["1"]),
   ("callPair 5", ["10"])]

/-! ## Stack overflow (small stack) -/

def stackOpts : Options := { stackSize := 1024 }

def stackModule : Module := wasmMod [
  mkFn "rec" [(0, i64t)] [i64t] [(1, .ptr), (2, i32t), (3, i64t), (4, i64t), (5, i64t)]
    [.alloca 1 64 8, .bin 2 .eq .w64 (lo 0) (c64 0), .ite (lo 2) [.ret [c64 0]] [],
     .bin 3 .sub .w64 (lo 0) (c64 1), .call .direct [4] "rec" [lo 3],
     .bin 5 .add .w64 (lo 4) (c64 1), .ret [lo 5]] ]

-- 1024-byte stack, 64-byte frames: 16 frames fit (rec 15), 17 do not (rec 16).
def stackCalls : List (String × List String) :=
  [("rec 0", ["0"]), ("rec 15", ["15"]), ("rec 15", ["15"]), ("rec 16", ["trap: unreachable"])]

/-! ## Harness -/

def outDir : System.FilePath := "tests/wasm/out"

/-- MVP + multi-value only. -/
def strictFlags : List String :=
  ["--disable-bulk-memory", "--disable-sign-extension", "--disable-mutable-globals",
   "--disable-saturating-float-to-int", "--disable-reference-types", "--disable-simd",
   "--disable-tail-call", "--disable-exceptions", "--disable-multi-memory",
   "--disable-memory64", "--disable-extended-const", "--disable-relaxed-simd"]

def runCmd (cmd : String) (args : List String) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd, args := args.toArray }
  pure (o.exitCode, o.stdout, o.stderr)

structure Case where
  name    : String
  mod     : Module
  opts    : Options := {}
  calls   : List (String × List String)
  imports : List String := []

def firstDiff (got want : String) : String :=
  let g := got.splitOn "\n"
  let w := want.splitOn "\n"
  match (List.range (max g.length w.length)).find? fun i => g[i]? != w[i]? with
  | some i => s!"line {i + 1}: got `{g[i]?.getD "<eof>"}`, want `{w[i]?.getD "<eof>"}`"
  | none => "identical?"

def runCase (c : Case) : IO Nat := do
  let bytes ← match emitWasmWith c.opts c.mod with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"{c.name}: emit failed: {e}")
  IO.FS.createDirAll outDir
  let wasm := outDir / s!"{c.name}.wasm"
  IO.FS.writeBinFile wasm bytes
  let (code, out, err) ← runCmd "wasm-validate" (strictFlags ++ [wasm.toString])
  if code != 0 then throw (IO.userError s!"{c.name}: wasm-validate failed:\n{out}{err}")
  let (code, dump, err) ← runCmd "wasm-objdump" ["-x", wasm.toString]
  if code != 0 then throw (IO.userError s!"{c.name}: wasm-objdump failed:\n{err}")
  for needle in ["Memory[1]", "-> \"memory\"", "-> \"__heap_base\"", "-> \"__data_end\""] do
    unless (dump.splitOn needle).length > 1 do
      throw (IO.userError s!"{c.name}: wasm-objdump -x output lacks `{needle}`:\n{dump}")
  IO.FS.writeFile (outDir / s!"{c.name}.objdump.txt") dump
  let callsFile := outDir / s!"{c.name}.calls"
  IO.FS.writeFile callsFile (String.join (c.calls.map (·.1 ++ "\n")))
  let want := String.join (c.calls.map fun (l, outs) =>
    s!">>> {l}\n" ++ String.join (outs.map (· ++ "\n")))
  IO.FS.writeFile (outDir / s!"{c.name}.expect") want
  let (code, got, err) ← runCmd "node"
    (["tests/wasm/run.mjs", wasm.toString, "--batch", callsFile.toString] ++ c.imports)
  if code != 0 then throw (IO.userError s!"{c.name}: node failed ({code}):\n{err}")
  IO.FS.writeFile (outDir / s!"{c.name}.out") got
  if got != want then
    throw (IO.userError s!"{c.name}: output mismatch, {firstDiff got want}")
  IO.println s!"wasm test {c.name}: {c.calls.length} calls ok ({bytes.size} bytes)"
  pure c.calls.length

def cases : List Case :=
  [{ name := "arith", mod := arithModule, calls := arithCalls },
   { name := "control", mod := controlModule, calls := controlCalls },
   { name := "memory", mod := memModule, calls := memCalls },
   { name := "calls", mod := callModule, calls := callCalls (layoutOf callModule),
     imports := ["--imports", "tests/wasm/test_imports.mjs"] },
   { name := "stack", mod := stackModule, opts := stackOpts, calls := stackCalls }]

def main : IO Unit := do
  let mut n := 0
  for c in cases do n := n + (← runCase c)
  IO.println s!"wasm tests: {cases.length} modules, {n} calls, all ok"

end WasmTest

#eval WasmTest.main
