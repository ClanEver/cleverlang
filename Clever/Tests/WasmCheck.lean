import Clever.Backend.WasmDirect

/-!
Tests of the validation the direct Wasm emitter runs on what it emits
(`Clever/Backend/WasmCheck.lean`): `lake env lean Clever/Tests/WasmCheck.lean`.
-/

namespace Clever.Backend.Wasm.CheckTests

open Clever.Backend.WasmDirect (globalTys)

/-- Does a function with parameters `ps`, results `rs` and this body validate (function 0 of
its module; function 1 takes `(i64, i32)` and returns two `i64`s)? -/
def ok (ps rs : List VT) (body : List Instr) (locals : List VT := []) : Bool :=
  (typeFn #[(ps, rs), ([.i64, .i32], [.i64, .i64])] globalTys
    { params := ps, results := rs, locals, body }).toOption.isSome

def vop (o : VOp) : Instr := .num (.v o)

-- `laneMask`: the i32 of `bitmask` is not the U64
#guard ok [.v128] [.i64] [.get 0, vop (.bitmask .i8x16), .num .extendU, .ret, .unreachable]
#guard !ok [.v128] [.i64] [.get 0, vop (.bitmask .i8x16), .ret, .unreachable]
#guard !ok [.v128] [.i64] [.get 0, vop (.bitmask .i8x16), .tee 1, .ret, .unreachable] [.i64]
#guard !ok [.v128] [.i64] [.get 0, vop .anyTrue]
#guard ok [.v128] [.i32] [.get 0, vop (.allTrue .i64x2)]
-- a lane is an i32 except of `i64x2`
#guard ok [.v128] [.i64] [.get 0, vop (.extract .i64x2 1)]
#guard !ok [.v128] [.i64] [.get 0, vop (.extract .i32x4 1)]
#guard !ok [.v128] [.i32] [.get 0, vop (.extract .i16x8 8)]
#guard !ok [.v128, .i32] [.v128] [.get 0, .get 1, vop (.replace .i64x2 0)]
-- no such instructions
#guard !ok [.v128] [.v128] [.get 0, .get 0, vop (.mul .i8x16)]
#guard !ok [.v128] [.v128] [.get 0, .get 0, vop (.minU .i64x2)]
#guard !ok [.v128] [.v128] [.get 0, .get 0, vop (.addSatU .i32x4)]
#guard !ok [.v128] [.v128] [.get 0, .get 0, vop (.shuffle [0, 32])]
#guard !ok [.i32] [.i32] [.get 0, .load { vt := .i32, bytes := 8 } 0]
#guard !ok [.i32] [.i64] [.get 0, .load { vt := .i64, bytes := 8 } (2 ^ 32)]
-- comparisons and counts of `i64` give an `i32`
#guard ok [.i64] [.i32] [.get 0, .get 0, .num (.irel .w64 .ltU)]
#guard !ok [.i64] [.i64] [.get 0, .num (.eqz .w64)]
#guard !ok [.i64, .i32] [.i64] [.get 0, .get 1, .num (.ibin .w64 .shl)]
#guard !ok [.i64] [.i64] [.get 0, .memGrow]
-- `select`, calls, globals, memory
#guard ok [.i64, .i32] [.i64] [.get 0, .const .i64 1, .get 1, .select .i64]
#guard !ok [.i64, .i32] [.i64] [.get 0, .get 1, .get 1, .select .i64]
#guard ok [.i64, .i32] [.i64, .i64] [.get 0, .get 1, .call 1]
#guard !ok [.i64, .i32] [.i64, .i64] [.get 1, .get 0, .call 1]
#guard !ok [.i64] [] [.call 2]
#guard !ok [.i32] [] [.get 0, .gset 1]
#guard ok [.i64] [] [.get 0, .gset 3]
#guard !ok [.i32] [] [.get 0, .gset 3]
#guard !ok [.i32, .i64] [] [.get 0, .get 0, .get 1, .memCopy]
-- structure: nothing left in a block, known labels, the polymorphic stack
#guard !ok [.i32] [] [.block [.get 0]]
#guard !ok [.i32] [] [.get 0, .block [.drop]]
#guard ok [.i32] [] [.get 0, .ite [.br 0] [.unreachable, .drop, .set 0]]
#guard !ok [] [] [.br 0]
#guard !ok [] [] [.block [.br 1]]
#guard ok [] [.i64] [.unreachable]
#guard ok [] [.i64] [.unreachable, .num (.ibin .w64 .add)]
#guard !ok [] [.i64] [.unreachable, .num (.ibin .w32 .add)]
#guard !ok [] [.i64] [.unreachable, .const .i64 1, .const .i64 2]
#guard !ok [] [.i64] []
#guard !ok [.i32] [] [.set 1]

end Clever.Backend.Wasm.CheckTests
