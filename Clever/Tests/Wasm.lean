import Clever.Backend.Wasm

/-!
# Tests for the wasm backend (`Clever/Backend/Wasm.lean`)

Not part of the main build. Run from the repository root:
```
lake build && lake env lean Clever/Tests/Wasm.lean
```
* `#guard`s check the LEB128 encoders, the layout and the emitter's error paths.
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

def isErr : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-! ## Error paths -/

#guard isErr (emitWasm {})                       -- not legalized
#guard isErr (emitWasm { target := some .c })
#guard !isErr (emitWasm (wasmMod []))
#guard isErr (emitWasm (wasmMod [mkFn "f" [(0, .bv .w8)] [] [] []]))          -- i8 local
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [.bv .w128] [] [.trap .unreachable]]))
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [i64t] [] [.ret []]]))
#guard isErr (emitWasm (wasmMod [mkFn "f" [(0, i64t)] [i32t] [] [.ret [lo 0]]]))  -- type
#guard isErr (emitWasm (wasmMod [mkFn "memory" [] [] [] []]))                  -- export clash
#guard isErr (emitWasm (wasmMod [mkFn "f" [] [] [] [], mkFn "f" [] [] [] []]))

/-! ## Memory -/

def tblVals : List Nat := [10, 20, 30, 2 ^ 64 - 1]

def memDatas : List DataSeg :=
  [{ name := "tbl", bytes := (tblVals.flatMap (leBytes 8)).toArray, align := 8 },
   { name := "bytes", bytes := #[1, 2, 3], align := 1 },
   { name := "tbl2", bytes := ([7, 0xFFFFFFFF].flatMap (leBytes 4)).toArray, align := 4 },
   { name := "empty", bytes := #[], align := 16 }]

def memModule : Module := wasmMod (datas := memDatas) []

-- data-segment layout used above
#guard (layoutOf memModule).dataAddrs ==
  [("tbl", 1024), ("bytes", 1056), ("tbl2", 1060), ("empty", 1072)]
#guard (layoutOf memModule).dataEnd == 1072
#guard (layoutOf memModule).heapBase == 1072 + 65536

end WasmTest
