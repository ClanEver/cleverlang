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

/-! ## Control flow -/

def controlModule : Module := wasmMod [
  mkFn "deadTail" [] [i32t] [] [.ret [c32 4], .trap .unreachable] ]

def controlCalls : List (String × List String) :=
  [("deadTail", ["4"])]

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
    ["tests/wasm/run.mjs", wasm.toString, "--batch", callsFile.toString]
  if code != 0 then throw (IO.userError s!"{c.name}: node failed ({code}):\n{err}")
  IO.FS.writeFile (outDir / s!"{c.name}.out") got
  if got != want then
    throw (IO.userError s!"{c.name}: output mismatch, {firstDiff got want}")
  IO.println s!"wasm test {c.name}: {c.calls.length} calls ok ({bytes.size} bytes)"
  pure c.calls.length

def cases : List Case :=
  [{ name := "control", mod := controlModule, calls := controlCalls }]

def main : IO Unit := do
  let mut n := 0
  for c in cases do n := n + (← runCase c)
  IO.println s!"wasm tests: {cases.length} modules, {n} calls, all ok"

end WasmTest

#eval WasmTest.main
