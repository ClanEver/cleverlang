import Clever.Driver

/-! Optimizer safety boundaries and abstract arithmetic checks.
Run: `lake env lean --run Clever/Tests/Optimize.lean`.
The source-level regression corpus is tests/cases/optimizer.{clv,expect}.
-/
open Clever.Flow

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def same (a b : Except String (Interp.Outcome × ByteArray)) : Bool :=
  match a, b with
  | .ok (x, m), .ok (y, n) => x == y && m.data == n.data
  | .error x, .error y => x == y
  | _, _ => false

private def hasAlloca (f : Func) : Bool := f.body.any fun
  | .alloca .. => true
  | _ => false

private def buffer (body : List Inst) : Func := {
  name := "buffer", params := [], results := [.bv .w64]
  locals := [⟨0, "buf", .ptr, false⟩, ⟨1, "value", .bv .w64, false⟩,
    ⟨2, "byte", .bv .w8, false⟩, ⟨3, "index", .bv .w64, false⟩]
  body := .alloca 0 16 8 :: body }

private def memoryTests : IO Unit := do
  let a : Addr := { base := .local 0 }
  let plain := buffer [.store .w64 a (.imm .w64 42), .load 1 .w64 a, .ret [.local 1]]
  let promoted := Optimize.promote plain
  check (!hasAlloca promoted) "fixed buffer was not promoted"
  let raw : Module := { funcs := [plain] }
  let opt : Module := { funcs := [promoted] }
  check (same (Interp.callFunc raw "buffer" [] ByteArray.empty)
    (Interp.callFunc opt "buffer" [] ByteArray.empty)) "promotion changed memory semantics"
  let zero := buffer [.load 1 .w64 a, .ret [.local 1]]
  check (same (Interp.callFunc { funcs := [Optimize.promote zero] } "buffer" [] ByteArray.empty)
    (.ok (.returned [.bv .w64 0], ByteArray.empty))) "zero initialization was lost"
  let mixed := buffer [.store .w64 a (.imm .w64 42), .load 2 .w8 a, .ret [.imm .w64 0]]
  check (hasAlloca (Optimize.promote mixed)) "mixed-width overlap was promoted"
  let partialOverlap := buffer [.store .w64 a (.imm .w64 42),
    .load 2 .w8 { a with offset := 1 }, .ret [.imm .w64 0]]
  check (hasAlloca (Optimize.promote partialOverlap)) "partial overlap was promoted"
  let escape := buffer [.call .extern [] "observe" [.local 0], .ret [.imm .w64 0]]
  check (hasAlloca (Optimize.promote escape)) "escaping pointer was promoted"
  let dynamic := buffer [.mov 3 (.imm .w64 0),
    .load 1 .w64 { a with index := some (.local 3), scale := 8 }, .ret [.local 1]]
  check (hasAlloca (Optimize.promote dynamic)) "dynamic offset was promoted"
  let tooLarge := { plain with body := .alloca 0 512 8 :: plain.body.tail }
  check (hasAlloca (Optimize.promote tooLarge)) "promotion exceeded its size budget"

private def samples (r : Optimize.Range) : List Nat :=
  [r.lo, r.lo + (r.hi - r.lo) / 2, r.hi].eraseDups

private def intervalTests : IO Unit := do
  let mut tested := 0
  for w in [W.w1, .w8, .w16, .w32, .w64, .w128] do
    let ranges : List Optimize.Range :=
      [⟨0, 0⟩, ⟨1, 1⟩, ⟨0, w.mask⟩, ⟨1, w.mask⟩,
       ⟨0, w.mask / 2⟩, ⟨w.mask / 2, w.mask⟩, ⟨w.mask - 1, w.mask⟩,
       ⟨0, min 31 w.mask⟩, ⟨w.mask, w.mask⟩]
    for op in [BinOp.add, .sub, .mul, .mulhiU, .and, .lshr, .shl,
        .udiv, .urem, .ult, .ule, .ugt, .uge, .eq, .ne] do
      if !op.validAt w then continue
      for a in ranges do
        for b in ranges do
          let r := Optimize.resultRange op w a b
          for x in samples a do
            for y in samples b do
              let v := Interp.binNat op w x y
              check (r.lo ≤ v && v ≤ r.hi)
                s!"unsound interval: {w} {op.mnemonic} {repr a} {repr b}: {x}, {y} -> {v}, range {repr r}"
              tested := tested + 1
  IO.println s!"interval samples: {tested} passed"

private def pipelineTests : IO Unit := do
  let src := "export fun f(x: U64): U64 { var a = [0u64; 4]\nfor (i in 0u32 until 4u32) { a[i] = x + i.toU64() }\na[0] + a[3] }"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
  let .ok expanded := Lower.lowerProgram core true | throw (IO.userError "unrolling failed")
  let .ok opt := Optimize.optimize expanded | throw (IO.userError "optimization failed")
  check (!hasAlloca opt.funcs.head!) "pipeline did not expose fixed elements"
  for x in [0, 1, 99, 2^64 - 4, 2^64 - 3, 2^64 - 1] do
    let a := Interp.callFunc raw "f" [.bv .w64 x] ByteArray.empty
    let b := Interp.callFunc opt "f" [.bv .w64 x] ByteArray.empty
    check (same a b) s!"raw/optimized Flow disagreement for {x}"
  let .ok c := Clever.Driver.compileC src false | throw (IO.userError "--no-opt failed")
  check (c.contains 'f') "baseline C missing"

def main : IO Unit := do
  memoryTests
  intervalTests
  pipelineTests
  IO.println "optimizer tests: ALL OK"
