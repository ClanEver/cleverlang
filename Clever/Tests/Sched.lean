import Clever

/-!
# Tests of the scheduler and its validator (SPEC-v2 §6.6)

    lake env lean --run Clever/Tests/Sched.lean

1. The validator rejects, on hand-built regions: a swapped data dependency, a store moved
   past a load of the same address, two guards swapped, a load moved above its bounds
   guard, an item moved across a `Func.hw` call, across an `extern` call and across an
   `assume`, a dropped and a duplicated item, and a changed instruction. It accepts the
   moves the table allows (pure operations past guards, accesses to distinct roots, to
   disjoint offsets of one base, loads of a data segment past a store).
2. The scheduler interleaves two independent chains of equal height, and moves a pure
   operation above a guard but never a load; a region without a multiply is ordered
   highest first.
3. Scheduled and unscheduled hand-built functions agree in the interpreter (results,
   memory, and the reason of the first trap).
4. The validator accepts the scheduler's output for every function of `tests/cases`,
   `examples`, `lib/crypto` and `tests/sched` (the compiler runs it on every compile too).
-/

open Clever Clever.Flow Clever.Flow.Sched

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"FAIL: {msg}")

/-! ## Hand-built functions -/

def u64 (n : Nat) : Operand := .imm .w64 n
def l (i : Nat) : Operand := .local i

/-- Locals 0..39 are 64-bit temps, 40..49 booleans; 100 and 101 are pointer parameters
(`restrict`), 102 a pointer from a data segment, 103 a pointer of unknown root (a slot). -/
def locals : List Local :=
  (List.range 40).map (fun i => { id := i, name := "t", ty := .bv .w64 }) ++
  (List.range 10).map (fun i => { id := 40 + i, name := "b", ty := .bv .w1 }) ++
  [{ id := 100, name := "p", ty := .ptr }, { id := 101, name := "q", ty := .ptr },
   { id := 102, name := "d", ty := .ptr }, { id := 103, name := "s", ty := .ptr, mutable := true }]

def mkFunc (body : List Inst) : Func :=
  { name := "f", params := [100, 101], results := [], locals, body }

def hwF : Func :=
  { name := "hwf", params := [], results := [], locals := [], body := [], hw := some "x" }
def plainF : Func := { name := "g", params := [], results := [], locals := [], body := [] }

def modOf (f : Func) : Module :=
  { funcs := [f, hwF, plainF], imports := [{ name := "ext", params := [], results := [] }],
    datas := [{ name := "tab", bytes := (List.replicate 64 (7 : UInt8)).toArray }],
    sites := #[{}, {}, {}] }

def ld (d : Nat) (p : Nat) (off : Nat := 0) : Inst := .load d .w64 { base := l p, offset := off }
def st (p : Nat) (v : Operand) (off : Nat := 0) : Inst := .store .w64 { base := l p, offset := off } v
def grd (c : Nat) (site : Nat := 0) : Inst := .ite (l c) [.trap .outOfBounds site] []

/-- Does the validator accept `out` as a schedule of `inp`? -/
def accepts (inp out : List Inst) : Bool :=
  let f := mkFunc inp
  (checkFunc (modOf f) f { f with body := out }).isOk

def rejectTests : IO Unit := do
  let count ← IO.mkRef 0
  let t (ok : Bool) (msg : String) : IO Unit := do check ok msg; count.modify (· + 1)
  -- data: 1 := 0 + 1 then 2 := 1 * 3
  let a := Inst.bin 1 .add .w64 (l 0) (u64 1)
  let b := Inst.bin 2 .mul .w64 (l 1) (u64 3)
  let c := Inst.bin 3 .xor .w64 (l 0) (u64 5)
  t (accepts [a, b, c] [a, c, b]) "independent move rejected"
  t (accepts [a, b, c] [c, a, b]) "independent move rejected"
  t (!accepts [a, b, c] [b, a, c]) "swapped data dependency accepted"
  -- write after read
  let r := Inst.bin 4 .add .w64 (l 1) (u64 0)
  let w := Inst.mov 1 (u64 9)
  t (!accepts [a, r, w] [a, w, r]) "write moved above a read accepted"
  -- memory: a store moved past a load of the same address
  let s1 := st 100 (l 0) 8
  let l1 := ld 5 100 8
  t (!accepts [s1, l1] [l1, s1]) "store moved past a load of the same address accepted"
  t (accepts [s1, ld 5 100 16] [ld 5 100 16, s1]) "disjoint offsets of one base rejected"
  t (!accepts [s1, ld 5 100 4] [ld 5 100 4, s1]) "overlapping offsets accepted"
  t (accepts [s1, ld 5 101 8] [ld 5 101 8, s1]) "distinct restrict parameters rejected"
  t (!accepts [s1, ld 5 103 8] [ld 5 103 8, s1]) "unknown root accepted"
  let dl := [Inst.dataAddr 102 "tab", s1, ld 6 102 8]
  t (accepts dl [Inst.dataAddr 102 "tab", ld 6 102 8, s1]) "data segment load past a store rejected"
  -- guards
  let g1 := grd 40 0
  let g2 := grd 41 1
  t (!accepts [g1, g2] [g2, g1]) "two guards swapped accepted"
  t (!accepts [g1, ld 5 100] [ld 5 100, g1]) "load moved above its bounds guard accepted"
  let ad := Inst.addr 6 { base := l 100, offset := 8 }
  t (!accepts [g1, ad] [ad, g1]) "address moved above its bounds guard accepted"
  t (!accepts [g1, s1] [s1, g1]) "store moved above a guard accepted"
  t (!accepts [s1, g1] [g1, s1]) "guard hoisted above a preceding store accepted"
  t (accepts [g1, a] [a, g1]) "pure operation past a guard rejected"
  t (accepts [ld 5 100, g1] [g1, ld 5 100]) "load moved below a guard rejected"
  t (!accepts [g1, .bin 7 .udiv .w64 (l 0) (l 1)] [.bin 7 .udiv .w64 (l 0) (l 1), g1])
    "division moved above a guard accepted"
  t (!accepts [g1, .bin 7 .shl .w64 (l 0) (l 1)] [.bin 7 .shl .w64 (l 0) (l 1), g1])
    "shift by a variable moved above a guard accepted"
  t (!accepts [g1, .bin 7 .shl .w64 (l 0) (u64 64)] [.bin 7 .shl .w64 (l 0) (u64 64), g1])
    "out-of-range immediate shift moved above a guard accepted"
  t (!accepts [g1, .bin 7 .ashr .w64 (l 0) (u64 99)] [.bin 7 .ashr .w64 (l 0) (u64 99), g1])
    "out-of-range immediate ashr moved above a guard accepted"
  t (accepts [g1, .bin 7 .shl .w64 (l 0) (u64 3)] [.bin 7 .shl .w64 (l 0) (u64 3), g1])
    "shift by a constant past a guard rejected"
  -- barriers and calls
  let hw := Inst.call .direct [] "hwf" []
  let ex := Inst.call .extern [] "ext" []
  let pl := Inst.call .direct [] "g" []
  let asm := Inst.assume (l 42) "test"
  t (!accepts [a, hw] [hw, a]) "pure item moved across a hw call accepted"
  t (!accepts [hw, a] [a, hw]) "pure item moved across a hw call accepted"
  t (!accepts [a, ex] [ex, a]) "pure item moved across an extern call accepted"
  t (!accepts [a, asm] [asm, a]) "pure item moved across an assume accepted"
  t (accepts [a, pl] [pl, a]) "pure item past an ordinary call rejected"
  t (!accepts [ld 5 100, pl] [pl, ld 5 100]) "load moved across a call accepted"
  t (!accepts [g1, pl] [pl, g1]) "guard moved below a call accepted"
  -- permutation
  t (!accepts [a, b, c] [a, b]) "dropped item accepted"
  t (!accepts [a, c] [a, c, c]) "duplicated item accepted"
  t (!accepts [a, c] [a, .bin 3 .xor .w64 (l 0) (u64 6)]) "changed item accepted"
  -- units: matched by label, bodies validated
  let u1 := Inst.block "u1" [a, b, .br "u1"]
  t (accepts [u1, c] [c, u1]) "unit move rejected"
  t (!accepts [u1, c] [.block "u1" [b, a, .br "u1"], c]) "bad schedule inside a unit accepted"
  t (!accepts [u1, r] [r, u1]) "unit moved past a reader of its result accepted"
  -- regions end at loops and ites
  t (!accepts [a, .loop "L" [.br "L"], c] [c, .loop "L" [.br "L"], a]) "move across a loop accepted"
  IO.println s!"validator: {← count.get} cases as expected"

/-! ## 2. The scheduler -/

def schedBody (body : List Inst) : List Inst :=
  let f := mkFunc body
  ((schedFunc (modOf f) f).1).body

def schedulerTests : IO Unit := do
  -- two chains of three multiplies: interleaved
  let chainA := [Inst.bin 1 .mul .w64 (l 0) (l 0), .bin 2 .mul .w64 (l 1) (l 1), .bin 3 .mul .w64 (l 2) (l 2)]
  let chainB := [Inst.bin 11 .mul .w64 (l 10) (l 10), .bin 12 .mul .w64 (l 11) (l 11), .bin 13 .mul .w64 (l 12) (l 12)]
  let out := schedBody (chainA ++ chainB)
  check (out == [chainA[0]!, chainB[0]!, chainA[1]!, chainB[1]!, chainA[2]!, chainB[2]!])
    s!"chains not interleaved: {repr out}"
  let f := mkFunc (chainA ++ chainB)
  check (checkFunc (modOf f) f { f with body := out }).isOk "own output rejected"
  -- an order without stalls stays as written
  let flat := [Inst.bin 1 .mul .w64 (l 0) (l 0), .bin 11 .mul .w64 (l 10) (l 10),
    .bin 2 .mul .w64 (l 1) (l 1), .bin 12 .mul .w64 (l 11) (l 11)]
  check (schedBody flat == flat) s!"an interleaved order was changed: {repr (schedBody flat)}"
  -- a stall is filled: the multiply waiting on its operand lets a pure op below a guard
  -- rise, but a load does not rise above its guard
  let body := [.bin 6 .mul .w64 (l 0) (l 0), .bin 7 .mul .w64 (l 6) (l 6), grd 40, ld 5 100,
    .bin 8 .add .w64 (l 1) (l 1)]
  let out := schedBody body
  check (out.idxOf (.bin 8 .add .w64 (l 1) (l 1)) < out.idxOf (.bin 7 .mul .w64 (l 6) (l 6)))
    s!"pure op not hoisted into the stall: {repr out}"
  check (out.idxOf (grd 40) < out.idxOf (ld 5 100)) "load moved above its guard"
  -- without a multiply the region is ordered highest first (`policyOf`): of two chains
  -- written one after the other, the longer one starts, then the two interleave
  let xa := [Inst.bin 1 .xor .w64 (l 0) (l 0), .bin 2 .xor .w64 (l 1) (l 1),
    .bin 3 .xor .w64 (l 2) (l 2)]
  let xb := [Inst.bin 11 .xor .w64 (l 10) (l 10), .bin 12 .xor .w64 (l 11) (l 11),
    .bin 13 .xor .w64 (l 12) (l 12), .bin 14 .xor .w64 (l 13) (l 13)]
  check (policyOf (xa ++ xb).toArray == .height && policyOf (chainA ++ xb).toArray == .issue)
    "policyOf"
  let out := schedBody (xa ++ xb)
  check (out == [xb[0]!, xa[0]!, xb[1]!, xa[1]!, xb[2]!, xa[2]!, xb[3]!])
    s!"multiply-free chains not ordered highest first: {repr out}"
  let f := mkFunc (xa ++ xb)
  check (checkFunc (modOf f) f { f with body := out }).isOk "own height output rejected"
  -- sibling lane units in independent data components keep their inner order (`lane` guard)
  let uA := Inst.block "laneA" [Inst.bin 1 .mul .w64 (l 0) (l 0), .bin 2 .mul .w64 (l 1) (l 1),
    .bin 3 .add .w64 (l 2) (u64 1)]
  let uB := Inst.block "laneB" [Inst.bin 11 .mul .w64 (l 10) (l 10), .bin 12 .mul .w64 (l 11) (l 11),
    .bin 13 .add .w64 (l 12) (u64 1)]
  check (policyOf #[uA, uB] == .issue) "multiply units should use issue policy"
  let outLanes := schedBody [uA, uB]
  check (outLanes == [uA, uB]) s!"sibling lane units unexpectedly reordered: {repr outLanes}"
  IO.println "scheduler: chains interleave, stalls filled, guards respected, height policy, lane units"

/-! ## 3. Interpreter agreement on hand-built functions -/

def interpTests : IO Unit := do
  -- p[0..4] := f(p, q); a guard on a value read from q traps for some inputs
  let body : List Inst :=
    [ ld 0 101 0, ld 1 101 8, .bin 2 .mul .w64 (l 0) (l 0), .bin 3 .mul .w64 (l 1) (l 1),
      st 100 (l 2) 0, .bin 40 .ugt .w64 (l 1) (u64 1000), grd 40 1, st 100 (l 3) 8,
      ld 4 100 0, .bin 5 .add .w64 (l 4) (l 3), st 100 (l 5) 16,
      .bin 41 .eq .w64 (l 0) (u64 7), grd 41 2, st 101 (l 5) 0, .ret [] ]
  let f := mkFunc body
  let g := (schedFunc (modOf f) f).1
  check (g.body != f.body) "nothing was scheduled"
  check (checkFunc (modOf f) f g).isOk "own output rejected"
  let mut n := 0
  for (x, y) in [(3, 5), (7, 5), (3, 2000), (7, 2000), (0, 0)] do
    let mem : ByteArray := (List.range 64).foldl (fun b k =>
      b.push (UInt8.ofNat (if k < 8 then x >>> (8 * k) else if k < 16 then y >>> (8 * (k - 8)) else k)))
      ByteArray.empty
    let args : List Interp.Val := [.ptr 32, .ptr 0]
    let r1 := Interp.callFunc (modOf f) "f" args mem
    let r2 := Interp.callFunc (modOf g) "f" args mem
    let same := match r1, r2 with
      | .ok (.returned a, m1), .ok (.returned b, m2) => a == b && m1 == m2
      | .ok (.trapped a, _), .ok (.trapped b, _) => a == b
      | _, _ => false
    check same s!"scheduled and unscheduled differ on ({x}, {y})"
    n := n + 1
  IO.println s!"interpreter: {n} runs agree (results, memory, trap reason)"

/-! ## 4. Every function of the suite -/

def suiteTests : IO Unit := do
  let mut files : Array System.FilePath := #[]
  for dir in ["tests/cases", "examples", "lib/crypto", "tests/sched"] do
    for e in ← System.FilePath.readDir dir do
      if e.path.extension == some "clvr" || e.path.extension == some "clv" then files := files.push e.path
  let mut nf := 0
  let mut nr := 0
  for p in files.qsort (·.toString < ·.toString) do
    if ← System.FilePath.pathExists (p.withExtension "err") then continue
    let src ← Driver.loadSource p.toString
    let .ok core := Driver.frontend src | continue
    let .ok built := Driver.buildFlow core .c true [] { sched := false }
      | throw (IO.userError s!"FAIL: {p}: C pipeline failed")
    let m := built.module
    for f in m.funcs do
      let (g, log) := schedFunc m f
      match checkFunc m f g with
      | .ok () => pure ()
      | .error e => throw (IO.userError s!"FAIL: {p}: {e}")
      nf := nf + 1
      nr := nr + log.regions
  IO.println s!"suite: the validator accepts {nf} scheduled functions ({nr} reordered regions)"

def main : IO Unit := do
  rejectTests
  schedulerTests
  interpTests
  suiteTests
  IO.println "scheduler tests: ALL OK"
