import Clever.Flow.Lower
import Clever.Flow.Legalize

/-!
# Tests for `Flow.Lower` and `Flow.Legalize`

Run with `lake env lean Clever/Tests/Lower.lean` (imported by nothing in the pipeline).

The real interpreter (`Clever/Flow/Interp.lean`) belongs to another component, so this file
carries a small **test-only Flow interpreter** that follows the semantics of `IR.lean`
(exact and relaxed forms, SMT-LIB totals for `udiv/urem/shl/lshr`), and is deliberately strict:
it fails on reads of undefined locals, operands wider than the instruction width, values that
do not fit their destination, out-of-frame memory accesses and non-0/1 booleans in memory.

1. **Legalize**: hand-built Flow functions for every op × width, compared on edge and random
   inputs between the original module and its wasm / wgsl legalization.
2. **Lower**: hand-built Core programs run through Lower (+ `validate none`), compared with
   expected `clever run`-style output; every program is also run legalized for wasm (and wgsl
   where it has no memory) and must give the same output.
-/

namespace Clever.Tests.LowerTest

open Clever Clever.Flow
open Clever.Core (Ty Width Value RecordEnv)

/-! ## Test-only Flow interpreter -/

inductive Sig where
  | next
  | br (l : String)
  | ret (vs : List Nat)
  | trap (r : TrapReason)

structure Mach where
  mem  : ByteArray
  sp   : Nat
  fuel : Nat
  segs : Std.HashMap String Nat := {}

abbrev IM := StateT Mach (Except String)
abbrev FM := StateT (Std.HashMap LocalId Nat) IM

def alignUp (n a : Nat) : Nat := if a == 0 then n else (n + a - 1) / a * a

def growTo (n : Nat) : IM Unit := do
  let s ← get
  if s.mem.size < n then
    set { s with mem := s.mem ++ ByteArray.mk (Array.replicate (n - s.mem.size + 256) 0) }

/-- Bump-allocate zero-filled memory. -/
def allocMem (size align : Nat) : IM Nat := do
  let s ← get
  let p := alignUp s.sp (max align 1)
  growTo (p + size)
  let s ← get
  let mut mem := s.mem
  for k in [0:size] do mem := mem.set! (p + k) 0
  set { s with mem, sp := p + size }
  pure p

def checkRange (p n : Nat) : IM Unit := do
  if p < 16 || p + n > (← get).sp then throw s!"memory access [{p}, {p + n}) out of range"

def readMem (p n : Nat) : IM Nat := do
  checkRange p n
  let mem := (← get).mem
  pure ((List.range n).foldl (fun acc k => acc + (mem.get! (p + k)).toNat * 2 ^ (8 * k)) 0)

def writeMem (p n v : Nat) : IM Unit := do
  checkRange p n
  let s ← get
  let mem := (List.range n).foldl
    (fun m k => m.set! (p + k) (UInt8.ofNat ((v >>> (8 * k)) % 256))) s.mem
  set { s with mem }

def evalBin (op : BinOp) (w : W) (a b : Nat) : Except String Nat := do
  let m := w.modulus
  let n := w.bits
  let bool (c : Bool) : Nat := if c then 1 else 0
  match op with
  | .add => pure ((a + b) % m)
  | .sub => pure ((a + m - b) % m)
  | .mul => pure (a * b % m)
  | .mulhiU => if n > 64 then throw "mulhiU at 128" else pure (a * b / m)
  | .udiv => pure (if b == 0 then m - 1 else a / b)
  | .urem => pure (if b == 0 then a else a % b)
  | .and => pure (a &&& b)
  | .or => pure (a ||| b)
  | .xor => pure (a ^^^ b)
  | .shl => pure (if b ≥ n then 0 else (a <<< b) % m)
  | .lshr => pure (if b ≥ n then 0 else a >>> b)
  | .rotl => let k := b % n; pure (((a <<< k) ||| (a >>> (n - k))) % m)
  | .rotr => let k := b % n; pure (((a >>> k) ||| (a <<< (n - k))) % m)
  | .eq => pure (bool (a == b))
  | .ne => pure (bool (a != b))
  | .ult => pure (bool (a < b))
  | .ule => pure (bool (a ≤ b))
  | .ugt => pure (bool (a > b))
  | .uge => pure (bool (a ≥ b))
  -- signed (SPEC-v2 §2.3), on the two's-complement values; the preconditions are Lower's
  | .sdiv | .srem | .ashr | .slt | .sle | .sgt | .sge | .mulhiS =>
    let sv (x : Nat) : Int := if x < m / 2 then x else (x : Int) - m
    let bits (i : Int) : Nat := (i % (m : Int)).toNat
    match op with
    | .sdiv => if b == 0 then throw "sdiv by 0" else pure (bits ((sv a).tdiv (sv b)))
    | .srem => if b == 0 then throw "srem by 0" else pure (bits ((sv a).tmod (sv b)))
    | .ashr => if b ≥ n then throw "ashr amount" else pure (bits ((sv a) / (2 ^ b : Int)))
    | .slt => pure (bool (sv a < sv b))
    | .sle => pure (bool (sv a ≤ sv b))
    | .sgt => pure (bool (sv a > sv b))
    | .sge => pure (bool (sv a ≥ sv b))
    | _ => if n > 64 then throw "mulhiS at 128" else pure (bits ((sv a * sv b) / (m : Int)))

structure FInfo where
  tys : Std.HashMap LocalId VTy

def tick : FM Unit := do
  let s ← getThe Mach
  if s.fuel == 0 then throw "out of fuel"
  set { s with fuel := s.fuel - 1 }

def opAny (o : Operand) : FM Nat := do
  match o with
  | .imm w n => if n < w.modulus then pure n else throw s!"bad immediate {n} at {w}"
  | .local id =>
    match (← get)[id]? with
    | some v => pure v
    | none => throw s!"read of undefined local {id}"

/-- Operand of an instruction at width `w` (exact typing: a local must be `bv w`). -/
def opW (fi : FInfo) (o : Operand) (w : W) : FM Nat := do
  match o with
  | .imm w' _ =>
    unless w' == w do throw s!"immediate of width {w'} used at {w}"
    opAny o
  | .local id =>
    unless fi.tys[id]? == some (.bv w) do
      throw s!"local {id} of type {fi.tys[id]?.map toString} used at {w}"
    let v ← opAny o
    unless v < w.modulus do throw s!"local {id} holds {v}, too wide for {w}"
    pure v

def setL (fi : FInfo) (d : LocalId) (v : Nat) : FM Unit := do
  match fi.tys[d]? with
  | some (.bv w) => unless v < w.modulus do throw s!"value {v} does not fit local {d} : {w}"
  | some _ => pure ()
  | none => throw s!"write of undeclared local {d}"
  modify fun m => m.insert d v

def addrOf (o : Addr) : FM Nat := do
  let b ← opAny o.base
  let i ← match o.index with
    | some i => opAny i
    | none => pure 0
  pure (b + i * o.scale + o.offset)

mutual
partial def execList (m : Module) (fi : FInfo) (is : List Inst) : FM Sig := do
  match is with
  | [] => pure .next
  | i :: rest =>
    match ← execInst m fi i with
    | .next => execList m fi rest
    | s => pure s

partial def execInst (m : Module) (fi : FInfo) (i : Inst) : FM Sig := do
  tick
  match i with
  | .bin d op w a b =>
    let x ← opW fi a w
    let y ← opW fi b w
    setL fi d (← evalBin op w x y)
    pure .next
  | .not d w a => setL fi d (w.mask - (← opW fi a w)); pure .next
  | .zext d f _ a => setL fi d (← opW fi a f); pure .next
  | .trunc d f t a => setL fi d ((← opW fi a f) % t.modulus); pure .next
  | .select d _ c a b =>
    let cv ← opAny c
    let av ← opAny a
    let bv ← opAny b
    setL fi d (if cv != 0 then av else bv)
    pure .next
  | .mov d s => setL fi d (← opAny s); pure .next
  | .alloca d size al => setL fi d (← allocMem size al); pure .next
  | .dataAddr d seg =>
    match (← getThe Mach).segs[seg]? with
    | some p => setL fi d p; pure .next
    | none => throw s!"unknown segment {seg}"
  | .addr d a => setL fi d (← addrOf a); pure .next
  | .load d w a =>
    let v ← readMem (← addrOf a) w.bytes
    if w == .w1 && v > 1 then throw s!"loaded bool byte {v}"
    setL fi d v
    pure .next
  | .store w a v =>
    let x ← opAny v
    writeMem (← addrOf a) w.bytes (x % w.modulus)
    pure .next
  | .memcpy d s n =>
    let dp ← addrOf d
    let sp ← addrOf s
    let bytes ← (List.range n).mapM fun k => readMem (sp + k) 1
    for (b, k) in bytes.zip (List.range n) do writeMem (dp + k) 1 b
    pure .next
  | .memset d b n =>
    let dp ← addrOf d
    for k in [0:n] do writeMem (dp + k) 1 b
    pure .next
  | .call kind ds callee args =>
    if kind == .extern then throw s!"call of import {callee}"
    let some g := m.findFunc? callee | throw s!"unknown function {callee}"
    let vs ← args.mapM opAny
    match ← (callF m g vs : IM _) with
    | .error r => pure (.trap r)
    | .ok rs =>
      unless rs.length == ds.length do throw "result count"
      for (d, r) in ds.zip rs do setL fi d r
      pure .next
  | .trap r _ => pure (.trap r)
  | .block l b =>
    match ← execList m fi b with
    | .br l' => if l' == l then pure .next else pure (.br l')
    | s => pure s
  | .loop l b =>
    match ← execList m fi b with
    | .br l' => if l' == l then execInst m fi (.loop l b) else pure (.br l')
    | s => pure s
  | .ite c t e =>
    let cv ← opAny c
    execList m fi (if cv != 0 then t else e)
  | .br l => pure (.br l)
  | .brIf c l => if (← opAny c) != 0 then pure (.br l) else pure .next
  | .ret vs => pure (.ret (← vs.mapM opAny))
  | _ => throw "v1 instruction: not modelled by this test interpreter"

partial def callF (m : Module) (f : Func) (args : List Nat) :
    IM (Except TrapReason (List Nat)) := do
  let tys := f.locals.foldl (fun h l => h.insert l.id l.ty) ({} : Std.HashMap LocalId VTy)
  let fi : FInfo := { tys }
  unless args.length == f.params.length do throw s!"{f.name}: argument count"
  let mut ls : Std.HashMap LocalId Nat := {}
  for (p, v) in f.params.zip args do
    match tys[p]? with
    | some (.bv w) => unless v < w.modulus do throw s!"{f.name}: argument {v} too wide"
    | _ => pure ()
    ls := ls.insert p v
  let sp0 := (← get).sp
  let (sig, _) ← (execList m fi f.body).run ls
  modify fun s => { s with sp := sp0 }
  match sig with
  | .ret vs => pure (.ok vs)
  | .next => if f.results.isEmpty then pure (.ok []) else throw s!"{f.name}: fell off the end"
  | .trap r => pure (.error r)
  | .br l => throw s!"{f.name}: br {l} escaped"
end

/-- Memory layout: 16 reserved bytes, data segments, then host buffers and the stack. -/
def initMach (m : Module) (fuel : Nat := 5000000) : Except String Mach := do
  let mut st : Mach := { mem := ByteArray.mk (Array.replicate 16 0), sp := 16, fuel }
  for d in m.datas do
    let (p, st') ← (allocMem d.bytes.size d.align).run st
    let mut mem := st'.mem
    for k in [0:d.bytes.size] do mem := mem.set! (p + k) d.bytes[k]!
    st := { st' with mem, segs := st'.segs.insert d.name p }
  pure st

def runFlow (m : Module) (fn : String) (args : List Nat) :
    Except String (Except TrapReason (List Nat)) := do
  let some f := m.findFunc? fn | throw s!"no function {fn}"
  let st ← initMach m
  let (r, _) ← (callF m f args).run st
  pure r

/-! ## Flattening scalars per target (host side of a legalized module) -/

def flatVal (t : Option Target) (w : W) (n : Nat) : List Nat :=
  match t, w with
  | some .wasm, .w128 => [n % 2 ^ 64, n >>> 64]
  | some .wgsl, .w64 => [n % 2 ^ 32, n >>> 32]
  | _, _ => [n]

def flatCount (t : Option Target) (ty : VTy) : Nat :=
  match t, ty with
  | some .wasm, .bv .w128 => 2
  | some .wgsl, .bv .w64 => 2
  | _, _ => 1

def unflat (t : Option Target) (tys : List VTy) (vs : List Nat) : Except String (List Nat) :=
  match tys, vs with
  | [], [] => pure []
  | ty :: tys, vs =>
    if flatCount t ty == 2 then
      match vs with
      | lo :: hi :: rest => do
        let L := if t == some .wasm then 64 else 32
        pure ((lo + hi * 2 ^ L) :: (← unflat t tys rest))
      | _ => throw "unflat: missing limb"
    else match vs with
      | v :: rest => do pure (v :: (← unflat t tys rest))
      | [] => throw "unflat: missing value"
  | [], _ => throw "unflat: extra values"

/-! ## Deterministic pseudo-random values -/

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `count` values of `bits` bits: edge cases, then values of random bit length. -/
def values (bits : Nat) (seed count : Nat) : List Nat :=
  let m := 2 ^ bits
  let h := bits / 2
  let edges := [0, 1, 2, 3, m - 1, m - 2, 2 ^ (bits - 1), 2 ^ (bits - 1) - 1, 2 ^ h, 2 ^ h - 1,
    2 ^ h + 1, 0x5555555555555555555555555555555555 % m, 0xdeadbeefcafebabe0123456789abcdef % m]
  let edges := edges.filter (· < m)
  let rec go (k s : Nat) (acc : List Nat) : List Nat :=
    match k with
    | 0 => acc
    | k + 1 =>
      let s1 := lcg s
      let s2 := lcg s1
      let s3 := lcg s2
      let len := s1 % (bits + 1)
      let v := (s2 + s3 * 2 ^ 64) % 2 ^ len
      go k s3 (v :: acc)
  edges ++ go count seed []

def pairsOf (xs ys : List Nat) : List (Nat × Nat) :=
  (xs.zip ys) ++ (xs.zip ys.reverse)

/-! ## Legalize: differential tests on hand-built Flow -/

def allW : List W := [.w1, .w8, .w16, .w32, .w64, .w128]

def arithOps : List BinOp :=
  [.add, .sub, .mul, .mulhiU, .udiv, .urem, .and, .or, .xor, .shl, .lshr, .rotl, .rotr]
def cmpOps : List BinOp := [.eq, .ne, .ult, .ule, .ugt, .uge]

def mkFunc (name : String) (params : List VTy) (results : List VTy) (extra : List Local)
    (body : List Inst) : Func :=
  let ps := (List.range params.length).zip params
  { name, params := ps.map (·.1),
    results,
    locals := ps.map (fun (i, t) => { id := i, name := s!"p{i}", ty := t }) ++ extra,
    body }

def tmp (id : Nat) (ty : VTy) (mutable := false) : Local := { id, name := s!"t{id}", ty, mutable }

def resStr : Except TrapReason (List Nat) → String
  | .ok vs => s!"ok {vs}"
  | .error r => s!"trap {r}"

/-- Compare `f` with its legalization for `t` on the given argument lists. -/
def diffOn (t : Target) (m0 : Module) (fn : String) (argss : List (List Nat)) :
    Except String Nat := do
  let m1 ← Legalize.legalize t m0
  Legalize.validate (some .interp) m0
  let some f := m0.findFunc? fn | throw s!"no {fn}"
  let ptys := f.paramTys
  let mut n := 0
  for args in argss do
    let r0 ← runFlow m0 fn args
    let flatArgs := (ptys.zip args).flatMap fun (ty, v) =>
      match ty with
      | .bv w => flatVal (some t) w v
      | _ => [v]
    let r1 ← match ← runFlow m1 fn flatArgs with
      | .ok vs => do pure (.ok (← unflat (some t) f.results vs))
      | .error r => pure (.error r)
    if resStr r0 != resStr r1 then
      throw s!"{t}: `{fn}` differs on {args}: original {resStr r0}, legalized {resStr r1}"
    n := n + 1
  pure n

def binFunc (op : BinOp) (w : W) (immB : Option Nat := none) : Module :=
  let rt : VTy := if op.isComparison then .bv .w1 else .bv w
  let b : Operand := match immB with | some n => .imm w n | none => .local 1
  { funcs := [mkFunc "f" [.bv w, .bv w] [rt] [tmp 2 rt] [.bin 2 op w (.local 0) b, .ret [.local 2]]] }

/-- Comparison used as a condition (`ite`, `brIf`, `select`). -/
def cmpCondFunc (op : BinOp) (w : W) : Module :=
  { funcs := [mkFunc "f" [.bv w, .bv w] [.bv w]
      [tmp 2 (.bv .w1), tmp 3 (.bv w), tmp 4 (.bv .w1), tmp 5 (.bv w) true]
      [ .bin 2 op w (.local 0) (.local 1),
        .select 3 (.bv w) (.local 2) (.local 0) (.local 1),
        .bin 4 .eq .w1 (.local 2) (.imm .w1 0),
        .block "b" [.brIf (.local 4) "b", .mov 5 (.local 3), .ite (.local 2) [.ret [.local 5]] []],
        .ret [.local 1] ] ] }

def argsFor (op : BinOp) (w : W) (seed : Nat) : List (List Nat) :=
  let xs := values w.bits seed 24
  let ys := values w.bits (seed + 77) 24
  let ys := match op with
    | .shl | .lshr => ys.map (· % w.bits) ++ (List.range w.bits)
    | .udiv | .urem => (ys.map fun y => if y == 0 then 1 else y)
    | _ => ys
  (pairsOf xs ys).map fun (a, b) => [a, b]

def targetsFor (w : W) : List Target := if w == .w128 then [.wasm] else [.wasm, .wgsl]

def legalizeTests : Except String (List String) := do
  let mut log : Array String := #[]
  let mut total := 0
  -- binary ops (local and immediate second operand)
  for w in allW do
    for op in arithOps ++ cmpOps do
      if op.validAt w then
        for t in targetsFor w do
          let argss := argsFor op w (w.bits * 31 + op.mnemonic.length)
          total := total + (← diffOn t (binFunc op w) "f" argss)
          let immB := match op with
            | .shl | .lshr => (w.bits * 5 / 8) % w.bits
            | .udiv | .urem => if w == .w1 then 1 else 7
            | _ => w.mask - 2 % w.modulus
          total := total + (← diffOn t (binFunc op w (some immB)) "f"
            ((values w.bits 5 10).map fun a => [a, 0]))
    for op in cmpOps do
      for t in targetsFor w do
        total := total + (← diffOn t (cmpCondFunc op w) "f" (argsFor op w 99))
  -- not, select
  for w in allW do
    for t in targetsFor w do
      let mNot : Module := { funcs := [mkFunc "f" [.bv w] [.bv w] [tmp 1 (.bv w)]
        [.not 1 w (.local 0), .ret [.local 1]]] }
      total := total + (← diffOn t mNot "f" ((values w.bits 3 20).map ([·])))
      -- select whose condition is a value of width w (relaxed condition form)
      let mSel : Module := { funcs := [mkFunc "f" [.bv w, .bv .w64, .bv .w64] [.bv .w64]
        [tmp 3 (.bv .w64)] [.select 3 (.bv .w64) (.local 0) (.local 1) (.local 2),
                            .ret [.local 3]]] }
      if t == .wasm then
        total := total + (← diffOn t mSel "f" ((values w.bits 4 12).map ([·, 11, 22])))
  -- zext / trunc between every pair of widths
  for f in allW do
    for t' in allW do
      for tg in (if f == .w128 || t' == .w128 then [Target.wasm] else [.wasm, .wgsl]) do
        let args := (values f.bits 8 16).map ([·])
        if f.bits ≤ t'.bits then
          let m : Module := { funcs := [mkFunc "f" [.bv f] [.bv t'] [tmp 1 (.bv t')]
            [.zext 1 f t' (.local 0), .ret [.local 1]]] }
          total := total + (← diffOn tg m "f" args)
        if f.bits ≥ t'.bits then
          let m : Module := { funcs := [mkFunc "f" [.bv f] [.bv t'] [tmp 1 (.bv t')]
            [.trunc 1 f t' (.local 0), .ret [.local 1]]] }
          total := total + (← diffOn tg m "f" args)
  -- memory (wasm): store / load through an indexed address, index of every width
  for w in allW do
    for iw in [W.w8, .w16, .w32, .w64, .w128] do
      let m : Module := { funcs := [mkFunc "f" [.bv w, .bv iw] [.bv w]
        [tmp 2 .ptr, tmp 3 (.bv w), tmp 4 (.bv w), tmp 5 .ptr]
        [ .alloca 2 96 16,
          .store w { base := .local 2, index := some (.local 1), scale := w.bytes, offset := 16 }
            (.local 0),
          .addr 5 { base := .local 2, offset := 16 },
          .memcpy { base := .local 2, offset := 64 } { base := .local 5 } 32,
          .load 3 w { base := .local 2, index := some (.local 1), scale := w.bytes,
                      offset := 64 },
          .load 4 w { base := .local 2, offset := 16 },
          .bin 3 .xor w (.local 3) (.local 4),
          .ret [.local 3] ] ] }
      let m := { m with funcs := m.funcs.map fun f =>
        { f with locals := f.locals.map fun l => if l.id == 3 then { l with mutable := true } else l } }
      total := total + (← diffOn .wasm m "f" ((values w.bits 12 10).flatMap fun v => [[v, 0], [v, 1]]))
  -- calls with split parameters and results; a loop with slots at 128 bits
  let g := mkFunc "g" [.bv .w128, .bv .w8, .bv .w1] [.bv .w128] [tmp 3 (.bv .w128), tmp 4 (.bv .w128)]
    [ .zext 3 .w8 .w128 (.local 1), .bin 4 .add .w128 (.local 0) (.local 3),
      .ite (.local 2) [.ret [.local 4]] [.ret [.local 0]] ]
  let f := mkFunc "f" [.bv .w128, .bv .w8] [.bv .w128]
    [tmp 2 (.bv .w128), tmp 3 (.bv .w128) true, tmp 4 (.bv .w128) true, tmp 5 (.bv .w1), tmp 6 (.bv .w1)]
    [ .call .direct [2] "g" [.local 0, .local 1, .imm .w1 1],
      .mov 3 (.imm .w128 0), .mov 4 (.imm .w128 0),
      .block "e" [.loop "l" [
        .bin 5 .uge .w128 (.local 3) (.imm .w128 5), .brIf (.local 5) "e",
        .bin 4 .mul .w128 (.local 4) (.local 2),
        .bin 4 .add .w128 (.local 4) (.local 3),
        .bin 3 .add .w128 (.local 3) (.imm .w128 1), .br "l"]],
      .bin 6 .ult .w128 (.local 4) (.local 2),
      .ite (.local 6) [.ret [.local 2]] [.ret [.local 4]] ]
  total := total + (← diffOn .wasm { funcs := [g, f] } "f"
    ((values 128 21 20).zip (values 8 3 20) |>.map fun (a, b) => [a, b]))
  -- the same at 64 bits for wgsl
  let g64 := mkFunc "g" [.bv .w64, .bv .w8] [.bv .w64] [tmp 2 (.bv .w64), tmp 3 (.bv .w64)]
    [ .zext 2 .w8 .w64 (.local 1), .bin 3 .add .w64 (.local 0) (.local 2), .ret [.local 3] ]
  let f64 := mkFunc "f" [.bv .w64, .bv .w8] [.bv .w64] [tmp 2 (.bv .w64), tmp 3 (.bv .w64)]
    [ .call .direct [2] "g" [.local 0, .local 1], .bin 3 .mulhiU .w64 (.local 2) (.local 0),
      .ret [.local 3] ]
  for t in [Target.wasm, .wgsl] do
    total := total + (← diffOn t { funcs := [g64, f64] } "f"
      ((values 64 9 20).zip (values 8 4 20) |>.map fun (a, b) => [a, b]))
  log := log.push s!"legalize: {total} differential runs agree"
  -- wgsl rejections
  let mPtr : Module := { funcs := [mkFunc "f" [] [] [tmp 0 .ptr] [.alloca 0 8 8, .ret []]] }
  match Legalize.legalize .wgsl mPtr with
  | .ok _ => throw "wgsl accepted a pointer"
  | .error e => log := log.push s!"wgsl rejects memory: {e}"
  match Legalize.legalize .wgsl (binFunc .add .w128) with
  | .ok _ => throw "wgsl accepted 128-bit values"
  | .error e => log := log.push s!"wgsl rejects i128: {e}"
  match Legalize.legalize .c (binFunc .mulhiU .w128) with
  | .ok _ => throw "c accepted mulhiU at 128"
  | .error e => log := log.push s!"c rejects mulhiU 128: {e}"
  pure log.toList

/-! ## Lower: hand-built Core programs -/

section CoreBuild
open Clever.Core

abbrev E := Core.Expr
def tU (w : Width) : Ty := .uint w
def U64 : Ty := .uint .w64
def U32 : Ty := .uint .w32
def U128 : Ty := .uint .w128
def L (w : Width) (n : Nat) : E := .lit (.uint w) n
def L64 (n : Nat) : E := .lit U64 n
def V (t : Ty) (n : String) (m : BorrowMode := .own) : E := .var t n m
def Bin (t : Ty) (op : Core.BinOp) (a b : E) : E := .binary t {} op a b
def letv (n : String) (t : Ty) (e : E) : Core.Stmt := .let {} n t false e
def letm (n : String) (t : Ty) (e : E) : Core.Stmt := .let {} n t true e
def setv (n : String) (t : Ty) (e : E) (m : BorrowMode := .own) : Core.Stmt :=
  .assign {} (.var t n m) e
def blk (t : Ty) (ss : List Core.Stmt) (r : E) : E := .block t ss r
def callE (t : Ty) (f : String) (args : List CallArg) : E := .call t {} f args
def prm (n : String) (t : Ty) (mode : BorrowMode := .own) : Param := { name := n, ty := t, mode }
def fn (n : String) (ps : List Param) (ret : Ty) (body : E) (exp : Bool := false) : Core.Func :=
  { name := n, params := ps, ret, body := some body, isExport := exp }
def arrT (t : Ty) (n : Nat) : Ty := .array t n
def idx (t : Ty) (a : E) (i : E) : E := .index t {} a i true
def pidx (t : Ty) (p : Place) (i : E) : Place := .index t {} p i true
def ret (e : E) : Core.Stmt := .ret {} e
def unitE : E := .unit .unit

def dataP : DataDef := { name := "P", fields := [{ name := "x", ty := U64 },
  { name := "y", ty := U32 }, { name := "b", ty := .bool }] }
def PT : Ty := .record "P"
def fld (t : Ty) (r : E) (name : String) (i : Nat) : E := .field t r "P" name i

end CoreBuild

/-- Test host: run Core function `fn` of `core` in module `m` (lowered, maybe legalized). -/
partial def writeV (env : RecordEnv) (p : Nat) (v : Value) : IM Unit := do
  match v with
  | .bool b => writeMem p 1 (if b then 1 else 0)
  | .uint w n => writeMem p w.bytes n
  | .unit => pure ()
  | .array et xs =>
    let sz := Core.Ty.sizeOf env et
    for (x, k) in xs.zip (List.range xs.length) do writeV env (p + k * sz) x
  | .record r fs =>
    let some d := env.find? r | throw s!"unknown record {r}"
    for (x, o) in fs.zip (Core.fieldOffsets env d) do writeV env (p + o) x
  | _ => throw "slice / tuple values: not modelled by this test host"

partial def readV (env : RecordEnv) (p : Nat) (t : Ty) : IM Value := do
  match t with
  | .bool => do
    let b ← readMem p 1
    if b > 1 then throw s!"bad bool byte {b}"
    pure (.bool (b == 1))
  | .uint w => pure (.uint w (← readMem p w.bytes))
  | .unit => pure .unit
  | .array et n =>
    let sz := Core.Ty.sizeOf env et
    pure (.array et (← (List.range n).mapM fun k => readV env (p + k * sz) et))
  | .record r =>
    let some d := env.find? r | throw s!"unknown record {r}"
    let offs := Core.fieldOffsets env d
    pure (.record r (← (d.fields.zip offs).mapM fun (f, o) => readV env (p + o) f.ty))
  | _ => throw "v1 types: not modelled by this test host"

def runCore (core : Core.Program) (m : Module) (fname : String) (args : List Value) :
    Except String String := do
  let env := core.recordEnv
  let some f := core.findFunc? fname | throw s!"no Core function {fname}"
  let some ff := m.findFunc? fname | throw s!"no Flow function {fname}"
  let t := m.target
  let st ← initMach m
  let act : IM String := do
    let mut flat : Array Nat := #[]
    let mut muts : Array (String × Nat × Ty) := #[]
    let sretBuf ← if f.ret.isAggregate then
        some <$> allocMem (Core.Ty.sizeOf env f.ret) (Core.Ty.alignOf env f.ret)
      else pure none
    if let some b := sretBuf then flat := flat.push b
    for (p, v) in f.params.zip args do
      if p.ty.isUnit then continue
      if p.mode == .own && p.ty.isScalar then
        let n := match v with | .bool b => if b then 1 else 0 | .uint _ n => n | _ => 0
        let w := (Flow.Lower.scalarW? p.ty).getD .w64
        flat := flat ++ (flatVal t w n).toArray
      else
        let buf ← allocMem (Core.Ty.sizeOf env p.ty) (Core.Ty.alignOf env p.ty)
        writeV env buf v
        flat := flat.push buf
        if p.mode == .refMut then muts := muts.push (p.name, buf, p.ty)
    match ← callF m ff flat.toList with
    | .error r => pure s!"trap: {r}"
    | .ok rs =>
      let v ← match sretBuf, Flow.Lower.scalarW? f.ret with
        | some b, _ => readV env b f.ret
        | none, some w =>
          match unflat t [.bv w] rs with
          | .ok [n] => pure (if f.ret.isBool then .bool (n == 1) else .uint (f.ret.width?.getD .w64) n)
          | .ok _ => throw "result count"
          | .error e => throw e
        | none, none => pure .unit
      let mut lines := #[v.render]
      for (n, b, ty) in muts do lines := lines.push s!"{n} = {(← readV env b ty).render}"
      pure ("\n".intercalate lines.toList)
  let (r, _) ← act.run st
  pure r

/-- Lower `core`, validate, run each call on the unlegalized module and on its wasm (and, if it
legalizes, wgsl) versions; all must print `expected`. -/
def checkProgram (name : String) (core : Core.Program)
    (calls : List (String × List Value × String)) : Except String (Nat × Bool) := do
  let m ← Flow.Lower.lowerProgram core
  Legalize.validate none m
  let mi ← Legalize.legalize .interp m
  let mc ← Legalize.legalize .c m
  let mw ← Legalize.legalize .wasm m
  let mg? := (Legalize.legalize .wgsl m).toOption
  let mut n := 0
  for (fname, args, expected) in calls do
    for (tn, mm) in [("flow", m), ("interp", mi), ("c", mc), ("wasm", mw)] ++
        (mg?.map (fun g => [("wgsl", g)])).getD [] do
      let got ← match runCore core mm fname args with
        | .ok s => pure s
        | .error e => throw s!"{name}/{tn}: {fname} {args.map Value.render}: error: {e}"
      if got != expected then
        throw s!"{name}/{tn}: {fname} {args.map Value.render}: expected\n{expected}\ngot\n{got}"
      n := n + 1
  pure (n, mg?.isSome)

section Programs
open Clever.Core

def u (w : Width) (n : Nat) : Value := .uint w n
def u64 (n : Nat) : Value := .uint .w64 n
def vb (b : Bool) : Value := .bool b
def M64 : Nat := 2 ^ 64 - 1

/-- Reference semantics of Core binary ops. -/
def refOp (op : Core.BinOp) (w : Width) (a b : Nat) : String :=
  let m := w.modulus
  let ok (n : Nat) := s!"{n}"
  let bool (c : Bool) := if c then "true" else "false"
  match op with
  | .addChecked => if a + b ≥ m then "trap: overflow" else ok (a + b)
  | .subChecked => if a < b then "trap: overflow" else ok (a - b)
  | .mulChecked => if a * b ≥ m then "trap: overflow" else ok (a * b)
  | .addWrap => ok ((a + b) % m)
  | .subWrap => ok ((a + m - b) % m)
  | .mulWrap => ok (a * b % m)
  | .udivChecked => if b == 0 then "trap: division by zero" else ok (a / b)
  | .uremChecked => if b == 0 then "trap: division by zero" else ok (a % b)
  | .udivNZ => ok (a / b)
  | .uremNZ => ok (a % b)
  | .band => ok (a &&& b)
  | .bor => ok (a ||| b)
  | .bxor => ok (a ^^^ b)
  | .shlChecked => if b ≥ w.bits then "trap: shift amount out of range" else ok ((a <<< b) % m)
  | .lshrChecked => if b ≥ w.bits then "trap: shift amount out of range" else ok (a >>> b)
  | .shlInRange => ok ((a <<< b) % m)
  | .lshrInRange => ok (a >>> b)
  | .eq => bool (a == b) | .ne => bool (a != b) | .ult => bool (a < b)
  | .ule => bool (a ≤ b) | .ugt => bool (a > b) | .uge => bool (a ≥ b)
  -- short-circuit ops, and the signed ops (tested by tests/cases/sgn_*)
  | _ => "n/a"

def coreOps : List Core.BinOp :=
  [.addChecked, .subChecked, .mulChecked, .addWrap, .subWrap, .mulWrap, .udivChecked,
   .uremChecked, .udivNZ, .uremNZ, .band, .bor, .bxor, .shlChecked, .lshrChecked, .shlInRange,
   .lshrInRange, .eq, .ne, .ult, .ule, .ugt, .uge]

/-- Every Core binary op at every width against `refOp`. -/
def opsTest : Except String Nat := do
  let mut total := 0
  for w in Width.all do
    let t := tU w
    let funcs := coreOps.map fun op =>
      let rt := if op.isComparison then Ty.bool else t
      fn s!"op{coreOps.idxOf op}" [prm "a" t, prm "b" t] rt (Bin rt op (V t "a") (V t "b"))
    let core : Program := { funcs }
    let mut calls := #[]
    for op in coreOps do
      let xs := values w.bits (w.bits + 3) 10
      let ys := values w.bits (w.bits + 50) 10
      let ys := match op with
        | .shlInRange | .lshrInRange => ys.map (· % w.bits)
        | .shlChecked | .lshrChecked => ys.map (· % (w.bits + 3) % w.modulus)
        | .udivNZ | .uremNZ => ys.map fun y => if y == 0 then 3 else y
        | _ => ys
      for (a, b) in pairsOf xs ys do
        calls := calls.push (s!"op{coreOps.idxOf op}", [u w a, u w b], refOp op w a b)
    let (n, _) ← checkProgram s!"ops{w.bits}" core calls.toList
    total := total + n
  pure total

def progSum : Program := { funcs := [
  fn "sum" [prm "n" U64] U64 (blk U64
    [letm "s" U64 (L64 0),
     .forRange {} "i" .w64 (L64 0) (V U64 "n")
       [setv "s" U64 (Bin U64 .addChecked (V U64 "s") (V U64 "i"))]]
    (V U64 "s")),
  -- nested loops over U32: Σ_{i<n} Σ_{j<i} 1
  fn "tri" [prm "n" U32] U32 (blk U32
    [letm "c" U32 (L .w32 0),
     .forRange {} "i" .w32 (L .w32 0) (V U32 "n")
       [.forRange {} "j" .w32 (L .w32 0) (V U32 "i")
         [setv "c" U32 (Bin U32 .addChecked (V U32 "c") (L .w32 1))]]]
    (V U32 "c")),
  -- the bound is evaluated once even if the body changes the variable it came from
  fn "bound" [prm "n" U64] U64 (blk U64
    [letm "hi" U64 (V U64 "n"), letm "k" U64 (L64 0),
     .forRange {} "i" .w64 (L64 0) (V U64 "hi")
       [setv "hi" U64 (Bin U64 .addChecked (V U64 "hi") (L64 1)),
        setv "k" U64 (Bin U64 .addChecked (V U64 "k") (L64 1))]]
    (Bin U64 .addChecked (Bin U64 .mulChecked (V U64 "k") (L64 1000)) (V U64 "hi")))] }

def progShort : Program := { funcs := [
  fn "sc" [prm "a" U64, prm "b" U64] .bool
    (Bin .bool .and (Bin .bool .ne (V U64 "a") (L64 0))
      (Bin .bool .ugt (Bin U64 .udivChecked (L64 10) (V U64 "a")) (V U64 "b"))),
  fn "so" [prm "a" U64, prm "b" U64] .bool
    (Bin .bool .or (Bin .bool .eq (V U64 "a") (L64 0))
      (Bin .bool .ugt (Bin U64 .udivChecked (L64 10) (V U64 "a")) (V U64 "b"))),
  fn "notb" [prm "a" .bool, prm "b" .bool] .bool
    (Bin .bool .bxor (.unary .bool .not (V .bool "a")) (Bin .bool .eq (V .bool "a") (V .bool "b"))),
  fn "pick" [prm "c" .bool, prm "a" U64] U64
    (.ite U64 (V .bool "c") (Bin U64 .addChecked (V U64 "a") (L64 1)) (L64 0))] }

def A4 : Ty := arrT U64 4
def progArr : Program := { funcs := [
  fn "arr" [prm "i" U64] U64 (blk U64
    [letm "a" A4 (.arrayLit A4 [L64 1, L64 2, L64 3, L64 4]),
     .assign {} (pidx U64 (.var A4 "a" .own) (V U64 "i"))
       (Bin U64 .addChecked (idx U64 (V A4 "a") (V U64 "i")) (L64 10))]
    (Bin U64 .addChecked (idx U64 (V A4 "a") (L64 0)) (idx U64 (V A4 "a") (V U64 "i")))),
  -- evaluation order: the place (and its bounds check) before the value
  fn "eo" [prm "i" U64, prm "x" U64] U64 (blk U64
    [letm "a" A4 (.arrayRepeat A4 (L64 0) 4),
     .assign {} (pidx U64 (.var A4 "a" .own) (V U64 "i")) (Bin U64 .addChecked (V U64 "x") (L64 1))]
    (idx U64 (V A4 "a") (L64 0))),
  -- index of a narrow type into a long array (no check needed) and a U8 index with a check
  fn "rep" [prm "x" U32, prm "i" (tU .w8)] U32 (blk U32
    [letv "a" (arrT U32 300) (.arrayRepeat (arrT U32 300) (V U32 "x") 300),
     letv "b" (arrT U32 20) (.arrayRepeat (arrT U32 20) (Bin U32 .addChecked (V U32 "x") (L .w32 1)) 20)]
    (Bin U32 .addChecked (idx U32 (V (arrT U32 300) "a") (V (tU .w8) "i"))
      (idx U32 (V (arrT U32 20) "b") (V (tU .w8) "i")))),
  -- nested arrays and assignment through two indices
  fn "nest" [prm "i" U64, prm "j" U64] U32 (blk U32
    [letm "m" (arrT (arrT U32 2) 3) (.arrayRepeat (arrT (arrT U32 2) 3) (.arrayRepeat (arrT U32 2) (L .w32 7) 2) 3),
     .assign {} (pidx U32 (pidx (arrT U32 2) (.var (arrT (arrT U32 2) 3) "m" .own) (V U64 "i")) (V U64 "j")) (L .w32 5)]
    (Bin U32 .addChecked (idx U32 (idx (arrT U32 2) (V (arrT (arrT U32 2) 3) "m") (V U64 "i")) (V U64 "j"))
      (idx U32 (idx (arrT U32 2) (V (arrT (arrT U32 2) 3) "m") (L64 0)) (L64 0)))),
  -- by-value aggregate argument is a copy
  fn "first" [prm "a" (arrT U64 2)] U64 (idx U64 (V (arrT U64 2) "a") (L64 0)),
  fn "byval" [] U64 (blk U64
    [letm "a" (arrT U64 2) (.arrayLit (arrT U64 2) [L64 1, L64 2]),
     letv "r" U64 (callE U64 "first" [.val (V (arrT U64 2) "a")]),
     .assign {} (pidx U64 (.var (arrT U64 2) "a" .own) (L64 0)) (L64 9)]
    (Bin U64 .addChecked (V U64 "r") (idx U64 (V (arrT U64 2) "a") (L64 0)))),
  -- whole-array assignment (copy) and an array of Bools
  fn "copyArr" [prm "a" (arrT .bool 3)] (arrT .bool 3) (blk (arrT .bool 3)
    [letm "b" (arrT .bool 3) (.arrayRepeat (arrT .bool 3) (.boolLit .bool false) 3),
     setv "b" (arrT .bool 3) (V (arrT .bool 3) "a"),
     .assign {} (pidx .bool (.var (arrT .bool 3) "b" .own) (L64 1))
       (.unary .bool .not (idx .bool (V (arrT .bool 3) "b") (L64 1)))]
    (V (arrT .bool 3) "b"))] }

def progRec : Program := { datas := [dataP], funcs := [
  fn "mk" [prm "a" U64, prm "b" U32] PT (.record PT "P" [V U64 "a", V U32 "b", .boolLit .bool true]),
  fn "bump" [prm "p" PT] PT (.record PT "P"
    [Bin U64 .addChecked (fld U64 (V PT "p") "x" 0) (L64 1), fld U32 (V PT "p") "y" 1,
     .unary .bool .not (fld .bool (V PT "p") "b" 2)]),
  fn "getY" [prm "p" PT .ref] U32 (fld U32 (V PT "p" .ref) "y" 1),
  fn "useAll" [prm "a" U64] U64 (blk U64
    [letv "p" PT (callE PT "mk" [.val (V U64 "a"), .val (L .w32 7)]),
     letv "q" PT (callE PT "bump" [.val (V PT "p")])]
    (Bin U64 .addChecked (fld U64 (V PT "q") "x" 0)
      (.cast U64 .zext (callE U32 "getY" [.ref (.var PT "q" .own)])))),
  -- early return of an aggregate, and an aggregate-typed `if`
  fn "early" [prm "c" .bool] PT (blk PT
    [.expr {} (.ite .unit (V .bool "c") (blk .unit [ret (.record PT "P" [L64 1, L .w32 2, .boolLit .bool true])] unitE) unitE)]
    (.record PT "P" [L64 3, L .w32 4, .boolLit .bool false])),
  fn "sel" [prm "c" .bool, prm "a" PT, prm "b" PT] PT (.ite PT (V .bool "c") (V PT "a") (V PT "b")),
  -- record assignment from its own fields (needs a temporary)
  fn "swapish" [prm "a" U64] PT (blk PT
    [letm "r" PT (callE PT "mk" [.val (V U64 "a"), .val (L .w32 9)]),
     setv "r" PT (.record PT "P" [.cast U64 .zext (fld U32 (V PT "r") "y" 1),
                                  .cast U32 .trunc (fld U64 (V PT "r") "x" 0), fld .bool (V PT "r") "b" 2])]
    (V PT "r"))] }

def A3 : Ty := arrT U64 3
def progBorrow : Program := {
  consts := [
    { name := "K", ty := A4, init := .arrayLit A4 [L64 10, L64 20, L64 30, L64 40],
      value := .array U64 [u64 10, u64 20, u64 30, u64 40] },
    { name := "S", ty := U64, init := L64 5, value := u64 5 }],
  funcs := [
  fn "inc" [prm "a" A3 .refMut, prm "i" U64] .unit (blk .unit
    [.assign {} (pidx U64 (.var A3 "a" .refMut) (V U64 "i"))
       (Bin U64 .addChecked (idx U64 (V A3 "a" .refMut) (V U64 "i")) (L64 1))] unitE),
  fn "caller" [] U64 (blk U64
    [letm "a" A3 (.arrayLit A3 [L64 5, L64 6, L64 7]),
     .expr {} (callE .unit "inc" [.refMut (.var A3 "a" .own), .val (L64 1)]),
     .expr {} (callE .unit "inc" [.refMut (.var A3 "a" .own), .val (L64 1)])]
    (idx U64 (V A3 "a") (L64 1))),
  fn "k" [prm "i" U64] U64 (Bin U64 .addChecked (idx U64 (.const A4 "K") (V U64 "i")) (.const U64 "S")),
  fn "ksum" [prm "a" A4 .ref] U64 (Bin U64 .addChecked (idx U64 (V A4 "a" .ref) (L64 0)) (idx U64 (V A4 "a" .ref) (L64 3))),
  fn "rd" [prm "x" U64 .ref] U64 (V U64 "x" .ref),
  fn "kref" [] U64 (Bin U64 .addChecked (callE U64 "ksum" [.ref (.const A4 "K")])
    (callE U64 "rd" [.ref (pidx U64 (.const A4 "K") (L64 2))])),
  fn "sref" [] U64 (callE U64 "rd" [.ref (.const U64 "S")]),
  fn "bumpv" [prm "x" U64 .refMut] .unit (blk .unit
    [setv "x" U64 (Bin U64 .addChecked (V U64 "x" .refMut) (L64 1)) .refMut] unitE),
  fn "twice" [] U64 (blk U64
    [letm "v" U64 (L64 1),
     .expr {} (callE .unit "bumpv" [.refMut (.var U64 "v" .own)]),
     .expr {} (callE .unit "bumpv" [.refMut (.var U64 "v" .own)])]
    (V U64 "v")),
  fn "rt" [prm "a" U64, prm "b" U64] U64 (callE U64 "rd" [.refTemp (Bin U64 .addChecked (V U64 "a") (V U64 "b"))]),
  -- a slot read must be snapshotted before a later operand mutates it
  fn "bumpRet" [prm "x" U64 .refMut] U64 (blk U64
    [setv "x" U64 (Bin U64 .addChecked (V U64 "x" .refMut) (L64 10)) .refMut] (L64 0)),
  fn "hz" [] U64 (blk U64
    [letm "x" U64 (L64 1),
     letv "y" U64 (Bin U64 .addChecked (V U64 "x") (callE U64 "bumpRet" [.refMut (.var U64 "x" .own)]))]
    (Bin U64 .addChecked (Bin U64 .mulChecked (V U64 "y") (L64 100)) (V U64 "x"))),
  -- &mut of an element of a &mut parameter, bounds-checked at the call
  fn "incAt" [prm "a" A3 .refMut, prm "i" U64] .unit (blk .unit
    [.expr {} (callE .unit "bumpv" [.refMut (pidx U64 (.var A3 "a" .refMut) (V U64 "i"))])] unitE)] }

def progMisc : Program := { funcs := [
  fn "mh" [prm "a" U64, prm "b" U64] U64 (.intrinsic U64 .mulHi [V U64 "a", V U64 "b"]),
  fn "mw" [prm "a" U64, prm "b" U64] U128 (.intrinsic U128 .mulWide [V U64 "a", V U64 "b"]),
  fn "mw8" [prm "a" (tU .w8), prm "b" (tU .w8)] (tU .w16) (.intrinsic (tU .w16) .mulWide [V (tU .w8) "a", V (tU .w8) "b"]),
  fn "rl" [prm "a" U64, prm "k" U64] U64 (.intrinsic U64 .rotl [V U64 "a", V U64 "k"]),
  fn "rr" [prm "a" (tU .w16), prm "k" (tU .w16)] (tU .w16) (.intrinsic (tU .w16) .rotr [V (tU .w16) "a", V (tU .w16) "k"]),
  fn "rl128" [prm "a" U128, prm "k" U128] U128 (.intrinsic U128 .rotl [V U128 "a", V U128 "k"]),
  fn "cz" [prm "a" U32] U128 (.cast U128 .zext (V U32 "a")),
  fn "ct" [prm "a" U128] (tU .w8) (.cast (tU .w8) .trunc (V U128 "a")),
  fn "cb" [prm "b" .bool] (tU .w8) (.cast (tU .w8) .boolToUInt (V .bool "b")),
  fn "nt" [prm "a" (tU .w8)] (tU .w8) (.unary (tU .w8) .bnot (V (tU .w8) "a")),
  fn "ur" [prm "c" .bool] U64 (blk U64
    [.expr {} (.ite .unit (V .bool "c") (blk .unit [ret (L64 1)] unitE) (blk .unit [ret (L64 2)] unitE))]
    (.unreachable U64)),
  fn "nothing" [prm "x" U64, prm "u" .unit] .unit (blk .unit [letv "z" .unit unitE, .expr {} (V U64 "x")] unitE),
  fn "neg" [prm "a" U64] U64 (Bin U64 .subChecked (L64 0) (V U64 "a")),
  fn "m128" [prm "a" U128, prm "b" U128] U128 (Bin U128 .mulChecked (V U128 "a") (V U128 "b")),
  fn "d128" [prm "a" U128, prm "b" U128] U128 (Bin U128 .udivChecked (V U128 "a") (V U128 "b")),
  fn "r128" [prm "a" U128, prm "b" U128] U128 (Bin U128 .uremChecked (V U128 "a") (V U128 "b")),
  fn "s128" [prm "a" U128, prm "k" U128] U128 (Bin U128 .shlChecked (V U128 "a") (V U128 "k")),
  -- goldilocks-style reduction with mulHi and a 128-bit accumulation loop
  fn "acc" [prm "n" U64, prm "x" U128] U128 (blk U128
    [letm "s" U128 (.lit U128 0),
     .forRange {} "i" .w64 (L64 0) (V U64 "n")
       [setv "s" U128 (Bin U128 .addWrap (Bin U128 .mulWrap (V U128 "s") (V U128 "x")) (.cast U128 .zext (V U64 "i")))]]
    (V U128 "s"))] }

def progExt : Program := { funcs := [
  { name := "ext", params := [prm "a" U64, prm "r" A4 .ref], ret := A3, body := none, isExtern := true },
  fn "callsExt" [prm "a" U64] U64 (idx U64 (callE A3 "ext" [.val (V U64 "a"), .refTemp (.arrayRepeat A4 (L64 1) 4)]) (L64 0)) true] }

end Programs

open Clever.Core (Program) in
def lowerTests : Except String (List String) := do
  let mut log : Array String := #[]
  let ops ← opsTest
  log := log.push s!"core ops: {ops} runs agree with the reference"
  let progs : List (String × Program × List (String × List Value × String)) := [
    ("sum", progSum, [("sum", [u64 10], "45"), ("sum", [u64 0], "0"), ("tri", [u .w32 6], "15"),
                      ("bound", [u64 4], "4008")]),
    ("short", progShort, [("sc", [u64 0, u64 5], "false"), ("sc", [u64 2, u64 4], "true"),
       ("sc", [u64 2, u64 5], "false"), ("so", [u64 0, u64 5], "true"),
       ("so", [u64 5, u64 5], "false"), ("notb", [vb true, vb true], "true"),
       ("notb", [vb false, vb true], "true"), ("notb", [vb true, vb false], "false"),
       ("pick", [vb true, u64 M64], "trap: overflow"), ("pick", [vb false, u64 M64], "0")]),
    ("arr", progArr, [("arr", [u64 0], "22"), ("arr", [u64 2], "14"),
       ("arr", [u64 4], "trap: index out of bounds"),
       ("eo", [u64 7, u64 M64], "trap: index out of bounds"),
       ("eo", [u64 0, u64 M64], "trap: overflow"), ("eo", [u64 0, u64 4], "5"),
       ("rep", [u .w32 7, u .w8 3], "15"), ("rep", [u .w32 7, u .w8 19], "15"),
       ("rep", [u .w32 7, u .w8 20], "trap: index out of bounds"),
       ("nest", [u64 2, u64 1], "12"), ("nest", [u64 0, u64 0], "10"),
       ("nest", [u64 3, u64 0], "trap: index out of bounds"),
       ("nest", [u64 0, u64 2], "trap: index out of bounds"),
       ("byval", [], "10"),
       ("copyArr", [.array .bool [vb true, vb false, vb true]], "[true, true, true]")]),
    ("rec", progRec, [("mk", [u64 5, u .w32 6], "P(5, 6, true)"),
       ("bump", [.record "P" [u64 1, u .w32 2, vb false]], "P(2, 2, true)"),
       ("bump", [.record "P" [u64 M64, u .w32 2, vb false]], "trap: overflow"),
       ("getY", [.record "P" [u64 1, u .w32 77, vb false]], "77"),
       ("useAll", [u64 10], "18"), ("early", [vb true], "P(1, 2, true)"),
       ("early", [vb false], "P(3, 4, false)"),
       ("sel", [vb false, .record "P" [u64 1, u .w32 2, vb false], .record "P" [u64 3, u .w32 4, vb true]],
         "P(3, 4, true)"),
       ("swapish", [u64 3], "P(9, 3, true)")]),
    ("borrow", progBorrow, [("caller", [], "8"),
       ("inc", [.array U64 [u64 1, u64 2, u64 3], u64 2], "()\na = [1, 2, 4]"),
       ("inc", [.array U64 [u64 1, u64 2, u64 3], u64 3], "trap: index out of bounds"),
       ("k", [u64 3], "45"), ("kref", [], "80"), ("sref", [], "5"), ("twice", [], "3"),
       ("bumpv", [u64 41], "()\nx = 42"), ("rt", [u64 4, u64 5], "9"), ("hz", [], "111"),
       ("incAt", [.array U64 [u64 1, u64 2, u64 3], u64 1], "()\na = [1, 3, 3]"),
       ("incAt", [.array U64 [u64 1, u64 2, u64 3], u64 5], "trap: index out of bounds")]),
    ("misc", progMisc, [("mh", [u64 M64, u64 M64], s!"{M64 - 1}"),
       ("mw", [u64 M64, u64 M64], s!"{M64 * M64}"), ("mw8", [u .w8 255, u .w8 255], "65025"),
       ("rl", [u64 0x8000000000000001, u64 65], "3"), ("rr", [u .w16 1, u .w16 17], "32768"),
       ("rl128", [u .w128 (2 ^ 127 + 1), u .w128 (128 * 5 + 1)], "3"),
       ("cz", [u .w32 0xffffffff], "4294967295"), ("ct", [u .w128 (2 ^ 100 + 0x1ff)], "255"),
       ("cb", [vb true], "1"), ("nt", [u .w8 0x0f], "240"),
       ("ur", [vb true], "1"), ("ur", [vb false], "2"), ("nothing", [u64 3, .unit], "()"),
       ("neg", [u64 0], "0"), ("neg", [u64 1], "trap: overflow"),
       ("m128", [u .w128 (2 ^ 64), u .w128 (2 ^ 64)], "trap: overflow"),
       ("m128", [u .w128 (2 ^ 64), u .w128 (2 ^ 64 - 1)], s!"{2 ^ 128 - 2 ^ 64}"),
       ("m128", [u .w128 0, u .w128 (2 ^ 127)], "0"),
       ("m128", [u .w128 3, u .w128 (2 ^ 127)], "trap: overflow"),
       ("d128", [u .w128 (2 ^ 128 - 1), u .w128 (2 ^ 64 + 3)], s!"{(2 ^ 128 - 1) / (2 ^ 64 + 3)}"),
       ("d128", [u .w128 5, u .w128 0], "trap: division by zero"),
       ("r128", [u .w128 (2 ^ 128 - 1), u .w128 (2 ^ 64 + 3)], s!"{(2 ^ 128 - 1) % (2 ^ 64 + 3)}"),
       ("r128", [u .w128 (2 ^ 127 + 12345), u .w128 (2 ^ 127)], "12345"),
       ("s128", [u .w128 3, u .w128 127], s!"{2 ^ 127}"),
       ("s128", [u .w128 3, u .w128 128], "trap: shift amount out of range"),
       ("acc", [u64 5, u .w128 (2 ^ 40 + 7)],
         s!"{(List.range 5).foldl (fun s i => (s * (2 ^ 40 + 7) + i) % 2 ^ 128) 0}")])]
  for (name, core, calls) in progs do
    let (n, wgsl) ← checkProgram name core calls
    log := log.push s!"{name}: {n} runs ok{if wgsl then " (incl. wgsl)" else ""}"
  -- structure: imports, exports, data segments, sret
  let m ← Flow.Lower.lowerProgram progExt
  Legalize.validate none m
  let some imp := m.findImport? "ext" | throw "ext not an import"
  unless imp.params == [.ptr, .bv .w64, .ptr] && imp.results == [] do
    throw s!"ext import signature {repr imp}"
  let some ce := m.findFunc? "callsExt" | throw "no callsExt"
  unless ce.export_ == some "callsExt" do throw "callsExt not exported"
  let mw ← Legalize.legalize .wasm m
  unless (mw.findImport? "ext").map (·.params) == some [.ptr, .bv .w64, .ptr] do
    throw "wasm import signature"
  let mb ← Flow.Lower.lowerProgram progBorrow
  let some seg := mb.findData? "K" | throw "no data segment K"
  unless seg.bytes.size == 32 && seg.bytes[8]! == 20 && seg.align == 8 do
    throw s!"data segment K: {repr seg}"
  let mr ← Flow.Lower.lowerProgram progRec
  unless (mr.findFunc? "mk").map (fun f => (f.sret, f.results, f.params.length)) == some (true, [], 3) do
    throw "mk should be sret with 3 params"
  log := log.push "structure (imports, exports, data segments, sret): ok"
  pure log.toList

#eval show IO Unit from do
  match legalizeTests with
  | .ok log => log.forM IO.println
  | .error e => throw (IO.userError s!"LEGALIZE TEST FAILED: {e}")

#eval show IO Unit from do
  match lowerTests with
  | .ok log => log.forM IO.println
  | .error e => throw (IO.userError s!"LOWER TEST FAILED: {e}")

end Clever.Tests.LowerTest
