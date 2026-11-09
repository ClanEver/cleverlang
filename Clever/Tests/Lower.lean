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
-/

namespace Clever.Tests.LowerTest

open Clever Clever.Flow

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
  | some .ptr => pure ()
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
  | .trap r => pure (.trap r)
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
      | .ptr => [v]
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

#eval show IO Unit from do
  match legalizeTests with
  | .ok log => log.forM IO.println
  | .error e => throw (IO.userError s!"LEGALIZE TEST FAILED: {e}")

end Clever.Tests.LowerTest
