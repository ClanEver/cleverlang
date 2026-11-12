import Clever.Flow.IR
import Std.Data.HashMap

/-!
# Clever.Backend.Wasm — Flow (legalized for `.wasm`) → wasm binary

Owner: wasm backend component. A direct binary emitter (no clang, no LLVM), small enough to be
audited and, later, proved. Input: a Flow module legalized for `Target.wasm`; output: a wasm
1.0 (MVP) binary that additionally uses **multi-value function results** and nothing else
beyond MVP: no SIMD, no bulk memory, no sign-extension ops, no tail calls, no reference types,
no mutable-global imports/exports, no saturating conversions, no `data count` section. This is
the feature set accepted by Substrate's wasm executor. Check with
`wasm-validate --disable-bulk-memory --disable-sign-extension --disable-mutable-globals
 --disable-saturating-float-to-int --disable-reference-types --disable-simd --disable-tail-call`.

## Wasm ABI of a Clever module

**Value types.** `bv 32` ↦ `i32`, `bv 64` ↦ `i64`, `ptr` ↦ `i32` (linear-memory address).
Legalize has already mapped the source types, so at the wasm boundary:

| Clever type          | wasm                                                            |
|----------------------|-----------------------------------------------------------------|
| `Bool`               | `i32` holding 0 or 1                                            |
| `U8` / `U16` / `U32` | `i32` (zero-extended; callers must pass in-range values)        |
| `U64`                | `i64` (JS: `BigInt`; the bits are read as unsigned)             |
| `U128`               | two `i64` params `(lo, hi)`; a `U128` result is two `i64` results `(lo, hi)` (multi-value) |
| `Unit`               | nothing                                                         |
| aggregate by value, `&T`, `&mut T` | `i32` pointer into the exported memory            |
| aggregate result     | hidden *first* `i32` param (`sret`): destination buffer; no results |

Aggregate layouts are `Core.Ty.sizeOf/alignOf/fieldOffsets` (little-endian, natural alignment,
i.e. the C layout).

**Imports**: each `Flow.Import` becomes a function import `module.name` (module `"env"` by
default). Imports come first in the function index space, then the Flow functions in module
order, then the internal helpers.

**Exports**: every function with `export_ = some n` is exported as `n`; additionally
* `"memory"` — the single linear memory (initial size `Layout.pages`, no maximum);
* `"__heap_base"` — immutable `i32` global: the first address free for the host (argument
  buffers, sret destinations, a host allocator). Memory below it belongs to the module;
* `"__data_end"` — immutable `i32` global: end of the data segments = lowest stack address.

**Memory layout** (bytes; every boundary 16-aligned):
```
0 ........... dataBase     reserved: never touched by the module
dataBase .... dataEnd      data segments (Module.datas in order, each aligned to its `align`)
dataEnd ..... stackTop     shadow stack (Options.stackSize bytes), grows downwards
stackTop = __heap_base ..  host area; the initial memory covers ≥ Options.heapReserve bytes
```
**Stack.** A mutable `i32` global (index 0, *not* exported) is the stack pointer, initialised
to `stackTop`. A function with `alloca`s gets one static frame in which every `alloca` has a
fixed offset (Lower emits allocas only at function start, so this is exactly the per-call
storage). The prologue saves the stack pointer in a local, traps (`unreachable`) if the frame
would extend below `__data_end`, and lowers the stack pointer; every `ret` and the fall-through
end restore it. Each executed `alloca` zero-fills its bytes. Functions without allocas never
touch the stack pointer. A trap does not restore the stack pointer: the host must discard the
instance after a trap (Substrate does) or accept that each trapped call leaks its frames.

**Traps** (`Inst.trap`) are `unreachable`. Division and shifts are emitted raw (Flow
guarantees nonzero divisors and in-range shift amounts; wasm `div_u` would trap anyway).

## Lowering summary
* `block`/`loop`/`ite` ↦ wasm `block`/`loop`/`if` with the empty block type; Flow labels are
  resolved to relative depths. Bodies of functions with results end in `unreachable` (Flow
  never falls off such a function), which keeps validation trivial.
* Comparisons produce `i32` (then `i64.extend_i32_u` if the dst is an `i64` local);
  conditions held in `i64` locals are tested with `i64.ne 0`.
* `load`/`store` of 1/8/16/32 bits use the zero-extending narrow forms (`i32.load8_u`,
  `i64.load32_u`, `i32.store8`, …); `store w1` stores `v & 1`. Addresses: `base + index·scale`
  is computed in `i32` (an `i64` index is wrapped), the constant offset (plus `imm index ·
  scale`) goes into the memarg offset; an access whose constant offset is ≥ 2^32 always
  traps and is emitted as `unreachable` (it only occurs behind an always-taken bounds
  check, see `Flow.Addr`). Alignment hints are the natural alignment.
* `mulhiU` at 32 bits uses one `i64.mul`; at 64 bits it is expanded inline into four
  32×32→64-bit multiplies (in case Legalize kept it).
* `memcpy`/`memset` and alloca zero-fills of at most `Options.inlineMemLimit` bytes are
  unrolled (memcpy loads all chunks into locals before storing, so overlap is fine); bigger
  ones call internal helpers `__clever_memmove` / `__clever_memset` (emitted only if used).
* A `name` custom section carries function names (ignored by executors; `Options.names`).
-/

namespace Clever.Backend.Wasm

open Clever.Flow

/-! ## Options and layout -/

structure Options where
  /-- First address used for data segments (lower addresses are never used). -/
  dataBase : Nat := 1024
  /-- Bytes of shadow stack (rounded up to a multiple of 16). -/
  stackSize : Nat := 65536
  /-- Bytes above `__heap_base` that the initial memory must cover. -/
  heapReserve : Nat := 65536
  /-- `memcpy` / `memset` / alloca zero-fills of at most this many bytes are inlined. -/
  inlineMemLimit : Nat := 64
  /-- Emit the `name` custom section. -/
  names : Bool := true
  deriving Repr, Inhabited

def pageSize : Nat := 65536

/-- The options `emitWasm` uses: the shadow stack is the module's stack limit (SPEC-v3 §2.5:
`@limits(stack = ..)` or the default 1 MiB, the size the C and JS targets use), not the
64 KiB of `Options` (the size the emitter's own unit tests use); deep but bounded call
chains over large values (the curve kit's G2 arithmetic over Fp2, SPEC-v3 §16) need it. -/
def defaultOptions (m : Flow.Module) : Options := { stackSize := max m.limits.stack 65536 }

/-- Round `n` up to a multiple of `a` (`a > 0`). -/
def alignUp (n a : Nat) : Nat := if a == 0 then n else (n + a - 1) / a * a

/-- Placement of data segments and the stack. -/
structure Layout where
  /-- `(segment name, address)`, in module order. -/
  dataAddrs : List (String × Nat)
  dataEnd   : Nat
  stackTop  : Nat
  heapBase  : Nat
  /-- Initial memory size in 64 KiB pages. -/
  pages     : Nat
  deriving Repr, Inhabited

def computeLayout (opts : Options) (datas : List DataSeg) : Layout :=
  let (addrs, end_) := datas.foldl (fun (acc, cur) d =>
    let a := alignUp cur (max d.align 1)
    (acc ++ [(d.name, a)], a + d.bytes.size)) ([], alignUp opts.dataBase 16)
  let dataEnd := alignUp end_ 16
  let stackTop := dataEnd + alignUp opts.stackSize 16
  let pages := max 1 ((stackTop + opts.heapReserve + pageSize - 1) / pageSize)
  { dataAddrs := addrs, dataEnd, stackTop, heapBase := stackTop, pages }

/-! ## Byte encoding -/

/-- wasm value types used by the emitter. -/
inductive ValTy where
  | i32 | i64
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

def ValTy.code : ValTy → UInt8
  | .i32 => 0x7F
  | .i64 => 0x7E

def ValTy.bits : ValTy → Nat
  | .i32 => 32
  | .i64 => 64

instance : ToString ValTy := ⟨fun | .i32 => "i32" | .i64 => "i64"⟩

/-- The wasm type of a Flow value type (`none`: not allowed after wasm legalization). -/
def valTyOf? : VTy → Option ValTy
  | .bv .w32 => some .i32
  | .bv .w64 => some .i64
  | .ptr => some .i32
  | _ => none

namespace Enc

def ulebAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: ulebAux fuel (n / 128)

/-- Unsigned LEB128 (`n + 1` steps of fuel always suffice). -/
def ulebList (n : Nat) : List UInt8 := ulebAux (n + 1) n

def uleb (n : Nat) : ByteArray := ⟨(ulebList n).toArray⟩

def slebAux : Nat → Int → List UInt8
  | 0, _ => []
  | fuel + 1, i =>
    let b := (Int.emod i 128).toNat
    let r := Int.ediv i 128
    if (r == 0 && b < 64) || (r == -1 && b ≥ 64) then [b.toUInt8]
    else (b + 128).toUInt8 :: slebAux fuel r

/-- Signed LEB128 (fuel enough for any `|i| < 2^128`). -/
def slebList (i : Int) : List UInt8 := slebAux 20 i

def sleb (i : Int) : ByteArray := ⟨(slebList i).toArray⟩

/-- The two's-complement signed reading of the low `bits` bits of `n`. -/
def toSigned (bits n : Nat) : Int :=
  let v := n % 2 ^ bits
  if v ≥ 2 ^ (bits - 1) then (v : Int) - ((2 ^ bits : Nat) : Int) else (v : Int)

def byte (b : UInt8) : ByteArray := ByteArray.empty.push b

def name (s : String) : ByteArray := uleb s.utf8ByteSize ++ s.toUTF8

def vec (items : List ByteArray) : ByteArray :=
  items.foldl (· ++ ·) (uleb items.length)

def section_ (id : UInt8) (content : ByteArray) : ByteArray :=
  byte id ++ uleb content.size ++ content

def funcType (ps rs : List ValTy) : ByteArray :=
  byte 0x60 ++ vec (ps.map fun t => byte t.code) ++ vec (rs.map fun t => byte t.code)

/-- Constant expression `i32.const n; end`. -/
def i32ConstExpr (n : Nat) : ByteArray :=
  (byte 0x41 ++ sleb (toSigned 32 n)).push 0x0B

end Enc

/-! ## Opcodes (wasm MVP) -/

namespace Op
def unreachable : UInt8 := 0x00
def block : UInt8 := 0x02
def loop : UInt8 := 0x03
def if_ : UInt8 := 0x04
def else_ : UInt8 := 0x05
def end_ : UInt8 := 0x0B
def br : UInt8 := 0x0C
def brIf : UInt8 := 0x0D
def return_ : UInt8 := 0x0F
def call : UInt8 := 0x10
def select : UInt8 := 0x1B
def localGet : UInt8 := 0x20
def localSet : UInt8 := 0x21
def localTee : UInt8 := 0x22
def globalGet : UInt8 := 0x23
def globalSet : UInt8 := 0x24
def i32Load : UInt8 := 0x28
def i64Load : UInt8 := 0x29
def i32Load8u : UInt8 := 0x2D
def i32Load16u : UInt8 := 0x2F
def i64Load8u : UInt8 := 0x31
def i64Load16u : UInt8 := 0x33
def i64Load32u : UInt8 := 0x35
def i32Store : UInt8 := 0x36
def i64Store : UInt8 := 0x37
def i32Store8 : UInt8 := 0x3A
def i32Store16 : UInt8 := 0x3B
def i64Store8 : UInt8 := 0x3C
def i64Store16 : UInt8 := 0x3D
def i64Store32 : UInt8 := 0x3E
def i32Const : UInt8 := 0x41
def i64Const : UInt8 := 0x42
def i32Eqz : UInt8 := 0x45
def i32LtU : UInt8 := 0x49
def i64Ne : UInt8 := 0x52
def i32Add : UInt8 := 0x6A
def i32Sub : UInt8 := 0x6B
def i32Mul : UInt8 := 0x6C
def i32And : UInt8 := 0x71
def i32Xor : UInt8 := 0x73
def i32Shl : UInt8 := 0x74
def i64Add : UInt8 := 0x7C
def i64Mul : UInt8 := 0x7E
def i64And : UInt8 := 0x83
def i64Xor : UInt8 := 0x85
def i64ShrU : UInt8 := 0x88
def i32WrapI64 : UInt8 := 0xA7
def i64ExtendI32U : UInt8 := 0xAD
def blockTypeEmpty : UInt8 := 0x40

/-- Opcode of a Flow binary op (other than `mulhiU`) at a wasm type. -/
def bin : BinOp → ValTy → Option UInt8
  | .add, .i32 => some 0x6A | .sub, .i32 => some 0x6B | .mul, .i32 => some 0x6C
  | .udiv, .i32 => some 0x6E | .urem, .i32 => some 0x70
  | .and, .i32 => some 0x71 | .or, .i32 => some 0x72 | .xor, .i32 => some 0x73
  | .shl, .i32 => some 0x74 | .lshr, .i32 => some 0x76
  | .rotl, .i32 => some 0x77 | .rotr, .i32 => some 0x78
  | .eq, .i32 => some 0x46 | .ne, .i32 => some 0x47
  | .ult, .i32 => some 0x49 | .ugt, .i32 => some 0x4B
  | .ule, .i32 => some 0x4D | .uge, .i32 => some 0x4F
  | .add, .i64 => some 0x7C | .sub, .i64 => some 0x7D | .mul, .i64 => some 0x7E
  | .udiv, .i64 => some 0x80 | .urem, .i64 => some 0x82
  | .and, .i64 => some 0x83 | .or, .i64 => some 0x84 | .xor, .i64 => some 0x85
  | .shl, .i64 => some 0x86 | .lshr, .i64 => some 0x88
  | .rotl, .i64 => some 0x89 | .rotr, .i64 => some 0x8A
  | .eq, .i64 => some 0x51 | .ne, .i64 => some 0x52
  | .ult, .i64 => some 0x54 | .ugt, .i64 => some 0x56
  | .ule, .i64 => some 0x58 | .uge, .i64 => some 0x5A
  -- signed (SPEC-v2 §2.4); Legalize leaves them only at 32 and 64 bits, and no `mulhiS`
  | .sdiv, .i32 => some 0x6D | .srem, .i32 => some 0x6F | .ashr, .i32 => some 0x75
  | .slt, .i32 => some 0x48 | .sgt, .i32 => some 0x4A
  | .sle, .i32 => some 0x4C | .sge, .i32 => some 0x4E
  | .sdiv, .i64 => some 0x7F | .srem, .i64 => some 0x81 | .ashr, .i64 => some 0x87
  | .slt, .i64 => some 0x53 | .sgt, .i64 => some 0x55
  | .sle, .i64 => some 0x57 | .sge, .i64 => some 0x59
  | .mulhiU, _ | .mulhiS, _ => none

/-- `i64` load of `n` bytes, zero-extending (`n ∈ {1,2,4,8}`). -/
def load64 : Nat → UInt8
  | 1 => i64Load8u | 2 => i64Load16u | 4 => i64Load32u | _ => i64Load

/-- `i64` store of the low `n` bytes (`n ∈ {1,2,4,8}`). -/
def store64 : Nat → UInt8
  | 1 => i64Store8 | 2 => i64Store16 | 4 => i64Store32 | _ => i64Store
end Op

/-! ## Function-body emitter -/

/-- Signature and index of a callable function (import, Flow function or helper). -/
structure Callee where
  idx     : Nat
  params  : List ValTy
  results : List ValTy
  deriving Inhabited

structure ModCtx where
  opts      : Options
  layout    : Layout
  funcs     : Std.HashMap String Callee
  imports   : Std.HashMap String Callee
  memmove?  : Option Nat
  memset?   : Option Nat

/-- The static stack frame of a function with allocas. -/
structure Frame where
  savedIdx : Nat
  fpIdx    : Nat
  offsets  : Std.HashMap LocalId Nat
  size     : Nat
  align    : Nat

structure FnCtx where
  mod     : ModCtx
  name    : String
  locals  : Std.HashMap LocalId (Nat × ValTy)
  results : List ValTy
  frame   : Option Frame

structure St where
  code       : ByteArray := .empty
  /-- Enclosing structured-control frames, innermost first (`none` = an `if`). -/
  labels     : List (Option String) := []
  nextLocal  : Nat
  /-- Locals added by the emitter, declared after the Flow locals. -/
  extra      : Array ValTy := #[]
  pool32     : Array Nat := #[]
  pool64     : Array Nat := #[]

abbrev M := ReaderT FnCtx (StateT St (Except String))

def fail (msg : String) : M α := do
  throw s!"Wasm backend: function `{(← read).name}`: {msg}"

def emitB (b : UInt8) : M Unit := modify fun s => { s with code := s.code.push b }
def emitBytes (bs : ByteArray) : M Unit := modify fun s => { s with code := s.code ++ bs }
def emitU (n : Nat) : M Unit := emitBytes (Enc.uleb n)

def i32Const (n : Nat) : M Unit := do
  emitB Op.i32Const; emitBytes (Enc.sleb (Enc.toSigned 32 n))
def i64Const (n : Nat) : M Unit := do
  emitB Op.i64Const; emitBytes (Enc.sleb (Enc.toSigned 64 n))
def constOf (t : ValTy) (n : Nat) : M Unit :=
  match t with
  | .i32 => i32Const n
  | .i64 => i64Const n

def localGet (i : Nat) : M Unit := do emitB Op.localGet; emitU i
def localSet (i : Nat) : M Unit := do emitB Op.localSet; emitU i
def localTee (i : Nat) : M Unit := do emitB Op.localTee; emitU i
def brTo (depth : Nat) : M Unit := do emitB Op.br; emitU depth
def brIfTo (depth : Nat) : M Unit := do emitB Op.brIf; emitU depth
def beginBlock (op : UInt8) : M Unit := do emitB op; emitB Op.blockTypeEmpty

def memarg (alignLog off : Nat) : M Unit := do
  if off ≥ 2 ^ 32 then fail s!"memory offset {off} does not fit in 32 bits"
  emitU alignLog; emitU off

/-- A load or store `opc` (address and value already pushed) at constant offset `off`. The
effective address `base + off` is computed without wrapping, so an offset ≥ 2^32 is past the
end of any 32-bit memory and the access always traps. Such an access (a constant index past
the end of its array, behind an always-taken bounds check; see `Flow.Addr`) is emitted as
`unreachable`, which traps the same way and leaves the stack polymorphic. -/
def memAccess (opc : UInt8) (alignLog off : Nat) : M Unit := do
  if off ≥ 2 ^ 32 then
    emitB Op.unreachable
  else
    emitB opc; memarg alignLog off

/-- A fresh wasm local (declared after the Flow locals). -/
def newLocal (t : ValTy) : M Nat := do
  let s ← get
  set { s with nextLocal := s.nextLocal + 1, extra := s.extra.push t }
  pure s.nextLocal

def poolOf (s : St) : ValTy → Array Nat
  | .i32 => s.pool32
  | .i64 => s.pool64

/-- Scratch local number `k` of type `t`. Scratch locals are shared by all instructions of a
function: an instruction's expansion uses distinct `k`s and never keeps a value in a scratch
local beyond the instruction. -/
def scratch (t : ValTy) (k : Nat) : M Nat := do
  let have_ := (poolOf (← get) t).size
  for _ in [have_ : k + 1] do
    let i ← newLocal t
    modify fun s => match t with
      | .i32 => { s with pool32 := s.pool32.push i }
      | .i64 => { s with pool64 := s.pool64.push i }
  pure ((poolOf (← get) t)[k]!)

def localInfo (id : LocalId) : M (Nat × ValTy) := do
  match (← read).locals[id]? with
  | some x => pure x
  | none => fail s!"unknown local {id}"

/-- wasm type of an operation at width `w` (only 32 and 64 survive legalization). -/
def wTy (w : W) : M ValTy :=
  match w with
  | .w32 => pure .i32
  | .w64 => pure .i64
  | _ => fail s!"operation at width {w} (module not legalized for wasm?)"

/-- wasm type holding a value of width `w` (≤ 32 bits in `i32`, 64 in `i64`). -/
def holderTy (w : W) : M ValTy :=
  match w with
  | .w128 => fail "128-bit value (module not legalized for wasm?)"
  | .w64 => pure .i64
  | _ => pure .i32

def expectTy (what : String) (actual expected : ValTy) : M Unit := do
  if actual != expected then fail s!"{what} has type {actual}, expected {expected}"

/-- Push operand `o` as a value of type `t`. -/
def emitOperand (t : ValTy) (o : Operand) : M Unit :=
  match o with
  | .local id => do
    let (i, lt) ← localInfo id
    expectTy s!"local {id}" lt t
    localGet i
  | .imm w n => do
    if w.bits > t.bits then fail s!"immediate {n} of width {w} used as {t}"
    constOf t n

/-- The wasm type an operand naturally has. -/
def operandTy (o : Operand) : M ValTy :=
  match o with
  | .local id => return (← localInfo id).2
  | .imm w _ => holderTy w

/-- Push the `i32` truth value of a condition operand (true iff `≠ 0`). -/
def emitCond (o : Operand) : M Unit :=
  match o with
  | .imm _ n => i32Const (if n == 0 then 0 else 1)
  | .local id => do
    let (i, t) ← localInfo id
    localGet i
    if t == .i64 then
      i64Const 0; emitB Op.i64Ne

def isPow2 (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/-- Push `base + index·scale` (an `i32`) and return the constant byte offset still to add. -/
def emitAddrBase (a : Addr) : M Nat := do
  emitOperand .i32 a.base
  match a.index with
  | none => pure a.offset
  | some (.imm _ n) => pure (a.offset + n * a.scale)
  | some (.local id) =>
    if a.scale == 0 then pure a.offset
    else
      let (i, t) ← localInfo id
      localGet i
      if t == .i64 then emitB Op.i32WrapI64
      if a.scale != 1 then
        if isPow2 a.scale then
          i32Const a.scale.log2; emitB Op.i32Shl
        else
          i32Const a.scale; emitB Op.i32Mul
      emitB Op.i32Add
      pure a.offset

/-- Push the full address `a` as an `i32`. -/
def emitAddrFull (a : Addr) : M Unit := do
  let off ← emitAddrBase a
  if off != 0 then
    i32Const off; emitB Op.i32Add

/-- Make the base address of `a` available in a wasm local: returns the local and the
constant offset still to add. A plain `local` base without a runtime index is used directly;
otherwise `base + index·scale` is computed into scratch `i32` local `k`. -/
def addrInLocal (a : Addr) (k : Nat) : M (Nat × Nat) := do
  let constIndex : Option Nat := match a.index with
    | none => some 0
    | some (.imm _ n) => some (n * a.scale)
    | some (.local _) => if a.scale == 0 then some 0 else none
  match a.base, constIndex with
  | .local id, some ci => do
    let (i, t) ← localInfo id
    expectTy s!"address base local {id}" t .i32
    pure (i, a.offset + ci)
  | _, _ => do
    let off ← emitAddrBase a
    let t ← scratch .i32 k
    localSet t
    pure (t, off)

/-- Split `size` bytes into `(offset, width)` chunks of 8, then 4, 2, 1 bytes. -/
def chunks (size : Nat) : List (Nat × Nat) :=
  let n8 := size / 8
  let l8 := (List.range n8).map fun k => (8 * k, 8)
  let o := 8 * n8
  let r := size % 8
  let (l4, o, r) := if r ≥ 4 then ([(o, 4)], o + 4, r - 4) else ([], o, r)
  let (l2, o, r) := if r ≥ 2 then ([(o, 2)], o + 2, r - 2) else ([], o, r)
  let l1 := if r ≥ 1 then [(o, 1)] else []
  l8 ++ l4 ++ l2 ++ l1

/-- `n` copies of byte `b`, as a little-endian number. -/
def bytePattern (b n : Nat) : Nat := (List.range n).foldl (fun acc _ => acc * 256 + b) 0

def callHelper (h? : Option Nat) (what : String) : M Unit := do
  let some h := h? | fail s!"internal: {what} helper not emitted"
  emitB Op.call; emitU h

/-- Fill `size` bytes at `a` with `byte`. -/
def emitMemset (a : Addr) (byte size : Nat) : M Unit := do
  if size == 0 then return
  let ctx ← read
  let b := byte % 256
  if size ≤ ctx.mod.opts.inlineMemLimit then
    let (t, off) ← addrInLocal a 0
    for (o, n) in chunks size do
      localGet t; i64Const (bytePattern b n); memAccess (Op.store64 n) 0 (off + o)
  else
    emitAddrFull a; i32Const b; i32Const size
    callHelper ctx.mod.memset? "memset"

/-- Copy `size` bytes from `s` to `d` (memmove semantics). -/
def emitMemcpy (d s : Addr) (size : Nat) : M Unit := do
  if size == 0 then return
  let ctx ← read
  if size ≤ ctx.mod.opts.inlineMemLimit then
    let (td, dOff) ← addrInLocal d 0
    let (ts, sOff) ← addrInLocal s 1
    let cs := chunks size
    let mut k := 0
    for (o, n) in cs do
      let v ← scratch .i64 k
      localGet ts; memAccess (Op.load64 n) 0 (sOff + o); localSet v
      k := k + 1
    k := 0
    for (o, n) in cs do
      let v ← scratch .i64 k
      localGet td; localGet v; memAccess (Op.store64 n) 0 (dOff + o)
      k := k + 1
  else
    emitAddrFull d; emitAddrFull s; i32Const size
    callHelper ctx.mod.memmove? "memmove"

/-- Push the high 64 bits of the 128-bit product of two `i64` operands. -/
def emitMulhi64 (a b : Operand) : M Unit := do
  let a0 ← scratch .i64 0
  let a1 ← scratch .i64 1
  let b0 ← scratch .i64 2
  let b1 ← scratch .i64 3
  let p01 ← scratch .i64 4
  let p10 ← scratch .i64 5
  let shr32 : M Unit := do i64Const 32; emitB Op.i64ShrU
  let lo32 : M Unit := do i64Const 0xFFFFFFFF; emitB Op.i64And
  let split (o : Operand) (lo hi : Nat) : M Unit := do
    emitOperand .i64 o; localTee lo; shr32; localSet hi
    localGet lo; lo32; localSet lo
  split a a0 a1
  split b b0 b1
  localGet a0; localGet b1; emitB Op.i64Mul; localSet p01
  localGet a1; localGet b0; emitB Op.i64Mul; localSet p10
  -- mid := (a0·b0 >> 32) + lo32(p01) + lo32(p10)   (< 2^34; kept in a0)
  localGet a0; localGet b0; emitB Op.i64Mul; shr32
  localGet p01; lo32; emitB Op.i64Add
  localGet p10; lo32; emitB Op.i64Add
  localSet a0
  -- hi := a1·b1 + (p01 >> 32) + (p10 >> 32) + (mid >> 32)
  localGet a1; localGet b1; emitB Op.i64Mul
  localGet p01; shr32; emitB Op.i64Add
  localGet p10; shr32; emitB Op.i64Add
  localGet a0; shr32; emitB Op.i64Add

def restoreSp : M Unit := do
  if let some fr := (← read).frame then
    localGet fr.savedIdx; emitB Op.globalSet; emitU 0

def labelDepth (l : String) : M Nat := do
  match (← get).labels.findIdx? (· == some l) with
  | some d => pure d
  | none => fail s!"branch to unknown label `{l}`"

def withLabel (l : Option String) (k : M Unit) : M Unit := do
  modify fun s => { s with labels := l :: s.labels }
  k
  modify fun s => { s with labels := s.labels.drop 1 }

def setDst (dst : LocalId) (t : ValTy) : M Unit := do
  let (di, dt) ← localInfo dst
  expectTy s!"destination local {dst}" dt t
  localSet di

mutual
partial def emitBody (is : List Inst) : M Unit := is.forM emitInst

partial def emitInst : Inst → M Unit
  | .bin dst op w a b => do
    let t ← wTy w
    if op == .mulhiU then
      match t with
      | .i32 =>
        emitOperand .i32 a; emitB Op.i64ExtendI32U
        emitOperand .i32 b; emitB Op.i64ExtendI32U
        emitB Op.i64Mul; i64Const 32; emitB Op.i64ShrU; emitB Op.i32WrapI64
      | .i64 => emitMulhi64 a b
      setDst dst t
    else
      let some opc := Op.bin op t | fail s!"no wasm opcode for {op.mnemonic}"
      emitOperand t a; emitOperand t b; emitB opc
      if op.isComparison then
        let (di, dt) ← localInfo dst
        if dt == .i64 then emitB Op.i64ExtendI32U
        localSet di
      else setDst dst t
  | .not dst w a => do
    let t ← wTy w
    emitOperand t a; constOf t (2 ^ t.bits - 1)
    emitB (if t == .i32 then Op.i32Xor else Op.i64Xor)
    setDst dst t
  | .zext dst fromW toW a => do
    if fromW.bits > toW.bits then fail s!"zext from {fromW} to narrower {toW}"
    let st ← holderTy fromW
    let tt ← holderTy toW
    emitOperand st a
    if st == .i32 && tt == .i64 then emitB Op.i64ExtendI32U
    setDst dst tt
  | .trunc dst fromW toW a => do
    if toW.bits > fromW.bits then fail s!"trunc from {fromW} to wider {toW}"
    let st ← holderTy fromW
    let tt ← holderTy toW
    emitOperand st a
    if st == .i64 && tt == .i32 then emitB Op.i32WrapI64
    if toW.bits < fromW.bits && toW.bits < tt.bits then
      constOf tt (2 ^ toW.bits - 1); emitB (if tt == .i32 then Op.i32And else Op.i64And)
    setDst dst tt
  | .sext dst fromW toW a => do
    -- Legalize leaves only `i64.extend_i32_s`
    unless fromW == .w32 && toW == .w64 do fail s!"sext from {fromW} to {toW} (not legalized?)"
    emitOperand .i32 a; emitB 0xAC
    setDst dst .i64
  | .select dst ty c a b => do
    let some t := valTyOf? ty | fail s!"select at type {ty} (not legalized for wasm?)"
    emitOperand t a; emitOperand t b; emitCond c; emitB Op.select
    setDst dst t
  | .mov dst src => do
    let (di, dt) ← localInfo dst
    emitOperand dt src; localSet di
  | .alloca dst size _ => do
    let some fr := (← read).frame | fail "internal: alloca without a frame"
    let some off := fr.offsets[dst]? | fail s!"internal: alloca {dst} not in frame"
    localGet fr.fpIdx
    if off != 0 then
      i32Const off; emitB Op.i32Add
    setDst dst .i32
    emitMemset { base := .local dst } 0 size
  | .dataAddr dst seg => do
    let some a := (← read).mod.layout.dataAddrs.lookup seg
      | fail s!"unknown data segment `{seg}`"
    i32Const a; setDst dst .i32
  | .addr dst a => do
    emitAddrFull a; setDst dst .i32
  | .load dst w a => do
    let (di, dt) ← localInfo dst
    let off ← emitAddrBase a
    let (opc, al) ← match dt, w with
      | .i32, .w1 | .i32, .w8 => pure (Op.i32Load8u, 0)
      -- alignment hint 0 everywhere: v1 accesses have no alignment requirement (IR.lean)
      | .i32, .w16 => pure (Op.i32Load16u, 0)
      | .i32, .w32 => pure (Op.i32Load, 0)
      | .i64, .w1 | .i64, .w8 => pure (Op.i64Load8u, 0)
      | .i64, .w16 => pure (Op.i64Load16u, 0)
      | .i64, .w32 => pure (Op.i64Load32u, 0)
      | .i64, .w64 => pure (Op.i64Load, 0)
      -- a pointer slot (IR.lean): the address is the low half of the 8-byte slot; the
      -- validator admits a 64-bit load into a 32-bit local only for a `ptr`
      | .i32, .w64 => pure (Op.i32Load, 0)
      | _, _ => fail s!"load of width {w} into a local of type {dt}"
    memAccess opc al off; localSet di
  | .store w a v => do
    let vt ← match v with
      | .local _ => operandTy v
      | .imm _ _ => holderTy w
    let off ← emitAddrBase a
    match v with
    | .imm _ n => constOf vt (if w == .w1 then n % 2 else n)
    | .local _ =>
      emitOperand vt v
      if w == .w1 then
        constOf vt 1; emitB (if vt == .i32 then Op.i32And else Op.i64And)
    let (opc, al) ← match vt, w with
      | .i32, .w1 | .i32, .w8 => pure (Op.i32Store8, 0)
      | .i32, .w16 => pure (Op.i32Store16, 0)
      | .i32, .w32 => pure (Op.i32Store, 0)
      | .i64, .w1 | .i64, .w8 => pure (Op.i64Store8, 0)
      | .i64, .w16 => pure (Op.i64Store16, 0)
      | .i64, .w32 => pure (Op.i64Store32, 0)
      | .i64, .w64 => pure (Op.i64Store, 0)
      -- a pointer slot: only a `ptr` passes validation here
      | .i32, .w64 => pure (Op.i32Store, 0)
      | _, _ => fail s!"store of width {w} from a value of type {vt}"
    memAccess opc al off
  | .memcpy d s size => emitMemcpy d s size
  | .memset d byte size => emitMemset d byte size
  | .prim _ p _ =>
    fail (notInReference s!"primitive `{p.name}`")
  | .vload .. | .vstore .. => fail (notInReference "Vec")
  -- an assumption is a licence, not code: the reference emitter does not use it
  | .assume .. => pure ()
  | .par callee ctx count => do
    -- no threads in wasm (v1): the thunk runs the whole index range
    let some c := (← read).mod.funcs[callee]? | fail s!"par over unknown function `{callee}`"
    unless c.params == [.i32, .i64, .i64] && c.results.isEmpty do
      fail s!"par thunk `{callee}` must take (i32, i64, i64)"
    emitOperand .i32 ctx; i64Const 0; emitOperand .i64 count
    emitB Op.call; emitU c.idx
  | .copyBytes d s n => do
    -- the ranges do not overlap, so the memmove helper is a correct memcpy
    emitAddrFull d; emitAddrFull s
    emitOperand .i64 n; emitB Op.i32WrapI64
    callHelper (← read).mod.memmove? "memmove"
  | .fillBytes d b n => do
    emitAddrFull d
    emitOperand .i32 b
    emitOperand .i64 n; emitB Op.i32WrapI64
    callHelper (← read).mod.memset? "memset"
  | .call kind dsts callee args => do
    let ctx ← read
    let (c?, kname) := match kind with
      | .direct => (ctx.mod.funcs[callee]?, "function")
      | .extern => (ctx.mod.imports[callee]?, "import")
    let some c := c? | fail s!"call to unknown {kname} `{callee}`"
    if args.length != c.params.length then
      fail s!"call to `{callee}` with {args.length} arguments, expected {c.params.length}"
    if dsts.length != c.results.length then
      fail s!"call to `{callee}` with {dsts.length} results, expected {c.results.length}"
    for (a, t) in args.zip c.params do emitOperand t a
    emitB Op.call; emitU c.idx
    for (d, t) in (dsts.zip c.results).reverse do setDst d t
  | .halloc .. | .hfree .. => fail (notInReference "heap allocation (SPEC-v3 §2.4)")
  | .trap .. => emitB Op.unreachable
  | .block l body => do
    beginBlock Op.block; withLabel (some l) (emitBody body); emitB Op.end_
  | .loop l body => do
    beginBlock Op.loop; withLabel (some l) (emitBody body); emitB Op.end_
  | .ite c t e => do
    emitCond c
    beginBlock Op.if_
    withLabel none (emitBody t)
    if !e.isEmpty then
      emitB Op.else_
      withLabel none (emitBody e)
    emitB Op.end_
  | .br l => do brTo (← labelDepth l)
  | .brIf c l => do
    emitCond c; brIfTo (← labelDepth l)
  | .ret vals => do
    let rs := (← read).results
    if vals.length != rs.length then
      fail s!"ret with {vals.length} values, function has {rs.length} results"
    for (v, t) in vals.zip rs do emitOperand t v
    restoreSp
    emitB Op.return_
end

/-- Prologue of a function with a frame: check for stack overflow, allocate the frame. -/
def emitPrologue : M Unit := do
  let ctx ← read
  let some fr := ctx.frame | return
  let need := fr.size + (fr.align - 16)
  emitB Op.globalGet; emitU 0; localTee fr.savedIdx
  i32Const (ctx.mod.layout.dataEnd + need); emitB Op.i32LtU
  beginBlock Op.if_; emitB Op.unreachable; emitB Op.end_
  localGet fr.savedIdx; i32Const fr.size; emitB Op.i32Sub
  if fr.align > 16 then
    i32Const (2 ^ 32 - fr.align); emitB Op.i32And
  localTee fr.fpIdx; emitB Op.globalSet; emitU 0

/-- Every `alloca` in a body: `(dst, size, align)`. -/
partial def collectAllocas (is : List Inst) : List (LocalId × Nat × Nat) :=
  is.foldl (fun acc i => acc ++ match i with
    | .alloca d s a => [(d, s, a)]
    | .block _ b => collectAllocas b
    | .loop _ b => collectAllocas b
    | .ite _ t e => collectAllocas t ++ collectAllocas e
    | _ => []) []

/-- Does a body need the memmove / memset helpers? -/
partial def scanMem (lim : Nat) (is : List Inst) : Bool × Bool :=
  is.foldl (fun (mv, ms) i =>
    let (a, b) := match i with
      | .memcpy _ _ n => (decide (n > lim), false)
      | .memset _ _ n => (false, decide (n > lim))
      | .alloca _ n _ => (false, decide (n > lim))
      | .copyBytes .. => (true, false)
      | .fillBytes .. => (false, true)
      | .block _ b => scanMem lim b
      | .loop _ b => scanMem lim b
      | .ite _ t e =>
        let (a1, b1) := scanMem lim t
        let (a2, b2) := scanMem lim e
        (a1 || a2, b1 || b2)
      | _ => (false, false)
    (mv || a, ms || b)) (false, false)

/-- Run-length encoded local declarations. -/
def encodeLocals (ts : List ValTy) : ByteArray :=
  let groups := ts.foldl (fun (acc : List (Nat × ValTy)) t =>
    match acc with
    | (n, t') :: rest => if t == t' then (n + 1, t) :: rest else (1, t) :: acc
    | [] => [(1, t)]) []
  Enc.vec (groups.reverse.map fun (n, t) => (Enc.uleb n).push t.code)

/-- Assemble one code-section entry (size-prefixed). -/
def codeEntry (localTys : List ValTy) (body : ByteArray) : ByteArray :=
  let content := encodeLocals localTys ++ body
  Enc.uleb content.size ++ content

/-- Encode one Flow function as a code-section entry. -/
def emitFunc (mc : ModCtx) (f : Func) : Except String ByteArray := do
  let err {α : Type} (msg : String) : Except String α :=
    .error s!"Wasm backend: function `{f.name}`: {msg}"
  let tyOf (l : Local) : Except String ValTy :=
    match valTyOf? l.ty with
    | some t => pure t
    | none => err s!"local {l.name}#{l.id} has type {l.ty}, unsupported on wasm (not legalized?)"
  let mut map : Std.HashMap LocalId (Nat × ValTy) := {}
  let mut idx := 0
  for p in f.params do
    let some l := f.findLocal? p | err s!"parameter {p} is not declared in locals"
    if map.contains p then err s!"parameter {p} listed twice"
    map := map.insert p (idx, ← tyOf l)
    idx := idx + 1
  let mut declared : Array ValTy := #[]
  for l in f.locals do
    unless map.contains l.id do
      let t ← tyOf l
      map := map.insert l.id (idx, t)
      declared := declared.push t
      idx := idx + 1
  let results ← f.results.mapM fun r => match valTyOf? r with
    | some t => pure t
    | none => err s!"result type {r} unsupported on wasm (not legalized?)"
  -- static frame
  let allocas := collectAllocas f.body
  let mut frame : Option Frame := none
  if !allocas.isEmpty then
    let (offs, end_, al) := allocas.foldl (fun (offs, cur, al) (d, sz, a) =>
      let a := max a 1
      let o := alignUp cur a
      (if offs.contains d then offs else offs.insert d o, o + sz, max al a))
      (({} : Std.HashMap LocalId Nat), 0, 16)
    let al := if isPow2 al then al else 2 ^ (al.log2 + 1)
    frame := some { savedIdx := idx, fpIdx := idx + 1, offsets := offs,
                    size := alignUp end_ 16, align := al }
    declared := (declared.push .i32).push .i32
    idx := idx + 2
  let ctx : FnCtx := { mod := mc, name := f.name, locals := map, results, frame }
  let prog : M Unit := do
    emitPrologue
    emitBody f.body
    if results.isEmpty then restoreSp else emitB Op.unreachable
    emitB Op.end_
  let ((), st) ← (prog.run ctx).run { nextLocal := idx }
  pure (codeEntry (declared.toList ++ st.extra.toList) st.code)

/-! ## Internal helpers (plain wasm, no Flow source) -/

def helperCtx (mc : ModCtx) (name : String) : FnCtx :=
  { mod := mc, name, locals := {}, results := [], frame := none }

def bump (i k : Nat) (add : Bool) : M Unit := do
  localGet i; i32Const k; emitB (if add then Op.i32Add else Op.i32Sub); localSet i

/-- `block { loop { if cond then exit; body; continue } }`. -/
def loopUntil (cond body : M Unit) : M Unit := do
  beginBlock Op.block; beginBlock Op.loop
  cond; brIfTo 1
  body; brTo 0
  emitB Op.end_; emitB Op.end_

/-- `__clever_memmove(dst, src, n)`: forward copy if `dst < src`, else backward; 8-byte
chunks, then bytes. -/
def helperMemmove : M Unit := do
  let nLt8 : M Unit := do localGet 2; i32Const 8; emitB Op.i32LtU
  let nZero : M Unit := do localGet 2; emitB Op.i32Eqz
  localGet 0; localGet 1; emitB Op.i32LtU
  beginBlock Op.if_
  loopUntil nLt8 do
    localGet 0; localGet 1; emitB Op.i64Load; memarg 0 0; emitB Op.i64Store; memarg 0 0
    bump 0 8 true; bump 1 8 true; bump 2 8 false
  loopUntil nZero do
    localGet 0; localGet 1; emitB Op.i32Load8u; memarg 0 0; emitB Op.i32Store8; memarg 0 0
    bump 0 1 true; bump 1 1 true; bump 2 1 false
  emitB Op.else_
  loopUntil nLt8 do
    bump 2 8 false
    localGet 0; localGet 2; emitB Op.i32Add
    localGet 1; localGet 2; emitB Op.i32Add
    emitB Op.i64Load; memarg 0 0; emitB Op.i64Store; memarg 0 0
  loopUntil nZero do
    bump 2 1 false
    localGet 0; localGet 2; emitB Op.i32Add
    localGet 1; localGet 2; emitB Op.i32Add
    emitB Op.i32Load8u; memarg 0 0; emitB Op.i32Store8; memarg 0 0
  emitB Op.end_
  emitB Op.end_

/-- `__clever_memset(dst, byte, n)`. -/
def helperMemset : M Unit := do
  let p ← newLocal .i64
  localGet 1; i32Const 255; emitB Op.i32And; emitB Op.i64ExtendI32U
  i64Const 0x0101010101010101; emitB Op.i64Mul; localSet p
  loopUntil (do localGet 2; i32Const 8; emitB Op.i32LtU) do
    localGet 0; localGet p; emitB Op.i64Store; memarg 0 0
    bump 0 8 true; bump 2 8 false
  loopUntil (do localGet 2; emitB Op.i32Eqz) do
    localGet 0; localGet 1; emitB Op.i32Store8; memarg 0 0
    bump 0 1 true; bump 2 1 false
  emitB Op.end_

def emitHelper (mc : ModCtx) (name : String) (body : M Unit) : Except String ByteArray := do
  let ((), st) ← (body.run (helperCtx mc name)).run { nextLocal := 3 }
  pure (codeEntry st.extra.toList st.code)

/-! ## Module assembly -/

def memmoveName : String := "__clever_memmove"
def memsetName : String := "__clever_memset"

/-- The first name occurring twice, if any. -/
def firstDup? (xs : List String) : Option String :=
  go xs []
where
  go : List String → List String → Option String
    | [], _ => none
    | x :: rest, seen => if seen.contains x then some x else go rest (x :: seen)

/-- Encode a module legalized for `Target.wasm` as a wasm binary (MVP + multi-value), with
explicit options. See the module documentation for the ABI. -/
def emitWasmWith (opts : Options) (m : Flow.Module) : Except String ByteArray := do
  if m.target != some .wasm then throw "Wasm backend: module not legalized for target wasm"
  if let some f := m.recursiveFunc? then
    throw (notInReference s!"recursion (`{f}`)")
  let lay := computeLayout opts m.datas
  if let some d := firstDup? (m.funcs.map (·.name) ++ m.imports.map (·.name)) then
    throw s!"Wasm backend: duplicate function name `{d}`"
  if let some d := firstDup? (m.datas.map (·.name)) then
    throw s!"Wasm backend: duplicate data segment `{d}`"
  let conv (who : String) (ts : List VTy) : Except String (List ValTy) :=
    ts.mapM fun t => match valTyOf? t with
      | some v => pure v
      | none => throw s!"Wasm backend: `{who}`: type {t} unsupported on wasm (not legalized?)"
  -- signatures
  let impSigs ← m.imports.mapM fun i => do
    pure (← conv i.name i.params, ← conv i.name i.results)
  let funSigs ← m.funcs.mapM fun f => do
    pure (← conv f.name f.paramTys, ← conv f.name f.results)
  let nImp := m.imports.length
  let nFun := m.funcs.length
  let (needMove, needSet) := m.funcs.foldl (fun (a, b) f =>
    let (x, y) := scanMem opts.inlineMemLimit f.body
    (a || x, b || y)) (false, false)
  let helpers : List (String × (List ValTy × List ValTy)) :=
    (if needMove then [(memmoveName, ([.i32, .i32, .i32], []))] else []) ++
    (if needSet then [(memsetName, ([.i32, .i32, .i32], []))] else [])
  let helperIdx (n : String) : Option Nat :=
    (helpers.findIdx? (·.1 == n)).map (nImp + nFun + ·)
  let allSigs := impSigs ++ funSigs ++ helpers.map (·.2)
  let types := allSigs.foldl (fun (acc : Array (List ValTy × List ValTy)) s =>
    if acc.contains s then acc else acc.push s) #[]
  let typeIdx (s : List ValTy × List ValTy) : Nat := (types.findIdx? (· == s)).getD 0
  let mut imports : Std.HashMap String Callee := {}
  for (i, k) in m.imports.zipIdx do
    let (ps, rs) := impSigs[k]!
    imports := imports.insert i.name { idx := k, params := ps, results := rs }
  let mut funcs : Std.HashMap String Callee := {}
  for (f, k) in m.funcs.zipIdx do
    let (ps, rs) := funSigs[k]!
    funcs := funcs.insert f.name { idx := nImp + k, params := ps, results := rs }
  let mc : ModCtx := { opts, layout := lay, funcs, imports,
                       memmove? := helperIdx memmoveName, memset? := helperIdx memsetName }
  -- code
  let mut codes : Array ByteArray := #[]
  for f in m.funcs do codes := codes.push (← emitFunc mc f)
  if needMove then codes := codes.push (← emitHelper mc memmoveName helperMemmove)
  if needSet then codes := codes.push (← emitHelper mc memsetName helperMemset)
  -- exports
  let fnExports := m.funcs.zipIdx.filterMap fun (f, k) => f.export_.map (·, nImp + k)
  let allExportNames := fnExports.map (·.1) ++ ["memory", "__heap_base", "__data_end"]
  if let some d := firstDup? allExportNames then throw s!"Wasm backend: duplicate export `{d}`"
  let exportEntries :=
    fnExports.map (fun (n, k) => Enc.name n ++ Enc.byte 0x00 ++ Enc.uleb k) ++
    [Enc.name "memory" ++ Enc.byte 0x02 ++ Enc.uleb 0,
     Enc.name "__heap_base" ++ Enc.byte 0x03 ++ Enc.uleb 1,
     Enc.name "__data_end" ++ Enc.byte 0x03 ++ Enc.uleb 2]
  -- sections
  let typeSec := Enc.section_ 1 (Enc.vec (types.toList.map fun (ps, rs) => Enc.funcType ps rs))
  let importSec := if m.imports.isEmpty then ByteArray.empty else
    Enc.section_ 2 (Enc.vec (m.imports.zipIdx.map fun (i, k) =>
      Enc.name i.module ++ Enc.name i.name ++ Enc.byte 0x00 ++ Enc.uleb (typeIdx impSigs[k]!)))
  let funcSec := Enc.section_ 3 (Enc.vec ((funSigs ++ helpers.map (·.2)).map fun s =>
    Enc.uleb (typeIdx s)))
  let memSec := Enc.section_ 5 (Enc.vec [Enc.byte 0x00 ++ Enc.uleb lay.pages])
  let globalSec := Enc.section_ 6 (Enc.vec [
    Enc.byte ValTy.i32.code ++ Enc.byte 0x01 ++ Enc.i32ConstExpr lay.stackTop,
    Enc.byte ValTy.i32.code ++ Enc.byte 0x00 ++ Enc.i32ConstExpr lay.heapBase,
    Enc.byte ValTy.i32.code ++ Enc.byte 0x00 ++ Enc.i32ConstExpr lay.dataEnd])
  let exportSec := Enc.section_ 7 (Enc.vec exportEntries)
  let codeSec := Enc.section_ 10 (Enc.vec codes.toList)
  let segs := (m.datas.zip lay.dataAddrs).filter fun (d, _) => d.bytes.size > 0
  let dataSec := if segs.isEmpty then ByteArray.empty else
    Enc.section_ 11 (Enc.vec (segs.map fun (d, (_, a)) =>
      Enc.byte 0x00 ++ Enc.i32ConstExpr a ++ Enc.uleb d.bytes.size ++ ⟨d.bytes⟩))
  let fnNames := m.imports.map (·.name) ++ m.funcs.map (·.name) ++ helpers.map (·.1)
  let nameSec := if !opts.names then ByteArray.empty else
    let sub := Enc.vec (fnNames.zipIdx.map fun (n, k) => Enc.uleb k ++ Enc.name n)
    Enc.section_ 0 (Enc.name "name" ++ Enc.byte 0x01 ++ Enc.uleb sub.size ++ sub)
  let header : ByteArray := ⟨#[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]⟩
  pure (header ++ typeSec ++ importSec ++ funcSec ++ memSec ++ globalSec ++ exportSec
    ++ codeSec ++ dataSec ++ nameSec)

/-- Encode a module legalized for `Target.wasm` as a wasm 1.0 binary (+ multi-value results)
with the default `Options`. See the module documentation for the ABI:

* `bv 32` ↦ `i32`, `bv 64` ↦ `i64`, `ptr` ↦ `i32` (linear memory address);
* one linear memory, exported as `"memory"`; data segments from `Options.dataBase`; a mutable
  global stack pointer implements `alloca` (zero-filled), saved and restored per call;
* exported functions exported under `export_`; imports from their module (`"env"`);
* `trap` ↦ `unreachable`; `block`/`loop`/`br`/`brIf` map directly (labels ↦ depths).

Errors if the module was not legalized for `.wasm`. -/
def emitWasm (m : Flow.Module) : Except String ByteArray :=
  emitWasmWith (defaultOptions m) m

/-- Memory layout `emitWasm` uses for `m` (for hosts and tests). -/
def layoutOf (m : Flow.Module) (opts : Options := defaultOptions m) : Layout :=
  computeLayout opts m.datas

end Clever.Backend.Wasm
