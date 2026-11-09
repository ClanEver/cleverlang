import Clever.Flow.IR

/-!
# Clever.Backend.Wasm — Flow (legalized for `.wasm`) → wasm binary

Owner: wasm backend component. A direct binary emitter (no clang), intended to be provable.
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
  deriving Repr, Inhabited

def pageSize : Nat := 65536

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

/-- Encode a module legalized for `Target.wasm` as a wasm 1.0 binary (+ multi-value).

* `bv 32` ↦ `i32`, `bv 64` ↦ `i64`, `ptr` ↦ `i32` (linear memory address);
* one linear memory, exported as `"memory"`; data segments at addresses chosen by the
  emitter; a mutable global stack pointer implements `alloca` (zero-filled), saved and
  restored per call;
* exported functions exported under `export_`; imports from module `"env"`;
* `trap` ↦ `unreachable`; `block`/`loop`/`br`/`brIf` map directly (labels ↦ depths).

Errors if the module was not legalized for `.wasm`. -/
def emitWasm (m : Flow.Module) : Except String ByteArray :=
  if m.target != some .wasm then .error "Wasm backend: module not legalized for target wasm"
  else .error "Wasm backend: not implemented"

/-- Memory layout `emitWasm` uses for `m` (for hosts and tests). -/
def layoutOf (m : Flow.Module) (opts : Options := {}) : Layout :=
  computeLayout opts m.datas

end Clever.Backend.Wasm
