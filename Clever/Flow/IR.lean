/-!
# Clever.Flow.IR — Flow, the structured low-level IR

Produced by `Lower.lowerProgram` (from Core), rewritten by `Legalize.legalize` (per target),
consumed by `Interp` (reference semantics) and the C / wasm / WGSL backends.

## Values
Flow values are **bitvectors** `bv w` with `w ∈ {1, 8, 16, 32, 64, 128}` or **pointers**
`ptr`. There is no signedness: every op says how it interprets bits (all v0 ops are unsigned).
`bv 1` is the boolean type (results of comparisons, conditions of `ite`/`brIf`/`select`);
after legalization a boolean may live in a wider `bv` holding 0 or 1 (see *Typing rules*).
Pointers are opaque addresses into a flat byte-addressed memory; the only pointer arithmetic
is `Addr` (base + index·scale + offset).

## Locals
All values live in function-local variables (`Local`), identified by `LocalId` (a `Nat`,
unique within a function; parameters are locals too). A local with `mutable = false` is a
**temp**: it is written by exactly one instruction (statically), and only read at program
points dominated by that write — i.e. after it within the same `List Inst` or inside nested
bodies that follow. A `mutable = true` local is a **slot**: it may be written many times (by
`mov` or any defining instruction); slots carry values across `ite` branches and loop
iterations. Locals are not addressable; aggregates live in memory (`alloca`).

## Instruction semantics (the interpreter is normative)
Ops mirror SMT-LIB `QF_BV`, all on operands of the instruction's width `w`:
* `add sub mul` — modulo 2^w (`bvadd bvsub bvmul`).
* `mulhiU` — high w bits of the 2w-bit unsigned product. **Only valid for `w.bits ≤ 64`**
  (`mulhiU` at `w128` is ill-formed in every module, so no target needs a 256-bit product).
  Lower implements checked `mul` at w128 without it (e.g. `a ≠ 0 ∧ udiv (mul a b) a ≠ b`, or
  a 64-bit-limb expansion using `mulhiU w64`); Core's `mulHi` is never `U128` (Elab rejects).
* `udiv urem` — unsigned; **backend precondition: divisor ≠ 0**. (Interp, to stay total,
  follows SMT-LIB: `udiv x 0 = 2^w - 1`, `urem x 0 = x`.)
* `and or xor`, unary `not`.
* `shl lshr` — **backend precondition: amount < w** (amount has width w). (Interp: result 0
  when amount ≥ w, as in SMT-LIB.)
* `rotl rotr` — rotate by `amount mod w` (total; no precondition).
* `eq ne ult ule ugt uge` — result 0 or 1 (in a `bv 1` dst, or a wider one; see below).
* `zext` / `trunc` — to a wider / narrower width.
* `select c a b` — `a` if `c ≠ 0` else `b` (both evaluated — they are operands).
Lower guarantees the preconditions by emitting the explicit checks Core demands
(`ult amount w` / `ne divisor 0` then `trap`); for Core's elided forms (`udivNZ`, `shlInRange`,
…) the precondition was proved by Elab and no check is emitted. Legalize must preserve the
preconditions in every rewrite. C and wasm printers may therefore emit raw `/ % << >>`.

## Typing rules (exact and relaxed forms)
Lower emits only the **exact** forms; Legalize may additionally use the **relaxed** forms (and
must, for wasm, since `bv 1/8/16` locals are not allowed there). The interpreter accepts both
in any module, so legalized modules are differentially testable against unlegalized ones.
* `bin dst op w a b` (non-comparison), `not dst w a`: `a b : bv w`, `dst : bv w`.
* `bin dst cmp w a b` (comparison): `a b : bv w`. Exact: `dst : bv 1`. Relaxed: `dst : bv v`
  for any `v`, holding 0 or 1.
* Conditions (`ite c`, `brIf c`, `select c`): exact `c : bv 1`; relaxed `c : bv v` for any
  `v`. In both forms the condition is **true iff `c ≠ 0`**.
* `load dst w a`: reads `w.bytes` bytes. Exact: `dst : bv w`. Relaxed: `dst : bv v` with
  `v.bits ≥ w.bits`, and the loaded value is zero-extended (wasm `i32.load8_u`/`load16_u`,
  `i64.load32_u`; for `w = w1` the byte is 0 or 1 and is loaded as that number).
* `store w a v`: writes `w.bytes` bytes. Exact: `v : bv w`. Relaxed: `v : bv u` with
  `u.bits ≥ w.bits`, and the low `w.bits` bits of `v` are stored (truncation; wasm
  `i32.store8`/`store16`, `i64.store32`). For `w = w1` the stored byte is `v mod 2` (Legalize
  only stores widened booleans that hold 0 or 1, so this is the boolean's value).
* Widened booleans: whenever Legalize widens a `bv 1` local it keeps the value 0 or 1, so
  `and/or/xor/eq/ne` on widened booleans stay correct; it rewrites `not w1 x` to
  `xor x 1` and every `imm .w1 n` operand to an immediate of the wider width.

## Control flow (wasm-style structured control)
* `block l body` — `br l` inside jumps to just **after** the block.
* `loop l body` — `br l` inside jumps back to the **start** of the loop; falling off the end
  of `body` exits the loop.
* `ite c thenB elseB` — two-armed conditional.
* `br l` / `brIf c l` — `l` must name an enclosing `block` or `loop`.
* `ret vals` — return from the function (`vals` match `Func.results`).
* `trap r` — abort execution (C: `__builtin_trap()`, wasm: `unreachable`).
Falling off the end of a function body is only allowed when `results = []`.
Labels are `String`s, unique within a function (the wasm emitter converts them to depths;
the C printer to `goto` labels).

## Memory
Flat, byte-addressed, little-endian. Three kinds of storage:
* `alloca dst size align` — fresh stack memory owned by the current call, **zero-filled**,
  freed when the function returns. Lower emits all allocas at the start of the function body
  (never inside loops), so stack use per call is static.
* data segments (`Module.datas`), read-only, address obtained with `dataAddr`.
* memory reachable through pointer parameters (borrows / by-value aggregates, see ABI).
`load w addr` / `store w addr v` access `w/8` bytes (`bv 1` occupies one byte holding 0 or 1;
loading a `bv 1` reads that byte and it must be 0 or 1). All Lower-generated accesses are
naturally aligned (layouts from `Core.Ty.sizeOf/alignOf`), so backends may assume alignment
`min(w/8, 16)`. `memcpy dst src size` has memmove semantics (overlap allowed);
`memset dst byte size` fills bytes.

## Calling convention (Lower ⇄ backends)
* Scalar params/results: one `bv w` each (`Bool` → `bv 1`, `Unit` → no value at all).
* Aggregate (array/record) **by-value parameter**: a `ptr` to a caller-owned copy (the caller
  `alloca`s and `memcpy`s; the callee may read and write it freely).
* `&T` / `&mut T` parameter: a `ptr` to the caller's storage.
* Aggregate **result**: the function gets an extra *first* parameter `ptr` (the destination,
  allocated by the caller) and returns nothing; `Func.sret = true` records this.
* Multiple results (`List VTy`) are allowed so legalized code can return value pairs (e.g.
  wasm i128 → two i64, via wasm multi-value). Lower itself produces at most one result.

## Targets
`Target` says which instruction subset a legalized module uses (`Target.supports`):
* `c` — everything (C uses `unsigned __int128`, `_Bool`/`uint8_t` for `bv 1`); exact forms
  only (`legalize .c` is the identity). Since `mulhiU` is never at w128, the C printer needs
  no 256-bit helper (`mulhiU w64` prints via `unsigned __int128`).
* `wasm` — only `bv 32`, `bv 64` and `ptr` (= i32) values: `bv 1/8/16` are widened to
  `bv 32` (with masking where needed), `bv 128` split into `(lo, hi) : bv 64` pairs, `mulhiU`
  at 64 bits expanded to 32-bit-half multiplies, `rotl/rotr` kept (wasm has them).
  Comparisons write a `bv 32` dst and conditions are `bv 32` (relaxed forms above).
  Loads/stores of width 1/8/16 stay narrow in memory and use the relaxed forms with a `bv 32`
  value (wasm `i32.load8_u`, `i32.store8`, etc.). `Inst.bin/not/zext/trunc` at widths 1/8/16
  do not appear (Legalize rewrites them at 32 bits with masking).
* `wgsl` — only `bv 32` and `bv 1` (`bool`); 64/128-bit split into 32-bit limbs; no `ptr`
  params except to kernel buffers (later).
* `interp` — everything; `legalize .interp` is the identity.
-/

namespace Clever.Flow

/-- Bitvector widths. -/
inductive W where
  | w1 | w8 | w16 | w32 | w64 | w128
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable, Ord

namespace W

def bits : W → Nat
  | .w1 => 1 | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

/-- Bytes occupied in memory (`w1` takes one byte). -/
def bytes : W → Nat
  | .w1 => 1 | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8 | .w128 => 16

def ofBits? : Nat → Option W
  | 1 => some .w1 | 8 => some .w8 | 16 => some .w16 | 32 => some .w32 | 64 => some .w64
  | 128 => some .w128 | _ => none

def modulus (w : W) : Nat := 2 ^ w.bits
def mask (w : W) : Nat := w.modulus - 1
def wrap (w : W) (n : Nat) : Nat := n % w.modulus

instance : ToString W := ⟨fun w => s!"i{w.bits}"⟩

end W

/-- Types of Flow values. -/
inductive VTy where
  | bv (w : W)
  | ptr
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

instance : ToString VTy := ⟨fun | .bv w => toString w | .ptr => "ptr"⟩

def VTy.i1 : VTy := .bv .w1
def VTy.i32 : VTy := .bv .w32
def VTy.i64 : VTy := .bv .w64

/-- Local variable identifier (unique within a function). -/
abbrev LocalId := Nat

/-- A local: parameter, temp (`mutable = false`, single static write) or slot (`mutable`). -/
structure Local where
  id      : LocalId
  /-- Debug name (source variable name or `t17`); not necessarily unique; backends that print
  names should combine it with `id`. -/
  name    : String
  ty      : VTy
  mutable : Bool := false
  deriving Repr, BEq, Inhabited

/-- Instruction operands. -/
inductive Operand where
  | local (id : LocalId)
  /-- Immediate bitvector constant; `value < 2^w`. -/
  | imm (w : W) (value : Nat)
  deriving Repr, BEq, Inhabited

def Operand.true_ : Operand := .imm .w1 1
def Operand.false_ : Operand := .imm .w1 0

/-- Binary ops (see module doc for exact semantics). -/
inductive BinOp where
  | add | sub | mul | mulhiU
  | udiv | urem
  | and | or | xor
  | shl | lshr | rotl | rotr
  | eq | ne | ult | ule | ugt | uge
  deriving Repr, BEq, Inhabited, DecidableEq

namespace BinOp

/-- Comparisons produce `bv 1`; everything else produces `bv w`. -/
def isComparison : BinOp → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | _ => false

/-- Widths at which the op is well formed (`mulhiU` only up to 64 bits). -/
def validAt : BinOp → W → Bool
  | .mulhiU, w => w.bits ≤ 64
  | _, _ => true

/-- Textual mnemonic (used by `Flow` pretty-printers and C comments). -/
def mnemonic : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .mulhiU => "mulhi_u"
  | .udiv => "udiv" | .urem => "urem" | .and => "and" | .or => "or" | .xor => "xor"
  | .shl => "shl" | .lshr => "lshr" | .rotl => "rotl" | .rotr => "rotr"
  | .eq => "eq" | .ne => "ne" | .ult => "ult" | .ule => "ule" | .ugt => "ugt" | .uge => "uge"

end BinOp

/-- Why execution aborted. All traps behave identically on real targets (`abort`); the reason
is reported by the interpreter and used by differential tests ("traps" vs "returns"). -/
inductive TrapReason where
  | overflow
  | divByZero
  | outOfBounds
  | badShift
  /-- Control reached a point proved unreachable (Core `Expr.unreachable`, e.g. the tail of
  a non-unit function whose every path returns). -/
  | unreachable
  deriving Repr, BEq, Inhabited, DecidableEq

def TrapReason.toString : TrapReason → String
  | .overflow => "overflow" | .divByZero => "division by zero"
  | .outOfBounds => "index out of bounds" | .badShift => "shift amount out of range"
  | .unreachable => "unreachable"

instance : ToString TrapReason := ⟨TrapReason.toString⟩

/-- A memory address: `base + zext(index) * scale + offset` (bytes). `base` is a `ptr`
operand; `index`, if present, is a `bv` operand.

Every access that executes is in bounds: Lower emits the bounds check before it, so on any
run that reaches the access, `index * scale + offset` lies inside the object. An access that
can never execute may still carry any constant, e.g. a constant out-of-range index behind
its always-taken check (`a[1 << 61]`: Elab only elides checks that cannot fail, and the
dead access after the `trap` stays). Backends therefore must not assume that an `imm` index
times `scale`, plus `offset`, fits their address encoding; they must emit valid code for
any value (C: the folded constant is taken modulo 2^64, as `size_t` index arithmetic
computes it at run time; wasm: a constant offset ≥ 2^32 cannot be a memarg, and the access
always traps there, so it is emitted as `unreachable`). -/
structure Addr where
  base   : Operand
  index  : Option Operand := none
  scale  : Nat := 0
  offset : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Direct call to a function of this module, or to an import. -/
inductive CallKind where
  | direct | extern
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Flow instructions. `dst` is always a local of the instruction's result type. -/
inductive Inst where
  /-- `dst := op_w a b` (`dst : bv 1` for comparisons, `bv w` otherwise; relaxed comparison
  dst see *Typing rules*). `mulhiU` requires `w.bits ≤ 64`. -/
  | bin (dst : LocalId) (op : BinOp) (w : W) (a b : Operand)
  /-- `dst := ~a` (bitwise not at width `w`). -/
  | not (dst : LocalId) (w : W) (a : Operand)
  /-- `dst := zext_{to} a` where `a : bv from`, `from.bits ≤ to.bits`. -/
  | zext (dst : LocalId) (fromW toW : W) (a : Operand)
  /-- `dst := trunc_{to} a` (low `to` bits), `to.bits ≤ from.bits`. -/
  | trunc (dst : LocalId) (fromW toW : W) (a : Operand)
  /-- `dst := c ≠ 0 ? a : b` (`a b dst : ty`). -/
  | select (dst : LocalId) (ty : VTy) (c a b : Operand)
  /-- `dst := src` (copy; the usual way to write a slot). -/
  | mov (dst : LocalId) (src : Operand)
  /-- `dst : ptr` := fresh zero-filled stack memory of `size` bytes, aligned to `align`. -/
  | alloca (dst : LocalId) (size : Nat) (align : Nat)
  /-- `dst : ptr` := start address of data segment `seg`. -/
  | dataAddr (dst : LocalId) (seg : String)
  /-- `dst : ptr` := the address `a` (pointer arithmetic, e.g. for `&mut a[i]` sub-borrows). -/
  | addr (dst : LocalId) (a : Addr)
  /-- `dst` := memory at `a` (`w.bytes` bytes, little-endian). Exact: `dst : bv w`; relaxed:
  a wider `dst`, zero-extended (see *Typing rules*). -/
  | load (dst : LocalId) (w : W) (a : Addr)
  /-- memory at `a` := `v` (`w.bytes` bytes). Exact: `v : bv w`; relaxed: a wider `v`,
  truncated to its low `w.bits` bits (see *Typing rules*). -/
  | store (w : W) (a : Addr) (v : Operand)
  /-- Copy `size` bytes from `src` to `dst` (memmove semantics). -/
  | memcpy (dst src : Addr) (size : Nat)
  /-- Fill `size` bytes at `dst` with `byte`. -/
  | memset (dst : Addr) (byte : Nat) (size : Nat)
  /-- `dsts := callee(args)`. `dsts` match the callee's `results` in number and type. -/
  | call (kind : CallKind) (dsts : List LocalId) (callee : String) (args : List Operand)
  | trap (reason : TrapReason)
  | block (label : String) (body : List Inst)
  | loop (label : String) (body : List Inst)
  /-- Condition true iff `cond ≠ 0`. -/
  | ite (cond : Operand) (thenB elseB : List Inst)
  | br (label : String)
  /-- Branch iff `cond ≠ 0`. -/
  | brIf (cond : Operand) (label : String)
  | ret (vals : List Operand)
  deriving Repr, BEq, Inhabited

/-- A Flow function. `params` are the ids of parameter locals, in order; every local
(parameters included) is declared in `locals`. -/
structure Func where
  name    : String
  params  : List LocalId
  results : List VTy
  locals  : List Local
  body    : List Inst
  /-- Export name (C symbol / wasm export), if exported. -/
  export_ : Option String := none
  /-- The first parameter is a hidden destination pointer for an aggregate result. -/
  sret    : Bool := false
  deriving Repr, BEq, Inhabited

namespace Func

def findLocal? (f : Func) (id : LocalId) : Option Local := f.locals.find? (·.id == id)

def paramTys (f : Func) : List VTy :=
  f.params.map fun id => (f.findLocal? id).map (·.ty) |>.getD .ptr

/-- One more than the largest local id (for allocating fresh locals in rewrites). -/
def nextLocalId (f : Func) : LocalId := f.locals.foldl (fun m l => max m (l.id + 1)) 0

end Func

/-- An imported (`extern`) function. C: an `extern` declaration named `name`;
wasm: import `module`.`name` (module `"env"`). -/
structure Import where
  name    : String
  module  : String := "env"
  params  : List VTy
  results : List VTy
  deriving Repr, BEq, Inhabited

/-- A read-only constant data segment (folded array/record `const`s). -/
structure DataSeg where
  name  : String
  bytes : Array UInt8
  align : Nat := 16
  deriving Repr, BEq, Inhabited

/-- Compilation targets for `Legalize`. -/
inductive Target where
  | c | wasm | wgsl | interp
  deriving Repr, BEq, Inhabited, DecidableEq

namespace Target

def toString : Target → String
  | .c => "c" | .wasm => "wasm" | .wgsl => "wgsl" | .interp => "interp"

instance : ToString Target := ⟨Target.toString⟩

def ofString? : String → Option Target
  | "c" => some .c | "wasm" => some .wasm | "wgsl" => some .wgsl | "interp" => some .interp
  | _ => none

/-- Value types a legalized module for this target may use (see module doc). -/
def supports : Target → VTy → Bool
  | .c, _ => true
  | .interp, _ => true
  | .wasm, .bv w => w == .w32 || w == .w64
  | .wasm, .ptr => true
  | .wgsl, .bv w => w == .w32 || w == .w1
  | .wgsl, .ptr => false

/-- Size of a pointer in bytes on the target (interp uses 8). -/
def ptrBytes : Target → Nat
  | .wasm => 4 | .wgsl => 4 | .c => 8 | .interp => 8

end Target

/-- A Flow module. -/
structure Module where
  funcs   : List Func := []
  imports : List Import := []
  datas   : List DataSeg := []
  /-- `none` straight out of Lower; `some t` after `legalize t`. -/
  target  : Option Target := none
  deriving Repr, BEq, Inhabited

namespace Module

def findFunc? (m : Module) (n : String) : Option Func := m.funcs.find? (·.name == n)
def findImport? (m : Module) (n : String) : Option Import := m.imports.find? (·.name == n)
def findData? (m : Module) (n : String) : Option DataSeg := m.datas.find? (·.name == n)

/-- `(exportName, function)` for every exported function. -/
def exports (m : Module) : List (String × Func) :=
  m.funcs.filterMap fun f => f.export_.map (·, f)

end Module

end Clever.Flow
