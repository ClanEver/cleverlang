import Clever.Flow.IR

/-!
# Clever.Backend.C — Flow (legalized for `.c`) → C source

Owner: C backend component. The printer is small and trusted.

`emitC` prints a module legalized for `Target.c` as **one self-contained C11 translation unit**
(`clang -std=c11 -O2 -c out.c`; warning-free under `-Wall -Wextra -pedantic`). It needs only
`<stdint.h>` and `<stdbool.h>`; memory primitives use `__builtin_memcpy/memmove/memset`, traps
`__builtin_trap()`, 128-bit values `unsigned __int128` (clang / gcc on a 64-bit target).

## C ABI (also written as a comment at the top of every generated file)
* `bv 1` ↦ `bool` (0/1), `bv 8/16/32/64` ↦ `uint8_t … uint64_t`, `bv 128` ↦ `clv_u128`
  (`typedef unsigned __int128`), `ptr` ↦ `uint8_t *` (ABI-identical to any object pointer).
* Aggregates follow the Flow calling convention: by-value aggregate parameters are pointers to a
  caller-owned copy (the callee may write it), `&T` / `&mut T` are pointers to the caller's
  storage, an aggregate result is a hidden first `uint8_t *` parameter (`Func.sret`) and the
  function returns `void`. Memory layout is `Core.Ty.sizeOf/alignOf/fieldOffsets`, which is
  the C struct layout of the corresponding `uintN_t` / `unsigned __int128` fields, little-endian.
* Several results (only produced by legalization for other targets, but supported) are
  returned by value in a `struct clv_ret_…` with fields `r0, r1, …`.
* Exported functions are external symbols named by `Func.export_`; all other functions are
  `static`; imports are `extern` prototypes named by `Import.name`; data segments are
  `static const uint8_t` arrays.
* A trap is `__builtin_trap()` (SIGILL / SIGTRAP); nothing about memory written before the
  trap is guaranteed.

## Code shape
* Every Flow local is a C local of the exact type, declared (and zero-initialised) at the top
  of the function as `v<id>_<name>`. Temps are thus plain locals that clang's mem2reg turns
  into SSA values.
* Arithmetic is computed in an *unsigned* operation type (`uint32_t` for widths ≤ 32, so no
  `int` promotion can overflow, `uint64_t`, `clv_u128`) and truncated explicitly to the
  result width. There is no undefined behaviour even when a shift precondition is violated:
  shift amounts are masked to `w - 1` (a no-op under the Flow precondition `amount < w`, and
  free on x86-64 / AArch64). Division relies on the Flow precondition `divisor ≠ 0` (Lower
  emits the check).
* Memory accesses go through small `static inline` helpers (`clv_ld64`, `clv_st32`, …) built on
  `__builtin_memcpy`, which clang -O2 compiles to single loads / stores and which are
  strict-aliasing clean. `alloca` ↦ an `_Alignas` stack array declared at the top of the
  function, zero-filled by `__builtin_memset` where the `alloca` executes.
* Structured control: `block l` ↦ `{ … } l:;` (`br l` = `goto l`, jumping past the block);
  `loop l` ↦ `l:; { … }` (`br l` = `goto l`, back to the start); `ite` ↦ `if/else`;
  `brIf c l` ↦ `if (c) goto l;`. Only referenced labels are printed.
* A non-void function whose body may fall off the end gets a trailing `__builtin_trap()`
  (Flow forbids falling off; this keeps the C well defined and silences `-Wreturn-type`).

## Checks
The printer also type-checks the module against the exact forms of `IR.lean` (plus the relaxed
load/store/condition/comparison forms, which C supports trivially) and reports, instead of
printing wrong C: unknown locals / functions / imports / data segments / labels, operand width
mismatches, wrong call arities, duplicate ids, invalid or reserved symbol names, and out-of-range
immediates.
-/

namespace Clever.Backend.C

open Clever.Flow

/-! ## Names and literals -/

/-- C type of a bitvector width. -/
def wTy : W → String
  | .w1 => "bool" | .w8 => "uint8_t" | .w16 => "uint16_t" | .w32 => "uint32_t"
  | .w64 => "uint64_t" | .w128 => "clv_u128"

/-- C type of a Flow value type. -/
def vTy : VTy → String
  | .bv w => wTy w
  | .ptr => "uint8_t *"

/-- `ty name` (no space after `*`). -/
def declare (t : VTy) (name : String) : String :=
  match t with
  | .ptr => "uint8_t *" ++ name
  | .bv w => wTy w ++ " " ++ name

/-- Short tag used in generated struct names. -/
def tyTag : VTy → String
  | .bv .w1 => "b" | .bv w => s!"u{w.bits}" | .ptr => "p"

/-- Keep `[A-Za-z0-9_]`, map everything else to `_`. -/
def sanitize (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

/-- Text safe inside a C block comment. -/
def commentSafe (s : String) : String := sanitize s

def hexNat (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def litNum (n : Nat) : String := if n < 65536 then toString n else hexNat n

/-- A C constant of the operation type for width `w` (value assumed `< 2^w`). -/
def lit (w : W) (n : Nat) : String :=
  match w with
  | .w1 | .w8 | .w16 | .w32 => litNum n ++ "u"
  | .w64 => s!"UINT64_C({litNum n})"
  | .w128 =>
    if n < 2 ^ 64 then s!"((clv_u128)UINT64_C({litNum n}))"
    else s!"(((clv_u128)UINT64_C({hexNat (n / 2 ^ 64)}) << 64) | UINT64_C({hexNat (n % 2 ^ 64)}))"

/-- Print a module legalized for `Target.c` as one self-contained C11 translation unit
(compiles with `clang -std=c11 -O2 -c`).

* includes `<stdint.h>` / `<string.h>`; `bv 1/8/16/32/64` ↦ `uint8_t … uint64_t`
  (`bv 1` as `uint8_t` holding 0/1), `bv 128` ↦ `unsigned __int128`, `ptr` ↦ `void*`
  (memory accesses go through `memcpy` or casts of `uint8_t*` arithmetic);
* `trap` ↦ `__builtin_trap()`; structured control ↦ `goto`/labels or nested loops;
* exported functions are external symbols named by `export_`; all other functions are
  `static`; imports become `extern` prototypes; data segments become `static const` arrays;
* identifiers are mangled to valid, collision-free C names.

Errors if the module was not legalized for `.c`. -/
def emitC (m : Flow.Module) : Except String String :=
  if m.target != some .c then .error "C backend: module not legalized for target c"
  else .error "C backend: not implemented"

end Clever.Backend.C
