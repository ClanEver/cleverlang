import Clever.Flow.IR

/-!
# Clever.Backend.C — Flow (legalized for `.c`) → C source

Owner: C backend component. The printer is small and trusted.
-/

namespace Clever.Backend.C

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
