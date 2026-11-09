# wasm backend tests

```
export PATH=$HOME/.elan/bin:$PATH
lake build && lake env lean Clever/Tests/Wasm.lean     # from the repo root
```

`Clever/Tests/Wasm.lean` builds Flow modules by hand (legalized for `Target.wasm`), emits them
with `Clever.Backend.Wasm.emitWasmWith` into `tests/wasm/out/` (git-ignored), and for each:

1. `wasm-validate` with every post-MVP feature disabled except multi-value
   (no bulk memory, sign-ext, SIMD, tail calls, mutable-global import/export, ...);
2. `wasm-objdump -x` must succeed and show the memory / `__heap_base` / `__data_end` exports
   (dump kept as `out/NAME.objdump.txt`);
3. `node tests/wasm/run.mjs out/NAME.wasm --batch out/NAME.calls` runs every call on one
   instance; the output must equal `out/NAME.expect`, computed in Lean with plain `Nat`
   arithmetic (independent of the emitter).

Modules: `arith` (every `BinOp` at 32 and 64 bits on edge values, `not`, `zext`, `trunc`,
division-by-zero traps), `control` (block/loop/br/brIf to outer labels, `ite`, `select`, i64
conditions, checked-add trap, unit functions), `memory` (narrow loads/stores with
zero-extension/truncation, alloca zero-fill, data segments, indexed addressing, `&mut` pointer
params, sret, inline and helper `memcpy`/`memset` with overlap both ways), `calls` (multi-value
i128 pairs, recursion with frames, stack-pointer restore, over-aligned allocas, imports incl.
multi-value imports via `test_imports.mjs`), `stack` (stack overflow traps).

## run.mjs

```
node tests/wasm/run.mjs F.wasm FN ARG... [--write ADDR:TY:V,..] [--read ADDR:TY:N]
node tests/wasm/run.mjs F.wasm --batch CALLS.txt [--imports host.mjs]
node tests/wasm/run.mjs F.wasm --info
```
Parameter types come from the binary (i64 → BigInt). `heap`/`heap+N` = `__heap_base`(+N), the
first address the host may use for argument buffers. Results print as unsigned decimals, one
per line; a trap prints `trap: <message>` (exit 3 for a single call).

## ABI (summary; normative text in `Clever/Backend/Wasm.lean`)

* `U8/U16/U32/Bool` → `i32`, `U64` → `i64`, `U128` → `(lo, hi)` i64 pair (params and
  multi-value results), pointers / aggregates → `i32` address in the exported `memory`;
  aggregate results via a hidden first `i32` sret pointer.
* Imports: `env.NAME`. Exports: functions by name, `memory`, `__heap_base`, `__data_end`.
* Memory: `[0, 1024)` unused, data segments from 1024, then a 64 KiB shadow stack growing down
  (stack pointer = internal mutable global 0), then the host area from `__heap_base`.
* Traps are `unreachable` (or the engine's own div-by-zero trap). After a trap, discard the
  instance (the stack pointer is not restored).
