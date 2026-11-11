# JS: Clever's JS target against its wasm and against @noble

**macOS host**, Apple M5 Max, 2026-11-11, node v24.14.1, @noble/hashes 2.4.0 and
@noble/curves 2.4.0 (pure JS: their only deployed form, with their default options), one
thread for every row. Up to seven other agents were building on the machine, so the load
average was high; the runs below held the host benchmark lock, and their load is recorded.

`tools/bench_js/run.sh` (it builds `clever wasm`, the LLVM route, and `clever js` for each
workload into `out/bench_js`, then runs `tools/bench_js/bench.mjs`). All three builds run in
one node process, alternating, seven rounds of about 200 ms each; the table shows the
median time per call. After every round each build is called once more on fresh inputs,
and the outputs must agree (JS with wasm, Clever with @noble), or the run aborts. Raw
medians: [js-host-1.json](js-host-1.json), [js-host-2.json](js-host-2.json).

## Results

Run 1 (load 19.9 before, 12.9 after):

| Workload | wasm-c | JS | @noble | JS / wasm | JS / @noble |
|---|---:|---:|---:|---:|---:|
| SHA-256, 1 KiB | 2.56 us | 4.21 us | 3.99 us | 1.65x | 1.06x (tie) |
| BLAKE2b-512, 1 KiB | 0.90 us | 13.68 us | 14.56 us | 15.2x | 0.94x (win) |
| SHA3-256, 1 KiB | 1.60 us | 10.55 us | 17.73 us | 6.6x | 0.59x (win) |
| Keccak-f[1600] | 0.22 us | 1.36 us | 2.51 us | 6.3x | 0.54x (win) |
| X25519 scalar mult | 75.1 us | 1.19 ms | 682 us | 15.8x | 1.74x (loss) |
| Ed25519 verify, 64 B | 82.9 us | 3.74 ms | 727 us | 45x | 5.1x (loss) |
| Poseidon2 `perm_chain_xor(100)` | 435 us | 2.27 ms | - | 5.2x | - |

Run 2 (load 12.9 before, 14.1 after) agrees within the noise: JS / @noble 1.34x, 0.87x,
0.52x, 0.47x, 1.66x, 5.11x in the same order; JS / wasm 2.0x, 15.3x, 6.2x, 6.5x, 16.0x,
43x, 5.1x.

So the JS target ties @noble on SHA-256, beats it on BLAKE2b, SHA-3 and Keccak, and loses
on the curves: Clever's field code is written for 64-bit words (X25519 in radix 2^64 with
`mulHi`, Ed25519 in radix 2^51 with 128-bit products), which the JS target runs as 32-bit
limbs, while @noble's curves use `bigint`. The wasm build of the same source is 1.6x to 45x
faster than JS, and is what a JS host should load when it can.

## What made the JS fast

The first host run of the J2 printer (same session, load 27): SHA-256 16.2 us, BLAKE2b
14.1 us, SHA3-256 9.5 us, Keccak-f 1.16 us, X25519 3.62 ms, Ed25519 7.85 ms, Poseidon2
1.40 ms. Four changes followed:

* **`int32` values.** The printer kept values as `uint32` (`x >>> 0`); V8 boxes those of
  2^31 and above as heap numbers. Now every local is an `int32` (`| 0`, `Math.imul`, `^`,
  ...), and only the sign-sensitive operations read `x >>> 0` (unsigned comparisons,
  division, remainder). The w32 ABI at the module boundary is unchanged (`uint32`
  numbers). Memory is capped at 2 GiB so that every address is a non-negative `int32`.
* **Rotations inline.** `clvRotr` was a runtime call that V8 did not inline into large
  functions (38% of SHA-256's time); a rotation by a constant is now `(x >>> k) | (x << (32 - k))`.
  With the first change, SHA-256 went from 16.2 us to 4.1 us.
* **Functions small enough for TurboFan.** V8 does not optimize a function of more than
  60 KiB of bytecode (`--max-optimized-bytecode-size`); the X25519 ladder with every
  `inline fun` inlined was 10,000 lines and ran in the baseline tiers (3.6x slower than
  with the limit raised). The JS pipeline now measures an `inline fun` with the functions
  it inlines in turn (`Optimize.inlinedCost`), so one above the cap of 60 stays a call;
  the largest generated function is now 2,800 lines.
* `mulhiU 32` stays one instruction on w32 and prints as two exact float products
  (`x·(y >>> 16)` and `x·(y & 0xffff)` are below 2^48), instead of four 16-bit `imul`s
  with carries: about 8% on X25519.

No `bigint` is on a hot path: `bigint` appears only in the typed API's conversions and the
script entry. Hot loops allocate nothing (functions return their extra results through
the instance variables `R1`, `R2`, ...).

The C and wasm paths are untouched: `clever c` and `clever wasm-c` print byte-identical
output before and after these changes for every `lib/crypto` and `examples` program.
