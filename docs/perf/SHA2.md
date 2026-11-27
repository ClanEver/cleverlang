# SHA-256 and SHA-512: the Arm SHA-2 instructions

**Machine: OrbStack Linux VM on M5 Max** (aarch64, 17 vCPUs; `/proc/cpuinfo` lists sha2,
sha512 and sha3), clang 23.1.4, rustc 1.98.1, OpenSSL 3.6.5 (the system's shared
libcrypto). These numbers come from the VM and are not comparable with the macOS numbers
measured earlier on the same machine; no ratio below mixes the two.

`python3 bench/crypto/sha2/bench.py --samples 21`: one alternating run per algorithm and
size, fresh processes, one discarded warm-up round, chained calls on the same buffer.
"Ratio" is the median over the 21 rounds of Clever's time divided by the other's time;
below 0.95 with two thirds of the rounds won is a win, above 1.05 a loss, anything else a
tie. The `clever` row is `clever c` + `clang -O3 -march=armv8.2-a+sha2+sha3` (Linux clang
targets plain armv8-a; Apple clang's default arm64 CPU has these extensions). Rust `sha2`
0.11.1 and OpenSSL pick their hardware code at run time. Summaries of both runs:
[sha2-before.json](data/sha2-before.json), [sha2-after.json](data/sha2-after.json).

- **Before**: main at 7061cdf (scalar `compress`), load average 1.4 at the start.
- **After**: `compressHw` on the intrinsics of SPEC-v1 §8, load average 3.3 at the start
  (other agents were building; the Rust and OpenSSL rows moved by under 3% between the
  two runs at 1 MiB).

## Clever before and after

| | 64 B | 1 KiB | 1 MiB |
|---|---:|---:|---:|
| SHA-256 before | 228.2 ns (268 MiB/s) | 1,893.8 ns (516 MiB/s) | 550 MiB/s |
| SHA-256 after | 50.5 ns (1,210 MiB/s) | 336.7 ns (2,901 MiB/s) | 3,112 MiB/s |
| speed-up | 4.5x | 5.6x | 5.7x |
| SHA-512 before | 145.4 ns (420 MiB/s) | 1,253.1 ns (779 MiB/s) | 875 MiB/s |
| SHA-512 after | 82.3 ns (742 MiB/s) | 657.5 ns (1,485 MiB/s) | 1,713 MiB/s |
| speed-up | 1.8x | 1.9x | 2.0x |

The before and after rows are two runs at different loads (1.4 and 3.3), so these
speed-ups cross sessions, which the benchmark rule does not allow; read them as
approximate. The same-run pre-v2 rows of [SOTA.md](SOTA.md) (5.7x SHA-256 and 1.9x SHA-512
at 1 MiB, one alternating run) agree with them.

## Against Rust and OpenSSL

The after run above benchmarked OpenSSL through the one-shot `SHA256()` / `SHA512()`,
which in OpenSSL 3 fetch the digest from the provider on every call (about 100 ns). That
made OpenSSL look 2-3x slower at 64 B and 10-25% slower at 1 KiB, and this file reported
those as wins; they were wrong. `openssl_shim.c` now fetches the digest once and reuses one
context (`SHA*_Init/Update/Final` measured the same within 1%). Re-run with it, all rows
from one alternating run (`--samples 21 --sizes 64,1024,1048576`, 2026-11-10, OrbStack
Linux VM on M5 Max, load average 1.1 at the start; [sha2-evp.json](data/sha2-evp.json)). The
ratio is Clever's time over the row's, with the rounds Clever was faster:

| | Clever | Rust `sha2` (hw) | ratio | Rust (hw, target-cpu=native) | ratio | OpenSSL | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| SHA-256, 64 B | 48.5 ns | 57.2 ns | 0.848 win (21/21) | 45.9 ns | 1.052 loss (1/21) | 51.7 ns | 0.937 win (20/21), at the 5% line |
| SHA-256, 1 KiB | 333.4 ns | 341.3 ns | 0.977 tie | 330.5 ns | 1.011 tie | 334.1 ns | 1.005 tie |
| SHA-256, 1 MiB | 3,218 MiB/s | 3,225 MiB/s | 1.002 tie | 3,199 MiB/s | 0.998 tie | 3,189 MiB/s | 0.994 tie |
| SHA-512, 64 B | 80.5 ns | 82.5 ns | 0.975 tie | 82.1 ns | 0.982 tie | 79.7 ns | 1.010 tie (3/21) |
| SHA-512, 1 KiB | 647.8 ns | 628.1 ns | 1.031 tie (2/21) | 631.3 ns | 1.028 tie (0/21) | 631.9 ns | 1.026 tie (0/21) |
| SHA-512, 1 MiB | 1,694 MiB/s | 1,761 MiB/s | 1.042 tie (0/21) | 1,757 MiB/s | 1.036 tie (0/21) | 1,746 MiB/s | 1.033 tie (1/21) |

In the before run Rust and OpenSSL were 5.8–5.9x (SHA-256) and 2.0x (SHA-512) faster than
Clever at 1 MiB. Now SHA-256 is level with everything at every size, except that it loses
to Rust built with `target-cpu=native` at 64 B (5.2%; not investigated) and is 6% faster
than OpenSSL at 64 B (a win by the rule, barely). SHA-512 ties by the rule everywhere, but
from 1 KiB up it is 3-4% slower than Rust and OpenSSL in almost every round.

## What the code is

`lib/crypto/sha256.clvr` and `sha512.clvr` have a third compression function, `compressHw`,
built from the prelude intrinsics (`Clever/Prelude/hw.clvr`): `sha256Rounds4` /
`sha256Sched4` and `sha512Rounds2` / `sha512Sched2`. One block compiles to straight-line
code with exactly 16 `sha256h`, 16 `sha256h2`, 12 `sha256su0`, 12 `sha256su1`
(SHA-256) and 40 `sha512h`, 40 `sha512h2`, 32 `sha512su0`, 32 `sha512su1` (SHA-512);
`tests/asm/sha256_hw.toml` and `sha512_hw.toml` pin these counts. The SHA-512 block also
has 152 `ext` and 124 vector `add`, the same per-round shape as Rust's backend.

## Where the extension is missing

The intrinsics fall back to their reference bodies, so the exports still use
`compressHw`. Measured at 1 MiB (11 alternating rounds, load 3.1):

| Build | SHA-256 | SHA-512 |
|---|---:|---:|
| C, `clang -O3` without the extensions, old scalar code | 552 MiB/s | 873 MiB/s |
| C, the same flags, reference bodies (`compressHw`) | 557 MiB/s | 895 MiB/s |
| wasm (LLVM route), old | 460 MiB/s | 630–680 MiB/s |
| wasm (LLVM route), reference bodies on simd128 | 475–515 MiB/s | 860–870 MiB/s |
| wasm-direct, old | 390–420 MiB/s | 615–635 MiB/s |
| wasm-direct, reference bodies as scalar lanes | 360–375 MiB/s | 550–565 MiB/s |

Native C without the extensions and the LLVM wasm route lose nothing. The reference wasm
emitter is 9–12% slower than with the old scalar code (Node 24, median of 9×5 calls; the
ranges are two runs): `sha256Rounds4` is too large for its helper inliner, so each group of
four rounds is a call with 12 arguments and 8 results.

## What remains

- SHA-512 is 3–4% behind Rust at 1 KiB and 1 MiB. Computing each schedule pair just before
  its rounds (Rust's order) made no difference (1,682 vs 1,688 MiB/s, 11 samples). The
  remaining differences in the assembly are the round constants (an `adrp` + `ldr` pair
  per constant here, a post-incremented load there) and a few register moves around the
  destructive `sha512h2`.
- The intrinsics are chosen at C compile time; a binary built for plain armv8-a uses the
  reference bodies even on a CPU with the extensions (no run-time dispatch in v1).
