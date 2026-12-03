# Benchmarks

Current results for the programs built with CleverLang (wave one) and for this repository's
standard library and compiler targets. Every row names what it was measured against, where it
was measured and where it loses. Older runs are in git history, not here.

Conventions:

- **Ratio** is Clever's time divided by the other's time, so below 1 means Clever is faster.
  Within 5% of 1 is a tie. Throughput figures are converted to time ratios.
- Every baseline runs in the same session as Clever, alternating with it, in its fastest
  configuration (Rust `--release` with fat LTO, one codegen unit and `-C target-cpu=native`;
  OpenSSL, AWS-LC, blst and libcrux with their assembly).
- **Machine**, unless a row says otherwise: Apple M5 Max (18 cores: 6 performance, 12
  efficiency), macOS 27.3, Apple clang 21, one thread. The machine was often shared with other
  jobs; each source records the load.

## Wave one

Each project lives in its own repository and was built with the Dec 3 release-candidate
compiler. The figures are copied from the receipt named in the last column, a file in that
project's repository at the commit given.

| Project | Result | Against | Where it loses | Receipt |
|---|---|---|---|---|
| clever-nat: a native backend that writes ARM64 and x86-64 executables itself, with no LLVM | 0.9701× the CPU time of Clang over five suites on ARM64 (0.9765× wall); a repeat under heavier load gave 0.9803× (0.9850× wall) | Apple Clang 21, `-O3 -flto=thin` | Linux x86-64 (an Ubuntu guest on the same Mac, against Clang 18.1.3): 1.0121× CPU, 1.0543× wall. The SAT suite won the first ARM64 run (0.9438×) and lost the repeat (1.0611×) | `X64_AND_SAT_FIX_RECEIPTS.md` @ `0c66032`, 2 Dec |
| clever-redis: a Redis server that answers the real `redis-cli` and `redis-benchmark` | 1.21× the requests per second of Redis on RPUSH at `-P 16` (1,562,500 against 1,289,491); unpipelined, 0.97× to 1.16× | Redis 7.4.2 | Peak memory 28.4 MiB against 26.8 MiB (1.06×); PING_MBULK at `-P 16` is 0.98× | `REDIS_SWEEP_RECEIPTS.md` @ `5ebcb9c`, 1 Dec |
| clever-sqlite: a SQLite engine that reads SQLite database files | 6 of 7 workloads faster on the wall clock, at 0.14× to 0.72× SQLite's time | SQLite 3.54.0 (`/usr/bin/sqlite3`) | `insert10k`: 100.4 ms against 56.8 ms (1.77×), while retiring 185M instructions against 362M | `SQLITE_7OF7_FIX_RECEIPTS.md` @ `b349b27`, 2 Dec |
| clever-llm: LLM inference on CPU and Metal | CPU: ahead of llama.cpp in 12 of 16 cases (5 of 8 prefill, 7 of 8 decode). Metal: ahead in 8 of 8 prefill cases | llama.cpp build 12774 (`llama-bench`) | Metal decode is ahead in 3 of 8 cases, the worst at 82.6% of llama-bench (Llama 3.2 1B, tg128). Worst CPU case: Qwen3.5 0.8B pp512, 189 against 352 tokens/s | `LLM_V03_UNIFIED_RECEIPTS.md` @ `5267f2e` and `METAL_DECODE_FIX_RECEIPTS.md` @ `9441016`, 2 Dec |
| clever-zkvm: zero-knowledge proving | 7.40 ms to verify a WHIR v5 proof as Wasm through C, 5.90 ms on the direct Wasm route (Node 24.14.1) | its own previous commit `737008a`: 8.23 ms and 6.48 ms | The benchmark proofs are unblinded | `ZKVM_LOSS_FIX_RECEIPTS.md` @ `c686813` (clever-zkvm-v3), 2 Dec |
| cleverc: the compiler written in CleverLang, compiled to Wasm | 1,836,378 bytes of Wasm, running in a browser tab | no baseline (a size) | experimental software; its compile speed is not compared yet | the site's `assets/cleverc.wasm` (build of 3 Dec) |

The clever-redis, clever-sqlite and clever-llm runs shared the machine with other jobs
(one-minute load between 11 and 54); each receipt gives the load per row. The Dec 1 release
manifest pins earlier clever-sqlite and clever-zkvm commits (`0b88c48`, `737008a`); the figures
above come from the Dec 2 branches that supersede them.

## Standard library and compiler

Measured from this repository. The method, load and raw data of each table are in the note it
cites under `docs/perf/`.

### Cryptography, native C

`clever c`, clang `-O3 -mcpu=native`; 15 alternating fresh-process rounds, medians
(`python3 bench/scoreboard.py --competitors --rounds 15`). Rounds won are out of 15. Source:
[SCOREBOARD.md](docs/perf/SCOREBOARD.md): 13 Nov; Poseidon2 18 Nov; secp256k1, P-256 and
BLS12-381 22 Nov at `936db3a7`.

| Workload | Clever | Against | Their time | Ratio | Rounds won | Verdict |
|---|---:|---|---:|---:|---:|---|
| SHA-256, 64 B | 50.49 ns | Rust `sha2` (hardware) / OpenSSL EVP | 47.45 / 50.95 ns | 1.063 / 0.994 | 0 / 13 | loss / tie |
| SHA-256, 1 KiB | 355.5 ns | Rust `sha2` / OpenSSL EVP | 352.9 / 358.1 ns | 1.007 / 0.997 | 3 / 8 | tie |
| SHA-256, 1 MiB | 334.8 µs | Rust `sha2` / OpenSSL EVP | 330.9 / 337.3 µs | 1.001 / 1.000 | 7 / 8 | tie |
| SHA-512, 64 B | 81.77 ns | Rust `sha2` / OpenSSL EVP | 83.30 / 81.44 ns | 0.977 / 1.010 | 15 / 4 | tie |
| SHA-512, 1 KiB | 664.8 ns | Rust `sha2` / OpenSSL EVP | 647.4 / 657.2 ns | 1.035 / 1.019 | 1 / 1 | tie |
| SHA-512, 1 MiB | 624.5 µs | Rust `sha2` / OpenSSL EVP | 596.9 / 608.7 µs | 1.058 / 1.038 | 0 / 1 | loss / tie |
| BLAKE2b-512, 64 B / 1 KiB / 1 MiB | 89.93 ns / 696.6 ns / 677.9 µs | `blake2b_simd` | 86.48 ns / 661.3 ns / 656.8 µs | 1.046 / 1.035 / 1.028 | 0 / 2 / 0 | tie |
| SHA3-256, 64 B | 123.9 ns | Rust `sha3` (`asm`) | 136.9 ns | 0.905 | 15 | win |
| SHA3-256, 1 KiB / 1 MiB | 1,001 ns / 974.3 µs | Rust `sha3` (`asm`) | 1,026 ns / 989.5 µs | 0.974 / 0.978 | 15 / 14 | tie |
| X25519 | 12.56 µs | `curve25519-dalek` / AWS-LC (`_alt`) | 18.88 / 11.75 µs | 0.666 / 1.067 | 15 / 1 | win / loss |
| Ed25519 verify | 19.00 µs | `ed25519-dalek` / AWS-LC (`_alt`) | 21.58 / 19.49 µs | 0.870 / 0.979 | 15 / 14 | win / tie |
| ML-KEM-768 keygen / encaps / decaps | 6.59 / 7.51 / 8.32 µs | `libcrux-ml-kem` 0.0.11 (NEON) | 10.07 / 8.42 / 8.98 µs | 0.659 / 0.894 / 0.925 | 15 / 15 / 15 | win |
| Poseidon2 (Goldilocks, width 12), canonical | 2,334 ns | Plonky3 `p3-goldilocks` 0.8.0 | 705.6 ns | 3.307 | 0 | loss |
| Poseidon2, lazy reduction | 590.2 ns | Plonky3 `p3-goldilocks` 0.8.0 | 694.0 ns | 0.851 | 15 | win |
| Pasta `Fp` / `Fq` multiply and square | 6.98–12.02 ns | Zakura (aarch64 assembly) | 6.85–12.22 ns | 0.948–1.029 | 1–15 | tie |
| Vesta MSM, 256 / 2,048 / 16,384 terms | 623 / 3,792 / 24,319 µs | Zakura (generic) | 838 / 4,569 / 28,016 µs | 0.742 / 0.833 / 0.874 | 15 | win |
| secp256k1 ECDH | 23.12 µs | RustCrypto `k256` / AWS-LC | 19.38 / 74.89 µs | 1.195 / 0.310 | 0 / 15 | loss / win |
| P-256 ECDH | 22.53 µs | RustCrypto `p256` / AWS-LC (assembly) | 64.68 / 19.67 µs | 0.349 / 1.153 | 15 / 0 | win / loss |
| BLS12-381 pairing | 262.4 µs | `blst` 0.3.16 (assembly) | 290.8 µs | 0.902 | 15 | win |

ChaCha20-Poly1305 seal takes 131.6 ns (64 B), 717.6 ns (1 KiB) and 350.7 µs (1 MiB); no
competitor is wired into the scoreboard yet. The ML-KEM rows are `lib/crypto/mlkem768.clvr`;
the separate clever-pq project has its own, faster implementation and its own receipts.

### Text, numbers, JSON and hashing, native C

Against Rust crates built `--release` with fat LTO and `-C target-cpu=native`. Sources:
[TEXT.md](docs/perf/TEXT.md) and [SCOREBOARD.md](docs/perf/SCOREBOARD.md), 17–18 Nov.

| Workload | Clever | Against | Ratio | Verdict |
|---|---:|---|---:|---|
| `F64` format, random bits / cents (10^5) | 1,233 / 822 µs | `ryu` 2,359 / 2,325 µs; `zmij` 1,863 / 881 µs | 0.52 / 0.35; 0.68 / 0.94 | win |
| `U64` format, uniform / mixed lengths (10^5) | 328 / 308 µs | `itoa` 769 / 1,052 µs | 0.43 / 0.29 | win |
| `F64` parse, random bits (10^5) | 2,086 µs | Rust `std` 2,341 µs / `fast-float2` 2,249 µs | 0.90 / 0.94 | win |
| `F64` parse, cents (10^5) | 808 µs | Rust `std` 868 µs / `fast-float2` 787 µs | 0.91 / 1.03 | win / tie |
| `U64` parse, uniform / mixed (10^5) | 981 / 996 µs | `atoi_simd` 1,155 / 1,032 µs | 0.86 / 0.96 | win / tie |
| UTF-8 validate, ASCII 1 MiB | 9.0 µs | `simdutf8` (NEON) 8.2–8.8 µs | 1.02–1.07 | tie |
| UTF-8 validate, Latin / CJK / emoji 1 MiB | 67–72 µs | `simdutf8` 66–70 µs | 1.02 | tie |
| String `find` in 1 MiB: rare 6 B / common 4 B / common 1 B | | `memchr::memmem` (NEON) | 0.70–0.75 / 0.37–0.43 / 0.75–0.80 | win |
| String `find`, dense 6 B needle | | `memchr::memmem` | 1.25–1.26 | loss |
| Base64 encode / decode, 1 MiB | 61.4 / 81.2 µs | `base64-simd` 82–89 / 117 µs | 0.72 / 0.69 | win |
| Typed JSON encode, 10k records | 1.02 ms | `serde_json` 1.20 ms / `sonic-rs` 0.976 ms | 0.85 / 1.05 | win / tie |
| Typed JSON decode, 10k records | 1.68 ms | `serde_json` 3.16 ms / `sonic-rs` 2.45 ms | 0.53 / 0.68 | not like for like: Clever accepts canonical JSON only |
| `JsonValue` parse (twitter / canada / citm) | 0.426 / 1.689 / 0.934 ms | `serde_json` 0.990 / 3.725 / 1.788 ms | 0.43 / 0.45 / 0.52 | win |
| `JsonValue` parse (same files) | 0.426 / 1.689 / 0.934 ms | `sonic-rs` 0.272 / 1.522 / 0.625 ms | 1.57 / 1.11 / 1.49 | loss |
| `JsonValue` stringify (same files) | 0.078 / 1.472 / 0.183 ms | `serde_json` 0.239 / 1.379 / 0.285 ms | 0.33 / 1.07 / 0.64 | win / loss / win |
| `FoldHasher`, 4–16 B, 1–4 KiB, `u64` | 0.21–58.3 ns | `foldhash` 0.2 | 0.95–1.06 | tie |
| `FoldHasher`, 32–256 B | 1.67–4.94 ns | `foldhash` 0.2 | 1.06–1.10 | loss |
| SipHash-1-3, 4 B to 4 KiB | 4.15–725 ns | `siphasher` 1 | 1.09–1.53 | loss |
| SCALE encode / decode, 10k transactions | 217 / 506 µs | `parity-scale-codec` 3.7.5 | 1.22 / 1.06 | loss |

### Collections, native C

Sources: [MAP.md](docs/perf/MAP.md) (17 Nov on macOS against the faster of the system allocator
and mimalloc; 21 Nov on aarch64 Linux against the system allocator) and
[HASHMAP.md](docs/perf/HASHMAP.md) (22 Nov at `936db3a7`, 11 alternating rounds; the `Buf` rows
on aarch64 Linux, best of 15).

| Workload | Against | 10^3 | 10^4 | 10^5 | 10^6 | Verdict |
|---|---|---:|---:|---:|---:|---|
| `Map<U64, U64>` insert | Rust `BTreeMap` | 0.94 | 0.59 | 0.80 | 0.75 | win from 10^4 |
| `Map<U64, U64>` lookup / remove (including the build) | Rust `BTreeMap` | 1.00 / 1.03 | 0.77 / 0.78 | 0.79 / 0.82 | 0.72 / 0.74 | win from 10^4 |
| `Map<U64, U64>` iterate (including the build) | Rust `BTreeMap` | 1.14 | 0.92 | 0.78 | 0.62 | loss at 10^3 |
| `Map<String, Buf<U64>>` insert / lookup (Linux) | Rust `BTreeMap`, system allocator | 0.38 / 0.42 | 0.54 / 0.51 | 0.57 / 0.51 | 0.57 / 0.65 | win; not re-measured against mimalloc, which won before |
| `HashMap<U64, U64>` insert | `hashbrown` 0.16 with `foldhash` or `FxHash` | | | 0.938 | 0.916 | win |
| `HashMap<U64, U64>` lookup / remove | `hashbrown` 0.16 | | | 1.009 / 1.038 | 1.067 / 1.142 | tie at 10^5, loss at 10^6 |
| `HashMap<U64, U64>` iterate | `hashbrown` 0.16 | | | 0.752 | 0.896 | win |
| `HashMap<U64, U64>` pre-reserved insert | `hashbrown` 0.16 | | | 1.221 | 1.070 | loss |
| `HashMap<Bytes, U64>` | `hashbrown` 0.16 | | | 1.296 | 1.587 | loss |
| `Buf<U64>` push (Linux) | Rust `Vec` | | 1.15 | 1.20 | 1.09 | loss (1.05 at 10^7) |
| `Buf<U8>` push (Linux) | Rust `Vec` | | 1.83 | 1.32 | 1.18 | loss (1.07 at 10^7) |
| `Buf<U64>` pre-reserved push (Linux) | Rust `Vec` | | 1.38 | 1.20 | 1.04 | loss below 10^6 |
| `Buf<String>` push (Linux) | Rust `Vec` | | 0.41 | 0.38 | 0.40 | win |

### Parallelism and structured tasks

18 threads. Source: [SCOREBOARD.md](docs/perf/SCOREBOARD.md), 13 Nov.

| Program | Against | Ratio | Verdict |
|---|---|---:|---|
| `par for`: `fib` 35, `tree` 22 and 24, `enumtree`, `queens` 12 to 14, merge sort of 1M and 10M | `rayon`, same algorithm | 0.22–0.95 | win |
| `par for`: `fib` 30 / `fib` 35 with cutoff 22 | `rayon` | 0.98 / 1.16 | tie / loss |
| merge sort, 10M | `rayon` `par_sort_unstable` (pdqsort, a different algorithm) | 3.81 | loss |
| `suspend` tasks: `crawl`, `pipeline`, `fanout` of 20,000 | `tokio` | 0.48–0.75 | win |
| `crawl` with 0.2 µs of work per task / `fanout` of 2,000 | `tokio` | 1.17 / 1.00 | loss / tie |

### WebAssembly

Node 24.14.1 (V8 13.6), 15 alternating rounds, medians (`bench/wasm_direct/run.sh`).
`--direct` is Clever's verified emitter; LLVM Wasm is `clever wasm` through clang. Source:
[WASM-DIRECT.md](docs/perf/WASM-DIRECT.md), 22 Nov at `20bb0c4f`.

| Workload | `--direct` | LLVM Wasm | Rust `wasm32` | Direct / LLVM | Direct / Rust |
|---|---:|---:|---:|---:|---:|
| Poseidon2 permutation (lazy) | 1,338 ns | 1,491 ns | 1,204 ns | 0.901 | 1.114 |
| SHA-256, 1 MiB (hardware-intrinsic export) | 535 MiB/s | 554 MiB/s | 598 MiB/s | 1.035 | 1.118 |
| SHA-512, 1 MiB (hardware-intrinsic export) | 845 MiB/s | 904 MiB/s | 937 MiB/s | 1.069 | 1.107 |
| BLAKE2b-512, 1 MiB | 1,459 MiB/s | 1,574 MiB/s | 1,604 MiB/s | 1.080 | 1.100 |
| SHA3-256, 1 KiB | 777 MiB/s | 787 MiB/s | 813 MiB/s | 1.016 | 1.047 |
| X25519 | 51.2 µs | 52.6 µs | 38.1 µs | 0.975 | 1.358 |
| Ed25519 verify | 71.0 µs | 62.6 µs | 37.4 µs | 1.133 | 1.895 |
| ML-KEM-768 keygen / encaps / decaps | 18.9 / 21.9 / 28.1 µs | 17.4 / 19.6 / 24.5 µs | 12.3 / 15.5 / 18.4 µs (`+simd128`) | 1.09–1.15 | 1.40–1.54 |
| `Map` insert (10^5) | 6.88 ms | 10.82 ms | | 0.636 | |
| `HashMap` insert / lookup (10^5) | 2.41 / 3.61 ms | 2.14 / 3.05 ms | | 1.13 / 1.18 | |
| `Buf<Rec>` / `Buf<String>` sort (10^5) | 3.29 / 24.56 ms | 2.40 / 16.06 ms | | 1.37 / 1.56 | |

`--direct` modules are larger than LLVM's, and it does not emit float primitives yet.

### JavaScript

`clever js` against `@noble` 2.4 (pure JS), Node 24.14.1, 7 alternating rounds on a loaded
machine. Source: [JS.md](docs/perf/JS.md), 11 Nov.

| Workload | Clever JS | `@noble` | Ratio | Verdict |
|---|---:|---:|---:|---|
| SHA-256, 1 KiB | 4.21 µs | 3.99 µs | 1.06 | tie |
| BLAKE2b-512, 1 KiB | 13.68 µs | 14.56 µs | 0.94 | win |
| SHA3-256, 1 KiB | 10.55 µs | 17.73 µs | 0.59 | win |
| Keccak-f[1600] | 1.36 µs | 2.51 µs | 0.54 | win |
| X25519 | 1.19 ms | 682 µs | 1.74 | loss (32-bit limbs against `bigint`) |
| Ed25519 verify | 3.74 ms | 727 µs | 5.14 | loss (32-bit limbs against `bigint`) |

The same sources compiled to Wasm are 1.6 to 45 times faster than their JS.

### GPU

CUDA: RTX PRO 6000 Blackwell (`sm_120`, CUDA 13.0) and L4 (`sm_89`), at `54faae87`. Source:
[CUDA-BLACKWELL.md](docs/perf/CUDA-BLACKWELL.md), 22 Nov. Metal: the M5 Max GPU. Source:
[SCOREBOARD.md](docs/perf/SCOREBOARD.md), 13 Nov.

| Workload | Clever | Against | Ratio | Verdict |
|---|---:|---|---:|---|
| Pasta `Fq` Montgomery multiply, 268M (Blackwell / L4) | 2.422 / 9.447 ms | `supranational/sppark` `mont_t<255>`: 2.691 / 9.776 ms | 0.90 / 0.97 | win / tie |
| Poseidon2 Goldilocks-12, 16.8M permutations (L4) | 45.12 ms | `sppark` `gl64_t` with partial reduction: 50.40 ms | 0.90 | win; not yet timed on Blackwell |
| N-body, 65,536 bodies, fast `rsqrt` (Blackwell / L4) | 2.633 / 8.135 ms | NVIDIA `cuda-samples`, tiled: 2.830 / 9.815 ms | 0.93 / 0.83 | win |
| N-body, exact `F32` (Blackwell / L4) | 7.110 / 18.146 ms | NVIDIA `cuda-samples`, tiled exact: 6.514 / 17.468 ms | 1.09 / 1.04 | loss / tie |
| Metal N-body, 16,384 bodies, exact / `FastF32` | 10.47–10.80 / 2.28–2.32 ms | Clever on one CPU core: 202–204 ms | 0.05 / 0.011 | |
| Metal `par reduce`, max of 2^24 `U64` | 1.13–2.38 ms | Clever on 18 CPU cores: 0.82–0.83 ms | 1.4–2.9 | loss |

### Compile time

| What | Result | Source |
|---|---|---|
| Translation validation (`--tv=on`, the default) on the 20 files of `lib/crypto` | +19.1% over `--tv=off` (39.06 s against 32.81 s) | [SCOREBOARD.md](docs/perf/SCOREBOARD.md), 13 Nov |
| `clever wasm --direct` against the LLVM route, slowest `lib/crypto` modules | faster on `x448`, `ed448`, `vesta` (2.0×), `montfield` and `ecdsa`; slower on `bn254`, `groth16` and `bls12381` (up to 2.2×) | [WASM-DIRECT.md](docs/perf/WASM-DIRECT.md), 22 Nov |

## Open losses

- Native crypto against hand-written assembly: canonical Poseidon2 (3.31× Plonky3; the lazy
  form wins), P-256 against AWS-LC (1.15×), secp256k1 against `k256` (1.20×), X25519 against
  AWS-LC (1.07×), SHA-256 at 64 B and SHA-512 at 1 MiB against Rust's hardware `sha2` (1.06×).
- Standard library: `HashMap` lookups and removes at 10^6 and `HashMap<Bytes, _>` against
  `hashbrown`, `JsonValue` parse against `sonic-rs` (1.11–1.57×), SCALE encode (1.22×),
  SipHash, small `Buf` pushes (up to 1.83×), dense `String.find` (1.25×).
- Wasm `--direct` against LLVM: sorting, `HashMap`, Ed25519 and ML-KEM (1.09–1.56×); against
  Rust on X25519, Ed25519 and ML-KEM; larger modules; no floats.
- JS: X25519 and Ed25519 against `@noble`.
- GPU: exact-`F32` N-body against `cuda-samples` on Blackwell; Metal `par reduce` against the CPU.
- Wave one: the "Where it loses" column above.
