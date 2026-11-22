# Clever Benchmarks

A consolidated, unvarnished record of every benchmark currently measured across Clever's backends (**native C**, **verified direct Wasm 2.0**, **LLVM Wasm**, **JavaScript**, **CUDA**, and **Metal**).

**Conventions & honesty policy:**
- **Every measured row is included — wins, ties, and losses alike.** Nothing is cherry-picked or omitted.
- Unless stated otherwise, **Ratio = `Clever / competitor`**: **< 1.00× means Clever is faster**, **> 1.00× means Clever is slower**, and within **±5%** (`0.95–1.05×`) is called a **tie**.
- All baselines use each competitor's fastest configuration (e.g., Rust `--release` with fat LTO, `codegen-units=1`, `-C target-cpu=native`; AWS-LC/OpenSSL/blst/libcrux assembly where available).
- Non-like-for-like comparisons (different algorithm, canonical-only decoder, or in-repo C++ baselines vs third-party assembly libraries) are explicitly flagged in place.
- Deep-dive protocols, load averages, and historical A/B logs live in [`docs/perf/`](docs/perf/).

---

## 1. Native C (`clever c`) — Cryptography

**Host:** Apple M5 Max (18 cores: 6 P + 12 E), macOS 27.3, Apple clang 21.0.0 (`-O3 -mcpu=native`), single-threaded, quiet host (load 4.4–5.9).
**Protocol:** 15 alternating fresh-process rounds, medians (`python3 bench/scoreboard.py --competitors --rounds 15`). Source: [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md) (2026-11-13; Poseidon2 rows 2026-11-18).

| Workload | Clever | Competitor | Competitor Time | Ratio | Clever Won | Verdict |
|---|---:|---|---:|---:|---:|---|
| SHA-256, 64 B | 50.49 ns | Rust `sha2` hw / OpenSSL EVP | 47.45 / 50.95 ns | 1.063 / 0.994 | 0/15 / 13/15 | **Loss** / Tie |
| SHA-256, 1 KiB | 355.5 ns | Rust `sha2` hw / OpenSSL EVP | 352.9 / 358.1 ns | 1.007 / 0.997 | 3/15 / 8/15 | Tie / Tie |
| SHA-256, 1 MiB | 334.8 µs | Rust `sha2` hw / OpenSSL EVP | 330.9 / 337.3 µs | 1.001 / 1.000 | 7/15 / 8/15 | Tie / Tie |
| SHA-512, 64 B | 81.77 ns | Rust `sha2` hw / OpenSSL EVP | 83.30 / 81.44 ns | 0.977 / 1.010 | 15/15 / 4/15 | Tie / Tie |
| SHA-512, 1 KiB | 664.8 ns | Rust `sha2` hw / OpenSSL EVP | 647.4 / 657.2 ns | 1.035 / 1.019 | 1/15 / 1/15 | Tie / Tie |
| SHA-512, 1 MiB | 624.5 µs | Rust `sha2` hw / OpenSSL EVP | 596.9 / 608.7 µs | 1.058 / 1.038 | 0/15 / 1/15 | **Loss** / Tie |
| BLAKE2b-512, 64 B | 89.93 ns | `blake2b_simd` | 86.48 ns | 1.046 | 0/15 | Tie (edge) |
| BLAKE2b-512, 1 KiB | 696.6 ns | `blake2b_simd` | 661.3 ns | 1.035 | 2/15 | Tie |
| BLAKE2b-512, 1 MiB | 677.9 µs | `blake2b_simd` | 656.8 µs | 1.028 | 0/15 | Tie |
| SHA3-256, 64 B | 123.9 ns | Rust `sha3` (`asm`) | 136.9 ns | 0.905 | 15/15 | **Win** |
| SHA3-256, 1 KiB | 1,001 ns | Rust `sha3` (`asm`) | 1,026 ns | 0.974 | 15/15 | Tie |
| SHA3-256, 1 MiB | 974.3 µs | Rust `sha3` (`asm`) | 989.5 µs | 0.978 | 14/15 | Tie |
| X25519 | 12.56 µs | `curve25519-dalek` / AWS-LC `_alt` | 18.88 / 11.75 µs | 0.666 / 1.067 | 15/15 / 1/15 | **Win** / **Loss** |
| Ed25519 verify | 19.00 µs | `ed25519-dalek` / AWS-LC `_alt` | 21.58 / 19.49 µs | 0.870 / 0.979 | 15/15 / 14/15 | **Win** / Tie |
| ChaCha20-Poly1305 seal (64 B / 1 KiB / 1 MiB) | 131.6 ns / 717.6 ns / 350.7 µs | *(no competitor wired yet)* | — | — | — | — |
| ML-KEM-768 keygen | 6.59 µs | `libcrux-ml-kem` 0.0.11 NEON | 10.07 µs | 0.659 | 15/15 | **Win** |
| ML-KEM-768 encaps | 7.51 µs | `libcrux-ml-kem` 0.0.11 NEON | 8.42 µs | 0.894 | 15/15 | **Win** |
| ML-KEM-768 decaps | 8.32 µs | `libcrux-ml-kem` 0.0.11 NEON | 8.98 µs | 0.925 | 15/15 | **Win** |
| Poseidon2, canonical | 2,334 ns | Plonky3 `p3-goldilocks` 0.8.0 | 705.6 ns | 3.307 | 0/15 | **Loss** |
| Poseidon2, lazy reduction | 590.2 ns | Plonky3 `p3-goldilocks` 0.8.0 | 694.0 ns | 0.851 | 15/15 | **Win** |
| Pasta `Fp` mul latency | 11.34 ns | Zakura (aarch64 asm) | 11.65 ns | 0.974 | 13/15 | Tie |
| Pasta `Fp` sqr latency | 11.16 ns | Zakura (aarch64 asm) | 11.74 ns | 0.950 | 15/15 | Tie (edge) |
| Pasta `Fp` mul throughput | 7.53 ns | Zakura (aarch64 asm) | 7.43 ns | 1.023 | 3/15 | Tie |
| Pasta `Fq` mul latency | 12.02 ns | Zakura (aarch64 asm) | 12.22 ns | 0.968 | 13/15 | Tie |
| Pasta `Fq` sqr latency | 10.38 ns | Zakura (aarch64 asm) | 10.89 ns | 0.948 | 15/15 | **Win** |
| Pasta `Fq` mul throughput | 6.98 ns | Zakura (aarch64 asm) | 6.85 ns | 1.029 | 1/15 | Tie |
| Vesta MSM 256 (1 thread) | 623 µs | Zakura generic | 838 µs | 0.742 | 15/15 | **Win** |
| Vesta MSM 2,048 (1 thread) | 3,792 µs | Zakura generic | 4,569 µs | 0.833 | 15/15 | **Win** |
| Vesta MSM 16,384 (1 thread) | 24,319 µs | Zakura generic | 28,016 µs | 0.874 | 15/15 | **Win** |
| Fixed-base MSM 256 / 2,048 / 16,384 | 621 / 4,170 / 21,858 µs | Zakura prepared (256 / 2,048) | 717 / 4,619 µs / — | 0.857 / 0.904 / — | 15 / 13 / — | **Win** |
| secp256k1 ECDH | 19.79 µs | RustCrypto `k256` / AWS-LC | 22.75 / 87.08 µs | 0.869 / 0.225 | 15/15 / 15/15 | **Win** / **Win** |
| P-256 ECDH | 37.49 µs | RustCrypto `p256` / AWS-LC asm | 76.01 / 23.25 µs | 0.490 / 1.616 | 15/15 / 0/15 | **Win** / **Loss** |
| BLS12-381 pairing | 394.7 µs | `blst` 0.3.16 asm | 314.2 µs | 1.276 | 0/15 | **Loss** |

---

## 2. Native C (`clever c`) — Text, Numbers, UTF-8, Search, Base64, JSON, Hashing & SCALE

**Host:** Apple M5 Max, macOS 27.3, single-threaded, clang `-O3 -mcpu=native` vs Rust `--release` (fat LTO, `codegen-units=1`, `-C target-cpu=native`).
Sources: [`docs/perf/TEXT.md`](docs/perf/TEXT.md) (2026-11-17 / 2026-11-18) and [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md) (2026-11-17 / 2026-11-18).

### Numbers, UTF-8, Search & Base64

| Workload | Clever | Competitor(s) | Ratio (Clever / Comp) | Verdict |
|---|---:|---|---:|---|
| `F64` format, random bits (`10^5`) | 1,233 µs | `ryu` 2,359 µs / `zmij` 1,863 µs | **0.52×** / **0.68×** | **Win** / **Win** |
| `F64` format, cents (`10^5`) | 822 µs | `ryu` 2,325 µs / `zmij` 881 µs | **0.35×** / **0.94×** | **Win** / **Win** |
| `U64` format, uniform (`10^5`) | 328 µs | `itoa` 769 µs | **0.43×** | **Win** |
| `U64` format, mixed lengths (`10^5`) | 308 µs | `itoa` 1,052 µs | **0.29×** | **Win** |
| `F64` parse, random bits (`10^5`) | 2,086 µs | Rust `std` 2,341 µs / `fast-float2` 2,249 µs | **0.90×** / **0.94×** | **Win** / **Win** |
| `F64` parse, cents (`10^5`) | 808 µs | Rust `std` 868 µs / `fast-float2` 787 µs | **0.91×** / 1.03× | **Win** / Tie |
| `U64` parse, uniform (`10^5`) | 981 µs | Rust `std` 1,675 µs / `atoi_simd` 1,155 µs | **0.59×** / **0.86×** | **Win** / **Win** |
| `U64` parse, mixed (`10^5`) | 996 µs | Rust `std` 1,173 µs / `atoi_simd` 1,032 µs | **0.85×** / 0.96× | **Win** / Tie |
| UTF-8 validate, ASCII 16 KiB | 0.08 µs | Rust `std` / `simdutf8` NEON (0.08 µs) | **0.32×** / **0.94×** | **Win** / **Win** |
| UTF-8 validate, ASCII 1 MiB | 9.0 µs | Rust `std` / `simdutf8` NEON (8.2–8.8 µs) | **0.56×** / 1.02–1.07× | **Win** / Tie (1.01× warm) |
| UTF-8 validate, Latin / CJK / emoji 1 MiB | 67–72 µs | Rust `std` 584–816 µs / `simdutf8` 66–70 µs | **0.09–0.13×** / 1.02× | **Win** / Tie |
| String `find`, rare 6 B in 1 MiB | — | `memchr::memmem` NEON | **0.70–0.75×** | **Win** *(synthetic word haystack)* |
| String `find`, common 4 B (`the `) in 1 MiB | — | `memchr::memmem` NEON | **0.37–0.43×** | **Win** |
| String `find`, common 1 B in 1 MiB | — | `memchr::memmem` NEON | **0.75–0.80×** | **Win** |
| String `find`, dense 6 B (`needle ` repeated) | — | `memchr::memmem` NEON | 1.25–1.26× | **Loss** |
| Base64 encode, 1 MiB | 61.4 µs | `base64` 242 µs / `base64-simd` 82–89 µs | **0.25×** / **0.72×** | **Win** / **Win** |
| Base64 decode, 1 MiB | 81.2 µs | `base64` 240 µs / `base64-simd` 117 µs | **0.33×** / **0.69×** | **Win** / **Win** |

### JSON, Hashers & SCALE

| Workload | Clever | Competitor(s) | Ratio | Verdict / Caveat |
|---|---:|---|---:|---|
| Typed JSON encode, 10k records | 1.02 ms | `serde_json` 1.20 ms / `sonic-rs` 0.976 ms | **0.85×** / 1.05× | **Win** / Tie |
| Typed JSON decode, 10k records | 1.68 ms | `serde_json` 3.16 ms / `sonic-rs` 2.45 ms | 0.53× / 0.68× | **Not like-for-like:** Clever accepts canonical JSON only (no whitespace, fixed key order) |
| `JsonValue` parse (twitter / canada / citm) | 0.426 / 1.689 / 0.934 ms | `serde_json` 0.990 / 3.725 / 1.788 ms | **0.43×** / **0.45×** / **0.52×** | **Win** |
| `JsonValue` parse (twitter / canada / citm) | 0.426 / 1.689 / 0.934 ms | `sonic-rs` 0.272 / 1.522 / 0.625 ms | 1.57× / 1.11× / 1.49× | **Loss** |
| `JsonValue` stringify (twitter / canada / citm) | 0.078 / 1.472 / 0.183 ms | `serde_json` 0.239 / 1.379 / 0.285 ms | **0.33×** / 1.07× / **0.64×** | **Win** / **Loss** / **Win** |
| `JsonValue` stringify (twitter / canada / citm) | 0.078 / 1.472 / 0.183 ms | `sonic-rs` 0.132 / 1.430 / 0.271 ms | **0.59×** / 1.03× / **0.68×** | **Win** / Tie / **Win** |
| `FoldHasher`, 4–16 B, 1–4 KiB, `u64` | 0.21–58.3 ns | `foldhash` 0.2 fast | 0.95–1.06× | Tie |
| `FoldHasher`, 32–256 B | 1.67–4.94 ns | `foldhash` 0.2 fast | 1.06–1.10× | **Loss** |
| `SipHash-1-3`, 4–64 B | 4.15–12.2 ns | `siphasher` 1 / Rust `std` DefaultHasher | 1.19–1.53× / 0.88–1.02× | **Loss** / Tie–Win |
| `SipHash-1-3`, 256 B–4 KiB | 43–725 ns | `siphasher` 1 | 1.09× | **Loss** |
| SCALE encode / decode, 10k txns | 217 / 506 µs | `parity-scale-codec` 3.7.5 | 1.22× / 1.06× | **Loss** / **Loss** (edge) |

---

## 3. Native C (`clever c`) — Containers (`Map`, `HashMap`, `Buf`)

### Ordered `Map<K, V>` (B+tree) vs Rust `BTreeMap`
Sources: [`docs/perf/MAP.md`](docs/perf/MAP.md) (2026-11-17 macOS vs faster of sys/mimalloc; 2026-11-21 aarch64 Linux after inline 8-byte key prefixes, vs sys allocator).

| Workload | `n = 10^3` | `n = 10^4` | `n = 10^5` | `n = 10^6` | Notes |
|---|---:|---:|---:|---:|---|
| `Map<U64, U64>` insert (macOS vs best sys/mimalloc) | 0.94× (tie) | **0.59×** | **0.80×** | **0.75×** | **Win** at `≥10^4` |
| `Map<U64, U64>` lookup (incl. build) | 1.00× (tie) | **0.77×** | **0.79×** | **0.72×** | Derived lookup-only at `10^6`: **0.68×** |
| `Map<U64, U64>` remove (incl. build) | 1.03× (tie) | **0.78×** | **0.82×** | **0.74×** | Derived remove-only at `10^6`: **0.74×** |
| `Map<U64, U64>` iterate (incl. build) | **1.14× (Loss)** | **0.92×** | **0.78×** | **0.62×** | 1k cursor loop reloads header; derived `10^6` iter-only: **0.46×** |
| `Map<U64, U64>` fresh-key insert / lookup / remove (`10^6`) | — | — | — | **0.74× / 0.62× / 0.75×** | **Win** |
| `Map<String, Buf<U64>>` insert (after 2026-11-21 inline prefix, Linux vs Rust sys) | **0.38×** | **0.54×** | **0.57×** | **0.57×** | Was 1.49–1.88× loss vs mimalloc before inline-prefix; not yet re-tested vs mimalloc |
| `Map<String, Buf<U64>>` lookup (after inline prefix, Linux vs Rust sys) | **0.42×** | **0.51×** | **0.51×** | **0.65×** | 2.03–2.15× speedup over pre-prefix Clever |
| Long-key `Map<String, U64>` (18–22 B keys, Linux vs Rust sys) | — | **0.59×** ins / **0.60×** lkp | **0.67×** ins / **0.61×** lkp | — | Blob-backed keys (`>8 B`) |

### `HashMap<U64, U64>` vs Rust `hashbrown` / `std`
Source: [`docs/perf/HASHMAP.md`](docs/perf/HASHMAP.md) (2026-11-17 macOS, loaded host; ratios are paired same-session alternating).

| Workload | Clever `FoldHasher` / Fastest Rust (`foldhash`/`FxHash`/`hashbrown`) | Clever `SipHash` / Rust `std` (`SipHash`) | Verdict |
|---|---:|---:|---|
| insert (`10^3` / `10^4` / `10^5` / `10^6`) | 1.31× / 1.20× / 1.20× / 1.07× | **0.87×** / **0.93×** / **0.69×** / **0.79×** | **Loss** vs fast Rust / **Win** vs `std` SipHash |
| lookup (`10^3` / `10^4` / `10^5` / `10^6`) | 1.14× / 1.21× / 1.43× / 1.46× | 0.98× / **0.87×** / **0.66×** / *(spike)* | **Loss** vs fast Rust |
| remove (`10^3` / `10^4` / `10^5` / `10^6`) | 1.38× / 1.66× / 1.55× / 1.56× | 0.97× / **0.83×** / **0.92×** / **0.84×** | **Loss** vs fast Rust / **Win** vs `std` SipHash |
| iterate (`10^3` / `10^4` / `10^5` / `10^6`) | 1.38× / **0.73×** / **0.76×** / 1.01× | **0.78×** / **0.74×** / **0.59×** / 0.97× | **Win** at `10^4–10^5`, **Loss** at `10^3` |
| `HashMap<Bytes, U64>` (`10^3` / `10^4` / `10^5` / `10^6`) | **0.82×** / 1.08× / 1.56× / 1.76× | **0.73×** / **0.77×** / 1.02× / 1.93× | **Loss** at `≥10^5` |
| pre-reserved insert (`10^3`–`10^6`) | 1.28–1.79× | **0.57–0.67×** (`≥10^4`) | **Loss** vs fast Rust |

### `Buf<T>` Growth vs Rust `Vec<T>` (after 2026-11-21 small-alloc slab fix)
Source: [`docs/perf/HASHMAP.md`](docs/perf/HASHMAP.md#L516-L596) (aarch64 Linux VM, fresh process, best of 15).

| Workload | `10^4` | `10^5` | `10^6` | `10^7` | Verdict |
|---|---:|---:|---:|---:|---|
| `u64Push` (Clever / Rust `Vec`) | 1.15× | 1.20× | 1.09× | 1.05× | **Loss** (small) / Tie (`10^7`) |
| `bytePush` (Clever / Rust `Vec`) | 1.83× | 1.32× | 1.18× | 1.07× | **Loss** |
| `recPush` (Clever / Rust `Vec`) | 1.00× | 1.05× | **0.94×** | **0.94×** | Tie / **Win** |
| `capPush` (pre-reserved) | 1.38× | 1.20× | 1.04× | 1.00× | **Loss** (small) / Tie (`≥10^6`) |
| `strPush` (`Buf<String>`) | **0.41×** | **0.38×** | **0.40×** | **0.40×** | **Win** (2.5–3.2× faster) |

---

## 4. Parallelism & Structured Async (18 Cores)

**Host:** Apple M5 Max (18 cores), macOS, quiet host. Source: [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md#L98-L139) (2026-11-13).

### Fork-Join (`par for`) vs Rust `rayon` (best of 7)

| Program | Size / Cut | Rust Side | Clever 18T | `rayon` 18T | Clever / `rayon` | Verdict |
|---|---|---|---:|---:|---:|---|
| `fib` | 30 / 0 | `fib` | 0.64 ms | 0.65 ms | 0.98× | Tie |
| `fib` | 35 / 0 | `fib` | 6.36 ms | 7.09 ms | **0.90×** | **Win** |
| `fib` | 35 / 22 | `fib` | 1.28 ms | 1.11 ms | 1.16× | **Loss** |
| `sort` (same alg) | 1M / 8192 | `sort` | 10.03 ms | 11.24 ms | **0.89×** | **Win** |
| `sort` (same alg) | 10M / 16384 | `sort` | 109.64 ms | 115.85 ms | **0.95×** | **Win** (edge) |
| `sort` vs library | 10M / 16384 | `par_sort_unstable` | 115.27 ms | 30.23 ms | 3.81× | **Loss** *(different algorithm: pdqsort vs merge sort)* |
| `tree` | 22 / 10 | `tree` | 0.30 ms | 0.53 ms | **0.57×** | **Win** |
| `tree` | 24 / 10 | `tree` / `boxtree` | 1.14 / 1.11 ms | 1.85 / 5.09 ms | **0.62×** / **0.22×** | **Win** |
| `enumtree` | 22 / 24 | `boxtree` | 1.21 / 4.19 ms | 1.44 / 4.44 ms | **0.84×** / **0.94×** | **Win** |
| `queens` | 12 / 13 / 14 | `queens` | 0.28 / 1.41 / 8.21 ms | 0.41 / 1.65 / 8.64 ms | **0.69×** / **0.85×** / **0.95×** | **Win** |

### Structured `suspend` Tasks vs Rust `tokio` (best of 5)

| Program | Params (`a, b, c`) | `sim` (1T) | Clever 18T | `tokio` 18T | Clever / `tokio` | Verdict |
|---|---|---:|---:|---:|---:|---|
| `crawl` | `20000, 16, 2000` | 44.39 ms | 32.81 ms | 53.54 ms | **0.61×** | **Win** |
| `crawl` (tiny work ~0.2 µs) | `20000, 16, 200` | 11.86 ms | 20.79 ms | 17.83 ms | 1.17× | **Loss** *(both slower on 18T than 1T)* |
| `pipeline` | `20000, 2000, 0` | 159.79 ms | 40.53 ms | 83.69 ms | **0.48×** | **Win** |
| `fanout` | `2000, 20000, 0` | 37.72 ms | 2.50 ms | 2.50 ms | 1.00× | Tie |
| `fanout` | `20000, 200, 0` | 252.86 ms | 8.51 ms | 11.29 ms | **0.75×** | **Win** |

---

## 5. Application Benchmark — `apps/kv` (RESP2 Server) vs Valkey 9.1.3 & Garnet 2.2.11

**Host:** Apple M5 Max (18 cores), macOS, `redis-benchmark` (`-c 50 --threads 4`) & `memtier_benchmark` (`-t 8 -c 25`, 200 conns, 1M keys). Source: [`apps/kv/README.md`](apps/kv/README.md) (2026-11-13).

| Benchmark | Clever `kv` (best mode) | Valkey 9.1.3 (best) | Garnet 2.2.11 | Notes |
|---|---|---|---|---|
| `redis-benchmark` **P1** (SET / GET / INCR / LPUSH / MGET) | **142.8k / 153.8k / 148.1k** / 137.9k / **148.1k** ops/s | 117.6k / 121.2k / 133.3k / **142.8k** / 142.8k ops/s | — | `kv` wins 4/5; Valkey wins LPUSH (142.8k vs 137.9k) |
| `redis-benchmark` **P16** (SET / GET / INCR / LPUSH / MGET) | **2.35M / 2.35M / 2.22M / 2.35M / 1.74M** ops/s | 1.67M / 1.90M / 1.90M / 1.67M / 0.71M ops/s | — | **Win** across all 5 (**1.17–2.45×** higher) |
| `memtier` 1:10 **P1** / **P16** | 199k / **2.47M** (`--shards 2`) | **204k** / 1.77M | 104k / 1.61M | Valkey wins P1 (204k vs 199k); `kv` hits macOS loopback ceiling (~2.5M) at P16 |
| `memtier` 1:1 **P1** / **P16** | **208k** / **2.45M** (`--shards 2`) | 201k / 1.53M | 102k / 1.64M | **Win** |
| **Memory RSS (1M keys × 16 B)** | **117 B/key** (67 B logical) | **85 B/key** (65 B `used_memory`) | — | **Loss (+38% RSS)** due to arena doubling keeping outgrown blocks resident |

---

## 6. Verified Direct WebAssembly (`clever wasm --direct`) vs Clang/LLVM Wasm & Rust

**Host:** Apple Silicon, Node v24.14.1 / V8 13.6, 15 alternating rounds, medians (`bench/wasm_direct/run.sh`). Ratio < 1.00× means `clever wasm --direct` (zero Clang/LLVM, 792 Lean soundness theorems in `proofs/wasm_audit.lean`) is faster. Source: [`docs/perf/WASM-DIRECT.md`](docs/perf/WASM-DIRECT.md) (2026-11-22, commit `e1b833c0`).

| Workload | `wasm --direct` | LLVM Wasm | Rust (default) | Rust (`+simd128`) | Direct / LLVM (wins) | Direct / Best Rust |
|---|---:|---:|---:|---:|---:|---:|
| Poseidon2 perm (lazy) | **1,441 ns** | 1,558 ns | 1,281 ns | 2,190 ns | **0.924× (15/15)** | 1.125× |
| SHA-256 1 MiB (hw-intrinsic export) | 383 MiB/s | 538 MiB/s | 573 MiB/s | 566 MiB/s | **1.408× (0/15, Loss)** | 1.498× |
| SHA-256 1 KiB / 64 B | 355 / 176 MiB/s | 500 / 249 MiB/s | 531 / 251 MiB/s | 521 / 247 MiB/s | **1.408× / 1.420× (Loss)** | 1.496× / 1.427× |
| SHA-256 portable 1 MiB | **527 MiB/s** | 485 MiB/s | — | — | **0.920× (15/15)** | — |
| SHA-512 1 MiB (hw-intrinsic export) | 746 MiB/s | 908 MiB/s | 904 MiB/s | 848 MiB/s | **1.216× (0/15, Loss)** | 1.211× |
| SHA-512 1 KiB / 64 B | 653 / 296 MiB/s | 786 / 371 MiB/s | 784 / 346 MiB/s | 735 / 332 MiB/s | **1.206× / 1.255× (Loss)** | 1.201× / 1.172× |
| SHA-512 portable 1 MiB | **813 MiB/s** | 719 MiB/s | — | — | **0.884× (15/15)** | — |
| BLAKE2b-512 1 MiB / 1 KiB | 1,281 / 1,211 MiB/s | 1,530 / 1,473 MiB/s | 1,558 / 1,514 MiB/s | 1,556 / 1,514 MiB/s | 1.195× / 1.216× (**Loss**) | 1.216× / 1.249× |
| SHA3-256 1 KiB | 784 MiB/s | 796 MiB/s | 819 MiB/s | 817 MiB/s | 1.015× (Tie) | 1.044× (Tie) |
| Keccak-f[1600] | 164 ns | 158 ns | — | — | 1.036× (Tie) | — |
| X25519 scalar mult | 57.6 µs | 51.6 µs | 37.5 µs | 37.9 µs | 1.115× (**Loss**) | 1.538× (**Loss**) |
| Ed25519 verify (64 B) | 83.4 µs | 62.3 µs | 37.3 µs | 37.7 µs | 1.338× (**Loss**) | 2.230× (**Loss**) |
| ML-KEM-768 keygen | 18.9 µs | 17.3 µs | 16.9 µs | 12.3 µs | 1.090× (**Loss**) | 1.537× (**Loss**) |
| ML-KEM-768 encaps | 21.9 µs | 19.6 µs | 20.2 µs | 15.5 µs | 1.121× (**Loss**) | 1.415× (**Loss**) |
| ML-KEM-768 decaps | 28.0 µs | 24.4 µs | 25.5 µs | 18.3 µs | 1.152× (**Loss**) | 1.531× (**Loss**) |
| `HashMap` insert / lookup (`10^5`) | 2.44 / 3.69 ms | 2.19 / 3.11 ms | — | — | 1.119× / 1.185× (**Loss**) | — |
| `Map` (B+tree) insert (`10^5`) | **6.93 ms** | 10.82 ms | — | — | **0.638× (15/15, Win)** | — |
| `Buf<Rec>` `sortBy` (`10^5`) | 4.08 ms | 2.39 ms | — | — | 1.712× (**Loss**) | — |
| `Buf<String>` `sort` (`10^5`) | 22.05 ms | 13.45 ms | — | — | 1.639× (**Loss**) | — |
| `Map<String, Buf>` insert (`10^5`) | 11.55 ms | 9.89 ms | — | — | 1.170× (**Loss**) | — |

**Code size caveat:** `wasm --direct` modules are currently **1.3–4.4×** the LLVM route's byte size. Float primitives are not yet emitted on `--direct`.

---

## 7. JavaScript (`clever js`) vs Wasm & `@noble`

**Host:** Apple M5 Max, Node v24.14.1, 7 alternating rounds (`bench/js/run.sh`, loaded host). Source: [`docs/perf/JS.md`](docs/perf/JS.md) (2026-11-11).

| Workload | Clever Wasm | Clever JS | `@noble` (pure JS) | JS / Wasm | JS / `@noble` | Verdict vs `@noble` |
|---|---:|---:|---:|---:|---:|---|
| SHA-256, 1 KiB | 2.56 µs | 4.21 µs | 3.99 µs | 1.65× | 1.06× | Tie (edge) |
| BLAKE2b-512, 1 KiB | 0.90 µs | 13.68 µs | 14.56 µs | 15.2× | **0.94×** | **Win** |
| SHA3-256, 1 KiB | 1.60 µs | 10.55 µs | 17.73 µs | 6.6× | **0.59×** | **Win** |
| Keccak-f[1600] | 0.22 µs | 1.36 µs | 2.51 µs | 6.3× | **0.54×** | **Win** |
| X25519 scalar mult | 75.1 µs | 1.19 ms | 682 µs | 15.8× | 1.74× | **Loss** *(32-bit limbs vs `@noble` `bigint`)* |
| Ed25519 verify, 64 B | 82.9 µs | 3.74 ms | 727 µs | 45× | 5.14× | **Loss** *(32-bit limbs vs `@noble` `bigint`)* |
| Poseidon2 `perm_chain_xor(100)` | 435 µs | 2.27 ms | — | 5.2× | — | — |

---

## 8. GPU — CUDA (`clever cuda`) vs 3rd-Party SOTA (`supranational/sppark`, NVIDIA `cuda-samples`) & Silicon Roofline

**Hardware:**
- **RTX PRO 6000 Blackwell (`sm_120`, 96 GB, CUDA 13.0, Driver 580.82.07)** + 48-thread AMD EPYC 9B45 host (`de67a227`, compiled under `CLEVER_TV=strict`, 13/13 GPU differential tests / 804/804 calls passing, **0 stack frame & 0 spills**).
- **A100-SXM4-40GB (`sm_80`, 108 SMs, 1,410 MHz):** measured `1,365.3 GB/s` HBM2e · `15.95 TFLOPS` FP32 FMA · `9.72 TIMAD/s` INT32 (`99.7%` spec) · `1,069.6 Bmul64/s`.
- **L4 (`sm_89`, 58 SMs, 2,040 MHz):** measured `231.9 GB/s` GDDR6 · `29.06 TFLOPS` FP32 FMA · `7.57 TIMAD/s` INT32 (`100.0%` spec) · `721.7 Bmul64/s`.

Full report, SASS counts, and hardware roofline analysis: [`docs/perf/CUDA-BLACKWELL.md`](docs/perf/CUDA-BLACKWELL.md) (2026-11-22). *(Note: Colab's G4 Blackwell pool returned 503 during the follow-up `sppark` run, so the same-session 3rd-party SOTA & silicon ceilings were measured on both A100 and L4 alongside our live Blackwell numbers.)*

### 256-bit Pasta `Fq` Montgomery Mul (`1,048,576 × 256` = 268.44M muls, bit-exact `354f99dd905b6879`)

| Implementation | A100 (`sm_80`) | L4 (`sm_89`) | Blackwell (`sm_120`) | SASS Insns (`80`/`89`) | % of Raw 25-`mul64` Peak (A100/L4) |
|---|---:|---:|---:|---:|---:|
| **`supranational/sppark` (`0803310`, 8×32-bit PTX CIOS)** | **7.61 ms** (`35.29 B/s`) | **9.78 ms** (`27.44 B/s`) | — | **240 / 232** | **82.5% / 95.0%** |
| **Clever CUDA (`de67a227`, fused 64-bit PTX carry)** | **11.14 ms** (`24.10 B/s`) | **11.59 ms** (`23.16 B/s`) | **3.19 ms** (`84.11 B/s`) | 440 / 448 | **56.3% / 80.2%** |
| Idiomatic CUDA C++ (`ref_fq.cu`, `nvcc -O3`) | 11.75 ms (`22.84 B/s`) | 15.53 ms (`17.29 B/s`) | 4.63 ms (`58.00 B/s`) | 584 / 584 | 53.4% / 59.9% |

- Clever beats idiomatic CUDA C++ by **1.06×–1.45×** (`440` vs `584` SASS insns) and reaches **68.3% of `sppark` on A100 / 84.4% on L4** (`sppark` uses 8×32-bit limbs with interleaved `mad.lo.cc.u32`/`madc.hi.cc.u32` CIOS in 240 SASS insns & 32 regs).

### N-body (`N = 65,536`, 4.29B pairs) vs NVIDIA `cuda-samples` (`__shared__`-tiled + `rsqrtf`)

| Variant | A100 (`sm_80`, % FP32 peak) | L4 (`sm_89`, % FP32 peak) | Blackwell (`sm_120`) | Accuracy |
|---|---:|---:|---:|---|
| **Clever CUDA Exact F32** | 23.20 ms (`3.70 TF`, 23.2%) | 22.77 ms (`3.77 TF`, 13.0%) | **11.07 ms (`7.76 TF`)** | `max_ulp = 0` (99.5% of untiled CUDA) |
| **Clever CUDA FastF32** | 16.91 ms (`5.08 TF`, 31.9%) | 18.88 ms (`4.55 TF`, 15.7%) | **9.26 ms (`9.27 TF`)** | bit-exact w/ untiled fast (98.6%) |
| Untiled Fast + `rsqrtf` | 11.69 ms (`7.35 TF`, 46.1%) | 15.12 ms (`5.68 TF`, 19.5%) | — | `rsqrtf` alone buys 1.25–1.47× |
| **SOTA `__shared__`-Tiled + `rsqrtf`** | **9.26 ms (`9.27 TF`, 58.1%)** | **9.65 ms (`8.90 TF`, 30.6%)** | — | Clever Fast is **51–55%** (`1.83–1.96×` gap) |

### Poseidon2 Goldilocks-12 (`16.78M` perms, bit-exact `2957ff9798d57db8`) & Vesta MSM

| Implementation | A100 (`sm_80`) | L4 (`sm_89`) | Blackwell (`sm_120`) | Regs / Spills (`sm_80`/`89`) |
|---|---:|---:|---:|---|
| **`sppark` `gl64_t` (lazy)** | **40.32 ms** (`416.1 M/s`) | **51.20 ms** (`327.7 M/s`) | — | **42 regs / 0 B spill** |
| **`sppark` `gl64_t` (canonical)** | 47.41 ms (`353.9 M/s`) | 67.31 ms (`249.2 M/s`) | — | **44 regs / 0 B spill** |
| **Clever CUDA `permuteLazy`** | 62.18 ms (`269.8 M/s`) | 93.13 ms (`180.2 M/s`) | **14.68 ms** (`1,143.2 M/s`) | 80 regs / 0 B spill (**64.8% A100 / 55.0% L4** of `sppark`) |
| Idiomatic CUDA C++ (`ref_poseidon2.cu`) | 65.79 ms (`255.0 M/s`) | 87.73 ms (`191.2 M/s`) | 14.16 ms (`1,185.1 M/s`) | 72 regs / 0 B spill |
| **Clever CUDA `permuteFast` (canon)** | **212.84 ms** (`78.8 M/s`) | **350.42 ms** (`47.9 M/s`) | 16.07 ms (`1,043.8 M/s`) | **255 regs / 112 B stack spill cliff!** |
| **Vesta MSM Bucket Sums** (`2.10M` EC adds) | — | — | **1.14 ms** (`1,844.5 M/s`, 27.8× 48-core EPYC) | 132 regs / 0 B spill (`sm_120`) |

---

## 9. GPU — Metal (`clever metal`) on Apple M5 Max

**Host:** Apple M5 Max, macOS, quiet host (load 3.8–5.5). Source: [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md#L140-L167) (2026-11-13).

| Workload | Clever Metal | Clever CPU | Notes |
|---|---:|---:|---|
| **N-body** (`16,384` bodies, exact `F32`) | **10.47–10.80 ms** (25 pairs/ns) | 202–204 ms (1 core) | **19× faster** than 1-core CPU; bit-identical checksum |
| **N-body** (`16,384` bodies, `FastF32`) | **2.28–2.32 ms** (117 pairs/ns) | 202–204 ms (1 core) | **88× faster** than 1-core CPU (up to 20,224 ULP diff) |
| **`par reduce` max of `2^24` `U64`** | 1.13–2.38 ms median (0.96 ms best) | **0.82–0.83 ms** median (0.69 ms best, 18 cores) | **Loss on quiet host:** 18-core CPU beats Metal (memory-bandwidth bound + dispatch overhead) |

---

## 10. Compile Times

### `clever c` Translation Validation Overhead (`lib/crypto`, 20 files, 3 runs)
Source: [`docs/perf/SCOREBOARD.md`](docs/perf/SCOREBOARD.md#L168-L183) (2026-11-13).

| Metric | `--tv=off` | `--tv=on` (default) | Overhead |
|---|---:|---:|---:|
| Sum of per-file means (20 files) | 32.81 s | 39.06 s | **+19.1%** |
| Sum of per-file best (20 files) | 30.71 s | 36.38 s | **+18.5%** |

### `clever wasm --direct` vs `clever wasm` (LLVM) Compile Time (slowest `lib/crypto` modules)
Source: [`docs/perf/WASM-DIRECT.md`](docs/perf/WASM-DIRECT.md#L137-L140) (2026-11-22).

| Module | `wasm --direct` | LLVM Wasm | Winner |
|---|---:|---:|---|
| `x448.clv` | **2.2 s** | 2.8 s | Direct |
| `ed448.clv` | **3.6 s** | 4.7 s | Direct |
| `vesta.clv` | **6.0 s** | 12.4 s | Direct (2.1× faster) |
| `montfield.clv` | **11.1 s** | 16.4 s | Direct (1.5× faster) |
| `bn254.clv` | 30.3 s | **11.3 s** | LLVM |
| `bls12381.clv` | 32.3 s | **21.3 s** | LLVM |
| `groth16.clv` | 33.0 s | **20.2 s** | LLVM |
| `ecdsa.clv` | 37.1 s | **32.9 s** | LLVM |

---

## Summary of Open Performance Gaps (No Sugarcoating)

Every clear loss currently open across the codebase:

1. **Native crypto vs hand-written assembly:** Canonical Poseidon2 (`3.31×` Plonky3; lazy wins at `0.85×`), P-256 ECDH vs AWS-LC asm (`1.62×`; beats RustCrypto `p256` at `0.49×`), BLS12-381 pairing vs `blst` asm (`1.28×`), X25519 vs AWS-LC asm (`1.07×`), SHA-256 64 B / SHA-512 1 MiB vs Rust hw `sha2` (`1.06×`).
2. **Native stdlib & data structures:** `HashMap` vs `hashbrown` + `foldhash`/`FxHash` (`1.07–1.79×` slower), `JsonValue` parse vs `sonic-rs` (`1.11–1.57×`), SCALE encode (`1.22×`), `Buf` push at small sizes (`1.15–1.83×`), `Map<U64,U64>` 1k iterate (`1.14×`), dense `String.find` (`1.25×`), `apps/kv` RSS memory (`117` vs `85 B/key` for Valkey).
3. **Parallelism / Async edge cases:** `par for` merge sort vs `rayon::par_sort_unstable` (`3.81×`, different algorithm), `fib` cut 22 (`1.16×`), tiny `crawl` (`1.17×`).
4. **Verified Direct Wasm (`--direct`):** `Buf` sort (`1.64–1.71×` LLVM), `sha256`/`sha512` intrinsic exports (`1.41×`/`1.22×` LLVM — slower than our own portable SHA-2!), Ed25519 (`1.34×` LLVM / `2.23×` Rust), BLAKE2b (`1.20×` LLVM), ML-KEM vs Rust `+simd128` (`1.42–1.53×`), module size (`1.3–4.4×` LLVM), no float primitives yet.
5. **JavaScript target:** Elliptic curves X25519 (`1.74×`) and Ed25519 (`5.14×`) vs `@noble` (32-bit limbs vs `bigint`).
6. **GPU:** Metal `par reduce` loses to 18-core CPU on a quiet host. On CUDA vs 3rd-party SOTA ([`docs/perf/CUDA-BLACKWELL.md`](docs/perf/CUDA-BLACKWELL.md)): 256-bit Pasta `Fq` reaches **68% (A100) / 84% (L4)** of `sppark`'s 8×32-bit PTX CIOS (`440` vs `240` SASS insns); N-body FastF32 is **51–55%** of NVIDIA `cuda-samples` SOTA due to missing `rsqrtf` (`1.25–1.47×`) and `__shared__` tiling (`1.15–1.26×`); Poseidon2 `permuteLazy` reaches **55–65%** of `sppark` `gl64_t` (80 vs 42 regs), and canonical `permuteFast` hits a **255-reg / 112 B stack spill cliff** on `sm_80`/`sm_89`.
