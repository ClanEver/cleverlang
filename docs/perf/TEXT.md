# Text: lib/std's strings, float text, UTF-8, search and Base64 against Rust

`bench/text/run.py` builds `bench/text/text.clv` (`clever c`, clang `-O3 -mcpu=native`)
against a standard library and `bench/text/rust` (cargo `--release`, `-C target-cpu=native`,
LTO, one codegen unit), then for every row runs each implementation as a fresh process (best
of 7 runs inside it) for 9 rounds, the order alternating. Ratio = the median of the paired
ratios Clever / competitor (below 1: Clever faster), with the rounds Clever won; within 5%
of 1 is a tie. One thread everywhere. Rows whose outputs are the same text must give the
same checksum (the float formatters' layouts differ: ECMAScript's `1e+21` against ryu's
`1e21`).

Competitors, each in its fastest configuration: `ryu` 1.0.23 and `zmij` 1.0.23
(`format_finite` into a reused buffer), `itoa` 1.0.19, Rust std `str::parse` (Eisel–Lemire)
and `fast-float2` 0.2.4, `atoi_simd` 0.16.1 (NEON), Rust std `str::from_utf8` and
`simdutf8` 0.1.5 (`basic`, NEON), `memchr` 2.8.3 (`memmem::Finder`, built once, NEON) and
Rust std `str::matches`, `base64` 0.22.1 (`STANDARD`) and `base64-simd` 0.8.0 (NEON).

Inputs (`text_bench gen`): 10^5 doubles (random finite bit patterns; cents: r mod 10^7 /
100), 10^5 u64 (uniform; mixed lengths r >> (r' mod 64)), their texts one per line (ryu /
itoa), UTF-8 texts of 16 KiB and 1 MiB (ASCII; Latin and emoji: one letter in 8 from the
other range; CJK), a 1 MiB haystack of English words with `needle` every 12,000 words, 1 MiB
of random bytes.

## 2026-11-17: before and after (stream `std-text`)

Host: Apple M5 Max, macOS 27.3, under the host benchmark lock. The load average was 40–76
during the runs (1-minute; 94–123 over 5 and 15 minutes: other streams' builds and tests; it
had stayed above 10 for over 10 minutes, so the run was made anyway; an earlier run at load
27–32 gave the same picture, ratios within about 0.1–0.3 of these, Base64 decode 1.04).
Before: main at 2187d47 (its compiler and `lib/std`; `parseF64In` / `parseU64In` shimmed
as `parseF64(String(range))`, what the old API needed; no Base64). After: branch
`work/std-text` (the UTF-8 rows rerun after the ASCII-prefix commit, load 49–51). Raw data: `docs/perf/data/text-before.json`,
`text-after.json`. The formatters' 10^5 values are generated before the clock starts on both
sides (driver.c and text_bench; the first run generated them inside Clever's timed loop
only, which charged Clever about 1.5 ms of splitmix64 on the F64 rows).

| Row | Clever before | Clever after | Competitor: time, ratio before -> **after** (rounds won) |
|---|---:|---:|---|
| F64 text, random bits (10^5) | 201,590 us | 4,034 us | ryu 3,066 us: 60.2 -> **1.29** (0/9); zmij 2,386 us: 85.5 -> **1.69** (0/9) |
| F64 text, cents | 42,309 us | 2,425 us | ryu 3,081 us: 11.8 -> **0.78** (9/9, win); zmij 1,143 us: 30.0 -> **2.11** (0/9) |
| U64 text, uniform | 5,999 us | 892 us | itoa 955 us: 5.6 -> **0.95** (7/9, tie) |
| U64 text, mixed lengths | 3,541 us | 1,080 us | itoa 1,226 us: 2.8 -> **0.87** (9/9, win) |
| F64 parse, random bits | 162,478 us | 3,170 us | std 2,938 us: 48.1 -> **1.05** (0/9, tie); fast-float2 2,772 us: 53.0 -> **1.11** (0/9) |
| F64 parse, cents | 144,172 us | 1,242 us | std 1,089 us: 129 -> **1.13** (0/9); fast-float2 984 us: 139 -> **1.29** (0/9) |
| U64 parse, uniform | 9,272 us | 2,054 us | std 2,071 us: 3.4 -> **0.98** (7/9, tie); atoi_simd 1,328 us: 6.0 -> **1.64** (0/9) |
| U64 parse, mixed | 6,126 us | 1,595 us | std 1,455 us: 3.2 -> **1.09** (0/9); atoi_simd 1,083 us: 4.4 -> **1.43** (0/9) |
| UTF-8 ASCII 16 KiB | 10.1 us | 0.2 us | std 0.4 us: 20.5 -> **0.56** (9/9, win); simdutf8 0.1 us: 62 -> **1.72** |
| UTF-8 ASCII 1 MiB | 647 us | 15.4 us | std 27.7 us: 20.6 -> **0.55** (9/9, win); simdutf8 10.8 us: 44 -> **1.45** |
| UTF-8 Latin 1 MiB | 1,223 us | 362 us | std 1,027 us: 1.01 -> **0.35** (9/9, win); simdutf8 116 us: 10.3 -> **3.25** |
| UTF-8 CJK 1 MiB | 959 us | 360 us | std 841 us: 1.10 -> **0.43** (9/9, win); simdutf8 116 us: 8.9 -> **3.13** |
| UTF-8 emoji 1 MiB | 956 us | 450 us | std 928 us: 1.12 -> **0.48** (9/9, win); simdutf8 116 us: 9.0 -> **3.88** |
| find, rare 6-byte needle, 1 MiB | 738 us | 106 us | memmem 28.3 us: 23.0 -> **3.74**; std 193 us: 3.4 -> **0.56** (9/9, win) |
| find, common `the `, 1 MiB | 1,403 us | 235 us | memmem 387 us: 3.3 -> **0.60** (9/9, win); std 1,406 us: 0.85 -> **0.15** (win) |
| Base64 encode 1 MiB | none | 307 us | base64 327 us: **0.94** (7/9, tie); base64-simd 111 us: **2.76** |
| Base64 decode 1 MiB | none | 422 us | base64 327 us: **1.29** (0/9); base64-simd 157 us: **2.73** |

What changed (SPEC-v3 §17.2.1, §17.13): Schubfach float text instead of Burger–Dybvig on
big integers; Eisel–Lemire parsing with 8-digit reads instead of big integers; 8-digit
integer text; one cutoff instead of a division per digit when parsing integers; the
prelude's UTF-8 check as a 64-byte ASCII prefix loop, then a shift-based state machine on
two halves at once (the prefix loop: ASCII 1 MiB 38 -> 14 us in an A/B, 0.37); Clinger's fast
path before Eisel–Lemire for short exact decimals (cents: 1,945 -> 1,655 us in an A/B, 0.85); a SWAR
first-and-last-byte search; whole-range copies in replace / split / lines; a new Base64
module. Every fast path keeps its old code as a reference and a law comparing the two
(tested, not proven; §17.2.1 lists the sweeps).

## Open gaps

- **SIMD.** simdutf8 (1.5–1.7x on ASCII, 3.1–3.9x otherwise), memchr's memmem on a rare needle (3.7x), base64-simd
  (2.7–2.8x) and atoi_simd (1.4–1.6x) use NEON. `std` cannot: it must run on the JS target,
  whose `w32` legalization has no vectors (SPEC-v3 §11.1). `bench/utf8` and
  `bench/base64` already have Clever vector code at simdutf's speed for the C target; a
  scalarization of `Vec` for `w32` would let `std` use it.
- **Float text** 1.3x ryu and 1.7x zmij on random bits (cents: 0.78 of ryu, 2.1x zmij):
  Clever's checked arithmetic (about 15 overflow / bounds tests in Schubfach, each never
  taken) and the buffer's copy-on-write checks per store; zmij also writes its digits with
  fewer multiplies.
- **F64 parse** 1.1–1.3x fast-float2: the per-digit loop for fewer than 8 digits and the
  result wrapped twice (`Result<U64>`, then `Result<F64>`).
- **Base64 decode** 1.04 (load 31) to 1.29 (load 40) of the `base64` crate: reading the 8
  characters with one load instead of 8 byte reads was tried and was 5% slower.
