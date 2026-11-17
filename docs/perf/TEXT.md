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

## 2026-11-17: rerun after the review fixes, at a quiet load

After the review fixes (strict Base64 decoding: the invalid-byte marker is all ones;
`ftFromDecimal`'s quotient for long decimals, a path no row here takes), at **load 8.6**
(1-minute, start and end; 25 over 5 minutes), the same runner, 9 rounds alternating, best of
7 runs per process, 1 thread, under the host benchmark lock. Raw data:
`docs/perf/data/text-after-review.json`. These numbers replace the load-40-76 ones above
as the current ones; the host was about 25% faster for every implementation, and the
ratios mostly held. The reviewer's F64 parse rerun at load 10.3 (1.31x std, 1.40x
fast-float2 on cents) did not reproduce here.

| Row | Clever | Competitor: time, **ratio** (rounds Clever won) |
|---|---:|---|
| F64 text, random bits (10^5) | 2,959 us | ryu 2,380 us: **1.25** (0/9); zmij 1,826 us: **1.63** (0/9) |
| F64 text, cents | 1,798 us | ryu 2,310 us: **0.78** (9/9, win); zmij 876 us: **2.07** (0/9) |
| U64 text, uniform | 695 us | itoa 769 us: **0.90** (9/9, win) |
| U64 text, mixed lengths | 747 us | itoa 1,020 us: **0.74** (9/9, win) |
| F64 parse, random bits | 2,401 us | std 2,351 us: **1.02** (1/9, tie); fast-float2 2,233 us: **1.08** (0/9) |
| F64 parse, cents | 930 us | std 872 us: **1.05** (1/9, tie at the edge); fast-float2 807 us: **1.15** (0/9) |
| U64 parse, uniform | 1,625 us | std 1,664 us: **0.97** (7/9, tie); atoi_simd 1,161 us: **1.43** (0/9) |
| U64 parse, mixed | 1,214 us | std 1,154 us: **1.05** (0/9, tie at the edge); atoi_simd 1,016 us: **1.18** (0/9) |
| UTF-8 ASCII 16 KiB | 0.2 us | std 0.3 us: **0.60** (9/9, win); simdutf8 0.1 us: **1.75** |
| UTF-8 ASCII 1 MiB | 9.4 us | std 17.0 us: **0.57** (9/9, win); simdutf8 8.8 us: **1.07** |
| UTF-8 Latin 1 MiB | 188 us | std 816 us: **0.24** (9/9, win); simdutf8 70.8 us: **2.65** |
| UTF-8 CJK 1 MiB | 192 us | std 584 us: **0.33** (9/9, win); simdutf8 70.8 us: **2.71** |
| UTF-8 emoji 1 MiB | 200 us | std 689 us: **0.29** (9/9, win); simdutf8 70.8 us: **2.82** |
| find, rare 6-byte needle, 1 MiB | 79.4 us | memmem 20.9 us: **3.79**; std 150 us: **0.51** (9/9, win) |
| find, common `the `, 1 MiB | 165 us | memmem 258 us: **0.62** (9/9, win); std 1,286 us: **0.13** (win) |
| Base64 encode 1 MiB | 200 us | base64 243 us: **0.82** (9/9, win); base64-simd 82.7 us: **2.42** |
| Base64 decode 1 MiB | 313 us | base64 243 us: **1.29** (0/9); base64-simd 118 us: **2.64** |

Base64 decode's ratio to the `base64` crate is 1.29 as before the fix (the new marker
changes only the table's values, not the code); no separate A/B of the fix was run. The
prefix-loop A/B quoted above (ASCII 1 MiB 38 -> 14 us) is that A/B's own pair; the 15.4 us
in the first table is the full run's median.

## 2026-11-17 (night): Base64 decoding in vectors (branch `perf/base64-decode`)

`base64Decode` takes 64 characters to 48 bytes at a time: `deinterleave4`, two `lookup64`
per character, `interleave3` (one `LD4`, eight `TBL`, one `ST3` per block on NEON), a flag
or-ed across the blocks for a character outside the alphabet, the scalar loops for the last
group and the rest (SPEC-v3 §17.13). Same runner, 7 rounds, best of 7 per process, load
3.3, before = main at 17a76692. Raw data: `docs/perf/data/text-base64-decode-before.json`,
`text-base64-decode-after.json`.

| Row | Clever before | Clever after | Competitor: time, ratio before -> **after** (rounds won) |
|---|---:|---:|---|
| Base64 decode 1 MiB | 310.2 us | 81.2 us | base64 240 us: 1.29 -> **0.33** (7/7, win); base64-simd 117 us: 2.68 -> **0.69** (7/7, win) |
| Base64 encode 1 MiB (not changed) | 61.6 us | 61.4 us | base64 242 us: 0.26 -> 0.25; base64-simd 82–89 us: 0.75 -> 0.72 (6/7) |

The JS target (`bench/text/js/run.py`: `clever js`, Node, the exports of
`bench/text/js/b64.clv` on 1 MiB, 7 rounds, before and after alternating, best of 5 per
process):

| Row | before | after | after / before |
|---|---:|---:|---:|
| Base64 decode 1 MiB, JS | 1.83 ms | 1.93 ms | **1.06** |
| Base64 encode 1 MiB, JS | 97.8 ms | 1.05 ms | **0.011** |

The encoder's number is the vector encoder of the evening: on the targets without vectors
`lookup64` was a tree of 63 selects per byte. A lookup in a constant table is now one load
from a 256-byte data segment (`Flow/Scalarize.lean`, SPEC-v1 §7.1). Without that the vector
decoder measured 185 ms per MiB on JS (94 times the scalar one); with it decoding is 6%
slower there than the scalar loop was (two table loads per character against one), and
`std` cannot choose per target.

## 2026-11-17 (night): UTF-8 validation with vectors on the C target (stream `utf8-native`)

`strIsUtf8`, what `String(b)`, `String.fromUtf8` and `b.isUtf8()` check, has a second body
on the optimized C build: `strIsUtf8Vec`, the Keiser–Lemire lookup algorithm of
`bench/utf8` in `Vec<U8, 16>` code, 128 bytes a step (one test when they are all ASCII),
the state machine below 64 bytes. The choice is the new attribute `@native(strIsUtf8Vec)`
on the state machine, which stays the reference and is what the interpreter, the Lean
model, wasm and JS run (SPEC-v1 §8.5, SPEC-v3 §17.2.1).

Same runner (`bench/text/run.py --rows utf8 --rounds 7`: a fresh process per sample, best of
7 calls inside it, implementations alternating), same host, under the host benchmark lock.
Before = main at d7f08c7 (its compiler and `lib/std`), after = branch `perf/utf8-native`;
the pair was run twice in one lock hold in the order before, after, before, after (load
12.0–13.6, 1-minute) and the after once more later (load 3.2). The raw samples are not
committed (SPEC-v3 §0.3 rule 8); the table holds each run's medians.

| Row | Clever before | Clever after | simdutf8 | Clever / simdutf8 before -> **after** (rounds won) | Clever / Rust std before -> **after** |
|---|---:|---:|---:|---|---|
| UTF-8 ASCII 16 KiB | 0.154, 0.155 us | 0.081, 0.078 us | 0.086, 0.081 us | 1.79, 1.79 -> **0.94, 0.94** (7/7, 7/7; third run 0.94) | 0.62 -> **0.32** |
| UTF-8 ASCII 1 MiB | 9.54, 9.50 us | 9.04, 8.96 us | 8.75, 8.21 us | 1.10, 1.10 -> **1.04, 1.07** (0/7; third run 1.02, 3/7) | 0.56 -> **0.56** |
| UTF-8 Latin 1 MiB | 190.9, 194.1 us | 71.8, 67.2 us | 70.3, 65.8 us | 2.71, 2.76 -> **1.02, 1.02** | 0.25 -> **0.09** |
| UTF-8 CJK 1 MiB | 192.8, 191.8 us | 71.8, 67.2 us | 70.3, 67.8 us | 2.74, 2.73 -> **1.02, 1.02** | 0.31–0.36 -> **0.12–0.13** |
| UTF-8 emoji 1 MiB | 220.6, 208.0 us | 71.8, 71.3 us | 70.3, 70.0 us | 3.14, 2.96 -> **1.02, 1.02** | 0.30–0.33 -> **0.10** |

Every row is within 5% of simdutf8 except ASCII 1 MiB in one of the three runs (1.07).
That row is one call of about 9 us per sample, in a process that is under 100 us old: the
same two binaries give 10.7–12.4 us / 11.0–11.8 us (Clever / simdutf8) at 7 calls,
9.2–10.7 / 8.3–9.5 at 50 and **7.1–7.4 / 7.1–7.2 us at 2000 calls (1.01)**, so the row
measures the first calls of a cold process more than the loop. With `--reps 50 --rounds 11`
the runner gave 1.10 after and 1.17 before. The loop is at the memory's speed: three
shapes of it (128 bytes a test, 64 as simdutf8, an ASCII-only prefix loop) take 7.66 us
each over 1 MiB in one warm process.

**JS** (the target that must not change; `clever js`, Node 24.14.1, the export called on a
buffer in the module's memory, best of 7 x 5 passes, 9 rounds alternating, load 6.7): the
module of a program that checks UTF-8 is **byte-identical** before and after (`cmp`), and
so is the wasm C. Timed all the same: ASCII 16 KiB 1.2 -> 1.2 us, ASCII 1 MiB 76.1 -> 76.1
us, Latin 2,094 -> 2,075 us, CJK 2,560 -> 2,613 us, emoji 2,055 -> 2,050 us (0.98–1.02,
the noise of one file timed twice). What the choice per target avoids: `bench/utf8`'s
vector code as the JS target runs it (each lane a scalar) takes 55.3 us, 3,522 us and
113,000–120,000 us on the same inputs, **45–56 times** the state machine.

Tried and not kept (one warm process, 64 MiB of passes per sample, 9 rounds alternating,
ns per call; `v0` is what landed):

| Variant | ASCII 16 KiB | ASCII 1 MiB | Latin / CJK / emoji 1 MiB | Verdict |
|---|---:|---:|---:|---|
| v0: 128 bytes a step, one ASCII test, then two blocks of 64 | 80.6 | 7,664 | 71,580 / 72,016 / 71,005 | landed |
| 64 bytes a step, one test each (simdutf8's shape) | 101.3 | 7,674 | 70,141 / 70,697 / 69,624 | rejected: 2% on non-ASCII for 26% on short ASCII |
| an ASCII-only prefix loop before v0 | 90.5 | 7,663 | 71,277 / 72,242 / 70,800 | rejected: nothing at 1 MiB, 12% slower at 16 KiB |
| ASCII runs 256 bytes a test inside an index loop | 81.1 | 7,861 | 91,369 / 91,402 / 91,346 | rejected: non-ASCII 27% slower |

## Open gaps

- **SIMD** (updated 2026-11-17, evening). The reason given here before ("`std` cannot: the
  JS target's `w32` legalization has no vectors") was out of date: `Flow/Scalarize.lean`
  runs `Vec` code there lane by lane. `String.find` and `base64Encode` now use vectors:
  search for a rare needle 3.7 -> 1.2 of memmem, a common one 0.77 -> 0.45; Base64 encode
  2.43 -> 0.74 of base64-simd (pairs on one host, 5–7 rounds, load 8–12; SPEC-v3 §17.2.1,
  §17.13). UTF-8 validation uses vectors on the C target since 2026-11-17 (night, the
  section above: 0.94–1.07 of simdutf8, was 1.1–3.1); the wasm route still runs the state
  machine, because a module without a `Vec` in its source is promised to be wasm MVP
  (SPEC-v1 §8.5). Base64 decode uses vectors since 2026-11-17 (night): 0.69 of base64-simd
  (the section above). Still scalar: integer parsing (1.2–1.4 of atoi_simd; `@native` now
  gives it the choice per target, nothing is written).
- **UTF-8 non-ASCII** is a steady 1.02 of simdutf8: three reductions per 128 bytes (all,
  first half, second half) against simdutf8's two; 64-byte steps close it and lose 26% on
  short ASCII (the table above).
- **Float text** 1.25x ryu and 1.63x zmij on random bits (cents: 0.78 of ryu, 2.07x zmij):
  Clever's checked arithmetic (about 15 overflow / bounds tests in Schubfach, each never
  taken) and the buffer's copy-on-write checks per store; zmij also writes its digits with
  fewer multiplies.
- **F64 parse** 1.08–1.15x fast-float2 (load 8.6): the per-digit loop for fewer than 8 digits and the
  result wrapped twice (`Result<U64>`, then `Result<F64>`).
- **Base64 decode** on the JS target is 1.06 of what the scalar loop was (1.93 against 1.83
  ms per MiB): the vector block there is two table loads per character. Natively the gap is
  closed (0.33 of the `base64` crate, 0.69 of base64-simd). For the scalar loop, reading the
  8 characters with one load instead of 8 byte reads was tried earlier and was 5% slower.
