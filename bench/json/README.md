# JSON: validate, minify and parse, against simdjson

`json.clvr` is a JSON validator, minifier and parser written in Clever after simdjson's
design (Langdale and Lemire, "Parsing Gigabytes of JSON per Second", VLDB Journal 2019).
`run.py` checks it against independent references and then times it next to simdjson
v5.1.1 on simdjson's standard files. Summary (after two profiling rounds): correct on
every check. Minify: faster than simdjson on canada (0.65 of its time) and gsoc (0.80),
within 5% on twitter (1.03) and citm (1.05). Parse: still slower, 1.17x (gsoc) to 1.35x
(canada); faster on the 64-byte document. The validator writes no tape and is compared
with simdjson's DOM parse (its only full validator), so its wins are not like for like.

## What was built

**Compiler (commits `lang: compressLanes ...`).** Two builtins the parser needs:

- `compressLanes(v, keep)` on `Vec<U8, 16>` (SPEC-v1 §7.1): the lanes whose bit of the
  `U64` mask `keep` is set, in order, in the low lanes, the rest 0, and their count. On NEON
  it is two `TBL` driven by a 256-entry table of eight-lane indices and a 9-row join table
  (simdjson's arm64 compaction), with the counts loaded from a byte-popcount table; two
  `PSHUFB` on x86 with SSSE3; a loop elsewhere. The mask is a bit mask because a scanner
  has it as one (`laneMask` and the string masks are `U64`s).
- `clmulLo(a, b)`, specified in SPEC-v1 §8.2 and not implemented before: one `PMULL`
  under `__ARM_FEATURE_AES`, a constant-time reference body otherwise. The prefix xor of
  the quote bits is `clmulLo(Vec(q, 0), splat(~0)).lane(0)`: `fmov`, `pmull`, `fmov`.

**Stage 1** (64 bytes at a time): one table lookup each (`lookup16`, `lookup64`) gives the structural characters and
the whitespace; `laneMask` the backslashes, quotes and control characters; simdjson's
subtraction gives the escaped bytes; a prefix xor of the unescaped quotes gives the inside
of strings; the starts of tokens (operators, opening quotes, the first byte of a scalar)
are written to an index eight at a time. Stage 1 also validates UTF-8 (bench/utf8's
lookup algorithm), rejects a control character inside a string and an unclosed string, and for the
validator checks every escape (a table lookup for `" \ / b f n r t u`, four hexadecimal
digits after `\u`); the parse checks the escapes as it copies the strings instead.

**Stage 2** walks the index with a three-state machine: RFC 8259's grammar, literals,
numbers (`-? (0|[1-9][0-9]*) (.[0-9]+)? ([eE][+-]?[0-9]+)?`, followed by whitespace, a
structural character or the end), at most 1024 nested arrays and objects (empty ones
count). `json_validate` stops there.

**Minify** is stage 1's masks only: every byte that is not whitespace outside a string,
packed eight bytes at a time as simdjson does: one `lookup16` of the data by a 256-row
table of indices per eight bytes, each eight stored where the kept bytes before them end,
and all eight offsets of a block from one `countBits` and one multiply by
0x0101010101010101 (prefix sums of the byte counts). `compressLanes` (16 lanes and a join
lookup per call) was the first version; it is slower here because its second `TBL`
depends on the count, so the minifier no longer uses it. Like simdjson's `minify` it validates
nothing else (an unclosed string is the one error); strings are found as stage 1 finds
them on any input (a backslash outside a string still escapes the next byte).

**The tape** (`json_parse`) is a `Slice<U64>`, the type in the top byte:

| word | payload / next word |
|---|---|
| `r` | first word: index of the last word; last word: 0 |
| `{` `[` | `(count << 32) \| index after the matching close`; count of members / elements, saturated at 0xFFFFFF |
| `}` `]` | index of the matching open |
| `"` | byte offset into the string buffer, which holds `U32` length, the unescaped UTF-8 bytes, a 0 byte |
| `l` / `u` | next word: the integer as `I64` / as `U64` above the `I64` range |
| `d` | next word: the bits of the nearest double (correctly rounded, ties to even; Eisel-Lemire with 128-bit powers of five, exact for every significand of at most 19 digits) |
| `R` | a number whose double is not computed (more than 19 significant digits, more than 100,000 fraction digits, or beyond the doubles, e.g. `1e400`): the byte offset of its text; next word: its length |
| `t` `f` `n` | true, false, null |

Keys are strings on the tape. A `\u` escape of a lone surrogate (grammatical in RFC 8259)
is written as its three-byte form, as Python's `surrogatepass` does. Integers are exact;
floats are correctly rounded, or kept as text where stated.

Contracts: inputs are below 2 GiB - 64 bytes. The caller provides every buffer (no
allocation in Clever): `idx` len + 320 entries, `stack` 2048, the minifier's output len +
320 bytes, and for the parse `tape` 2 len + 4 words, `strs` 2 len + 64 bytes and 64 bytes
of padding after the document (as simdjson's `padded_string`); validate and minify need no
padding. The slack is what lets fixed-size views (`idx.sub(n, 256)`, `out.sub(o, 264)`)
take one check per block in place of one per store. Every bounds and
overflow check of Clever stays on.

## Correctness (before any timing; `run.py` stops if it fails)

- **JSONTestSuite** (`test_parsing`, commit 1ef36fa): all 95 `y_` accepted, all 188 `n_`
  rejected. Of the 35 `i_`: accepted the 21 that RFC 8259's grammar allows (huge and tiny
  numbers, lone and inverted surrogate escapes, 500 nested arrays); rejected the 14 that
  are not UTF-8 (invalid sequences, overlong forms, UTF-16, Latin-1, a UTF-8 BOM).
  simdjson differs on 14 of them (it rejects the numbers it cannot represent and the lone
  surrogates, and accepts the BOM).
- **`check.py`**: 20,880 inputs through `bench dump`, every input ending at a page followed
  by an inaccessible page (for the parse, the 64 padding bytes end there, filled with
  junk). Inputs: the suite, the four benchmark files, 2,000 random documents (escapes,
  `\u` pairs and lone surrogates, Unicode, all number shapes), a document shifted through
  130 offsets, every length 1 to 320, every byte string of length 0 to 200 over a JSON-ish
  alphabet (6 per length), every truncation of 30 documents, 6,000 single-byte mutations,
  nesting 1 to 2,000 (around the limit 1,024) and 140 backslash runs, and 400 arrays of
  2,000 numbers (800,000 numbers: random significands of 1 to 20 digits over the whole
  exponent range, exact halfway points between neighbouring doubles, subnormals, the
  largest values). For each: `json_validate` = `model.py` (a recursive descent written
  from RFC 8259, Python's strict UTF-8 decoder), `json_minify` = the model's minifier and,
  on all 11,969 inputs where simdjson's minify succeeds, = simdjson's bytes; the tape and
  strings = the model's word for word (5,296 valid documents, doubles bit for bit against
  Python's `float`), and the tape decodes to what `json.loads` returns. All pass, also in a
  build with `-fsanitize=address,undefined` (`run.py --sanitize`).
- **`check_model.py`**: 400 small inputs × the three exports in Clever's reference
  interpreter (`clever run --calls`), every result, minified byte, tape word and string
  byte equal to `model.py`.
- simdjson's DOM parse is not used as a reference: on these inputs it rejects 2,418 that
  RFC 8259 accepts (big numbers, lone surrogates) and accepts the BOM file.

## Method

`run.py` (as `bench/utf8/run.py`): Clever's C and simdjson's single-header amalgamation
both with `clang -O3 -mcpu=native` (Apple clang 21, M5 Max, macOS 27.3); simdjson's
runtime dispatch picks `arm64`. Each sample is a fresh process that times `ITERS` calls
(about 40 ms); the order of the two alternates every round; round -1 is warmup and
discarded; 15 rounds; every timed call's result is compared with the first and the first
with ten more (minify: the output bytes, which must also equal simdjson's; parse: Clever's
tape digest); the host lock `../.hostbench.lock` is held. GB/s is bytes / median time;
the ratio is the median of the 15 paired ratios Clever / simdjson (below 1: Clever
faster); under 5% is a tie.

What is compared: **validate**: Clever's `json_validate` (both stages, no tape) against
simdjson's `dom::parser::parse` on a padded input with preallocated capacity (simdjson has
no validator that does less: its On Demand API validates only what is read).
**minify**: `json_minify` against `simdjson::minify` (identical output on all four files).
**parse**: `json_parse` against `dom::parser::parse`: both write a tape with unescaped
strings and parsed numbers.

Small documents: `small-64.json` and `small-1024.json` are the fields of twitter.json's
first status that fit, minified and filled to size with spaces.

## Results (2026-11-15, 04:25, load average 4.0 at the start, 3.6 at the end)

The host was shared; the run started when the 1-minute load average was below 3.5 and it
stayed between 3.6 and 4.1 (each row's starting load is in the table), at the edge of the
"quiet" threshold of 4.

| file | bytes | op | Clever GB/s | simdjson GB/s | ratio | Clever faster | load |
|---|---|---|---|---|---|---|---|
| `twitter.json` | 631,515 | validate | 5.11 | 5.36 | 1.048 | 0/15 | 4.0 |
| `twitter.json` | 631,515 | minify | 14.99 | 15.44 | 1.031 | 0/15 | 4.0 |
| `twitter.json` | 631,515 | parse | 4.02 | 5.34 | 1.325 | 0/15 | 4.0 |
| `canada.json` | 2,251,051 | validate | 2.57 | 1.94 | 0.758 | 15/15 | 3.9 |
| `canada.json` | 2,251,051 | minify | 22.43 | 14.65 | 0.653 | 15/15 | 3.9 |
| `canada.json` | 2,251,051 | parse | 1.43 | 1.92 | 1.352 | 0/15 | 3.8 |
| `citm_catalog.json` | 1,727,204 | validate | 5.91 | 5.88 | 0.999 | 8/15 | 3.8 |
| `citm_catalog.json` | 1,727,204 | minify | 14.79 | 15.56 | 1.051 | 0/15 | 4.0 |
| `citm_catalog.json` | 1,727,204 | parse | 4.77 | 6.01 | 1.259 | 0/15 | 4.0 |
| `gsoc-2018.json` | 3,327,831 | validate | 8.05 | 6.41 | 0.793 | 15/15 | 4.0 |
| `gsoc-2018.json` | 3,327,831 | minify | 18.50 | 14.88 | 0.801 | 15/15 | 3.9 |
| `gsoc-2018.json` | 3,327,831 | parse | 5.51 | 6.45 | 1.166 | 0/15 | 3.7 |
| `small-64.json` | 64 | validate | 2.87 | 1.99 | 0.681 | 15/15 | 3.7 |
| `small-64.json` | 64 | minify | 10.19 | 4.81 | 0.473 | 15/15 | 3.7 |
| `small-64.json` | 64 | parse | 2.17 | 1.97 | 0.909 | 15/15 | 3.7 |
| `small-1024.json` | 1,024 | validate | 4.35 | 3.96 | 0.912 | 15/15 | 3.7 |
| `small-1024.json` | 1,024 | minify | 21.55 | 13.85 | 0.640 | 15/15 | 3.7 |
| `small-1024.json` | 1,024 | parse | 3.14 | 3.98 | 1.266 | 0/15 | 3.6 |

The second measurement (2026-11-14, 23:20, load 3.8 to 4.6) had parse ratios 1.341
(twitter), 1.560 (canada), 1.269 (citm), 1.135 (gsoc) and minify ratios 1.112, 1.073,
1.106, 1.112.

The first measurement (commit 6c1e047, load 6.3 to 7.3), for comparison:

| file | minify ratio | parse ratio |
|---|---|---|
| twitter | 1.454 | 1.610 |
| canada | 1.228 | 1.814 |
| citm_catalog | 1.466 | 1.472 |
| gsoc-2018 | 1.493 | 1.370 |
| 1 KiB | 1.230 | 1.576 |
| 64 B | 0.564 | 1.096 |

## The profiling round

Measured before changing anything (xctrace Time Profiler at 1 ms, leaf PCs mapped to
instructions; CPU Counters for the top-down split; `clever checks` for the checks left):

- **parse, twitter**: Clever 198 us = stage 1 42% (84 us) + stage 2 57% (113 us); simdjson
  123 us = stage 1 50% + stage 2 50% (about 61 us each). Cycles 1.63e10 against 1.01e10;
  useful micro-ops 3.8e10 against 2.2e10 (1.72x), more mispredicted work (0.32 against
  0.17 slots per cycle). The instruction profile was flat: no hot spot, many small checks
  and the state-variable dispatch spread over the walk.
- **parse, canada**: Clever 2,140 us = double conversion 40%, the walk 35%, stage 1 16%,
  digit scanning 9%; simdjson 1,185 us = stage 2 76%, stage 1 24%.
- **minify, twitter**: Clever 60 us against 42 us; 1.7x the micro-ops (1.2e10 against
  7.1e9), almost no mispredictions on either side. Clever's loop was about 170
  instructions per 64 bytes against simdjson's 110: six instructions of checks per
  16-byte store (four stores), two-table classification of the whitespace, and the
  serial count chain of `compressLanes`.

The changes, in order, each measured against the previous commit with `cmp.sh`
(alternating, 7 to 11 rounds; load in brackets; ratio = new time / old time):

| change | effect |
|---|---|
| minify: simdjson's 8-byte compaction with prefix-sum offsets, whitespace by `lookup16 \| eq(32)`, stores into a 264-byte view (no per-store check) | minify 0.77x (twitter), 0.86x (canada) [3.7] |
| stage 1: token positions stored one by one into a 256-entry view, every store's check removed by the loop bound | parse 0.98x, validate 0.97x (twitter) [3.0] |
| stage 1: operators by one table whose entries equal the operator (`lookup16(T, v & 15) == v \| 0x20`) | validate 0.95x cumulative (twitter) [3.0] |
| strings copied 32 bytes at a time in a counted loop; `requires` facts for the padding | parse 0.92x (twitter) [13.7, noisy] |
| stage 2: one value per step with its closes and comma, stack indices modulo 2048, one room check per step for the tape | parse to simdjson 1.49 -> 1.30 (twitter) [18, noisy] |
| escapes checked during the copy in the parse (not in stage 1), as simdjson does | with the next row |
| digit tails by one 8-byte load from the padding; numbers scanned without end tests (`paddedNumberEnd`) | parse to simdjson 1.565 -> 1.49 (canada) [2.7] |
| compiler: `Prim.resultMax` (bounds of `ctz`, `clz`, `compressLanes`, `laneMask` results for the optimizer, the linear engine and the validator) | removes the checks that need them; not timed alone |
| tried and not kept: the prefix xor by six shift-xors instead of PMULL (1.5%, a tie); whitespace by one `lookup64` (1%, a tie; kept for simplicity) | |

After the round, minify's micro-ops are 1.23x simdjson's (1.79e10 against 1.45e10 on
twitter); its loop is about 130 instructions per 64 bytes.

## The second profiling round (2026-11-15)

| change | effect |
|---|---|
| compiler: `Prim.resultMax` proven against `eval` (`Clever/Prim/BoundsProofs.lean`) | no speed effect; the bounds the optimizer, the linear engine and the validator use are proven, not only tested |
| minify: a block with nothing to drop stored as it is; the escape arithmetic skipped without a backslash | canada 1.07 -> 0.66, gsoc 1.11 -> 0.88 of simdjson's time; twitter, citm within noise |
| minify: each 8-byte half packed by its own lookup with the index row in the low lanes | twitter, citm 1.12 -> 1.075 |
| compiler: a scaled index into an aligned data segment printed as typed pointer arithmetic (`ubfx` + `ldr ..., lsl #3` in place of `lsr` + `and`) | twitter, citm 1.075 -> 1.06; scoreboard: 37 rows ties |
| minify: one compare against a hoisted bound for the output view, which proves the view's check | 1.06 -> 1.053 |
| compiler: `maskBits` (no `CMLT` on a table lookup's 0/0xFF mask) | 1.053 -> about 1.03 (twitter), 1.045 (citm) |
| parse: numbers in one pass, scanned and accumulated 8 digits at a time | canada 1.55 -> 1.36 |
| tried and not kept: the quote fast path (mispredicted on twitter, 1.067x worse), the mask's bytes as table indices (`umov`, 1.07x worse), whitespace by `lookup64` against `lookup16 | eq` (a tie), four positions per step in stage 1 (worse) | |

## What is and is not claimed

- **Minify (like for like, identical output): parity or better on canada and gsoc** (0.65,
  0.80; 15/15 rounds) and the small documents; **within 5% on twitter (1.031) and citm
  (1.051)**, which do not reach 1.00.
- **Parse (like for like): a loss** on all four files: 1.17x (gsoc), 1.26x (citm), 1.33x
  (twitter), 1.35x (canada); 1.27x on 1 KiB; a win on 64 bytes (0.91).
- **Validate: not like for like** (no tape, against simdjson's DOM parse).
- The final run's load (3.6 to 4.1) is at the edge of the threshold; the ratios agree with
  the A/B runs at load 2.8 to 3.6 within 2%.

## What still costs speed

- **Minify, twitter and citm (3% and 5%)**: per 64 bytes about 124 instructions against
  simdjson's 116. What is left: the guard for the output view (a compare and a branch; the
  relation `output offset <= 64 * blocks` across the loop would remove it, but the linear
  engine's loop templates only know counters stepped by a constant, and the step here is a
  count up to 64 whose bound comes from `pre >> 56`, which the engine sees as up to 255),
  the test for a block with nothing to drop (it pays on canada and gsoc), and the
  register copy LLVM makes around the PMULL constant.
- **Parse (1.17x to 1.35x)**: 1.4x simdjson's micro-ops on twitter. Stage 1 is close to
  simdjson's (its index writer is the same algorithm; simdjson's reverses the bits once and
  clears with `lsr`/`eor`, which Clever cannot write without a bit-reverse builtin). Stage
  2 is about 1.5x: per token one check of the token start against the input (the start
  comes from memory: removing it needs a refinement or memory invariant that `idx[i] <
  len`, which the engine does not have), one check per 32-byte string store (the relation
  between the output and the input offset across the copy loop is not a template the
  engine generates; and most strings are shorter than 32 bytes, so a per-string guard would
  cost the same), the tape room check per value, and the stack count update per value.
  On canada the number path is now single-pass but still about 1.3x simdjson's: the
  conversion's checked arithmetic (exponent and rounding steps) stays, since its bounds are
  products and quotients the interval analysis does not follow.

## Files

`json.clvr` (the parser), `bench.cpp` (driver: `info`, `dump`, `time`), `run.py`
(harness), `check.py` (native correctness), `check_model.py` (interpreter), `model.py`
(independent reference), `pow5.py` (the powers-of-five table), `NOTICE`.

```
python3 bench/json/run.py --compiler .lake/build/bin/clever \
  --simdjson /tmp/clever-json-deps/simdjson \
  --data /tmp/clever-json-deps/simdjson-data/jsonexamples \
  --suite /tmp/clever-json-deps/JSONTestSuite/test_parsing --lock ../.hostbench.lock
```

Dependencies, not vendored: simdjson v5.1.1 (commit
40a686ab89dc5ee58ec10d0514dd5c99abbc472b, pinned by `run.py`), simdjson-data (commit
4197c425e857f0ec38e89822fdd0bd9ea21f4daf, for canada.json and gsoc-2018.json), and
JSONTestSuite (commit 1ef36fa01286573e846ac449e8683f8833c5b26a).
