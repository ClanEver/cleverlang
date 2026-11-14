# JSON: validate, minify and parse, against simdjson

`json.clv` is a JSON validator, minifier and parser written in Clever after simdjson's
design (Langdale and Lemire, "Parsing Gigabytes of JSON per Second", VLDB Journal 2019).
`run.py` checks it against independent references and then times it next to simdjson
v5.1.1 on simdjson's standard files. Summary (after the profiling round below): correct on
every check; against simdjson, parse is 1.13x (gsoc) to 1.56x (canada) slower on the
large files and faster on the 64-byte document; minify is 1.07x to 1.11x slower on the
large files, a tie at 1 KiB and 2x faster at 64 bytes. The validator writes no tape and is
compared with simdjson's DOM parse (simdjson's only full validator), so its wins are not
like for like.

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

## Results (2026-11-14, 23:20, load average 3.8 at the start, 4.5 at the end)

The host was shared; the run was started when the 1-minute load average fell below 4,
and it rose to 4.6 during the small documents. Each row's starting load is in the table.

| file | bytes | op | Clever GB/s | simdjson GB/s | ratio | Clever faster | load |
|---|---|---|---|---|---|---|---|
| `twitter.json` | 631,515 | validate | 4.90 | 5.03 | 1.013 | 3/15 | 3.8 |
| `twitter.json` | 631,515 | minify | 13.64 | 15.17 | 1.112 | 0/15 | 3.9 |
| `twitter.json` | 631,515 | parse | 3.88 | 5.22 | 1.341 | 0/15 | 3.9 |
| `canada.json` | 2,251,051 | validate | 2.56 | 1.89 | 0.741 | 15/15 | 3.9 |
| `canada.json` | 2,251,051 | minify | 13.26 | 14.19 | 1.073 | 1/15 | 3.9 |
| `canada.json` | 2,251,051 | parse | 1.20 | 1.88 | 1.560 | 0/15 | 3.9 |
| `citm_catalog.json` | 1,727,204 | validate | 5.69 | 5.74 | 1.000 | 8/15 | 3.9 |
| `citm_catalog.json` | 1,727,204 | minify | 13.70 | 15.17 | 1.106 | 1/15 | 3.8 |
| `citm_catalog.json` | 1,727,204 | parse | 4.51 | 5.72 | 1.269 | 0/15 | 3.8 |
| `gsoc-2018.json` | 3,327,831 | validate | 7.58 | 5.70 | 0.758 | 14/15 | 3.8 |
| `gsoc-2018.json` | 3,327,831 | minify | 12.21 | 13.43 | 1.112 | 2/15 | 3.7 |
| `gsoc-2018.json` | 3,327,831 | parse | 4.90 | 5.39 | 1.135 | 0/15 | 3.7 |
| `small-64.json` | 64 | validate | 2.75 | 1.76 | 0.634 | 15/15 | 4.6 |
| `small-64.json` | 64 | minify | 9.38 | 4.75 | 0.504 | 15/15 | 4.6 |
| `small-64.json` | 64 | parse | 2.11 | 1.79 | 0.850 | 14/15 | 4.6 |
| `small-1024.json` | 1,024 | validate | 4.25 | 3.90 | 0.916 | 15/15 | 4.6 |
| `small-1024.json` | 1,024 | minify | 12.99 | 13.50 | 1.038 | 0/15 | 4.6 |
| `small-1024.json` | 1,024 | parse | 3.06 | 3.89 | 1.267 | 0/15 | 4.5 |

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

## What is and is not claimed

- **Parse (like for like): still a loss** on the large files: 1.13x (gsoc) to 1.56x
  (canada) slower, 1.27x on 1 KiB; a **win** on the 64-byte document (0.85, 14/15 rounds).
- **Minify (like for like, identical output): a loss of 7% to 11%** on the large files, a
  tie at 1 KiB (3.8%), a **win** of 2x at 64 bytes.
- **Validate: not like for like** (no tape against simdjson's DOM parse): faster on
  canada, gsoc and the small documents, a tie on twitter and citm.
- Not claimed: anything about x86, ndjson, or simdjson's On Demand API.

## What still costs speed

- **Parse, canada (1.56x)**: the number path. It is still about twice simdjson's
  micro-ops: the digits are scanned (to find and validate the spans) and then converted,
  and the double conversion is a separate function of about 400 instructions with a dozen
  checked operations left (`clever checks`: the exponent arithmetic and the rounding steps,
  which only overflow on impossible values but whose bounds the engine cannot see).
- **Parse, twitter (1.34x)**: stage 1 is now about 25% above simdjson's and stage 2 about
  30%; what is left is spread thin: the string copy keeps one check per 32-byte store (the
  engine cannot relate the output offset to the input offset across the loop), the walk
  keeps one check per token read (the token start comes from memory), and the
  closes write the open's tape word at an index loaded from the stack.
- **Minify (about 10%)**: one view check per block, the moves of the high half of each
  packed vector to a general register for its 8-byte store, and `laneMask` of a table
  lookup costs a `CMLT` that a comparison would not.

## Files

`json.clv` (the parser), `bench.cpp` (driver: `info`, `dump`, `time`), `run.py`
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
