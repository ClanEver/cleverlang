# JSON: validate, minify and parse, against simdjson

`json.clv` is a JSON validator, minifier and parser written in Clever after simdjson's
design (Langdale and Lemire, "Parsing Gigabytes of JSON per Second", VLDB Journal 2019).
`run.py` checks it against independent references and then times it next to simdjson
v5.1.1 on simdjson's standard files. Summary: correct on every check; the minifier and the
parser are 1.2x to 1.8x slower than simdjson on the large files; the validator (which
writes no tape) is compared with simdjson's DOM parse, the only full validator simdjson
has, so its wins are not like for like.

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

**Stage 1** (64 bytes at a time): two `lookup16` give the structural characters and the
whitespace; `laneMask` the backslashes, quotes and control characters; simdjson's
subtraction gives the escaped bytes; a prefix xor of the unescaped quotes gives the inside
of strings; the starts of tokens (operators, opening quotes, the first byte of a scalar)
are written to an index eight at a time. Stage 1 also validates UTF-8 (bench/utf8's
lookup algorithm), rejects a control character inside a string, checks every escape (a
table lookup for `" \ / b f n r t u`, four hexadecimal digits after `\u`) and an
unclosed string.

**Stage 2** walks the index with a three-state machine: RFC 8259's grammar, literals,
numbers (`-? (0|[1-9][0-9]*) (.[0-9]+)? ([eE][+-]?[0-9]+)?`, followed by whitespace, a
structural character or the end), at most 1024 nested arrays and objects (empty ones
count). `json_validate` stops there.

**Minify** is stage 1's masks only: every byte that is not whitespace outside a string,
packed by `compressLanes` 16 bytes at a time. Like simdjson's `minify` it validates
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
allocation in Clever): `idx` len + 72 entries, `stack` 2048, and for the parse `tape`
2 len + 4 words, `strs` 2 len + 64 bytes and 64 bytes of padding after the document (as
simdjson's `padded_string`); validate and minify need no padding. Every bounds and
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

## Results (2026-11-14, load average 6.3 to 7.3 from other work on the host)

| file | bytes | op | Clever GB/s | simdjson GB/s | ratio | Clever faster | ratio range |
|---|---|---|---|---|---|---|---|
| `twitter.json` | 631,515 | validate | 4.76 | 5.09 | 1.068 | 0/15 | 1.035–1.208 |
| `twitter.json` | 631,515 | minify | 10.44 | 15.19 | 1.454 | 0/15 | 1.431–1.492 |
| `twitter.json` | 631,515 | parse | 3.18 | 5.14 | 1.610 | 0/15 | 1.507–1.706 |
| `canada.json` | 2,251,051 | validate | 2.35 | 1.90 | 0.800 | 15/15 | 0.711–0.821 |
| `canada.json` | 2,251,051 | minify | 11.61 | 14.28 | 1.228 | 0/15 | 1.200–1.261 |
| `canada.json` | 2,251,051 | parse | 1.05 | 1.90 | 1.814 | 0/15 | 1.786–1.849 |
| `citm_catalog.json` | 1,727,204 | validate | 5.36 | 5.79 | 1.076 | 0/15 | 1.061–1.117 |
| `citm_catalog.json` | 1,727,204 | minify | 10.46 | 15.33 | 1.466 | 0/15 | 1.439–1.740 |
| `citm_catalog.json` | 1,727,204 | parse | 3.95 | 5.79 | 1.472 | 0/15 | 1.424–1.504 |
| `gsoc-2018.json` | 3,327,831 | validate | 7.64 | 6.10 | 0.798 | 15/15 | 0.770–0.820 |
| `gsoc-2018.json` | 3,327,831 | minify | 10.07 | 15.00 | 1.493 | 0/15 | 1.470–1.635 |
| `gsoc-2018.json` | 3,327,831 | parse | 4.40 | 6.07 | 1.370 | 0/15 | 1.315–1.427 |
| `small-64.json` | 64 | validate | 2.56 | 1.80 | 0.705 | 15/15 | 0.661–0.842 |
| `small-64.json` | 64 | minify | 8.42 | 4.75 | 0.564 | 15/15 | 0.554–0.568 |
| `small-64.json` | 64 | parse | 1.64 | 1.80 | 1.096 | 0/15 | 1.014–1.214 |
| `small-1024.json` | 1,024 | validate | 4.04 | 3.92 | 0.968 | 15/15 | 0.949–0.999 |
| `small-1024.json` | 1,024 | minify | 10.97 | 13.49 | 1.230 | 0/15 | 1.204–1.254 |
| `small-1024.json` | 1,024 | parse | 2.51 | 3.97 | 1.576 | 0/15 | 1.554–1.933 |

## What is and is not claimed

- **Parse (like for like): a loss** on every file, 1.37x (gsoc) to 1.81x (canada) slower;
  small-64 1.10x slower; small-1024 1.58x.
- **Minify (like for like, identical output): a loss** of 1.23x to 1.49x on the large
  files and on 1 KiB; a **win** of 1.77x on the 64-byte document (simdjson's minify has a
  fixed cost there that Clever's does not).
- **Validate: not like for like.** Clever's validator writes no tape; simdjson's numbers
  are its full DOM parse. Clever is faster on canada (number-heavy: simdjson converts
  every float), gsoc and the 64-byte document, a tie on 1 KiB, slower on twitter and citm
  even though it does less. The fair statement is that Clever's stage 1 + grammar check
  costs about what simdjson's whole parse costs on string-heavy files.
- Not claimed: anything about x86 (only the vector builtins were checked under Rosetta),
  multi-document (ndjson) parsing, or simdjson's On Demand API.

## What limited the result

- **Checks that stay.** Every store of the minifier (four per 64 bytes, at a run-time
  offset) and every index and tape write keeps its bounds check; the compiler cannot see
  that a `compressLanes` count is at most 16, so the checks are not merged.
- **Stage 1 does more per block than simdjson's minify**: it validates escapes, control
  characters and UTF-8 for validate and parse. For minify (which shares only the string
  and whitespace masks) the gap is most likely the stores' checks; this was not isolated.
- **Stage 2 is a state-variable loop** (simdjson's is a goto-threaded walk); every token
  read is two bounds checks (index, then input). Strings are copied 16 bytes at a time
  through a function with a loop measure check per block.
- **Numbers**: the digits are read twice on the parse (once to find and validate the
  spans, once to convert them), with a bounds check per byte outside the 8-digit steps.
  canada.json is the largest gap.
- The host was not idle (load average 6 to 7 from other agents' work; the lock only
  excludes other benchmarks). Both implementations ran under the same load, alternating.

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
