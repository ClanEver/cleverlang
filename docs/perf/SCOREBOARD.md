# Scoreboard: Clever's crypto against itself and the state of the art

`bench/scoreboard.py` times every crypto workload Clever has, one thread, on the macOS host,
for Clever at one or more checkouts and, with `--competitors`, for the fastest configuration
of the state of the art. It is the speed guard of SPEC-v3 §0.3 rule 8.

```sh
python3 bench/scoreboard.py --check                       # every row names an existing export (tests/run.sh)
python3 bench/scoreboard.py --rows 'sha3*,mlkem*' \
    --checkout main=DIR --guard                           # speed guard before landing
python3 bench/scoreboard.py --competitors \
    --checkout pre-w1=DIR1 --checkout pre-w2=DIR2         # the full table
```

Protocol: a fresh process per sample, the order alternating and reversed every other round,
15 rounds, medians, the median of paired ratios, rounds won, the load average at the start
and end. A ratio within 5% of 1 is a tie; `REGRESSION` needs a paired median above 1.05 and
at least two thirds of the rounds lost.

Raw data of the runs below is in `out/scoreboard/` of the run's worktree (not committed):
`full2.json` (the table), `bisect.json` (the bisection).

## Status of these numbers: provisional

Both runs were made on 2026-11-11 while other agents built and tested in parallel. The
table's run started at load 7-10 and **ended at load 52**: absolute times are inflated
(compare X25519, 21.8 us here against 12.5 us on a quiet host in docs/perf/SOTA.md), and
ratios from the later rows are noisier than the protocol intends. Re-run on a quiet host
before quoting a ratio near 1.05. Verdicts far from 1 (ML-KEM, SHA3, the MSM wins) are
large enough not to change.

## Clever against the state of the art (`full2.json`)

Clever time / competitor time; below 1 means Clever is faster.

| Row | Competitor (fastest configuration) | Ratio | Verdict |
|---|---|---:|---|
| SHA-256 64 B / 1 KiB / 1 MiB | Rust `sha2` hw, OpenSSL EVP | 1.06 / 0.99 / 1.01 vs Rust; 0.94 / 0.99 / 1.00 vs OpenSSL | tie (a loss to Rust at 64 B) |
| SHA-512 64 B / 1 KiB / 1 MiB | Rust `sha2` hw, OpenSSL EVP | 0.98 / 1.06 / 1.07 vs Rust; 0.99 / 1.02 / 1.05 vs OpenSSL | loss at 1 KiB and above |
| BLAKE2b 64 B / 1 KiB / 1 MiB | `blake2b_simd` | 1.05 / 1.04 / 1.05 | tie, at the edge |
| SHA3-256 64 B / 1 KiB / 1 MiB | Rust `sha3` | 1.23 / 1.28 / 1.29 | **loss** |
| X25519 | dalek; AWS-LC `_alt` | 0.60; 1.07 | win; loss |
| Ed25519 verify | dalek; AWS-LC `_alt` | 0.90; 1.06 | win; loss |
| ML-KEM-768 keygen / encaps / decaps | `libcrux-ml-kem` 0.0.11, NEON | 1.52 / 1.60 / 1.57 | **loss** |
| Poseidon2 (canonical / lazy) | `qp-poseidon-core` 3.1.0 | 3.10 / 0.97 | loss / tie |
| Fp multiply / square / throughput | Zakura (aarch64 asm) | 1.10 / 1.10 / 1.14 | loss |
| Fq multiply / square / throughput | Zakura (aarch64 asm) | 1.04 / 1.01 / 1.07 | tie / tie / loss |
| Vesta MSM 256 / 2,048 / 16,384 | Zakura generic, one thread | 0.78 / 0.85 / 0.88 | **win** |
| Fixed-base MSM 256 / 2,048 | Zakura prepared | 0.87 / 0.94 | **win** |

The Pasta field rows disagree with the quiet-host tie in docs/perf/SOTA.md (multiply latency
9.77 against Zakura's 9.7 ns); with the load of this run, re-measure before believing them.

## Clever against itself: one regression since wave 1

Against the start of wave 1 (`pre-w1`, parent of 71eaa66) and of wave 2 (`pre-w2`, parent of
d6aa818), current main (f651092) is the same or faster on every row except two:

| Row | now / pre-w1 | now / pre-w2 |
|---|---:|---:|
| SHA3-256 64 B / 1 KiB / 1 MiB | 1.10 / 1.15 / 1.10 | 0.97 / 0.97 / 1.00 |
| ML-KEM-768 keygen / encaps / decaps | 1.09 / 1.10 / 1.06 | 0.99 / 1.02 / 1.04 |

so the regression is in wave 1, not waves 2 or 3. Bisection (`bisect.json`, load 6-11, 15
rounds) puts it at **37aa90b** (`sched: keep the input order unless an item would stall`):

| Row | now / f796b09 (parent) | now / 37aa90b | now / `--opt-off sched` |
|---|---:|---:|---:|
| SHA3-256 64 B / 1 KiB / 1 MiB | 1.19 / 1.18 / 1.17 | 0.99 / 1.00 / 1.00 | 0.99 / 0.99 / 0.98 |
| ML-KEM-768 keygen / encaps / decaps | 1.21 / 1.11 / 1.12 | 1.07 / 0.97 / 0.99 | 1.09 / 0.99 / 0.99 |
| X25519 | 0.94 | 1.01 | 0.87 |
| Fq multiply throughput | 0.91 | 1.00 | 1.00 |
| Vesta MSM 2,048 | 0.94 | 1.00 | 0.90 |

The same commit made X25519, the Pasta throughput kernel and the MSM 6-10% faster.
**Open question for the Sched owner:** turning the pass off on current main
(`--opt-off sched`) does *not* bring SHA3 and ML-KEM back to f796b09's speed, so the cost is
not only the new ordering: something else in 37aa90b (or the code shape it produces with the
pass off) is involved. Not fixed here.

## Not covered yet

The threaded MSMs, the Metal kernels, SHAKE, SHA3-512, and the JS and wasm targets
(docs/perf/JS.md has the JS numbers).
