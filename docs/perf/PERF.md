# Performance: Clever against Rust

> **2026-11-14:** Poseidon2 is now Plonky3's instance (`default_goldilocks_poseidon2_12`, p3-goldilocks 0.8.0), and the Rust competitor is Plonky3 itself. The results below were measured with the instance of `qp-poseidon-core` 3.1.0 and are not comparable with later runs.

This file is the single source of truth for Clever's performance claims. It replaces
`BENCH.md`, `WASM-PERFORMANCE.md` and `LAZY-FIELD-EXPERIMENT.md`; what those found is
summarized under [History](#history), and their raw data is in `docs/perf/data/history/`.

**JS target** (`clever js`, SPEC-v3 §11.2; macOS host, node 24, one thread, 2026-11-11;
[docs/perf/JS.md](JS.md)): against @noble 2.4, a tie on SHA-256, wins on BLAKE2b
(0.94x), SHA3-256 (0.59x) and Keccak-f (0.54x), losses on X25519 (1.74x) and Ed25519 verify
(5.1x); the same source on wasm-c is 1.6x to 45x faster than its JS.

**Crypto, macOS host** (Apple M5 Max, Apple clang 21, C generated in the VM; 2026-11-10,
the perf stream; [docs/perf/VESTA-GAP.md](VESTA-GAP.md), [X25519.md](X25519.md);
the host is shared, load averages 7-11 recorded with each run; ratios are Clever's time over
the baseline's, ties within 5%):

| Workload | Against | Result |
|---|---|---|
| Vesta MSM, 256 / 2,048 / 16,384 terms, 1 thread | Zakura generic GLV multiexp, 1 thread | 0.77 / 0.86 / 0.90 (**win**; 0.74 / 0.80 / 0.86 in a quieter run) |
| the same, 4 threads (`vesta_msm_par`) | Zakura, 4 threads (RAYON_NUM_THREADS = CLEVER_THREADS = 4) | 0.82 **win** / 1.04 tie / 0.99 tie |
| the same, 18 threads (all cores) | Zakura, 18 threads | 1.09 **loss** / 0.87 **win** / 0.81 **win** (load 13: noisy) |
| Vesta fixed-base MSM, 256 / 2,048 terms, 1 / 4 / 18 threads | Zakura's prepared path, same threads | 0.85 / 0.73 / 0.42 (**win**); 0.97 tie / 0.72 **win** (noisy) / 0.74 **win** |
| Pasta Fp / Fq multiply latency | Zakura aarch64 assembly | 0.97 / 0.97 (tie) |
| Pasta Fp / Fq multiply throughput | Zakura aarch64 assembly | 1.04 / 1.00 (tie; 1.13 **loss** before the scheduler change) |
| X25519 | dalek default / native / fiat; AWS-LC asm `_alt` (its fastest code here) | 0.67 / 0.67 / 0.60 **win**; 1.07-1.12 **loss** (three runs) |
| Ed25519 verify | dalek default / native / fiat; AWS-LC asm `_alt` | 0.87 / 0.87 / 0.81 **win**; 0.98-0.99 (tie, two runs) |

The scheduling pass (SPEC-v2 §6.1) no longer loses to `--opt-off sched` on any of these
(MSM 0.89-0.91, multiply latency 0.92-0.93, throughput 1.01-1.03, X25519 textbook 0.86,
hand-ordered 1.04: ties or wins).

**Crypto after SPEC-v2, OrbStack Linux VM** ([docs/perf/SOTA.md](SOTA.md), M5 Max,
2026-11-10, one alternating run per workload, before/after in the same session). These are
VM numbers (`-mcpu=native` resolves to generic aarch64 there); where the host disagrees, the
host table above is the verdict and the VM row is left out:

| Workload | Against | Result |
|---|---|---|
| Vesta MSM, 256 / 2,048 / 16,384 terms, one thread | Zakura generic GLV multiexp, one thread | 0.79x / 0.82x / 0.79x: **win** (pre-v2 code: 1.18x / 1.09x / 1.01x) |
| Vesta MSM, generic | Zakura's prepared fixed-base path (a different, better algorithm) | 1.41x / 1.24x: loss; Clever's own fixed-base MSM 0.95x / 0.94x |
| Pasta field multiply / square latency | Zakura aarch64 assembly | tie / 0.94x win |
| SHA-256 / SHA-512, 1 MiB | Rust sha2 hw, OpenSSL | tie / tie (SHA-512 3-4% behind in every round) |
| SHA-256 / SHA-512, 64 B and 1 KiB | OpenSSL (digest fetched once, context reused) | 0.94x win at 64 B (at the 5% line), tie at 1 KiB / tie, tie |

Corrections (2026-11-10, after an audit): the X25519 and Ed25519 "wins" against AWS-LC
(0.84x) were against the code AWS-LC dispatches to in the Linux VM, which does not
recognise Apple cores and so skips s2n-bignum's `_alt` code. The VM's Ed25519 verdicts
against `_alt` (1.29x, loss) and dalek (1.08x, loss) are contradicted on the host (0.98-0.99
tie, 0.87 win) and are withdrawn; the VM's X25519 verdicts (0.64x dalek, 1.12x `_alt`) agree
with the host. The OpenSSL wins at 64 B and 1 KiB (0.34x-0.89x) were the cost of OpenSSL 3's
one-shot `SHA256()` / `SHA512()`, which fetch the digest on every call. Details in
SOTA.md and SHA2.md.

The SPEC-v2 rewrite made vesta.clvr, pasta.clvr and x25519.clvr shorter (1,117 -> 941, 314 ->
254 and 415 -> 275 lines, plus a shared 161-line safegcd module) without slowing them. The VM
compiles `-mcpu=native` for the generic aarch64 target and has no cycle counter; for the
Vesta MSM on the M5 itself see [docs/perf/VESTA-GAP.md](VESTA-GAP.md) (host numbers).

The verdict below is the original Poseidon2 study.

## Verdict

One workload is measured: Poseidon2, width 12 over Goldilocks, bit-exact with
`qp-poseidon-core 3.1.0`, as a chain of 100,000 dependent scalar permutations. Against the
default release build of that Rust crate, on one Apple M5 Max:

| Target | Clever build | Result | Verdict |
|---|---|---:|---|
| wasm (V8) | `clever wasm`, noncanonical source | 0.81x-0.84x of Rust's time (median 0.92x) | **win** (faster in 20/25 rounds) |
| wasm (V8) | `clever wasm`, canonical source | 0.83x-0.87x (median 0.92x) | **inconclusive**: faster in only 14/25 rounds, a tie by the two-thirds rule |
| wasm (V8) | `clever wasm --direct`, noncanonical source | 0.82x-0.83x (median 1.00x) | **win**, soft (20/25 rounds, but a tie by median); reference emitter |
| wasm (V8) | `clever wasm --direct`, canonical source | 1.01x-1.04x | **tie** |
| native (aarch64) | `clever c` + clang -O3, noncanonical source | 0.99x-1.02x | **tie** |
| native (aarch64) | `clever c` + clang -O3, canonical source | 1.08x-1.10x | **loss**, about 10% |

The ranges are the best sample and the median of paired ratios of the run below, which ran
on a busy machine (load average 15, 5-minute 40). They are the most favourable statistics:
the plain medians are given in brackets and in full in [The measurement](#the-measurement),
and a win needs Clever faster in at least two thirds of the rounds, as in the crypto
benchmarks. The canonical default-route wasm does not meet that rule, and the shorter run
just before this one put it at 1.25x Rust by median; it needs a quiet re-run before it is
called anything.

What this does and does not show:

- **Native code is not faster than Rust.** The best Clever source ties Rust's default build;
  the straightforward (canonical) source loses by about 10%. An earlier experiment found
  that a Rust build with a tuned inlining threshold is 2-4% ahead of Clever's best native
  build. Nothing here is "jaw-dropping" natively.
- **The wasm win is real but narrow in cause.** It comes from how the 64x64 high multiply is
  lowered. wasm32 has no instruction for it; Rust's module calls the runtime helper
  `__multi3` at 9 sites, and Clever's LLVM route keeps the four 32x32 multiplies inline.
  Rust could express the same thing by hand. This is a better lowering, not something Rust
  cannot do, and it was not compared with a Rust build that avoids `__multi3`.
- **Proofs do not buy speed yet.** The noncanonical kernel's field laws are proven in the
  source (`docs/guides/PROOF_STATUS.md`), and the kernel is faster than the canonical one, but no trap
  check is removed *because of* a law. Checks disappear only where the compiler's interval
  analysis decides them. The link from a proven law to a removed check is not built.
- **One kernel, one engine, one machine.** A dependent scalar chain, V8 in Node 24, an M5
  Max shared with other jobs. No SIMD, no batching, no second cipher or hash, no x86.
- Trap checks are never disabled by flags and generated code is never patched.

## The measurement

```sh
export PATH=$HOME/.elan/bin:$PATH
lake build
python3 bench/poseidon2/bench_perf.py --samples 25      # writes out/perf/results.json
```

`bench/poseidon2/bench_perf.py` builds everything and measures it in one run:

- Clever sources: `examples/poseidon2.clvr` (canonical: every field element stays `< p`) and
  `examples/poseidon2_lazy.clvr` (noncanonical: any `U64` represents its residue, reduced at
  the exports; this is the representation the Rust crate uses).
- Native: `clever c`, then Apple clang `-std=c11 -O3`. A second native build adds
  `-mllvm -inline-threshold=100` and is reported separately as a tuned build.
- wasm: `clever wasm` (the default route: wasm32 C linked by Homebrew clang with `-O3`) and
  `clever wasm --direct` (the reference emitter). Both are wasm MVP plus multi-value.
- Rust: `bench/poseidon2/rust-fixture` (`qp-poseidon-core = 3.1.0`), release profile
  (`opt-level = 3`, fat LTO, `codegen-units = 1`, `panic = "abort"`), no extra flags, default
  target CPU. Native as a static library linked into the same C driver as Clever; wasm as
  `wasm32-unknown-unknown`.
- One sample is one call of `perm_chain_xor_fast(100000)`. Native binaries are fresh
  processes run in one loop whose order reverses every other round, after one discarded
  warmup round. The wasm modules are timed the same way inside one Node process, each run
  once as warmup after all 12 output lanes of every module are checked against the first at
  chain lengths 0 to 1000. Every timed result must equal the others (xor
  4139566418512165789).

Toolchains: Apple clang 21.0.0 (clang-2100.3.34.2), Homebrew clang 23.1.4, Node v24.14.1,
rustc 1.98.1, Lean 4.34.0. Commit `c638b5f` plus this tool.

### Recorded run

Measured 2026-11-10, 25 samples. **The machine was busy**: the 1-minute load average was 15
and the 5-minute one 40 when the run started (other agents were building and testing).
Samples spread by a factor of two, so three statistics are shown: the median (the required
headline, and the noisiest here), the fastest sample, and the median of the 25 per-round
ratios to Rust, with the number of rounds in which Clever was faster. Raw samples:
[perf/poseidon2.json](data/poseidon2.json).

| Target | Build | Median ns/perm | vs Rust | Fastest | vs Rust | Paired median | Faster in | Bytes |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| native | Rust | 712.6 | 1.000x | 675.6 | 1.000x | | | |
| native | canonical, clang -O3 | 785.7 | 1.103x | 730.6 | 1.081x | 1.102x | 7/25 | |
| native | canonical, -O3 inline-threshold=100 | 766.5 | 1.076x | 728.1 | 1.078x | 1.104x | 5/25 | |
| native | lazy, clang -O3 | 707.1 | 0.992x | 683.2 | 1.011x | 1.004x | 12/25 | |
| native | lazy, -O3 inline-threshold=100 | 754.5 | 1.059x | 741.5 | 1.097x | 1.086x | 6/25 | |
| wasm | Rust | 2,323.3 | 1.000x | 1,939.0 | 1.000x | | | 27,615 |
| wasm | canonical, `clever wasm` | 2,133.0 | 0.918x | 1,601.6 | 0.826x | 0.874x | 14/25 | 24,193 |
| wasm | canonical, `clever wasm --direct` | 2,575.1 | 1.108x | 1,965.5 | 1.014x | 1.039x | 11/25 | 46,719 |
| wasm | lazy, `clever wasm` | 2,142.1 | 0.922x | 1,578.3 | 0.814x | 0.835x | 20/25 | 10,825 |
| wasm | lazy, `clever wasm --direct` | 2,331.9 | 1.004x | 1,589.4 | 0.820x | 0.825x | 20/25 | 19,466 |

How to read it:

- **wasm, default route.** The noncanonical source wins (faster in 20 of 25 rounds; 8% by
  median, 16-19% by fastest sample and paired ratio). The canonical source is faster by
  median (8%) and paired ratio (13%) but only in 14 of 25 rounds, which by the two-thirds
  rule is a tie, and the 11-sample run minutes earlier had it 25% slower by median: on this
  busy machine the result is inconclusive. The earlier quiet-machine runs of the same route
  (0.81x-0.86x, see History) suggest a win, but they are other sessions and are not
  combined with this one.
- **wasm, reference emitter.** Ties Rust on the canonical source. On the noncanonical one
  it is faster in 20 of 25 rounds and by fastest sample (0.82x), but level by median
  (1.004x): a soft win. Its modules are about twice the size of the default
  route's.
- **native, noncanonical.** A tie: 0.992x by median, 1.011x by fastest sample, faster in 12
  of 25 rounds.
- **native, canonical.** A loss of 8-10% by every statistic.
- **Tuned inlining does not help.** `-inline-threshold=100` is neutral on the canonical
  source and 6-10% slower on the noncanonical one.

A shorter run of the same script minutes earlier (11 samples, same load,
[perf/poseidon2-11-samples.json](data/poseidon2-11-samples.json)) shows how far plain medians
move on this machine: it put the canonical default-route wasm at **1.251x** Rust by median
while its fastest sample was 0.832x and its paired median 0.840x. The fastest-sample ratios
of the two runs agree within 0.02 in every row; the medians do not. A quiet machine is
needed before quoting the medians to two digits.

### The lazy linear layers (landed)

Both JSON files also contain rows named `lazy-wip`: the rewrite of the noncanonical kernel's
linear layers (each lane summed exactly in `U128` and reduced once, round constants folded into
the same sum) that is now `examples/poseidon2_lazy.clvr` on `main`. In that busy-machine run it
measured:

| Target | Build | Median | vs Rust | Fastest vs Rust | Paired median | Faster in |
|---|---|---:|---:|---:|---:|---:|
| native | lazy-wip, clang -O3 | 667.8 | 0.937x | 0.961x | 0.965x | 16/25 |
| wasm | lazy-wip, `clever wasm` | 2,114.8 | 0.910x | 0.836x | 0.828x | 22/25 |
| wasm | lazy-wip, `clever wasm --direct` | 1,859.1 | 0.800x | 0.775x | 0.768x | 24/25 |

It landed once its laws checked: 18 laws, none by `sorry`, cover every word operation and
every lane of both linear layers (docs/guides/PROOF_STATUS.md); the model checks in about 10 s.

Landing measurement, 2026-11-10, macOS host (Apple M5 Max), Apple clang 21 `-O3`, one thread,
fresh processes alternating in reversed order every other round, 15 rounds of
`perm_chain_xor_fast(100000)`, host load average 12 (other agents running). C generated by
`clever c` in the VM; all three return xor 4139566418512165789. The Rust baseline was not
rerun, so there is no Rust ratio here.

| Build | Median ns/perm | Fastest | vs canonical (paired median) | Faster in |
|---|---:|---:|---:|---:|
| `poseidon2.clvr` (canonical) | 780.4 | 742.4 | 1.000x | |
| previous `poseidon2_lazy.clvr` | 699.1 | 688.4 | 0.906x | 15/15 |
| `poseidon2_lazy.clvr` with lazy linear layers | 608.3 | 595.9 | 0.786x | 15/15 |

The new kernel is 0.865x the previous lazy one (paired median, faster in 15/15).

## Why the numbers are what they are

### The two wasm routes

`clever wasm F -o out.wasm` is the LLVM route and the default:

1. Flow is lowered as for C (small literal loops expanded), optimized, and legalized for
   wasm by `Legalize.legalizeWasmC`: `U128` becomes `(lo, hi)` pairs of `i64`, 128-bit
   division uses the Flow helper, and `mulhiU 64` is kept as one instruction.
2. The C backend's `wasm32` dialect prints freestanding C with no `__int128` and no runtime
   library. It defines its own `memcpy`/`memmove`/`memset`, since wasm MVP has no bulk
   memory.
3. clang links it (`CLEVER_CC`, else the first clang with the wasm32 target) with
   `-mcpu=mvp -mmultivalue`, the experimental-mv ABI and `--no-wasm-opt`. The default
   optimization flag is plain `-O3`; `CLEVER_WASM_CFLAGS` replaces it.

`mulhiU 64` is printed as `clv_mulhi64`: four 32x32 multiplies with an empty `asm` on one
input half. Without the `asm`, LLVM recognizes the textbook expansion, folds it back into an
`i128` multiply and emits a `__multi3` call, which is what Rust's module does. With it, the
multiplies stay inline. No trap check is involved in this; it only changes how one
arithmetic operation is lowered.

(Removed on 2026-11-14: the direct emitter and `--direct` no longer exist; this section
records what it measured. Since 2026-11-22 `clever wasm --direct` is a new, verified Wasm 2.0
emitter: [WASM-DIRECT.md](WASM-DIRECT.md).) `clever wasm F --direct -o out.wasm` was Clever's own binary emitter. It needs no clang, has
the same exports, imports, ABI and feature set, and is the **reference path**: it is kept
correct and tested on every program, and it is not where tuning effort goes. Five wasm-only
optimizer steps were added to it before the LLVM route existed (scalar helper flattening,
innermost loop expansion, a shorter `mulhi` expansion, selects for boolean products,
if-conversion with re-guarded traps; see [OPTIMIZER.md](../guides/OPTIMIZER.md)). They took it from
2.9x (canonical) and 1.37x (noncanonical) of Rust's time to the tie and win above.

Pitfalls recorded while building the LLVM route:

- When Binaryen is on `PATH`, clang runs `wasm-opt -O3` after linking. That makes the output
  depend on the machine and marks the module as using sign-ext and mutable-globals. It did
  not help, so the route passes `--no-wasm-opt`.
- `-O3 -mllvm -inline-threshold=100` was the best setting for the older `__int128` C route.
  On this route it is 9-13% slower on the canonical source and ties on the noncanonical one.
- Expanding small loops before LLVM (C's policy) made `-O3` 7-20% faster than keeping loops
  rolled, for modules 1.7x-1.9x larger.

### The field representation

`examples/poseidon2.clvr` canonicalizes after every operation and branches on carries.
`examples/poseidon2_lazy.clvr` keeps noncanonical words, computes carries arithmetically, adds
round constants with a specialized addition that uses their proven bound `< p`, and
canonicalizes at the exports. Rust's crate already uses this technique, so it closes a gap
to Rust; it is not an advantage over Rust. It is worth about 10% natively in the run above
(785.7 to 707.1 ns) and little on the default wasm route, where LLVM if-converts the
canonical code anyway.

Its laws (`addRaw`, `addRoundConstant`, `reduceRaw`, `mulRaw`, `exp7Raw` and the constant
bound) are stated next to the code and proven against the generated Lean model, with only
`propext`, `Classical.choice` and `Quot.sound` as axioms; `proofs/check.sh` also plants five
one-token bugs and requires each to break a proof. Not proven: the `U128` no-overflow bounds
of the linear layers, that the Lean model means what the interpreter does, and the compiler.

### The Flow optimizer

`clever c` and `clever wasm` run `Flow.Optimize` (bounded helper inlining, interval and
constant propagation, scalar replacement of fixed stack buffers, dead definitions);
`--no-opt` turns it off. On the canonical source it took the native build from 1.31x to
about 1.10x of Rust's time (0.86x-0.89x of the unoptimized time in same-run comparisons).
It is tested, not proved: six interval transfer rules are kernel-checked, the rest is
covered by the differential suite, a `--no-opt` suite, and the fuzzer's optimizer profile.
Details and its own measurements are in [OPTIMIZER.md](../guides/OPTIMIZER.md).

## What is trusted

A performance number is only worth quoting if the fast code computes the right thing. For
the numbers above:

- **Checked by machine on every run**: every timed result is bit-identical across all
  builds and Rust. `tests/run.sh` runs 65 programs on the interpreter, C, both wasm routes
  and the Lean model, with and without `--no-opt`, including every lane of the Poseidon2
  reference vectors and the Rust oracle for both sources.
- **Proven**: the field laws listed in `docs/guides/PROOF_STATUS.md`, about the Lean model of the source.
- **Trusted, not proven**: the elaborator, lowering, optimizer, legalization and every
  backend; the Lean model's agreement with the interpreter; clang/LLVM, `wasm-ld`, V8 and
  the Rust toolchain.

## Open gaps

1. Native code ties Rust at best. Closing it needs either the unlanded linear-layer rewrite
   with finished proofs, or compiler work on check removal from laws.
2. No law removes a check. `requires`-style contracts and law-discharged checks are the
   thesis of the language and are not implemented.
3. One kernel. No SHA-2/SHA-3/AES/field-multiplication benchmarks, no use of the NEON, AES,
   SHA or PMULL instructions, no SIMD in wasm, no batched or GPU throughput.
4. Rust was not tuned for wasm. A Rust build that splits the multiply by hand would likely
   remove most of the wasm margin.
5. Measurements were taken on a loaded machine and should be repeated on a quiet one, and on
   a second engine and architecture.
6. The Lean model of a kernel with large proofs can be slow to check (the unlanded kernel
   exceeded 600 s), which limits how much proof the differential suite can carry.

## History

Earlier results, kept because later claims build on them. Each line was measured in its own
run; ratios are within that run, and absolute times between lines are not comparable.

| Stage | Native vs Rust | wasm vs Rust | Data |
|---|---:|---:|---|
| First benchmark, canonical source, no optimizer, direct wasm | 1.31x | 2.65x | (table in git history, `docs/BENCH.md`) |
| + Flow optimizer | 1.09x-1.13x | 2.86x-2.94x direct | `perf/history/optimizer-benchmark*.json` |
| Canonical source, `clever c` output through clang for wasm32 (`__int128`, `__multi3`) | | 1.10x-1.14x | `perf/history/wasm-comparison-recorded.json`, `wasm-backends.json` |
| Noncanonical source, same `__int128` route, inline-threshold=100, with `wasm-opt` | 0.93x-1.01x (tie) | 0.96x-1.01x, about 0.98x | `perf/history/lazy-field-benchmark*.json` |
| Noncanonical source, direct wasm before the wasm-only steps | | 1.34x-1.38x | `perf/history/wasm-backends.json` |
| Direct wasm with the five wasm-only steps | | 0.77x-0.86x noncanonical, 0.95x-1.02x canonical | `perf/history/direct-wasm-*.json` |
| LLVM route as a backend (`clever wasm`), quiet runs | | 0.81x noncanonical, 0.84x-0.86x canonical | `perf/history/wasm-llvm-backend.json` |

Findings from those investigations that still hold:

- On the direct emitter, removing allocation zeroing or all trap-only guards each saved less
  than 1% on this kernel; the cost was multiply legalization, calls and fragmented
  arithmetic, not checks.
- V8 inlines wasm calls only within a budget of about twice the caller's size, so the direct
  emitter has to flatten small helpers itself. Scalar flattening is worth 25-45% there,
  innermost loop expansion 15-20%, boolean selects 26-27% on the noncanonical source, and
  if-conversion 43-45% on the canonical one. The shorter `mulhi` expansion made no
  measurable difference once the rest was in place.
- The `__int128` route's "2% faster than Rust on wasm" depended on clang's implicit
  `wasm-opt`; without it that route was 1.04x Rust.
- Natively, a Rust build with `-C llvm-args=-inline-threshold=100` was the fastest Rust build
  tried and was 2-4% ahead of Clever's best native build. On wasm that Rust build was slower
  than Rust's default.
- Sizes (stripped): Clever's fastest native build of the noncanonical source had 6.5x Rust's
  machine code (27,416 against 4,236 bytes of `__text`).

Older scripts that produced these numbers remain in `tools/`
(`bench_optimizer.py`, `bench_lazy_field.py`,
`rust-baseline/bench.sh`); new claims should come from `bench/poseidon2/bench_perf.py`.
