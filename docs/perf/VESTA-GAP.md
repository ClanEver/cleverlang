# Vesta MSM: where the gap to Zakura is (2026-11-10)

Three independent investigations of `lib/crypto/vesta.clv` (main at ad030e9) against
zakura-pasta-curves 4.0.0's generic GLV multiexp (features as deployed, aarch64-asm on, no
`orbits`, one thread), 2,048 terms, c = 9, the same inputs as `msm_census.py`. The scripts
and raw data were scratch files of that session; the numbers below are the record.

## Measure on the macOS host, not in the Linux VM

In the OrbStack VM, `clang -mcpu=native` resolves to `-target-cpu generic` (clang 23), and
the VM has no PMU. Instruction counts taken there (ptrace single-stepping) put Clever at
97.1M per MSM; the same C built with Apple clang (`-mcpu=native` = apple-m4) on the host runs
85.3M. Zakura is about 79.2M in both places. VM numbers overstate the gap about 3x.

Benchmarks and counts go on the host: from the VM, `mac sh -c '...'` runs a command there;
`/usr/bin/time -l` prints instructions retired and cycles without privileges. Generate C
with the VM's `clever`, compile and run it on the host, never run `lake` on the host in a
shared worktree, and build Rust on the host with a separate `CARGO_TARGET_DIR`.

## Findings (host, hardware counters)

| | Clever | Zakura |
|---|---:|---:|
| Instructions per MSM | 85.1M | 79.0M (Clever +7.8%) |
| Cycles per MSM (median, loaded host) | 20.0M | 17.3M (Clever +16%) |
| Field multiplications / squarings / inversions | 344,693 / 88,269 / 82 | 343,637 / 88,269 / 82 |

The algorithm is the same to 0.3% of multiplications. An isolated `fqMul` is as tight as
Zakura's assembly (143 against 141 instructions in a dependent chain). The gap is codegen
and bookkeeping, and the cycle gap is larger than the instruction gap: most of it is
instruction-level parallelism in the batch-inversion step.

Instruction gap by phase (+6.16M): tree forward prefix products +3.2M (codegen, about 164
instructions per multiply against 135); constant-time inversion +1.5M (81 x 25.4k against
Zakura's variable-time 6.8k); level loop scanning all 40 levels +1.1M; scatter negating
every point +1.1M; running sum +0.9M; backward pass, Booth recoding and setup -1.7M.

Cycle gap: `finishLevel` is about 72% of it (IPC about 4.2 against 4.7 at nearly equal
instruction counts).

## Prototypes measured (host, cycles relative to main; all give the correct result)

| Change | Instructions | Cycles |
|---|---:|---:|
| `finishLevel` lanes interleaved statement by statement (2 lanes) + level-loop early exit | +0.8M | 0.91-0.93 |
| the same with 4 lanes | +1.2M | 0.93-0.94 |
| level-loop early exit alone | -1.08M | about 0.99 |
| 2 lanes, not interleaved | +0.8M | about 0.99 |
| Zakura's CIOS multiply transcribed into `pasta.clv` | +6.5M | about 1.10 (worse) |

Statement order is the lever, as in X25519 (docs/perf/X25519.md).

## Plan, in order

1. Source: interleave `finishLevel`'s lanes; early exit of the level loop; a variable-time
   inversion (the MSM is variable time already); negate only for negative digits; seed
   lanes from the first denominators. Expected about parity with Zakura's generic path.
2. Compiler (SPEC-v2 §6 `sched`): interleave independent field-operation chains round-robin
   at whole-operation granularity, and unroll-and-jam loops of independent lane steps
   (branch-free full groups, remainder outside). The target is the interleaving result above
   on unchanged source.
3. Compiler, C backend: keep wide constants used many times in a hot function in registers
   (about 98 rebuild instructions per addition with clang 23, 20-30 with Apple clang); emit
   adc/sbcs with xzr for `addCarry(x, 0, c)`-style carries instead of cset/cinc (about 2M).
4. Algorithm (operation-count model, estimates against Zakura generic): a batched-affine
   running sum across all windows with c + 1 and one inversion per tree level across
   windows: -15.5% field work at 2,048 terms. For the fixed SRS bases of a Halo 2 verifier, a
   table of 2^(c w) P (1.9 MiB at 2,048 bases, c = 13) with one shared bucket set: -36%,
   estimated 0.74x Zakura generic, near Zakura's prepared path (12 MiB). Not worth it at
   these sizes: Luo-Fu-Gong bucket sets, gnark-style conflict scheduling, mixed window widths.

## Results (2026-11-10)

Host M5 Max, Apple clang 21 `-O3 -mcpu=native`, `clever c` from main at each step (with the
scheduling pass of §6, which landed during this work). Per-MSM hardware counters:
`(counters of R + 1 MSMs - counters of 1 MSM) / R` in one process, variants alternated
round by round, medians of 7-11 rounds (spreads within 1-2%), host load 2-4 unless noted.
Zakura is zakura-pasta-curves 4.0.0 through bench/crypto/pasta/rust: `generic` is
`try_multiexp_vartime`, `prepared` its fixed-base path (`try_prepare_zero_check`, then
`multiexp_with_terms_vartime`; preparation outside the measurement, none at 16,384 terms).
Same inputs as bench/crypto/pasta/msm.c (seeded points [s]G and scalars); every run's result
was compared with Zakura's. Wins under 5% are called ties.

Zakura for reference: generic 15.3M instructions / 3.47M cycles (256 terms), 78.9M / 17.3M
(2,048), 476.9M / 101.8M (16,384); prepared 8.3M / 1.93M (256), 50.5M / 11.3M (2,048).

### Step 1: source changes (b28e831)

Two lanes interleaved statement by statement in `finishLevel` with the tail outside the
loop and lanes seeded from their first denominators; `fqInvVar` (modinv64_var-style, for the
MSM only). The level-loop early exit had landed separately (9b9d074) and is in "before".

| Terms | c | Instructions | Cycles | / Zakura generic | / prepared |
|---:|---:|---:|---:|---:|---:|
| 256 | 7 | 20.91M -> 19.85M | 3.85M -> 3.71M | 1.11 -> 1.07 | 2.00 -> 1.92 |
| 2,048 | 9 | 105.4M -> 104.5M | 19.09M -> 18.63M | 1.10 -> 1.08 | 1.69 -> 1.65 |
| 16,384 | 12 | 628.8M -> 628.5M | 113.8M -> 111.4M | 1.12 -> 1.10 | - |

A tie (-2% to -4%), kept because every size gained. Split at 2,048 terms: the inverse alone
-2.2M instructions and -0.3% cycles (in isolation 12.2k instructions / 4.8k cycles against the
constant-time 22.5k / 5.4k: the variable-time version mispredicts); the lanes -2.5% cycles.
Not kept: 4 lanes (cycles a tie with 2, +3M instructions); `lanes for` over `fwdStep` /
`backStep` (19.39M cycles: inlined steps are scheduled as whole units); negating y only for
negative digits (-0.9M instructions, +1.5% cycles, the sign branch mispredicts).

### Step 2: batched-affine running sums (49b6be2)

Each window's buckets in g groups (8 below 1,024 terms, 16 above), all windows' chains of a
round in lockstep, two affine additions per chain and step sharing one inversion; c one
larger; the bucket trees of up to 8,192 points' worth of windows reduced together (one
inversion per level for all of them: 16 windows at 256 terms, 2 at 2,048, 1 at 16,384).

| Terms | c | Instructions | Cycles | / Zakura generic | / prepared |
|---:|---:|---:|---:|---:|---:|
| 256 | 7 -> 8 | 19.85M -> 16.69M | 3.73M -> 2.84M | 1.07 -> **0.82** | 1.93 -> 1.48 |
| 2,048 | 9 -> 10 | 104.5M -> 94.2M | 18.62M -> 16.05M | 1.08 -> **0.93** | 1.64 -> 1.42 |
| 16,384 | 12 -> 13 | 628.5M -> 574.0M | 111.4M -> 98.9M | 1.09 -> 0.97 (tie) | - |

The model predicted -15.5% field work at 2,048 terms; measured -13.8% cycles. Shared tree
inversions across windows: -6.9% at 256 terms, ties at 2,048 and 16,384 (more windows per
round was slower there: 8 windows at 2,048 cost +2%, the points stop fitting the caches).
g = 32 against 16 at 16,384 terms: -0.5%, a tie.

### Step 3: fixed bases (8274e07)

`vesta_prepare` writes 2^(c w) P_i as (x, zeta x, y); `vesta_msm_fixed` puts every window's
digits into one bucket set, one tree, one batched running sum (64 groups), no doublings.
**Different precomputation from Zakura's prepared path**: the table here is 12 W words per
base; the comparison is what a verifier pays per MSM once each side has its table.

| Terms | c | Table | Instructions | Cycles | / Zakura generic | / prepared |
|---:|---:|---:|---:|---:|---:|---:|
| 256 | 10 | 0.3 MiB | 11.39M | 1.91M | 0.55 | 0.99 (tie) |
| 2,048 | 13 | 1.9 MiB | 70.31M | 12.18M | 0.71 | 1.07 (tie) |
| 16,384 | 16 | 12 MiB | 460.3M | 89.5M | 0.88 | - |

The model's estimate at 2,048 terms was 0.74x Zakura generic; measured 0.71x. At 16,384 terms
c = 13..16 tie and the result is further from the model (0.88x against about 0.69x): one tree
round holds 2 n W = 327,680 points (21 MB per level), which the caches no longer hold.

### Summary against Zakura (cycles)

| Terms | Before (main at 9b9d074) | Variable bases now | Fixed bases now |
|---:|---:|---:|---:|
| 256 | 1.11x generic | 0.82x generic | 0.55x generic, 0.99x prepared |
| 2,048 | 1.10x generic | 0.93x generic | 0.71x generic, 1.07x prepared |
| 16,384 | 1.12x generic | 0.97x generic | 0.88x generic |

### The scheduling pass costs vesta.clv about 20M instructions

The §6 scheduling pass (842a505) landed while this work ran. With `clever c --opt-off sched`
the same source compiles to far fewer instructions, and now also to fewer cycles (2,048
terms, 9 rounds, load 5; 256 terms 7 rounds):

| Code | sched on: instructions / cycles | `--opt-off sched` | sched's cost |
|---|---:|---:|---:|
| main at 9b9d074, c = 9 | 105.4M / 19.10M | 84.2M / 19.56M | +21.2M instructions, cycles -2% (tie) |
| step 3, `vesta_msm`, c = 10 | 93.6M / 16.17M | 75.8M / 14.75M | +17.8M, +9.6% cycles |
| step 3, `vesta_msm_fixed`, c = 13 | 70.3M / 12.22M | 57.1M / 11.15M | +13.2M, +9.5% cycles |
| step 3, `vesta_msm`, 256 terms, c = 8 | 16.62M / 2.84M | 13.54M / 2.62M | +3.1M, +8.4% cycles |

Without the pass the variable-base MSM would be 0.85x Zakura generic at 2,048 terms and the
fixed-base one 0.98x Zakura prepared. The extra instructions are spills: the scheduled
`fq_mul` grows from 197 to 213 instructions (13 `ldp` / 11 `stp` against 9 / 7) and
`finishLevel` by 1,613 static instructions; hoisting loads and interleaving the field
multiplies past what 31 registers hold. On step 1 the pass also took back most of the
interleaving gain (with it off the two lanes gave 20.1M -> 18.1M cycles at 2,048 terms).
Not changed here (the pass belongs to `sched`); a register-pressure limit in its priority
function is the obvious lever.

### Open

- The scheduling pass's register pressure (above): about 10% of cycles today.
- `fqInvVar` is 12.2k instructions against Zakura's 6.8k; it has no `ctz` primitive (the
  de Bruijn table is not recognized by clang) and the `eta < 0` branch mispredicts.
- Fixed bases at 16,384 terms are memory-bound in the bucket trees; splitting the tree
  rounds (as `vesta_msm` does) should recover part of the model's 0.69x.
- tests/perf/expect: the static trap-site pins of vesta.clv (`checks.toml` 118, now 366
  with the new functions, and `roundBuckets` 37, now 55) fail; they were pinned on the old
  code and are not re-pinned here. The check executions of one 2,048-term MSM fell from
  999,918 to 946,987.
