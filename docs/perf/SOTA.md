# Crypto against the state of the art, before and after SPEC-v2 (2026-11-10)

One session, one machine: the code as it was before the first SPEC-v2 feature landed
(`pre-v2`, main at a9bdb7e), main just before the SPEC-v2 rewrite of the crypto libraries
(`main-before`, 41c9dfa: every v2 feature and the Vesta algorithm work of
docs/perf/VESTA-GAP.md landed, libraries not yet rewritten), and the rewrite itself
(`Clever`, 2bee491), against Zakura, dalek, AWS-LC, RustCrypto and OpenSSL. Every table is
one alternating run; ratios are only taken within a run.

## Environment

- **OrbStack Linux VM on an Apple M5 Max** (aarch64, 17 vCPUs, 15 GB), Linux
  7.2.12-orbstack, clang 23.1.4, rustc 1.98.1. Other agents shared the VM; the load average
  is given per run (all runs here started below 2.1).
- In this VM `clang -mcpu=native` resolves to the **generic** aarch64 target, and the VM
  has **no PMU**: `perf_event_open` has no instructions or cycles counters, and there is
  no `perf` or `/usr/bin/time`. Instruction counts below are user-space instructions counted
  by ptrace single-stepping (`bench/crypto/pasta/icount.c`); there are no cycle counts.
- These numbers are not comparable with the macOS host numbers of docs/perf/VESTA-GAP.md
  (Apple clang, `-mcpu=apple-m4`, hardware counters). There, the same C runs about 85M
  instructions per 2,048-term MSM against about 97M here, and Clever is closer to Zakura.
- Protocol (all four scripts): a fresh process per measurement, the order alternating and
  reversed every other round, one discarded warm-up round, medians, fastest sample, the
  median of paired ratios and the rounds won. A ratio within 5% of 1 is a tie.

Reproduce:

```sh
python3 bench/crypto/pasta/bench.py --samples 21 --checkout main-before=DIR1 \
    --checkout pre-v2=DIR2 --window pre-v2=7,9,12 --ablate linear --ablate sched
python3 bench/crypto/pasta/bench.py --icount 2048 ... (same rows, --window pre-v2=9)
sh bench/crypto/pasta/run.sh
python3 bench/crypto/x25519/bench.py --samples 21 --checkout main-before=DIR1 --checkout pre-v2=DIR2
python3 bench/crypto/sha2/bench.py --samples 21 --checkout pre-v2=DIR2
python3 tests/sched/bench.py
```

Raw data: `sota-pasta.json`, `sota-icount.json`, `sota-x25519.json`, `sota-sha2.json`;
the corrections' re-runs: `sota-x25519-alt.json`, `sha2-evp.json`.

## Summary

| Workload | pre-v2 | now | vs state of the art (now) |
|---|---:|---:|---|
| Vesta MSM, 256 terms | 949 us | 629 us (0.66x) | 0.79x Zakura generic, one thread (**win**); 1.41x Zakura prepared |
| Vesta MSM, 2,048 terms | 4,634 us | 3,509 us (0.76x) | 0.82x Zakura generic, one thread (**win**); 1.24x Zakura prepared |
| Vesta MSM, 16,384 terms | 27,453 us | 21,519 us (0.78x) | 0.79x Zakura generic, one thread (**win**); Zakura has no prepared path |
| Pasta Fp / Fq multiply latency | 9.71 / 9.69 ns | 9.77 / 9.74 ns | tie with Zakura's assembly |
| Pasta Fp / Fq square latency | 9.33 / 9.29 ns | 9.32 / 9.31 ns | 0.94x Zakura (**win**, 21/21) |
| Pasta Fp / Fq multiply throughput | 6.36 / 6.36 ns | 7.12 / 7.11 ns (**1.12x, loss**) | 1.13x Zakura (**loss**) |
| X25519 | 12,679 ns | 12,548 ns (tie) | 0.64x dalek (**win**); 1.12x AWS-LC asm `_alt` (**loss**); the host agrees (0.67x, 1.07-1.12x) |
| Ed25519 verify | 20,885 ns | 21,241 ns (1.015x, tie; lost 20/21) | VM verdicts against dalek and AWS-LC withdrawn: the host gives 0.87x dalek (**win**) and 0.98-0.99x AWS-LC `_alt` (tie), docs/perf/X25519.md |
| SHA-256, 1 MiB | 586 MiB/s | 3,339 MiB/s (5.7x) | tie with Rust sha2 hw and OpenSSL |
| SHA-512, 1 MiB | 925 MiB/s | 1,778 MiB/s (1.9x) | 1.03-1.04x Rust hw and OpenSSL (tie, lost 20-21/21) |

The two losses against pre-v2 are both the compiler, not the library sources: the scheduling
pass (SPEC-v2 §6) costs the Pasta throughput kernel 12% (the `-sched` row is exactly pre-v2's
time), and Ed25519 verification is 1.5% slower (a tie by the rule, but it lost 20 of 21
rounds; `main-before` is already there, so the library rewrite did not cause it).

## What the rewrite changed in the sources

| File | pre-v2 | main-before | now |
|---|---:|---:|---:|
| lib/crypto/vesta.clvr | 635 | 1,117 | 941 |
| lib/crypto/pasta.clvr (+ tools/gen_pasta.py) | 406 (+265) | 314 | 254 |
| lib/crypto/x25519.clvr | 426 | 415 | 275 |
| lib/crypto/safegcd.clvr (new, shared) | | | 161 |

vesta.clvr grew between pre-v2 and main-before because the batched running sums and the
fixed-base MSM were added (docs/perf/VESTA-GAP.md); the rewrite took 176 lines out of it.

- **Generic field and computed constants** (§3): Fp and Fq are one `module PastaField(M)`;
  the test and benchmark exports are written once as inline functions of the module (14
  hand-copied exports gone); R mod m and R^3 mod m are computed at compile time
  (`Fq.ONE`, `Fq.R3`), so vesta.clvr has no Montgomery literals left.
- **Signed integers and generics in safegcd** (§2, §3): Bernstein-Yang inversion is one
  `module Safegcd(M)` on `I64`/`I128`, with m in signed62 form and m^-1 mod 2^62 computed
  by `const fun`s. x25519.clvr and vesta.clvr each carried a copy with hand-written shift
  and wide-multiply helpers; x25519.clvr's 145 lines became 6, and vesta.clvr's constant-time
  and variable-time inverses share the module's update and normalization.
- **GLV split on signed integers**: the two halves are below 2^127 in magnitude, so they
  are computed modulo 2^128 and read as `I128`; `mul128`, `sub256` and `storeHalf` are gone.
- **Typed record views** (§4): the scalar halves are `Half` records and every MSM term
  (P_i, phi(P_i)) is a `Point` in scratch, written once; the window code reads
  `terms[t]` instead of selecting between a base and a zeta-x region by hand-computed
  offsets, and the fixed-base table is read as `Entry` records; `ld4`/`st4` are gone.
- **Loops** (§5): the level loop stops when no bucket has two points (`anyPair`, `break`),
  and the next level's offsets are one `copyFrom` between two views of the scratch.
- **`lanes for`** (§6.3): finishLevel's two batch-inversion lanes and Pasta's four-chain
  throughput kernel are each one `lanes for` instead of statements written out per lane.
- **Scheduling** (§6): the X25519 ladder step is in RFC 7748's order (16 statements
  instead of 20); the pass recovers the hand interleaving.

Every program's results are unchanged (tests/run.sh, 284 programs, all five targets).

## Vesta MSM and the Pasta fields

`bench/crypto/pasta/bench.py --samples 21`, load 2.1 at the start, 1.7 at the end.
**Every MSM here is single-threaded**: Clever's MSM has no threads, and Zakura runs in a
one-thread rayon pool (`RAYON_NUM_THREADS=1`). Zakura as deployed builds with its
`multicore` feature (with aarch64-asm, deferred and glv, the features of this benchmark's
Cargo.toml); with 4 threads one sample took 9.4 ms at 16,384 terms, about 2.4x faster than
single-threaded Clever (one sample, a later session, not alternated).
`-linear` and `-sched` are this checkout compiled with `clever c --opt-off linear` and
`--opt-off sched`. Each Clever row runs its own best window: c = 8, 10, 13 for the current
code (bench/crypto/pasta/msm.c tries c = 5..14), 7, 9, 12 for pre-v2. Every MSM row printed
the same result.

MSM, us per MSM, median (paired median of Clever's time over the row's; below 1 means Clever is faster):

| Row | 256 terms | 2,048 terms | 16,384 terms |
|---|---:|---:|---:|
| **Clever** | **629** | **3,509** | **21,519** |
| main-before | 645 (0.983) | 3,653 (0.957) | 22,997 (0.937) |
| pre-v2 | 949 (0.664) | 4,634 (0.756) | 27,453 (0.784) |
| -linear | 630 (1.005) | 3,602 (0.972) | 22,159 (0.971) |
| -sched | 647 (0.969) | 3,630 (0.968) | 22,292 (0.965) |
| Zakura generic | 801 (0.786) | 4,258 (0.817) | 27,088 (0.794) |
| Zakura prepared | 447 (1.410) | 2,837 (1.240) | none |

- The rewrite against main-before: 1.7%, 4.3% and 6.3% faster, winning 17, 21 and 20 of
  21 rounds. Below 5% at two sizes, so: not slower, a tie at 256 and 2,048 terms and a
  small win at 16,384. The terms are now read from one contiguous `Point` array instead
  of a base plus a zeta-x region chosen per term, which is the likely source.
- Clever's generic MSM beats Zakura's generic GLV multiexp, both on one thread, by 18-21%
  at every size here. Two asymmetries favour Clever slightly: its scratch is allocated once
  outside the timing while Zakura allocates per call (adding a `calloc` + `free` per MSM
  cost Clever 2% at 2,048 terms and 5% at 16,384 in a later alternating run: 0.84x and
  0.80x Zakura with it, still wins), and its windows (c = 8, 10, 13) were tuned on these
  inputs while Zakura uses its own planner.
  Most of this is the batched-affine running sums and the tree rounds of VESTA-GAP.md
  steps 1-2: in this run pre-v2 took 1.18x, 1.09x and 1.01x Zakura's time.

**Zakura's prepared fixed-base path** (`rs_vesta_prepared_bench`:
`try_prepare_zero_check` once outside the timing, then `multiexp_with_terms_vartime`) is
a different and better algorithm for bases known in advance; it is not like for like with
a generic MSM. Clever's generic MSM is 1.41x and 1.24x its time at 256 and 2,048 terms.
Clever's own fixed-base API (`vesta_prepare` + `vesta_msm_fixed`, VESTA-GAP.md step 3,
also a different precomputation from Zakura's) against it, from `bench/crypto/pasta/run.sh`
(best of 5, not alternating, and Clever's best over 8 windows, 40 samples, against
Zakura's 5; load 0.8):

| Terms | Clever fixed (best c) | Zakura prepared | ratio |
|---:|---:|---:|---:|
| 256 | 411 us (10) | 433 us | 0.948 |
| 1,024 | 1,462 us (12) | 1,539 us | 0.950 |
| 2,048 | 2,637 us (13) | 2,811 us | 0.938 |
| 4,096 | 5,030 us (13) | 6,385 us | 0.788 |
| 16,384 | 18,663 us (16) | none | |

An alternating re-run (11 rounds, fresh processes, a later session) confirmed the ratios:
0.905 at 256 terms (Clever faster in 11 of 11 rounds) and 0.940 at 2,048 (10 of 11).

The rewrite did not slow the fixed-base path: two alternating runs of msm.c built from
main-before and from the rewrite gave 2,603/2,624 us against 2,723/2,734 us at 2,048
terms, and 18.2 ms against 19.1 ms at 16,384.

Fields, ns per operation (Zakura is its aarch64 assembly field multiply):

| Kernel | Clever | main-before | pre-v2 | -linear | -sched | Zakura |
|---|---:|---:|---:|---:|---:|---:|
| Fp multiply latency | 9.77 | 9.78 | 9.71 | 9.78 | 9.66 | 9.78 |
| Fp square latency | 9.32 | 9.32 | 9.33 | 9.30 | 9.32 | 9.88 |
| Fp multiply throughput | **7.12** | 7.12 | **6.36** | 7.11 | **6.35** | 6.27 |
| Fq multiply latency | 9.74 | 9.78 | 9.69 | 9.79 | 9.70 | 9.78 |
| Fq square latency | 9.31 | 9.28 | 9.29 | 9.28 | 9.32 | 9.88 |
| Fq multiply throughput | **7.11** | 7.10 | **6.36** | 7.10 | **6.37** | 6.33 |

The throughput kernel (four independent multiply chains) lost 12% between pre-v2 and now,
in 21 of 21 rounds, and `--opt-off sched` gives it back exactly: the scheduling pass
interleaves the four chains' multiplies past what the registers hold (VESTA-GAP.md found
the same spills in `fq_mul` on the host: 197 -> 213 instructions). Without the pass Clever
ties Zakura's assembly (1.01x); with it, it loses 1.13x. The `lanes for` rewrite of that
kernel is not the cause (main-before, four chains written out, has the same time). The
latency kernels are unchanged everywhere.

### Instructions per 2,048-term MSM

Counted by ptrace single-stepping between two marks (one MSM; inputs converted and bases
prepared outside the count), the only counter this VM has. Clever at c = 10 (pre-v2 at its
best, c = 9):

| Row | Instructions | / Clever |
|---|---:|---:|
| Clever | 97,074,117 | 1.000 |
| main-before | 98,246,496 | 1.012 |
| pre-v2 | 100,732,545 | 1.038 |
| -linear | 94,116,098 | 0.970 |
| -sched | 81,790,829 | 0.843 |
| Zakura generic | 79,568,926 | 0.820 |
| Zakura prepared | 50,948,775 | 0.525 |

Clever runs 22% more instructions than Zakura generic and is still 18% faster in this VM:
fewer of its instructions are on the critical path (batched inversions, no Jacobian
running sum). The scheduling pass adds 15.3M instructions (+19%) and still makes the MSM
3% faster here; on the host it made it about 10% slower (VESTA-GAP.md), so the pass's
effect depends on the core it is tuned for, and the generic target clang uses here is not
the M5's.

### Checks

`msm_census.py` and `clever c --count-checks` (tests/perf/drivers/vesta_msm.c), 2,048
terms, c = 9, deterministic:

| Code | Check executions per MSM | Static trap sites in the C |
|---|---:|---:|
| pre-v2 | 4,661,274 | 297 (no fixed-base path then) |
| main-before | 946,987 | 584 |
| now | 923,087 (926,425 at c = 10) | 555 |
| now, `--opt-off linear` | 1,670,699 | 1,142 |
| now, `--opt-off inline` | 984,527 | 548 |
| now, `--opt-off sched` | 923,087 | 555 |

Where the surviving executions are (now, c = 9): pairLevel 320,371 (bucket offsets and
point indices loaded from memory, kept as `memory`), placeWindow 177,045 (the bucket
position read from scratch), finishLevel 124,363, sortBuckets 121,870, windowDigits 61,455,
the variable-time inverse 52,158, runningSums 43,660. `clever checks` lists the rest of
the static sites; most are once-per-call overflow checks on the scratch-layout arithmetic
(`kept: nonlinear`) and disjointness checks of views (`kept: budget`). Executions fell 80%
from pre-v2; time did not follow: `-linear` is 3% slower (a tie), with 3% fewer
instructions.

`tests/perf/expect/checks.toml`'s count pin is re-pinned to 923,087, and then to 923,090
by the fix that keeps definition axioms on their own paths (SPEC-v2 §1.3): vesta_msm,
already short of query budget, spends it differently: three bounds checks of
`collectBuckets`'s arguments are now kept for budget and two checks in vesta_msm_fixed go
(static sites 555 to 556 on C), 3 more executions per MSM. The static pins
(vesta.clvr 118, roundBuckets 37, pasta.clvr 10) already fail on main-before (584, 55, 13)
and are left as they are (SPEC-v2 §11 records why pasta's moved).

## X25519 and Ed25519

`bench/crypto/x25519/bench.py --samples 21`, load 0.8. AWS-LC (aws-lc-sys 0.47.0, its
s2n-bignum assembly) builds in this VM.

| Implementation | X25519 median ns | Ed25519 verify median ns |
|---|---:|---:|
| **Clever** | **12,548** | **21,241** |
| main-before | 12,575 | 21,272 |
| pre-v2 | 12,679 | 20,885 |
| dalek (default, 51-bit limbs) | 19,484 | 19,677 |
| dalek native | 19,507 | 19,622 |
| dalek fiat | 22,847 | 21,413 |
| AWS-LC asm, as dispatched in the VM (non-`_alt`) | 14,839 | 25,226 |

Paired medians, Clever over the row: X25519 0.997 main-before, 0.993 pre-v2 (ties), 0.644
dalek (win, 21/21). Ed25519 1.000 main-before (tie), 1.015 pre-v2 (tie, but lost 20/21),
1.081 dalek, 0.994 dalek fiat (VM only; the host has Clever 0.87x dalek and 0.81x dalek
fiat). The `native` builds tie their plain builds
everywhere.

**AWS-LC: the row above is not its best code, and the "wins" first reported against it
were wrong.** On Linux AWS-LC recognises only Arm Neoverse cores by MIDR
(`cpu_aarch64_linux.c`); this VM reports MIDR 0x610f0000 (Apple), so AWS-LC never sets
`ARMV8_APPLE_M` and runs s2n-bignum's non-`_alt` X25519 and Ed25519 code. On macOS it sets
the bit and runs `_alt`, the faster code on these cores (docs/perf/X25519.md). The bench
now has an `AWS-LC asm alt` row that sets the bit after AWS-LC's own probe
(bench/crypto/x25519/rust-awslc/src/lib.rs). One alternating run with it (21 samples,
2026-11-10, load 1.9 at the start, [sota-x25519-alt.json](data/sota-x25519-alt.json)):

| Implementation | X25519 median ns | Ed25519 verify median ns |
|---|---:|---:|
| Clever | 12,814 | 21,560 |
| dalek | 19,876 | 19,971 |
| AWS-LC asm, as dispatched in the VM | 15,152 | 25,643 |
| AWS-LC asm `_alt` | 11,463 | 16,762 |

Clever over AWS-LC `_alt`: X25519 **1.118x, loss** (faster in 0 of 21 rounds), Ed25519
1.291x (0 of 21) in the VM. **Host check (perf stream, docs/perf/X25519.md):** X25519 is a
loss there too (1.07-1.12x in three runs), but Ed25519 is not: 0.98-0.99x `_alt` (tie) and
0.87x dalek (win) on the host, so the VM's Ed25519 verdicts below (loss against `_alt`, loss
against dalek) do not hold and are withdrawn; the VM's generic-target code is the likely
cause. Against the dispatched row the ratios reproduce the first run
(0.848 and 0.841); against dalek too (0.644 and 1.083). Against AWS-LC's fastest
configuration on this CPU Clever loses both workloads; the macOS host run of X25519.md
(0.975x against `_alt`, a tie) was on the host's compiler and is not compared with these.

The ladder step is now in RFC 7748's order. `tests/sched/bench.py` (15 samples, load 0.9):
textbook order with the pass 12,534 ns, hand order 12,555 ns (paired 0.999, tie);
textbook order without the pass 13,929 ns (1.107x). The pass is what makes the plainer
source free. Static trap sites in x25519.clvr's C: 36 in pre-v2, 5 now.

The Ed25519 gap to dalek seen here (8%) does not exist on the host (Clever 13% faster
there); in the VM both are generic-target builds of different code.

## SHA-256 and SHA-512

`bench/crypto/sha2/bench.py --samples 21`, load 1.0. Clever is lib/crypto/sha256.clvr /
sha512.clvr with the SHA-2 intrinsics (SPEC-v1 §8.4); pre-v2 is the scalar code.

| Algorithm, message | Clever | pre-v2 | Rust sha2 hw | Rust hw native | OpenSSL |
|---|---:|---:|---:|---:|---:|
| SHA-256, 64 B | 1,292 MiB/s | 284 | 1,098 | 1,364 | (432) |
| SHA-256, 1 KiB | 3,022 | 545 | 2,945 | 3,034 | (2,345) |
| SHA-256, 1 MiB | 3,339 | 586 | 3,327 | 3,325 | 3,324 |
| SHA-512, 64 B | 802 | 444 | 786 | 789 | (336) |
| SHA-512, 1 KiB | 1,565 | 820 | 1,617 | 1,613 | (1,407) |
| SHA-512, 1 MiB | 1,778 | 925 | 1,845 | 1,843 | 1,838 |

The bracketed OpenSSL numbers are wrong: the shim called the one-shot `SHA256()` /
`SHA512()`, which in OpenSSL 3 fetch the digest from the provider on every call (about
100 ns). With the digest fetched once and the context reused (the shim now), a later
alternating run (docs/perf/SHA2.md, load 1.1) gave Clever over OpenSSL 0.937 (SHA-256, 64 B,
a win at the 5% line, 20/21), 1.005 (SHA-256, 1 KiB), 1.010 (SHA-512, 64 B) and 1.026
(SHA-512, 1 KiB, behind in all 21 rounds): ties apart from the first.

- The intrinsics are worth 5.7x (SHA-256) and 1.9x (SHA-512) at 1 MiB.
- SHA-256 ties Rust and OpenSSL from 1 KiB up; at 64 B it loses to Rust with
  `target-cpu=native` (1.056x, lost 19/21), beats Rust's default build (0.85x) and is
  level with or slightly ahead of OpenSSL (0.937x in the later run).
- SHA-512 is 3.2-3.9% behind Rust hw and OpenSSL at 1 MiB (3.5% behind Rust at 1 KiB): a
  tie by the 5% rule, but it lost 20 or 21 of 21 rounds. The rewrite did not touch these files.

## What each feature bought

Measured by ablation where a switch exists, otherwise by comparing sources with the same
compiler. Times are the MSM at 2,048 terms unless stated.

| Feature | Measured effect |
|---|---|
| §1 checks (`linear`) | check executions 1.67M -> 0.92M per MSM (-45%), static sites 1,142 -> 555; time 0.972 (tie); instructions +3%. x25519.clvr sites 36 -> 5, unchanged time. |
| §2 signed integers | code: safegcd and the GLV split without hand-written sign helpers. Time: tie (the signed stream measured X25519 0.998). |
| §3 generics, `const fun` | code: one field module, one safegcd module, no generator script, constants computed. Machine code of the field functions identical apart from names. |
| §4 views, records | code: no offset arithmetic in the MSM's window code. With the contiguous terms array, the rewrite is 0.957 of main-before (tie, 21/21 rounds) and 0.937 at 16,384 terms (win). |
| §5 loops | the level loop stops early: 40 -> 6.4 level iterations per window, -13% check executions, -0.7% instructions (loops stream, measured on the code before the batched trees). |
| §6 sched | X25519 textbook order: 1.107x -> tie with hand order. MSM: +15.3M instructions but 3% faster in this VM (about 10% slower on the host, VESTA-GAP.md). Pasta throughput kernel: **12% slower** (loss). |
| §6.3 `lanes for` | code only: finishLevel and the throughput kernel; tie against the statements written out (0.997 and 1.009, measured when the lanes were rewritten). |
| SHA-2 intrinsics | 5.7x SHA-256, 1.9x SHA-512 at 1 MiB; ties with Rust and OpenSSL. |

## Remaining gaps and their causes

1. **Pasta multiply throughput, 1.13x Zakura** and 1.12x pre-v2: the scheduling pass
   reordering inside the four lanes' multiplies. **Fixed** by the perf stream (the pass now
   keeps the inner order of lane units and the input order unless an item would stall):
   1.04 / 1.00x Zakura on the host, a tie (VESTA-GAP.md). A register-pressure limit was
   tried first and did not help.
2. **Zakura's prepared path, 1.24x at 2,048 terms** against Clever's generic MSM: a
   different algorithm. Clever's own fixed-base MSM is 0.94x of it at 2,048 terms.
3. **X25519 1.12x AWS-LC `_alt`** (in this VM, and 1.07-1.12x on the host). The VM's
   Ed25519 losses (1.08x dalek, 1.29x `_alt`) are not reproduced on the host (0.87x dalek,
   0.98-0.99x `_alt`) and are withdrawn (docs/perf/X25519.md).
4. **SHA-512, about 4% behind** Rust hw and OpenSSL, consistent across rounds.
5. **Instructions**: Clever's MSM runs 22% more instructions than Zakura's generic one.
   The variable-time inverse was 12.2k instructions against Zakura's 6.8k (no `ctz`
   primitive; now `ctz`, -29% cycles on the host, VESTA-GAP.md), and 15M were the scheduling
   pass's spills (91 -> 82M instructions per 2,048-term MSM since the perf stream's change
   to the pass; 73M without it).
6. **Checks that remain are mostly memory-derived**: bucket offsets read from scratch
   (`kept: memory`) cannot be bounded by the fact engine; 0.9M executions per MSM.
7. **This VM** compiles for the generic aarch64 target and has no cycle counter; the host
   numbers of VESTA-GAP.md are the better guide to the M5 itself.
