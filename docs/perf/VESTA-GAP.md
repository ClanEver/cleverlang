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
