# Map and Set against Rust's BTreeMap (2026-11-17)

The B+tree behind `Map<K, V>` and `Set<K>` (SPEC-v3 §17.1, `Clever/Core/MapGen.lean`) against
`std::collections::BTreeMap`, on the macOS host (Apple M5 Max), one thread. Stream
`std-ordered-map`, branch `work/std-ordered-map`.

## Setup

- **Clever:** `bench/map/map.clv` (`Map<U64, U64>`, keys from splitmix64), `clever c` +
  clang -O3 (`bench/map/run.sh`).
- **Rust, fastest configuration:** `bench/map/rust` built `--release` with fat LTO, one
  codegen unit, `panic = "abort"` and `-C target-cpu=native` (`.cargo/config.toml`), twice:
  with the system allocator and with mimalloc (`--features mi`). Every ratio is against the
  faster of the two for that cell. rustc 1.98.1.
- **Workloads** (each builds the map first): `insert` (n random insertions), `lookup` (then n
  lookups, half hit), `remove` (then every key removed in another order), `iterate` (then 10
  full iterations); the `f…` rows do the same work on **fresh keys every repetition** (seed
  `1 + 1000003 k`): with best of N over the same keys, the branch predictors of both
  programs learn the key sequence of a 1,000-key map, which flatters both (the 1k `insert`
  costs ~80k cycles with repeated keys and ~180k with fresh ones, for Clever and Rust
  alike).
- **Protocol:** the host bench lock held; programs alternate, the order flipping every cell;
  best of `REPS`; the load is printed before and after. A difference under 5% is a tie.
  During hill-climbing the host was shared with five other streams (load 25–150), so the
  decisions below used **cycle counts** (`/usr/bin/time -l`, "cycles elapsed", minimum over
  3–5 interleaved rounds), which other processes disturb much less than wall time.

## Where the time went (before)

`sample` of the 1k `insert` (inlining off): the node moves `mv` 50% (two checked 8-byte
accesses per word, keys and values moved separately), the in-node binary search 28%
(dependent loads, unpredictable branches), `ins` itself 17%. Removal did a lookup, then a
second descent in `del`, and the rebuild (garbage over half of the buffer) re-inserted every
entry: 25% of the 1k `remove`.

## What was tried (cycles per call, k = 1000, from the cycle harness)

| Change | Result | Kept |
|---|---|---|
| `mv` with a `requires` on both ranges, `for` loops: no check in the loop (SPEC-v2 §1) | 1k insert 228k → 144k | yes |
| `lb`/`ub` with a node-size `requires`, inline slot offsets | small gain on lookups | superseded |
| Branch-free binary search (fixed steps) | 100k lookups −15%, small maps flat | no |
| Vectorized count of all 32 slots (masked by `i < n`) | tie to a loss | no |
| Three probes pick a group of 8, vectorized count (masked) | 100k insert −20%; small maps flat | superseded |
| Same with the pad invariant (no masks) | −22% instructions per lookup, cycles flat at 1k | superseded |
| One-descent `remove` + bulk-loading rebuild | 1k remove 412k → 310k; 100k 120M → 84M | yes |
| 16-byte `Vec<U8, 16>` moves in `mv` | tie (−3%/+8%) | no |
| Node capacity 16 / 24 / 32 | 32 best at every size | 32 |
| **Linear scan with the pad as sentinel** (branches predicted, loads independent) | 1k insert 112k → 80k, lookup 193k → 123k, remove 256k → 161k; wins at 100k and 1M too | **yes** |
| Probe slot 15 (or two levels) before the scan | worse (mispredicts) | no |
| Iteration reading the value before the key (one check implies the other) | −3%, tie | no |
| Byte-string keys: compare an 8-byte prefix word (masked blob word against the zero-padded search key) before any byte | `bench/vec` 10^5 mapInsert −20%, mapLookup −18% cycles | **yes** |

The lesson of the search experiments: on these nodes the scan with predicted branches beats
every branch-free variant. A branch-free search makes each lookup one chain of dependent
loads, and the unpredictable hit/miss branch at the end of a lookup flushes the overlap with
the next one; the scan's comparisons do not wait for each other and the next node's address
is speculated.

## Results

`bench/map/run.sh 7 OLD` (2026-11-17 08:10, the bench lock held, load 8.4 at the start and
6.3 at the end, after 15 minutes waiting with the lock for the load to fall): best of 7, ms,
one thread. **Before** is the same `map.clv` compiled by the compiler of `main` (2187d47:
binary search, two descents per removal, rebuild by insertion); **after** is this branch;
**Rust** is the faster of the system-allocator and mimalloc builds of `BTreeMap` (LTO,
`target-cpu=native`). The 10^3 rows are a separate run (load 12.6) of best of 301, three
rounds in alternating order, the minimum of the rounds (the 10^3 cells of a best-of-7 run
are 15–80 µs and swing by 2× under load).

| op | n | before | after | Rust | before / Rust | after / Rust |
|---|---|---|---|---|---|---|
| insert | 10^3 | 0.040 | 0.015 | 0.016 | 2.50 | 0.94 (tie) |
| insert | 10^4 | 0.662 | 0.261 | 0.441 | 1.50 | 0.59 |
| insert | 10^5 | 8.666 | 5.417 | 6.752 | 1.28 | 0.80 |
| insert | 10^6 | 132.0 | 85.3 | 113.8 | 1.16 | 0.75 |
| lookup | 10^3 | 0.060 | 0.024 | 0.024 | 2.50 | 1.00 (tie) |
| lookup | 10^4 | 0.969 | 0.658 | 0.853 | 1.14 | 0.77 |
| lookup | 10^5 | 14.46 | 10.16 | 12.90 | 1.12 | 0.79 |
| lookup | 10^6 | 228.5 | 168.0 | 234.9 | 0.97 | 0.72 |
| remove | 10^3 | 0.117 | 0.032 | 0.031 | 3.77 | 1.03 (tie) |
| remove | 10^4 | 2.021 | 0.776 | 0.996 | 2.03 | 0.78 |
| remove | 10^5 | 26.82 | 11.50 | 14.08 | 1.90 | 0.82 |
| remove | 10^6 | 382.1 | 176.7 | 237.3 | 1.61 | 0.74 |
| iterate | 10^3 | 0.050 | 0.025 | 0.022 | 2.27 | 1.14 |
| iterate | 10^4 | 0.733 | 0.483 | 0.525 | 1.40 | 0.92 |
| iterate | 10^5 | 9.864 | 6.708 | 8.629 | 1.14 | 0.78 |
| iterate | 10^6 | 147.9 | 125.9 | 201.5 | 0.73 | 0.62 |
| finsert | 10^3 | 0.053 | 0.035 | 0.038 | 1.39 | 0.92 |
| finsert | 10^4 | 0.660 | 0.439 | 0.513 | 1.29 | 0.86 |
| finsert | 10^5 | 8.833 | 5.543 | 6.719 | 1.31 | 0.82 |
| finsert | 10^6 | 151.2 | 93.8 | 126.3 | 1.20 | 0.74 |
| flookup | 10^3 | 0.080 | 0.060 | 0.068 | 1.18 | 0.88 |
| flookup | 10^4 | 1.044 | 0.733 | 0.933 | 1.12 | 0.79 |
| flookup | 10^5 | 14.75 | 10.26 | 12.92 | 1.14 | 0.79 |
| flookup | 10^6 | 269.7 | 165.1 | 266.3 | 1.01 | 0.62 |
| fremove | 10^3 | 0.149 | 0.076 | 0.082 | 1.82 | 0.93 |
| fremove | 10^4 | 2.032 | 0.899 | 1.073 | 1.89 | 0.84 |
| fremove | 10^5 | 26.74 | 11.49 | 14.04 | 1.91 | 0.82 |
| fremove | 10^6 | 376.0 | 209.1 | 277.7 | 1.35 | 0.75 |

`Map<U64, U64>` now matches or beats `BTreeMap` in every cell but the iteration of a 1,000-key
map (1.14×); at 10^4 and more it is 0.6–0.9× for every operation. **Every `lookup`,
`remove` and `iterate` row (and the `f…` ones) includes building the n-key map first**, in
Rust as in Clever, so the work is equal but a row is not the cost of the operation alone.
Subtracting the `insert` row of the same session gives estimates (derived, not measured
separately) at 10^6: lookup alone 82.7 vs 121.1 ms (0.68×), remove alone 91.4 vs 123.5 ms
(0.74×), ten iterations alone 40.6 vs 87.7 ms (0.46×). At 10^3 the differences are a few µs
and within the noise. The two Rust builds were within 5% of each other in every cell except 10^4 insert
(mimalloc 9% faster) and 10^6 iterate (the system allocator 6% faster); the table takes the
faster in each cell.

**Byte-string keys** (`bench/vec` `mapInsert`/`mapLookup`, `Map<String, Buf<U64>>` with keys
`k<number>` of 2–7 bytes; Rust `BTreeMap<String, Vec<u64>>`). This workload allocates one
`String` and one `Vec` per entry, so Rust's allocator matters. bench/vec's crate now has a
`mi` feature, and `bench/vec/run.sh` compares against the faster of the system-allocator
and mimalloc builds. The table below (2026-11-17 09:30, bench lock held, load 12.1 → 6.7,
two runs, best of 7 per run and the minimum of the runs, 10^3 rows best of 201; programs
alternating, the order flipping every cell; one thread) ran four Rust builds: stock
`cargo --release` and fat LTO + one codegen unit + `panic = "abort"` + `target-cpu=native`,
each with the system allocator and with mimalloc. Clever is clang -O3 without
`-march=native`. **Rust** is the fastest of the four in each cell (always a mimalloc build);
*vs sys* is against the faster system-allocator build, the competitor of the earlier
version of this table.

| op | n | Clever | Rust sys | Rust mimalloc | Clever / Rust | vs sys |
|---|---|---|---|---|---|---|
| mapInsert | 10^3 | 0.082 | 0.069 | 0.055 | 1.49 | 1.19 |
| mapInsert | 10^4 | 1.231 | 0.904 | 0.748 | 1.65 | 1.36 |
| mapInsert | 10^5 | 18.19 | 12.68 | 10.65 | 1.71 | 1.43 |
| mapInsert | 10^6 | 362.7 | 228.0 | 193.3 | 1.88 | 1.59 |
| mapLookup | 10^3 | 0.142 | 0.133 | 0.102 | 1.39 | 1.07 |
| mapLookup | 10^4 | 2.082 | 1.699 | 1.446 | 1.44 | 1.23 |
| mapLookup | 10^5 | 31.83 | 23.60 | 20.52 | 1.55 | 1.35 |
| mapLookup | 10^6 | 671.8 | 439.3 | 377.3 | 1.78 | 1.53 |

The earlier version of this table compared against the system allocator only. At 10^3–10^6
it gave `mapInsert` 1.10 / 1.34 / 1.52 / 1.91× and `mapLookup` 1.03 (called a tie) / 1.14 /
1.91 / 2.30×. In the same run, the compiler of `main` (before this branch) gave `mapInsert`
1.25 / 1.79 / 2.07 / 2.65× and `mapLookup` 1.13 / 1.52 / 2.10 / 2.67×. With mimalloc, Rust is
15–30% faster than with the system allocator, and **no byte-string row is a tie**:
`Map<String, Buf<U64>>` is 1.4–1.9× Rust's fastest build. (A first run of the four-build
table, at load 17–100, is not used.)

## Open gaps

- **String keys.** `Map<String, Buf<U64>>` is 1.5–1.9× (`mapInsert`) and 1.4–1.8×
  (`mapLookup`) `BTreeMap<String, Vec<u64>>` with mimalloc, the gap growing with n. The prefix word removed
  the byte loop; what is left is the binary search over blobs (each step a dependent load of
  the slot, then of the blob), the search key built and compared as a `Bytes`, and the wide
  map's `update`, which takes the record apart and rebuilds it around the call. Next steps:
  keep the prefix word in the key slot next to the blob offset (16-byte slots; the scan then
  touches a blob only on a prefix tie, and the padded linear scan of scalar keys applies to
  it), and an in-place `update` of a wide map's value.
- **Iteration of small maps** is 1.14× at 10^3 (the cursor loop of Elab reloads the map's
  header from its slot, then the leaf's count, and checks both slot reads, every entry); at
  10^4 it is 0.92× and at 10^5 and more 0.6–0.8×. The fix is in Elab's desugaring (keep the
  buffer and the leaf in locals across the loop), not in MapGen.
- **Thread count.** Every number here is one thread; the map has no parallel operation.
- **Proofs:** the B+tree is not proven to refine `Clever.Model.Map`; `Clever.Model.MapTree`
  proves the scan, the pad edits, the rebuild's fill and the prefix-word comparison of
  byte-string keys over a list model (59 theorems in the audit), and the generated code is
  tested to follow them.
