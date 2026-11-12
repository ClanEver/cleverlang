#!/usr/bin/env bash
# Fork-join benchmarks (SPEC-v3 §10.9): bench/forkjoin/forkjoin.clv compiled by `clever c`
# on the work-stealing runtime, against the same programs in Rust with rayon
# (bench/forkjoin/rust). Each row: best of REPS runs, on 1 thread and on all cores
# (CLEVER_THREADS / RAYON_NUM_THREADS). Run on a quiet host: take the bench lock first.
#
#   bench/forkjoin/run.sh [REPS]            (needs lake build, clang, cargo)
set -euo pipefail
cd "$(dirname "$0")/../.."
REPS=${1:-5}
CC=${CC:-clang}
OUT=out/forkjoin
mkdir -p "$OUT"
ALL=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
.lake/build/bin/clever c bench/forkjoin/forkjoin.clv -o "$OUT/forkjoin.c"
$CC -std=c11 -O3 -w "$OUT/forkjoin.c" bench/forkjoin/driver.c runtime/clever_rt.c -o "$OUT/clever" -lpthread
(cd bench/forkjoin/rust && cargo build --release --offline -q)
RUST=bench/forkjoin/rust/target/release/forkjoin_rayon
if command -v bend >/dev/null; then echo "bend is installed: not driven by this script yet"; fi

# program size clever-cut rayon-program rayon-cut
rows=(
  "fib 30 0 fib 0"       # a fork per call: the overhead of a fork
  "fib 35 0 fib 0"
  "fib 35 22 fib 22"     # sequential below n = 22
  "sort 1000000 8192 sort 8192"
  "sort 10000000 16384 sort 16384"
  "sort 10000000 16384 sortstd 0"
  "tree 22 10 tree 10"
  "tree 24 10 tree 10"
  "tree 24 10 boxtree 10"
  "enumtree 22 10 boxtree 10"  # a recursive enum on both sides (D4)
  "enumtree 24 10 boxtree 10"
  "queens 12 3 queens 3"
  "queens 13 3 queens 3"
  "queens 14 3 queens 3"
)
printf '%-8s %-9s %-6s %-9s | %10s %10s %7s | %10s %10s %7s | %8s\n' prog size cut rust \
  clever_1 clever_N speedup rayon_1 rayon_N speedup "N: C/R"
for r in "${rows[@]}"; do
  read -r p n c rp rc <<<"$r"
  c1=$(CLEVER_THREADS=1 "$OUT/clever" "$p" "$n" "$c" "$REPS")
  cn=$(CLEVER_THREADS=$ALL "$OUT/clever" "$p" "$n" "$c" "$REPS")
  r1=$(RAYON_NUM_THREADS=1 "$RUST" "$rp" "$n" "$rc" "$REPS")
  rn=$(RAYON_NUM_THREADS=$ALL "$RUST" "$rp" "$n" "$rc" "$REPS")
  v1=$(echo "$c1" | cut -d' ' -f4); vn=$(echo "$cn" | cut -d' ' -f4)
  w1=$(echo "$r1" | cut -d' ' -f4); wn=$(echo "$rn" | cut -d' ' -f4)
  [[ $v1 == "$vn" && $v1 == "$w1" && $v1 == "$wn" ]] || { echo "results differ: $c1 / $cn / $r1 / $rn"; exit 1; }
  t1=$(echo "$c1" | cut -d' ' -f5); tn=$(echo "$cn" | cut -d' ' -f5)
  u1=$(echo "$r1" | cut -d' ' -f5); un=$(echo "$rn" | cut -d' ' -f5)
  awk -v p="$p" -v n="$n" -v c="$c" -v rp="$rp" -v t1="$t1" -v tn="$tn" -v u1="$u1" -v un="$un" 'BEGIN {
    printf "%-8s %-9s %-6s %-9s | %9.2fms %9.2fms %6.1fx | %9.2fms %9.2fms %6.1fx | %7.2fx\n",
      p, n, c, rp, t1*1e3, tn*1e3, t1/tn, u1*1e3, un*1e3, u1/un, tn/un }'
done
echo "threads: $ALL; last column: Clever all-core time / rayon all-core time (above 1: Clever slower)"
