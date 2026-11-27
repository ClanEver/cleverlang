#!/usr/bin/env bash
# Suspend-task benchmarks (SPEC-v3 §10.9 C5): bench/tasks/tasks.clvr compiled by `clever c`
# on the multi-core task executor of runtime/clever_rt.c, against the same programs on
# tokio (bench/tasks/rust). Each row: best of REPS runs, on 1 thread and on all cores
# (CLEVER_THREADS / TOKIO_WORKERS); results must be equal. Also the seeded single-thread
# scheduler (-DCLEVER_SIM). Run on a quiet host: take the bench lock first.
#
#   bench/tasks/run.sh [REPS]            (needs lake build, clang, cargo)
set -euo pipefail
cd "$(dirname "$0")/../.."
REPS=${1:-5}
CC=${CC:-clang}
OUT=out/tasks
mkdir -p "$OUT"
ALL=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
.lake/build/bin/clever c bench/tasks/tasks.clvr -o "$OUT/tasks.c"
$CC -std=c11 -O3 -w "$OUT/tasks.c" bench/tasks/driver.c runtime/clever_rt.c -o "$OUT/clever" -lpthread
$CC -std=c11 -O3 -w -DCLEVER_SIM "$OUT/tasks.c" bench/tasks/driver.c runtime/clever_rt.c -o "$OUT/clever_sim" -lpthread
(cd bench/tasks/rust && cargo build --release --offline -q)
RUST=bench/tasks/rust/target/release/tasks_tokio

# program a b c
rows=(
  "crawl 20000 16 2000"     # 16 crawler tasks, one actor, two channels; ~2 us of work a page
  "crawl 20000 16 200"      # the same with ~0.2 us a page: scheduling dominates
  "pipeline 20000 2000 0"   # four stages joined by channels
  "fanout 2000 20000 0"     # 2,000 independent tasks of ~20 us
  "fanout 20000 200 0"      # 20,000 tiny tasks
)
printf '%-8s %-6s %-5s %-5s | %10s %10s %10s %7s | %10s %10s %7s | %8s\n' prog a b c \
  sim clever_1 clever_N speedup tokio_1 tokio_N speedup "N: C/T"
for r in "${rows[@]}"; do
  read -r p a b c <<<"$r"
  s1=$("$OUT/clever_sim" "$p" "$a" "$b" "$c" "$REPS")
  c1=$(CLEVER_THREADS=1 "$OUT/clever" "$p" "$a" "$b" "$c" "$REPS")
  cn=$(CLEVER_THREADS=$ALL "$OUT/clever" "$p" "$a" "$b" "$c" "$REPS")
  r1=$(TOKIO_WORKERS=1 "$RUST" "$p" "$a" "$b" "$c" "$REPS")
  rn=$(TOKIO_WORKERS=$ALL "$RUST" "$p" "$a" "$b" "$c" "$REPS")
  vals=$(for x in "$s1" "$c1" "$cn" "$r1" "$rn"; do echo "$x" | cut -d' ' -f5; done | sort -u | wc -l)
  [[ $vals -eq 1 ]] || { echo "results differ: $s1 / $c1 / $cn / $r1 / $rn"; exit 1; }
  ts=$(echo "$s1" | cut -d' ' -f6)
  t1=$(echo "$c1" | cut -d' ' -f6); tn=$(echo "$cn" | cut -d' ' -f6)
  u1=$(echo "$r1" | cut -d' ' -f6); un=$(echo "$rn" | cut -d' ' -f6)
  awk -v p="$p" -v a="$a" -v b="$b" -v c="$c" -v ts="$ts" -v t1="$t1" -v tn="$tn" -v u1="$u1" -v un="$un" 'BEGIN {
    printf "%-8s %-6s %-5s %-5s | %9.2fms %9.2fms %9.2fms %6.1fx | %9.2fms %9.2fms %6.1fx | %7.2fx\n",
      p, a, b, c, ts*1e3, t1*1e3, tn*1e3, t1/tn, u1*1e3, un*1e3, u1/un, tn/un }'
done
echo "threads: $ALL; last column: Clever all-core time / tokio all-core time (above 1: Clever slower)"
