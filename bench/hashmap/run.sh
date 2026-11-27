#!/usr/bin/env bash
# HashMap benchmark (SPEC-v3 §17.11): bench/hashmap/hashmap.clvr compiled by `clever c`
# (HashMap with FoldHasher and with SipHash-1-3, and the B+tree Map) against the same work in
# Rust (bench/hashmap/rust, cargo --release with fat LTO and one codegen unit):
# std::collections::HashMap (hashbrown inside) with its default SipHash-1-3, foldhash, ahash
# and FxHash, and the hashbrown crate itself (0.16, newer than std's copy) with foldhash and
# FxHash. Each cell: best of REPS runs in one process, and of two passes in opposite orders
# for the fast Rust hashers and the Clever FoldHasher. The `best` column is the fastest of
# the five fast-hasher Rust configurations for that row. Run on a quiet host holding the
# bench lock (mkdir ../cleverlang-wt/.hostbench.lock).
#
#   bench/hashmap/run.sh [REPS]      (needs lake build, clang, cargo)
set -euo pipefail
cd "$(dirname "$0")/../.."
REPS=${1:-5}
CC=${CC:-/usr/bin/clang}
OUT=out/hmbench
mkdir -p "$OUT"
.lake/build/bin/clever c bench/hashmap/hashmap.clvr -o "$OUT/hm.c"
$CC -std=c11 -O3 -w "$OUT/hm.c" bench/hashmap/driver.c -o "$OUT/hm"
(cd bench/hashmap/rust && cargo build --release --offline -q)
RUST=bench/hashmap/rust/target/release/hashmap_bench
t() { echo "$1" | cut -d' ' -f4; }
r() { echo "$1" | cut -d' ' -f3; }
printf '%-8s %8s | %9s %9s %9s | %9s %9s %9s %9s %9s %9s | %6s %6s %6s\n' op n fold sip Map \
  rust-sip foldhash ahash fx hb-fold hb-fx fold/best sip/rs Map/fold
for op in ${OPS:-insert lookup remove iterate bytes reserved}; do
  for n in ${NS:-1000 10000 100000 1000000}; do
    a=$("$OUT/hm" "$op" "$n" "$REPS" 0); b=$("$OUT/hm" "$op" "$n" "$REPS" 1); c=$("$OUT/hm" "$op" "$n" "$REPS" 2)
    d=$("$RUST" "$op" "$n" "$REPS" sip); e=$("$RUST" "$op" "$n" "$REPS" fold); f=$("$RUST" "$op" "$n" "$REPS" ahash)
    g=$("$RUST" "$op" "$n" "$REPS" fx); h=$("$RUST" "$op" "$n" "$REPS" hb); i=$("$RUST" "$op" "$n" "$REPS" hbfx)
    # a second pass in the other order, keeping the best of both
    i2=$("$RUST" "$op" "$n" "$REPS" hbfx); h2=$("$RUST" "$op" "$n" "$REPS" hb)
    g2=$("$RUST" "$op" "$n" "$REPS" fx); e2=$("$RUST" "$op" "$n" "$REPS" fold); a2=$("$OUT/hm" "$op" "$n" "$REPS" 0)
    for x in "$b" "$c" "$d" "$e" "$f" "$g" "$h" "$i"; do
      [[ $(r "$x") == $(r "$a") ]] || { echo "results differ: $a / $x"; exit 1; }
    done
    awk -v op="$op" -v n="$n" -v a="$(t "$a")" -v a2="$(t "$a2")" -v b="$(t "$b")" -v c="$(t "$c")" \
        -v d="$(t "$d")" -v e="$(t "$e")" -v e2="$(t "$e2")" -v f="$(t "$f")" -v g="$(t "$g")" \
        -v g2="$(t "$g2")" -v h="$(t "$h")" -v h2="$(t "$h2")" -v i="$(t "$i")" -v i2="$(t "$i2")" 'BEGIN {
      if (a2 < a) a = a2; if (e2 < e) e = e2; if (g2 < g) g = g2; if (h2 < h) h = h2; if (i2 < i) i = i2
      best = e; if (f < best) best = f; if (g < best) best = g; if (h < best) best = h; if (i < best) best = i
      printf "%-8s %8d | %7.3fms %7.3fms %7.3fms | %7.3fms %7.3fms %7.3fms %7.3fms %7.3fms %7.3fms | %6.2f %6.2f %6.2f\n",
        op, n, a*1e3, b*1e3, c*1e3, d*1e3, e*1e3, f*1e3, g*1e3, h*1e3, i*1e3, a/best, b/d, c/a }'
  done
done
echo "fold/best: Clever FoldHasher over the fastest Rust fast-hasher configuration of the row;"
echo "sip/rs: both SipHash-1-3 (std's default); Map/fold: the B+tree over the HashMap; 1 thread"
