#!/usr/bin/env bash
# HashMap benchmark (SPEC-v3 §17.11): bench/hashmap/hashmap.clv compiled by `clever c`
# (HashMap with FoldHasher and with SipHash-1-3, and the B+tree Map) against the same work on
# Rust's std::collections::HashMap (hashbrown) with its default SipHash-1-3, foldhash and
# ahash (bench/hashmap/rust, cargo --release). Each cell: best of REPS runs. Run on a quiet
# host (load below 8) holding the bench lock (mkdir /private/tmp/clever-bench.lock).
#
#   bench/hashmap/run.sh [REPS]      (needs lake build, clang, cargo)
set -euo pipefail
cd "$(dirname "$0")/../.."
REPS=${1:-5}
CC=${CC:-/usr/bin/clang}
OUT=out/hmbench
mkdir -p "$OUT"
.lake/build/bin/clever c bench/hashmap/hashmap.clv -o "$OUT/hm.c"
$CC -std=c11 -O3 -w "$OUT/hm.c" bench/hashmap/driver.c -o "$OUT/hm"
(cd bench/hashmap/rust && cargo build --release --offline -q)
RUST=bench/hashmap/rust/target/release/hashmap_bench
t() { echo "$1" | cut -d' ' -f4; }
r() { echo "$1" | cut -d' ' -f3; }
printf '%-8s %8s | %10s %10s %10s | %10s %10s %10s | %6s %6s %6s %6s\n' op n fold sip Map \
  rust-sip rust-fold ahash fold/rf sip/rs Map/fold fold/ah
for op in insert lookup remove iterate bytes; do
  for n in 1000 10000 100000 1000000; do
    a=$("$OUT/hm" "$op" "$n" "$REPS" 0); b=$("$OUT/hm" "$op" "$n" "$REPS" 1); c=$("$OUT/hm" "$op" "$n" "$REPS" 2)
    d=$("$RUST" "$op" "$n" "$REPS" sip); e=$("$RUST" "$op" "$n" "$REPS" fold); f=$("$RUST" "$op" "$n" "$REPS" ahash)
    for x in "$b" "$c" "$d" "$e" "$f"; do
      [[ $(r "$x") == $(r "$a") ]] || { echo "results differ: $a / $x"; exit 1; }
    done
    awk -v op="$op" -v n="$n" -v a="$(t "$a")" -v b="$(t "$b")" -v c="$(t "$c")" -v d="$(t "$d")" \
        -v e="$(t "$e")" -v f="$(t "$f")" 'BEGIN {
      printf "%-8s %8d | %8.3fms %8.3fms %8.3fms | %8.3fms %8.3fms %8.3fms | %6.2f %6.2f %6.2f %6.2f\n",
        op, n, a*1e3, b*1e3, c*1e3, d*1e3, e*1e3, f*1e3, a/e, b/d, c/a, a/f }'
  done
done
echo "fold/rf: Clever FoldHasher over Rust foldhash; sip/rs: both SipHash-1-3; Map/fold: the B+tree over the HashMap"
