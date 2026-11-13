#!/usr/bin/env bash
# Map benchmark (SPEC-v3 §17.1): bench/map/map.clv compiled by `clever c` (the B+tree), the
# same file compiled by OLD_CLEVER (a compiler from before the B+tree: Map v3.0's sorted
# array, O(n) insertion and removal), and the same work on Rust's BTreeMap (bench/map/rust).
# Each cell: best of REPS runs. Run on a quiet host: take the bench lock first.
#
#   bench/map/run.sh [REPS] [OLD_CLEVER]      (needs lake build, clang, cargo)
set -euo pipefail
cd "$(dirname "$0")/../.."
REPS=${1:-5}
OLD=${2:-}
CC=${CC:-clang}
OUT=out/mapbench
mkdir -p "$OUT"
.lake/build/bin/clever c bench/map/map.clv -o "$OUT/map.c"
$CC -std=c11 -O3 -w "$OUT/map.c" bench/map/driver.c -o "$OUT/tree"
if [[ -n $OLD ]]; then
  "$OLD" c bench/map/map.clv -o "$OUT/map_old.c"
  $CC -std=c11 -O3 -w "$OUT/map_old.c" bench/map/driver.c -o "$OUT/sorted"
fi
(cd bench/map/rust && cargo build --release --offline -q)
RUST=bench/map/rust/target/release/map_btree
printf '%-8s %8s | %12s %12s %12s | %9s %9s\n' op n tree sorted rust tree/rust sorted/tree
for op in insert lookup remove iterate; do
  for n in 1000 10000 100000 1000000; do
    t=$("$OUT/tree" "$op" "$n" "$REPS")
    rs=$("$RUST" "$op" "$n" "$REPS")
    s="- - - -"
    if [[ -n $OLD && $n -le 100000 ]]; then
      s=$("$OUT/sorted" "$op" "$n" 1)
    fi
    a=$(echo "$t" | cut -d' ' -f3); b=$(echo "$rs" | cut -d' ' -f3); c=$(echo "$s" | cut -d' ' -f3)
    [[ $a == "$b" && ( $c == - || $c == "$a" ) ]] || { echo "results differ: $t / $rs / $s"; exit 1; }
    awk -v op="$op" -v n="$n" -v t="$(echo "$t" | cut -d' ' -f4)" -v r="$(echo "$rs" | cut -d' ' -f4)" \
        -v s="$(echo "$s" | cut -d' ' -f4)" 'BEGIN {
      ss = (s == "-") ? "-" : sprintf("%.3fms", s * 1e3)
      q = (s == "-") ? "-" : sprintf("%.1fx", s / t)
      printf "%-8s %8d | %10.3fms %12s %10.3fms | %8.2fx %9s\n", op, n, t * 1e3, ss, r * 1e3, t / r, q }'
  done
done
echo "tree/rust above 1: the Clever map is slower; sorted/tree: the old map's time over the new one's"
