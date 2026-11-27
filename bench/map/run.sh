#!/usr/bin/env bash
# Map benchmark (SPEC-v3 §17.1.1): bench/map/map.clvr compiled by `clever c` (the B+tree)
# against the same work on Rust's BTreeMap (bench/map/rust) in its fastest configuration:
# `--release` with fat LTO, one codegen unit, `-C target-cpu=native`, built twice, with the
# system allocator and with mimalloc; the ratio is against the faster of the two. Optionally,
# the same file compiled by OLD_CLEVER (any older compiler) for an A/B of the generated code.
# Each cell: best of REPS runs, the programs alternating (the order flips every cell).
# `insert`/`lookup`/`remove`/`iterate` repeat the same keys every run; `finsert`/`flookup`/
# `fremove` use fresh keys every run (no branch predictor learns the key sequence). Single
# thread. Run on a quiet host with the bench lock held; the load is printed.
#
#   bench/map/run.sh [REPS] [OLD_CLEVER]      (needs lake build, clang, cargo)
set -euo pipefail
cd "$(dirname "$0")/../.."
REPS=${1:-5}
OLD=${2:-}
CC=${CC:-clang}
OUT=out/mapbench
mkdir -p "$OUT"
.lake/build/bin/clever c bench/map/map.clvr -o "$OUT/map.c"
$CC -std=c11 -O3 -w "$OUT/map.c" bench/map/driver.c -o "$OUT/tree"
if [[ -n $OLD ]]; then
  "$OLD" c bench/map/map.clvr -o "$OUT/map_old.c"
  $CC -std=c11 -O3 -w "$OUT/map_old.c" bench/map/driver.c -o "$OUT/old"
fi
(cd bench/map/rust && cargo build --release --offline -q &&
  cargo build --release --offline -q --features mi --target-dir target/mi)
RUST=bench/map/rust/target/release/map_btree
RUSTMI=bench/map/rust/target/mi/release/map_btree
echo "load: $(sysctl -n vm.loadavg)"
printf '%-8s %8s | %10s %10s %10s %10s | %9s %9s\n' op n tree rust rust-mi old tree/rust old/tree
flip=0
for op in insert lookup remove iterate finsert flookup fremove; do
  for n in 1000 10000 100000 1000000; do
    progs=("$OUT/tree" "$RUST" "$RUSTMI")
    [[ -n $OLD ]] && progs+=("$OUT/old")
    if (( flip )); then progs=($(printf '%s\n' "${progs[@]}" | tail -r)); fi
    flip=$((1 - flip))
    t= r= ri= o="- - - -"
    for p in "${progs[@]}"; do
      x=$("$p" "$op" "$n" "$REPS")
      case $p in
        "$OUT/tree") t=$x ;; "$RUST") r=$x ;; "$RUSTMI") ri=$x ;; *) o=$x ;;
      esac
    done
    a=$(echo "$t" | cut -d' ' -f3)
    for x in "$r" "$ri" ${OLD:+"$o"}; do
      [[ $(echo "$x" | cut -d' ' -f3) == "$a" ]] || { echo "results differ: $t / $x"; exit 1; }
    done
    awk -v op="$op" -v n="$n" -v t="$(echo "$t" | cut -d' ' -f4)" -v r="$(echo "$r" | cut -d' ' -f4)" \
        -v ri="$(echo "$ri" | cut -d' ' -f4)" -v o="$(echo "$o" | cut -d' ' -f4)" 'BEGIN {
      best = (ri < r) ? ri : r
      os = (o == "-") ? "-" : sprintf("%.3fms", o * 1e3)
      q = (o == "-") ? "-" : sprintf("%.2fx", o / t)
      printf "%-8s %8d | %8.3fms %8.3fms %8.3fms %10s | %8.2fx %9s\n", op, n, t * 1e3, r * 1e3, ri * 1e3, os, t / best, q }'
  done
done
echo "tree/rust: Clever's time over the faster Rust build's (below 1: Clever is faster); old/tree: OLD_CLEVER's over the new one's"
echo "load: $(sysctl -n vm.loadavg)"
