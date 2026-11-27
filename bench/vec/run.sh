#!/usr/bin/env bash
# Container and collections benchmark (SPEC-v3 §2.13, §17.4): bench/vec/vec.clvr compiled by
# `clever c` + clang -O3 -mcpu=native against the same work on Rust's Vec, slice::sort
# (driftsort), sort_unstable (ipnsort), binary search, VecDeque, BinaryHeap and BTreeMap, and
# for sortByKey the radix crates radsort 0.1.1 and voracious_radix_sort 1.2.1 (RADIX=radsort|
# voracious|std picks one; the default is the fastest per row: voracious for U64, radsort for
# records). bench/vec/rust builds with cargo --release, fat LTO, codegen-units=1,
# panic=abort and target-cpu=native: Rust's fastest deployed configuration, once with the
# system allocator and once with mimalloc (`--features mi`); the ratios are against the
# faster of the two. One thread on both sides. Each cell: best of REPS runs; the order of
# the programs (Clever, the two Rust builds back to back, BASE if given) alternates
# (rotates) per cell. Run on a quiet host holding the bench lock.
#
#   bench/vec/run.sh [REPS]      (needs lake build, clang, cargo)
#   OPS="recSort u64Sort" NS="100000 1000000" bench/vec/run.sh 7
#   BASE=path/to/old/vec bench/vec/run.sh 7   (a "before" build of the same driver: three
#     programs, their order rotating per cell, and a base/rust column; "-" where BASE lacks
#     the op or gives another result)
set -euo pipefail
cd "$(dirname "$0")/../.."
REPS=${1:-5}
CC=${CC:-clang}
CFLAGS=${CFLAGS:--O3 -mcpu=native}
OPS=${OPS:-recPush recIter recSort recSortU recSortKey strPush strSort strSortU u64Push bytePush capPush mixPush u64Sort u64SortU u64SortKey dupSort binSearch extend retain dedup insRem deque heap mapInsert mapLookup}
NS=${NS:-10000 100000 1000000}
OUT=out/vecbench
mkdir -p "$OUT"
.lake/build/bin/clever c bench/vec/vec.clvr -o "$OUT/vec.c"
$CC -std=c11 $CFLAGS -w "$OUT/vec.c" bench/vec/driver.c -o "$OUT/vec"
(cd bench/vec/rust && cargo build --release --offline -q &&
  cargo build --release --offline -q --features mi --target-dir target/mi)
RUST=bench/vec/rust/target/release/vec_bench
RUSTMI=bench/vec/rust/target/mi/release/vec_bench
echo "load: $(uptime | sed 's/.*load averages*: //')"
# both drivers also report the fewest cycles of a run (proc_pid_rusage ri_cycles, the
# process's own cycles), which a loaded host disturbs far less than wall time
BASE=${BASE:-}
rot=2; [[ -n $BASE ]] && rot=3
printf '%-10s %8s | %12s %12s %12s | %9s | %9s' op n clever rust rust-mi clever/rust cyc-ratio
[[ -n $BASE ]] && printf ' | %9s %9s' base/rust base-cyc
echo
k=0
for op in $OPS; do
  for n in $NS; do
    bs=""
    runc() { t=$("$OUT/vec" "$op" "$n" "$REPS"); }
    runr() { rs=$("$RUST" "$op" "$n" "$REPS"); rm=$("$RUSTMI" "$op" "$n" "$REPS"); }
    runb() { [[ -z $BASE ]] || bs=$("$BASE" "$op" "$n" "$REPS" 2>/dev/null) || bs=""; }
    # two programs: alternate; with BASE: rotate the three
    case $((k % rot)) in
      0) runc; runr; runb ;;
      1) runr; runb; runc ;;
      *) runb; runc; runr ;;
    esac
    k=$((k + 1))
    a=$(echo "$t" | cut -d' ' -f3); b=$(echo "$rs" | cut -d' ' -f3); c=$(echo "$rm" | cut -d' ' -f3)
    [[ $a == "$b" && $a == "$c" ]] || { echo "results differ: $t / $rs / $rm"; exit 1; }
    [[ -n $bs && $(echo "$bs" | cut -d' ' -f3) == "$b" ]] || bs=""
    awk -v op="$op" -v n="$n" -v t="$(echo "$t" | cut -d' ' -f4)" -v r="$(echo "$rs" | cut -d' ' -f4)" \
        -v q="$(echo "$rm" | cut -d' ' -f4)" -v ct="$(echo "$t" | cut -d' ' -f5)" \
        -v cr="$(echo "$rs" | cut -d' ' -f5)" -v cq="$(echo "$rm" | cut -d' ' -f5)" \
        -v hb="${BASE:+1}" -v bt="$(echo "$bs" | cut -d' ' -f4)" -v bc="$(echo "$bs" | cut -d' ' -f5)" 'BEGIN {
      b = r < q ? r : q; cb = cr < cq ? cr : cq
      printf "%-10s %8d | %10.3fms %10.3fms %10.3fms | %8.2fx | %8.2fx", op, n, t * 1e3, r * 1e3, q * 1e3, t / b, ct / cb
      if (hb != "") { if (bt != "") printf " | %8.2fx %8.2fx", bt / b, bc / cb; else printf " | %9s %9s", "-", "-" }
      printf "\n" }'
  done
done
echo "load: $(uptime | sed 's/.*load averages*: //')"
echo "clever/rust above 1: the Clever code is slower (1 thread each; under 5% apart is a tie);"
echo "cyc-ratio: the fewest cycles of one run, Clever over the faster Rust build"
