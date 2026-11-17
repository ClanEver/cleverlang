#!/usr/bin/env bash
# Container benchmark (SPEC-v3 §2.13): bench/vec/vec.clv compiled by `clever c` against the
# same work on Rust's Vec, String and BTreeMap (bench/vec/rust, `cargo --release`), built with
# the system allocator and with mimalloc (`--features mi`); the ratio is against the faster of
# the two. Each cell: best of REPS runs. Run on a quiet host: take the bench lock first.
#
#   bench/vec/run.sh [REPS]      (needs lake build, clang, cargo)
set -euo pipefail
cd "$(dirname "$0")/../.."
REPS=${1:-5}
CC=${CC:-clang}
OUT=out/vecbench
mkdir -p "$OUT"
.lake/build/bin/clever c bench/vec/vec.clv -o "$OUT/vec.c"
$CC -std=c11 -O3 -w "$OUT/vec.c" bench/vec/driver.c -o "$OUT/vec"
(cd bench/vec/rust && cargo build --release --offline -q &&
  cargo build --release --offline -q --features mi --target-dir target/mi)
RUST=bench/vec/rust/target/release/vec_bench
RUSTMI=bench/vec/rust/target/mi/release/vec_bench
echo "load: $(sysctl -n vm.loadavg)"
printf '%-10s %8s | %12s %12s %12s | %9s\n' op n clever rust rust-mi clever/rust
for op in ${OPS:-recPush recIter recSort strPush strSort mapInsert mapLookup u64Push bytePush capPush}; do
  for n in 10000 100000 1000000; do
    t=$("$OUT/vec" "$op" "$n" "$REPS")
    rs=$("$RUST" "$op" "$n" "$REPS")
    rm=$("$RUSTMI" "$op" "$n" "$REPS")
    a=$(echo "$t" | cut -d' ' -f3); b=$(echo "$rs" | cut -d' ' -f3); c=$(echo "$rm" | cut -d' ' -f3)
    [[ $a == "$b" && $a == "$c" ]] || { echo "results differ: $t / $rs / $rm"; exit 1; }
    awk -v op="$op" -v n="$n" -v t="$(echo "$t" | cut -d' ' -f4)" -v r="$(echo "$rs" | cut -d' ' -f4)" \
      -v q="$(echo "$rm" | cut -d' ' -f4)" 'BEGIN { b = r < q ? r : q
      printf "%-10s %8d | %10.3fms %10.3fms %10.3fms | %8.2fx\n", op, n, t * 1e3, r * 1e3, q * 1e3, t / b }'
  done
done
echo "clever/rust above 1: the Clever code is slower"
