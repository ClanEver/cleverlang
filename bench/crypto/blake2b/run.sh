#!/bin/sh
# BLAKE2b benchmark on the macOS host (SPEC-v3 §2: the end-to-end test of growable Bytes).
#   bench/crypto/blake2b/run.sh [ROUNDS]
# Expects the generated C in out/bench_blake2b/blake2b.c (`clever c lib/crypto/blake2b.clvr`,
# produced in the VM). Builds the Rust baselines with CARGO_TARGET_DIR inside the worktree,
# links one driver, runs it single-threaded.
set -eu
cd "$(dirname "$0")"
OUT=../../out/bench_blake2b
mkdir -p "$OUT"
RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR="$OUT/target" cargo build --release --offline -q
clang -std=c11 -O3 -mcpu=native -c "$OUT/blake2b.c" -o "$OUT/blake2b.o"
clang -std=c11 -O3 -mcpu=native driver.c "$OUT/blake2b.o" "$OUT/target/release/libbench_blake2b.a" -o "$OUT/bench"
uptime
"$OUT/bench" "${1:-15}"
