#!/bin/sh
# GPU vs CPU benchmark on the macOS host (SPEC-v3 §5): Poseidon2 batches.
#   bench/gpu/kernels/run.sh [STATES] [ROUNDS] [SAMPLES]
# Expects out/bench_gpu/{canon,lazy}.c, the `clever metal` output of
# tests/cases/gpu_poseidon2.clvr and bench/gpu/kernels/p2lazy.clvr, generated in the VM. Each
# program runs in its own process per thread count (CLEVER_THREADS=1 and all cores); in
# every process the GPU and CPU variants alternate on the same input and must agree.
set -eu
cd "$(dirname "$0")"; while [ ! -f lakefile.toml ]; do cd ..; done
OUT=out/bench_gpu
RT="runtime/clever_metal.m runtime/clever_rt.c"
FW="-framework Metal -framework Foundation"
for v in canon lazy; do
  clang -std=c11 -O3 -mcpu=native -w -c "$OUT/$v.c" -o "$OUT/$v.o"
  clang -O3 -mcpu=native -fobjc-arc -Iruntime bench/gpu/kernels/driver.c "$OUT/$v.o" $RT $FW -o "$OUT/bench_$v"
done
NC=$(sysctl -n hw.ncpu)
uptime
for t in 1 "$NC"; do
  for v in canon lazy; do
    echo "== $v, CLEVER_THREADS=$t"
    CLEVER_THREADS=$t "$OUT/bench_$v" "${1:-65536}" "${2:-4}" "${3:-9}"
  done
done
uptime
