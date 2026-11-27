#!/bin/sh
# Reductions at scale on the macOS host (SPEC-v3 §5.4): correctness at 2^24 elements against
# C models of the fixed tree, and max over U64 on the GPU vs the CPU `par reduce`.
#   bench/gpu/kernels/run_reduce.sh [N] [SAMPLES]
# Expects out/bench_gpu/reduce.c (`clever metal tests/cases/gpu_reduce.clvr`, made in the VM).
set -eu
cd "$(dirname "$0")"; while [ ! -f lakefile.toml ]; do cd ..; done
OUT=out/bench_gpu
clang -std=c11 -O3 -mcpu=native -w -c "$OUT/reduce.c" -o "$OUT/reduce.o"
clang -O3 -mcpu=native -fobjc-arc -Iruntime bench/gpu/kernels/driver_reduce.c "$OUT/reduce.o" \
  runtime/clever_metal.m runtime/clever_rt.c -framework Metal -framework Foundation -o "$OUT/bench_reduce"
uptime
for t in 1 "$(sysctl -n hw.ncpu)"; do CLEVER_THREADS=$t "$OUT/bench_reduce" "${1:-16777216}" "${2:-9}"; done
uptime
