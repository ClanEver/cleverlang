#!/bin/sh
# GPU vs CPU benchmark on the macOS host (SPEC-v3 §5): MSM bucket sums and Fq products.
#   bench/gpu/kernels/run_msm.sh [N] [WINDOWS] [BUCKETS] [FQELEMS] [FQROUNDS] [SAMPLES]
# Expects out/bench_gpu/msm.c, the `clever metal` output of tests/cases/gpu_msm.clvr,
# generated in the VM. One process per thread count (1 and all cores).
set -eu
cd "$(dirname "$0")"; while [ ! -f lakefile.toml ]; do cd ..; done
OUT=out/bench_gpu
N=${1:-65536}
[ -f "$OUT/points_$N.bin" ] || python3 bench/gpu/kernels/points.py "$N" "$OUT/points_$N.bin"
clang -std=c11 -O3 -mcpu=native -w -c "$OUT/msm.c" -o "$OUT/msm.o"
clang -O3 -mcpu=native -fobjc-arc -Iruntime bench/gpu/kernels/driver_msm.c "$OUT/msm.o" \
  runtime/clever_metal.m runtime/clever_rt.c -framework Metal -framework Foundation -o "$OUT/bench_msm"
NC=$(sysctl -n hw.ncpu)
uptime
for t in 1 "$NC"; do
  CLEVER_THREADS=$t "$OUT/bench_msm" "$OUT/points_$N.bin" "$N" "${2:-32}" "${3:-256}" \
    "${4:-262144}" "${5:-64}" "${6:-7}"
done
uptime
