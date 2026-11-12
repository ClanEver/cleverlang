#!/usr/bin/env bash
# Float-heavy GPU benchmark (SPEC-v3 §5.7): bench/gpu/nbody.clv's all-pairs accelerations
# on the Metal device, against the same program compiled by `clever c` on one CPU core.
# The GPU's checksum must equal the CPU's: exact F32 is bit-identical on every target.
#
#   bench/gpu/run.sh [N] [REPS]      # default 16384 bodies, best of 5
#
# Take the host benchmark lock first (../.hostbench.lock) when other work shares the host.
set -euo pipefail
cd "$(dirname "$0")/../.."
N=${1:-16384}
REPS=${2:-5}
OUT=out/bench-gpu
mkdir -p "$OUT"
CLEVER=.lake/build/bin/clever
FW=(-framework Metal -framework Foundation)
clang -O2 -fobjc-arc -c runtime/clever_metal.m -o "$OUT/clever_metal.o"
"$CLEVER" metal bench/gpu/nbody.clv -o "$OUT/nbody_gpu.c"
clang -O2 -w "$OUT/nbody_gpu.c" bench/gpu/nbody.c "$OUT/clever_metal.o" "${FW[@]}" -o "$OUT/nbody_gpu"
"$CLEVER" c bench/gpu/nbody.clv -o "$OUT/nbody_cpu.c"
clang -O3 -mcpu=native -w "$OUT/nbody_cpu.c" bench/gpu/nbody.c -o "$OUT/nbody_cpu"
echo "load: $(uptime | sed 's/.*load averages*: //')"
g=$("$OUT/nbody_gpu" "$N" "$REPS"); echo "gpu, exact F32:  $g"
c=$("$OUT/nbody_cpu" "$N" 1); echo "cpu, 1 core:     $c"
[[ "${g##*checksum }" == "${c##*checksum }" ]] || { echo "FAIL: GPU and CPU checksums differ"; exit 1; }
