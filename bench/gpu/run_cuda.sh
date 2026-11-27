#!/usr/bin/env bash
# Clever CUDA GPU Benchmark Suite (N-body, Poseidon2 Goldilocks-12, Vesta MSM + Pasta Fq).
# Compares Clever CUDA vs hand-written CUDA C++ (nvcc -O3) vs Clever CPU (gcc -O3).
#
# Modes:
#   bench/gpu/run_cuda.sh                   # compile with `clever cuda` & run on local GPU
#   bench/gpu/run_cuda.sh --emit-bundle DIR # emit pre-compiled Clever C bundle (no GPU needed)
#   bench/gpu/run_cuda.sh --run-bundle DIR  # compile & benchmark bundle on a CUDA GPU host
set -euo pipefail
cd "$(dirname "$0")/../.."

MODE="local"
BUNDLE_DIR=""
if [[ "${1:-}" == "--emit-bundle" ]]; then
  MODE="emit"; BUNDLE_DIR="$2"
elif [[ "${1:-}" == "--run-bundle" ]]; then
  MODE="run"; BUNDLE_DIR="$2"
fi

if [[ "$MODE" == "emit" ]]; then
  CLEVER=${CLEVER:-.lake/build/bin/clever}
  mkdir -p "$BUNDLE_DIR/bench" "$BUNDLE_DIR/runtime"
  "$CLEVER" cuda bench/gpu/nbody.clvr -o "$BUNDLE_DIR/bench/nbody_cuda.c"
  "$CLEVER" c bench/gpu/nbody.clvr -o "$BUNDLE_DIR/bench/nbody_cpu.c"
  "$CLEVER" cuda bench/cuda/nbody_tiled.clvr -o "$BUNDLE_DIR/bench/nbody_tiled_cuda.c"
  "$CLEVER" cuda tests/cases/gpu_poseidon2.clvr -o "$BUNDLE_DIR/bench/p2_canon_cuda.c"
  "$CLEVER" cuda bench/cuda/p2lazy.clvr -o "$BUNDLE_DIR/bench/p2_lazy_cuda.c"
  "$CLEVER" cuda bench/cuda/p2gl64.clvr -o "$BUNDLE_DIR/bench/p2_gl64_cuda.c"
  "$CLEVER" cuda tests/cases/gpu_msm.clvr -o "$BUNDLE_DIR/bench/msm_cuda.c"
  "$CLEVER" cuda bench/gpu/nbody.clvr --cu -o "$BUNDLE_DIR/bench/nbody_clever.cu"
  "$CLEVER" cuda bench/cuda/nbody_tiled.clvr --cu -o "$BUNDLE_DIR/bench/nbody_tiled_clever.cu"
  "$CLEVER" cuda tests/cases/gpu_poseidon2.clvr --cu -o "$BUNDLE_DIR/bench/p2_canon_clever.cu"
  "$CLEVER" cuda bench/cuda/p2lazy.clvr --cu -o "$BUNDLE_DIR/bench/p2_lazy_clever.cu"
  "$CLEVER" cuda bench/cuda/p2gl64.clvr --cu -o "$BUNDLE_DIR/bench/p2_gl64_clever.cu"
  "$CLEVER" cuda tests/cases/gpu_msm.clvr --cu -o "$BUNDLE_DIR/bench/msm_clever.cu"
  cp bench/cuda/*.c bench/cuda/*.cu "$BUNDLE_DIR/bench/"
  cp bench/gpu/kernels/points.py "$BUNDLE_DIR/bench/"
  cp runtime/clever_cuda.h runtime/clever_cuda.c runtime/clever_rt.h runtime/clever_rt.c "$BUNDLE_DIR/runtime/"
  cp bench/gpu/run_cuda.sh "$BUNDLE_DIR/"
  echo "Emitted CUDA benchmark bundle to $BUNDLE_DIR"
  exit 0
fi

if [[ "$MODE" == "run" ]]; then
  ROOT_DIR="$BUNDLE_DIR"
  B="$BUNDLE_DIR/bench"
  RT="$BUNDLE_DIR/runtime"
  OUT="$BUNDLE_DIR/build_bench"
else
  CLEVER=${CLEVER:-.lake/build/bin/clever}
  OUT="out/bench-cuda"
  B="$OUT/src"
  RT="runtime"
  mkdir -p "$B"
  "$CLEVER" cuda bench/gpu/nbody.clvr -o "$B/nbody_cuda.c"
  "$CLEVER" c bench/gpu/nbody.clvr -o "$B/nbody_cpu.c"
  "$CLEVER" cuda bench/cuda/nbody_tiled.clvr -o "$B/nbody_tiled_cuda.c"
  "$CLEVER" cuda tests/cases/gpu_poseidon2.clvr -o "$B/p2_canon_cuda.c"
  "$CLEVER" cuda bench/cuda/p2lazy.clvr -o "$B/p2_lazy_cuda.c"
  "$CLEVER" cuda bench/cuda/p2gl64.clvr -o "$B/p2_gl64_cuda.c"
  "$CLEVER" cuda tests/cases/gpu_msm.clvr -o "$B/msm_cuda.c"
  cp bench/cuda/*.c bench/cuda/*.cu bench/gpu/kernels/points.py "$B/"
fi

mkdir -p "$OUT"
CC=${CC:-gcc}
CUDA_HOME=${CUDA_HOME:-/usr/local/cuda}
CU_INC="-I$CUDA_HOME/include -I$RT"
CU_LIB="-L$CUDA_HOME/lib64 -Wl,-rpath,$CUDA_HOME/lib64 -lcuda -lnvrtc -lm -lpthread"

echo "================================================================"
echo "GPU & Toolchain Info"
echo "================================================================"
nvidia-smi --query-gpu=name,memory.total,compute_cap,driver_version --format=csv,noheader || true
nvcc --version | tail -n 2 || true
lscpu | grep -E "Model name|CPU\(s\):" | head -n 3 || nproc

echo ""
echo "Compiling runtime and benchmarks..."
"$CC" -std=c11 -O3 -Wall -Wextra -Werror $CU_INC -c "$RT/clever_cuda.c" -o "$OUT/clever_cuda.o"
"$CC" -std=c11 -O3 -c "$RT/clever_rt.c" -o "$OUT/clever_rt.o"

# 1. N-body
"$CC" -std=c11 -O3 -DUSE_CUDA_RT -I"$RT" -w "$B/nbody_cuda.c" "$B/bench_nbody.c" "$OUT/clever_cuda.o" $CU_LIB -o "$OUT/nbody_clever_cuda"
"$CC" -std=c11 -O3 -DUSE_CUDA_RT -I"$RT" -w "$B/nbody_tiled_cuda.c" "$B/bench_nbody_tiled.c" "$OUT/clever_cuda.o" $CU_LIB -o "$OUT/nbody_tiled_clever_cuda"
"$CC" -std=c11 -O3 -march=native -w "$B/nbody_cpu.c" "$B/bench_nbody.c" -lm -o "$OUT/nbody_clever_cpu"
nvcc -O3 -arch=native "$B/ref_nbody.cu" -o "$OUT/nbody_hand_cuda"

# 2. Poseidon2 (canonical + lazy + gl64 + hand-written CUDA)
"$CC" -std=c11 -O3 -march=native -I"$RT" -w "$B/p2_canon_cuda.c" "$B/bench_poseidon2.c" "$OUT/clever_cuda.o" "$OUT/clever_rt.o" $CU_LIB -o "$OUT/p2_canon_clever"
"$CC" -std=c11 -O3 -march=native -I"$RT" -w "$B/p2_lazy_cuda.c" "$B/bench_poseidon2.c" "$OUT/clever_cuda.o" "$OUT/clever_rt.o" $CU_LIB -o "$OUT/p2_lazy_clever"
"$CC" -std=c11 -O3 -march=native -I"$RT" -w "$B/p2_gl64_cuda.c" "$B/bench_poseidon2.c" "$OUT/clever_cuda.o" "$OUT/clever_rt.o" $CU_LIB -o "$OUT/p2_gl64_clever"
nvcc -O3 -arch=native "$B/ref_poseidon2.cu" -o "$OUT/p2_hand_cuda"

# 3. Vesta MSM + Pasta Fq 256-bit Montgomery mul
"$CC" -std=c11 -O3 -march=native -I"$RT" -w "$B/msm_cuda.c" "$B/bench_msm.c" "$OUT/clever_cuda.o" "$OUT/clever_rt.o" $CU_LIB -o "$OUT/msm_clever"
nvcc -O3 -arch=native "$B/ref_fq.cu" -o "$OUT/fq_hand_cuda"

echo ""
echo "================================================================"
echo "1. N-body Gravitational Acceleration (all-pairs, 20 FLOP/pair)"
echo "================================================================"
for N in 16384 32768 65536; do
  echo "--- N = $N ---"
  echo -n "  clever_cuda exact      : " ; "$OUT/nbody_clever_cuda" "$N" 5
  echo -n "  hand_cuda   exact      : " ; "$OUT/nbody_hand_cuda"   "$N" 5
  echo -n "  clever_cuda tiled_exact: " ; "$OUT/nbody_tiled_clever_cuda" "$N" 5 tiled_exact
  echo -n "  clever_cuda fast       : " ; "$OUT/nbody_clever_cuda" "$N" 5 fast
  echo -n "  hand_cuda   fast       : " ; "$OUT/nbody_hand_cuda"   "$N" 5 fast
  echo -n "  clever_cuda fast_rsqrt : " ; "$OUT/nbody_tiled_clever_cuda" "$N" 5 rsqrt
  echo -n "  clever_cuda tiled_fast : " ; "$OUT/nbody_tiled_clever_cuda" "$N" 5 tiled_fast
  if [[ "$N" == "16384" ]]; then
    echo -n "  clever_cpu  1core      : " ; "$OUT/nbody_clever_cpu" "$N" 1
  fi
done

echo ""
echo "================================================================"
echo "2. Poseidon2 Goldilocks-12 Batch Hashing (262,144 states x 64 = 16.78M perms)"
echo "================================================================"
echo "--- Clever CUDA (canonical permuteFast) ---"
"$OUT/p2_canon_clever" 262144 64 5 0
echo "--- Clever CUDA (lazy permuteLazy) ---"
"$OUT/p2_lazy_clever" 262144 64 5 0
echo "--- Clever CUDA (64-bit gl64 permuteGl64) ---"
"$OUT/p2_gl64_clever" 262144 64 5 1
echo "--- Hand-written CUDA C++ (nvcc -O3) ---"
"$OUT/p2_hand_cuda" 262144 64 5

echo ""
echo "================================================================"
echo "3. Vesta MSM Bucket Sums & 256-bit Pasta Fq Montgomery Multiplication"
echo "================================================================"
PTS="$OUT/points_65536.bin"
[[ -f "$PTS" ]] || python3 "$B/points.py" 65536 "$PTS"
"$OUT/msm_clever" "$PTS" 65536 32 512 1048576 256 5
"$OUT/fq_hand_cuda" 65536 32 1048576 256 5

echo ""
echo "ALL CUDA BENCHMARKS COMPLETED"
