#!/usr/bin/env bash
# CUDA GPU differential tests: every program with `par(gpu) for` is built with
# `clever cuda`, linked with runtime/clever_cuda.c and run on the live NVIDIA CUDA GPU;
# every call of its .expect file must give the expected output and match the reference
# interpreter, traps included. See tools/cuda_test.py.
#
#   tests/cuda/run.sh                    # everything (on a CUDA host)
#   tests/cuda/run.sh gpu_traps          # programs whose name contains this
#   tests/cuda/run.sh -v                 # list every failing call
#   tests/cuda/run.sh --emit-bundle DIR  # emit standalone test bundle (no GPU needed)
#   tests/cuda/run.sh --run-bundle DIR   # compile & run bundle on a CUDA GPU host
#
# Skips (exit 0) on a machine without a CUDA device. SKIP_BUILD=1 reuses the binary.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
if [[ "${SKIP_BUILD:-0}" != 1 ]]; then
  for a in "$@"; do
    if [[ "$a" == "--run-bundle" ]]; then
      exec python3 tools/cuda_test.py "$@"
    fi
  done
  lake build clever 2>&1 | tail -n 1
fi
for a in "$@"; do
  if [[ "$a" == "--emit-bundle" ]]; then
    exec python3 tools/cuda_test.py "$@"
  fi
done
exec python3 tools/cuda_test.py --interp "$@"
