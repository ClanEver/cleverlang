#!/usr/bin/env bash
# GPU differential tests (SPEC-v1 §10.5): every program with `par(gpu) for` is built with
# `clever metal`, linked with runtime/clever_metal.m and run on the Metal device; every
# call of its .expect file must give the expected output and exactly the output of the
# reference interpreter, traps included. See tools/metal_test.py.
#
#   tests/metal/run.sh              # everything
#   tests/metal/run.sh gpu_traps    # programs whose name contains this
#   tests/metal/run.sh -v           # list every failing call
#
# Skips (exit 0) on a machine without a Metal device. SKIP_BUILD=1 reuses the binary.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
if [[ "${SKIP_BUILD:-0}" != 1 ]]; then
  lake build clever 2>&1 | tail -n 1
fi
exec python3 tools/metal_test.py --interp "$@"
