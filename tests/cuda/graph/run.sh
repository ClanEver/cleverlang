#!/usr/bin/env bash
# Launch graphs (clv_cuda_graph_*, runtime/clever_cuda.h) on the live CUDA GPU: graph.clvr's
# step recorded while it runs, replayed after device writes, compared with the host.
#   tests/cuda/graph/run.sh [WORKDIR]      (CLEVER: the compiler; CUDA_HOME: /usr/local/cuda)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
clever=${CLEVER:-$root/.lake/build/bin/clever}
cuda=${CUDA_HOME:-/usr/local/cuda}
work=${1:-$(mktemp -d)}
mkdir -p "$work"
"$clever" cuda "$here/graph.clvr" -o "$work/graph_k.c"
cc -O2 -std=c11 -I"$root/runtime" -I"$cuda/include" -o "$work/graph_test" "$here/main.c" "$work/graph_k.c" \
  "$root/runtime/clever_cuda.c" -L"$cuda/lib64" -L"$cuda/lib64/stubs" -Wl,-rpath,"$cuda/lib64" \
  -lcuda -lnvrtc -lm -lpthread
"$work/graph_test"
