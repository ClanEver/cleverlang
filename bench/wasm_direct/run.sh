#!/usr/bin/env bash
# Build the modules of bench/wasm_direct/bench.mjs into OUT (default out/bench_wasm_direct)
# with `clever wasm --direct` and `clever wasm` (the LLVM route), then run it.
#   bench/wasm_direct/run.sh [OUT] [ROUNDS]
# NODE picks the node, BENCH_JSON=FILE writes the results as JSON.
set -euo pipefail
cd "$(dirname "$0")"; while [ ! -f lakefile.toml ]; do cd ..; done
C=${CLEVER:-.lake/build/bin/clever}
OUT=${1:-out/bench_wasm_direct}
mkdir -p "$OUT"
for src in examples/poseidon2_lazy lib/crypto/sha256 lib/crypto/sha512 lib/crypto/mlkem768; do
  n=$(basename "$src")
  CLEVER_WASM_DIRECT_REPORT=1 "$C" wasm "$src.clv" --direct -o "$OUT/$n.direct.wasm"
  "$C" wasm "$src.clv" -o "$OUT/$n.llvm.wasm"
done
"${NODE:-node}" bench/wasm_direct/bench.mjs "$OUT" "${2:-15}"
