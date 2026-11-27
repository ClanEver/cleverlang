#!/usr/bin/env bash
# Build the modules of bench/js/bench.mjs into OUT (default out/bench_js) and run it.
# `clever wasm` (LLVM route) and `clever js` run here; NODE picks the node that runs the
# benchmark, BUILD_ONLY=1 only builds (e.g. build in a VM, time on the host).
set -euo pipefail
cd "$(dirname "$0")"; while [ ! -f lakefile.toml ]; do cd ..; done
C=${CLEVER:-.lake/build/bin/clever}
OUT=${1:-out/bench_js}
mkdir -p "$OUT"
for src in lib/crypto/sha256 lib/crypto/blake2b lib/crypto/keccak lib/crypto/x25519 \
           lib/crypto/ed25519 examples/poseidon2; do
  n=$(basename "$src")
  "$C" wasm "$src.clvr" -o "$OUT/$n.wasm"
  "$C" js "$src.clvr" -o "$OUT/$n.mjs"
done
[[ -n "${BUILD_ONLY:-}" ]] && exit 0
[[ -d bench/js/npm/node_modules/@noble ]] || (cd bench/js/npm && npm ci --ignore-scripts)
"${NODE:-node}" bench/js/bench.mjs "$OUT"
