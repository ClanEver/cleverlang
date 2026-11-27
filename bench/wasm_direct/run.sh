#!/usr/bin/env bash
# Build the modules of bench/wasm_direct/bench.mjs into OUT (default out/bench_wasm_direct)
# with `clever wasm --direct` and `clever wasm` (the LLVM route), and the Rust baselines for
# wasm32-unknown-unknown (cargo --offline --locked, the pinned crates of bench/crypto and
# bench/scoreboard, release with fat LTO; once as the crate's defaults and once with
# `-C target-feature=+simd128`), then run it.
#   bench/wasm_direct/run.sh [OUT] [ROUNDS]
# NODE picks the node, BENCH_JSON=FILE writes the results as JSON, RUST=0 skips the Rust
# builds, BUILD_ONLY=1 only builds. A crate that does not build for wasm32 is left out (its
# rows have no Rust column) with a warning.
set -euo pipefail
cd "$(dirname "$0")"; while [ ! -f lakefile.toml ]; do cd ..; done
C=${CLEVER:-.lake/build/bin/clever}
OUT=${1:-out/bench_wasm_direct}
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
for src in examples/poseidon2_lazy lib/crypto/sha256 lib/crypto/sha512 lib/crypto/mlkem768 \
           lib/crypto/blake2b lib/crypto/keccak lib/crypto/x25519 lib/crypto/ed25519 \
           bench/hashmap/hashmap bench/vec/vec; do
  n=$(basename "$src")
  "$C" wasm "$src.clvr" --direct -o "$OUT/$n.direct.wasm"
  "$C" wasm "$src.clvr" -o "$OUT/$n.llvm.wasm"
done
if [[ ${RUST:-1} != 0 ]] && command -v cargo >/dev/null; then
  # NAME crate-dir lib-name: OUT/NAME.rust.wasm and OUT/NAME.rust-simd.wasm
  for c in "poseidon2 bench/poseidon2/rust poseidon2_rust" \
           "sha2 bench/crypto/sha2/rust sha2_baseline" \
           "hash bench/scoreboard/rust-hash scoreboard_hash" \
           "dalek bench/crypto/x25519/rust x25519_baseline" \
           "mlkem bench/scoreboard/rust-mlkem scoreboard_mlkem"; do
    read -r name crate lib <<<"$c"
    for v in rust rust-simd; do
      flags=""; [[ $v == rust-simd ]] && flags="-C target-feature=+simd128"
      if (cd "$crate" && RUSTFLAGS="$flags" cargo rustc --quiet --offline --locked --release --lib \
            --crate-type cdylib --target wasm32-unknown-unknown --target-dir "$OUT/rust/$name-$v"); then
        cp "$OUT/rust/$name-$v/wasm32-unknown-unknown/release/$lib.wasm" "$OUT/$name.$v.wasm"
      else
        echo "warning: $crate does not build for wasm32-unknown-unknown ($v); no Rust column" >&2
        rm -f "$OUT/$name.$v.wasm"
      fi
    done
  done
fi
[[ -n "${BUILD_ONLY:-}" ]] && exit 0
"${NODE:-node}" bench/wasm_direct/bench.mjs "$OUT" "${2:-15}"
