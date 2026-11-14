#!/usr/bin/env bash
# Poseidon2 (Goldilocks, width 12) chained-permutation benchmark:
# Clever -> C (clang -O3), Clever -> wasm (Node), and the Rust oracle (Plonky3, bench/poseidon2/rust).
# All three must agree on the result (xor of the 12 output elements after N permutations).
#
#   bench/poseidon2/bench.sh            # N = 100000
#   bench/poseidon2/bench.sh 1000000    # other N
#
# Environment: CC (default clang), NODE (default node), REPS (default 5, best-of),
# SKIP_BUILD=1 to reuse the clever binary.
set -euo pipefail
cd "$(dirname "$0")"; while [ ! -f lakefile.toml ]; do cd ..; done
export PATH="$HOME/.elan/bin:$PATH"
N="${1:-100000}"
REPS="${REPS:-5}"
CC="${CC:-clang}"
NODE="${NODE:-node}"
ORACLE="${CLEVER_POSEIDON2_ORACLE:-bench/poseidon2/rust/target/release/oracle}"
OUT=out/bench
mkdir -p "$OUT"

if [[ "${SKIP_BUILD:-0}" != 1 ]]; then
  lake build clever 2>&1 | tail -n 1
fi
CLEVER=.lake/build/bin/clever

exec python3 bench/poseidon2/bench.py --clever "$CLEVER" --cc "$CC" --node "$NODE" --oracle "$ORACLE" \
  --out "$OUT" --reps "$REPS" "$N"
