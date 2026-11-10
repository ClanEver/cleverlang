#!/usr/bin/env bash
# Differential tests: every tests/cases/*.clv, examples/*.clv, lib/crypto/*.clv (known
# answers in tests/crypto/, see tests/crypto/README.md) and fixed fuzz regression
# (tests/fuzz/regressions/*.clv not listed in its OPEN file) through the interpreter
# (`clever run`), the C path (`clever c` + clang + generated driver), the wasm path
# (`clever wasm`, the LLVM route, + Node), the reference wasm emitter
# (`clever wasm --direct` + Node) and the Lean
# model (`clever lean --calls` + `lake env lean`),
# compared with the .expect / .err files, the Poseidon2 reference vectors and the Rust
# oracle. Prints a table; exits nonzero on any mismatch.
#
#   tests/run.sh                      # everything
#   tests/run.sh goldilocks u128      # only programs whose name contains these
#   tests/run.sh --targets interp     # one target (interp,c,wasm,wasm-direct,lean)
#   tests/run.sh -v                   # list every failing call
#   tests/run.sh --no-opt             # c / wasm / wasm-direct without the Flow optimizer
#   tests/run.sh --interp-max-perms 10 --oracle-perms 1,3,100,100000
#
# Environment: CC (default clang), NODE (default node), LAKE (default lake), CLEVER_CC
# (clang with wasm32 for wasm; default: Homebrew LLVM),
# SKIP_BUILD=1 to reuse the binary.
# Generated files go to out/difftest/ (out/difftest-noopt/ with --no-opt).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

if [[ "${SKIP_BUILD:-0}" != 1 ]]; then
  echo "== lake build clever"
  lake build clever 2>&1 | tail -n 3
fi

echo "== consistency of generated test data"
python3 tools/gen_poseidon2_consts.py --check
python3 tools/gen_case_expects.py --check
lake env lean --run tools/gen_lean_keywords.lean --check
python3 tools/goldilocks_ref.py expect | diff -q - examples/goldilocks.expect >/dev/null \
  || { echo "examples/goldilocks.expect is out of date (tools/goldilocks_ref.py expect)"; exit 1; }
python3 tools/u128_ref.py | diff -q - examples/u128.expect >/dev/null \
  || { echo "examples/u128.expect is out of date (tools/u128_ref.py)"; exit 1; }
python3 tools/poseidon2_ref.py expect | diff -q - examples/poseidon2.expect >/dev/null \
  || { echo "examples/poseidon2.expect is out of date (tools/poseidon2_ref.py expect)"; exit 1; }
python3 tools/poseidon2_ref.py check >/dev/null \
  || { echo "tools/poseidon2_ref.py disagrees with ref/poseidon2_perm_vectors.txt"; exit 1; }
python3 tools/mont_ref.py | diff -q - examples/mont.expect >/dev/null \
  || { echo "examples/mont.expect is out of date (tools/mont_ref.py)"; exit 1; }
python3 tools/contracts_ref.py | diff -q - examples/goldilocks_contracts.expect >/dev/null \
  || { echo "examples/goldilocks_contracts.expect is out of date (tools/contracts_ref.py)"; exit 1; }

for ref in tests/crypto/*_ref.py; do
  name=$(basename "$ref" _ref.py)
  python3 "$ref" expect | diff -q - "tests/crypto/$name.expect" >/dev/null \
    || { echo "tests/crypto/$name.expect is out of date ($ref expect)"; exit 1; }
  python3 "$ref" native | diff -q - "tests/crypto/$name.native.expect" >/dev/null \
    || { echo "tests/crypto/$name.native.expect is out of date ($ref native)"; exit 1; }
done

# the field code of ed25519.clv is the code whose laws are in x25519.clv, and its constant
# tables are the ones the Python model computes
fieldblock() { sed -n '/^\/\/ BEGIN FIELD$/,/^\/\/ END FIELD$/p' "$1"; }
[[ -n "$(fieldblock lib/crypto/x25519.clv)" ]] \
  && diff -q <(fieldblock lib/crypto/x25519.clv) <(fieldblock lib/crypto/ed25519.clv) >/dev/null \
  || { echo "the FIELD blocks of lib/crypto/x25519.clv and lib/crypto/ed25519.clv differ"; exit 1; }
python3 tests/crypto/ed25519_ref.py consts \
  | diff -q - <(sed -n '/^\/\/ BEGIN CONSTANTS/,/^\/\/ END CONSTANTS$/p' lib/crypto/ed25519.clv) >/dev/null \
  || { echo "the CONSTANTS block of lib/crypto/ed25519.clv is out of date (tests/crypto/ed25519_ref.py consts)"; exit 1; }

echo "== assembly expectations (tests/asm/*.toml)"
python3 tools/check_asm.py

echo "== differential run"
exec python3 tools/difftest.py "$@"
