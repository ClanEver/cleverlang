#!/usr/bin/env bash
# Differential tests: every tests/cases/*.clv, examples/*.clv, lib/crypto/*.clv (known
# answers in tests/crypto/, see tests/crypto/README.md) and fixed fuzz regression
# (tests/fuzz/regressions/*.clv not listed in its OPEN file) through the interpreter
# (`clever run`), the C path (`clever c` + clang + generated driver), the wasm path
# (`clever wasm`, the LLVM route, + Node), the reference wasm emitter
# (`clever wasm --direct` + Node), the JS printer (`clever js` + Node, SPEC-v3 §11.2) and the
# Lean model (`clever lean --calls` + `lake env lean`),
# compared with the .expect / .err files, the Poseidon2 reference vectors and the Rust
# oracle. Prints a table; exits nonzero on any mismatch.
#
#   tests/run.sh                      # everything
#   tests/run.sh goldilocks u128      # only programs whose name contains these
#   tests/run.sh --targets interp     # one target (interp,c,wasm,wasm-direct,js,lean)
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
python3 tools/check_poseidon2_consts.py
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
python3 tools/par_hash_ref.py | diff -q - examples/par_hash.expect >/dev/null \
  || { echo "examples/par_hash.expect is out of date (tools/par_hash_ref.py)"; exit 1; }

for ref in tests/crypto/*_ref.py; do
  name=$(basename "$ref" _ref.py)
  python3 "$ref" expect | diff -q - "tests/crypto/$name.expect" >/dev/null \
    || { echo "tests/crypto/$name.expect is out of date ($ref expect)"; exit 1; }
  python3 "$ref" native | diff -q - "tests/crypto/$name.native.expect" >/dev/null \
    || { echo "tests/crypto/$name.native.expect is out of date ($ref native)"; exit 1; }
done

# the constant tables of ed25519.clv are the ones the Python model computes
python3 tests/crypto/ed25519_ref.py consts \
  | diff -q - <(sed -n '/^\/\/ BEGIN CONSTANTS/,/^\/\/ END CONSTANTS$/p' lib/crypto/ed25519.clv) >/dev/null \
  || { echo "the CONSTANTS block of lib/crypto/ed25519.clv is out of date (tests/crypto/ed25519_ref.py consts)"; exit 1; }

# the K and IV tables of sha256.clv and sha512.clv are the FIPS 180-4 ones
python3 tests/crypto/sha256_ref.py consts && python3 tests/crypto/sha512_ref.py consts || exit 1
# the IV and SIGMA tables of blake2b.clv are RFC 7693's
python3 tests/crypto/blake2b_ref.py consts || exit 1

echo "== assembly expectations (tests/asm/*.toml)"
python3 tools/check_asm.py

echo "== hardware intrinsics: prelude checks, instruction = reference (tests/hw)"
lake env lean Clever/Tests/Hw.lean
python3 tests/hw/check.py

echo "== Flow optimizer: interval samples, promotion, the wasm steps (docs/OPTIMIZER.md)"
lake env lean --run Clever/Tests/Optimize.lean | tail -n 1

echo "== linear fact engine: certificates, fact rules, removals (SPEC-v2 §1.12)"
lake env lean --run Clever/Tests/Linear.lean | tail -n 1

echo "== while loops: the Lean model's fuel is never exhausted (SPEC-v2 §5.4)"
lake env lean Clever/Tests/LoopsProofs.lean

echo "== signed overflow tests and view checks: proofs (SPEC-v2 §2.5, §4.6)"
lake env lean Clever/Tests/SignedProofs.lean
lake env lean Clever/Tests/ViewsProofs.lean

echo "== Gate 0 metatheory model: build and axiom audit (docs/GATE0.md)"
proofs/gate0/check.sh --no-mutants | tail -n 1

echo "== scheduler: validator cases, interpreter agreement, every suite function (SPEC-v2 §6.6)"
lake env lean --run Clever/Tests/Sched.lean | tail -n 1

echo "== SHA-2 known answers on C and wasm: full NIST files, Monte Carlo (tests/crypto)"
kat_flags=()
for arg in "$@"; do [[ $arg == --no-opt ]] && kat_flags+=(--no-opt); done
python3 tests/crypto/sha2_kat.py ${kat_flags[@]+"${kat_flags[@]}"}

echo "== canonical layout: \`clever fmt --check\`, goldens, perturbations (SPEC-v3 §7.5)"
tests/fmt/run.sh

echo "== clever lsp: a scripted JSON-RPC session (SPEC-v3 §7.6)"
tests/lsp/run.sh

echo "== law-quality tools: clever laws --explain/--vacuity/--cex (SPEC-v3 §7.7)"
tests/laws/run.sh

echo "== CleverScript: clever script, --test, promote (SPEC-v3 §7.1)"
tests/script/run.sh

echo "== macros: generate, F.gen.clv, clever gen --update (SPEC-v3 §7.4)"
tests/macro/run.sh

echo "== input-dependent trap sites: \`clever checks --input\` (SPEC-v3 §1.2)"
tests/checks/run.sh

echo "== effect inference: \`clever check --effects\` (SPEC-v3 §4.3)"
tests/effects/check.sh

echo "== capabilities in host mode: --caps=host against a C and a JS storage (SPEC-v3 §4.6)"
tests/caps/run.sh

echo "== hosts that keep serving: --trap=return, clv_reset, wasm --heap=host (SPEC-v3 §2.4)"
tests/heap/reset/run.sh

echo "== C and Rust call Clever: clever header, clever rust (SPEC-v3 §4.8)"
tests/interop/run.sh

echo "== main(io: Io): interpreter, native and wasm hosts, the end-to-end example (SPEC-v3 §4.5)"
tests/io/run.sh

echo "== concurrency: deterministic simulation, seeds replayed natively, parallel let under TSan (SPEC-v3 §10)"
tests/sim/run.sh

echo "== packages: imports, visibility, lock, update review, fetch, hermetic builds (SPEC-v3 §8)"
tests/packages/run.sh

echo "== trust reports, content hashes, legalization lemmas (SPEC-v3 §6)"
tests/trust/check.sh

echo "== Clever kernel: metatheory axioms, kernel-proven laws, false laws, certificates, fromCore vs interpreter (SPEC-v3 §9)"
tests/kernel/run.sh | grep -E '^(ok|FAIL|KERNEL)'

echo "== pinned performance expectations: static trap sites, check counts (SPEC-v2 §7.5)"
python3 tools/perf_expect.py --kinds static,count

echo "== JS target: typed API, w32 legalization in the interpreter, clever wgsl (SPEC-v3 §11)"
tests/js/run.sh

echo "== unsafe code: memory model, permission tokens, Buf<U8> refinement (SPEC-v3 §11.4)"
tests/unsafe/check.sh

echo "== speed guard: every bench/scoreboard.py row names an existing export (docs/perf/SCOREBOARD.md)"
python3 bench/scoreboard.py --check

echo "== differential run"
exec python3 tools/difftest.py "$@"
