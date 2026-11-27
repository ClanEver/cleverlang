#!/usr/bin/env bash
# Law-quality tools (SPEC-v3 §7.7): `clever laws F --explain | --vacuity | --cex` on
# tests/laws/*.clvr against the recorded outputs NAME.MODE.out (regression goldens, checked
# by hand when recorded; `tests/laws/run.sh --record` rewrites them). Exit codes are part
# of the golden (4: a vacuous law or a counterexample was found).
set -euo pipefail
# the solver of the bit-blasting halves is the CaDiCaL beside Lean (SPEC-v3 §7.7)
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
n=0
for f in tests/laws/*.clvr; do
  for mode in explain vacuity cex; do
    gold=${f%.clvr}.$mode.out
    got=$( { "$C" laws "$f" "--$mode" -n 200 --seed 1; echo "exit $?"; } 2>&1 || true)
    if [[ "${1:-}" == --record ]]; then printf '%s\n' "$got" > "$gold"; continue; fi
    diff -u "$gold" <(printf '%s\n' "$got") || { echo "laws: $f --$mode differs"; exit 1; }
    n=$((n + 1))
  done
done
echo "laws: $n outputs match"
