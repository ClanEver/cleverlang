#!/usr/bin/env bash
# Packages (SPEC-v3 §8): the checks that are not differential runs. The workspace program
# tests/packages/ws/app/main.clv runs in tools/difftest.py on every target.
#
#   1. ws_ref.py: main.expect is the model's;
#   2. errors/*/main.clv: `clever check` fails with the text of expect.err;
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
fail=0

python3 tests/packages/ws_ref.py --check

n=0
for d in tests/packages/errors/*; do
  set +e
  out=$("$C" check "$d/main.clv" 2>&1)
  code=$?
  set -e
  want=$(cat "$d/expect.err")
  if [[ $code != 1 && $code != 2 ]] || [[ "$out" != *"$want"* ]]; then
    echo "FAIL $d (exit $code)"; echo "  got:  $out"; echo "  want: $want"; fail=1
  fi
  n=$((n + 1))
done
echo "package errors: $n fixtures"

exit $fail
