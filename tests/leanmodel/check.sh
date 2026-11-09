#!/usr/bin/env bash
# Lean-model backend tests. Run from anywhere; works in the repo root.
#  1. builds the backend, runs the unit #guards in Clever/Tests/LeanModel.lean, which also
#     (re)generates tests/leanmodel/<Name>.lean (model + #guard call checks + laws);
#  2. checks every generated model with `lake env lean` (laws must prove, #guards must pass).
# Exit status is non-zero on any error. `sorry` warnings are expected only for laws listed
# in the model's `unprovedLaws` / <Name>.PROOF_STATUS.md.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."

lake build Clever.Backend.LeanModel >/dev/null
echo "== unit tests + generation (Clever/Tests/LeanModel.lean)"
out=$(lake env lean Clever/Tests/LeanModel.lean 2>&1) || { echo "$out"; exit 1; }
if grep -q "error" <<<"$out"; then echo "$out"; exit 1; fi

status=0
for m in Gold Arrays Records Names; do
  echo "== tests/leanmodel/$m.lean"
  if out=$(lake env lean "tests/leanmodel/$m.lean" 2>&1); then
    if grep -q "error" <<<"$out"; then status=1; fi
  else
    status=1
  fi
  # print the #eval output and any diagnostics
  echo "$out"
done
[ $status -eq 0 ] && echo "ALL OK" || echo "FAILED"
exit $status
