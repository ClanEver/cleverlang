#!/usr/bin/env bash
# The standard library's own laws (SPEC-v3 §17): `clever test` of every `law` written in a
# module of lib/std, each on generated inputs; the math module's accuracy bounds. The modules' behaviour on every target is in
# tests/cases/std_* (the differential run, with the same laws on chosen inputs).
#
#   tests/std/run.sh [N]        (N generated inputs per law, default 60; needs lake build)
set -euo pipefail
cd "$(dirname "$0")/../.."
N=${1:-60}
CLEVER=.lake/build/bin/clever
fail=0
for f in lib/std/*.clv; do
  laws=$(sed -n 's/^law \([A-Za-z0-9_]*\).*/\1/p' "$f")
  [[ -z $laws ]] && continue
  for l in $laws; do
    if out=$("$CLEVER" test "$f" --law "$l" --n "$N" 2>&1) && grep -q "^ok law $l " <<<"$out"; then
      echo "ok   $f: $l"
    else
      echo "FAIL $f: $l"
      echo "$out" | tail -5
      fail=1
    fi
  done
done
# @derive(Codec<Json>) (SPEC-v3 §17.5): the Codec laws of the derived impls of std_json's records
for l in 'Codec<Json>.roundtrip<Point>' 'Codec<Json>.canonical<Point>' 'Codec<Json>.roundtrip<User>' \
  'Codec<Json>.canonical<User>'; do
  if out=$("$CLEVER" test tests/cases/std_json.clv --law "$l" --n "$N" 2>&1) && grep -q "^ok law $l " <<<"$out"; then
    echo "ok   tests/cases/std_json.clv: $l"
  else
    echo "FAIL tests/cases/std_json.clv: $l"
    echo "$out" | tail -5
    fail=1
  fi
done
# math.clv: the 2/pi table, and every function within its documented bound on random inputs
python3 tests/models/mathref.py check || fail=1
python3 tests/models/mathref.py bound 300 || fail=1
[[ $fail == 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
