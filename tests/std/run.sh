#!/usr/bin/env bash
# The standard library's own laws (SPEC-v3 §17): `clever test` of every `law` written in a
# module of lib/std, each on generated inputs. The modules' behaviour on every target is in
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
[[ $fail == 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
