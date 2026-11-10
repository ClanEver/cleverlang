#!/usr/bin/env bash
# CleverScript (SPEC-v3 §7.1):
#  * `clever script NAME.clvs` prints what tests/script/model.py (an independent Python
#    model) computes, for every script that has a model;
#  * `clever promote NAME.clvs` writes the typed program (inserted shares and literal
#    suffixes explicit, top-level statements in `main`), equal to NAME.promoted.clv (a
#    regression golden, read by hand when recorded); the promoted program checks as a
#    `.clv` and its `main` computes the same value;
#  * `clever script --test laws.clvs` runs the script's laws as property tests.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in basic shares; do
  want=$(python3 tests/script/model.py "$name")
  got=$("$C" script "tests/script/$name.clvs")
  [[ "$got" == "$want" ]] || { echo "script: $name.clvs printed $got, the model says $want"; exit 1; }
  "$C" promote "tests/script/$name.clvs" -o "$tmp/$name.clv"
  if [[ "${1:-}" == --record ]]; then cp "$tmp/$name.clv" "tests/script/$name.promoted.clv"; fi
  diff -u "tests/script/$name.promoted.clv" "$tmp/$name.clv" \
    || { echo "script: promote $name.clvs differs"; exit 1; }
  "$C" check "$tmp/$name.clv" >/dev/null
  got2=$("$C" run "$tmp/$name.clv" main)
  [[ "$got2" == "$want" ]] || { echo "script: promoted $name main gives $got2, want $want"; exit 1; }
done
"$C" script --test tests/script/laws.clvs -n 300 > "$tmp/laws.out"
grep -q "^ok law addMod_comm" "$tmp/laws.out" && grep -q "^ok law addMod_below" "$tmp/laws.out" \
  || { echo "script: --test"; cat "$tmp/laws.out"; exit 1; }
echo "script: basic, shares run and promote as modelled; laws.clvs passes --test"
