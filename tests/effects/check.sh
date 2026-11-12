#!/usr/bin/env bash
# SPEC-v3 §4.3, §4.6: the `effects` checks that are not differential runs.
#
# * `clever check --effects F` prints the inferred effect set of every function. Each
#   tests/effects/NAME.effects is written by hand from the rules of §4.3 (never from
#   Clever's output) and must equal the output for tests/cases/NAME.clv.
# * `clever prove F` checks the `@noabort` obligations and proves the laws. Each
#   tests/effects/NAME.prove holds the expected exit code and the expected `noabort` lines
#   and law verdicts (status and name) for tests/effects/NAME.clv or, if there is none,
#   tests/cases/NAME.clv: the conservation law of the STF example (eff_stf) is proven.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/effects
mkdir -p "$OUT"
bad=0
for want in tests/effects/*.effects; do
  name=$(basename "$want" .effects)
  if ! diff -u "$want" <("$CLEVER" check --effects "tests/cases/$name.clv"); then
    echo "tests/effects/$name.effects: effect sets differ"; bad=1
  fi
done
for want in tests/effects/*.prove; do
  name=$(basename "$want" .prove)
  src=tests/effects/$name.clv
  [[ -f $src ]] || src=tests/cases/$name.clv
  set +e
  "$CLEVER" prove "$src" -o "$OUT/$name.proofs.json" --cache "$OUT/cache" > "$OUT/$name.log" 2>&1
  code=$?
  set -e
  got=$( { echo "exit $code"; grep -E '^(noabort |proven |failed |FAILED |unproven )' "$OUT/$name.log" \
    | sed -E -e 's/^(proven \(assuming [^)]*\)) +([^ ]+).*/\1  \2/' -e 't' \
             -e 's/^(proven|failed|FAILED|unproven) +([^ ]+).*/\1         \2/' ; } )
  if ! diff -u "$want" <(echo "$got"); then
    echo "tests/effects/$name.prove: \`clever prove $src\` differs (log: $OUT/$name.log)"; bad=1
  fi
done
# `clever c --require-noabort` fails the build exactly when an obligation fails
for name in noabort_ok noabort_fail; do
  set +e
  "$CLEVER" c "tests/effects/$name.clv" --require-noabort -o "$OUT/$name.c" > "$OUT/$name.c.log" 2>&1
  code=$?
  set -e
  want=0; [[ $name == noabort_fail ]] && want=1
  if [[ $code != "$want" ]]; then
    echo "clever c --require-noabort tests/effects/$name.clv: exit $code, want $want"; bad=1
  fi
done
# `--consensus` (SPEC-v3 §5.7): the build is consensus code, so a program with floats fails
# exactly as if it declared `@consensus`, and one without them is unaffected
set +e
msg=$("$CLEVER" check --consensus tests/cases/flt_misc.clv 2>&1); code=$?
"$CLEVER" check --consensus tests/cases/arith_checked.clv > /dev/null 2>&1; code2=$?
set -e
if [[ $code != 1 ]] || ! grep -q "tests/cases/flt_misc.clv:5:.*floats are not allowed in consensus code" <<<"$msg"; then
  echo "clever check --consensus tests/cases/flt_misc.clv: exit $code: $msg"; bad=1
fi
if [[ $code2 != 0 ]]; then echo "clever check --consensus tests/cases/arith_checked.clv: exit $code2"; bad=1; fi
[[ $bad == 0 ]] && echo "effects: $(ls tests/effects/*.effects tests/effects/*.prove | wc -l | tr -d ' ') checks agree"
exit $bad
