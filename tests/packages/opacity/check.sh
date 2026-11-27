#!/usr/bin/env bash
# SPEC-v3 §8.1 PK2 feasibility: does the Lean module system of the pinned toolchain hide a
# definition's body from an importing module, for every tactic that could unfold it?
# Dep.lean is compiled to an .olean; for each line `NAME TACTIC... EXPECTED` of expect.txt
# an importing module (`import Opq.Dep` for the kernel, `meta import` so that `#eval` can
# run the code, as a Clever model does) proves `NAME 2 = 3` with TACTIC, and Lean's
# verdict must be EXPECTED. `native_decide` is accepted: it evaluates compiled code (the
# `meta import`), and is reported `proven-native` (Lean compiler trusted, SPEC-v1 §11.4),
# never `proven`. The outcome is recorded in SPEC-v3 §15.
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
mkdir -p "$T/Opq"
cp "$SRC/Dep.lean" "$T/Opq/Dep.lean"
cd "$T"
lean -o Opq/Dep.olean Opq/Dep.lean
fail=0
n=0
while read -r name rest; do
  [[ -z $name ]] && continue
  want=${rest##* }
  tac=$(echo "${rest% *}" | sed 's/[[:space:]]*$//')
  if [[ $tac == unseal* ]]; then
    body=$(printf 'unseal %s in\ntheorem t : %s 2 = 3 := by rfl' "$name" "$name")
  else
    body=$(printf 'theorem t : %s 2 = 3 := by %s' "$name" "$tac")
  fi
  printf 'module\n\nimport Opq.Dep\nmeta import Opq.Dep\n\n#eval %s 2\n\n%s\n' "$name" "$body" > "$T/Opq/Use.lean"
  if LEAN_PATH="$T" lean Opq/Use.lean > /dev/null 2>&1; then got=accepted; else got=rejected; fi
  if [[ $got != "$want" ]]; then echo "FAIL opacity: $name by $tac: $got, expected $want"; fail=1; fi
  n=$((n + 1))
done < "$SRC/expect.txt"
echo "opacity (Lean module system): $n tactics as expected"

# What the models of package programs do today (SPEC-v3 §8.9): another package's function is
# sealed (`Classical.choose` with `@[implemented_by]` its body), unless `transparent fun`.
# app/main.clvr's laws: one needs geom's opaque `area` (must fail), one geom's transparent
# `double` and one its own function (both proven). app.prove is the expected report.
C=${CLEVER:-$SRC/../../../.lake/build/bin/clever}
set +e
"$C" prove "$SRC/app/main.clvr" -o "$T/app.proofs.json" --cache "$T/cache" > "$T/app.log" 2>&1
code=$?
set -e
got=$( { echo "exit $code"; grep -E '^(proven |FAILED |unproven )' "$T/app.log" \
  | sed -E 's/^(proven|FAILED|unproven) +([^ ]+).*/\1         \2/' | sed -E 's/^(proven|FAILED|unproven)( +)/\1/' ; } )
want=$(sed -E 's/^(proven|FAILED|unproven)( +)/\1/' "$SRC/app.prove")
if [[ "$got" != "$want" ]]; then
  echo "FAIL opacity/app: clever prove reports"; echo "$got"; cat "$T/app.log"; fail=1
else
  echo "opacity (sealed functions of other packages): clever prove as expected"
fi
exit $fail
