#!/usr/bin/env bash
# Macros (SPEC-v3 §7.4):
#  * tests/macro/fields.clv expands two `generate modAdd(..)` lines; the expansions equal the
#    checked-in fields.gen.clv (`clever gen` prints them) and the program computes what the
#    Python model in tests/macro/model.py does, in the interpreter and through C;
#  * a stale fields.gen.clv fails the build with a message naming `clever gen --update`,
#    which rewrites it;
#  * an expansion that declares a name not given in the arguments, or that contains
#    `generate`, is an error.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"$C" gen tests/macro/fields.clv | diff -u tests/macro/fields.gen.clv - \
  || { echo "macro: fields.gen.clv differs from the expansions"; exit 1; }
"$C" fmt --check tests/macro/fields.gen.clv
for call in "addP 1 2" "addP 18446744069414584320 1" "addP 18446744073709551615 18446744073709551615" \
            "addM 2305843009213693950 5" "addM 18446744073709551615 0"; do
  set -- $call
  want=$(python3 tests/macro/model.py "$@")
  got=$("$C" run tests/macro/fields.clv "$@")
  [[ "$got" == "$want" ]] || { echo "macro: $call gave $got, the model says $want"; exit 1; }
done

cp tests/macro/fields.clv "$tmp/fields.clv"
sed 's/18446744069414584321u128/18446744069414584323u128/' tests/macro/fields.gen.clv > "$tmp/fields.gen.clv"
if "$C" check "$tmp/fields.clv" 2> "$tmp/err"; then echo "macro: a stale .gen.clv was accepted"; exit 1; fi
grep -q "fields.gen.clv is out of date with the \`generate\` lines of .*fields.clv; run \`clever gen --update" "$tmp/err" \
  || { echo "macro: unexpected error for a stale .gen.clv:"; cat "$tmp/err"; exit 1; }
"$C" gen --update "$tmp/fields.clv"
cmp -s "$tmp/fields.gen.clv" tests/macro/fields.gen.clv || { echo "macro: gen --update"; exit 1; }
"$C" check "$tmp/fields.clv" >/dev/null

for bad in hidden_name recursive; do
  if "$C" gen "tests/macro/err_$bad.clv" > /dev/null 2> "$tmp/err"; then echo "macro: err_$bad accepted"; exit 1; fi
  grep -qF "$(cat "tests/macro/err_$bad.err")" "$tmp/err" \
    || { echo "macro: err_$bad: got"; cat "$tmp/err"; exit 1; }
done
echo "macro: fields.gen.clv is current; 5 calls as modelled; stale and bad expansions refused"
