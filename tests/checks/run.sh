#!/usr/bin/env bash
# `clever checks --input` (SPEC-v3 §1.2): on tests/checks/input.clvr it lists exactly the two
# bounds checks of `decodeTrapping` (its index reads the bytes the host passed), on C and on
# wasm; `decodeChecked` rejects short input and keeps no input-dependent site; the overflow
# sites of `mix` see only a loop counter and are left out (they are listed without --input).
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
for t in c wasm; do
  "$C" checks tests/checks/input.clvr --target $t --input --json > out/checks_input.$t.json
  "$C" checks tests/checks/input.clvr --target $t --json > out/checks_all.$t.json
  python3 - "$t" <<'PY'
import json, sys
t = sys.argv[1]
inp = json.load(open(f"out/checks_input.{t}.json"))
every = json.load(open(f"out/checks_all.{t}.json"))
got = sorted((r["func"], r["kind"], r["line"], r["col"]) for r in inp)
want = [("decodeTrapping", "bounds", 12, 49), ("decodeTrapping", "bounds", 12, 73)]
if got != want:
    sys.exit(f"checks --input ({t}): got {got}, want {want}")
if not any(r["func"] == "mix" and r["kind"] == "overflow" for r in every):
    sys.exit(f"checks ({t}): the overflow sites of mix are missing without --input")
print(f"checks --input ({t}): the 2 input-dependent sites of decodeTrapping, mix left out")
PY
done

# A check that fails whenever it is reached is a warning of `clever c` with its position
# (SPEC-v1 §12.1), not an error; the C has one zeroing per `[0; N]` and compiles without
# -Wall warnings (no `x != x` guards).
"$C" c tests/checks/always.clvr -o out/checks_always.c 2> out/checks_always.err
got=$(grep -o '^tests/checks/always.clvr:[0-9]*:[0-9]*: warning: .* always fails its bounds check' out/checks_always.err | cut -d: -f2,3 | tr '\n' ' ')
if [ "$got" != "5:46 10:38 " ]; then
  echo "clever c warnings: got '$got', want '5:46 10:38 '"; cat out/checks_always.err; exit 1
fi
${CC:-clang} -std=c11 -O3 -Wall -Wextra -Werror -c out/checks_always.c -o out/checks_always.o
zeroed=$(awk '/Flow function zeroed_impl /{p=1; next} /Flow function/{p=0} p' out/checks_always.c)
fills=$(grep -c '__builtin_memset' <<< "$zeroed")
if [ "$fills" != 2 ] || grep -q 'rep_end' <<< "$zeroed"; then
  echo "zeroing: want one memset per buffer of zeroed and no element loop"; exit 1
fi
echo "clever c: 2 always-failing checks warned, guarded one not; clean C, one zeroing per buffer"

# A `val` that shadows an outer `var` of the same name is a warning (SPEC-v1 §12.1).
"$C" check tests/checks/shadow.clvr 2> out/checks_shadow.err > /dev/null
want='tests/checks/shadow.clvr:6:5: warning: `val acc` shadows the `var acc` declared at 4:3; to update that variable write `acc = …`'
if [ "$(cat out/checks_shadow.err)" != "$want" ]; then
  echo "clever check shadow.clvr: got"; cat out/checks_shadow.err; echo "want"; echo "$want"; exit 1
fi
echo "clever check: a val shadowing a var is warned, a val shadowing a val is not"
