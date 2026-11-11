#!/usr/bin/env bash
# `clever checks --input` (SPEC-v3 §1.2): on tests/checks/input.clv it lists exactly the two
# bounds checks of `decodeTrapping` (its index reads the bytes the host passed), on C and on
# wasm; `decodeChecked` rejects short input and keeps no input-dependent site; the overflow
# sites of `mix` see only a loop counter and are left out (they are listed without --input).
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
for t in c wasm; do
  "$C" checks tests/checks/input.clv --target $t --input --json > out/checks_input.$t.json
  "$C" checks tests/checks/input.clv --target $t --json > out/checks_all.$t.json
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
