#!/usr/bin/env bash
# The JS target (SPEC-v3 §11.1–§11.3). tools/difftest.py runs every program on the `js`
# target; this script checks what the table does not:
#  * runtime/clever_rt.mjs is a valid ES module, and every emitted module of this script
#    passes `node --check`;
#  * the typed API (`instantiate(..).api`: number, bigint, Uint8Array) of tests/js/api.clv
#    against BigInt arithmetic in tests/js/api_test.mjs, traps as `CleverTrap` with the
#    interpreter's reason;
#  * the w32 legalization in the reference semantics: `clever run --target js` (the
#    interpreter on the Flow `clever js` prints) on the programs that exercise limbs,
#    narrow widths, signed ops and the heap, compared with their .expect files, trap
#    reasons included (difftest target `interp-w32`);
#  * `clever flow --target w32` prints the legalized module, and `clever wgsl` fails as
#    SPEC-v3 §5.8 says.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
out=out/js
mkdir -p "$out"

"$NODE" --check runtime/clever_rt.mjs

"$C" js tests/js/api.clv -o "$out/api.mjs"
"$NODE" --check "$out/api.mjs"
"$NODE" tests/js/api_test.mjs "$out/api.mjs"

"$C" flow tests/js/api.clv --target w32 | grep -q "target := some (Clever.Flow.Target.w32)" \
  || { echo "clever flow --target w32: module not legalized for w32"; exit 1; }

if msg=$("$C" wgsl tests/js/api.clv 2>&1); then
  echo "clever wgsl succeeded; SPEC-v3 §5.8 says it fails"; exit 1
fi
grep -q "WGSL is not built in v3 (SPEC-v3 §5.8)" <<<"$msg" \
  || { echo "clever wgsl: unexpected message: $msg"; exit 1; }

python3 tools/difftest.py --targets interp-w32 --clever "$C" --no-oracle \
  arith_ bitwise carry_ casts compare shifts sgn_ heap_ mem_limit_ par_ u128 sha512 \
  goldilocks mont blake2b | tail -n 1
