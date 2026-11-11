#!/usr/bin/env bash
# SPEC-v3 §11.4 (U2, U3 as built, §11.7): the memory model, permission tokens and the
# `Buf<U8>` refinement in Clever/Backend/LeanModel/Mem.lean. Every listed theorem must
# exist and depend only on propext, Classical.choice and Quot.sound (no sorry, no
# native_decide / bv_decide axioms).
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(lake env lean tests/unsafe/audit.lean 2>&1)
n=$(grep -c "depends on axioms\|does not depend on any axioms" <<<"$out" || true)
want=$(grep -c "^#print axioms" tests/unsafe/audit.lean)
if [[ "$n" != "$want" ]]; then echo "$out"; echo "unsafe: $n of $want theorems audited"; exit 1; fi
bad=$(grep "depends on axioms" <<<"$out" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' \
  | grep -v -x -e propext -e Classical.choice -e Quot.sound || true)
if [[ -n "$bad" ]]; then echo "$out"; echo "unsafe: unexpected axioms: $bad"; exit 1; fi
echo "unsafe: $n refinement and permission theorems, axioms propext/Classical.choice/Quot.sound only"
