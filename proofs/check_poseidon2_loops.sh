#!/usr/bin/env bash
# Check the Poseidon2 lane laws and the relational loop lemma against the
# generated models of the actual canonical and lazy source.
set -euo pipefail
cd "$(dirname "$0")/.."
out=out/poseidon2-loops
clever=.lake/build/bin/clever
mkdir -p "$out"

"$clever" lean examples/poseidon2.clvr -o "$out/Canonical.lean"
"$clever" lean examples/poseidon2_lazy.clvr -o "$out/Lazy.lean"
sed -nE 's/^theorem ([A-Za-z0-9_]+) : .*/#print axioms Lazy.\1/p' "$out/Lazy.lean" > "$out/audit.lean"
cat "$out/audit.lean" >> "$out/Lazy.lean"

lake env lean --root="$out" -o "$out/Canonical.olean" "$out/Canonical.lean"
lake env lean --root="$out" -o "$out/Lazy.olean" "$out/Lazy.lean" | tee "$out/lane-axioms.txt"
LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" lake env lean proofs/poseidon2_loops.lean | tee "$out/loop-axioms.txt"

axioms=$(sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' \
  "$out/lane-axioms.txt" "$out/loop-axioms.txt")
if printf '%s\n' "$axioms" | tr ',' '\n' | sed 's/^ *//' |
  grep -vxE 'propext|Classical\.choice|Quot\.sound|[[:space:]]*' > "$out/unexpected-axioms.txt"; then
  echo "Unexpected axioms in the Poseidon2 proofs" >&2
  cat "$out/unexpected-axioms.txt" >&2
  exit 1
fi
