#!/usr/bin/env bash
# Check the Curve25519 / X25519 / Ed25519 verification (proofs/curve25519/README.md):
#
#   1. export fresh Lean models of the production sources with `clever lean`
#      (lib/crypto/x25519.clvr -> X25519, lib/crypto/ed25519.clvr -> Ed25519; nothing hand-copied),
#   2. `clever prove` both sources (their in-file laws, Clever kernel), with a fresh cache,
#   3. compile the models and every proof module with `lake env lean`,
#   4. `#print axioms` for every theorem of the proof modules: only propext, Classical.choice and
#      Quot.sound may appear (no sorryAx, no kernel.* law axioms, no Lean.ofReduceBool),
#   5. grep: no `sorry`, no `axiom`, no `native_decide`/`bv_decide` in the proof sources.
#
# Usage: proofs/curve25519/check.sh            (SKIP_BUILD=1 reuses .lake/build/bin/clever)
set -euo pipefail
cd "$(dirname "$0")/../.."
# Apple clang first; the Lean toolchain last (CONTRIBUTING.md).
export PATH="$PATH:$HOME/.elan/toolchains/leanprover--lean4---v4.34.0/bin"
out=out/curve25519
src=proofs/curve25519
clever=.lake/build/bin/clever
mkdir -p "$out"

if [ "${SKIP_BUILD:-0}" != 1 ]; then
  lake build clever 2>&1 | tail -1
fi

# The proof modules, in dependency order (each is compiled to $out/<Module>.olean).
modules=(Prime25519 PrimeCert Fp25519 X25519Tac X25519Field X25519Ladder X25519Main Montgomery Ed25519Field Edwards EdwardsMul)

t0=$(date +%s)
echo "== 1. models (clever lean)"
"$clever" lean lib/crypto/x25519.clvr -o "$out/X25519.lean"
"$clever" lean lib/crypto/ed25519.clvr -o "$out/Ed25519.lean"
head -4 "$out/X25519.lean" | tail -1
head -4 "$out/Ed25519.lean" | tail -1

echo "== 2. clever prove (fresh cache)"
rm -rf "$out/prove-cache"
"$clever" prove lib/crypto/x25519.clvr -o "$out/x25519.proofs.json" --cache "$out/prove-cache" | tee "$out/prove-x25519.txt"
"$clever" prove lib/crypto/ed25519.clvr -o "$out/ed25519.proofs.json" --cache "$out/prove-cache" | tee "$out/prove-ed25519.txt"
if grep -v '^proven\|^[0-9]* laws\|^wrote' "$out/prove-x25519.txt" "$out/prove-ed25519.txt" | grep -q .; then
  echo "clever prove: a law is not proven" >&2; exit 1
fi

echo "== 3. compile models and proofs (lake env lean)"
lake env lean --root="$out" -o "$out/X25519.olean" "$out/X25519.lean"
lake env lean --root="$out" -o "$out/Ed25519.olean" "$out/Ed25519.lean"
for m in "${modules[@]}"; do
  s=$(date +%s)
  LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" lake env lean --root="$src" -o "$out/$m.olean" "$src/$m.lean" \
    > "$out/$m.log" 2>&1 || { cat "$out/$m.log" >&2; exit 1; }
  if grep -q 'error' "$out/$m.log"; then cat "$out/$m.log" >&2; exit 1; fi
  echo "  $m: $(( $(date +%s) - s )) s"
done

echo "== 4. axiom audit"
audit="$out/Audit.lean"
{
  for m in "${modules[@]}"; do echo "import $m"; done
  for m in "${modules[@]}"; do
    awk '/^namespace /{ns[++d]=$2} /^end /{d--}
      /^(theorem|lemma) /{n=""; for(i=1;i<=d;i++) n=n ns[i] "."; print "#print axioms " n $2}' "$src/$m.lean"
  done
} > "$audit"
LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" lake env lean "$audit" > "$out/axioms.txt" 2>&1
theorems=$(grep -c '^#print axioms' "$audit")
printed=$(grep -c "depends on axioms\|does not depend on any axioms" "$out/axioms.txt" || true)
if [ "$theorems" != "$printed" ]; then cat "$out/axioms.txt" >&2; echo "axiom audit: $printed of $theorems printed" >&2; exit 1; fi
if sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' "$out/axioms.txt" | tr ',' '\n' | sed 's/^ *//' |
  grep -vxE 'propext|Classical\.choice|Quot\.sound' | grep -q .; then
  grep -v '\[propext, Classical.choice, Quot.sound\]\|\[propext\]\|\[propext, Quot.sound\]\|\[propext, Classical.choice\]\|does not depend' "$out/axioms.txt" >&2
  echo "axiom audit: unexpected axioms" >&2; exit 1
fi
echo "  $theorems theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}"

echo "== 5. source grep"
if grep -nE '\bsorry\b|^\s*axiom\b|native_decide|bv_decide|ofReduceBool' "$src"/*.lean; then
  echo "forbidden token in proof sources" >&2; exit 1
fi
echo "  no sorry / axiom / native_decide / bv_decide"
echo "OK ($(( $(date +%s) - t0 )) s)"
