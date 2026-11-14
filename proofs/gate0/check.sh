#!/usr/bin/env bash
# Check the Gate 0 model (docs/spec/GATE0.md): build it, audit its axioms, and run its mutants.
#
#   proofs/gate0/check.sh               # build, axiom audit, mutants (~1 min)
#   proofs/gate0/check.sh --no-mutants  # build and audit only
#
# 1. `lake build Gate0`: every file under proofs/gate0/Gate0 checks with no errors and no
#    `sorry` (a `sorry` is a warning in Lean, so the build log is searched for it too);
# 2. axiom audit (proofs/gate0/audit.lean): every theorem uses only propext,
#    Classical.choice, Quot.sound, and every theorem docs/spec/GATE0.md cites exists;
# 3. mutants: one-token bugs planted in copies of the model's definitions (accelerators, the
#    binary adder, kernel rules, the in-place update) must each break a proof, so the
#    theorems constrain the definitions they are about. (That the definition-order rule of
#    `Book.wf` is needed is a theorem, `bad_book_proves_false`, not a mutant.)
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."

MUTANTS=1
for arg in "$@"; do
  case "$arg" in
    --no-mutants) MUTANTS=0 ;;
    *) echo "unknown argument: $arg" >&2; exit 2 ;;
  esac
done

echo "== lake build Gate0"
if ! out=$(lake build Gate0 2>&1); then
  echo "$out" | grep -v '^✔' | tail -n 40; echo "FAIL: the Gate 0 model does not build"; exit 1
fi
if grep -q "declaration uses 'sorry'\|declaration uses \`sorry\`" <<<"$out"; then
  grep -B2 "sorry" <<<"$out"; echo "FAIL: sorry in the Gate 0 model"; exit 1
fi
echo "$out" | tail -n 1

echo "== axiom audit (proofs/gate0/audit.lean)"
if ! aout=$(lake env lean --run proofs/gate0/audit.lean 2>&1); then
  echo "$aout"; echo "FAIL: a Gate 0 theorem is missing or depends on an unexpected axiom"; exit 1
fi
tail -n 1 <<<"$aout"

if [[ $MUTANTS -eq 1 ]]; then
  echo "== mutants of the Gate 0 model (each must break a proof)"
  OUT=out/proofs/gate0
  mkdir -p "$OUT"
  # one mutant per line: description, file under proofs/gate0/Gate0, exact line, replacement
  # (fields separated by tabs)
  mfail=0
  i=0
  while IFS=$'\t' read -r desc file from to; do
    [[ -z "$desc" ]] && continue
    i=$((i + 1))
    mfile=$OUT/Gate0Mutant$i.lean
    python3 - "proofs/gate0/Gate0/$file" "$mfile" "$from" "$to" <<'PYEOF'
import sys
src, dst, old, new = sys.argv[1:]
text = open(src).read()
if text.count(old + "\n") != 1:
    sys.exit(f"mutant pattern not found exactly once in {src}: {old!r}")
open(dst, "w").write(text.replace(old + "\n", new + "\n"))
PYEOF
    if mout=$(lake env lean "$mfile" 2>&1) && ! grep -q 'error' <<<"$mout"; then
      printf '  %-34s SURVIVED (no proof caught it)\n' "$desc"; mfail=1
    else
      broke=$(grep -oE "Gate0Mutant$i.lean:[0-9]+:[0-9]+: error" <<<"$mout" | head -1 | cut -d: -f2)
      thm=$(awk -v n="${broke:-0}" 'NR<=n && /^(theorem|def|instance) /{t=$2} END{print t}' "$mfile")
      printf '  %-34s killed (first failing declaration: %s)\n' "$desc" "${thm:-?}"
    fi
  done <<'MUTANTS'
u64.add accelerator off by one	Accel.lean	  fast a b := .w64 (toU64 a + toU64 b)	  fast a b := .w64 (toU64 a + toU64 b + 1)
nat.mul accelerator adds	Accel.lean	  fast a b := .nat (Bin.mul a.toBin b.toBin)	  fast a b := .nat (Bin.add a.toBin b.toBin)
bytes.length ignores buffers	Accel.lean	  | .bytes b => b.size	  | .bytes b => 0
binary adder drops a carry	Std.lean	    (Bool.xor c (Bool.xor a b)) :: adc ((a && b) || (c && Bool.xor a b)) as bs	    (Bool.xor c (Bool.xor a b)) :: adc (a && b) as bs
discr fires on equal values	Kernel.lean	      | some v, some w => if v = w then none else some .fls	      | some v, some w => if v = w then some .fls else none
allE skips the type check	Kernel.lean	    | some (.all τ φ) => if infer (Book.sig bk) Γ t = some τ then some (φ.inst t) else none	    | some (.all τ φ) => some (φ.inst t)
unfold swaps the arguments	Kernel.lean	    | some d => some (.eq (.call k a b) (d.body.subst (args2 a b)))	    | some d => some (.eq (.call k a b) (d.body.subst (args2 b a)))
assignment writes parameter 0	StatePassing.lean	  | .assign c e, H => update H (addr.getD c 0) (den F e (readEnv addr H))	  | .assign c e, H => update H (addr.getD 0 0) (den F e (readEnv addr H))
MUTANTS
  [[ $mfail -eq 0 ]] || { echo "FAIL: a Gate 0 mutant survived"; exit 1; }
  echo "ok"
fi
echo "GATE0 OK"
