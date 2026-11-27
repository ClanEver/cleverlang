#!/usr/bin/env bash
# Regenerate the Lean models of the files with laws and check their proofs:
#   examples/goldilocks_laws.clvr  (canonical Goldilocks field, copied from goldilocks.clvr)
#   examples/poseidon2_lazy.clvr   (noncanonical field ops and linear layers; laws in the source)
# and, through `clever prove`, the laws of lib/crypto (tests/crypto/sha2_proofs.py) and
# Eq.lawful with the derived Eq laws (proofs/eq_lawful.py, tests/cases/derive_eq_lawful.clvr),
# and the Gate 0 metatheory model (proofs/gate0/check.sh, docs/spec/GATE0.md).
#
#   proofs/check.sh               # build, drift check, model check, axiom audit, mutants
#   proofs/check.sh --no-mutants  # skip the mutation sanity check
#   SKIP_BUILD=1 proofs/check.sh  # reuse .lake/build/bin/clever
#
# Steps (any failure exits nonzero):
#  1. the FIELD block of examples/goldilocks_laws.clvr is byte-identical to the one in
#     examples/goldilocks.clvr (the laws must be about the code that ships);
#  2. for each file, `clever lean` emits out/proofs/<Model>.lean and `lake env lean` checks it
#     with no errors; the laws it proves with `sorry` must be exactly the ones the file's
#     section of docs/guides/PROOF_STATUS.md marks **sorry**, and every law must have a row there;
#  3. axiom audit: `#print axioms` for every law; only propext, Classical.choice and
#     Quot.sound are accepted (no sorryAx, no native-code / bv_decide axioms);
#  4. mutants: a few one-token bugs planted in a copy of the field code must each make the
#     model fail to check (so the laws actually constrain the code).
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."

MUTANTS=1
for arg in "$@"; do
  case "$arg" in
    --no-mutants) MUTANTS=0 ;;
    *) echo "unknown argument: $arg" >&2; exit 2 ;;
  esac
done

OUT=out/proofs
CLEVER=.lake/build/bin/clever
mkdir -p "$OUT"

if [[ "${SKIP_BUILD:-0}" != 1 ]]; then
  echo "== lake build clever"
  lake build clever 2>&1 | tail -n 1
fi

field() { sed -n '/^\/\/ BEGIN FIELD$/,/^\/\/ END FIELD$/p' "$1"; }

echo "== field code matches examples/goldilocks.clvr"
if ! diff <(field examples/goldilocks.clvr) <(field examples/goldilocks_laws.clvr) >/dev/null; then
  echo "FAIL: the FIELD block of examples/goldilocks_laws.clvr differs from examples/goldilocks.clvr:"
  diff <(field examples/goldilocks.clvr) <(field examples/goldilocks_laws.clvr) || true
  exit 1
fi
[[ -n "$(field examples/goldilocks_laws.clvr)" ]] || { echo "FAIL: no FIELD block"; exit 1; }
echo "ok"

check_model() {
  # check_model SRC NAME: model check, PROOF_STATUS rows, axiom audit, mutants (array `mutants`)
  local SRC=$1 NAME=$2
  local MODEL=$OUT/$NAME.lean
  echo "== clever lean $SRC -> $MODEL"
  "$CLEVER" check "$SRC"
  "$CLEVER" lean "$SRC" -o "$MODEL"

  ns=$(grep -m1 '^namespace ' "$MODEL" | awk '{print $2}')
  laws=$(grep -E '^theorem [^ ]+ : [^ ]+\.stmt :=' "$MODEL" | awk '{print $2}')
  unproved=$(sed -n 's/^  Functions: .*unproved laws (by sorry): \(.*\)$/\1/p' "$MODEL" \
    | tr -d ' ' | tr ',' '\n' | grep -v '^none$' | sort || true)

  echo "== lake env lean $MODEL"
  start=$(date +%s)
  if ! out=$(lake env lean "$MODEL" 2>&1); then
    echo "$out"; echo "FAIL: the model does not check"; exit 1
  fi
  if grep -q 'error' <<<"$out"; then echo "$out"; echo "FAIL: errors in the model"; exit 1; fi
  echo "ok ($(( $(date +%s) - start ))s, $(wc -w <<<"$laws" | tr -d ' ') laws)"

  echo "== docs/guides/PROOF_STATUS.md agrees with the model"
  # rows of the table in the "## `<SRC>` ..." section only
  rows=$(awk -v h="## \`$SRC\`" '/^## /{on = (index($0, h) == 1)} on' docs/guides/PROOF_STATUS.md \
    | grep -E '^\| `[A-Za-z0-9_]+` \|' || true)
  # **kernel** laws (Clever proofs, SPEC-v3 §9) are the axioms `kernel.L` of the Lean model, not `sorry`
  status_sorry=$(awk -F'|' '$3 ~ /\*\*sorry\*\*/ {print $2}' <<<"$rows" | tr -d ' `' | sort || true)
  status_kernel=$(awk -F'|' '$3 ~ /\*\*kernel\*\*/ {print $2}' <<<"$rows" | tr -d ' `' | sort || true)
  status_all=$(awk -F'|' '{print $2}' <<<"$rows" | tr -d ' `')
  missing=0
  for l in $laws; do
    grep -qx "$l" <<<"$status_all" || { echo "FAIL: law $l has no row in docs/guides/PROOF_STATUS.md"; missing=1; }
  done
  [[ $missing -eq 0 ]] || exit 1
  if [[ "$unproved" != "$status_sorry" ]]; then
    echo "FAIL: laws proved by sorry in the model: [$(echo $unproved)]"
    echo "      laws marked **sorry** in docs/guides/PROOF_STATUS.md: [$(echo $status_sorry)]"
    exit 1
  fi
  echo "ok (sorry: [$(echo $unproved)])"

  echo "== clever prove: the **kernel** rows are proven by the Clever kernel"
  pout=$("$CLEVER" prove "$SRC" -o "$OUT/$NAME.proofs.json" --cache "$OUT/cache-$NAME" || true)
  got_kernel=$(sed -n 's/^proven (clever kernel)  \([A-Za-z0-9_]*\) .*/\1/p' <<<"$pout" | sort || true)
  if [[ "$got_kernel" != "$status_kernel" ]]; then
    echo "$pout"
    echo "FAIL: proven by the Clever kernel: [$(echo $got_kernel)]"
    echo "      marked **kernel** in docs/guides/PROOF_STATUS.md: [$(echo $status_kernel)]"
    exit 1
  fi
  echo "ok (kernel: [$(echo $got_kernel)])"

  echo "== axiom audit"
  audit=${MODEL%.lean}Axioms.lean
  cp "$MODEL" "$audit"
  for l in $laws; do echo "#print axioms $ns.$l" >>"$audit"; done
  aout=$(lake env lean "$audit" 2>&1 | tr -d '\n' | sed "s/'$ns\./\n/g" | sed 1d)
  bad=0
  while IFS= read -r line; do
    name=${line%%\'*}
    axs=$(sed -n 's/.*depends on axioms: \[\(.*\)\].*/\1/p' <<<"$line" | tr -d ' ')
    [[ -z "$axs" ]] && axs="(none)"
    # a law may use a **kernel** law (SPEC-v3 §9.3): its axiom `kernel.L`, L a **kernel** row
    kax=$(tr ',' '\n' <<<"$axs" | sed -n "s/^$ns\.kernel\.//p" || true)
    for k in $kax; do grep -qx "$k" <<<"$status_kernel" || kax_bad=1; done
    extra=$(tr ',' '\n' <<<"$axs" | grep -vxE 'propext|Classical\.choice|Quot\.sound|\(none\)' \
      | grep -v "^$ns\.kernel\." || true)
    [[ "${kax_bad:-0}" -eq 1 ]] && extra="$extra kernel axiom of a law not marked **kernel**"
    kax_bad=0
    if grep -qx "$name" <<<"$unproved"; then
      printf '  %-16s sorry (listed in docs/guides/PROOF_STATUS.md)\n' "$name"
    elif [[ -n "$extra" ]]; then
      printf '  %-16s EXTRA AXIOMS: %s\n' "$name" "$(echo $extra)"; bad=1
    else
      printf '  %-16s %s\n' "$name" "$axs"
    fi
  done <<<"$aout"
  [[ $bad -eq 0 ]] || { echo "FAIL: a proved law depends on an unexpected axiom"; exit 1; }
  echo "ok"

  if [[ $MUTANTS -eq 1 ]]; then
    echo "== mutants (each must break a proof)"
    # "<description>|<exact line in the FIELD block>|<replacement line>"
    mfail=0
    i=0
    for m in "${mutants[@]}"; do
      i=$((i + 1))
      IFS='|' read -r desc from to <<<"$m"
      # the mutant sits in a copy of its package (SPEC-v3 §8.1: clever.toml and the other files)
      mdir=$OUT/$NAME-mutant$i
      rm -rf "$mdir"; mkdir -p "$mdir"
      cp "$(dirname "$SRC")"/clever.toml "$(dirname "$SRC")"/*.clvr "$mdir"/
      mclv=$mdir/$(basename "$SRC")
      python3 - "$SRC" "$mclv" "$from" "$to" <<'EOF'
import sys
src, dst, old, new = sys.argv[1:]
text = open(src).read()
if text.count(old + "\n") != 1:
    sys.exit(f"mutant pattern not found exactly once: {old!r}")
open(dst, "w").write(text.replace(old + "\n", new + "\n"))
EOF
      "$CLEVER" lean "$mclv" -o "$OUT/${NAME}Mutant$i.lean" >/dev/null
      # the kernel laws first: a mutant they catch needs no Lean run
      kfail=""
      if [[ -n "$status_kernel" ]]; then
        kfail=$("$CLEVER" prove "$mclv" -o "$OUT/${NAME}Mutant$i.proofs.json" --cache "$OUT/cache-${NAME}Mutant$i" \
          | sed -n 's/^FAILED *\([A-Za-z0-9_.]*\) .*/\1/p' | grep -xF "$status_kernel" | head -1 || true)
      fi
      if [[ -n "$kfail" ]]; then
        printf '  %-28s killed (first failing law: %s)\n' "$desc" "$kfail"
      elif mout=$(lake env lean "$OUT/${NAME}Mutant$i.lean" 2>&1) && ! grep -q 'error' <<<"$mout"; then
        printf '  %-28s SURVIVED (no law caught it)\n' "$desc"; mfail=1
      else
        broke=$(grep -oE "${NAME}Mutant$i.lean:[0-9]+" <<<"$mout" | head -1 | cut -d: -f2)
        thm=$(awk -v n="${broke:-0}" 'NR<=n && /^theorem /{t=$2} END{print t}' "$OUT/${NAME}Mutant$i.lean")
        printf '  %-28s killed (first failing law: %s)\n' "$desc" "${thm:-?}"
      fi
    done
    [[ $mfail -eq 0 ]] || { echo "FAIL: a mutant survived"; exit 1; }
    echo "ok"
  fi
}

mutants=(
  "canon keeps p itself|fun canon(x: U64): U64 = if (x >= P) { x - P } else { x }|fun canon(x: U64): U64 = if (x > P) { x - P } else { x }"
  "add carry off by one|    s + EPSILON|    s + EPSILON + 1"
  "sub borrow off by one|    d - EPSILON|    d - EPSILON + 1"
  "reduce128 drops 2^96 term|  var t0 = lo -% hiHi|  var t0 = lo"
)
check_model examples/goldilocks_laws.clvr GoldilocksLaws

mutants=(
  "canon keeps p itself|fun canon(x: U64): U64 = if (x >= P) { x - P } else { x }|fun canon(x: U64): U64 = if (x > P) { x - P } else { x }"
  "addRaw drops 2nd carry|  t +% ((t < s).toU64() *% EPSILON)|  t"
  "reduceRaw drops borrow fix|  val t = t0 -% ((lo < hiHi).toU64() *% EPSILON)|  val t = t0"
  "reduceRaw drops 2^96 term|  val t0 = lo -% hiHi|  val t0 = lo"
  "exp7Raw computes x^6|  mulRaw(x3, x4)|  mulRaw(x2, x4)"
  "reduceSmall drops carry|  val t2 = lo +% t1|  val t2 = lo"
  "M4 coefficient wrong|  val t01123 = t0123 +% a1|  val t01123 = t0123 +% a2"
  "external lane 4 column|  s[4] = extLane(b1.y0, c0, a[4])|  s[4] = extLane(b1.y0, c1, a[4])"
  "internal base misses y|  val base = rest +% y.toU128()|  val base = rest"
)
check_model examples/poseidon2_lazy.clvr Poseidon2Lazy

# ---- compiler proofs: the U128 -> U64-pair rewrites of Clever/Flow/Legalize.lean, and the
# limb rewrite against CallSem (Clever/Flow/LegalizeSound.lean) ----
echo "== lake build Clever.Flow.LegalizeProofs Clever.Flow.LegalizeSound"
lake build Clever.Flow.LegalizeProofs Clever.Flow.LegalizeSound 2>&1 | tail -n 1
echo "== axiom audit (proofs/legalize_audit.lean)"
if ! aout=$(lake env lean --run proofs/legalize_audit.lean 2>&1); then
  echo "$aout"; echo "FAIL: a legalization theorem is missing or depends on an unexpected axiom"; exit 1
fi
grep -E '_correct|theorems$' <<<"$aout" | awk '!seen[$0]++'  # once (elaboration and main both print)
echo "ok"
# ---- compiler proofs: Core -> Flow lowering against CoreSem (Clever/Flow/LowerSound.lean) ----
echo "== lake build Clever.Flow.LowerSound"
lake build Clever.Flow.LowerSound 2>&1 | tail -n 1
echo "== axiom audit (proofs/lower_audit.lean)"
if ! wout=$(lake env lean --run proofs/lower_audit.lean 2>&1); then
  echo "$wout"; echo "FAIL: a lowering theorem is missing or depends on an unexpected axiom"; exit 1
fi
grep -E 'theorems$' <<<"$wout" | tail -n 1
echo "ok"
# ---- the fast interpreter's word paths = the Nat specification (SPEC-v3 §6.11) ----
echo "== lake build Clever.Flow.InterpFastProofs"
lake build Clever.Flow.InterpFastProofs 2>&1 | tail -n 1
echo "== axiom audit (proofs/interpfast_audit.lean)"
if ! fout=$(lake env lean --run proofs/interpfast_audit.lean 2>&1); then
  echo "$fout"; echo "FAIL: a fast-interpreter theorem is missing or depends on an unexpected axiom"; exit 1
fi
grep -E 'theorems$' <<<"$fout"
echo "ok"
# ---- the Map/Set model and its laws (SPEC-v3 §2.9, §2.10) ----
echo "== lake build Clever.Model.Map"
lake build Clever.Model.Map 2>&1 | tail -n 1
echo "== axiom audit (proofs/map_model_audit.lean)"
if ! mout=$(lake env lean --run proofs/map_model_audit.lean 2>&1); then
  echo "$mout"; echo "FAIL: a map-model theorem is missing or depends on an unexpected axiom"; exit 1
fi
grep -E 'theorems$' <<<"$mout"
echo "ok"
if [[ $MUTANTS -eq 1 ]]; then
  echo "== mutants of Clever/Flow/LegalizeLimb.lean (each must break a proof)"
  # The proofs are checked against a mutated copy of the definitions the compiler runs:
  # one file = the mutated LegalizeLimb.lean followed by LegalizeProofs.lean.
  lmutants=(
    "pairAdd carry is <=|  let c ← o.ult lo a.1|  let c ← o.ule lo a.1"
    "pairSub borrow reversed|  let bw ← o.ult a.1 b.1|  let bw ← o.ult b.1 a.1"
    "pairMul drops a cross term|  let hi ← o.add s y|  let hi ← o.add s x"
    "mulhiShort adds unmasked t|  let u ← o.add lh tl|  let u ← o.add lh t"
    "mulhiSum drops a high half|  let r1 ← o.add r0 hlh|  let r1 ← o.add r0 lhh"
    "pairShift shifts by n|          let h2 ← o.lshr a.1 s|          let h2 ← o.lshr a.1 n"
    "pairLess uses and|  o.bor hl (← o.band he ll)|  o.band hl (← o.band he ll)"
  )
  mfail=0
  i=0
  for m in "${lmutants[@]}"; do
    i=$((i + 1))
    IFS='|' read -r desc from to <<<"$m"
    mfile=$OUT/LegalizeMutant$i.lean
    python3 - "$mfile" "$from" "$to" <<'EOF'
import sys
dst, old, new = sys.argv[1:]
limb = open("Clever/Flow/LegalizeLimb.lean").read()
proofs = open("Clever/Flow/LegalizeProofs.lean").read()
if limb.count(old + "\n") != 1:
    sys.exit(f"mutant pattern not found exactly once: {old!r}")
limb = limb.replace(old + "\n", new + "\n")
body = "\n".join(l for l in proofs.split("\n") if not l.startswith("import "))
open(dst, "w").write("import Clever.Flow.Interp\n" + limb + "\n" + body)
EOF
    if mout=$(lake env lean "$mfile" 2>&1) && ! grep -q 'error' <<<"$mout"; then
      printf '  %-28s SURVIVED (no theorem caught it)\n' "$desc"; mfail=1
    else
      broke=$(grep -oE "LegalizeMutant$i.lean:[0-9]+:[0-9]+: error" <<<"$mout" | head -1 | cut -d: -f2)
      thm=$(awk -v n="${broke:-0}" 'NR<=n && /^theorem /{t=$2} END{print t}' "$mfile")
      printf '  %-28s killed (first failing theorem: %s)\n' "$desc" "${thm:-?}"
    fi
  done
  [[ $mfail -eq 0 ]] || { echo "FAIL: a mutant survived"; exit 1; }
  echo "ok"
fi

# ---- compiler proofs: the certificate checker and fact rules of the linear engine ----
echo "== axiom audit (proofs/linear_audit.lean)"
lake build Clever.Flow.Linear.CertProofs Clever.Flow.Linear.Lemmas 2>&1 | tail -n 1
if ! lout=$(lake env lean --run proofs/linear_audit.lean 2>&1); then
  echo "$lout"; echo "FAIL: a linear-engine theorem is missing or depends on an unexpected axiom"; exit 1
fi
grep -E 'theorems$' <<<"$lout"
echo "ok"

# ---- compiler proofs: the translation validator's value rules (SPEC-v3 §6.12) ----
echo "== axiom audit (proofs/validate_audit.lean)"
lake build Clever.Flow.ValidateProofs Clever.Prim.BoundsProofs 2>&1 | tail -n 1
if ! vout=$(lake env lean --run proofs/validate_audit.lean 2>&1); then
  echo "$vout"; echo "FAIL: a validator theorem is missing or depends on an unexpected axiom"; exit 1
fi
grep -E 'theorems$' <<<"$vout"
echo "ok"

# ---- compiler proofs: the scheduler's validator is sound (SPEC-v2 §6.2) ----
echo "== axiom audit (proofs/sched_audit.lean)"
lake build Clever.Flow.SchedProofs 2>&1 | tail -n 1
if ! sout=$(lake env lean --run proofs/sched_audit.lean 2>&1); then
  echo "$sout"; echo "FAIL: a scheduler-validator theorem is missing, a definition is partial, or one depends on an unexpected axiom"; exit 1
fi
grep -E 'theorems' <<<"$sout"
echo "ok"

# ---- compiler proofs: Elab's range analysis deletes only checks that cannot fail ----
echo "== axiom audit (proofs/range_audit.lean)"
lake build Clever.Core.RangeProofs 2>&1 | tail -n 1
if ! rout=$(lake env lean --run proofs/range_audit.lean 2>&1); then
  echo "$rout"; echo "FAIL: a range-analysis theorem is missing, rangeOf is partial, or one depends on an unexpected axiom"; exit 1
fi
grep -E 'theorems' <<<"$rout"
echo "ok"

# lib/crypto: statuses through `clever prove` (kernel + axiom audit) and its own mutants
echo "== lib/crypto laws (tests/crypto/sha2_proofs.py)"
if [[ $MUTANTS -eq 1 ]]; then
  python3 tests/crypto/sha2_proofs.py
else
  python3 tests/crypto/sha2_proofs.py --no-mutants
fi

# Eq.lawful and the Eq laws of derived impls (SPEC-v3 §3.4), with mutants of a hand-written impl
echo "== Eq.lawful (proofs/eq_lawful.py)"
if [[ $MUTANTS -eq 1 ]]; then
  python3 proofs/eq_lawful.py
else
  python3 proofs/eq_lawful.py --no-mutants
fi

# ---- Gate 0: the metatheory model of the fragment rules and of acceleration (docs/spec/GATE0.md) ----
echo "== Gate 0 metatheory model (proofs/gate0/check.sh)"
if [[ $MUTANTS -eq 1 ]]; then
  proofs/gate0/check.sh
else
  proofs/gate0/check.sh --no-mutants
fi

echo "ALL OK"
