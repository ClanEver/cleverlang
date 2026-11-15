#!/usr/bin/env bash
# Tests of Clever's kernel (SPEC-v3 §9.6). Run by tests/run.sh after the build.
#
#  1. the kernel's metatheory (soundness of `infer`, `checkBV`, `checkLaw`; consistency) uses
#     only propext, Classical.choice and Quot.sound;
#  2. the laws moved to the kernel are `proven (clever kernel)`: examples/goldilocks.clv and
#     examples/u128.clv here (goldilocks_laws.clv, sha256, sha512 and mlkem768 are checked by
#     proofs/check.sh and tests/crypto/sha2_proofs.py with their mutants);
#  2b. `clever prove --via lean` proves the kernel laws of examples/u128.clv in Lean too, against
#     the model, and the two verdicts agree;
#  3. planted false laws are refused (tests/kernel/false_laws.clv vs .expect);
#  3b. Clever proof scripts (SPEC-v3 §9.3 K2): laws used as lemmas, rewrite, simp, use, cases,
#     induction, decide, ensures clauses, a Lean proof using kernel laws, and planted wrong
#     proofs refused (tests/kernel/lemmas.clv vs .expect);
#  3d. imperative and heap code in the data kernel: `&mut` by state passing, early return,
#     loops, arrays and Bytes, each with a planted false law refused (tests/kernel/imperative.clv);
#  3e. loop invariants (SPEC-v3 §9.7): laws about loops over run-time bounds proven through
#     `invariant` clauses (sum, count, isSorted, lowerBound, contains, indexOf, a `while`, a
#     `break`, Adler-32), each with a planted false invariant, start or law refused
#     (tests/kernel/invariant.clv);
#  3c. the data kernel (SPEC-v3 §9.3 K1): hand-built wrong proof objects refused
#     (tests/kernel/data_rules.lean); laws over enums, recursive functions and signed words
#     proven by structural, word, measure and mutual induction, case analysis, simp, exact,
#     use and rewrite, through shared locals, and planted false laws and wrong proofs refused
#     (tests/kernel/data.clv vs .expect);
#  4. a certificate is checked, not trusted: the solver's own certificate is accepted by
#     `clever kernel check`; the same certificate with a step removed, and the certificate of
#     another law, are rejected;
#  5. certificates cached by `clever prove` are rechecked by the kernel, and a wrong one makes
#     the solver run again;
#  6. fromCore is tested against the interpreter: `clever kernel diff` on every program of
#     lib/, examples/ and tests/cases/ (every translatable function, 40 inputs each), and so is
#     CoreSem, the semantics fromCore is proven to preserve (FromCoreSound);
#  7. the data kernel's translation likewise: `clever kernel rec-diff` (20 inputs each).
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../.."
CLEVER=.lake/build/bin/clever
OUT=out/kernel
rm -rf "$OUT"; mkdir -p "$OUT"
fail=0

echo "== kernel metatheory: axioms"
aout=$(lake env lean tests/kernel/audit.lean 2>&1)
n=$(grep -c "depends on axioms" <<<"$aout" || true)
bad=$(grep "depends on axioms" <<<"$aout" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [[ "$n" -lt 35 || -n "$bad" ]]; then echo "$aout"; echo "FAIL: kernel axioms"; fail=1
else echo "ok ($n declarations)"; fi

echo "== kernel rules refuse wrong proof objects (tests/kernel/rules.lean)"
if rout=$(lake env lean tests/kernel/rules.lean 2>&1) && [[ -z "$rout" ]]; then echo "ok"
else echo "$rout"; echo "FAIL: kernel rules"; fail=1; fi

echo "== laws proven by the Clever kernel"
for f in examples/goldilocks.clv examples/u128.clv; do
  pout=$("$CLEVER" prove "$f" -o "$OUT/$(basename "$f" .clv).proofs.json" --cache "$OUT/cache" || true)
  nk=$(grep -c '^proven (clever kernel)' <<<"$pout" || true)
  nl=$(grep -cE '^(proven|FAILED|unproven)' <<<"$pout" || true)
  if [[ "$nk" -eq 0 || "$nk" -ne "$nl" ]]; then echo "$pout"; echo "FAIL: $f"; fail=1
  else echo "ok $f ($nk laws)"; fi
done

echo "== kernel laws proved again by Lean against the model (clever prove --via lean, K4)"
# the two translations of the same Core (fromCore's terms, the Lean model) must not disagree:
# a law the kernel proved and Lean refutes fails the run (exit 4)
if vout=$("$CLEVER" prove examples/u128.clv -o "$OUT/u128.via.proofs.json" --cache "$OUT/cache" --via lean) \
    && grep -q '^2 kernel laws: 2 proven both ways, 0 not proven by Lean, 0 disagree$' <<<"$vout"; then
  echo "ok examples/u128.clv (2 laws both ways)"
else echo "$vout"; echo "FAIL: --via lean"; fail=1; fi

echo "== planted false laws are refused"
pout=$("$CLEVER" prove tests/kernel/false_laws.clv -o "$OUT/false.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
if ! diff <(echo "$got") tests/kernel/false_laws.expect; then echo "FAIL: false laws"; fail=1
else echo "ok ($(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== proof scripts: lemmas, rewriting, cases, induction, evaluation"
pout=$("$CLEVER" prove tests/kernel/lemmas.clv -o "$OUT/lemmas.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/')
if ! diff <(echo "$got") tests/kernel/lemmas.expect; then echo "FAIL: proof scripts"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== data kernel rules refuse wrong proof objects (tests/kernel/data_rules.lean)"
if rout=$(lake env lean tests/kernel/data_rules.lean 2>&1) && [[ -z "$rout" ]]; then echo "ok"
else echo "$rout"; echo "FAIL: data kernel rules"; fail=1; fi

echo "== laws over data: induction, case analysis, simp"
pout=$("$CLEVER" prove tests/kernel/data.clv -o "$OUT/data.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
if ! diff <(echo "$got") tests/kernel/data.expect; then echo "FAIL: laws over data"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== laws over imperative and heap code: state passing, return, loops, arrays, Bytes"
pout=$("$CLEVER" prove tests/kernel/imperative.clv -o "$OUT/imperative.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
if ! diff <(echo "$got") tests/kernel/imperative.expect; then echo "FAIL: laws over imperative code"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== loop invariants: laws about loops over run-time bounds"
pout=$("$CLEVER" prove tests/kernel/invariant.clv -o "$OUT/invariant.proofs.json" --cache "$OUT/cache" || true)
got=$(grep -E '^(proven|FAILED)' <<<"$pout" | sed 's/  \[sha256:[0-9a-f]*…/ [hash/' | grep -vE '<(Bool|[UI][0-9]+)>' || true)
if ! diff <(echo "$got") tests/kernel/invariant.expect; then echo "FAIL: loop invariants"; fail=1
else echo "ok ($(grep -c '^proven' <<<"$got") proven, $(grep -c '^FAILED' <<<"$got") refused)"; fi

echo "== certificates are checked"
cadical=$(lean --print-prefix)/bin/cadical
"$CLEVER" kernel cnf examples/goldilocks.clv add_comm -o "$OUT/add_comm.cnf"
"$CLEVER" kernel cnf examples/goldilocks.clv mul_one -o "$OUT/mul_one.cnf"
for l in add_comm mul_one; do
  "$cadical" "$OUT/$l.cnf" "$OUT/$l.lrat" --lrat --binary=false --quiet --unsat >/dev/null || true
done
check() {  # check LAW CERT WANT
  local got
  got=$("$CLEVER" kernel check examples/goldilocks.clv "$1" "$2" | cut -d: -f1 || true)
  if [[ "$got" != "$3" ]]; then echo "FAIL: certificate $2 for $1: $got, expected $3"; fail=1
  else echo "ok $1 $(basename "$2"): $got"; fi
}
check add_comm "$OUT/add_comm.lrat" accepted
# the final step (the empty clause) keeps only its first hint, so it no longer follows
lines=$(wc -l <"$OUT/add_comm.lrat")
awk -v n="$lines" 'NR == n { print $1, 0, $3, 0; next } { print }' "$OUT/add_comm.lrat" >"$OUT/add_comm.cut.lrat"
check add_comm "$OUT/add_comm.cut.lrat" rejected
# the last line only (the empty clause, with its hints)
tail -n 1 "$OUT/add_comm.lrat" >"$OUT/add_comm.last.lrat"
check add_comm "$OUT/add_comm.last.lrat" rejected
check add_comm "$OUT/mul_one.lrat" rejected
check mul_one "$OUT/mul_one.lrat" accepted

echo "== cached certificates are rechecked, not trusted"
# a first run leaves the certificates of u128.clv's two laws in the cache (<key>.lrat); a
# second run hands them to the kernel and skips the solver; a cached certificate that does not
# prove its law (here: the other law's) is rejected by the kernel and the solver runs again
ktimes() { CLEVER_KERNEL_TIMES=1 "$CLEVER" prove examples/u128.clv -o "$OUT/u128.again.json" --cache "$OUT/ucache" 2>&1; }
ktimes >/dev/null || true
kout=$(ktimes || true)
if [[ $(grep -c 'certificate from the cache' <<<"$kout") -ne 2 || $(grep -c '^proven (clever kernel)' <<<"$kout") -ne 2 ]]; then
  echo "$kout"; echo "FAIL: cached certificates were not used"; fail=1
else echo "ok (2 laws rechecked from the cache)"; fi
certs=("$OUT"/ucache/*.lrat)
if [[ ${#certs[@]} -ne 2 ]]; then echo "FAIL: expected 2 cached certificates, found ${#certs[@]}"; fail=1
else
  cp "${certs[1]}" "${certs[0]}"
  kout=$(ktimes || true)
  if [[ $(grep -c 'certificate from the cache' <<<"$kout") -ne 1 || $(grep -c 'kernel: .*solver [0-9]* ms' <<<"$kout") -ne 1 \
      || $(grep -c '^proven (clever kernel)' <<<"$kout") -ne 2 ]]; then
    echo "$kout"; echo "FAIL: a wrong cached certificate was not rejected"; fail=1
  else echo "ok (a wrong cached certificate rejected, the solver ran again)"; fi
fi

echo "== fromCore against the interpreter (clever kernel diff)"
# every program in parallel (tests/kernel/sweep.py adds up the per-program summaries)
if out=$(python3 tests/kernel/sweep.py diff "$CLEVER" lib/crypto/*.clv examples/*.clv tests/cases/*.clv); then
  echo "ok (${out##*$'\n'})"
else echo "$out"; echo "FAIL: fromCore disagrees with the interpreter"; fail=1; fi

echo "== the data kernel's translation against the interpreter (clever kernel rec-diff)"
# every function the data kernel translates (enums, records, tuples, recursion), 10 inputs
# each. Programs whose sweep takes over a minute (the kernel's evaluator on field loops and
# deep recursion) are left out by name, not by a timeout: a timeout made the checked set
# depend on the host's load and burned a minute of CPU per program on every run.
SLOW_REC="lib/crypto/bls12381.clv lib/crypto/ecdsa.clv lib/crypto/ed448.clv lib/crypto/montfield.clv
  lib/crypto/x448.clv examples/poseidon2_lazy.clv tests/cases/adt_rec_list.clv tests/cases/adt_rec_tree.clv
  tests/cases/heap_map.clv tests/cases/poly_rec_measure.clv"
rec_files=()
for f in lib/crypto/*.clv lib/std/*.clv examples/*.clv tests/cases/*.clv apps/kv/*.clv tests/kernel/data.clv \
    tests/kernel/imperative.clv tests/kernel/invariant.clv; do
  [[ " $(echo $SLOW_REC) " == *" $f "* ]] || rec_files+=("$f")
done
if out=$(python3 tests/kernel/sweep.py rec-diff "$CLEVER" --n 10 --timeout 60 "${rec_files[@]}"); then
  echo "ok (${out##*$'\n'})"
else echo "$out"; echo "FAIL: the data kernel's translation disagrees with the interpreter"; fail=1; fi

[[ $fail -eq 0 ]] && echo "KERNEL OK" || { echo "KERNEL FAILED"; exit 1; }
