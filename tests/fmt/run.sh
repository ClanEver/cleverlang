#!/usr/bin/env bash
# `clever fmt` (SPEC-v3 §7.5):
#  1. every .clvr/.clvs in the repository is formatted (`clever fmt --check`), except the
#     golden inputs tests/fmt/cases/*.in.clvr and the
#     programs that do not lex, or whose syntax errors leave brackets unbalanced (listed in
#     tests/fmt/unlexable.txt);
#  2. the golden cases tests/fmt/cases/NAME.in.clvr format to NAME.out.clvr (regression
#     goldens, checked by hand when recorded), NAME.out.clvr is a fixed point, and the two
#     have the same Lean model (the text every proof key hashes, SPEC-v1 §11.4);
#  3. for every formatted file x and two seeds, fmt(perturb(x)) == x (tests/fmt/perturb.py
#     scrambles indentation and spacing only).
# `clever fmt` itself refuses to print a result whose tokens differ from the input's, or
# that has a new line break where the parser does not ignore one (Clever/Fmt/Format.lean).
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# (a `while read` loop rather than `mapfile`, which the macOS bash 3.2 does not have)
files=()
while IFS= read -r f; do files+=("$f"); done < <(git ls-files '*.clvr' '*.clvs' \
  | grep -vxF -f tests/fmt/unlexable.txt | grep -v '^tests/fmt/cases/.*\.in\.clvr$')
[[ ${#files[@]} -gt 0 ]] || { echo "fmt: no files to check"; exit 1; }
"$C" fmt --check "${files[@]}"

for in in tests/fmt/cases/*.in.clvr; do
  out=${in%.in.clvr}.out.clvr
  "$C" fmt --stdout "$in" | diff -u "$out" - || { echo "fmt: $in does not format to $out"; exit 1; }
  "$C" fmt --check "$out"
  diff <("$C" lean "$in") <("$C" lean "$out") >/dev/null \
    || { echo "fmt: the Lean model of $in changed"; exit 1; }
done

n=0
for f in "${files[@]}"; do
  for seed in 1 2; do
    python3 tests/fmt/perturb.py "$seed" < "$f" > "$tmp/p.clvr"
    "$C" fmt --stdout "$tmp/p.clvr" > "$tmp/q.clvr" || { echo "fmt failed on perturbed $f"; exit 1; }
    cmp -s "$f" "$tmp/q.clvr" \
      || { echo "fmt: perturbed $f (seed $seed) does not format back"; diff "$f" "$tmp/q.clvr" | head; exit 1; }
    n=$((n + 1))
  done
done
echo "fmt: ${#files[@]} files formatted; $n perturbed copies format back; goldens pass"
