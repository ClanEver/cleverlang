#!/usr/bin/env bash
# Deterministic simulation testing (SPEC-v3 §10.6): `clever sim` finds the planted
# interleaving bug of tests/sim/bank.clv within 1,000 seeds, the seed it prints replays the
# failure on the interpreter and natively (`clever c --seed S`), the atomic version passes
# every seed, and tests/sim/check.py checks schedule independence of the conc_* cases and
# that the interpreter, C and wasm agree seed by seed.
#
#   tests/sim/run.sh      (needs lake build; CC, default clang)
set -euo pipefail
cd "$(dirname "$0")/../.."
CC=${CC:-clang}
B=.lake/build/bin/clever
OUT=out/sim
mkdir -p "$OUT"
fail=0

if out=$($B sim tests/sim/bank.clv --entry racy 10 --seeds 1000); then
  echo "FAIL bank racy: clever sim found no failing seed: $out"; fail=1
else
  seed=$(sed -n 's/^seed \([0-9]*\):.*/\1/p' <<<"$out")
  got=$($B run tests/sim/bank.clv racy 10 --seed "$seed" || true)
  if [[ $got != "trap: precondition failed" ]]; then
    echo "FAIL bank racy: seed $seed does not replay on the interpreter: $got"; fail=1
  fi
  $B c tests/sim/bank.clv --seed "$seed" -o "$OUT/bank_bad.c"
  $B c tests/sim/bank.clv --seed 0 -o "$OUT/bank_ok.c"
  printf '#include <stdint.h>\n#include <stdio.h>\nuint64_t racy(uint64_t);\nint main(void) { printf("%%llu\\n", (unsigned long long)racy(10)); return 0; }\n' > "$OUT/bank_main.c"
  $CC -std=c11 -O2 -w "$OUT/bank_bad.c" "$OUT/bank_main.c" -o "$OUT/bank_bad"
  $CC -std=c11 -O2 -w "$OUT/bank_ok.c" "$OUT/bank_main.c" -o "$OUT/bank_ok"
  if bash -c '"$0" >/dev/null 2>&1' "$OUT/bank_bad" 2>/dev/null; then
    echo "FAIL bank racy: seed $seed does not trap natively"; fail=1
  fi
  if [[ $($B run tests/sim/bank.clv racy 10 --seed 0) != 100 || $("$OUT/bank_ok") != 100 ]]; then
    echo "FAIL bank racy: seed 0 should conserve the total on the interpreter and natively"; fail=1
  fi
  echo "ok   bank racy: clever sim finds seed $seed; it replays on the interpreter and natively"
fi
out=$($B sim tests/sim/bank.clv --entry atomic 10 --seeds 1000) || { echo "FAIL bank atomic: $out"; fail=1; }
[[ $out == "1000 seeds passed (1 distinct result)" ]] || { echo "FAIL bank atomic: $out"; fail=1; }
echo "ok   bank atomic: $out"
python3 tests/sim/check.py "$B" "$OUT" || fail=1

# parallel `let` (SPEC-v3 §10.4) on the `par for` pool under ThreadSanitizer: the components
# run on several workers and must not race (pthread pool, as in tests/par/run.sh)
export TSAN_OPTIONS="halt_on_error=1 exitcode=66"
$B c tests/cases/conc_parlet.clv -o "$OUT/parlet.c"
cat > "$OUT/parlet_main.c" <<'C'
#include <stdint.h>
#include <stdio.h>
uint64_t two(uint64_t, uint64_t);
uint64_t aggr(uint64_t);
uint64_t recs(uint64_t, uint64_t);
int main(void) {
  uint64_t s = 0;
  for (uint64_t i = 0; i < 2000; i++) s += two(i, i + 1) + aggr(i) + recs(i, 3);
  printf("%llu\n", (unsigned long long)s);
  return 0;
}
C
want=$(python3 -c '
s = 0
for i in range(2000):
    t = [i, i + 1, i + 2, i + 3]
    s += i * i + (i + 1) ** 2 + sum(t) + t[1] + i * 3 + 7 + i * 100 + 30 + 4 + i
print(s % 2**64)')
for b in "pthread|-O2 -DCLEVER_RT_FORCE_PTHREAD" "pthread-tsan|-O1 -g -fsanitize=thread -DCLEVER_RT_FORCE_PTHREAD"; do
  name=${b%%|*}
  read -r -a flags <<<"${b#*|}"
  $CC -std=c11 -w "${flags[@]}" "$OUT/parlet.c" "$OUT/parlet_main.c" runtime/clever_rt.c -o "$OUT/parlet_$name" -lpthread
  for threads in 1 4 16; do
    if ! got=$(CLEVER_THREADS=$threads "$OUT/parlet_$name" 2>&1) || [[ $got != "$want" ]]; then
      echo "FAIL parallel let ($name, CLEVER_THREADS=$threads): got $got, want $want"; fail=1
    fi
  done
  echo "ok   parallel let ($name): 2,000 calls of three exports, 1, 4 and 16 threads"
done
[[ $fail -eq 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
