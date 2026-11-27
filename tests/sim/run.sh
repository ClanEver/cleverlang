#!/usr/bin/env bash
# Deterministic simulation testing (SPEC-v3 §10.6): `clever sim` finds the planted
# interleaving bug of tests/sim/bank.clvr within 1,000 seeds, the seed it prints replays the
# failure on the interpreter and natively (`clever c --seed S`), the atomic version passes
# every seed, and tests/sim/check.py checks schedule independence of the conc_* cases and
# that the interpreter, C and wasm agree seed by seed; then the native multi-core task
# executor (SPEC-v3 §10.11) against the interpreter, with and without ThreadSanitizer.
#
#   tests/sim/run.sh      (needs lake build; CC, default clang)
set -euo pipefail
cd "$(dirname "$0")/../.."
CC=${CC:-clang}
B=.lake/build/bin/clever
OUT=out/sim
mkdir -p "$OUT"
fail=0

if out=$($B sim tests/sim/bank.clvr --entry racy 10 --seeds 1000); then
  echo "FAIL bank racy: clever sim found no failing seed: $out"; fail=1
else
  seed=$(sed -n 's/^seed \([0-9]*\):.*/\1/p' <<<"$out")
  got=$($B run tests/sim/bank.clvr racy 10 --seed "$seed" || true)
  if [[ $got != "trap: precondition failed" ]]; then
    echo "FAIL bank racy: seed $seed does not replay on the interpreter: $got"; fail=1
  fi
  $B c tests/sim/bank.clvr --seed "$seed" -o "$OUT/bank_bad.c"
  $B c tests/sim/bank.clvr --seed 0 -o "$OUT/bank_ok.c"
  printf '#include <stdint.h>\n#include <stdio.h>\nuint64_t racy(uint64_t);\nint main(void) { printf("%%llu\\n", (unsigned long long)racy(10)); return 0; }\n' > "$OUT/bank_main.c"
  $CC -std=c11 -O2 -w -DCLEVER_SIM "$OUT/bank_bad.c" "$OUT/bank_main.c" -o "$OUT/bank_bad"
  $CC -std=c11 -O2 -w -DCLEVER_SIM "$OUT/bank_ok.c" "$OUT/bank_main.c" -o "$OUT/bank_ok"
  if bash -c '"$0" >/dev/null 2>&1' "$OUT/bank_bad" 2>/dev/null; then
    echo "FAIL bank racy: seed $seed does not trap natively"; fail=1
  fi
  if [[ $($B run tests/sim/bank.clvr racy 10 --seed 0) != 100 || $("$OUT/bank_ok") != 100 ]]; then
    echo "FAIL bank racy: seed 0 should conserve the total on the interpreter and natively"; fail=1
  fi
  echo "ok   bank racy: clever sim finds seed $seed; it replays on the interpreter and natively"
fi
out=$($B sim tests/sim/bank.clvr --entry atomic 10 --seeds 1000) || { echo "FAIL bank atomic: $out"; fail=1; }
[[ $out == "1000 seeds passed (1 distinct result)" ]] || { echo "FAIL bank atomic: $out"; fail=1; }
echo "ok   bank atomic: $out"
python3 tests/sim/check.py "$B" "$OUT" || fail=1

# parallel `let` (SPEC-v3 §10.4) on the `par for` pool under ThreadSanitizer: the components
# run on several workers and must not race (pthread pool, as in tests/par/run.sh)
export TSAN_OPTIONS="halt_on_error=1 exitcode=66"
# repeated runs look for schedule-dependent results: 20 of each plain build, 3 under TSan (a
# TSan run is ~30x slower, and its happens-before analysis reports a race from any run in
# which both accesses happen, without needing the interleaving that breaks the result)
runs() { if [[ $1 == *tsan* ]]; then echo 3; else echo 20; fi; }
$B c tests/cases/conc_parlet.clvr -o "$OUT/parlet.c"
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
# suspend tasks on the multi-core executor (SPEC-v3 §10.9 C5): tests/sim/workers.clvr and the
# atomic bank built without -DCLEVER_SIM, on 1, 4 and 16 threads, with and without
# ThreadSanitizer, 20 runs each (3 under TSan, `runs`): every result is the interpreter's (they hold for every
# schedule), and TSan stays silent (halt_on_error); the -DCLEVER_SIM build gives the same
$B c tests/sim/workers.clvr -o "$OUT/workers.c"
$B c tests/sim/bank.clvr -o "$OUT/bank_par.c"
cat > "$OUT/workers_main.c" <<'C'
#include <stdint.h>
#include <stdio.h>
uint64_t fan(uint64_t);
uint64_t stages(uint64_t);
int main(void) {
  printf("%llu %llu %llu\n", (unsigned long long)fan(20000), (unsigned long long)stages(300),
         (unsigned long long)fan(3));
  return 0;
}
C
printf '#include <stdint.h>\n#include <stdio.h>\nuint64_t atomic(uint64_t);\nint main(void) { printf("%%llu\\n", (unsigned long long)atomic(10)); return 0; }\n' > "$OUT/bank_atomic_main.c"
want_w="$($B run tests/sim/workers.clvr fan 20000) $($B run tests/sim/workers.clvr stages 300) $($B run tests/sim/workers.clvr fan 3)"
want_b=$($B run tests/sim/bank.clvr atomic 10)
for b in "executor|-O2" "executor-tsan|-O1 -g -fsanitize=thread" "sim|-O2 -DCLEVER_SIM"; do
  name=${b%%|*}
  read -r -a flags <<<"${b#*|}"
  $CC -std=c11 -w "${flags[@]}" "$OUT/workers.c" "$OUT/workers_main.c" runtime/clever_rt.c -o "$OUT/workers_$name" -lpthread
  $CC -std=c11 -w "${flags[@]}" "$OUT/bank_par.c" "$OUT/bank_atomic_main.c" runtime/clever_rt.c -o "$OUT/bankpar_$name" -lpthread
  for threads in 1 4 16; do
    for run in $(seq 1 "$(runs "$name")"); do
      if ! got=$(CLEVER_THREADS=$threads "$OUT/workers_$name" 2>&1) || [[ $got != "$want_w" ]]; then
        echo "FAIL workers ($name, CLEVER_THREADS=$threads): got $got, want $want_w"; fail=1; break
      fi
      if ! got=$(CLEVER_THREADS=$threads "$OUT/bankpar_$name" 2>&1) || [[ $got != "$want_b" ]]; then
        echo "FAIL bank atomic ($name, CLEVER_THREADS=$threads): got $got, want $want_b"; fail=1; break
      fi
    done
  done
  echo "ok   suspend tasks ($name): workers.clvr and the atomic bank, 1, 4 and 16 threads, $(runs "$name") runs each"
done
# shared state (SPEC-v3 §10.12): atomics and a locked class from four tasks, natively on 1, 4
# and 16 threads, under ThreadSanitizer and on the seeded scheduler, against the interpreter
$B c tests/sim/shared.clvr -o "$OUT/shared.c"
printf '#include <stdint.h>\n#include <stdio.h>\nuint64_t atomics(uint64_t);\nuint64_t locked(uint64_t);\nint main(void) { printf("%%llu %%llu\\n", (unsigned long long)atomics(20000), (unsigned long long)locked(2000)); return 0; }\n' > "$OUT/shared_main.c"
want_s="$($B run tests/sim/shared.clvr atomics 20000) $($B run tests/sim/shared.clvr locked 2000)"
for b in "executor|-O2" "executor-tsan|-O1 -g -fsanitize=thread" "sim|-O2 -DCLEVER_SIM" "executor-O3|-O3"; do
  name=${b%%|*}
  read -r -a flags <<<"${b#*|}"
  $CC -std=c11 -w "${flags[@]}" "$OUT/shared.c" "$OUT/shared_main.c" runtime/clever_rt.c -o "$OUT/shared_$name" -lpthread
  for threads in 1 4 16; do
    for run in $(seq 1 "$(runs "$name")"); do
      if ! got=$(CLEVER_THREADS=$threads "$OUT/shared_$name" 2>&1) || [[ $got != "$want_s" ]]; then
        echo "FAIL shared state ($name, CLEVER_THREADS=$threads): got $got, want $want_s"; fail=1; break
      fi
    done
  done
  echo "ok   shared state ($name): atomics and a locked class, 1, 4 and 16 threads, $(runs "$name") runs each"
done
# the benchmark programs (bench/tasks) at -O3, where the C compiler reorders the most (the
# shared state must not be read across the task lock), 1, 4 and 18 threads, 10 runs each
$B c bench/tasks/tasks.clvr -o "$OUT/tasks.c"
$CC -std=c11 -O3 -w "$OUT/tasks.c" bench/tasks/driver.c runtime/clever_rt.c -o "$OUT/tasks_o3" -lpthread
for job in "crawl 20000 16 50" "pipeline 5000 50" "fanout 5000 50"; do
  read -r -a jw <<<"$job"
  want=$($B run bench/tasks/tasks.clvr "${jw[@]}")
  args=("${jw[@]}"); while [[ ${#args[@]} -lt 4 ]]; do args+=(0); done
  for threads in 1 4 18; do
    for run in $(seq 1 10); do
      got=$(CLEVER_THREADS=$threads "$OUT/tasks_o3" "${args[@]}" 1 2>&1 | cut -d' ' -f5) || true
      if [[ $got != "$want" ]]; then
        echo "FAIL bench/tasks $job (-O3, CLEVER_THREADS=$threads): got $got, want $want"; fail=1; break
      fi
    done
  done
done
echo "ok   bench/tasks programs at -O3 on 1, 4 and 18 threads, 10 runs each"
[[ $fail -eq 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
