#!/usr/bin/env bash
# The CPU runtime of `par for` (SPEC-v1 §10.7): runtime/clever_rt.c on its own
# (tests/par/rt_test.c), and examples/par_hash.clv on 50 seeded sizes from 0 to 2^20 bytes
# of leaves, built with the runtime, with -DCLEVER_RT_SEQUENTIAL, with ThreadSanitizer,
# and with the pthread pool (-DCLEVER_RT_FORCE_PTHREAD, the default off macOS) with and
# without ThreadSanitizer, each run with CLEVER_THREADS unset, 1, 2 and 16. Every output
# must equal the one tests/par/check.py computes with hashlib, and TSan must stay silent
# (halt_on_error: a report fails the run). On macOS TSan does not report races between
# dispatch_apply iterations (a deliberate race is reported in the pthread build only), so
# the pthread-tsan build is the one that checks the runtime and the loop bodies for races.
#
#   tests/par/run.sh            (needs lake build; CC, default clang)
set -euo pipefail
cd "$(dirname "$0")/../.."
CC=${CC:-clang}
OUT=out/par
mkdir -p "$OUT"
export TSAN_OPTIONS="halt_on_error=1 exitcode=66"

.lake/build/bin/clever c examples/par_hash.clv -o "$OUT/par_hash.c"
read -r -a sizes <<<"$(python3 tests/par/check.py sizes)"
python3 tests/par/check.py expect > "$OUT/expect.txt"

builds=("threads|-O2" "sequential|-O2 -DCLEVER_RT_SEQUENTIAL" "tsan|-O1 -g -fsanitize=thread"
        "pthread|-O2 -DCLEVER_RT_FORCE_PTHREAD" "pthread-tsan|-O1 -g -fsanitize=thread -DCLEVER_RT_FORCE_PTHREAD")
fail=0
for b in "${builds[@]}"; do
  name=${b%%|*}
  read -r -a flags <<<"${b#*|}"
  $CC -std=c11 -w "${flags[@]}" tests/par/rt_test.c runtime/clever_rt.c -o "$OUT/rt_$name" -lpthread
  $CC -std=c11 -w "${flags[@]}" tests/par/driver.c "$OUT/par_hash.c" runtime/clever_rt.c -o "$OUT/hash_$name" -lpthread
  for threads in "" 1 2 16; do
    label="$name, CLEVER_THREADS=${threads:-unset}"
    if [[ -n $threads ]]; then export CLEVER_THREADS=$threads; else unset CLEVER_THREADS; fi
    if ! r=$("$OUT/rt_$name" 2>&1) || [[ $r != ok ]]; then
      echo "FAIL runtime unit test ($label): $r"; fail=1
    fi
    if ! "$OUT/hash_$name" "${sizes[@]}" > "$OUT/got.txt" 2> "$OUT/err.txt"; then
      echo "FAIL par_hash ($label): exit $?"; head -20 "$OUT/err.txt"; fail=1
    elif ! cmp -s "$OUT/got.txt" "$OUT/expect.txt"; then
      echo "FAIL par_hash ($label): digests differ from hashlib"; fail=1
    else
      echo "ok   $label: runtime unit test ok, $(( ${#sizes[@]} / 2 )) sizes match hashlib"
    fi
  done
done
unset CLEVER_THREADS
[[ $fail -eq 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
