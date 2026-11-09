#!/usr/bin/env bash
# C backend tests: generate C from hand-built Flow modules (Clever/Tests/CBackend.lean),
# compile with clang in several configurations and run the harnesses.
#
#   tests/c/run.sh            (from anywhere; uses $CC or clang)
#
# Configurations: -O0, -O2, -O2 with UBSan+ASan (any UB or memory error aborts), and a
# warnings-as-errors build of the generated files (-std=c11 -Wall -Wextra -pedantic).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"
CC="${CC:-clang}"
OUT=tests/c/out

lake build Clever.Backend.C >/dev/null
lake env lean Clever/Tests/CBackend.lean

fail=0
STD="-std=c11"
WARN="-Wall -Wextra -pedantic -Werror"

echo "== warnings (generated files, $WARN)"
for f in ops progs; do
  $CC $STD $WARN -O2 -c "$OUT/$f.c" -o "$OUT/$f.o"
done
echo "ok"

configs=("-O0" "-O2" "-O2 -fsanitize=undefined,address -fno-sanitize-recover=all")
for cfg in "${configs[@]}"; do
  echo "== $CC $cfg"
  # shellcheck disable=SC2086
  $CC $STD $cfg "$OUT/ops.c" "$OUT/ops_harness.c" -o "$OUT/ops_test"
  # shellcheck disable=SC2086
  $CC $STD $cfg "$OUT/progs.c" tests/c/progs_harness.c -o "$OUT/progs_test"
  "$OUT/ops_test" || fail=1
  "$OUT/progs_test" || fail=1
  for t in checked_add divmod2 use_divmod table_lookup table_lookup_big shl_checked always_trap; do
    if ! "$OUT/progs_test" notrap "$t" >/dev/null; then
      echo "FAIL: $t trapped on good input"; fail=1
    fi
    set +e
    ( "$OUT/progs_test" trap "$t" >/dev/null 2>&1; exit $? ) 2>/dev/null
    rc=$?
    set -e
    # killed by a signal: shell reports 128+signo (SIGILL=4, SIGTRAP=5)
    if [ "$rc" -le 128 ]; then
      echo "FAIL: $t did not trap (exit $rc)"; fail=1
    fi
  done
  echo "traps ok"
done

if [ "$fail" -ne 0 ]; then echo "C BACKEND TESTS FAILED"; exit 1; fi
echo "C BACKEND TESTS PASSED"
