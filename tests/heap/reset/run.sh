#!/usr/bin/env bash
# SPEC-v3 §2.4, §2.11: hosts that keep serving after a trap. reset.clvr is built with
# `--trap=return` for C (driver.c, also under ASan and UBSan) and wasm (driver.mjs), and
# with `--trap=return --heap=host` for wasm (driver.mjs provides the Substrate allocator
# imports and checks that `clv_reset` returns every block). Every run must print
# reset.expect.
#
# reset.expect is written by hand from §2.4: a status per trap reason (1 overflow, 3 index
# out of bounds, 11 out of memory), 255 for a call made in the trapped state, and the
# heap accounting of `grow(n)` under `@limits(heap = 64 KiB)`: pushing one byte at a time
# allocates capacities 32, 64, ..., 2^k (the growth policy), each a block of 32 + cap bytes
# costing alignUp(32 + cap, 16) + 16, and the old block is still counted when the next one
# is allocated. Capacity 32768 needs 16432 + 32816 = 49248 B; capacity 65536 would need
# 32816 + 65584 > 65536 B. So grow(32768) fits and grow(32769) traps, and after that trap
# the leaked 32768-byte block (32816 B) would make the next grow(32768) trap too unless
# clv_reset frees it.
set -euo pipefail
cd "$(dirname "$0")/../../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
NODE=${NODE:-node}
OUT=out/heap-reset
mkdir -p "$OUT"
src=tests/heap/reset/reset.clvr
want=tests/heap/reset/reset.expect
check() {  # check <what> <command...>
  local what=$1; shift
  if ! "$@" > "$OUT/got.txt" 2> "$OUT/err.txt" || ! cmp -s "$want" "$OUT/got.txt"; then
    echo "heap reset ($what) differs from $want:"; diff "$want" "$OUT/got.txt" | head; cat "$OUT/err.txt"; exit 1
  fi
}
"$CLEVER" c "$src" --trap=return -o "$OUT/reset.c"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror "$OUT/reset.c" tests/heap/reset/driver.c -o "$OUT/reset"
check "C" "$OUT/reset"
"$CC" -std=c11 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
  "$OUT/reset.c" tests/heap/reset/driver.c -o "$OUT/reset-asan"
check "C, ASan+UBSan" "$OUT/reset-asan"
"$CLEVER" wasm "$src" --trap=return -o "$OUT/reset.wasm"
check "wasm" "$NODE" tests/heap/reset/driver.mjs "$OUT/reset.wasm" builtin
"$CLEVER" wasm "$src" --trap=return --heap=host -o "$OUT/reset-host.wasm"
check "wasm, --heap=host" "$NODE" tests/heap/reset/driver.mjs "$OUT/reset-host.wasm" host
# without --trap=return a trap still ends the process
"$CLEVER" c "$src" -o "$OUT/plain.c"
grep -q "__builtin_trap(); /\* overflow \*/" "$OUT/plain.c" && ! grep -q clv_reset "$OUT/plain.c" \
  || { echo "heap reset: a build without --trap=return changed"; exit 1; }
# the options belong to the compiled targets
if "$CLEVER" run "$src" sum 1 2 --trap=return > /dev/null 2>&1; then
  echo "heap reset: clever run accepted --trap=return"; exit 1
fi
if "$CLEVER" c "$src" --heap=host -o "$OUT/x.c" > /dev/null 2>&1; then
  echo "heap reset: clever c accepted --heap=host (wasm only)"; exit 1
fi
# the trust report lists the host's obligation and the runtime of the build
"$CLEVER" trust "$src" --trap=return --no-env > "$OUT/trust.txt"
grep -q "reset after a trap .*clv_reset()" "$OUT/trust.txt" && grep -q "runtimes .*clever_heap_host.h" "$OUT/trust.txt" \
  || { echo "heap reset: the trust report of a --trap=return build lacks its rows:"; cat "$OUT/trust.txt"; exit 1; }
echo "heap reset: --trap=return and clv_reset agree on C (plain, ASan+UBSan), wasm and wasm --heap=host"
