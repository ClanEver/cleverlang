#!/usr/bin/env bash
# SPEC-v3 §2.4, "Uninitialized capacity": the heap-poison oracle itself. peek.clvr reads heap
# bytes that nothing wrote (unsafe `resizeUninit`) along each allocator path: a fresh slab
# block, a fresh malloc block, the slack of a zero-filled slab block grown within or out of
# its class, growth by realloc, and growth by malloc + copy once a large block was freed.
# The interpreter must give zero for each (the reference semantics); a CLEVER_HEAP_POISON
# build must give the 0xA5 bytes of peek.expect (written by hand: 0xA5A5A5A5A5A5A5A5 =
# 11936128518282651045, 0xA5 = 165) on c, wasm and js. If a path ever handed out such bytes
# unpoisoned, the heap-poison differential section could not see a program reading them.
set -euo pipefail
cd "$(dirname "$0")/../../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
NODE=${NODE:-node}
OUT=out/heap-poison
mkdir -p "$OUT"
src=tests/heap/poison/peek.clvr
want=tests/heap/poison/peek.expect
calls=$(cut -d: -f1 "$want")
fail() { echo "heap poison oracle ($1) differs from $want:"; diff "$want" "$2" | head; exit 1; }
# the interpreter: every unwritten byte is zero
while read -r fn args; do
  # shellcheck disable=SC2086
  echo "$fn $args: $("$CLEVER" run "$src" "$fn" $args)"
done <<< "$calls" > "$OUT/interp.txt"
sed 's/: .*/: 0/' "$want" | cmp -s - "$OUT/interp.txt" || { echo "heap poison oracle: the interpreter does not give zero:"; cat "$OUT/interp.txt"; exit 1; }
# C (native slabs and malloc)
"$CLEVER" c "$src" -o "$OUT/peek.c"
"$CC" -std=c11 -O2 -w -DCLEVER_HEAP_POISON "$OUT/peek.c" tests/heap/poison/driver.c -o "$OUT/peek"
"$OUT/peek" > "$OUT/c.txt"; cmp -s "$want" "$OUT/c.txt" || fail c "$OUT/c.txt"
# wasm (its size-class free lists)
CLEVER_WASM_CFLAGS="-O3 -DCLEVER_HEAP_POISON" "$CLEVER" wasm "$src" -o "$OUT/peek.wasm"
"$NODE" tests/heap/poison/driver.mjs "$OUT/peek.wasm" > "$OUT/wasm.txt"
cmp -s "$want" "$OUT/wasm.txt" || fail wasm "$OUT/wasm.txt"
# js (runtime/clever_rt.mjs reads CLEVER_HEAP_POISON)
"$CLEVER" js "$src" -o "$OUT/peek.mjs"
while read -r fn args; do
  # shellcheck disable=SC2086
  echo "$fn $args: $(CLEVER_HEAP_POISON=1 "$NODE" "$OUT/peek.mjs" "$fn" $args)"
done <<< "$calls" > "$OUT/js.txt"
cmp -s "$want" "$OUT/js.txt" || fail js "$OUT/js.txt"
echo "heap poison oracle: unwritten bytes read as 0xA5 on c, wasm and js (zero in the interpreter), $(wc -l < "$want" | tr -d ' ') paths"
