#!/usr/bin/env bash
# SPEC-v3 §2.13: a borrowed `&K` read as a value in generic code (`HashMap.keyList`,
# `valueList`, `HashSet.toBuf`, a lambda pushing its `&K` argument into a captured
# `&mut Buf<K>`, a generic `val`, result, `Option` or record field) is a second reference.
# tests/cases/heap_generic_borrow_share.clvr through `clever c`, built with the driver at
# -O2 and with ASan + UBSan (-fno-sanitize-recover=all, leak detection on where the
# platform has it); every call must give its value and leave `clv_heap_used == 0`.
set -euo pipefail
cd "$(dirname "$0")/../../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
OUT=out/heap-borrow-share
mkdir -p "$OUT"
src=tests/cases/heap_generic_borrow_share.clvr
"$CLEVER" c "$src" -o "$OUT/bs.c"
gen="\"$PWD/$OUT/bs.c\""
"$CC" -std=c11 -O2 -w -DCLV_GENERATED="$gen" tests/heap/borrow_share/driver.c -o "$OUT/bs"
"$OUT/bs"
"$CC" -std=c11 -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all \
  -DCLV_GENERATED="$gen" tests/heap/borrow_share/driver.c -o "$OUT/bs-asan"
ASAN_OPTIONS="halt_on_error=1:detect_leaks=${DETECT_LEAKS:-0}" "$OUT/bs-asan"
echo "heap borrow-share: generic borrowed reads are second references (C -O2, ASan+UBSan, clv_heap_used == 0)"
