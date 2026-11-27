#!/usr/bin/env bash
# SPEC-v3 §4.8, §4.11: C and Rust call Clever. `clever header` and `clever rust` declare the
# exports of interop.clvr; c_driver.c and rust_driver.rs are compiled against them (the
# layout assertions are part of the declarations) and linked with the C of `clever c`.
# Also: the `--trap=return` header of tests/heap/reset/reset.clvr compiles with its driver.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
RUSTC=${RUSTC:-rustc}
OUT=out/interop
mkdir -p "$OUT"
"$CLEVER" c tests/interop/interop.clvr -o "$OUT/interop.c"
"$CLEVER" header tests/interop/interop.clvr -o "$OUT/interop.h"
"$CLEVER" rust tests/interop/interop.clvr -o "$OUT/interop.rs"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -c "$OUT/interop.c" -o "$OUT/interop.o"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -I "$OUT" tests/interop/c_driver.c "$OUT/interop.o" -o "$OUT/c_driver"
c=$("$OUT/c_driver")
cp tests/interop/rust_driver.rs "$OUT/main.rs"
ar rcs "$OUT/libinterop.a" "$OUT/interop.o"
"$RUSTC" --edition 2021 -O -D warnings "$OUT/main.rs" -L "$OUT" -l static=interop -o "$OUT/rust_driver"
r=$("$OUT/rust_driver")
# the --trap=return declarations match the wrappers
"$CLEVER" c tests/heap/reset/reset.clvr --trap=return -o "$OUT/reset.c"
"$CLEVER" header tests/heap/reset/reset.clvr --trap=return -o "$OUT/reset.h"
grep -q '^uint32_t sum(uint64_t a, uint64_t b, uint64_t \*clv_out);$' "$OUT/reset.h" \
  && grep -q '^void clv_reset(void);$' "$OUT/reset.h" \
  || { echo "interop: the --trap=return header does not declare the wrappers"; exit 1; }
cat > "$OUT/reset_host.c" <<'C'
#include "reset.h"
#include <stdio.h>
int main(void) {
  uint64_t r = 0;
  uint32_t a = sum(2, 3, &r), b = sum(UINT64_MAX, 1, &r), c = sum(2, 3, &r);
  clv_reset();
  uint32_t d = sum(2, 3, &r);
  printf("%u %u %u %u %llu\n", a, b, c, d, (unsigned long long)r);
  return 0;
}
C
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -c "$OUT/reset.c" -o "$OUT/reset.o"
"$CC" -std=c11 -O2 -Wall -Wextra -Werror -I "$OUT" "$OUT/reset_host.c" "$OUT/reset.o" -o "$OUT/reset_host"
[[ $("$OUT/reset_host") == "0 1 255 0 5" ]] \
  || { echo "interop: the --trap=return header does not call the wrappers right"; exit 1; }
echo "interop: $c; $r; --trap=return header agrees with its C"
