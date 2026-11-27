#!/usr/bin/env bash
# Freestanding Systems & Verified Hardware Drivers Test Suite.
# Verifies:
#   1. All 3 drivers compile with `CLEVER_TV=strict clever c --freestanding --require-noabort`.
#   2. Generated C has 0 `__builtin_trap()`, 0 `malloc`/`free`/`abort`, 0 libc `#include`s.
#   3. `clang -std=c11 -ffreestanding -nostdlib -fno-builtin -O2 -Wall -Wextra -Werror -c`
#      succeeds on all 3 drivers with 0 undefined external symbols (`nm -u` empty).
#   4. Kernel `proof by bv` laws prove cleanly on all 3 drivers (`clever prove`, 0 failures).
#   5. Negative tests: `--freestanding` rejects heap allocation, traps, OOB MMIO, misaligned MMIO.
#   6. Interpreter simulation: `sim_mmio.clvr` runs deterministically in both fast and spec engines.
#   7. End-to-end C device-emulator harnesses (PL011 UART, VirtIO-Net 1600 frames, NVMe 2.0)
#      pass cleanly under ASan + UBSan.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
OUT=out/drivers
mkdir -p "$OUT"

export ASAN_OPTIONS="detect_leaks=0:halt_on_error=1"
export UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1"

DRIVERS=(pl011_uart virtio_ring nvme_sqe)

echo "== 1. Compile drivers with CLEVER_TV=strict --freestanding --require-noabort"
for d in "${DRIVERS[@]}"; do
  src="examples/drivers/$d.clvr"
  cfile="$OUT/$d.c"
  ofile="$OUT/$d.o"
  CLEVER_TV=strict "$CLEVER" c "$src" --freestanding --require-noabort -o "$cfile"

  # Zero traps, zero malloc/free/abort, zero hosted stdlib headers
  if grep -q "__builtin_trap" "$cfile"; then
    echo "FAIL: $cfile contains __builtin_trap" >&2; exit 1
  fi
  if grep -Eq '\b(malloc|calloc|realloc|free|abort)\b' "$cfile"; then
    echo "FAIL: $cfile references hosted malloc/free/abort" >&2; exit 1
  fi
  if grep -Eq '#include[[:space:]]*<(stdlib|stdio|string|pthread|unistd|fcntl)\.h>' "$cfile"; then
    echo "FAIL: $cfile includes hosted stdlib header" >&2; exit 1
  fi

  # Compile strictly freestanding with clang and verify 0 undefined external symbols
  "$CC" -std=c11 -ffreestanding -nostdlib -fno-builtin -O2 -Wall -Wextra -Werror -c "$cfile" -o "$ofile"
  undef=$(nm -u "$ofile" | tr -d '[:space:]')
  if [[ -n "$undef" ]]; then
    echo "FAIL: $ofile has undefined symbols:" >&2
    nm -u "$ofile" >&2
    exit 1
  fi
  echo "  $d: freestanding C11 ok, 0 traps, 0 libc includes, 0 undefined symbols"
done

echo "== 2. Negative compile-time tests (--freestanding rejections)"
for neg in neg_heap neg_trap neg_mmio_oob neg_mmio_unaligned; do
  if "$CLEVER" c "tests/drivers/$neg.clvr" --freestanding -o "$OUT/$neg.c" 2>"$OUT/$neg.err"; then
    echo "FAIL: --freestanding unexpectedly accepted tests/drivers/$neg.clvr" >&2
    exit 1
  fi
  echo "  $neg: rejected as expected ($(head -n 1 "$OUT/$neg.err"))"
done

echo "== 3. Deterministic host interpreter simulation (Mmio)"
CLEVER_TV=strict "$CLEVER" c tests/drivers/sim_mmio.clvr --freestanding --require-noabort -o "$OUT/sim_mmio.c"
"$CC" -std=c11 -ffreestanding -nostdlib -fno-builtin -O2 -Wall -Wextra -Werror -c "$OUT/sim_mmio.c" -o "$OUT/sim_mmio.o"
[[ -z "$(nm -u "$OUT/sim_mmio.o" | tr -d '[:space:]')" ]] || { echo "FAIL: sim_mmio.o has undefs"; exit 1; }
for eng in fast spec; do
  r1=$("$CLEVER" run tests/drivers/sim_mmio.clvr mmio_sim_roundtrip "MmioRegion(4096, 64, 0)" --interp="$eng")
  want1=$'1\nmmio = MmioRegion(4096, 64, 8)'
  [[ "$r1" == "$want1" ]] || { echo "FAIL: sim_mmio roundtrip ($eng) got '$r1', expected '$want1'" >&2; exit 1; }
  r2=$("$CLEVER" run tests/drivers/sim_mmio.clvr mmio_sim_subwindow "MmioRegion(8192, 64, 0)" --interp="$eng")
  want2=$((0xCAFE1234))
  [[ "$r2" == "$want2" ]] || { echo "FAIL: sim_mmio subwindow ($eng) got '$r2', expected $want2" >&2; exit 1; }
done
echo "  sim_mmio: fast & spec interpreter MMIO simulation ok"

echo "== 4. Kernel proofs (proof by bv) on all 3 drivers"
for d in "${DRIVERS[@]}"; do
  "$CLEVER" prove "examples/drivers/$d.clvr" -o "$OUT/$d.proofs.json" --cache "$OUT/proof-cache" > "$OUT/$d.prove.txt"
  cat "$OUT/$d.prove.txt"
  if grep -q "FAILED" "$OUT/$d.prove.txt"; then
    echo "FAIL: $d had a failed proof/noabort obligation" >&2; exit 1
  fi
done

echo "== 5. Live C device-emulator harnesses (ASan + UBSan)"
ASAN_FLAGS=(-std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all)
for d in pl011 virtio nvme; do
  case "$d" in
    pl011)  drv="$OUT/pl011_uart.c" ;;
    virtio) drv="$OUT/virtio_ring.c" ;;
    nvme)   drv="$OUT/nvme_sqe.c" ;;
  esac
  "$CC" "${ASAN_FLAGS[@]}" "$drv" "tests/drivers/test_$d.c" -o "$OUT/test_$d"
  "$OUT/test_$d"
done

echo "drivers: ALL checks passed (freestanding C11, 0 undefs, kernel bv proofs, interpreter sim, ASan/UBSan emulators)"
