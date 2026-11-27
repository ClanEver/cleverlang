#!/usr/bin/env bash
# Poseidon2 (Goldilocks, width 12): Clever vs Rust (Plonky3's p3-goldilocks 0.8.0),
# on wasm (Node) and natively (C via clang vs Rust).
#
#   bench/poseidon2/bench_baseline.sh            # N = 100000 chained permutations
#   bench/poseidon2/bench_baseline.sh 1000000    # other N
#
# Targets, each `f(N) -> xor of the 12 canonical elements after N chained
# permutations from [0..11]`:
#   wasm  clever perm_chain_xor_fast / perm_chain_xor   (`clever wasm`)
#   wasm  rust   perm_chain_xor                          (wasm32-unknown-unknown)
#   native clever perm_chain_xor_fast / perm_chain_xor  (`clever c` + clang)
#   native rust   perm_chain_xor                         (staticlib, same driver)
#   native rust oracle `oracle perm N` (bench/poseidon2/rust), if present (its own timer)
# Each run is a fresh process: one untimed warm-up call, then one timed
# call. REPS rounds of all targets, interleaved; the table shows the median. Every xor must agree (and equal the
# oracle's when it is present); exit 1 otherwise.
#
# Environment: REPS (default 5), CC (default clang), CFLAGS (default -O3),
# NODE (default node), SKIP_BUILD=1 to reuse the clever binary.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$HERE"; while [ ! -f "$ROOT/lakefile.toml" ]; do ROOT="$(dirname "$ROOT")"; done
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
N="${1:-100000}"
REPS="${REPS:-5}"
CC="${CC:-clang}"
CFLAGS="${CFLAGS:--O3}"
NODE="${NODE:-node}"
ORACLE="${ORACLE:-$HERE/rust/target/release/oracle}"
OUT="$ROOT/out/poseidon2-baseline"
SRC="$ROOT/examples/poseidon2.clvr"
mkdir -p "$OUT"

# ---- build ----
if [[ "${SKIP_BUILD:-0}" != 1 ]]; then
  (cd "$ROOT" && lake build clever 2>&1 | tail -n 1)
fi
CLEVER="$ROOT/.lake/build/bin/clever"
"$CLEVER" wasm "$SRC" -o "$OUT/clever.wasm"
"$CLEVER" c "$SRC" -o "$OUT/clever.c"
# rust-toolchain.toml is found from the working directory, so build in it.
(cd "$HERE/rust" && cargo build --quiet --release --locked --target wasm32-unknown-unknown \
   && cargo build --quiet --release --locked)
RUST_WASM="$HERE/rust/target/wasm32-unknown-unknown/release/poseidon2_rust.wasm"
RUST_LIB="$HERE/rust/target/release/libposeidon2_rust.a"
$CC -std=c11 $CFLAGS -c "$OUT/clever.c" -o "$OUT/clever.o"
for fn in perm_chain_xor perm_chain_xor_fast; do
  $CC -std=c11 -O2 -DFN="$fn" "$HERE/baseline_driver.c" "$OUT/clever.o" -o "$OUT/clever_$fn"
done
$CC -std=c11 -O2 -DFN=perm_chain_xor "$HERE/baseline_driver.c" "$RUST_LIB" -o "$OUT/rust_native"

# ---- run ----
# Each runner prints `RUN <xor> <ns>` per timed call; summarize prints
# `<xor> <median ns>` over those lines (and fails if the xors disagree).
summarize() { # xors compare as strings: awk numbers are doubles
  awk '$1 == "RUN" { x[++k] = $2 ""; t[k] = $3 + 0 }
       END {
         if (k == 0) { print "no runs"; exit 1 }
         for (i = 2; i <= k; i++) if (x[i] != x[1]) { print "runs disagree"; exit 1 }
         for (i = 2; i <= k; i++) {   # insertion sort of the times
           v = t[i]; for (j = i - 1; j >= 1 && t[j] > v; j--) t[j + 1] = t[j]; t[j + 1] = v
         }
         m = (k % 2) ? t[(k + 1) / 2] : (t[k / 2] + t[k / 2 + 1]) / 2
         printf "%s %.0f\n", x[1], m
       }'
}

LABELS=(
  "wasm   clever perm_chain_xor_fast"
  "wasm   clever perm_chain_xor"
  "wasm   rust   perm_chain_xor"
  "native clever perm_chain_xor_fast"
  "native clever perm_chain_xor"
  "native rust   perm_chain_xor"
)
[[ -x "$ORACLE" ]] && LABELS+=("native rust   oracle perm N")
run_target() { # index into LABELS; one process, one warm-up + one timed call
  case "$1" in
    0) "$NODE" "$HERE/baseline.mjs" "$N" 1 "$OUT/clever.wasm" perm_chain_xor_fast ;;
    1) "$NODE" "$HERE/baseline.mjs" "$N" 1 "$OUT/clever.wasm" perm_chain_xor ;;
    2) "$NODE" "$HERE/baseline.mjs" "$N" 1 "$RUST_WASM" perm_chain_xor ;;
    3) "$OUT/clever_perm_chain_xor_fast" "$N" 1 ;;
    4) "$OUT/clever_perm_chain_xor" "$N" 1 ;;
    5) "$OUT/rust_native" "$N" 1 ;;
    6) oracle_run ;;
  esac
}
oracle_run() { # the oracle prints 12 values and `# perm xN: <ms> ms, ...`
  "$ORACLE" perm "$N" | python3 -c '
import re, sys
out = sys.stdin.read()
vals = [int(l) for l in out.split() if l.isdigit()]
ms = re.search(r"# perm x\d+: ([0-9.]+) ms", out)
if len(vals) != 12 or not ms:
    sys.exit("unexpected oracle output")
x = 0
for v in vals:
    x ^= v
print(f"RUN {x} {float(ms.group(1)) * 1e6:.0f}")'
}

# REPS rounds; each round runs every target once, in a fresh process, so a
# slow stretch of a shared machine hits all targets alike rather than all
# runs of one target.
for i in "${!LABELS[@]}"; do : >"$OUT/runs.$i"; done
for ((r = 0; r < REPS; r++)); do
  for i in "${!LABELS[@]}"; do
    run_target "$i" >>"$OUT/runs.$i" || echo "FAIL" >>"$OUT/runs.$i"
  done
done
xors=() meds=()
for i in "${!LABELS[@]}"; do
  res=""
  if grep -q '^FAIL' "$OUT/runs.$i" || ! res="$(summarize <"$OUT/runs.$i")"; then
    res="ERROR ${res:-a run failed}"
  fi
  xors+=("${res%% *}"); meds+=("${res#* }")
done
# The reference xor: the oracle's when it ran, else Rust native's.
want="${xors[${#xors[@]} - 1]}"
[[ $want != ERROR ]] || want="${xors[5]}"

# ---- report ----
rust_wasm="${meds[2]}" rust_native="${meds[5]}"
printf 'Poseidon2 width 12, N = %s chained permutations from [0..11], median of %s\n' "$N" "$REPS"
printf '%-38s %11s %9s %8s  %s\n' target "median ms" "ns/perm" "vs rust" xor
bad=0
for i in "${!LABELS[@]}"; do
  l="${LABELS[$i]}" x="${xors[$i]}" m="${meds[$i]}"
  if [[ $x == ERROR ]]; then
    printf '%-38s %11s %9s %8s  ERROR %s\n' "$l" - - - "$m"; bad=1; continue
  fi
  base=$rust_native; [[ $l == wasm* ]] && base=$rust_wasm
  ok=ok; [[ $x == "$want" ]] || { ok="MISMATCH (want $want)"; bad=1; }
  awk -v l="$l" -v m="$m" -v n="$N" -v b="$base" -v x="$x" -v ok="$ok" 'BEGIN {
    printf "%-38s %11.2f %9.1f %7.2fx  %s %s\n", l, m / 1e6, m / n, m / b, x, ok }'
done
exit $bad
