#!/bin/sh
# Builds and runs bench/crypto/pasta/field.c (the Pasta fields) and msm.c (Vesta MSM, one
# thread), Clever against zakura-pasta-curves with Zakura's aarch64 features. Each side is
# timed in its own block (best of 5 or 9); bench/crypto/pasta/bench.py is the alternating
# version, with earlier checkouts and phase ablations as extra rows. Linux and macOS.
set -eu
LIBS=""; [ "$(uname)" = Linux ] && LIBS="-lpthread -ldl -lm"
cd "$(dirname "$0")/../../.."
OUT=out/bench-pasta; mkdir -p $OUT
.lake/build/bin/clever c lib/crypto/pasta.clvr -o $OUT/pasta.c
${CC:-clang} -std=c11 -O3 -mcpu=native -c $OUT/pasta.c -o $OUT/pasta.o
(cd bench/crypto/pasta/rust && CARGO_TARGET_DIR=../../../../$OUT/rust cargo build --release --offline -q)
${CC:-clang} -O2 bench/crypto/pasta/field.c $OUT/pasta.o $OUT/rust/release/libpasta_baseline.a $LIBS -o $OUT/field
uptime
$OUT/field
.lake/build/bin/clever c lib/crypto/vesta.clvr -o $OUT/vesta.c
${CC:-clang} -std=c11 -O3 -mcpu=native -c $OUT/vesta.c -o $OUT/vesta.o
${CC:-clang} -O2 -DCLEVER_RT_FORCE_PTHREAD bench/crypto/pasta/msm.c $OUT/vesta.o runtime/clever_rt.c \
  $OUT/rust/release/libpasta_baseline.a $LIBS -o $OUT/msm
RAYON_NUM_THREADS=1 $OUT/msm
