#!/bin/sh
# Builds and runs bench/crypto/pasta/field.c (the Pasta fields) and msm.c (Vesta MSM, one
# thread), Clever against zakura-pasta-curves with Zakura's aarch64 features.
set -eu
cd "$(dirname "$0")/../../.."
OUT=out/bench-pasta; mkdir -p $OUT
python3 tools/gen_pasta.py --check
.lake/build/bin/clever c lib/crypto/pasta.clv -o $OUT/pasta.c
${CC:-clang} -std=c11 -O3 -mcpu=native -c $OUT/pasta.c -o $OUT/pasta.o
(cd bench/crypto/pasta/rust && CARGO_TARGET_DIR=../../../../$OUT/rust cargo build --release --offline -q)
${CC:-clang} -O2 bench/crypto/pasta/field.c $OUT/pasta.o $OUT/rust/release/libpasta_baseline.a -o $OUT/field
uptime
$OUT/field
.lake/build/bin/clever c lib/crypto/vesta.clv -o $OUT/vesta.c
${CC:-clang} -std=c11 -O3 -mcpu=native -c $OUT/vesta.c -o $OUT/vesta.o
${CC:-clang} -O2 bench/crypto/pasta/msm.c $OUT/vesta.o $OUT/rust/release/libpasta_baseline.a -o $OUT/msm
RAYON_NUM_THREADS=1 $OUT/msm
