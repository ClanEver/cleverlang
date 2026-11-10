#!/bin/sh
# Builds and runs bench/crypto/pasta/field.c: Clever's Pasta fields against Zakura's.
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
