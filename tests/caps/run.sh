#!/usr/bin/env bash
# SPEC-v3 §4.6, §4.11: capabilities in host mode.
#
# * tests/cases/eff_storage.clvr built in model mode (`clever c`: the storage is the program's
#   `Table`) and in host mode (`clever c --caps=host`, linked with storage_host.c, a C hash
#   map) runs the same 1,000 random operation sequences (driver.c); the transcripts of
#   results and final entries must be equal.
# * the same program as wasm with `--caps=host` imports the members from `env`;
#   storage_host.mjs implements them in JavaScript and replays the sequences; its transcript
#   must equal the C one.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
NODE=${NODE:-node}
OUT=out/caps
mkdir -p "$OUT"
src=tests/cases/eff_storage.clvr
"$CLEVER" c "$src" -o "$OUT/model.c"
"$CLEVER" c "$src" --caps=host -o "$OUT/host.c"
"$CC" -std=c11 -O2 -w "$OUT/model.c" tests/caps/driver.c -o "$OUT/model"
"$CC" -std=c11 -O2 -w -DHOST "$OUT/host.c" tests/caps/storage_host.c tests/caps/driver.c -o "$OUT/host"
"$OUT/model" > "$OUT/model.txt"
"$OUT/host" > "$OUT/host.txt"
cmp -s "$OUT/model.txt" "$OUT/host.txt" \
  || { echo "caps: model and host mode differ:"; diff "$OUT/model.txt" "$OUT/host.txt" | head; exit 1; }
n=$(wc -l < "$OUT/host.txt" | tr -d ' ')
# the transcript exercises every outcome: refused sets (full table), refused moves
grep -q ' 0 ' "$OUT/host.txt" && grep -q ' 1 ' "$OUT/host.txt" \
  || { echo "caps: the sequences do not reach both outcomes"; exit 1; }
"$CLEVER" wasm "$src" --caps=host -o "$OUT/host.wasm"
"$NODE" tests/caps/storage_host.mjs "$OUT/host.wasm" > "$OUT/host_wasm.txt"
cmp -s "$OUT/host.txt" "$OUT/host_wasm.txt" \
  || { echo "caps: wasm host mode differs from C host mode:"; diff "$OUT/host.txt" "$OUT/host_wasm.txt" | head; exit 1; }
# a `requires` that reads a capability cannot be checked against the host's resource
if "$CLEVER" c tests/caps/requires_cap.clvr --caps=host -o "$OUT/req.c" 2> "$OUT/req.log"; then
  echo "caps: --caps=host accepted a requires that reads a capability"; exit 1
fi
grep -q "cannot be checked in a \`--caps=host\` build" "$OUT/req.log" \
  || { echo "caps: unexpected error:"; cat "$OUT/req.log"; exit 1; }
"$CLEVER" c tests/caps/requires_cap.clvr -o "$OUT/req_model.c"
# the conservation STF of eff_stf.clvr builds for a host: its `ensures` is about the model
"$CLEVER" c tests/cases/eff_stf.clvr --caps=host -o "$OUT/stf_host.c"
"$CC" -std=c11 -O2 -c -Wall -Wextra -Werror "$OUT/stf_host.c" -o "$OUT/stf_host.o"
# the trust report of a host build names the host symbols it assumes
"$CLEVER" trust "$src" --caps=host --no-env > "$OUT/trust.txt"
grep -q "host capabilities .*storage_get, storage_set, storage_remove" "$OUT/trust.txt" \
  || { echo "caps: the trust report of a --caps=host build lacks its host symbols:"; cat "$OUT/trust.txt"; exit 1; }
echo "caps: model mode = host mode (C hash map) = host mode (wasm, JS map) on $n sequences"
