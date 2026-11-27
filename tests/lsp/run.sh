#!/usr/bin/env bash
# `clever lsp` (SPEC-v3 §7.6): scripted JSON-RPC sessions (tests/lsp/NAME.json, driven by
# tests/lsp/client.py) compared with the recorded transcripts tests/lsp/NAME.out.jsonl:
#   session   hover, definition, symbols, diagnostics (tests/lsp/sample.clvr, broken.clvr, pkg/)
#   features  semantic tokens, completion, signature help, references, rename, formatting,
#             warnings, completion while the text does not compile (tests/lsp/features.clvr),
#             the conversions after `x.` on an integer, and a script (tests/lsp/script.clvs:
#             hover, every error, completion)
# The transcripts are Clever's own output, so they are regression goldens; their positions,
# types, token classes and edits were checked by hand against the .clvr files when they were
# recorded (`tests/lsp/run.sh --record` rewrites them).
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
for s in session features; do
  out=$(python3 tests/lsp/client.py "$C" "tests/lsp/$s.json")
  if [[ "${1:-}" == --record ]]; then
    printf '%s\n' "$out" > "tests/lsp/$s.out.jsonl"
    echo "recorded tests/lsp/$s.out.jsonl"
    continue
  fi
  diff -u "tests/lsp/$s.out.jsonl" <(printf '%s\n' "$out") \
    || { echo "lsp: the $s transcript differs"; exit 1; }
  echo "lsp: $(wc -l < "tests/lsp/$s.out.jsonl" | tr -d ' ') messages match the recorded $s"
done
