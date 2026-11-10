#!/usr/bin/env bash
# `clever lsp` (SPEC-v3 §7.6): a scripted JSON-RPC session (tests/lsp/session.json, driven
# by tests/lsp/client.py) compared with the recorded transcript tests/lsp/session.out.jsonl.
# The transcript is Clever's own output, so it is a regression golden; its diagnostics'
# positions and the hover types were checked by hand against tests/lsp/*.clv when it was
# recorded (`tests/lsp/run.sh --record` rewrites it).
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
out=$(python3 tests/lsp/client.py "$C" tests/lsp/session.json)
if [[ "${1:-}" == --record ]]; then
  printf '%s\n' "$out" > tests/lsp/session.out.jsonl
  echo "recorded tests/lsp/session.out.jsonl"
  exit 0
fi
diff -u tests/lsp/session.out.jsonl <(printf '%s\n' "$out") \
  || { echo "lsp: the session transcript differs"; exit 1; }
echo "lsp: $(wc -l < tests/lsp/session.out.jsonl) messages match the recorded session"
