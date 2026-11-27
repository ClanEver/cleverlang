#!/usr/bin/env bash
# The VS Code extension's checks (editors/vscode): the generated grammar is up to date, it
# covers every keyword, contextual keyword, operator, suffix and attribute of the lexer and
# parser, its tokenization of the fixtures in test/grammar/ matches the snapshots, the syntax
# tour is a program `clever check` accepts, and the extension type-checks. Skipped when
# `node` is not installed; installs the devDependencies (npm ci) when they are missing.
set -euo pipefail
cd "$(dirname "$0")"
if ! command -v node >/dev/null 2>&1 || ! command -v npm >/dev/null 2>&1; then
  echo "vscode extension: node not found, skipped"
  exit 0
fi
if [[ ! -d node_modules/vscode-textmate || ! -d node_modules/typescript ]]; then
  if ! npm ci --no-audit --no-fund >/dev/null 2>&1; then
    echo "vscode extension: npm ci failed (offline?), skipped"
    exit 0
  fi
fi
C=${CLEVER:-../../.lake/build/bin/clever}
"$C" check test/grammar/syntax_tour.clvr
npm test --silent
npx tsc -p . --noEmit
echo "vscode extension: grammar, snapshots and types ok"
