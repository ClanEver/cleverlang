#!/usr/bin/env bash
# Regenerates website/generated/{site_engine.mjs,glass_field.wgsl} directly from Clever (.clvr) sources.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
CLEVER_JS="${CLEVER_JS:-$ROOT/.lake/build/bin/clever}"
CLEVER_WGSL="${CLEVER_WGSL:-$CLEVER_JS}"

mkdir -p "$ROOT/website/generated"

echo "Compiling website/clever/site_engine.clvr -> website/generated/site_engine.mjs ..."
"$CLEVER_JS" js "$ROOT/website/clever/site_engine.clvr" -o "$ROOT/website/generated/site_engine.mjs"

echo "Compiling website/clever/glass_field.clvr -> website/generated/glass_field.wgsl ..."
"$CLEVER_WGSL" wgsl "$ROOT/website/clever/glass_field.clvr" -o "$ROOT/website/generated/glass_field.wgsl"

echo "Validating generated ES module with Node ..."
node --check "$ROOT/website/generated/site_engine.mjs"
echo "Done: website/generated/site_engine.mjs & website/generated/glass_field.wgsl"
