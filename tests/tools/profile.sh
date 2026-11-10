#!/usr/bin/env bash
# The measurement tools (SPEC-v2 §7.6): counting build, clever profile, clever asm,
# perf_expect.py and ablate.py. About half a minute; needs lake build, clang, llvm-objdump.
#
#   tests/tools/profile.sh                    every section
#   tests/tools/profile.sh counts profile     some: counts, profile, asm, perf_expect, ablate
set -euo pipefail
cd "$(dirname "$0")/../.."
exec python3 tests/tools/profile.py "$@"
