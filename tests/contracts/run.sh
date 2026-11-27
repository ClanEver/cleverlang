#!/usr/bin/env bash
# Contracts end to end (SPEC-v1 §6.7): prove examples/goldilocks_contracts.clvr, compile it
# with and without the proof manifest, and check that the proofs remove checks and that
# nothing but a matching, kernel-proven entry can.
#
#   tests/contracts/run.sh            (needs lake build and Lean on PATH; about 20 s)
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
exec python3 tests/contracts/run.py "$@"
