#!/usr/bin/env bash
# One heavy command at a time on this host, across every checkout of the repository.
#
# Several sessions work in parallel, each in its own git worktree. Editing, `clever check`,
# `clever c` of one file and clang on one file are light and need nothing. Everything that
# loads the machine goes through this script, which waits for a host-wide lock (a directory
# in the shared .git, so every worktree sees the same one):
#
#   tools/heavy.sh lake build clever
#   tools/heavy.sh tests/run.sh --jobs 10
#   tools/heavy.sh python3 tools/difftest.py --tier full --no-cache --jobs 6 NAME...
#   tools/heavy.sh python3 bench/text/run.py --rows find
#   tools/heavy.sh --setup        a new worktree: copy the main checkout's build, then build
#
# So two builds or test runs never overlap (they ran this Mac out of memory before), and a
# benchmark always sees a host with no other build or test on it. The command runs with
# elan on PATH, LEAN_NUM_THREADS=4 and the laptop kept awake. Keep one command under about
# five minutes: others are waiting. A lock whose owner has died is taken over.
set -euo pipefail

common=$(git rev-parse --path-format=absolute --git-common-dir)
lock="$common/clever-heavy.lock"
main=$(dirname "$common")
here=$(git rev-parse --show-toplevel)
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}

if [[ ${1:-} == --setup ]]; then
  # the main checkout's build, so the first `lake build` here compiles only what differs
  if [[ $here != "$main" && ! -x $here/.lake/build/bin/clever ]]; then
    echo "heavy: copying $main/.lake" >&2
    rsync -a "$main/.lake/" "$here/.lake/"
  fi
  set -- lake build clever
fi
[[ $# -gt 0 ]] || { echo "usage: tools/heavy.sh [--setup | CMD ARG...]" >&2; exit 2; }

waited=0
until mkdir "$lock" 2>/dev/null; do
  owner=$(cat "$lock/pid" 2>/dev/null || true)
  if [[ -n $owner ]] && ! kill -0 "$owner" 2>/dev/null; then
    echo "heavy: the lock's owner (pid $owner) is gone; taking it over" >&2
    rm -rf "$lock"
    continue
  fi
  if (( waited % 30 == 0 )); then
    echo "heavy: waiting for $(cat "$lock/what" 2>/dev/null || echo 'another session') (${waited}s)" >&2
  fi
  sleep 2
  waited=$((waited + 2))
done
echo $$ > "$lock/pid"
echo "$(basename "$here"): $*" > "$lock/what"
trap 'rm -rf "$lock"' EXIT
trap 'exit 130' INT TERM
(( waited > 0 )) && echo "heavy: got the lock after ${waited}s" >&2

caffeinate -i "$@"
