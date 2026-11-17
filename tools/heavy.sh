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
# five minutes: others are waiting, first come first served. A lock whose owner has died is
# taken over.
set -euo pipefail

common=$(git rev-parse --path-format=absolute --git-common-dir)
lock="$common/clever-heavy.lock"
main=$(dirname "$common")
here=$(git rev-parse --show-toplevel)
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}

if [[ ${1:-} == --setup ]]; then
  # the main checkout's build, so the first `lake build` here compiles only what differs
  # (also when this checkout is at main's commit and holds an older copy: a session started
  # while main was being rebuilt would otherwise recompile what main already has)
  if [[ $here != "$main" ]]; then
    if [[ ! -x $here/.lake/build/bin/clever ]] ||
       { [[ $(git rev-parse HEAD) == $(git -C "$main" rev-parse HEAD) ]] &&
         ! cmp -s "$here/.lake/build/bin/clever" "$main/.lake/build/bin/clever"; }; then
      echo "heavy: copying $main/.lake" >&2
      rsync -a --delete "$main/.lake/" "$here/.lake/"
    fi
  fi
  set -- lake build clever
fi
[[ $# -gt 0 ]] || { echo "usage: tools/heavy.sh [--setup | CMD ARG...]" >&2; exit 2; }

# First come, first served: each waiter holds a ticket (its start time, then its pid) in a
# queue directory, and only the oldest live ticket may take the lock. Without it a command
# that started late could overtake one that had waited for many minutes.
queue="$common/clever-heavy.queue"
mkdir -p "$queue"
ticket="$queue/$(date +%s)-$(printf '%07d' $$)"
echo $$ > "$ticket"
trap 'rm -f "$ticket"' EXIT
trap 'exit 130' INT TERM

# is this the oldest ticket whose owner is alive? (tickets of dead owners are removed)
first_in_line() {
  local t owner
  for t in $(ls "$queue" | sort); do
    owner=$(cat "$queue/$t" 2>/dev/null || true)
    if [[ -z $owner ]] || ! kill -0 "$owner" 2>/dev/null; then
      rm -f "$queue/$t"
      continue
    fi
    [[ $queue/$t == "$ticket" ]]
    return
  done
  return 1
}

waited=0
until first_in_line && mkdir "$lock" 2>/dev/null; do
  owner=$(cat "$lock/pid" 2>/dev/null || true)
  if [[ -n $owner ]] && ! kill -0 "$owner" 2>/dev/null; then
    echo "heavy: the lock's owner (pid $owner) is gone; taking it over" >&2
    rm -rf "$lock"
    continue
  fi
  if (( waited % 30 == 0 )); then
    echo "heavy: waiting for $(cat "$lock/what" 2>/dev/null || echo 'another session') (${waited}s, $(ls "$queue" | wc -l | tr -d ' ') in line)" >&2
  fi
  sleep 2
  waited=$((waited + 2))
done
rm -f "$ticket"
echo $$ > "$lock/pid"
echo "$(basename "$here"): $*" > "$lock/what"
trap 'rm -rf "$lock"' EXIT
(( waited > 0 )) && echo "heavy: got the lock after ${waited}s" >&2

caffeinate -i "$@"
