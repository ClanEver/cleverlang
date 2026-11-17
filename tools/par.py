#!/usr/bin/env python3
"""Run shell commands in parallel under the suite's core pool (tools/jobserver.py).

  python3 tools/par.py [--jobs N] < COMMANDS      one bash command per line

Each command holds one token of the pool while it runs, so a section that uses this shares
the `tests/run.sh --jobs` cap with every other section. Run by hand (no pool) it starts at
most --jobs commands at a time (default: CLEVER_JOBS, else 8). Each command's output is
printed as one block when it ends, in the order the commands were given. Exits 1 if any
command failed.
"""
import argparse
import concurrent.futures as cf
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import jobserver  # noqa: E402


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("CLEVER_JOBS") or 8))
    o = ap.parse_args(argv)
    cmds = [l for l in sys.stdin.read().splitlines() if l.strip()]
    pooled = bool(os.environ.get(jobserver.ENV))

    def one(cmd):
        with jobserver.slot():
            p = subprocess.run(["bash", "-c", cmd], stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, errors="replace")
        return p.returncode, p.stdout

    # with a pool the tokens are the bound; the threads only wait for one
    with cf.ThreadPoolExecutor(64 if pooled else max(1, o.jobs)) as ex:
        results = list(ex.map(one, cmds))
    failed = 0
    for code, out in results:
        sys.stdout.write(out)
        failed += code != 0
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
