#!/usr/bin/env python3
"""Run the sections of tests/run.sh in parallel (tests/README.md).

Reads the section table on standard input:

    @@ TITLE
    inputs: PATTERN...          (optional; tools/tiers.py patterns: dir/, glob or path)
    weight: N                   (optional; with no recorded time, the expected seconds)
    exclusive: yes              (optional; runs alone, before the others: for checks with a
                                 wall-clock limit, such as `bv_decide`'s SAT timeout)
    COMMAND LINES...            (a bash script, run with `set -euo pipefail` at the repo root)

Every section runs as its own bash process, at most --jobs at a time, longest first (by the
time recorded for it in out/test-times.json, else its weight). Each section's output is
printed as one block when it finishes, followed by a line `-- TITLE: ok|FAIL in S s`. At the
end: one timing line per section, then the failures, the first one's output tail repeated.
Exits 1 if any section failed.

The sections share --cores (default: every core) through a token pool (tools/jobserver.py):
tools/difftest.py and tests/kernel/sweep.py take a token per child process, so the sections
running at once do not each start one child per core. Tools without a token get
CLEVER_JOBS = cores / jobs.

With --tier land, a section runs only when tools/tiers.py says its inputs changed since the
merge-base with --base (a skipped section is listed as such); --tier quick also skips a
section that took over tiers.HEAVY_SECONDS last time unless its own inputs changed; --tier
full runs every section.
"""
import argparse
import concurrent.futures as cf
import json
import os
import subprocess
import sys
import threading
import time

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
sys.path.insert(0, TOOLS)
import jobserver  # noqa: E402
import tiers  # noqa: E402

TIMES = os.path.join(ROOT, "out", "test-times.json")


def parse(text):
    sections = []
    cur = None
    for line in text.splitlines():
        if line.startswith("@@ "):
            cur = {"title": line[3:].strip(), "inputs": [], "weight": 1.0, "exclusive": False,
                   "script": []}
            sections.append(cur)
        elif cur is None:
            if line.strip():
                raise SystemExit(f"run_sections: text before the first section: {line!r}")
        elif not cur["script"] and line.startswith("inputs:"):
            cur["inputs"] += line[len("inputs:"):].split()
        elif not cur["script"] and line.startswith("exclusive:"):
            cur["exclusive"] = line[len("exclusive:"):].strip() == "yes"
        elif not cur["script"] and line.startswith("weight:"):
            cur["weight"] = float(line[len("weight:"):])
        else:
            cur["script"].append(line)
    return sections


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--cores", type=int, default=os.cpu_count() or 4,
                    help="child processes the sections' parallel tools start between them")
    ap.add_argument("--tier", choices=["full", "land", "quick"], default="full")
    ap.add_argument("--base", default="main")
    o = ap.parse_args(argv)
    sections = parse(sys.stdin.read())

    try:
        times = json.load(open(TIMES))
    except (OSError, ValueError):
        times = {}

    if o.tier in ("land", "quick"):
        changed = tiers.changed_files(o.base)
        claimed = [p for s in sections for p in s["inputs"]]
        if changed is None:
            print(f"{o.tier} tier: cannot list the changes since the merge-base with {o.base}: running every section")
        else:
            print(f"{o.tier} tier: {len(changed)} file(s) changed since the merge-base with {o.base}")
        quick = o.tier == "quick"

        def heavy(s):
            return times.get(s["title"], s["weight"]) > tiers.HEAVY_SECONDS

        run = [s for s in sections if s["inputs"] == ["*"]
               or (not s["inputs"] and not (quick and heavy(s)))
               or (s["inputs"] and tiers.section_selected(s["inputs"], changed, claimed,
                                                          quick=quick, heavy=heavy(s)))]
    else:
        run = list(sections)
    skipped = [s for s in sections if s not in run]

    order = sorted(run, key=lambda s: -times.get(s["title"], s["weight"]))
    lock = threading.Lock()
    results = {}
    t0 = time.time()

    # the cores the sections share (tools/jobserver.py): difftest and the kernel sweeps take
    # a token per child; tools without one (tests/trust/check.sh) get an even share
    pool_path = os.path.join(ROOT, "out", f"jobserver.{os.getpid()}")
    os.makedirs(os.path.dirname(pool_path), exist_ok=True)
    pool_fd = jobserver.create(pool_path, max(1, o.cores))
    env = dict(os.environ, **{jobserver.ENV: pool_path,
                              "CLEVER_JOBS": str(max(2, o.cores // max(1, o.jobs)))})

    def one(s):
        start = time.time()
        script = "set -euo pipefail\n" + "\n".join(s["script"]) + "\n"
        p = subprocess.run(["bash", "-c", script], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, errors="replace")
        dt = time.time() - start
        ok = p.returncode == 0
        with lock:
            results[s["title"]] = (ok, dt, p.stdout, p.returncode, len(results))
            print(f"== {s['title']}")
            sys.stdout.write(p.stdout if p.stdout.endswith("\n") or not p.stdout else p.stdout + "\n")
            print(f"-- {s['title']}: {'ok' if ok else f'FAIL (exit {p.returncode})'} in {dt:.1f}s"
                  f" [{time.time() - t0:.0f}s elapsed]")
            sys.stdout.flush()

    for s in order:
        if s["exclusive"]:
            one(s)
    with cf.ThreadPoolExecutor(max(1, o.jobs)) as ex:
        list(ex.map(one, [s for s in order if not s["exclusive"]]))

    os.close(pool_fd)
    os.remove(pool_path)

    for s in run:
        times[s["title"]] = round(results[s["title"]][1], 1)
    try:
        os.makedirs(os.path.dirname(TIMES), exist_ok=True)
        json.dump(times, open(TIMES, "w"), indent=1, sort_keys=True)
    except OSError:
        pass

    print("\n== section times")
    for s in sections:
        if s in skipped:
            print(f"  skip  {'':>7}  {s['title']}  ({o.tier} tier: inputs unchanged)")
        else:
            ok, dt, _, _, _ = results[s["title"]]
            print(f"  {'ok  ' if ok else 'FAIL'}  {dt:6.1f}s  {s['title']}")
    # in the order they finished: the first failure is the one that showed up first
    failed = sorted((s for s in sections if s in run and not results[s["title"]][0]),
                    key=lambda s: results[s["title"]][4])
    wall = time.time() - t0
    print(f"{len(run) - len(failed)}/{len(run)} sections passed ({len(skipped)} skipped, "
          f"tier {o.tier}, {o.jobs} jobs) in {wall:.1f}s")
    if failed:
        first = failed[0]
        _, _, out, code, _ = results[first["title"]]
        print(f"\nFAILED: {', '.join(s['title'] for s in failed)}")
        print(f"first failure: {first['title']} (exit {code}); the end of its output:")
        print("\n".join(out.rstrip("\n").splitlines()[-40:]))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
