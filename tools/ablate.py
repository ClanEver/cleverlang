#!/usr/bin/env python3
"""Phase ablation (SPEC-v2 §7.2).

  python3 tools/ablate.py F.clvr --driver D.c --phases linear,sched [--samples 7] [--hz 1000]
                          [--cc-flags "-O3"] [-- driver args]

Builds F.clvr with the driver as `clever profile` does (runtime/clever_prof.c, clang -O3):
the baseline and one build per phase with `--opt-off PHASE`. Runs them alternating in one
session (round r starts with build r mod k, so no build always runs first) and prints, per
phase, the paired median ratio phase-off / baseline of the region wall time (the
clv_prof_begin/end region, else the whole process), of user-space instructions where the
platform counts them, and the static trap sites of each build. Every build must print the
same output as the baseline: a phase only removes checks, it never changes a result.

A ratio above 1 means the phase helps (turning it off is slower). Same-session numbers only;
a difference under 5% is a tie (§0.3 rule 5). The machine label and the load average before
and after are printed with the table.
"""
import argparse
import json
import os
import shlex
import statistics
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import measure  # noqa: E402
from perf_expect import trap_sites  # noqa: E402


def main(argv):
    if "--" in argv:
        i = argv.index("--")
        argv, dargs = argv[:i], argv[i + 1:]
    else:
        dargs = []
    ap = argparse.ArgumentParser(prog="ablate.py")
    ap.add_argument("src")
    ap.add_argument("--driver", required=True)
    ap.add_argument("--phases", required=True)
    ap.add_argument("--samples", type=int, default=7)
    ap.add_argument("--hz", type=int, default=1000)
    ap.add_argument("--cc-flags", default="-O3")
    ap.add_argument("--keep", help="build directory to keep")
    a = ap.parse_args(argv)
    phases = [p for p in a.phases.split(",") if p]
    work = a.keep or tempfile.mkdtemp(prefix="clever-ablate-")
    os.makedirs(work, exist_ok=True)
    cflags = shlex.split(a.cc_flags)
    builds = [("baseline", [])] + [(p, ["--opt-off", p]) for p in phases]
    exes, sites = {}, {}
    try:
        for name, flags in builds:
            cfile = os.path.join(work, f"{name}.c")
            measure.clever_c(a.src, cfile, flags)
            sites[name] = trap_sites(open(cfile).read())
            exes[name] = os.path.join(work, name)
            measure.link([cfile, a.driver], exes[name], cflags)
    except measure.Fail as e:
        print(f"ablate.py: {e}", file=sys.stderr)
        return 1
    label = measure.machine()
    load0 = os.getloadavg()
    times = {n: [] for n, _ in builds}
    insns = {n: [] for n, _ in builds}
    want = None
    k = len(builds)
    for r in range(a.samples):
        for j in range(k):
            name = builds[(r + j) % k][0]
            rep = os.path.join(work, f"{name}.json")
            res = measure.run_rusage(exes[name], dargs, report=rep, hz=a.hz)
            if res["exit"] != 0:
                print(f"ablate.py: {name}: exit {res['exit']}: {res['stderr'].strip()}",
                      file=sys.stderr)
                return 1
            if want is None:
                want = res["stdout"]
            elif res["stdout"] != want:
                print(f"ablate.py: {name} printed a different result than the other builds",
                      file=sys.stderr)
                return 1
            prof = json.load(open(rep))
            times[name].append(prof["wall_ns"] / 1e9)
            insns[name].append(prof["counters"]["instructions"].get("value"))
    load1 = os.getloadavg()
    region = prof["region"]
    print(f"machine: {measure.str_label(label)}")
    print(f"load average before {' '.join(f'{x:.2f}' for x in load0)}, "
          f"after {' '.join(f'{x:.2f}' for x in load1)}")
    print(f"{a.src} with {a.driver} {' '.join(dargs)}".rstrip())
    print(f"{a.samples} alternating rounds; time: {'the region' if region else 'the whole process'}")
    have_ins = all(v is not None for v in insns["baseline"])
    hdr = f"{'phase off':<10} {'trap sites':>10} {'median s':>10} {'paired median':>14}"
    if have_ins:
        hdr += f" {'instructions':>16} {'ratio':>7}"
    print(hdr)
    base = times["baseline"]
    for name, _ in builds:
        t = times[name]
        ratio = statistics.median(x / y for x, y in zip(t, base))
        tie = "" if name == "baseline" else ("  (tie)" if abs(ratio - 1) < 0.05 else "")
        line = f"{name:<10} {sites[name]:>10} {statistics.median(t):>10.4f} {ratio:>14.3f}"
        if have_ins:
            ins = statistics.median(insns[name])
            line += f" {int(ins):>16,} {ins / statistics.median(insns['baseline']):>7.3f}"
        print(line + tie)
    if not have_ins:
        err = prof["counters"]["instructions"].get("error", "")
        print(f"instructions: not available: {err}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
