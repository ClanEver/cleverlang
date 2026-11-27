#!/usr/bin/env python3
"""Differential fuzzer driver: generate programs, run every target, report mismatches.

    python3 tools/fuzz/fuzz.py --count 5000 [--start 0] [--jobs 16] [--targets ...]
    python3 tools/fuzz/fuzz.py --count 5000 --targets opt --profile opt   # Flow.Optimize

Per seed: `gen.generate(seed)` writes out/fuzz/work/<seed>/p.clvr, then backends.run_all
runs the interpreter, C (-O0, -O2, -O1 with sanitizers) and wasm (direct and via LLVM), and
backends.compare checks interp == model and every backend == interp. A failing seed is
kept under out/fuzz/fail/<seed>/ (p.clvr, calls.txt, report.json, and case.pkl, the AST
that tools/fuzz/reduce.py shrinks); passing work dirs are deleted.
A summary (counts per mismatch kind, trap / value mix) is printed and written to
out/fuzz/summary.json. Exit status 1 if any seed failed.
"""
import argparse
import collections
import concurrent.futures as cf
import json
import os
import pickle
import shutil
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import backends  # noqa: E402
import gen  # noqa: E402

OUT = os.path.join(backends.ROOT, "out", "fuzz")


def one(seed, targets, keep, avoid=(), profile=None, out=OUT, timeout=60):
    try:
        return one_(seed, targets, keep, avoid, profile, out, timeout)
    except Exception as e:  # noqa: BLE001 - a driver crash is a finding, not the end
        return seed, [("error:driver", None, "", f"{type(e).__name__}: {e}")], {}


def one_(seed, targets, keep, avoid, profile, out, timeout):
    work = os.path.join(out, "work", str(seed))
    os.makedirs(work, exist_ok=True)
    t0 = time.time()
    case = gen.generate(seed, parens="all" if seed % 7 == 3 else "min", avoid=avoid,
                        profile=profile)
    src = os.path.join(work, "p.clvr")
    with open(src, "w") as fh:
        fh.write(case.src)
    calls = [(fn, args) for fn, args, _ in case.calls]
    expected = [want for _, _, want in case.calls]
    res = backends.run_all(src, calls, targets, work, timeout=timeout)
    mm = backends.compare(calls, expected, res)
    stats = {"calls": len(calls), "traps": sum(w.startswith("trap:") for w in expected),
             "lines": case.src.count("\n"), "secs": round(time.time() - t0, 2)}
    if mm:
        fail = os.path.join(out, "fail", str(seed))
        shutil.rmtree(fail, ignore_errors=True)
        os.makedirs(fail)
        shutil.copy(src, os.path.join(fail, "p.clvr"))
        with open(os.path.join(fail, "case.pkl"), "wb") as fh:
            pickle.dump(case, fh)
        with open(os.path.join(fail, "calls.txt"), "w") as fh:
            for (fn, args), want in zip(calls, expected):
                fh.write(f"{fn} {' '.join(args)}\t{want.splitlines()[0]}\n")
        with open(os.path.join(fail, "report.json"), "w") as fh:
            json.dump({"seed": seed, "profile": profile, "mismatches": mm, "outputs": res.out,
                       "errors": res.errors, "expected": expected}, fh, indent=1)
    if not keep:
        shutil.rmtree(work, ignore_errors=True)
    return seed, mm, stats


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--count", type=int, default=100)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--targets", default=",".join(backends.ALL_TARGETS),
                    help="comma-separated, `opt` for backends.OPT_TARGETS or `v2` for "
                    "backends.V2_TARGETS")
    ap.add_argument("--profile", default=None, choices=sorted(gen.PROFILE_BY_NAME),
                    help="generate every seed with this profile (default: by seed)")
    ap.add_argument("--keep", action="store_true", help="keep the work dirs of passing seeds")
    ap.add_argument("--avoid-known", action="store_true",
                    help="do not generate names that hit an already-reported bug")
    ap.add_argument("--out", default=OUT,
                    help="work / fail / summary directory (default out/fuzz); give each "
                    "concurrent campaign its own")
    ap.add_argument("--timeout", type=int, default=60,
                    help="seconds per compiler call (native and wasm runs get 3x)")
    ap.add_argument("-q", "--quiet", action="store_true")
    o = ap.parse_args(argv)
    targets = {"opt": backends.OPT_TARGETS, "v2": backends.V2_TARGETS}.get(
        o.targets, tuple(o.targets.split(",")))
    kinds = collections.Counter()
    seeds_by_kind = collections.defaultdict(list)
    tot = collections.Counter()
    failed = 0
    t0 = time.time()
    with cf.ProcessPoolExecutor(o.jobs) as ex:
        avoid = tuple(gen.KNOWN_BAD_NAMES) if o.avoid_known else ()
        futs = [ex.submit(one, s, targets, o.keep, avoid, o.profile, o.out, o.timeout)
                for s in range(o.start, o.start + o.count)]
        for n, fu in enumerate(cf.as_completed(futs), 1):
            seed, mm, st = fu.result()
            tot.update(st)
            if mm:
                failed += 1
                ks = sorted({k for k, *_ in mm})
                for k in ks:
                    kinds[k] += 1
                    seeds_by_kind[k].append(seed)
                if not o.quiet:
                    print(f"seed {seed}: {', '.join(ks)}", flush=True)
            if n % 250 == 0:
                print(f"[{n}/{o.count}] {failed} failing, {time.time() - t0:.0f}s", flush=True)
    summary = {"programs": o.count, "start": o.start, "profile": o.profile,
               "targets": list(targets), "failing": failed,
               "calls": tot["calls"], "trapping_calls": tot["traps"],
               "source_lines": tot["lines"], "secs": round(time.time() - t0, 1),
               "kinds": dict(kinds),
               "seeds": {k: sorted(v)[:50] for k, v in seeds_by_kind.items()}}
    os.makedirs(o.out, exist_ok=True)
    with open(os.path.join(o.out, "summary.json"), "w") as fh:
        json.dump(summary, fh, indent=1)
    print(json.dumps({k: v for k, v in summary.items() if k != "seeds"}, indent=1))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
