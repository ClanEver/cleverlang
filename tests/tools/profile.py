#!/usr/bin/env python3
"""Tests of the measurement tools (SPEC-v2 §7.6); run by tests/tools/profile.sh.

1. Counting build (§7.3): tests/cases/chk_loops.clvr and chk_paths.clvr with drivers whose
   guard executions are counted by hand below (trip count x surviving guards on the path).
2. clever profile (§7.1): a driver whose `hot` export does about 50 times the work of `cold`
   gives `hot` at least 80% of their samples; a driver that touches 64 MiB has a maximum RSS
   of at least 64 MiB.
3. clever asm (§7.4): add4 of tests/cases/carry_basic.clvr is four add-with-carry
   instructions on arm64 (one `adds`, three `adcs`, as tests/asm/add4.toml pins).
4. perf_expect.py (§7.5) fails on a planted regression: `--opt-off linear` raises the vesta
   check count, and the failure names the entry.
5. ablate.py (§7.2) runs, and turning `linear` off does not change a program's output.
"""
import json
import os
import platform
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import measure  # noqa: E402

OUT = os.path.join(ROOT, "out", "tools-measure")
CLEVER = measure.clever_bin()
CASES = os.path.join(ROOT, "tests", "tools", "cases")
fails = 0


def report(ok, what, detail=""):
    global fails
    print(f"{'ok  ' if ok else 'FAIL'} {what}" + (f": {detail}" if detail else ""))
    fails += not ok


# (function, line, col) -> executions, every surviving guard listed; one call each
HAND = {
    "chk_loops": {
        # grows(a, 0, 5): a[k] in each of 5 iterations
        ("grows", 46, 14): 5,
        # even(a, 4): the `requires n <= 4` of evens, checked once at the call; no guard left
        # in the loop of evens
        ("even", 6, 12): 1,
        # twice4(a, 3): the precondition once, a[j] in each of 3 iterations of twice
        ("twice4", 18, 12): 1, ("twice$impl", 23, 14): 3,
        # wrapped(a, 5): the precondition and a[x], once each
        ("wrapped", 54, 12): 1, ("wrapped", 56, 3): 1,
        # sites in functions every call reaches through an inlined copy instead
        ("evens", 6, 12): 0, ("twice", 18, 12): 0, ("wrapReq", 54, 12): 0,
        ("wrapReq", 56, 3): 0, ("wrapReq$impl", 56, 3): 0,
    },
    "chk_paths": {
        # paths16(a, 1, 0, 1, 0): the overflow check of k + 1 and the bounds check, once each
        ("paths16", 19, 5): 1, ("paths16", 19, 3): 1,
        ("afterArm", 25, 3): 1,     # afterArm(a, 3)
        ("afterLoop", 31, 3): 1,    # afterLoop(a, 3, 10): after the loop, once
        ("reassigned", 39, 12): 1,  # reassigned(a, 2, 7) reaches it, (a, 9, 7) returns 0
    },
}
ENTRIES = {"chk_loops": {"twice$impl": 1, "grows": 1, "evens": 0},
           "chk_paths": {"reassigned": 2}}


def counts():
    for case, want in HAND.items():
        cfile = os.path.join(OUT, case + "_counts.c")
        exe = os.path.join(OUT, case + "_counts")
        measure.clever_c(os.path.join(ROOT, "tests", "cases", case + ".clvr"), cfile,
                         ["--count-checks"])
        measure.link([cfile, os.path.join(CASES, f"counts_{case}.c")], exe, ["-O2"])
        path = os.path.join(OUT, case + "_counts.json")
        r = measure.run_rusage(exe, [], env=dict(os.environ, CLEVER_COUNTS=path))
        if r["exit"] != 0:
            report(False, f"counting build of {case}", r["stderr"])
            continue
        d = json.load(open(path))
        got = {(s["func"], s["line"], s["col"]): s["count"] for s in d["sites"]}
        report(got == want, f"counting build of {case}: guard executions",
               "" if got == want else f"got {got}")
        ent = {f["name"]: f["entries"] for f in d["functions"]}
        bad = {f: ent.get(f) for f, n in ENTRIES[case].items() if ent.get(f) != n}
        report(not bad, f"counting build of {case}: function entries", str(bad) if bad else "")


def profile():
    src = os.path.join(CASES, "prof_hot.clvr")
    rep = measure.profile(src, os.path.join(CASES, "prof_hot.c"), samples=1, hz=1000,
                          args=["300000000", "64"], workdir=os.path.join(OUT, "prof"))
    f = rep["functions"]
    hot, cold = f.get("hot", 0), f.get("cold", 0)
    report(hot + cold > 0 and hot >= 0.8 * (hot + cold),
           "profile: the hot function gets most samples", f"hot {hot}, cold {cold}")
    rss = rep["runs"][0]["maxrss_bytes"]
    report(rss >= 64 << 20, "profile: maximum RSS of a 64 MiB driver", measure.fmt_bytes(rss))
    c = rep["runs"][0]["counters"]
    report(all(("value" in v) != ("error" in v) for v in c.values()),
           "profile: each counter has a value or a reason",
           "; ".join(f"{k}: {v.get('value', v.get('error'))}" for k, v in c.items()))
    r = subprocess.run([CLEVER, "profile", src, "--driver", os.path.join(CASES, "prof_hot.c"),
                        "--samples", "1", "--", "1000000"], capture_output=True, text=True)
    report(r.returncode == 0 and "machine:" in r.stdout and "max RSS" in r.stdout,
           "clever profile prints the report",
           r.stderr.strip()[-200:])


def asm():
    if platform.machine() not in ("arm64", "aarch64"):
        print("skip clever asm: needs arm64")
        return
    r = subprocess.run([CLEVER, "asm", os.path.join(ROOT, "tests/cases/carry_basic.clvr"),
                        "--fn", "add4", "--json"], capture_output=True, text=True)
    if r.returncode != 0:
        report(False, "clever asm add4", r.stderr)
        return
    h = json.loads(r.stdout)[0]["histogram"]
    report(h["carry"] == 4 and h["mul"] == 0, "clever asm: add4 has 4 add-with-carry", str(h))


def perf_expect():
    exp = os.path.join(ROOT, "tests", "perf", "expect", "checks.toml")
    r = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "perf_expect.py"),
                        "--opt-off", "linear", exp, "check executions"],
                       capture_output=True, text=True)
    report(r.returncode == 1 and "FAIL checks: vesta msm 2048 c=9 check executions" in r.stdout,
           "perf_expect.py fails on a planted regression (--opt-off linear)",
           r.stdout.strip())


def ablate():
    r = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "ablate.py"),
                        os.path.join(CASES, "prof_hot.clvr"), "--driver",
                        os.path.join(CASES, "prof_hot.c"), "--phases", "linear,inline",
                        "--samples", "2", "--", "20000000"], capture_output=True, text=True)
    report(r.returncode == 0 and "linear" in r.stdout and "paired median" in r.stdout,
           "ablate.py runs and reports each phase", (r.stdout + r.stderr).strip()[-300:])


def main():
    os.makedirs(OUT, exist_ok=True)
    sections = sys.argv[1:] or ["counts", "profile", "asm", "perf_expect", "ablate"]
    for s in sections:
        globals()[s]()
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
