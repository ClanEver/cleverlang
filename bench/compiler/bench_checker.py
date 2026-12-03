#!/usr/bin/env python3
"""Gate 1 checker measurement (SPEC-v3 §9.3 K3, §9.6). Run on the host, under the host lock.

Three measurements, all in one session:

1. **Clever's checker** (`clever kernel bench`): for every law proved `by bv` in the corpus,
   the translation from Core (fromCore), the CNF the kernel rebuilds, the solver (CaDiCaL,
   untrusted) and the kernel's check of the solver's LRAT certificate; and the translation of
   every definition of lib/ and examples/ to kernel terms (the K1 input). Each file is run
   `--runs` times; the minimum of each figure is kept.
2. **Bend's checker** on its own corpus (`bench/checker/defs_12800`, the 12,800-definition
   figure Clever's design started from), when a Bend checkout and `bun` are present (`--bend DIR`): best of
   three, as Bend's gates/perf.ts measures it.
3. **Compile time without proofs** (`--compile-against OTHER_CLEVER`): `clever c` of every
   corpus program with this compiler and with another one (built from the commit before the
   kernel), alternating, best of `--runs`; the kernel must not slow builds that check no
   proofs.

No ratio between (1) and (2) is printed: the inputs are not comparable. Clever's kernel
checks LRAT certificates of bit-vector laws; Bend's checker type-checks dependent
definitions, and neither can check the other's corpus (SPEC-v3 §9.7).

  python3 bench/compiler/bench_checker.py [--runs 3] [--bend /path/to/bend]
      [--compile-against /path/to/clever] [--json OUT.json]
"""
import argparse
import glob
import json
import os
import shutil
import statistics
import subprocess
import sys
import time

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")

# files with laws proved `by bv`
LAW_FILES = [
    "examples/goldilocks.clvr",
    "examples/goldilocks_laws.clvr",
    "examples/u128.clvr",
    "lib/crypto/sha256.clvr",
    "lib/crypto/sha512.clvr",
    "lib/crypto/mlkem768.clvr",
]


def corpus():
    fs = sorted(glob.glob(os.path.join(ROOT, "lib", "crypto", "*.clvr")))
    fs += sorted(glob.glob(os.path.join(ROOT, "examples", "*.clvr")))
    return [os.path.relpath(f, ROOT) for f in fs]


def run(cmd, cwd=ROOT, ok=(0,)):
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd)
    if p.returncode not in ok:
        sys.exit(f"command failed ({p.returncode}): {' '.join(cmd)}\n{p.stdout[-2000:]}\n{p.stderr[-2000:]}")
    return p.stdout


def fields(words):
    return {words[i]: int(words[i + 1]) for i in range(0, len(words) - 1, 2) if words[i + 1].isdigit()}


def kernel_bench(clever, files, runs):
    """{file: translate dict}, {(file, law): law dict}: minimum over `runs` of each figure."""
    trans, laws = {}, {}
    for _ in range(runs):
        for f in files:
            out = run([clever, "kernel", "bench", f], ok=(0, 4))
            for line in out.splitlines():
                w = line.split()
                if w[:1] == ["translate"]:
                    d = fields(w[2:])
                    old = trans.get(f)
                    trans[f] = d if old is None else {k: min(v, old[k]) if k == "us" else v for k, v in d.items()}
                elif w[:1] == ["law"]:
                    key = (w[1], w[2])
                    d = fields(w[4:])
                    d["verdict"] = w[3]
                    old = laws.get(key)
                    if old is None:
                        laws[key] = d
                    else:
                        if d["verdict"] != "proven":
                            old["verdict"] = d["verdict"]
                        for k, v in d.items():
                            if k.endswith("_us"):
                                old[k] = min(old.get(k, v), v)
    return trans, laws


def bend_bench(bend, runs=3):
    bun = shutil.which("bun") or os.path.expanduser("~/.bun/bin/bun")
    main = os.path.join(bend, "bend2", "main.ts")
    src = os.path.join(bend, "bench", "checker", "defs_12800", "main.bend")
    if not (os.path.exists(bun) and os.path.exists(main) and os.path.exists(src)):
        return None
    rev = run(["git", "-C", bend, "rev-parse", "--short", "HEAD"]).strip()
    best = None
    for _ in range(runs):
        t0 = time.perf_counter()
        p = subprocess.run([bun, main, src], capture_output=True, text=True, cwd=bend)
        t = time.perf_counter() - t0
        if p.returncode != 0 or "ALL PROOFS CHECK" not in p.stdout:
            return {"error": (p.stdout + p.stderr)[-500:], "rev": rev}
        best = t if best is None else min(best, t)
    return {"defs": 12800, "seconds": best, "rev": rev}


def compile_bench(a, b, files, runs):
    """Best-of-`runs` wall time of `clever c F -o out` for compilers a and b, alternating."""
    out = os.path.join(ROOT, "out", "bench-checker")
    os.makedirs(out, exist_ok=True)
    times = {a: {}, b: {}}
    outputs = {a: {}, b: {}}
    for r in range(runs + 1):  # round 0 is a discarded warm-up
        order = (a, b) if r % 2 == 0 else (b, a)
        for f in files:
            for c in order:
                dst = os.path.join(out, ("a" if c == a else "b") + "_" + os.path.basename(f) + ".c")
                t0 = time.perf_counter()
                p = subprocess.run([c, "c", f, "-o", dst], capture_output=True, text=True, cwd=ROOT)
                t = time.perf_counter() - t0
                if p.returncode != 0:
                    times[c][f] = None
                    continue
                if r == 0:
                    with open(dst) as h:
                        outputs[c][f] = h.read()
                    continue
                if times[c].get(f, 0) is not None:
                    times[c][f] = min(times[c].get(f, t), t)
    rows = []
    for f in files:
        ta, tb = times[a].get(f), times[b].get(f)
        if ta is None or tb is None:
            continue
        rows.append({"file": f, "this_s": ta, "other_s": tb, "same_c": outputs[a].get(f) == outputs[b].get(f)})
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--clever", default=CLEVER)
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--bend", default=os.environ.get("BEND", "../bend"))
    ap.add_argument("--compile-against", default=None)
    ap.add_argument("--no-laws", action="store_true", help="skip measurement 1's laws (translation only)")
    ap.add_argument("--json", default=None)
    args = ap.parse_args()

    res = {"host": os.uname().nodename, "machine": os.uname().machine}
    files = corpus()

    trans, _ = kernel_bench(args.clever, [f for f in files if f not in LAW_FILES] if not args.no_laws else files, args.runs)
    laws = {}
    if not args.no_laws:
        t2, laws = kernel_bench(args.clever, LAW_FILES, args.runs)
        trans.update(t2)
    defs = sum(d["defs"] for d in trans.values())
    total = sum(d["of"] for d in trans.values())
    us = sum(d["us"] for d in trans.values())
    print(f"Clever kernel, K1 translation: {defs} of {total} definitions of lib/crypto and examples/ "
          f"translate, {us / 1e6:.3f} s ({defs / max(us, 1) * 1e6:,.0f} definitions/s)")
    res["translate"] = {"defs": defs, "of": total, "seconds": us / 1e6}

    if laws:
        print()
        print(f"{'law':44} {'nodes':>7} {'vars':>8} {'clauses':>9} {'lrat KB':>8} {'solver s':>9} {'kernel s':>9}")
        sk = ss = 0
        bad = 0
        rows = []
        for (f, l), d in sorted(laws.items()):
            name = f"{os.path.splitext(os.path.basename(f))[0]}.{l}"
            if d["verdict"] != "proven":
                bad += 1
                print(f"{name:44} {d['verdict']}")
                continue
            ss += d["solve_us"]
            sk += d["kernel_us"]
            print(f"{name:44} {d['nodes']:>7} {d['vars']:>8} {d['clauses']:>9} {d['lrat_bytes'] / 1024:>8.0f} "
                  f"{d['solve_us'] / 1e6:>9.3f} {d['kernel_us'] / 1e6:>9.3f}")
            rows.append({"file": f, "law": l, **d})
        n = len(rows)
        print(f"{n} laws proven by the kernel ({bad} not): solver {ss / 1e6:.2f} s, kernel recheck {sk / 1e6:.2f} s; "
              f"median kernel {statistics.median([r['kernel_us'] for r in rows]) / 1e3:.0f} ms per law")
        res["laws"] = rows
        res["solver_s"] = ss / 1e6
        res["kernel_s"] = sk / 1e6
        if bad:
            res["failed"] = bad

    if args.bend and os.path.isdir(args.bend):
        b = bend_bench(args.bend)
        res["bend"] = b
        print()
        if b is None:
            print("Bend: checkout or bun not found; not measured")
        elif "error" in b:
            print(f"Bend {b['rev']}: defs_12800 did not check: {b['error']}")
        else:
            print(f"Bend {b['rev']} checker, defs_12800 (same session): {b['seconds']:.3f} s "
                  f"({b['defs'] / b['seconds']:,.0f} definitions/s)")
        print("No ratio: Bend type-checks dependent definitions, Clever's kernel rechecks LRAT "
              "certificates of bit-vector laws; neither checks the other's corpus (SPEC-v3 §9.7).")

    if args.compile_against:
        rows = compile_bench(args.clever, args.compile_against, files, args.runs)
        ta = sum(r["this_s"] for r in rows)
        tb = sum(r["other_s"] for r in rows)
        same = all(r["same_c"] for r in rows)
        print()
        print(f"Compile time without proofs, clever c over {len(rows)} programs (best of {args.runs}): "
              f"this {ta:.3f} s, other {tb:.3f} s, ratio {ta / tb:.3f}; C output identical: {same}")
        worst = max(rows, key=lambda r: r["this_s"] / r["other_s"])
        print(f"  worst file: {worst['file']} {worst['this_s']:.3f} s vs {worst['other_s']:.3f} s")
        res["compile"] = {"this_s": ta, "other_s": tb, "same_c": same, "rows": rows}

    if args.json:
        with open(args.json, "w") as h:
            json.dump(res, h, indent=1)
    return 1 if res.get("failed") else 0


if __name__ == "__main__":
    sys.exit(main())
