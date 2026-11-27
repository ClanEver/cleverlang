#!/usr/bin/env python3
"""Field-arithmetic benchmarks: Clever against Rust in one alternating run (SPEC-v1 §14.1).

Workloads (bench/crypto/fields/fp381): BLS12-381 Montgomery multiplication, six limbs (Fq,
381 bits) and four limbs (Fr, 255 bits), `examples/mont.clvr` against
  * ark-ff 0.5 (pure Rust; its asm feature is x86-64 only) and
  * blst 0.3 (hand-written aarch64 assembly), called through its own C entry points
    `blst_fp_mul` / `blst_fr_mul`, which have the driver's signature.
Every implementation is linked into the same C driver (driver.c: same buffers, a chain of
dependent multiplications) and must print the same checksum.

Protocol: fresh processes, the order alternates and reverses every other round, one
discarded warm-up round, medians, fastest sample, median of the paired ratios and rounds
won. Verdict: win if the paired median is below 0.95 and Clever is faster in at least two
thirds of the rounds, loss above 1.05, tie otherwise. The machine is shared: the load
average at the start is printed, and numbers from different runs are not comparable.

  python3 bench/crypto/fields/bench_fields.py [--samples 15] [--iters 4000000] [--source F.clvr] [--json out.json]
"""
import argparse
import json
import os
import statistics
import subprocess
import sys

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
DIR = os.path.join(ROOT, "bench", "crypto", "fields", "fp381")
OUT = os.path.join(ROOT, "out", "bench-fields")

WORKLOADS = [  # (label, limbs, clever export, [(baseline label, rust symbol)])
    ("Fq mul (6 limbs, 381 bits)", 6, "mont6", [("ark-ff", "base_ark_fq_mul"), ("blst (asm)", "blst_fp_mul")]),
    ("Fr mul (4 limbs, 255 bits)", 4, "mont4", [("ark-ff", "base_ark_fr_mul"), ("blst (asm)", "blst_fr_mul")]),
]


def sh(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if p.returncode != 0:
        sys.exit(f"command failed: {' '.join(cmd)}\n{p.stderr}")
    return p.stdout


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=15)
    ap.add_argument("--iters", type=int, default=4000000)
    ap.add_argument("--source", default=os.path.join(ROOT, "examples", "mont.clvr"))
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    ap.add_argument("--use-proofs", default=None, help="proof manifest passed to `clever c`")
    ap.add_argument("--json", default=None)
    o = ap.parse_args(argv)
    if o.samples < 7:
        ap.error("at least 7 samples")
    os.makedirs(OUT, exist_ok=True)
    cfile = os.path.join(OUT, "mont.c")
    sh([o.clever, "c", o.source, "-o", cfile] + (["--use-proofs", o.use_proofs] if o.use_proofs else []))
    obj = os.path.join(OUT, "mont.o")
    sh([o.cc, "-std=c11", "-O3", "-c", cfile, "-o", obj])
    sh(["cargo", "build", "--release", "--quiet"], cwd=os.path.join(DIR, "rust"))
    lib = os.path.join(DIR, "rust", "target", "release", "libfp381_baseline.a")
    exes = {}
    for label, limbs, export, baselines in WORKLOADS:
        for name, sym, extra in [("Clever", export, [obj])] + [(n, s, [lib]) for n, s in baselines]:
            exe = os.path.join(OUT, f"{export}_{sym}")
            sh([o.cc, "-O2", f"-DMUL={sym}", f"-DLIMBS={limbs}", os.path.join(DIR, "driver.c"),
                *extra, "-o", exe])
            exes[(label, name)] = exe
    load = os.getloadavg()
    print(f"load average at start: {load[0]:.1f} {load[1]:.1f} {load[2]:.1f} (shared machine: noisy)")
    print(f"toolchains: {sh([o.cc, '--version']).splitlines()[0]}; {sh(['rustc', '--version']).strip()}")
    report = {"load": load, "samples": o.samples, "iters": o.iters, "rows": []}
    for label, limbs, export, baselines in WORKLOADS:
        names = ["Clever"] + [n for n, _ in baselines]
        times = {n: [] for n in names}
        sums = {}
        for rnd in range(o.samples + 1):
            order = names if rnd % 2 == 0 else list(reversed(names))
            for n in order:
                out = sh([exes[(label, n)], str(o.iters)]).split()
                sums.setdefault(n, out[0])
                if out[0] != sums[n]:
                    sys.exit(f"{label}: {n} is not deterministic")
                if rnd > 0:  # round 0 is the warm-up
                    times[n].append(float(out[1]))
        if len(set(sums.values())) != 1:
            sys.exit(f"{label}: results differ: {sums}")
        print(f"\n{label}: {o.iters} chained multiplications, {o.samples} samples, checksum {sums['Clever']}")
        print(f"  {'implementation':<14} {'median ns':>10} {'fastest ns':>11}   paired ratio (Clever / it)   rounds won   verdict")
        med = {n: statistics.median(times[n]) for n in names}
        print(f"  {'Clever':<14} {med['Clever']:>10.2f} {min(times['Clever']):>11.2f}")
        for n in names[1:]:
            ratios = [c / b for c, b in zip(times["Clever"], times[n])]
            pm = statistics.median(ratios)
            won = sum(1 for r in ratios if r < 1)
            verdict = ("win" if pm < 0.95 and won * 3 >= len(ratios) * 2 else
                       "loss" if pm > 1.05 else "tie")
            print(f"  {n:<14} {med[n]:>10.2f} {min(times[n]):>11.2f}   {pm:>10.3f}x "
                  f"{'':<16} {won:>2}/{len(ratios):<8} {verdict}")
            report["rows"].append({"workload": label, "baseline": n, "clever_ns": med["Clever"],
                                   "baseline_ns": med[n], "paired_ratio": pm, "won": won,
                                   "rounds": len(ratios), "verdict": verdict})
    if o.json:
        json.dump(report, open(o.json, "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
