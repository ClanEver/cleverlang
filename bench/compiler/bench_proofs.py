#!/usr/bin/env python3
"""Do the proofs pay rent? One source, two builds, one run (SPEC-v1 §14.3).

examples/goldilocks_contracts.clvr is compiled without and with `--use-proofs` (the manifest
is produced by `clever prove` first), linked into the same driver
(bench/compiler/contracts/driver.c: `sumFirst` over 4096 elements) and timed as fresh
processes in an alternating order that reverses every other round, after a discarded
warm-up round. Both builds must print the same result. The trap-site counts of the two C
files are printed beside the times, and `clever trust` says which checks the proofs removed.

  python3 bench/compiler/bench_proofs.py [--samples 15] [--reps 20000]
"""
import argparse
import os
import statistics
import subprocess
import sys

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
OUT = os.path.join(ROOT, "out", "bench-proofs")
SRC = os.path.join(ROOT, "examples", "goldilocks_contracts.clvr")
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")


def sh(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT)
    if p.returncode != 0:
        sys.exit(f"command failed: {' '.join(cmd)}\n{p.stderr}")
    return p.stdout


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=15)
    ap.add_argument("--reps", type=int, default=20000)
    o = ap.parse_args(argv)
    if o.samples < 7:
        ap.error("at least 7 samples")
    os.makedirs(OUT, exist_ok=True)
    manifest = os.path.join(OUT, "gc.proofs.json")
    sh([CLEVER, "prove", SRC, "-o", manifest, "--cache", os.path.join(OUT, "cache")])
    exes, traps = {}, {}
    for name, flags in (("without proofs", []), ("with --use-proofs", ["--use-proofs", manifest])):
        tag = "proofs" if flags else "plain"
        cfile = os.path.join(OUT, tag + ".c")
        sh([CLEVER, "c", SRC, "-o", cfile, *flags])
        traps[name] = open(cfile).read().count("__builtin_trap()")
        exe = os.path.join(OUT, tag)
        sh(["clang", "-std=c11", "-O3", cfile, os.path.join(ROOT, "bench", "compiler", "contracts", "driver.c"),
            "-o", exe])
        exes[name] = exe
    names = list(exes)
    times = {n: [] for n in names}
    sums = {}
    for rnd in range(o.samples + 1):
        for n in (names if rnd % 2 == 0 else names[::-1]):
            out = sh([exes[n], str(o.reps)]).split()
            sums[n] = out[0]
            if rnd > 0:
                times[n].append(float(out[1]))
    if len(set(sums.values())) != 1:
        sys.exit(f"results differ: {sums}")
    load = os.getloadavg()
    print(f"load average at start: {load[0]:.1f} {load[1]:.1f} {load[2]:.1f} (shared machine: noisy)")
    print(f"sumFirst, 4096 elements x {o.reps} calls, {o.samples} samples, result {sums[names[0]]}")
    for n in names:
        print(f"  {n:<18} {statistics.median(times[n]):8.4f} ns/element (fastest {min(times[n]):.4f}), "
              f"{traps[n]} trap sites in the C")
    ratios = [b / a for a, b in zip(times[names[0]], times[names[1]])]
    pm = statistics.median(ratios)
    won = sum(1 for r in ratios if r < 1)
    verdict = "win" if pm < 0.95 and won * 3 >= len(ratios) * 2 else "loss" if pm > 1.05 else "tie"
    print(f"  with / without: {pm:.3f}x, faster in {won}/{len(ratios)} rounds: {verdict}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
