#!/usr/bin/env python3
"""Compare the same Lean compiler with and without Flow optimization.

Build first with `lake build clever`, then run this script. Every sample runs all builds
and the Rust oracle in one alternating order (reversed on odd samples), each with one
warmup per process, and the summary uses medians instead of a single best run. The
differential suite (`tests/run.sh`, with and without `--no-opt`) checks all output lanes;
this benchmark checks the XOR of the lanes against the oracle on every timed run.
"""
import argparse
import json
from pathlib import Path
import re
import statistics
import subprocess

import os
import sys
from pathlib import Path

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.toml").exists())
sys.path.insert(0, str(ROOT / "tools"))

import c_harness
import clvsig

FN = "perm_chain_xor_fast"


def run(args):
    return subprocess.check_output([str(x) for x in args], cwd=ROOT, text=True)


def timed(output):
    result = re.search(r"^R (\d+)$", output, re.M)
    time = re.search(r"^TIME ([\d.]+)$", output, re.M)
    if not result or not time:
        raise RuntimeError(output)
    return int(result[1]), float(time[1])


def oracle_timed(output):
    """`oracle perm N` (bench/poseidon2/rust): 12 lanes, then `# perm xN: T ms, ...`."""
    lanes = [int(x) for x in output.splitlines() if x.isdecimal()]
    time = re.search(r"# perm x\d+: ([\d.]+) ms", output)
    if len(lanes) != 12 or not time:
        raise RuntimeError(output)
    xor = 0
    for lane in lanes:
        xor ^= lane
    return xor, float(time[1])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=100000)
    ap.add_argument("--samples", type=int, default=7)
    ap.add_argument("--out", type=Path, default=ROOT / "out/optimizer-bench")
    ap.add_argument("--cc", default="clang")
    ap.add_argument("--node", default="node")
    args = ap.parse_args()
    if args.n < 1 or args.samples < 1:
        ap.error("n and samples must be positive")
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    source = ROOT / "examples/poseidon2.clv"
    compiler = ROOT / ".lake/build/bin/clever"
    oracle = ROOT / "bench/poseidon2/rust/target/release/oracle"
    sig = clvsig.signatures(source.read_text())[FN]
    harness = args.out / "harness.c"
    harness.write_text(c_harness.generate([sig], [], bench=True))
    cases = []
    for mode in ("baseline", "optimized"):
        dest = args.out / mode
        dest.mkdir(exist_ok=True)
        flags = ["--no-opt"] if mode == "baseline" else []
        run([compiler, "c", source, *flags, "-o", dest / "program.c"])
        run([args.cc, "-std=c11", "-O3", "-c", dest / "program.c", "-o", dest / "program.o"])
        run([args.cc, "-std=c11", "-O2", "-w", harness, dest / "program.o", "-o", dest / "bench"])
        run([compiler, "wasm", source, "--direct", *flags, "-o", dest / "program.wasm"])
        spec = {"wasm": str(dest / "program.wasm"), "sigs": {FN: sig.json()},
                "calls": [[FN, [str(args.n)]]], "bench": True, "reps": 1}
        (dest / "spec.json").write_text(json.dumps(spec))
        cases += [(f"C/{mode}", [dest / "bench", "1", FN, str(args.n)], timed),
                  (f"Wasm/{mode}", [args.node, ROOT / "tools/wasm_run.mjs", dest / "spec.json"],
                   timed)]
    cases.append(("Rust/native", [oracle, "perm", str(args.n)], oracle_timed))
    expected, _ = oracle_timed(run([oracle, "perm", str(args.n)]))
    times = {name: [] for name, _, _ in cases}
    for k in range(args.samples):
        for name, command, parse in (cases if k % 2 == 0 else list(reversed(cases))):
            result, milliseconds = parse(run(command))
            if result != expected:
                raise RuntimeError(f"{name}: {result} != oracle {expected}")
            times[name].append(milliseconds)
        print(f"sample {k + 1}/{args.samples}: outputs match", flush=True)
    summary = {name: {"ms": xs, "median_ns": statistics.median(xs) * 1e6 / args.n}
               for name, xs in times.items()}
    for name, result in summary.items():
        print(f"{name:18} {result['median_ns']:9.1f} ns/permutation")
    for target in ("C", "Wasm"):
        base = summary[f"{target}/baseline"]["median_ns"]
        opt = summary[f"{target}/optimized"]["median_ns"]
        print(f"{target}: {(1 - opt / base) * 100:.1f}% less time ({base / opt:.3f}x speedup)")
    rust = summary["Rust/native"]["median_ns"]
    print(f"C/optimized vs Rust/native: {summary['C/optimized']['median_ns'] / rust:.3f}x Rust's time")
    (args.out / "results.json").write_text(json.dumps(
        {"n": args.n, "samples": args.samples, "xor": str(expected), "timings": summary}, indent=2) + "\n")


if __name__ == "__main__":
    main()
