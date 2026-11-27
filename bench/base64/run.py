#!/usr/bin/env python3
"""Build, validate and compare padded Base64 encoding against pinned simdutf.

Supply a checkout of simdutf at SIMDUTF_REV; the benchmark never downloads code.
All C/C++ uses the same compiler family, -O3 -mcpu=native, separate translation
units, no LTO. Buffers are allocated before timing; one core, repeated hot input.
Each sample is a fresh process. Orders alternate, warmups are discarded, all
outputs are checked. JSON retains every sample and paired ratio.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
SIMDUTF_REV = "63e59983e8f7c3eda3e90d0d9b8125f203496cc4"

def run(args, **kw):
    return subprocess.check_output([str(a) for a in args], text=True, **kw).strip()

def cpu_name():
    try:
        return run(["sysctl", "-n", "machdep.cpu.brand_string"], stderr=subprocess.DEVNULL)
    except subprocess.CalledProcessError:
        return platform.machine() + " (CPU model unavailable in sandbox)"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--simdutf", type=Path, required=True)
    p.add_argument("--out", type=Path, default=ROOT / "out/base64")
    p.add_argument("--rounds", type=int, default=15)
    p.add_argument("--sizes", default="0,1,2,3,16,32,64,256,1024,16384,65536,1048576")
    p.add_argument("--target-ms", type=float, default=50)
    p.add_argument("--no-build", action="store_true")
    p.add_argument("--no-check", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--lock", type=Path, help="Optional shared host benchmark lock directory")
    o = p.parse_args()
    o.out.mkdir(parents=True, exist_ok=True)
    rev = run(["git", "-C", o.simdutf, "rev-parse", "HEAD"])
    if rev != SIMDUTF_REV:
        raise SystemExit(f"Expected simdutf {SIMDUTF_REV}, got {rev}")
    flags = ["-O3", "-mcpu=native"]
    if o.sanitize:
        flags = ["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"]
    exe = o.out / "bench"
    if not o.no_build:
        run([ROOT / ".lake/build/bin/clever", "c", HERE / "encode.clvr", "-o", o.out / "encode.c"])
        run(["clang", *flags, "-c", o.out / "encode.c", "-o", o.out / "encode.o"])
        run(["clang++", *flags, "-std=c++17", "-I"+str(o.simdutf / "include"),
             "-I"+str(o.simdutf / "src"), "-c", o.simdutf / "src/simdutf.cpp", "-o", o.out / "simdutf.o"])
        run(["clang++", *flags, "-std=c++17", "-I"+str(o.simdutf / "include"),
             HERE / "bench.cpp", o.out / "encode.o", o.out / "simdutf.o", "-o", exe])
    if not o.no_check:
        print(run([exe, "check"]), flush=True)
    if o.sanitize:
        return
    report = {"simdutf_commit": rev, "simdutf_backend": run([exe, "info"]),
              "compiler": run(["clang", "--version"]), "flags": flags,
              "clever_commit": run(["git", "-C", ROOT, "rev-parse", "HEAD"]),
              "platform": platform.platform(), "machine": cpu_name(),
              "source_sha256": hashlib.sha256((HERE / "encode.clvr").read_bytes()).hexdigest(),
              "generated_c_sha256": hashlib.sha256((o.out / "encode.c").read_bytes()).hexdigest(),
              "clever_binary_sha256": hashlib.sha256((ROOT / ".lake/build/bin/clever").read_bytes()).hexdigest(),
              "lock": str(o.lock) if o.lock else None,
              "rounds": o.rounds, "load_start": os.getloadavg(), "rows": []}
    # Do not remove another process's lock, including an apparently stale one.
    if o.lock:
        o.lock.mkdir()
        (o.lock / "key").write_text(f"base64 pid {os.getpid()} {time.ctime()}\n")
    try:
        for size in map(int, o.sizes.split(",")):
            implementations = ["clever", "simdutf", "scalar"]
            probe = max(10, 1_000_000 // (size+1))
            def sample(impl, iters):
                ns, checksum = run([exe, impl, size, iters]).split()
                return float(ns), checksum
            estimates = [sample(impl, probe)[0] for impl in implementations]
            # Equal call counts for every implementation; calibrate against fastest.
            iters = max(10, min(50_000_000, int(o.target_ms * 1e6 / min(estimates))))
            data = {impl: [] for impl in implementations}
            checksum = None
            load = os.getloadavg()
            for r in range(-1, o.rounds):
                order = implementations if r % 2 == 0 else implementations[::-1]
                for impl in order:
                    ns, cs = sample(impl, iters)
                    if checksum is not None and checksum != cs:
                        raise RuntimeError("Cross-implementation checksum mismatch")
                    checksum = cs
                    if r >= 0:
                        data[impl].append(ns)
            paired = [a/b for a, b in zip(data["clever"], data["simdutf"])]
            med = {impl: statistics.median(v) for impl, v in data.items()}
            ratio = statistics.median(paired)
            row = {"bytes": size, "iterations": iters, "samples_ns": data,
                   "median_ns": med, "paired_ratios": paired, "paired_ratio": ratio,
                   "clever_rounds_faster": sum(x < 1 for x in paired), "checksum": checksum,
                   "load_start": load, "load_end": os.getloadavg()}
            report["rows"].append(row)
            (o.out / "results.json").write_text(json.dumps(report, indent=2)+"\n")
            print(f"{size:8} B: Clever {med['clever']:10.2f} ns, simdutf {med['simdutf']:10.2f} ns, "
                  f"ratio {ratio:.3f}, faster {row['clever_rounds_faster']}/{o.rounds}", flush=True)
    finally:
        if o.lock:
            (o.lock / "key").unlink()
            o.lock.rmdir()
    report["load_end"] = os.getloadavg()
    (o.out / "results.json").write_text(json.dumps(report, indent=2)+"\n")

if __name__ == "__main__":
    main()
