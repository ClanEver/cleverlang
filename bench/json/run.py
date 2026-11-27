#!/usr/bin/env python3
"""bench/json: json.clvr against a pinned simdjson release on ARM macOS.

Builds json.clvr (clever c, clang -O3 -mcpu=native) and simdjson's single-header
amalgamation with the same flags, runs check.py (correctness first: it must pass before
anything is timed), then times validate, minify and parse on simdjson's standard files and
on two small documents. Each sample is a fresh process (`bench time`), the two
implementations alternate in order, round -1 is discarded warmup, every timed call's
result is checked, and the host lock is held while timing.

  run.py --compiler .lake/build/bin/clever --simdjson DIR --data DIR --suite DIR
         [--rounds 15] [--lock ../.hostbench.lock] [--sanitize] [--quick-check]

--data is simdjson-data's jsonexamples directory, --suite JSONTestSuite's test_parsing.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
SIMDJSON_REV = "40a686ab89dc5ee58ec10d0514dd5c99abbc472b"   # v5.1.1
FILES = ["twitter.json", "canada.json", "citm_catalog.json", "gsoc-2018.json"]
OPS = ["validate", "minify", "parse"]


def run(args, **kwargs):
    return subprocess.check_output([str(x) for x in args], text=True, **kwargs).strip()


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def cpu_name():
    try:
        return run(["sysctl", "-n", "machdep.cpu.brand_string"], stderr=subprocess.DEVNULL)
    except subprocess.CalledProcessError:
        return platform.machine()


def small_docs(data, out):
    """A 64-byte and a 1 KiB document: an object of fields of twitter.json's first
    status, minified, filled to the size with spaces after the value."""
    status = json.loads((data / "twitter.json").read_text())["statuses"][0]
    docs = {}
    for size in (64, 1024):
        fields = {}
        for k, v in status.items():
            trial = dict(fields, **{k: v})
            if len(json.dumps(trial, separators=(",", ":"), ensure_ascii=False).encode()) <= size:
                fields = trial
        b = json.dumps(fields, separators=(",", ":"), ensure_ascii=False).encode()
        b += b" " * (size - len(b))
        assert len(b) == size and json.loads(b) == fields
        p = out / ("small-%d.json" % size)
        p.write_bytes(b)
        docs[p.name] = p
    return docs


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--compiler", type=Path, required=True)
    p.add_argument("--simdjson", type=Path, required=True)
    p.add_argument("--data", type=Path, required=True)
    p.add_argument("--suite", type=Path, required=True)
    p.add_argument("--out", type=Path, default=ROOT / "out/json")
    p.add_argument("--rounds", type=int, default=15)
    p.add_argument("--target-ms", type=float, default=40)
    p.add_argument("--files", default=",".join(FILES + ["small-64.json", "small-1024.json"]))
    p.add_argument("--ops", default=",".join(OPS))
    p.add_argument("--sanitize", action="store_true", help="ASan + UBSan build; runs the check only")
    p.add_argument("--quick-check", action="store_true")
    p.add_argument("--lock", type=Path)
    o = p.parse_args()
    o.out.mkdir(parents=True, exist_ok=True)
    rev = run(["git", "-C", o.simdjson, "rev-parse", "HEAD"])
    if rev != SIMDJSON_REV:
        raise SystemExit(f"Expected simdjson {SIMDJSON_REV}; found {rev}")
    flags = ["-O3", "-mcpu=native"]
    if o.sanitize:
        flags = ["-O1", "-g", "-mcpu=native", "-fsanitize=address,undefined",
                 "-fno-sanitize-recover=undefined", "-fno-omit-frame-pointer"]
    single = o.simdjson / "singleheader"
    started = time.monotonic()
    run([o.compiler, "c", HERE / "json.clvr", "-o", o.out / "json.c"])
    generation_seconds = time.monotonic() - started
    tag = "-san" if o.sanitize else ""
    run(["clang", *flags, "-c", o.out / "json.c", "-o", o.out / f"json{tag}.o"])
    run(["clang++", *flags, "-std=c++17", "-I" + str(single), "-c", single / "simdjson.cpp",
         "-o", o.out / f"simdjson{tag}.o"])
    exe = o.out / f"bench{tag}"
    run(["clang++", *flags, "-std=c++17", "-I" + str(single), HERE / "bench.cpp",
         o.out / f"json{tag}.o", o.out / f"simdjson{tag}.o", "-o", exe])
    docs = {f: o.data / f for f in FILES}
    docs.update(small_docs(o.data, o.out))
    check = [sys.executable, HERE / "check.py", "--bench", exe, "--suite", o.suite,
             "--files", *[docs[f] for f in FILES]]
    if o.quick_check:
        check.append("--quick")
    validation = run(check)
    print(validation, flush=True)
    (o.out / f"validation{tag}.txt").write_text(validation + "\n")
    if o.sanitize:
        return
    report = {"simdjson_commit": rev, "simdjson_backend": run([exe, "info"]),
              "platform": platform.platform(), "machine": cpu_name(),
              "compiler": run(["clang", "--version"]), "flags": flags,
              "clever_binary_sha256": digest(o.compiler), "source_sha256": digest(HERE / "json.clvr"),
              "generated_c_sha256": digest(o.out / "json.c"), "harness_sha256": digest(HERE / "bench.cpp"),
              "clever_generation_seconds": generation_seconds, "validation": validation,
              "rounds": o.rounds, "target_ms": o.target_ms, "lock": str(o.lock) if o.lock else None,
              "files": {k: {"bytes": v.stat().st_size, "sha256": digest(v)} for k, v in docs.items()},
              "rows": []}
    # Fail rather than remove or steal another benchmark's lock.
    if o.lock:
        o.lock.mkdir()
        (o.lock / "key").write_text(f"json pid {os.getpid()} {time.ctime()}\n")
    try:
        report["load_start"] = os.getloadavg()
        for name in o.files.split(","):
            path = docs[name]
            size = path.stat().st_size
            for op in o.ops.split(","):
                def sample(impl, iters):
                    ns, check = run([exe, "time", impl, op, path, iters]).split()
                    return float(ns), check
                probe = max(3, 20_000_000 // (size + 1000))
                estimate = min(sample(impl, probe)[0] for impl in ["clever", "simdjson"])
                iters = max(3, min(50_000_000, int(o.target_ms * 1e6 / estimate)))
                data = {"clever": [], "simdjson": []}
                checks = {"clever": None, "simdjson": None}
                load = os.getloadavg()
                for r in range(-1, o.rounds):
                    order = ["clever", "simdjson"] if r % 2 == 0 else ["simdjson", "clever"]
                    for impl in order:
                        ns, c = sample(impl, iters)
                        if checks[impl] is not None and checks[impl] != c:
                            raise RuntimeError(f"{impl} {op} {name}: result changed between samples")
                        checks[impl] = c
                        if r >= 0:
                            data[impl].append(ns)
                if op == "minify" and checks["clever"] != checks["simdjson"]:
                    raise RuntimeError(f"minify {name}: Clever's output differs from simdjson's")
                paired = [a / b for a, b in zip(data["clever"], data["simdjson"])]
                med = {k: statistics.median(v) for k, v in data.items()}
                ratio = statistics.median(paired)
                row = {"file": name, "bytes": size, "op": op, "iterations": iters, "samples_ns": data,
                       "median_ns": med, "gbps": {k: size / v for k, v in med.items()},
                       "paired_ratios": paired, "paired_ratio": ratio,
                       "clever_rounds_faster": sum(x < 1 for x in paired), "result_checks": checks,
                       "load_start": load, "load_end": os.getloadavg()}
                report["rows"].append(row)
                (o.out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
                print(f"{name:18} {op:8} Clever {size / med['clever']:6.2f} GB/s, simdjson "
                      f"{size / med['simdjson']:6.2f} GB/s, ratio {ratio:.3f}, faster "
                      f"{row['clever_rounds_faster']}/{o.rounds}, load {load[0]:.2f}", flush=True)
    finally:
        if o.lock:
            (o.lock / "key").unlink()
            o.lock.rmdir()
    report["load_end"] = os.getloadavg()
    (o.out / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
