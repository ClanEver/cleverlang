#!/usr/bin/env python3
"""bench/text: lib/std's text functions (SPEC-v3 §17.2) against Rust crates, on the host.

Builds bench/text/text.clv with `clever c` (+ clang -O3 -mcpu=native) against the given
standard library, and bench/text/rust (cargo --release, -C target-cpu=native, LTO), generates
the inputs, then for every row runs each implementation as a fresh process (best of REPS runs
inside it) for ROUNDS rounds, the order alternating and reversed every other round. Prints
medians, the median of paired ratios Clever / competitor and the rounds Clever won, and
checks that every implementation gives the same checksum where the outputs are the same text
(the float formatters' layouts differ: `1e+21` / `1e21`, `0` / `0.0`).

  python3 bench/text/run.py [--clever BIN] [--std DIR] [--rounds N] [--reps N] [--rows a,b]
                            [--skip a,b] [--out FILE.json] [--lock DIR]
"""
import argparse
import json
import os
import shutil
import statistics
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.join(ROOT, "bench", "text")
OUT = os.path.join(ROOT, "out", "textbench")

# (row, op, arg, competitors, same text?)
ROWS = [
    ("fmt_f64 random bits", "fmt_f64", "0", ["ryu", "zmij"], False),
    ("fmt_f64 cents", "fmt_f64", "1", ["ryu", "zmij"], False),
    ("fmt_u64 uniform", "fmt_u64", "0", ["itoa"], True),
    ("fmt_u64 mixed lengths", "fmt_u64", "1", ["itoa"], True),
    ("parse_f64 random bits", "parse_f64", "f64_0.txt", ["std", "fast_float2"], True),
    ("parse_f64 cents", "parse_f64", "f64_1.txt", ["std", "fast_float2"], True),
    ("parse_u64 uniform", "parse_u64", "u64_0.txt", ["std", "atoi_simd"], True),
    ("parse_u64 mixed lengths", "parse_u64", "u64_1.txt", ["std", "atoi_simd"], True),
    ("utf8 ascii 16 KiB", "utf8", "utf8_ascii_16384.txt", ["std", "simdutf8"], True),
    ("utf8 ascii 1 MiB", "utf8", "utf8_ascii_1048576.txt", ["std", "simdutf8"], True),
    ("utf8 latin 1 MiB", "utf8", "utf8_latin_1048576.txt", ["std", "simdutf8"], True),
    ("utf8 cjk 1 MiB", "utf8", "utf8_cjk_1048576.txt", ["std", "simdutf8"], True),
    ("utf8 emoji 1 MiB", "utf8", "utf8_emoji_1048576.txt", ["std", "simdutf8"], True),
    ("find rare 6 B in 1 MiB", "find", "haystack.txt:needle", ["memmem", "std"], True),
    ("find common 4 B in 1 MiB", "find", "haystack.txt:the ", ["memmem", "std"], True),
    ("find common 1 B in 1 MiB", "find", "haystack.txt: ", ["memmem", "std"], True),
    ("find dense 6 B in 1 MiB", "find", "haystack_dense.txt:needle", ["memmem", "std"], True),
    ("base64 encode 1 MiB", "b64enc", "random_1048576.bin", ["base64", "base64_simd"], True),
    ("base64 decode 1 MiB", "b64dec", "random_1048576.bin", ["base64", "base64_simd"], True),
]


def sh(args, **kw):
    return subprocess.check_output([str(a) for a in args], text=True, **kw).strip()


def build(clever, std):
    os.makedirs(OUT, exist_ok=True)
    src = os.path.join(OUT, "clv")
    os.makedirs(src, exist_ok=True)
    shutil.copy(os.path.join(HERE, "text.clv"), os.path.join(src, "text.clv"))
    with open(os.path.join(src, "clever.toml"), "w") as f:
        f.write('[deps]\nstd = { path = "%s" }\n' % os.path.abspath(std))
    sh([clever, "c", os.path.join(src, "text.clv"), "-o", os.path.join(OUT, "text.c")])
    sh(["clang", "-std=c11", "-O3", "-mcpu=native", "-w", os.path.join(OUT, "text.c"),
        os.path.join(HERE, "driver.c"), "-o", os.path.join(OUT, "driver")])
    env = dict(os.environ, RUSTFLAGS="-C target-cpu=native")
    subprocess.check_call(["cargo", "build", "--release", "-q"], cwd=os.path.join(HERE, "rust"), env=env)
    rust = os.path.join(HERE, "rust", "target", "release", "text_bench")
    sh([rust, "gen", OUT])
    with open(os.path.join(OUT, "haystack_dense.txt"), "wb") as f:
        f.write((b"needle " * ((1 << 20) // 7 + 1))[:1 << 20])
    return os.path.join(OUT, "driver"), rust


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--std", default=os.path.join(ROOT, "lib", "std"))
    ap.add_argument("--rounds", type=int, default=9)
    ap.add_argument("--reps", type=int, default=7)
    ap.add_argument("--rows", default="")
    ap.add_argument("--skip", default="", help="leave out the rows whose name contains one of these")
    ap.add_argument("--out", default=os.path.join(OUT, "results.json"))
    ap.add_argument("--lock")
    o = ap.parse_args()
    driver, rust = build(o.clever, o.std)
    rows = [r for r in ROWS if (not o.rows or any(k in r[0] for k in o.rows.split(",")))
            and not (o.skip and any(k in r[0] for k in o.skip.split(",")))]
    if o.lock:
        os.mkdir(o.lock)
        with open(os.path.join(o.lock, "owner"), "w") as f:
            f.write("std-text bench/text/run.py pid %d %s\n" % (os.getpid(), time.ctime()))
    report = {"load_start": os.getloadavg(), "clever": o.clever, "std": o.std, "rows": []}
    try:
        for name, op, arg, comps, same in rows:
            a = arg if op.startswith("fmt") else os.path.join(OUT, arg) if ":" not in arg else \
                os.path.join(OUT, arg.split(":")[0]) + ":" + arg.split(":", 1)[1]
            impls = ["clever"] + comps
            data = {i: [] for i in impls}
            sums = {}
            load = os.getloadavg()
            for r in range(o.rounds):
                order = impls if r % 2 == 0 else impls[::-1]
                for i in order:
                    cmd = [driver, op, a, o.reps] if i == "clever" else [rust, op, i, a, o.reps]
                    _, _, s, ns = sh(cmd).split()
                    sums.setdefault(i, s)
                    if sums[i] != s:
                        raise SystemExit("%s %s: checksum changed between runs" % (name, i))
                    data[i].append(float(ns))
            if same and len(set(sums.values())) != 1:
                raise SystemExit("%s: checksums differ %s" % (name, sums))
            row = {"row": name, "load_start": load, "load_end": os.getloadavg(), "samples_ns": data,
                   "median_ns": {i: statistics.median(v) for i, v in data.items()}, "checksums": sums}
            line = "%-26s clever %10.1f us" % (name, row["median_ns"]["clever"] / 1e3)
            row["ratio"] = {}
            for c in comps:
                ratio = statistics.median([x / y for x, y in zip(data["clever"], data[c])])
                won = sum(x < y for x, y in zip(data["clever"], data[c]))
                row["ratio"][c] = {"paired_median": ratio, "clever_won": won}
                line += " | %-11s %10.1f us %6.3f (%d/%d)" % (c, row["median_ns"][c] / 1e3, ratio, won, o.rounds)
            print(line + "   load %.1f" % load[0], flush=True)
            report["rows"].append(row)
    finally:
        if o.lock:
            os.unlink(os.path.join(o.lock, "owner"))
            os.rmdir(o.lock)
    report["load_end"] = os.getloadavg()
    with open(o.out, "w") as f:
        json.dump(report, f, indent=1)


if __name__ == "__main__":
    main()
