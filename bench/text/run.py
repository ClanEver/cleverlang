#!/usr/bin/env python3
"""bench/text: lib/std's text functions (SPEC-v3 §17.2) against Rust crates, on the host.

Builds bench/text/text.clvr with `clever c` (+ clang -O3 -mcpu=native) against the given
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
import statistics
import subprocess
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
    ("fmt_u64_owned uniform", "fmt_u64_owned", "0", ["std", "itoa"], True),
    ("fmt_u64_owned mixed lengths", "fmt_u64_owned", "1", ["std", "itoa"], True),
    ("fmt_f64_owned random bits", "fmt_f64_owned", "0", ["std", "ryu"], False),
    ("fmt_f64_owned cents", "fmt_f64_owned", "1", ["std", "ryu"], False),
    ("fmt_f64_fixed cents", "fmt_f64_fixed", "1", ["std"], True),
    ("fmt_u128_owned uniform", "fmt_u128_owned", "0", ["std", "itoa"], True),
    ("fmt_u128_owned mixed lengths", "fmt_u128_owned", "1", ["std", "itoa"], True),
    *((f"from_utf8 ASCII {n} B", "from_utf8", f"short_{n}.txt", ["std", "owned"], True)
      for n in (8, 16, 24, 48)),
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
    ("rfind rare 6 B in 1 MiB", "rfind", "haystack_reverse.txt:needle", ["memrmem", "std"], True),
    ("lines short pieces", "lines", "pieces.txt", ["std"], True),
    ("split short pieces", "split", "pieces.txt", ["std"], True),
    ("replace short pieces", "replace", "pieces.txt", ["std"], True),
    ("upper ASCII 1 MiB", "upper", "mixed_case.txt", ["std"], True),
    ("lower ASCII 1 MiB", "lower", "mixed_case.txt", ["std"], True),
    ("lossy valid latin 1 MiB", "lossy", "utf8_latin_1048576.txt", ["std"], True),
    ("lossy invalid latin 1 MiB", "lossy", "lossy_latin.txt", ["std"], True),
    *((f"fmt_radix base {base}", "fmt_radix", str(base), ["std"], True)
      for base in (2, 8, 16)),
    ("hex encode 1 MiB", "hexenc", "random_1048576.bin", ["hex", "faster_hex", "const_hex"], True),
    ("hex decode 1 MiB", "hexdec", "random_1048576.bin", ["hex", "faster_hex", "const_hex"], True),
    ("base64 encode 1 MiB", "b64enc", "random_1048576.bin", ["base64", "base64_simd"], True),
    ("base64 decode 1 MiB", "b64dec", "random_1048576.bin", ["base64", "base64_simd"], True),
]


def sh(args, **kw):
    return subprocess.check_output([str(a) for a in args], text=True, **kw).strip()


def build_clever(clever, std, driver, hex_rows, reference=False):
    os.makedirs(OUT, exist_ok=True)
    src = os.path.join(OUT, driver + "-src")
    os.makedirs(src, exist_ok=True)
    with open(os.path.join(HERE, "text.clvr")) as f:
        source = f.read()
    if hex_rows:
        with open(os.path.join(HERE, "hex-rows.clvr")) as f:
            source += "\n" + f.read()
        if reference:
            with open(os.path.join(HERE, "hex-reference.clvr")) as f:
                source += "\n" + f.read()
        else:
            source = source.replace("benchHexEncode", "hexEncode").replace("benchHexDecode", "hexDecode")
    with open(os.path.join(src, "text.clvr"), "w") as f:
        f.write(source)
    with open(os.path.join(src, "clever.toml"), "w") as f:
        f.write('[deps]\nstd = { path = "%s" }\n' % os.path.abspath(std))
    sh([clever, "c", os.path.join(src, "text.clvr"), "-o", os.path.join(src, "text.c")])
    flags = ["-DBENCH_HEX"] if hex_rows else []
    sh(["clang", "-std=c11", "-O3", "-mcpu=native", "-w", *flags, os.path.join(src, "text.c"),
        os.path.join(HERE, "driver.c"), "-o", os.path.join(OUT, driver)])
    return os.path.join(OUT, driver)


def build_rust():
    env = dict(os.environ, RUSTFLAGS="-C target-cpu=native")
    subprocess.check_call(["cargo", "build", "--release", "-q"], cwd=os.path.join(HERE, "rust"), env=env)
    rust = os.path.join(HERE, "rust", "target", "release", "text_bench")
    sh([rust, "gen", OUT])
    with open(os.path.join(OUT, "haystack_dense.txt"), "wb") as f:
        f.write((b"needle " * ((1 << 20) // 7 + 1))[:1 << 20])
    with open(os.path.join(OUT, "haystack.txt"), "rb") as f:
        corpus = f.read((1 << 20) - 7).replace(b"needle", b"thread")
    with open(os.path.join(OUT, "haystack_reverse.txt"), "wb") as f:
        f.write(b"needle " + corpus)
    with open(os.path.join(OUT, "pieces.txt"), "wb") as f:
        f.write((b"alpha\nb\ngamma\ndelta\n" * 12000).rstrip(b"\n"))
    with open(os.path.join(OUT, "mixed_case.txt"), "wb") as f:
        block = b"the QUICK brown FOX jumps OVER the LAZY dog 0123456789!@#$%^&*()"
        f.write((block * ((1 << 20) // len(block) + 1))[:1 << 20])
    with open(os.path.join(OUT, "utf8_latin_1048576.txt"), "rb") as f:
        latin = f.read()
    with open(os.path.join(OUT, "lossy_latin.txt"), "wb") as f:
        f.write(latin[:len(latin) // 2] + b"\xff" + latin[len(latin) // 2 + 1:])
    for n in (8, 16, 24, 48):
        with open(os.path.join(OUT, f"short_{n}.txt"), "wb") as f:
            f.write(b"The quick brown fox jumps over the lazy dog. 1234"[:n])
    return rust


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--std", default=os.path.join(ROOT, "lib", "std"))
    ap.add_argument("--base-std", help="also time a second standard library")
    ap.add_argument("--rounds", type=int, default=9)
    ap.add_argument("--reps", type=int, default=7)
    ap.add_argument("--rows", default="")
    ap.add_argument("--skip", default="", help="leave out the rows whose name contains one of these")
    ap.add_argument("--out", default=os.path.join(OUT, "results.json"))
    ap.add_argument("--lock")
    o = ap.parse_args()
    rows = [r for r in ROWS if (not o.rows or any(k in r[0] for k in o.rows.split(",")))
            and not (o.skip and any(k in r[0] for k in o.skip.split(",")))]
    hex_rows = any(row[1] in {"hexenc", "hexdec"} for row in rows)
    drivers = {"clever": build_clever(o.clever, o.std, "driver", hex_rows)}
    if o.base_std:
        drivers["before"] = build_clever(o.clever, o.base_std, "before", hex_rows, reference=True)
    rust = build_rust()
    if o.lock:
        os.mkdir(o.lock)
        with open(os.path.join(o.lock, "owner"), "w") as f:
            f.write("std-text bench/text/run.py pid %d %s\n" % (os.getpid(), time.ctime()))
    report = {"load_start": os.getloadavg(), "clever": o.clever, "std": o.std, "rows": []}
    try:
        for name, op, arg, comps, same in rows:
            a = arg if op.startswith("fmt") else os.path.join(OUT, arg) if ":" not in arg else \
                os.path.join(OUT, arg.split(":")[0]) + ":" + arg.split(":", 1)[1]
            impls = list(drivers) + comps
            data = {i: [] for i in impls}
            sums = {}
            load = os.getloadavg()
            for r in range(o.rounds):
                order = impls if r % 2 == 0 else impls[::-1]
                for i in order:
                    cmd = [drivers[i], op, a, o.reps] if i in drivers else [rust, op, i, a, o.reps]
                    _, _, s, ns = sh(cmd).split()
                    sums.setdefault(i, s)
                    if sums[i] != s:
                        raise SystemExit("%s %s: checksum changed between runs" % (name, i))
                    data[i].append(float(ns))
            if same and len(set(sums.values())) != 1:
                raise SystemExit("%s: checksums differ %s" % (name, sums))
            row = {"row": name, "load_start": load, "load_end": os.getloadavg(), "samples_ns": data,
                   "median_ns": {i: statistics.median(v) for i, v in data.items()}, "checksums": sums}
            unit, scale = ("ns", 1) if op == "from_utf8" else ("us", 1e3)
            line = f"{name:26} clever {row['median_ns']['clever'] / scale:10.1f} {unit}"
            row["ratio"] = {}
            for c in comps:
                ratio = statistics.median([x / y for x, y in zip(data["clever"], data[c])])
                won = sum(x < y for x, y in zip(data["clever"], data[c]))
                row["ratio"][c] = {"paired_median": ratio, "clever_won": won}
                line += f" | {c:11} {row['median_ns'][c] / scale:10.1f} {unit} {ratio:6.3f} ({won}/{o.rounds})"
            if "before" in data:
                earlier = {c: statistics.median(x / y for x, y in zip(data["before"], data[c]))
                           for c in comps}
                row["before_ratio"] = earlier
                speedup = statistics.median(x / y for x, y in zip(data["before"], data["clever"]))
                line += f" | before {', '.join(f'{c} {r:.3f}x' for c, r in earlier.items())}; speedup {speedup:.2f}x"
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
