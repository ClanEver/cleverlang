#!/usr/bin/env python3
"""bench/hash: std's FoldHasher and SipHasher (lib/std/hash.clvr) against Rust's hashers.

Builds hash.clvr (`clever c`, clang -O3 -mcpu=native) and bench/hash/rust (cargo --release,
-C target-cpu=native, fat LTO), checks that Clever's SipHash-1-3 and SipHash-2-4 sums equal the
siphasher crate's and FoldHasher's foldhash's (fast, FixedState) on every row (the same byte
stream and keys, so the same hashes), then times each row:
`rounds` rounds, the implementations in alternating order, each sample a fresh process taking
the best of 3 calls; a row's time is the best sample. Holds the host bench lock while timing.

  run.py [--compiler .lake/build/bin/clever] [--rounds 5] [--lock ../.hostbench.lock]
"""
import argparse, json, os, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LENS = [4, 8, 16, 32, 64, 256, 1024, 4096]
FOLD_RIVALS = ["foldhash-fast", "foldhash-random", "foldhash-quality", "rapidhash", "ahash"]


def sh(*a, **k):
    return subprocess.check_output([str(x) for x in a], text=True, **k).strip()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--compiler", default=str(ROOT / ".lake/build/bin/clever"))
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--lock", type=Path)
    p.add_argument("--out", type=Path, default=ROOT / "out/hash")
    p.add_argument("--lens", default=",".join(map(str, LENS)))
    p.add_argument("--base-std", type=Path,
                   help="also time hash.clvr built against this lib/std (e.g. main's) as base:*")
    o = p.parse_args()
    o.out.mkdir(parents=True, exist_ok=True)
    sh(o.compiler, "c", HERE / "hash.clvr", "-o", o.out / "hash.c")
    sh("clang", "-std=c11", "-O3", "-mcpu=native", "-w", o.out / "hash.c", HERE / "driver.c",
       "-o", o.out / "hash")
    sh(o.compiler, "c", HERE / "seeded.clvr", "-o", o.out / "seeded.c")
    sh("clang", "-std=c11", "-O3", "-mcpu=native", "-w", "-DSEEDED", o.out / "seeded.c",
       HERE / "driver.c", "-o", o.out / "seeded")
    subprocess.check_call(["cargo", "build", "--release", "-q"], cwd=HERE / "rust")
    cl, rs = o.out / "hash", HERE / "rust/target/release/hash_bench"
    base = None
    if o.base_std:
        bd = o.out / "base"
        bd.mkdir(exist_ok=True)
        (bd / "hash.clvr").write_text((HERE / "hash.clvr").read_text())
        (bd / "clever.toml").write_text(f'[deps]\nstd = {{ path = "{o.base_std.resolve()}" }}\n')
        sh(o.compiler, "c", bd / "hash.clvr", "-o", bd / "hash.c")
        sh("clang", "-std=c11", "-O3", "-mcpu=native", "-w", bd / "hash.c", HERE / "driver.c",
           "-o", bd / "hash")
        base = bd / "hash"
    rows = []
    for n in [int(x) for x in o.lens.split(",")]:
        rows.append(("bytes", n, max(2000, 40_000_000 // (n + 24))))
    rows.append(("u64", 0, 4_000_000))
    if o.lock:
        while True:
            try:
                o.lock.mkdir()
                break
            except FileExistsError:
                print("waiting for the bench lock", flush=True)
                time.sleep(30)
        (o.lock / "owner").write_text(f"std-json-hash bench/hash pid {os.getpid()} {time.ctime()}\n")
    report = {"load_start": os.getloadavg(), "rows": []}
    try:
        for op, n, count in rows:
            args = ([op, n, count] if op == "bytes" else [op, count]) + [3]
            impls = [("clever", "fold"), ("clever", "fold-seeded"), ("clever", "sip13"),
                     ("clever", "sip24")] + \
                [("rust", r) for r in FOLD_RIVALS + ["siphasher13", "std-sip13", "siphasher24"]] + \
                ([("rust", "fxhash")] if op == "u64" else []) + \
                ([("base", "fold"), ("base", "sip13"), ("base", "sip24")] if base else [])
            best, sums = {}, {}
            load = os.getloadavg()[0]
            for r in range(o.rounds):
                order = impls if r % 2 == 0 else impls[::-1]
                for side, name in order:
                    exe = {"clever": cl, "rust": rs, "base": base}[side]
                    if name == "fold-seeded":
                        exe = o.out / "seeded"
                    out = sh(exe, *args, name).split()
                    key = f"{side}:{name}"
                    sums[key] = out[1]
                    best[key] = min(best.get(key, 1e9), float(out[2]))
            for a, b in [("clever:sip13", "rust:siphasher13"), ("clever:sip24", "rust:siphasher24"),
                         ("clever:fold", "rust:foldhash-fast")]:
                if sums[a] != sums[b]:
                    raise SystemExit(f"{op} {n}: {a} {sums[a]} != {b} {sums[b]}")
            ns = {k: v / count * 1e9 for k, v in best.items()}
            row = {"op": op, "len": n, "count": count, "ns_per_hash": ns, "load": load}
            report["rows"].append(row)
            f = ns["clever:fold"]
            print(f"{op:5} {n:5}  fold {f:7.2f} ns  foldhash-fast {ns['rust:foldhash-fast']:7.2f}"
                  f" ({f / ns['rust:foldhash-fast']:.2f}x)  quality {ns['rust:foldhash-quality']:7.2f}"
                  f"  rapid {ns['rust:rapidhash']:7.2f}  ahash {ns['rust:ahash']:7.2f} |"
                  f"  seeded {ns['clever:fold-seeded']:7.2f} vs random {ns['rust:foldhash-random']:7.2f}"
                  f" ({ns['clever:fold-seeded'] / ns['rust:foldhash-random']:.2f}x) |"
                  f"  sip13 {ns['clever:sip13']:7.2f} vs {ns['rust:siphasher13']:7.2f}/{ns['rust:std-sip13']:7.2f}"
                  f" ({ns['clever:sip13'] / min(ns['rust:siphasher13'], ns['rust:std-sip13']):.2f}x)"
                  f"  sip24 {ns['clever:sip24']:7.2f} vs {ns['rust:siphasher24']:7.2f}"
                  f" ({ns['clever:sip24'] / ns['rust:siphasher24']:.2f}x)  load {load:.1f}", flush=True)
    finally:
        if o.lock:
            (o.lock / "owner").unlink()
            o.lock.rmdir()
    report["load_end"] = os.getloadavg()
    (o.out / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
