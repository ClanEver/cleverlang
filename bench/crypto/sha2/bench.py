#!/usr/bin/env python3
"""SHA-256 / SHA-512: Clever against Rust and OpenSSL in one alternating run (SPEC-v1 §14.1).

Implementations, all linked into the same C driver (driver.c) through the signature
`f(out, msg, len)`; every one must print the same final digest:

  clever            lib/crypto/sha256.clvr, sha512.clvr: `clever c` + clang -O3 (on Linux
                    aarch64 also -march=armv8.2-a+sha2+sha3, see DEFAULT_ARCH)
  clever native     the same C with clang -O3 -mcpu=native
  rust soft         RustCrypto sha2 (pinned in rust/Cargo.lock), --cfg sha2_backend="soft":
                    the portable backend, no SHA instructions
  rust soft native  the same with -C target-cpu=native
  rust hw           sha2 as it builds by default: run-time detection, then the ARMv8
                    SHA2 (SHA-256) / SHA512 (SHA-512) instructions
  rust hw native    the same with -C target-cpu=native
  openssl           OpenSSL 3 libcrypto (ARMv8 assembly, hardware SHA), when a static
                    libcrypto is found (--openssl DIR, default Homebrew's openssl@3);
                    on Linux, otherwise the system's shared libcrypto.so.3

Protocol: fresh processes; the order alternates and reverses every other round; one
discarded warm-up round; medians, fastest sample, median of the paired ratios and rounds
won. Verdict against each baseline: win if the paired median is below 0.95 and Clever is
faster in at least two thirds of the rounds, loss above 1.05, tie otherwise. The machine is
shared, so the load average at the start is printed and numbers from different runs must
not be compared.

  python3 bench/crypto/sha2/bench.py [--samples 9] [--algos sha256,sha512]
      [--sizes 64,1024,1048576] [--variant label=F.clvr ...] [--json out.json]

`--variant label=F.clvr` adds another Clever source for the same algorithm (the export name
is taken from the algorithm) so that two versions of the code can be compared in one run;
the file name must contain the algorithm name. `--checkout label=DIR` adds the clever row
built from another checkout: its compiler (DIR/.lake/build/bin/clever) and its sources.
"""
import argparse
import json
import os
import statistics
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
OUT = os.path.join(ROOT, "out", "bench-sha2")
DLEN = {"sha256": 32, "sha512": 64}
SYSTEM_LIBCRYPTO = ["/usr/lib/libcrypto.so.3", "/usr/lib/aarch64-linux-gnu/libcrypto.so.3",
                    "/usr/lib64/libcrypto.so.3"]
# The `clever` row is built for the target's baseline CPU. Apple clang's default arm64 CPU
# (apple-m1) already has the SHA2 / SHA512 extensions; a Linux aarch64 clang defaults to
# plain armv8-a, so it is given the same extensions explicitly (Clever selects instructions
# at C compile time, SPEC-v1 §8.1; Rust and OpenSSL detect them at run time).
DEFAULT_ARCH = (["-march=armv8.2-a+sha2+sha3"]
                if sys.platform.startswith("linux") and os.uname().machine == "aarch64" else [])
RUST = [  # (label, target dir name, RUSTFLAGS)
    ("rust soft", "soft", '--cfg sha2_backend="soft"'),
    ("rust soft native", "soft-native", '--cfg sha2_backend="soft" -C target-cpu=native'),
    ("rust hw", "hw", ""),
    ("rust hw native", "hw-native", "-C target-cpu=native"),
]


def sh(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if p.returncode != 0:
        sys.exit(f"command failed: {' '.join(cmd)}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=9)
    ap.add_argument("--algos", default="sha256,sha512")
    ap.add_argument("--sizes", default="64,1024,1048576")
    ap.add_argument("--target-ms", type=float, default=60.0, help="approximate time per timed process")
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    ap.add_argument("--variant", action="append", default=[], metavar="LABEL=F.clvr")
    ap.add_argument("--checkout", action="append", default=[], metavar="LABEL=DIR")
    ap.add_argument("--openssl", default="/opt/homebrew/opt/openssl@3")
    ap.add_argument("--no-rust", action="store_true")
    ap.add_argument("--json", default=None)
    o = ap.parse_args(argv)
    if o.samples < 7:
        ap.error("at least 7 samples")
    algos = o.algos.split(",")
    sizes = [int(s) for s in o.sizes.split(",")]
    os.makedirs(OUT, exist_ok=True)
    driver = os.path.join(HERE, "driver.c")

    # ---- build: one object or library per implementation, one executable per algorithm
    impls = []  # (label, {algo: (symbol, [link inputs])})
    base_flags = ["-O3"] + DEFAULT_ARCH
    clever = [("clever", None, base_flags, o.clever, ROOT),
              ("clever native", None, ["-O3", "-mcpu=native"], o.clever, ROOT)]
    for v in o.variant:
        label, path = v.split("=", 1)
        clever.append((label, path, base_flags, o.clever, ROOT))
    for v in o.checkout:
        label, tree = v.split("=", 1)
        tree = os.path.abspath(tree)
        clever.append((label, None, base_flags, os.path.join(tree, ".lake", "build", "bin", "clever"), tree))
    for label, path, cflags, compiler, tree in clever:
        per = {}
        for a in algos:
            if path is not None and a not in os.path.basename(path):
                continue
            src = path or os.path.join(tree, "lib", "crypto", a + ".clvr")
            tag = label.replace(" ", "_")
            cfile = os.path.join(OUT, f"{a}_{tag}.c")
            sh([compiler, "c", src, "-o", cfile])
            obj = os.path.join(OUT, f"{a}_{tag}.o")
            sh([o.cc, "-std=c11", *cflags, "-c", cfile, "-o", obj])
            per[a] = (a, [obj])
        impls.append((label, per))
    if not o.no_rust:
        for label, tdir, flags in RUST:
            env = dict(os.environ, RUSTFLAGS=flags, CARGO_TARGET_DIR=os.path.join(OUT, "rust-" + tdir))
            sh(["cargo", "build", "--release", "--locked", "--quiet"], cwd=os.path.join(HERE, "rust"), env=env)
            lib = os.path.join(OUT, "rust-" + tdir, "release", "libsha2_baseline.a")
            impls.append((label, {a: ("rust_" + a, [lib]) for a in algos}))
    libcrypto = os.path.join(o.openssl, "lib", "libcrypto.a")
    if not os.path.exists(libcrypto) and sys.platform.startswith("linux"):
        # Linux: the distribution's shared libcrypto (same assembly, same run-time
        # feature detection); the shim declares the two functions if headers are missing.
        libcrypto = next((p for p in SYSTEM_LIBCRYPTO if os.path.exists(p)), libcrypto)
    if os.path.exists(libcrypto):
        shim = os.path.join(OUT, "openssl_shim.o")
        sh([o.cc, "-O2", "-I", os.path.join(o.openssl, "include"), "-c",
            os.path.join(HERE, "openssl_shim.c"), "-o", shim])
        impls.append(("openssl", {a: ("ossl_" + a, [shim, libcrypto]) for a in algos}))
    exes = {}
    for label, per in impls:
        for a, (sym, inputs) in per.items():
            exe = os.path.join(OUT, f"drv_{a}_{label.replace(' ', '_')}")
            sh([o.cc, "-O2", f"-DHASH={sym}", f"-DDLEN={DLEN[a]}", driver, *inputs, "-o", exe])
            exes[(a, label)] = exe

    load = os.getloadavg()
    print(f"load average at start: {load[0]:.1f} {load[1]:.1f} {load[2]:.1f} (shared machine: noisy)")
    print(f"clever C flags: {' '.join(base_flags)} (clever native: -O3 -mcpu=native)")
    print(f"toolchains: {sh([o.cc, '--version']).splitlines()[0]}; {sh(['rustc', '--version'], cwd=os.path.join(HERE, 'rust')).strip()}")
    report = {"load": load, "samples": o.samples, "rows": []}
    for a in algos:
        names = [label for label, per in impls if a in per]
        for size in sizes:
            # Calibrate the iteration count on the first implementation so that one
            # timed process takes about --target-ms.
            probe = float(sh([exes[(a, names[0])], str(size), "20"]).split()[1])
            iters = max(20, int(o.target_ms * 1e6 / probe))
            times = {n: [] for n in names}
            digests = {}
            for rnd in range(o.samples + 1):
                order = names if rnd % 2 == 0 else list(reversed(names))
                for n in order:
                    out = sh([exes[(a, n)], str(size), str(iters)]).split()
                    digests.setdefault(n, out[0])
                    if out[0] != digests[n]:
                        sys.exit(f"{a} {size}: {n} is not deterministic")
                    if rnd > 0:  # round 0 is the warm-up
                        times[n].append(float(out[1]))
            if len(set(digests.values())) != 1:
                sys.exit(f"{a} {size}: digests differ: {digests}")
            print(f"\n{a}, {size} bytes: {iters} chained calls per process, {o.samples} samples, "
                  f"final digest {digests[names[0]][:16]}...")
            print(f"  {'implementation':<18} {'median ns':>12} {'fastest ns':>12} {'MiB/s':>9}   "
                  f"clever / it   rounds won   verdict")
            base = times["clever"]
            for n in names:
                med = statistics.median(times[n])
                line = f"  {n:<18} {med:>12.1f} {min(times[n]):>12.1f} {size / med * 1e9 / 1048576:>9.1f}"
                row = {"algo": a, "size": size, "impl": n, "median_ns": med, "fastest_ns": min(times[n])}
                if n != "clever":
                    ratios = [c / b for c, b in zip(base, times[n])]
                    pm = statistics.median(ratios)
                    won = sum(1 for r in ratios if r < 1)
                    verdict = ("win" if pm < 0.95 and won * 3 >= len(ratios) * 2 else
                               "loss" if pm > 1.05 else "tie")
                    line += f"   {pm:>10.3f}x   {won:>2}/{len(ratios):<8} {verdict}"
                    row.update(paired_ratio=pm, won=won, rounds=len(ratios), verdict=verdict)
                print(line)
                report["rows"].append(row)
    if o.json:
        json.dump(report, open(o.json, "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
