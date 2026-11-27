#!/usr/bin/env python3
"""X25519 and Ed25519 benchmarks: Clever against the dalek crates in one alternating run.

Implementations, all linked into the same C driver (driver_*.c: same buffers, same calls)
and required to print the same checksum:
  * Clever            lib/crypto/*.clvr -> `clever c` -> clang -O3
  * Clever native     the same C with -mcpu=native
  * dalek             x25519-dalek 3.0.0 / ed25519-dalek 3.0.0 on curve25519-dalek 5.0.0,
                      release + LTO, the default backend (serial, 64-bit, 51-bit limbs)
  * dalek native      the same with -C target-cpu=native
  * dalek fiat        the fiat-crypto backend (--cfg curve25519_dalek_backend="fiat") with
                      -C target-cpu=native. curve25519-dalek has no vector backend for
                      aarch64 (its simd backend is AVX2 / AVX-512 only), so these three are
                      every configuration it offers on this machine.
  * AWS-LC asm        aws-lc-sys 0.47.0: not Rust but the hand-written s2n-bignum assembly
                      that aws-lc-rs and rustls ship. It is the reference point for what
                      assembly reaches here; `--no-awslc` leaves it out. As AWS-LC
                      dispatches: on Linux it does not recognise Apple cores and runs
                      s2n-bignum's non-`_alt` code (macOS runs `_alt`).
  * AWS-LC asm alt    the same library with its Apple-core bit set after its own probe
                      (rust-awslc/src/lib.rs), so it runs `_alt` as on macOS: the fastest
                      configuration AWS-LC has for these cores, and the one to compare with.

Protocol: fresh processes, the order alternates and reverses every other round, one
discarded warm-up round, medians, fastest sample, median of the paired ratios and rounds
won. Verdict against each baseline: win if the paired median is below 0.95 and Clever is
faster in at least two thirds of the rounds, loss above 1.05, tie otherwise. The machine is
shared: the load average at the start is printed, and numbers from different runs are not
comparable.

`--checkout LABEL=DIR` adds the same Clever builds made from another checkout (its compiler
DIR/.lake/build/bin/clever and its copy of the source), labelled LABEL and LABEL native, to
compare two versions of the code and compiler in one alternating run.

  python3 bench/crypto/x25519/bench.py [--samples 15] [--only x25519] [--json out.json]
                                       [--checkout pre-v2=../cleverlang-base]
"""
import argparse
import json
import os
import statistics
import subprocess
import sys

DIR = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(DIR)))
OUT = os.path.join(ROOT, "out", "bench-x25519")

# (key, label, source, driver, exported symbol, default iterations); a baseline exports
# the same function as <prefix>_<symbol>
WORKLOADS = [
    ("x25519", "X25519 scalar multiplication (RFC 7748 iteration)", "lib/crypto/x25519.clvr",
     "driver.c", "x25519", 1000),
    ("ed25519", "Ed25519 verification (RFC 8032), 32 keys, messages of 32 to 156 bytes",
     "lib/crypto/ed25519.clvr", "driver_ed25519.c", "ed25519_verify", 2000),
]
RUST_BUILDS = [  # (label, crate directory, library, RUSTFLAGS, symbol prefix)
    ("dalek", "rust", "libx25519_baseline.a", "", "base"),
    ("dalek native", "rust", "libx25519_baseline.a", "-C target-cpu=native", "base"),
    ("dalek fiat", "rust", "libx25519_baseline.a",
     '--cfg curve25519_dalek_backend="fiat" -C target-cpu=native', "base"),
    ("AWS-LC asm", "rust-awslc", "libx25519_awslc.a", "", "awslc"),
    ("AWS-LC asm alt", "rust-awslc", "libx25519_awslc.a", "", "awslcalt"),
]
CLEVER_BUILDS = [("Clever", []), ("Clever native", ["-mcpu=native"])]


def sh(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if p.returncode != 0:
        sys.exit(f"command failed: {' '.join(cmd)}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def write_ed25519_vectors(path, n=32):
    """Signatures for driver_ed25519.c, made by the Python model (never by Clever)."""
    sys.path.insert(0, os.path.join(ROOT, "tests", "models", "crypto"))
    import ed25519_ref as ref
    import random
    rng = random.Random(25519)
    rows = []
    for i in range(n):
        sk = bytes(rng.randrange(256) for _ in range(32))
        msg = bytes(rng.randrange(256) for _ in range(32 + 4 * i))
        pk, sig = ref.sign(sk, msg)
        assert ref.verify(pk, sig, msg)
        c = lambda b: "{" + ",".join(str(x) for x in b) + "}"  # noqa: E731
        rows.append(f"  {{{c(pk)}, {c(sig)}, {c(msg)}, {len(msg)}}}")
    text = (f"#define NVEC {n}\nstruct vec {{ uint8_t pk[32]; uint8_t sig[64]; uint8_t msg[160]; uint64_t len; }};\n"
            "static const struct vec VEC[NVEC] = {\n" + ",\n".join(rows) + "\n};\n")
    open(path, "w").write(text)


def slug(s):
    return s.lower().replace(" ", "-")


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--samples", type=int, default=15)
    ap.add_argument("--iters", type=int, default=0, help="override the iterations per sample")
    ap.add_argument("--only", action="append", help="workload key (repeatable)")
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    ap.add_argument("--no-awslc", action="store_true", help="leave the assembly reference out")
    ap.add_argument("--json", default=None)
    ap.add_argument("--checkout", action="append", default=[], metavar="LABEL=DIR",
                    help="also build the Clever rows from another checkout (repeatable)")
    o = ap.parse_args(argv)
    if o.samples < 7:
        ap.error("at least 7 samples")
    os.makedirs(OUT, exist_ok=True)
    work = [w for w in WORKLOADS if not o.only or w[0] in o.only]

    builds = [b for b in RUST_BUILDS if not (o.no_awslc and b[1] == "rust-awslc")]
    libs = {}
    for label, crate, lib, flags, _ in builds:
        same = [b[0] for b in builds if b[1:4] == (crate, lib, flags) and b[0] in libs]
        if same:  # one library, another export
            libs[label] = libs[same[0]]
            continue
        tdir = os.path.join(OUT, "rust-" + slug(label))
        env = dict(os.environ, RUSTFLAGS=flags, CARGO_TARGET_DIR=tdir)
        sh(["cargo", "build", "--release", "--quiet", "--locked", "-j", "4"],
           cwd=os.path.join(DIR, crate), env=env)
        libs[label] = os.path.join(tdir, "release", lib)

    if any(w[0] == "ed25519" for w in work):
        write_ed25519_vectors(os.path.join(OUT, "ed25519_vectors.h"))
    exes = {}
    # (row label suffix, compiler, checkout root)
    trees = [("", o.clever, ROOT)]
    for spec in o.checkout:
        label, _, tree = spec.partition("=")
        tree = os.path.abspath(tree)
        trees.append((label, os.path.join(tree, ".lake", "build", "bin", "clever"), tree))
    clever_rows = []
    for tlabel, _, _ in trees:
        for label, flags in CLEVER_BUILDS:
            row = label if not tlabel else (tlabel + label[len("Clever"):])
            clever_rows.append((row, flags, tlabel))
    for key, _, source, driver, sym, _ in work:
        for tlabel, clever, tree in trees:
            cfile = os.path.join(OUT, f"{key}{'-' + slug(tlabel) if tlabel else ''}.c")
            sh([clever, "c", os.path.join(tree, source), "-o", cfile])
            for row, flags, rt in clever_rows:
                if rt != tlabel:
                    continue
                obj = os.path.join(OUT, f"{key}-{slug(row)}.o")
                sh([o.cc, "-std=c11", "-O3", *flags, "-c", cfile, "-o", obj])
                exe = os.path.join(OUT, f"{key}-{slug(row)}")
                sh([o.cc, "-O2", f"-I{OUT}", f"-DFN={sym}", os.path.join(DIR, driver), obj, "-o", exe])
                exes[(key, row)] = exe
        for label, _, _, _, prefix in builds:
            exe = os.path.join(OUT, f"{key}-{slug(label)}")
            sh([o.cc, "-O2", f"-I{OUT}", f"-DFN={prefix}_{sym}", os.path.join(DIR, driver), libs[label], "-o", exe])
            exes[(key, label)] = exe

    load = os.getloadavg()
    print(f"load average at start: {load[0]:.1f} {load[1]:.1f} {load[2]:.1f} (shared machine: noisy)")
    print(f"toolchains: {sh([o.cc, '--version']).splitlines()[0]}; {sh(['rustc', '--version'], cwd=os.path.join(DIR, 'rust')).strip()}")
    report = {"load": load, "samples": o.samples, "rows": []}
    names = [r for r, _, _ in clever_rows] + [b[0] for b in builds]
    for key, title, _, _, _, iters in work:
        iters = o.iters or iters
        times = {n: [] for n in names}
        sums = {}
        for rnd in range(o.samples + 1):
            order = names if rnd % 2 == 0 else list(reversed(names))
            for n in order:
                out = sh([exes[(key, n)], str(iters)]).split()
                sums.setdefault(n, out[0])
                if out[0] != sums[n]:
                    sys.exit(f"{title}: {n} is not deterministic")
                if rnd > 0:  # round 0 is the warm-up
                    times[n].append(float(out[1]))
        if len(set(sums.values())) != 1:
            sys.exit(f"{title}: results differ: {sums}")
        print(f"\n{title}: {iters} calls per sample, {o.samples} samples, checksum {sums[names[0]][:16]}")
        med = {n: statistics.median(times[n]) for n in names}
        print(f"  {'implementation':<20} {'median ns':>10} {'fastest ns':>11}")
        for n in names:
            print(f"  {n:<20} {med[n]:>10.0f} {min(times[n]):>11.0f}")
        print(f"  {'Clever build':<14} {'baseline':<20} {'paired ratio':>12} {'fastest ratio':>14} {'rounds won':>11}   verdict")
        others = [r for r, _, t in clever_rows if t]
        for cn in [r for r, _, t in clever_rows if not t]:
            for bn in others + [b[0] for b in builds]:
                ratios = [c / b for c, b in zip(times[cn], times[bn])]
                pm = statistics.median(ratios)
                won = sum(1 for r in ratios if r < 1)
                verdict = ("win" if pm < 0.95 and won * 3 >= len(ratios) * 2 else
                           "loss" if pm > 1.05 else "tie")
                fr = min(times[cn]) / min(times[bn])
                print(f"  {cn:<14} {bn:<20} {pm:>11.3f}x {fr:>13.3f}x {won:>8}/{len(ratios):<2}   {verdict}")
                report["rows"].append({"workload": key, "clever": cn, "baseline": bn,
                                       "clever_ns": med[cn], "baseline_ns": med[bn],
                                       "paired_ratio": pm, "fastest_ratio": fr, "won": won,
                                       "rounds": len(ratios), "verdict": verdict})
    if o.json:
        json.dump(report, open(o.json, "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
