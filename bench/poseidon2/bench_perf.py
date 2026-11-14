#!/usr/bin/env python3
"""The Poseidon2 benchmark behind docs/perf/PERF.md: Clever against Rust, in one run.

Sources: examples/poseidon2.clv (canonical field elements) and examples/poseidon2_lazy.clv
(noncanonical words, proven field laws); more with `--variant name=path.clv`.
Every Clever source is built four ways:
  * native `c-O3`:    `clever c` + clang -O3 (the plain build);
  * native `c-it100`: the same C with -O3 -mllvm -inline-threshold=100 (a tuned build,
                      reported separately because Rust is not tuned to match);
  * `wasm`:           `clever wasm` (the default LLVM route, its default flags);
  * `wasm-direct`:    `clever wasm --direct` (the reference emitter).
Rust is bench/poseidon2/rust-fixture (qp-poseidon-core 3.1.0), its release profile with no extra
flags, as a static library linked into the same C bench driver (native) and as a
wasm32-unknown-unknown module (wasm).

Measurement: the workload is `perm_chain_xor_fast(n)`: n chained permutations from state
[0..11], inside one call. Native binaries run in one alternating loop (order reversed every
other sample) after one discarded warmup round, and every binary must print the same value.
All wasm modules run in one Node process the same way (bench/compiler/bench_kernel_wasm.mjs, which
first checks all 12 output lanes of every module against the first at several chain lengths
and runs each once as warmup). Medians are reported, with the ratio to Rust from the same
loop and the spread (min..max) so that noise is visible. Nothing is compared across runs.

Build first with `lake build`. Output: <out>/results.json (default out/perf).
"""
import argparse
import json
import os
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
NATIVE_FLAGS = {"c-O3": ["-O3"], "c-it100": ["-O3", "-mllvm", "-inline-threshold=100"]}


def run(args, env=None):
    return subprocess.check_output([str(a) for a in args], cwd=ROOT, text=True, env=env)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--n", type=int, default=100000, help="permutations per sample")
    ap.add_argument("--samples", type=int, default=9)
    ap.add_argument("--out", type=Path, default=ROOT / "out/perf")
    ap.add_argument("--cc", default="clang", help="native C compiler")
    ap.add_argument("--wasm-cc", default="/opt/homebrew/opt/llvm/bin/clang",
                    help="clang with the wasm32 target (CLEVER_CC of `clever wasm`)")
    ap.add_argument("--variant", action="append", default=[], metavar="NAME=PATH",
                    help="an extra Clever source exporting the same functions")
    opts = ap.parse_args()
    if opts.n < 1 or opts.samples < 1:
        ap.error("n and samples must be positive")
    out = opts.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    compiler = ROOT / ".lake/build/bin/clever"

    sources = [("canonical", ROOT / "examples/poseidon2.clv"),
               ("lazy", ROOT / "examples/poseidon2_lazy.clv")]
    for v in opts.variant:
        name, _, path = v.partition("=")
        sources.append((name, Path(path).resolve()))

    sig = clvsig.signatures(sources[0][1].read_text())[FN]
    harness = out / "harness.c"
    harness.write_text(c_harness.generate([sig], [], bench=True))

    native, wasm = [], []
    wasm_env = dict(os.environ, CLEVER_CC=opts.wasm_cc)
    wasm_env.pop("CLEVER_WASM_CFLAGS", None)
    for name, src in sources:
        dest = out / name
        dest.mkdir(exist_ok=True)
        cfile = dest / "program.c"
        run([compiler, "c", src, "-o", cfile])
        for tag, flags in NATIVE_FLAGS.items():
            obj, exe = dest / f"{tag}.o", dest / tag
            run([opts.cc, "-std=c11", *flags, "-c", cfile, "-o", obj])
            run([opts.cc, "-std=c11", "-O2", "-w", "-Wl,-dead_strip", harness, obj, "-o", exe])
            native.append((f"{name}.{tag}", exe))
        run([compiler, "wasm", src, "-o", dest / "llvm.wasm"], wasm_env)
        wasm.append((f"{name}.wasm", dest / "llvm.wasm"))
        run([compiler, "wasm", src, "--direct", "-o", dest / "direct.wasm"])
        wasm.append((f"{name}.wasm-direct", dest / "direct.wasm"))

    manifest = ROOT / "bench/poseidon2/rust-fixture/Cargo.toml"
    target = out / "rust" / "target"
    env = dict(os.environ)
    env.pop("RUSTFLAGS", None)
    cargo = ["cargo", "build", "--offline", "--release", "--lib", "--manifest-path", manifest,
             "--target-dir", target]
    run([*cargo, "--target", "wasm32-unknown-unknown"], env)
    run(cargo, env)
    run([opts.cc, "-std=c11", "-O2", "-w", "-Wl,-dead_strip", harness,
         target / "release/libposeidon_wasm_comparison.a", "-o", out / "rust" / "native"])
    native.append(("rust", out / "rust" / "native"))
    wasm.append(("rust", target / "wasm32-unknown-unknown/release/poseidon_wasm_comparison.wasm"))

    load_before = os.getloadavg()
    spec = out / "wasm-spec.json"
    spec.write_text(json.dumps(dict(n=opts.n, samples=opts.samples,
                                    cases=[dict(name=n, file=str(f)) for n, f in wasm])))
    wasm_times = json.loads(run(["node", ROOT / "bench/compiler/bench_kernel_wasm.mjs", spec]))

    times = {n: [] for n, _ in native}
    want = None
    for k in range(-1, opts.samples):  # round -1 is the warmup
        for name, exe in (native if k % 2 == 0 else list(reversed(native))):
            text = run([exe, "1", FN, opts.n])
            value = re.search(r"^R (\d+)$", text, re.M)[1]
            want = want or value
            if value != want:
                raise RuntimeError(f"{name}: native output {value} disagrees with {want}")
            if k >= 0:
                times[name].append(
                    float(re.search(r"^TIME ([\d.]+)$", text, re.M)[1]) * 1e6 / opts.n)
    print(f"native outputs agree (xor {want})", flush=True)

    rows = []

    def add(target, name, samples, rust_median, path):
        med = statistics.median(samples)
        rows.append(dict(target=target, name=name, median_ns=med, ratio=med / rust_median,
                         min_ns=min(samples), max_ns=max(samples), samples_ns=samples,
                         bytes=path.stat().st_size if target == "wasm" else None))

    rust_n = statistics.median(times["rust"])
    for name, exe in native:
        add("native", name, times[name], rust_n, exe)
    wsamples = {t["name"]: [m * 1e6 / opts.n for m in t["ms"]] for t in wasm_times}
    rust_w = statistics.median(wsamples["rust"])
    for name, path in wasm:
        add("wasm", name, wsamples[name], rust_w, path)
    for r in rows:
        size = f"  {r['bytes']:7} bytes" if r["bytes"] else ""
        print(f"{r['target']:6} {r['name']:24} {r['median_ns']:8.1f} ns  "
              f"({r['min_ns']:.1f}..{r['max_ns']:.1f})  {r['ratio']:6.3f}x rust{size}", flush=True)
    (out / "results.json").write_text(json.dumps(dict(
        n=opts.n, samples=opts.samples, xor=want,
        load_before=load_before, load_after=os.getloadavg(),
        commit=run(["git", "rev-parse", "--short", "HEAD"]).strip(),
        cc=run([opts.cc, "--version"]).splitlines()[0],
        wasm_cc=run([opts.wasm_cc, "--version"]).splitlines()[0],
        node=run(["node", "--version"]).strip(), rustc=run(["rustc", "--version"]).strip(),
        rows=rows), indent=2) + "\n")


if __name__ == "__main__":
    main()
