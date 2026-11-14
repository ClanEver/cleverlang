#!/usr/bin/env python3
"""Compare Clever's wasm routes on both Poseidon2 sources against the Rust fixture.

For examples/poseidon2.clv (canonical field) and examples/poseidon2_lazy.clv (noncanonical),
builds the direct backend (`clever wasm --direct`, optimized and `--no-opt`), the LLVM route
(`clever wasm`, with its default -O3 and with -O3 -mllvm -inline-threshold=100), and,
for reference, the older route this replaced (`clever c` with `unsigned __int128` + clang
--target=wasm32 -O3 -mllvm -inline-threshold=100, linked with Rust's compiler-builtins for
`__multi3`; Binaryen off, like the LLVM route), plus the default Rust build of
bench/poseidon2/rust-fixture. All modules are timed in one Node process, alternating order per
sample (bench/compiler/bench_kernel_wasm.mjs), after it checks all 12 output lanes of every module
against the first at several chain lengths. Build first with `lake build`. Output:
out/wasm-backends/results.json.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.toml").exists())
EXPORTS = ["perm_chain_xor_fast", "perm_chain_out_fast"]


def run(args):
    return subprocess.check_output([str(a) for a in args], cwd=ROOT, text=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=100000)
    ap.add_argument("--samples", type=int, default=9)
    ap.add_argument("--out", type=Path, default=ROOT / "out/wasm-backends")
    ap.add_argument("--wasm-cc", default="/opt/homebrew/opt/llvm/bin/clang")
    opts = ap.parse_args()
    if opts.n < 1 or opts.samples < 1:
        ap.error("n and samples must be positive")
    out = opts.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    compiler = ROOT / ".lake/build/bin/clever"
    sysroot = Path(run(["rustc", "--print", "target-libdir", "--target",
                        "wasm32-unknown-unknown"]).strip())
    builtins = next(sysroot.glob("libcompiler_builtins-*.rlib"))
    target = out / "rust-target"
    run(["cargo", "build", "--offline", "--release", "--lib", "--manifest-path",
         ROOT / "bench/poseidon2/rust-fixture/Cargo.toml", "--target-dir", target,
         "--target", "wasm32-unknown-unknown"])
    cases = [("rust-standard", target / "wasm32-unknown-unknown/release/poseidon_wasm_comparison.wasm")]
    for src in ["poseidon2", "poseidon2_lazy"]:
        clv = ROOT / "examples" / f"{src}.clv"
        run([compiler, "wasm", clv, "--direct", "--no-opt", "-o",
             out / f"{src}.direct-noopt.wasm"])
        run([compiler, "wasm", clv, "--direct", "-o", out / f"{src}.direct.wasm"])
        for name, flags in [("llvm", None), ("llvm-it100", "-O3 -mllvm -inline-threshold=100")]:
            env = dict(os.environ, CLEVER_CC=opts.wasm_cc)
            if flags is not None:
                env["CLEVER_WASM_CFLAGS"] = flags
            subprocess.check_call([str(compiler), "wasm", str(clv), "-o",
                                   str(out / f"{src}.{name}.wasm")], cwd=ROOT, env=env)
        run([compiler, "c", clv, "-o", out / f"{src}.c"])
        run([opts.wasm_cc, "--target=wasm32", "-O3", "-mllvm", "-inline-threshold=100",
             "--no-wasm-opt", "-ffreestanding", "-nostdlib", "-Wl,--no-entry",
             *[f"-Wl,--export={e}" for e in EXPORTS],
             out / f"{src}.c", builtins, "-o", out / f"{src}.c-int128-it100.wasm"])
        cases += [(f"{src}.{v}", out / f"{src}.{v}.wasm")
                  for v in ["direct-noopt", "direct", "llvm", "llvm-it100", "c-int128-it100"]]
    spec = out / "spec.json"
    spec.write_text(json.dumps(dict(n=opts.n, samples=opts.samples,
                                    cases=[dict(name=n, file=str(f)) for n, f in cases])))
    timings = json.loads(run(["node", ROOT / "bench/compiler/bench_kernel_wasm.mjs", spec]))
    rust = next(t["median_ns"] for t in timings if t["name"] == "rust-standard")
    for t, (_, f) in zip(timings, cases):
        t["file"] = str(f.relative_to(ROOT))
        t["bytes"] = f.stat().st_size
        print(f"{t['name']:28} {t['median_ns']:8.1f} ns  {t['median_ns'] / rust:6.3f}x Rust  "
              f"{t['bytes']:7} bytes", flush=True)
    (out / "results.json").write_text(json.dumps(dict(
        n=opts.n, samples=opts.samples, node=run(["node", "--version"]).strip(),
        wasm_compiler=run([opts.wasm_cc, "--version"]).splitlines()[0],
        rustc=run(["rustc", "--version"]).strip(), cases=timings), indent=2) + "\n")


if __name__ == "__main__":
    main()
