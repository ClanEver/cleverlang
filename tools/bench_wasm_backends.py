#!/usr/bin/env python3
"""Compare Clever's wasm routes on both Poseidon2 sources against the Rust fixture.

For examples/poseidon2.clv (canonical field) and examples/poseidon2_lazy.clv (noncanonical),
builds the direct backend (`clever wasm`, optimized and `--no-opt`) and the LLVM route
(`clever c` + clang --target=wasm32, -O3 and -O3 -mllvm -inline-threshold=100), plus the
default Rust build of tests/perf/poseidon-rust. All modules are timed in one Node process,
alternating order per sample (tools/bench_kernel_wasm.mjs), after it checks all 12 output
lanes of every module against the first at several chain lengths. Build first with
`lake build`. Output: out/wasm-backends/results.json.
"""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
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
         ROOT / "tests/perf/poseidon-rust/Cargo.toml", "--target-dir", target,
         "--target", "wasm32-unknown-unknown"])
    cases = [("rust-standard", target / "wasm32-unknown-unknown/release/poseidon_wasm_comparison.wasm")]
    for src in ["poseidon2", "poseidon2_lazy"]:
        clv = ROOT / "examples" / f"{src}.clv"
        run([compiler, "wasm", clv, "--no-opt", "-o", out / f"{src}.direct-noopt.wasm"])
        run([compiler, "wasm", clv, "-o", out / f"{src}.direct.wasm"])
        run([compiler, "c", clv, "-o", out / f"{src}.c"])
        for name, flags in [("llvm-o3", ["-O3"]), ("llvm-it100", ["-O3", "-mllvm", "-inline-threshold=100"])]:
            run([opts.wasm_cc, "--target=wasm32", *flags, "-ffreestanding", "-nostdlib",
                 "-Wl,--no-entry", *[f"-Wl,--export={e}" for e in EXPORTS],
                 out / f"{src}.c", builtins, "-o", out / f"{src}.{name}.wasm"])
        cases += [(f"{src}.{v}", out / f"{src}.{v}.wasm")
                  for v in ["direct-noopt", "direct", "llvm-o3", "llvm-it100"]]
    spec = out / "spec.json"
    spec.write_text(json.dumps(dict(n=opts.n, samples=opts.samples,
                                    cases=[dict(name=n, file=str(f)) for n, f in cases])))
    timings = json.loads(run(["node", ROOT / "tools/bench_kernel_wasm.mjs", spec]))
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
