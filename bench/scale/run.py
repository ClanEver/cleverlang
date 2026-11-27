#!/usr/bin/env python3
"""bench/scale: @derive(Codec<Scale>) against parity-scale-codec 3 (derive).

Builds scale.clvr (`clever c`, clang -O3 -mcpu=native) and bench/scale/rust (cargo --release,
-C target-cpu=native, fat LTO), checks that Clever's encoding of the block equals
parity-scale-codec's byte for byte and that decoding parity's bytes re-encodes to them, then
times encode and decode of a block of N transactions (best sample of `rounds` rounds in
alternating order; each sample the best of REPS calls, bench/scale/driver.c). Holds the host
bench lock while timing.

  run.py [--n 10000,100] [--rounds 5] [--lock ../.hostbench.lock] [--base-compiler CLEVER]
"""
import argparse, json, os, subprocess, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def sh(*a, **k):
    return subprocess.check_output([str(x) for x in a], text=True, **k).strip()


def build(compiler, out, name):
    d = out / name
    d.mkdir(parents=True, exist_ok=True)
    (d / "scale.clvr").write_text((HERE / "scale.clvr").read_text())
    (d / "clever.toml").write_text(f'[deps]\nstd = {{ path = "{(ROOT / "lib/std").resolve()}" }}\n')
    sh(compiler, "c", d / "scale.clvr", "-o", d / "scale.c")
    sh("clang", "-O3", "-mcpu=native", "-w", d / "scale.c", HERE / "driver.c", "-o", d / "bench")
    return d / "bench"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--compiler", default=str(ROOT / ".lake/build/bin/clever"))
    p.add_argument("--n", default="10000,100")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--reps", type=int, default=10)
    p.add_argument("--lock", type=Path)
    p.add_argument("--out", type=Path, default=ROOT / "out/scale")
    p.add_argument("--base-compiler")
    o = p.parse_args()
    o.out.mkdir(parents=True, exist_ok=True)
    exes = {"clever": build(o.compiler, o.out, "new")}
    if o.base_compiler:
        exes["base"] = build(o.base_compiler, o.out, "base")
    subprocess.check_call(["cargo", "build", "--release", "-q"], cwd=HERE / "rust")
    rust = HERE / "rust/target/release/scale_bench"
    work = o.out / "work"
    work.mkdir(exist_ok=True)

    def run(impl, op, arg, reps):
        out = sh(rust if impl == "parity" else exes[impl], op, arg, reps, cwd=work)
        _, r, t = out.split()
        return int(r), float(t)

    ns = [int(x) for x in o.n.split(",")]
    for n in ns:
        run("parity", "encode", n, 1)
        want = (work / f"block-{n}.rust").read_bytes()
        for impl in exes:
            run(impl, "encode", n, 1)
            if (work / f"block-{n}.clever").read_bytes() != want:
                raise SystemExit(f"encode {n} {impl}: bytes differ from parity-scale-codec's")
            run(impl, "decode", f"block-{n}.rust", 1)
            if (work / f"block-{n}.rust.again.clever").read_bytes() != want:
                raise SystemExit(f"decode {n} {impl}: re-encoding differs from parity's bytes")
    print("checks passed: encodings equal parity-scale-codec's", flush=True)
    impls = list(exes) + ["parity"]
    if o.lock:
        while True:
            try:
                o.lock.mkdir()
                break
            except FileExistsError:
                print("waiting for the bench lock", flush=True)
                time.sleep(30)
        (o.lock / "owner").write_text(f"std-json-hash bench/scale pid {os.getpid()} {time.ctime()}\n")
    report = {"load_start": os.getloadavg(), "rows": []}
    try:
        for n in ns:
            for op, arg in [("encode", str(n)), ("decode", f"block-{n}.rust")]:
                best, res = {}, {}
                load = os.getloadavg()[0]
                for r in range(o.rounds):
                    for impl in (impls if r % 2 == 0 else impls[::-1]):
                        x, t = run(impl, op, arg, o.reps)
                        res[impl] = x
                        best[impl] = min(best.get(impl, 1e9), t)
                if len(set(res.values())) != 1:
                    raise SystemExit(f"{op} {n}: results differ {res}")
                us = {k: v * 1e6 for k, v in best.items()}
                report["rows"].append({"op": op, "n": n, "us": us, "load": load})
                line = f"{op:7} n={n:6}" + "".join(f" {k} {v:9.1f} us" for k, v in us.items())
                line += f" | clever/parity {us['clever'] / us['parity']:.2f}"
                if "base" in us:
                    line += f" base/parity {us['base'] / us['parity']:.2f}"
                print(line + f" load {load:.1f}", flush=True)
    finally:
        if o.lock:
            (o.lock / "owner").unlink()
            o.lock.rmdir()
    report["load_end"] = os.getloadavg()
    (o.out / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
