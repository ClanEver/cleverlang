#!/usr/bin/env python3
"""Poseidon2 chained-permutation benchmark (driven by bench/poseidon2/bench.sh).

Times `perm_chain_xor(N)` from examples/poseidon2.clv compiled to C (clang -O3, generated
driver from tools/c_harness.py) and to wasm (Node, tools/wasm_run.mjs), against the Rust
oracle `poseidon2-oracle perm N` (bench/poseidon2/oracle) (its own internal timer). Best of REPS runs each. Every
result must equal the xor of the oracle's 12 output elements; exit 1 otherwise.
"""
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
TOOLS = os.path.join(ROOT, "tools")
sys.path.insert(0, TOOLS)
import c_harness  # noqa: E402
import clvsig  # noqa: E402

SRC = os.path.join(ROOT, "examples", "poseidon2.clv")


def run(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, **kw)
    if p.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)}: exit {p.returncode}: {p.stderr.strip()[:500]}")
    return p.stdout


def parse_rt(out):
    r = re.search(r"^R (\S+)$", out, re.M)
    t = re.search(r"^TIME (\S+)$", out, re.M)
    if not r or not t:
        raise RuntimeError(f"unexpected output: {out.strip()[:300]}")
    return r.group(1), float(t.group(1))


FNS = ["perm_chain_xor", "perm_chain_xor_fast"]


def build_c(o, sigs):
    cfile = os.path.join(o.out, "poseidon2.c")
    run([o.clever, "c", SRC, "-o", cfile])
    obj = os.path.join(o.out, "poseidon2.o")
    run([o.cc, "-std=c11", *o.cflags.split(), "-c", cfile, "-o", obj])
    hfile = os.path.join(o.out, "bench_harness.c")
    open(hfile, "w").write(c_harness.generate([sigs[f] for f in FNS], [], bench=True))
    exe = os.path.join(o.out, "poseidon2_bench")
    run([o.cc, "-std=c11", "-O2", "-w", hfile, obj, "-o", exe])
    return exe


def bench_c(o, exe, fn):
    return parse_rt(run([exe, str(o.reps), fn, str(o.n)]))


def build_wasm(o, sigs):
    wfile = os.path.join(o.out, "poseidon2.wasm")
    run([o.clever, "wasm", SRC, "-o", wfile])
    return wfile


def bench_wasm(o, wfile, fn):
    sigs = clvsig.signatures(open(SRC).read())
    spec = {"wasm": wfile, "sigs": {fn: sigs[fn].json()},
            "calls": [[fn, [str(o.n)]]], "bench": True, "reps": o.reps}
    sfile = os.path.join(o.out, f"bench_wasm_{fn}.json")
    json.dump(spec, open(sfile, "w"))
    return parse_rt(run([o.node, os.path.join(TOOLS, "wasm_run.mjs"), sfile]))


def bench_oracle(o):
    best, xor = None, None
    for _ in range(o.reps):
        out = run([o.oracle, "perm", str(o.n)])
        vals = [int(l) for l in out.split("\n") if l.strip().isdigit()]
        m = re.search(r"# perm x\d+: ([0-9.]+) ms", out)
        if len(vals) != 12 or not m:
            raise RuntimeError(f"unexpected oracle output: {out[:300]}")
        x = 0
        for v in vals:
            x ^= v
        xor = str(x)
        t = float(m.group(1))
        best = t if best is None else min(best, t)
    return xor, best


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int, nargs="?", default=100000)
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default="clang")
    ap.add_argument("--cflags", default="-O3")
    ap.add_argument("--node", default="node")
    ap.add_argument("--oracle",
                    default=os.environ.get("CLEVER_POSEIDON2_ORACLE", os.path.join(
                        ROOT, "bench/poseidon2/oracle/target/release/poseidon2-oracle")))
    ap.add_argument("--out", default=os.path.join(ROOT, "out", "bench"))
    ap.add_argument("--reps", type=int, default=5)
    o = ap.parse_args(argv)
    os.makedirs(o.out, exist_ok=True)
    sigs = clvsig.signatures(open(SRC).read())

    results = []  # (label, value or None, ms or None, error)
    want = None
    if os.path.exists(o.oracle):
        try:
            want, ms = bench_oracle(o)
            results.append(("rust oracle (qp-poseidon-core)", want, ms, ""))
        except RuntimeError as e:
            results.append(("rust oracle (qp-poseidon-core)", None, None, str(e)))
    else:
        results.append(("rust oracle (qp-poseidon-core)", None, None, f"not found: {o.oracle}"))
    for label, build, f in ((f"C ({o.cc} {o.cflags})", build_c, bench_c),
                            (f"wasm ({o.node})", build_wasm, bench_wasm)):
        try:
            art = build(o, sigs)
        except RuntimeError as e:
            for fn in FNS:
                results.append((f"{label} {fn}", None, None, str(e)))
            continue
        for fn in FNS:
            try:
                v, ms = f(o, art, fn)
                results.append((f"{label} {fn}", v, ms, ""))
            except RuntimeError as e:
                results.append((f"{label} {fn}", None, None, str(e)))

    base = results[0][2]
    print(f"Poseidon2 width 12, {o.n} chained permutations from [0..11], best of {o.reps}")
    print(f"{'target':<44} {'total ms':>10} {'ns/perm':>9} {'vs rust':>8}  result")
    bad = 0
    for label, v, ms, err in results:
        if ms is None:
            print(f"{label:<44} {'-':>10} {'-':>9} {'-':>8}  ERROR {err[:200]}")
            bad += 1
            continue
        ok = want is None or v == want
        bad += not ok
        ratio = f"{ms / base:.2f}x" if base else "-"
        print(f"{label:<44} {ms:>10.2f} {ms * 1e6 / o.n:>9.1f} {ratio:>8}  "
              f"{v} {'ok' if ok else 'MISMATCH (want ' + str(want) + ')'}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
