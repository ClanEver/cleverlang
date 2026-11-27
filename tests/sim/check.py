#!/usr/bin/env python3
"""Deterministic simulation (SPEC-v3 §10.6), driven by tests/sim/run.sh.

1. Schedule independence (§10.3): every call of the `suspend` exports of
   tests/cases/conc_{tasks,actors,heapmsg}.clvr gives its .expect result (from the Python models of
   tests/models/expects/concurrency.py) under `clever sim --seeds 200`.
2. The interpreter, the C build and the wasm build run the same scheduler: for seeds
   0 .. 19, tests/sim/order.clvr (whose result records the interleaving) gives the same
   result on all three, and those results are not all equal.

    python3 tests/sim/check.py CLEVER OUTDIR
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import clvsig  # noqa: E402

CLEVER, OUT = sys.argv[1], sys.argv[2]
CC = os.environ.get("CC", "clang")
NODE = os.environ.get("NODE", "node")
fails = 0


def sh(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT)
    return r.returncode, r.stdout, r.stderr


def fail(msg):
    global fails
    fails += 1
    print("FAIL " + msg)


# 1. schedule independence
for case in ("conc_tasks", "conc_actors", "conc_heapmsg"):
    src = f"tests/cases/{case}.clvr"
    sigs = clvsig.signatures(clvsig.load_source(os.path.join(ROOT, src)))
    text = open(os.path.join(ROOT, f"tests/cases/{case}.expect")).read()
    calls = re.findall(r"^>>> (.*)\n((?:(?!>>> ).*\n?)*)", text, re.M)
    n = 0
    for head, want in calls:
        fn, *args = head.split()
        if not getattr(sigs.get(fn), "suspend", False):
            continue
        want = want.rstrip("\n")
        code, so, se = sh([CLEVER, "sim", src, "--entry", fn, "--seeds", "200", "--expect", want, *args])
        if code != 0:
            fail(f"{case} {head}: {so.strip()} {se.strip()}")
        n += 1
    print(f"ok   {case}: {n} calls give their expected result for seeds 0..199")

# 2. interp = C = wasm, seed by seed
src = "tests/sim/order.clvr"
sigs = clvsig.signatures(clvsig.load_source(os.path.join(ROOT, src)))
driver = os.path.join(OUT, "order_main.c")
open(driver, "w").write('#include <stdint.h>\n#include <stdio.h>\nuint64_t order(uint64_t);\n'
                        'int main(void) { printf("%llu\\n", (unsigned long long)order(0)); return 0; }\n')
seen = set()
for seed in range(20):
    code, so, se = sh([CLEVER, "run", src, "order", "0", "--seed", str(seed)])
    ref = so.strip()
    cfile, exe = os.path.join(OUT, f"order{seed}.c"), os.path.join(OUT, f"order{seed}")
    sh([CLEVER, "c", src, "--seed", str(seed), "-o", cfile])
    # the seeded scheduler natively (-DCLEVER_SIM; without it the tasks run on the multi-core
    # executor, SPEC-v3 §10.9 C5, whose schedule no seed decides)
    code2, _, se2 = sh([CC, "-std=c11", "-O2", "-w", "-DCLEVER_SIM", cfile, driver, "-o", exe])
    c_out = sh([exe])[1].strip() if code2 == 0 else f"<cc: {se2[:200]}>"
    wfile = os.path.join(OUT, f"order{seed}.wasm")
    sh([CLEVER, "wasm", src, "--seed", str(seed), "-o", wfile])
    spec = {"wasm": wfile, "sigs": {"order": sigs["order"].json()}, "calls": [["order", ["0"]]]}
    sfile = os.path.join(OUT, f"order{seed}.json")
    json.dump(spec, open(sfile, "w"))
    w_out = sh([NODE, os.path.join(ROOT, "tools", "wasm_run.mjs"), sfile])[1].strip()
    w_out = w_out[2:] if w_out.startswith("R ") else w_out
    if not (ref == c_out == w_out):
        fail(f"order seed {seed}: interp {ref}, c {c_out}, wasm {w_out}")
    seen.add(ref)
if len(seen) < 2:
    fail(f"order: every seed gave {seen}; the schedule should matter")
print(f"ok   order: interp, C and wasm agree on seeds 0..19 ({len(seen)} distinct interleavings)")
sys.exit(1 if fails else 0)
