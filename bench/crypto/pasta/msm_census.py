#!/usr/bin/env python3
"""Deterministic measurements of one Vesta MSM (SPEC-v2 Appendix B, §10).

  python3 bench/crypto/pasta/msm_census.py [--clever PATH] [--n 2048] [--c 9]
                                           [--icount] [--counts-out FILE] [--src FILE]
                                           [--data-only]

For `--src` (default lib/crypto/vesta.clvr) compiled by `--clever` (default
.lake/build/bin/clever):

* static trap sites in the emitted C, in total and per function;
* check executions of one n-term MSM at window c: the emitted C with a counter before
  every guard (a stand-in for the counting build of SPEC-v2 §7.3), per function and per
  site (`--counts-out` writes them in the `clever checks --counts` format, site ids taken
  from `clever checks --json`, whose `order` field is the emission order of the traps);
* with `--icount`, the user-space instructions of the MSM alone: on Linux by ptrace
  single-stepping between two marks (bench/crypto/pasta/icount.c; slow, about a minute
  per 50M instructions), on macOS from `/usr/bin/time -l` with and without the MSM.

Bases are lifted from x = 1, 2, ... by tests/models/crypto/vesta_ref.py's `lift`; scalars come
from the xorshift of msm.c, below 2^254. The result is checked against that Python model.
Counts are deterministic; nothing here is a time. `--data-only` writes the inputs (and
DATA.expect, the model's result) and prints their path, for tests/perf/drivers/vesta_msm.c.
"""
import argparse
import json
import os
import platform
import re
import struct
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
HERE = os.path.dirname(os.path.abspath(__file__))
# vesta.clvr has `par for` (vesta_msm_par): its C calls the thread runtime (SPEC-v1 §10.4)
RT = [os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(HERE))), "runtime", "clever_rt.c")] + \
    (["-lpthread"] if platform.system() == "Linux" else [])


def model():
    src = open(os.path.join(ROOT, "tests", "models", "crypto", "vesta_ref.py")).read()
    src = src.rsplit("\nmain()", 1)[0]
    ns = {"__name__": "vesta_ref"}
    exec(compile(src, "vesta_ref.py", "exec"), ns)
    return ns


def data(n, out):
    path = os.path.join(out, f"msm_data_{n}.bin")
    exp = path + ".expect"
    if os.path.exists(path) and os.path.exists(exp):
        return path, open(exp).read().strip()
    m = model()
    pts, x = [], 1
    for _ in range(n):
        p = m["lift"](x)
        pts.append(p)
        x = p[0] + 1
    st = 88172645463325252 ^ n
    sc = []
    for _ in range(4 * n):
        st ^= (st << 13) & (2**64 - 1)
        st ^= st >> 7
        st ^= (st << 17) & (2**64 - 1)
        sc.append(st)
    for i in range(n):
        sc[4 * i + 3] &= 0x3FFFFFFFFFFFFFFF
    ks = [sum(sc[4 * i + j] << (64 * j) for j in range(4)) for i in range(n)]
    # the model: sum of double-and-add products, affine, independent of the code
    total = None
    for p, k in zip(pts, ks):
        total = m["add"](total, m["mul"](k, p))
    words = [v for p in pts for v in m["limbs"](p[0]) + m["limbs"](p[1])] + sc
    with open(path, "wb") as f:
        f.write(struct.pack(f"<{len(words)}Q", *words))
    want = "1 0 0 0 0 0 0 0 0" if total is None else \
        "0 " + " ".join(map(str, m["limbs"](total[0]) + m["limbs"](total[1])))
    open(exp, "w").write(want + "\n")
    return path, want


def sh(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        sys.exit(f"failed: {' '.join(cmd)}\n{r.stderr}")
    return r


TRAP = re.compile(r"^(\s*)__builtin_trap\(\); /\* (.*) \*/$")
FUNC = re.compile(r"^(?:static )?(?:inline )?[\w ]+\b(clv_\w+|\w+)\((.*)\) \{$")


def instrument(ctext):
    """Insert `clv_census[k]++;` before the `if` of the k-th guard. Returns the new C, the
    number of guards and the C function each one is in."""
    lines = ctext.split("\n")
    out, k, funcs, cur = [], 0, [], "?"
    for i, line in enumerate(lines):
        m = FUNC.match(line)
        if m and not line.startswith(" "):
            cur = m.group(1)
        if TRAP.match(line):
            j = len(out) - 1
            if not out[j].lstrip().startswith("if ("):
                sys.exit(f"unexpected guard shape before line {i + 1}: {out[j]!r}")
            ind = out[j][: len(out[j]) - len(out[j].lstrip())]
            out.insert(j, f"{ind}clv_census[{k}]++;")
            funcs.append(cur)
            k += 1
        out.append(line)
    head = (f"#include <stdio.h>\nunsigned long long clv_census[{max(k, 1)}];\n"
            "__attribute__((destructor)) static void clv_census_dump(void) {\n"
            "  const char* p = getenv(\"CLV_CENSUS\"); if (!p) return;\n"
            "  FILE* f = fopen(p, \"w\"); if (!f) return;\n"
            f"  for (int i = 0; i < {k}; i++) fprintf(f, \"%llu\\n\", clv_census[i]);\n"
            "  fclose(f);\n}\n"
            f"void clv_census_reset(void) {{ for (int i = 0; i < {k}; i++) clv_census[i] = 0; }}\n")
    return "#include <stdlib.h>\n" + head + "\n".join(out), k, funcs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake/build/bin/clever"))
    ap.add_argument("--src", default=os.path.join(ROOT, "lib/crypto/vesta.clvr"))
    ap.add_argument("--n", type=int, default=2048)
    ap.add_argument("--c", type=int, default=9)
    ap.add_argument("--icount", action="store_true")
    ap.add_argument("--counts-out")
    ap.add_argument("--out", default=os.path.join(ROOT, "out", "msm-census"))
    ap.add_argument("--data-only", action="store_true",
                    help="write the inputs and the model's result, print the data path, stop")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    if a.data_only:
        print(data(a.n, a.out)[0])
        return
    cc = os.environ.get("CC", "clang")
    print(f"machine: {platform.system()} {platform.release()} {platform.machine()}, "
          f"load {' '.join(f'{x:.2f}' for x in os.getloadavg())}")
    dpath, want = data(a.n, a.out)
    cfile = os.path.join(a.out, "vesta.c")
    sh([a.clever, "c", a.src, "-o", cfile])
    ctext = open(cfile).read()
    inst, k, funcs = instrument(ctext)
    sites = None
    if a.counts_out:
        sites = json.loads(sh([a.clever, "checks", a.src, "--json"]).stdout)
        sites.sort(key=lambda r: r["order"])
        if k != len(sites):
            sys.exit(f"{k} guards in the C but {len(sites)} trap sites from clever checks")
    print(f"static trap sites: {k}")
    per = {}
    for f in funcs:
        per[f] = per.get(f, 0) + 1
    for f, v in sorted(per.items(), key=lambda kv: -kv[1])[:8]:
        print(f"  {f:40s} {v}")
    # counting build
    ifile = os.path.join(a.out, "vesta_census.c")
    open(ifile, "w").write(inst)
    exe = os.path.join(a.out, "msm_census_counts")
    flags = ["-std=c11", "-O2", "-w"]
    sh([cc, *flags, ifile, os.path.join(HERE, "msm_census.c"), *RT, "-o", exe])
    cpath = os.path.join(a.out, "census.txt")
    r = sh([exe, dpath, str(a.n), str(a.c)], env={**os.environ, "CLV_CENSUS": cpath})
    if r.stdout.strip() != want:
        sys.exit(f"wrong MSM result:\n got  {r.stdout.strip()}\n want {want}")
    counts = [int(x) for x in open(cpath).read().split()]
    total = sum(counts)
    print(f"check executions, {a.n}-term MSM at c = {a.c}: {total:,} (result matches the model)")
    perf = {}
    for f, v in zip(funcs, counts):
        perf[f] = perf.get(f, 0) + v
    for f, v in sorted(perf.items(), key=lambda kv: -kv[1])[:8]:
        print(f"  {f:40s} {v:,}")
    if a.counts_out:
        recs = [{"site": s["site"], "count": n} for s, n in zip(sites, counts)]
        json.dump({"sites": recs}, open(a.counts_out, "w"))
    if a.icount:
        exe = os.path.join(a.out, "msm_census")
        sh([cc, "-std=c11", "-O3", "-mcpu=native", "-w", cfile,
            os.path.join(HERE, "msm_census.c"), *RT, "-o", exe])
        if platform.system() == "Linux":
            ic = os.path.join(a.out, "icount")
            sh([cc, "-O2", os.path.join(HERE, "icount.c"), "-o", ic])
            r = sh([ic, exe, dpath, str(a.n), str(a.c)], env={**os.environ, "ICOUNT_MARK": "1"})
            if r.stdout.strip() != want:
                sys.exit("wrong MSM result under icount")
            n = int(re.search(r"instructions (\d+)", r.stderr).group(1))
            print(f"instructions in the MSM (ptrace single-step count): {n:,}")
        elif platform.system() == "Darwin":
            def ins(extra):
                r = subprocess.run(["/usr/bin/time", "-l", exe, dpath, str(a.n), str(a.c), *extra],
                                   capture_output=True, text=True)
                return int(re.search(r"(\d+)\s+instructions retired", r.stderr).group(1))
            n = ins([]) - ins(["skip"])
            print(f"instructions in the MSM (/usr/bin/time -l, with minus without): {n:,}")
        else:
            print("instructions: no counter on this system")


main()
