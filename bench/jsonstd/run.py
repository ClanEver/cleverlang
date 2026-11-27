#!/usr/bin/env python3
"""bench/jsonstd: lib/std/json.clvr and @derive(Codec<Json>) against serde_json and sonic-rs.

Builds jsonstd.clvr (`clever c`, clang -O3 -mcpu=native) and bench/jsonstd/rust (cargo --release,
-C target-cpu=native, fat LTO). Rows: parse and stringify of simdjson's twitter, canada and
citm_catalog files (a JsonValue / serde_json::Value / sonic_rs::Value), parse of twitter and
citm_catalog without their whitespace (`.min`, made by wsruns.py: what the whitespace costs
each parser), and typed encode and decode of a batch of 10,000 records (People). Every sample is a fresh process taking the best of
REPS calls (bench/jsonstd/driver.c says what one call is); `rounds` rounds alternate the order
of the implementations; a row's time is its best sample. Checks before timing: stringify's
output parses (Python's json, integers as floats) to the input's value for every
implementation, encode's bytes equal serde_json's, and decode re-encodes serde's text to
itself. Holds the host bench lock while timing.

  run.py --data DIR [--rounds 5] [--lock ../.hostbench.lock] [--base-compiler CLEVER]
         [--base-std DIR] [--std DIR] [--rows parse,stringify:canada]

--rows: only the rows whose `op:arg` contains one of these (comma-separated) texts.

--data: simdjson-data's jsonexamples. --base-compiler / --base-std: also time jsonstd.clvr built
by another compiler (its derive prelude) against another lib/std, as `base`.
"""
import argparse, json, os, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FILES = ["twitter.json", "canada.json", "citm_catalog.json"]
# parsed only: the same values without the whitespace outside strings
MIN_FILES = ["twitter.min.json", "citm_catalog.min.json"]


def sh(*a, **k):
    return subprocess.check_output([str(x) for x in a], text=True, **k).strip()


def build(compiler, std, out, name, src=None):
    d = out / name
    d.mkdir(parents=True, exist_ok=True)
    (d / "jsonstd.clvr").write_text(Path(src or HERE / "jsonstd.clvr").read_text())
    (d / "clever.toml").write_text(f'[deps]\nstd = {{ path = "{Path(std).resolve()}" }}\n')
    sh(compiler, "c", d / "jsonstd.clvr", "-o", d / "jsonstd.c")
    sh("clang", "-O3", "-mcpu=native", "-w", d / "jsonstd.c", HERE / "driver.c", "-o", d / "bench")
    return d / "bench"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--compiler", default=str(ROOT / ".lake/build/bin/clever"))
    p.add_argument("--data", type=Path, required=True)
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--reps", type=int, default=10)
    p.add_argument("--lock", type=Path)
    p.add_argument("--out", type=Path, default=ROOT / "out/jsonstd")
    p.add_argument("--base-compiler")
    p.add_argument("--base-std", type=Path)
    p.add_argument("--std", type=Path, default=ROOT / "lib/std",
                   help="the standard library of the `clever` column (default: this checkout's; "
                        "a copy keeps a queued run from seeing later edits)")
    p.add_argument("--rows", default="")
    p.add_argument("--base-src", type=Path,
                   help="the bench source for the base build (a lib/std without parseJsonBytes "
                        "needs the version of commit 8e9c8ba, which parses a String; one from "
                        "before the node buffer, whose JsonValue is an enum, the version of "
                        "commit 17a76692: `git show 17a76692:bench/jsonstd/jsonstd.clvr`)")
    o = p.parse_args()
    # (the benchmarks run in out/work: every path is made absolute first)
    o.out, o.data, o.std = o.out.resolve(), o.data.resolve(), o.std.resolve()
    o.out.mkdir(parents=True, exist_ok=True)
    exes = {"clever": build(o.compiler, o.std, o.out, "new")}
    if o.base_compiler or o.base_std:
        exes["base"] = build(o.base_compiler or o.compiler, o.base_std or o.std, o.out, "base",
                             o.base_src)
    subprocess.check_call(["cargo", "build", "--release", "-q"], cwd=HERE / "rust")
    rust = HERE / "rust/target/release/jsonstd_bench"
    work = o.out / "work"
    work.mkdir(exist_ok=True)
    for f in FILES:
        (work / f).write_bytes((o.data / f).read_bytes())
    for f in MIN_FILES:
        sh(sys.executable, HERE / "wsruns.py", "--minify", work / f.replace(".min", ""), work / f)

    def run(impl, op, arg, reps):
        if impl in ("serde", "sonic"):
            out = sh(rust, op, arg, reps, impl, cwd=work)
        else:
            out = sh(exes[impl], op, arg, reps, cwd=work)
        _, r, t = out.split()
        return int(r), float(t)

    impls = list(exes) + ["serde", "sonic"]
    # correctness first
    for f in FILES + MIN_FILES:
        want = json.loads((work / f).read_bytes(), parse_int=float)
        if f in MIN_FILES and want != json.loads((work / f.replace(".min", "")).read_bytes(),
                                                 parse_int=float):
            raise SystemExit(f"{f}: not the value of the file it was made from")
        for impl in impls:
            run(impl, "stringify", f, 1)
            tag = "clever" if impl in exes else impl
            if impl in exes:
                txt = (work / f"{f}.out.clever").read_bytes()
            else:
                txt = (work / f"{f}.out.{impl}").read_bytes()
            ok = json.loads(txt, parse_int=float) == want
            if not ok and not (impl == "serde" and f == "canada.json"):
                raise SystemExit(f"stringify {f} {impl}: output differs from the input's value")
    for impl in impls:
        run(impl, "encode", "10000", 1)
    serde_text = (work / "people-10000.serde").read_bytes()
    for impl in exes:
        run(impl, "encode", "10000", 1)
        if (work / "people-10000.clever").read_bytes() != serde_text:
            raise SystemExit(f"encode {impl}: bytes differ from serde_json's")
        run(impl, "decode", "people-10000.serde", 1)
        if (work / "people-10000.serde.again.clever").read_bytes() != serde_text:
            raise SystemExit(f"decode {impl}: re-encoding differs from serde_json's text")
    print("checks passed (serde_json's default float parsing is not correctly rounded on "
          "canada.json; its stringify there is not compared)", flush=True)
    rows = [("parse", f) for f in FILES + MIN_FILES] + [("stringify", f) for f in FILES] + \
        [("encode", "10000"), ("decode", "people-10000.serde")]
    if o.rows:
        rows = [r for r in rows if any(w in f"{r[0]}:{r[1]}" for w in o.rows.split(","))]
    if o.lock:
        while True:
            try:
                o.lock.mkdir()
                break
            except FileExistsError:
                print("waiting for the bench lock", flush=True)
                time.sleep(30)
        (o.lock / "owner").write_text(f"std-json-hash bench/jsonstd pid {os.getpid()} {time.ctime()}\n")
    report = {"load_start": os.getloadavg(), "rows": []}
    try:
        for op, arg in rows:
            best, res = {}, {}
            load = os.getloadavg()[0]
            for r in range(o.rounds):
                for impl in (impls if r % 2 == 0 else impls[::-1]):
                    x, t = run(impl, op, arg, o.reps)
                    res.setdefault(impl, x)
                    if res[impl] != x:
                        raise SystemExit(f"{op} {arg} {impl}: result changed")
                    best[impl] = min(best.get(impl, 1e9), t)
            # serde_json's default number parsing is not correctly rounded: its canada.json
            # text differs (it is the only one left out of the comparison)
            same = {k: v for k, v in res.items() if not (k == "serde" and arg == "canada.json")}
            if len(set(same.values())) != 1:
                raise SystemExit(f"{op} {arg}: results differ {res}")
            row = {"op": op, "arg": arg, "ms": {k: v * 1e3 for k, v in best.items()}, "load": load}
            report["rows"].append(row)
            ms = row["ms"]
            line = f"{op:9} {arg:20}" + "".join(f" {k} {v:8.3f} ms" for k, v in ms.items())
            line += f" | clever/serde {ms['clever'] / ms['serde']:.2f} clever/sonic {ms['clever'] / ms['sonic']:.2f}"
            if "base" in ms:
                line += f" base/clever {ms['base'] / ms['clever']:.2f}"
            print(line + f" load {load:.1f}", flush=True)
    finally:
        if o.lock:
            (o.lock / "owner").unlink()
            o.lock.rmdir()
    report["load_end"] = os.getloadavg()
    (o.out / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
