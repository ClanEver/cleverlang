#!/usr/bin/env python3
"""CUDA GPU differential tests, driven by tests/cuda/run.sh.

For every program that contains `par(gpu) for` (tests/cases/gpu_*.clvr and examples that
use it), and for both the optimized and `--no-opt` builds of each:

  clever cuda F -> C with embedded CUDA launch stubs -> cc linked with
  runtime/clever_cuda.c (and runtime/clever_rt.c when needed) + tools/c_harness.py

Every call of the program's .expect file runs on the live CUDA GPU and must match (with the
arguments in host memory, so each launch copies them, and again in CUDA device memory, so
launches are queued and the host waits at the compiler's fences):
  * the expected block of the .expect file (within ~ulp N for FastF32), and
  * `clever run` (the reference interpreter) when `--interp` is given;
an expected `trap: ...` must raise the trap signal (SIGILL on x86_64, SIGTRAP on arm64).

Also checked:
  * CLEVER_CUDA_DISABLE=1 aborts cleanly with a diagnostic message (no silent CPU fallback)
  * A program without `par(gpu) for` produces byte-for-byte identical C to `clever c`
  * `clever cuda --cu` emits valid CUDA C++ (syntax-checked with `nvcc` when available)

Supports two modes:
  1. Direct mode (default): runs `clever cuda` locally and compiles + runs on local CUDA GPU.
  2. Bundle mode:
     --emit-bundle DIR : run `clever cuda` + harness generation locally (no GPU required)
                         and save a self-contained test bundle to DIR
     --run-bundle DIR  : compile & execute a previously emitted bundle on a CUDA machine
                         (no Lean/clever binary required on the GPU host!)
"""
import argparse
import concurrent.futures as cf
import glob
import json
import os
import shutil
import signal
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
sys.path.insert(0, TOOLS)
import c_harness  # noqa: E402
import clvsig  # noqa: E402
from difftest import Ulp, native_expect, parse_expect, sh, short  # noqa: E402

OUT = os.path.join(ROOT, "out", "cuda")
TRAP_SIGNAL = signal.SIGTRAP if os.uname().machine in ("arm64", "aarch64") else signal.SIGILL


def cuda_flags():
    cuda_home = os.environ.get("CUDA_HOME", "/usr/local/cuda")
    inc = [f"-I{cuda_home}/include"] if os.path.isdir(f"{cuda_home}/include") else []
    lib = []
    for d in (f"{cuda_home}/lib64", f"{cuda_home}/lib64/stubs"):
        if os.path.isdir(d):
            lib.append(f"-L{d}")
    if os.path.isdir(f"{cuda_home}/lib64"):
        lib.append(f"-Wl,-rpath,{cuda_home}/lib64")
    return inc, lib + ["-lcuda", "-lnvrtc", "-lm", "-lpthread"]


def programs(filters):
    ps = sorted(glob.glob(os.path.join(ROOT, "tests", "cases", "*.clvr")))
    ps += sorted(glob.glob(os.path.join(ROOT, "examples", "*.clvr")))
    ps = [p for p in ps if "par(gpu)" in open(p).read() and os.path.exists(os.path.splitext(p)[0] + ".expect")]
    if filters:
        ps = [p for p in ps if any(f in os.path.basename(p) for f in filters)]
    return ps


def run_call(timeout, exe, fn, args, env=None):
    try:
        p = subprocess.run([exe, "0", fn, *args], capture_output=True, text=True,
                           timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        return "ERROR timeout", ""
    if p.returncode < 0:
        sig = -p.returncode
        return ("TRAP" if sig == TRAP_SIGNAL else f"ERROR signal {sig}"), p.stderr
    lines = p.stdout.splitlines()
    if p.returncode != 0 or not lines:
        return f"ERROR exit {p.returncode} {short(p.stdout)}", p.stderr
    return lines[0], p.stderr


def serialize_want(want):
    if isinstance(want, Ulp):
        return {"ulp": want.ulp, "val": str(want)}
    return want


def deserialize_want(w):
    if isinstance(w, dict) and "ulp" in w:
        return Ulp(w["val"], w["ulp"])
    return w


def emit_bundle(o, dest):
    """Generate all C + harness + .cu + expected-call metadata locally (no GPU required)."""
    os.makedirs(dest, exist_ok=True)
    manifest = {"programs": [], "plain_ok": True, "errors": []}

    plain = os.path.join(ROOT, "examples", "goldilocks.clvr")
    a = sh([o.clever, "c", plain])
    b = sh([o.clever, "cuda", plain])
    if a[0] != 0 or a != b:
        manifest["plain_ok"] = False
        manifest["errors"].append("examples/goldilocks.clvr: `clever cuda` differs from `clever c`")

    for src in programs(o.filter):
        rel = os.path.relpath(src, ROOT)
        stem = os.path.splitext(os.path.basename(src))[0]
        calls = parse_expect(os.path.splitext(src)[0] + ".expect")
        sigs = clvsig.signatures(clvsig.load_source(src))
        exports = [s for s in sigs.values() if s.kind == "export" and s.native]
        externs = [s for s in sigs.values() if s.kind == "extern"]

        entry = {"rel": rel, "stem": stem, "variants": [], "cu": None, "calls": []}
        # Pre-encode native args & expected outputs (plus float/record decoding info via clvsig)
        for fn, args, want in calls:
            entry["calls"].append({
                "fn": fn,
                "args": args,
                "native_args": sigs[fn].native_args(args),
                "want": serialize_want(native_expect(want)),
                "is_trap": (isinstance(want, str) and want.startswith("trap:")),
            })

        # Pure --cu output
        cufile = os.path.join(dest, f"{stem}.cu")
        code, so, se = sh([o.clever, "cuda", src, "--cu", "-o", cufile])
        if code != 0:
            manifest["errors"].append(f"{rel} [--cu]: {short(se or so)}")
        else:
            entry["cu"] = f"{stem}.cu"

        for tag, flags in (("", []), ("_noopt", ["--no-opt"])):
            name = stem + tag
            cfile = os.path.join(dest, name + ".c")
            hfile = os.path.join(dest, name + "_harness.c")
            code, so, se = sh([o.clever, "cuda", src, *flags, "-o", cfile])
            if code != 0:
                manifest["errors"].append(f"{rel} [{tag or 'opt'}]: {short(se or so)}")
                continue
            open(hfile, "w").write(c_harness.generate(exports, externs, bench=True))
            ctext = open(cfile).read()
            needs_rt = any(k in ctext for k in ("clv_par_for(", "clv_tasks_run("))
            entry["variants"].append({
                "tag": tag,
                "label": "no-opt" if tag else "opt",
                "cfile": name + ".c",
                "hfile": name + "_harness.c",
                "needs_rt": needs_rt,
            })
        manifest["programs"].append(entry)

    # Copy runtime + decoder helper modules needed to run the bundle standalone
    for d in ("runtime", "tools", "tests/models", "tests/cases"):
        pass
    os.makedirs(os.path.join(dest, "runtime"), exist_ok=True)
    for f in ("clever_cuda.h", "clever_cuda.c", "clever_rt.h", "clever_rt.c"):
        shutil.copy2(os.path.join(ROOT, "runtime", f), os.path.join(dest, "runtime", f))
    os.makedirs(os.path.join(dest, "tools"), exist_ok=True)
    for f in ("cuda_test.py", "clvsig.py", "difftest.py", "c_harness.py", "tiers.py", "jobserver.py"):
        shutil.copy2(os.path.join(ROOT, "tools", f), os.path.join(dest, "tools", f))
    os.makedirs(os.path.join(dest, "tests", "models"), exist_ok=True)
    shutil.copy2(os.path.join(ROOT, "tests", "models", "floatmodel.py"),
                 os.path.join(dest, "tests", "models", "floatmodel.py"))
    # Save expanded sources for clvsig.signatures decoding on the remote machine
    os.makedirs(os.path.join(dest, "expanded"), exist_ok=True)
    for entry in manifest["programs"]:
        src = os.path.join(ROOT, entry["rel"])
        open(os.path.join(dest, "expanded", entry["stem"] + ".clvr"), "w").write(
            clvsig.load_source(src))

    open(os.path.join(dest, "manifest.json"), "w").write(json.dumps(manifest, indent=2))
    print(f"Emitted CUDA test bundle to {dest}: {len(manifest['programs'])} programs, "
          f"{len(manifest['errors'])} compile errors")
    for e in manifest["errors"]:
        print("  ERROR:", e)
    return 1 if manifest["errors"] else 0


def run_bundle(o, bundle_dir):
    """Compile and run a pre-generated CUDA test bundle on a machine with a CUDA GPU."""
    manifest = json.load(open(os.path.join(bundle_dir, "manifest.json")))
    inc, libs = cuda_flags()
    build_dir = os.path.join(bundle_dir, "build")
    os.makedirs(build_dir, exist_ok=True)

    rt_c = os.path.join(bundle_dir, "runtime", "clever_cuda.c")
    rt_o = os.path.join(build_dir, "clever_cuda.o")
    code, so, se = sh([o.cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                       *inc, "-c", rt_c, "-o", rt_o])
    if code != 0:
        print(f"FAIL runtime/clever_cuda.c does not compile: {short(se, 2000)}")
        return 1

    par_c = os.path.join(bundle_dir, "runtime", "clever_rt.c")
    par_o = os.path.join(build_dir, "clever_rt.o")
    code, so, se = sh([o.cc, "-std=c11", "-O2", "-c", par_c, "-o", par_o])
    if code != 0:
        print(f"FAIL runtime/clever_rt.c does not compile: {short(se, 2000)}")
        return 1

    probe = os.path.join(build_dir, "probe")
    open(probe + ".c", "w").write(
        '#include "clever_cuda.h"\nint main(void) { return clv_cuda_available() ? 0 : 7; }\n')
    code, so, se = sh([o.cc, "-I", os.path.join(bundle_dir, "runtime"),
                       probe + ".c", rt_o, *libs, "-o", probe])
    if code != 0:
        print(f"FAIL probe does not link: {short(se, 2000)}")
        return 1
    if subprocess.run([probe]).returncode != 0:
        print("skip: no CUDA device on this machine; nothing was run")
        return 0

    failures = list(manifest.get("errors", []))
    total, rows = 0, []
    nvcc = shutil.which("nvcc")

    for entry in manifest["programs"]:
        rel = entry["rel"]
        stem = entry["stem"]
        exp_src = open(os.path.join(bundle_dir, "expanded", stem + ".clvr")).read()
        sigs = clvsig.signatures(exp_src)
        row = [rel]

        # Optional nvcc compile check of --cu output
        cu_status = "skip"
        if entry.get("cu") and nvcc:
            cu_path = os.path.join(bundle_dir, entry["cu"])
            ptx_out = os.path.join(build_dir, stem + ".ptx")
            code, so, se = sh([nvcc, "-ptx", cu_path, "-o", ptx_out])
            if code != 0:
                failures.append(f"{rel} [nvcc --cu]: {short(se or so, 400)}")
                cu_status = "FAIL"
            else:
                cu_status = "ok"

        for v in entry["variants"]:
            cfile = os.path.join(bundle_dir, v["cfile"])
            hfile = os.path.join(bundle_dir, v["hfile"])
            exe = os.path.join(build_dir, stem + v["tag"])
            extra = [par_o] if v["needs_rt"] else []
            code, so, se = sh([o.cc, "-std=c11", "-O2", "-w", cfile, hfile, rt_o, *extra,
                               *libs, "-o", exe])
            if code != 0:
                failures.append(f"{rel} [{v['label']}]: cc: {short(se, 400)}")
                row.append("ERROR")
                if not v["tag"]:
                    row += ["SKIP", "SKIP"]
                continue

            calls = entry["calls"]

            def one(c, exe=exe):
                fn = c["fn"]
                want = deserialize_want(c["want"])
                got, _ = run_call(o.timeout, exe, fn, c["native_args"])
                got = sigs[fn].native_got(got)
                bad = []
                if got != want:
                    bad.append(f"want {short(want, 160)!r}, got {short(got, 160)!r}")
                return fn, c["args"], bad

            good = 0
            with cf.ThreadPoolExecutor(o.jobs) as ex:
                for fn, args, bad in ex.map(one, calls):
                    total += 1
                    if bad:
                        failures.append(f"{rel} [{v['label']}] {fn} {' '.join(args)}: {'; '.join(bad)}")
                    else:
                        good += 1
            row.append(f"{'ok' if good == len(calls) else 'FAIL'} {good}/{len(calls)}")

            if not v["tag"]:
                dev = exe + "_device"
                code, so, se = sh([o.cc, "-std=c11", "-O2", "-w", "-DCLVH_ALLOC=clv_cuda_device_alloc",
                                   cfile, hfile, rt_o, *extra, *libs, "-o", dev])
                if code != 0:
                    failures.append(f"{rel} [device]: cc: {short(se, 400)}")
                    row.append("ERROR")
                else:
                    good = 0
                    with cf.ThreadPoolExecutor(o.jobs) as ex:
                        for fn, args, bad in ex.map(lambda c: one(c, dev), calls):
                            total += 1
                            if bad:
                                failures.append(f"{rel} [device] {fn} {' '.join(args)}: {'; '.join(bad)}")
                            else:
                                good += 1
                    row.append(f"{'ok' if good == len(calls) else 'FAIL'} {good}/{len(calls)}")

            if not v["tag"] and calls:
                env = dict(os.environ, CLEVER_CUDA_DISABLE="1")
                seen = False
                for c in calls:
                    fn = c["fn"]
                    want = deserialize_want(c["want"])
                    got, se = run_call(o.timeout, exe, fn, c["native_args"], env)
                    got = sigs[fn].native_got(got)
                    if got == f"ERROR signal {int(signal.SIGABRT)}" and "no CUDA device" in se:
                        seen = True
                        break
                    if not c["is_trap"] and got == want:
                        continue
                    failures.append(f"{rel} [no device] {fn}: got {short(got)!r} {short(se)!r}")
                    break
                row.append("ok" if seen else "FAIL")
        row.append(cu_status)
        rows.append(row)

    print_rows(rows, "--cu nvcc")
    for f in failures if o.verbose else failures[:20]:
        print("  FAIL " + f)
    if len(failures) > 20 and not o.verbose:
        print(f"  ... {len(failures) - 20} more (-v)")
    print(f"{total} GPU calls, {len(failures)} failures")
    return 1 if failures else 0


def print_rows(rows, cu):
    w = max([len(r[0]) for r in rows] + [10])
    print(f"{'program':<{w}}  {'gpu (opt)':<12} {'device bufs':<12} {'no device':<10} "
          f"{'--no-opt':<12} {cu:<10}")
    for r in rows:
        c = r[1:] + [""] * 5
        print(f"{r[0]:<{w}}  {c[0]:<12} {c[1]:<12} {c[2]:<10} {c[3]:<12} {c[4]:<10}")


def build_local(o, src, tag, flags, rt_o, par_o, libs):
    name = os.path.splitext(os.path.basename(src))[0] + tag
    cfile = os.path.join(OUT, name + ".c")
    code, so, se = sh([o.clever, "cuda", src, *flags, "-o", cfile])
    if code != 0:
        return None, f"clever cuda: {short(se or so)}"
    sigs = clvsig.signatures(clvsig.load_source(src))
    exports = [s for s in sigs.values() if s.kind == "export" and s.native]
    externs = [s for s in sigs.values() if s.kind == "extern"]
    hfile = os.path.join(OUT, name + "_harness.c")
    open(hfile, "w").write(c_harness.generate(exports, externs, bench=True))
    exe = os.path.join(OUT, name)
    ctext = open(cfile).read()
    extra = [par_o] if any(k in ctext for k in ("clv_par_for(", "clv_tasks_run(")) else []
    code, so, se = sh([o.cc, "-std=c11", "-O2", "-w", cfile, hfile, rt_o, *extra, *libs, "-o", exe])
    if code != 0:
        return None, f"cc: {short(se)}"
    if not tag:
        code, so, se = sh([o.cc, "-std=c11", "-O2", "-w", "-DCLVH_ALLOC=clv_cuda_device_alloc",
                           cfile, hfile, rt_o, *extra, *libs, "-o", exe + "_device"])
        if code != 0:
            return None, f"cc (device): {short(se)}"
    return exe, None


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("filter", nargs="*")
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default=os.environ.get("CC", "cc"))
    ap.add_argument("--interp", action="store_true", help="also compare with `clever run` directly")
    ap.add_argument("--emit-bundle", metavar="DIR", help="generate standalone test bundle without running GPU")
    ap.add_argument("--run-bundle", metavar="DIR", help="compile and run a pre-generated test bundle on CUDA")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("-v", "--verbose", action="store_true")
    o = ap.parse_args(argv)

    if o.emit_bundle:
        return emit_bundle(o, o.emit_bundle)
    if o.run_bundle:
        return run_bundle(o, o.run_bundle)

    os.makedirs(OUT, exist_ok=True)
    inc, libs = cuda_flags()

    rt_o = os.path.join(OUT, "clever_cuda.o")
    code, so, se = sh([o.cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", *inc, "-c",
                       os.path.join(ROOT, "runtime", "clever_cuda.c"), "-o", rt_o])
    if code != 0:
        print(f"skip: cannot compile runtime/clever_cuda.c (no CUDA headers?): {short(se, 300)}")
        return 0
    par_o = os.path.join(OUT, "clever_rt.o")
    sh([o.cc, "-std=c11", "-O2", "-c", os.path.join(ROOT, "runtime", "clever_rt.c"), "-o", par_o])

    probe = os.path.join(OUT, "probe")
    open(probe + ".c", "w").write('#include "clever_cuda.h"\nint main(void) { return clv_cuda_available() ? 0 : 7; }\n')
    code, so, se = sh([o.cc, "-I", os.path.join(ROOT, "runtime"), probe + ".c", rt_o, *libs, "-o", probe])
    if code != 0 or subprocess.run([probe]).returncode != 0:
        print("skip: no CUDA device on this machine; nothing was run")
        return 0

    failures, total, rows = [], 0, []
    nvcc = shutil.which("nvcc")
    for src in programs(o.filter):
        calls = parse_expect(os.path.splitext(src)[0] + ".expect")
        sigs = clvsig.signatures(clvsig.load_source(src))
        row = [os.path.relpath(src, ROOT)]

        for tag, flags in (("", []), ("_noopt", ["--no-opt"])):
            exe, err = build_local(o, src, tag, flags, rt_o, par_o, libs)
            label = "no-opt" if tag else "opt"
            if err:
                failures.append(f"{row[0]} [{label}]: {err}")
                row.append("ERROR")
                if not tag:
                    row += ["SKIP", "SKIP"]
                continue

            def one(c, exe=exe):
                fn, args, want = c
                got, _ = run_call(o.timeout, exe, fn, sigs[fn].native_args(args))
                got = sigs[fn].native_got(got)
                bad = []
                if got != native_expect(want):
                    bad.append(f"want {short(native_expect(want), 160)!r}, got {short(got, 160)!r}")
                if o.interp:
                    code, so, se = sh([o.clever, "run", src, fn] + args, timeout=o.timeout)
                    ref = native_expect(so.rstrip("\n")) if code in (0, 3) else f"<clever run exit {code}>"
                    if isinstance(want, Ulp):
                        ref = Ulp(ref, want.ulp)
                    if got != ref:
                        bad.append(f"interpreter {short(ref, 160)!r}, GPU {short(got, 160)!r}")
                return fn, args, bad

            for lab, x in ([(label, exe)] + ([("device", exe + "_device")] if not tag else [])):
                good = 0
                with cf.ThreadPoolExecutor(o.jobs) as ex:
                    for fn, args, bad in ex.map(lambda c: one(c, x), calls):
                        total += 1
                        if bad:
                            failures.append(f"{row[0]} [{lab}] {fn} {' '.join(args)}: {'; '.join(bad)}")
                        else:
                            good += 1
                row.append(f"{'ok' if good == len(calls) else 'FAIL'} {good}/{len(calls)}")

            if not tag and calls:
                env = dict(os.environ, CLEVER_CUDA_DISABLE="1")
                seen = False
                for fn, args, want in calls:
                    got, se = run_call(o.timeout, exe, fn, sigs[fn].native_args(args), env)
                    got = sigs[fn].native_got(got)
                    if got == f"ERROR signal {int(signal.SIGABRT)}" and "no CUDA device" in se:
                        seen = True
                        break
                    if not (isinstance(want, str) and want.startswith("trap:")) and got == native_expect(want):
                        continue
                    failures.append(f"{row[0]} [no device] {fn}: got {short(got)!r} {short(se)!r}")
                    break
                row.append("ok" if seen else "FAIL")

        cu_status = "skip"
        cufile = os.path.join(OUT, os.path.splitext(os.path.basename(src))[0] + ".cu")
        code, so, se = sh([o.clever, "cuda", src, "--cu", "-o", cufile])
        if code != 0:
            failures.append(f"{row[0]} [--cu]: {short(se or so)}")
            cu_status = "FAIL"
        elif nvcc:
            code, so, se = sh([nvcc, "-ptx", cufile, "-o", cufile + ".ptx"])
            if code != 0:
                failures.append(f"{row[0]} [nvcc --cu]: {short(se or so)}")
                cu_status = "FAIL"
            else:
                cu_status = "ok"
        else:
            cu_status = "emit"
        row.append(cu_status)
        rows.append(row)

    plain = os.path.join(ROOT, "examples", "goldilocks.clvr")
    a = sh([o.clever, "c", plain])
    b = sh([o.clever, "cuda", plain])
    if a[0] != 0 or a != b:
        failures.append("examples/goldilocks.clvr: `clever cuda` differs from `clever c`")

    print_rows(rows, "--cu")
    for f in failures if o.verbose else failures[:20]:
        print("  FAIL " + f)
    if len(failures) > 20 and not o.verbose:
        print(f"  ... {len(failures) - 20} more (-v)")
    print(f"{total} GPU calls, {len(failures)} failures"
          + (" (each compared with the interpreter as well)" if o.interp else ""))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
