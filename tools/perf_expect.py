#!/usr/bin/env python3
"""Pinned performance expectations (SPEC-v2 §7.5): tests/perf/expect/*.toml.

  python3 tools/perf_expect.py [--kinds static,count,...] [--timed] [--opt-off P1,P2]
                               [--list] [FILES or NAMES...]

Each file holds `[[expect]]` entries:

  name      = "vesta msm 2048 c=9 check executions"
  kind      = "count"               # static | count | instructions | time-ratio
  build     = "clever c --count-checks lib/crypto/vesta.clv"   # always a `clever c` line
  driver    = "tests/perf/drivers/vesta_msm.c"   # count, instructions, time-ratio
  setup     = "python3 bench/crypto/pasta/msm_census.py --data-only --n 2048"
              # optional: its last line of output replaces {setup} in args and stdout
  args      = ["{setup}", "2048", "9"]
  stdout    = "{setup}.expect"      # optional: the driver's output must equal this file
  metric    = "executions"          # see below; each kind has a default
  fn        = "msmWindow"           # optional: only this Clever function
  value     = 1149577
  tolerance = 0
  better    = "lower"               # lower (default) | higher | exact

Kinds and metrics:
  static        trap-sites (default; `__builtin_trap()` sites in the C, of `fn` and its
                `fn$impl` body if given),
                asm:CLASS (an instruction class of `clever asm`, e.g. asm:mulhi, asm:total;
                needs `fn`), bytes (code size of `fn`); runs everywhere; asm entries are
                skipped on another architecture than `arch` (default arm64).
  count         executions (default; guard executions of a counting build, of the sites of
                `fn` and `fn$impl` if given) or entries (function entries of `fn` and
                `fn$impl`); exact; runs everywhere.
  instructions  user-space instructions of the clv_prof_begin/end region from hardware
                counters (runtime/clever_prof.c); tolerance relative, default 0.01;
                skipped with the reason where there are no counters (the OrbStack VM).
  time-ratio    median of paired ratios Clever / baseline over `samples` (default 7)
                alternating runs of region wall time; the baseline is `baseline_driver` with
                `baseline_args` (default `args`) built against `baseline_build` (default
                `build`) and `baseline_cc_flags`, or `baseline_cmd` (an argv list; then both
                sides are timed as whole processes); tolerance relative, at least 0.05;
                only with --timed, never in tests/run.sh; prints the load average.

`tolerance` is absolute for static and count, relative for instructions and time-ratio. A
value worse than `value` by more than the tolerance fails (exit 1) and names the entry; one
better by more than the tolerance passes and prints `improved: re-pin <name>`. `better =
"exact"` fails on any difference beyond the tolerance.

Without --kinds, every kind but time-ratio runs (time-ratio needs --timed). Meant for
`--kinds static,count` in tests/run.sh; not there yet (SPEC-v2 §11, `tools`). `--opt-off P`
adds `--opt-off P` to every build: tests/tools/profile.sh plants a regression with it.
"""
import glob
import json
import os
import platform
import re
import shlex
import statistics
import subprocess
import sys
import tomllib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import measure  # noqa: E402

ROOT = measure.ROOT
OUT = os.path.join(ROOT, "out", "perf-expect")
KINDS = ("static", "count", "instructions", "time-ratio")
DEFAULT_METRIC = {"static": "trap-sites", "count": "executions", "instructions": "instructions",
                  "time-ratio": "ratio"}


class Skip(Exception):
    pass


def parse_build(build, opt_off):
    """`clever c [flags] SRC` -> (src, flags)."""
    w = shlex.split(build)
    if w[:2] != ["clever", "c"]:
        raise measure.Fail(f"build must be a `clever c ...` line: {build!r}")
    rest = w[2:]
    srcs = [x for x in rest if x.endswith(".clv")]
    if len(srcs) != 1:
        raise measure.Fail(f"build names no single .clv source: {build!r}")
    flags = [x for x in rest if x != srcs[0]]
    if opt_off:
        flags += ["--opt-off", opt_off]
    return os.path.join(ROOT, srcs[0]), flags


class Builder:
    """Builds, cached by their inputs within one run of this tool."""

    def __init__(self, opt_off):
        self.opt_off = opt_off
        self.cache = {}
        self.setups = {}
        os.makedirs(OUT, exist_ok=True)

    def key(self, *parts):
        return re.sub(r"[^\w.-]+", "_", "-".join(map(str, parts)))[-120:]

    def c(self, build):
        if build in self.cache:
            return self.cache[build]
        src, flags = parse_build(build, self.opt_off)
        out = os.path.join(OUT, self.key("c", len(self.cache), os.path.basename(src)) + ".c")
        measure.clever_c(src, out, flags)
        self.cache[build] = out
        return out

    def exe(self, build, driver, cc_flags):
        k = ("exe", build, driver, tuple(cc_flags))
        if k in self.cache:
            return self.cache[k]
        cfile = self.c(build)
        exe = os.path.join(OUT, self.key("exe", len(self.cache), os.path.basename(driver)))
        measure.link([cfile, os.path.join(ROOT, driver)], exe, cc_flags)
        self.cache[k] = exe
        return exe

    def setup(self, cmd):
        if not cmd:
            return None
        if cmd not in self.setups:
            r = subprocess.run(cmd, shell=True, cwd=ROOT, capture_output=True, text=True)
            if r.returncode != 0:
                raise measure.Fail(f"setup failed: {cmd}\n{r.stderr.strip()}")
            lines = r.stdout.strip().splitlines()
            self.setups[cmd] = lines[-1].strip() if lines else ""
        return self.setups[cmd]


def subst(x, setup):
    return x.replace("{setup}", setup) if setup is not None else x


def run_driver(b, e, build, driver, args, cc_flags, env=None, report=None):
    exe = b.exe(build, driver, cc_flags)
    setup = b.setup(e.get("setup"))
    args = [subst(a, setup) for a in args]
    r = measure.run_rusage(exe, args, env=env, report=report, cwd=OUT)
    if r["exit"] != 0:
        raise measure.Fail(f"driver exit {r['exit']}: {r['stderr'].strip()}")
    if e.get("stdout"):
        want = open(os.path.join(ROOT, subst(e["stdout"], setup))).read().strip()
        if r["stdout"].strip() != want:
            raise measure.Fail(f"wrong driver output:\n got  {r['stdout'].strip()}\n want {want}")
    return r


# ---------------------------------------------------------------- the kinds

TRAP = re.compile(r"^\s*__builtin_trap\(\); /\* .* \*/$")
FUNC = re.compile(r"^(?:static )?(?:inline )?[\w ]+?\b(\w+)\((.*)\) \{$")


def trap_sites(ctext, fn=None):
    n, cur = 0, None
    for line in ctext.split("\n"):
        m = FUNC.match(line)
        if m and not line.startswith(" "):
            cur = m.group(1)
        if TRAP.match(line) and (fn is None or measure.clever_name(cur or "") in (fn, fn + "_impl")):
            n += 1
    return n


def eval_static(b, e):
    metric = e.get("metric", "trap-sites")
    build = e["build"]
    fn = e.get("fn")
    if metric == "trap-sites":
        return trap_sites(open(b.c(build)).read(), fn)
    arch = e.get("arch", "arm64")
    if platform.machine() not in (arch, "aarch64" if arch == "arm64" else arch):
        raise Skip(f"needs {arch}, this is {platform.machine()}")
    if not fn:
        raise measure.Fail(f"metric {metric} needs fn")
    src, flags = parse_build(build, b.opt_off)
    k = ("asm", build, fn, tuple(e.get("cc_flags", ["-O3"])))
    if k not in b.cache:
        b.cache[k] = measure.asm_of(src, fn, e.get("cc_flags", ["-O3"]), flags,
                                    os.path.join(OUT))[1]
    insts = b.cache[k]
    if metric == "bytes":
        return measure.size_of(insts)
    if metric.startswith("asm:"):
        cls = metric[4:]
        h = measure.histogram(insts)
        if cls not in h:
            raise measure.Fail(f"unknown class {cls} (classes: {', '.join(h)})")
        return h[cls]
    raise measure.Fail(f"unknown static metric {metric}")


def eval_count(b, e):
    if "--count-checks" not in shlex.split(e["build"]):
        raise measure.Fail("a count entry needs a `clever c --count-checks` build")
    counts = os.path.join(OUT, "clever-counts.json")
    if os.path.exists(counts):
        os.remove(counts)
    run_driver(b, e, e["build"], e["driver"], e.get("args", []), e.get("cc_flags", ["-O2"]),
               env=dict(os.environ, CLEVER_COUNTS=counts))
    d = json.load(open(counts))
    metric = e.get("metric", "executions")
    fn = e.get("fn")
    if metric == "executions":
        return sum(s["count"] for s in d["sites"]
                   if fn is None or s["func"] in (fn, fn + "$impl"))
    if metric == "entries":
        if not fn:
            raise measure.Fail("metric entries needs fn")
        return sum(f["entries"] for f in d["functions"] if f["name"] in (fn, fn + "$impl"))
    raise measure.Fail(f"unknown count metric {metric}")


def eval_instructions(b, e):
    rep = os.path.join(OUT, "prof.json")
    run_driver(b, e, e["build"], e["driver"], e.get("args", []), e.get("cc_flags", ["-O3"]),
               report=rep)
    c = json.load(open(rep))["counters"]["instructions"]
    if "value" not in c:
        raise Skip(f"no instruction counter: {c.get('error')}")
    return c["value"]


def eval_time_ratio(b, e):
    n = int(e.get("samples", 7))
    rep = os.path.join(OUT, "prof.json")
    cc_flags = e.get("cc_flags", ["-O3"])
    base_cmd = e.get("baseline_cmd")

    def clever_side():
        r = run_driver(b, e, e["build"], e["driver"], e.get("args", []), cc_flags, report=rep)
        return r["wall_s"] if base_cmd else json.load(open(rep))["wall_ns"] / 1e9

    def base_side():
        if base_cmd:
            setup = b.setup(e.get("setup"))
            r = measure.run_rusage(subst(base_cmd[0], setup),
                                   [subst(a, setup) for a in base_cmd[1:]], cwd=ROOT)
            if r["exit"] != 0:
                raise measure.Fail(f"baseline exit {r['exit']}: {r['stderr'].strip()}")
            return r["wall_s"]
        run_driver(b, e, e.get("baseline_build", e["build"]),
                   e.get("baseline_driver", e["driver"]),
                   e.get("baseline_args", e.get("args", [])),
                   e.get("baseline_cc_flags", cc_flags), report=rep)
        return json.load(open(rep))["wall_ns"] / 1e9

    ratios = []
    for i in range(n):
        if i % 2 == 0:
            c, bs = clever_side(), base_side()
        else:
            bs, c = base_side(), clever_side()
        ratios.append(c / bs)
    return statistics.median(ratios)


EVAL = {"static": eval_static, "count": eval_count, "instructions": eval_instructions,
        "time-ratio": eval_time_ratio}


def judge(e, got):
    kind = e["kind"]
    want = e["value"]
    rel = kind in ("instructions", "time-ratio")
    tol = e.get("tolerance", 0.01 if kind == "instructions" else 0.05 if kind == "time-ratio" else 0)
    if kind == "time-ratio" and tol < 0.05:
        raise measure.Fail("a time-ratio tolerance must be at least 0.05 (§7.5)")
    slack = want * tol if rel else tol
    better = e.get("better", "lower")
    worse = got - want if better in ("lower", "exact") else want - got
    if better == "exact":
        worse = abs(got - want)
    if worse > slack:
        return "FAIL"
    if better != "exact" and -worse > slack:
        return "improved"
    return "ok"


def fmt(v):
    return f"{v:.3f}" if isinstance(v, float) else f"{v:,}"


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(prog="perf_expect.py")
    ap.add_argument("--kinds", default="")
    ap.add_argument("--timed", action="store_true")
    ap.add_argument("--opt-off", default="")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("only", nargs="*")
    a = ap.parse_args(argv)
    kinds = a.kinds.split(",") if a.kinds else ["static", "count", "instructions"]
    if a.timed and "time-ratio" not in kinds:
        kinds.append("time-ratio")
    for k in kinds:
        if k not in KINDS:
            print(f"unknown kind {k}", file=sys.stderr)
            return 2
    files = sorted(glob.glob(os.path.join(ROOT, "tests", "perf", "expect", "*.toml")))
    names = [x for x in a.only if not x.endswith(".toml")]
    paths = [x for x in a.only if x.endswith(".toml")]
    if paths:
        files = [os.path.abspath(p) for p in paths]
    if "time-ratio" in kinds:
        print(f"machine: {measure.str_label(measure.machine())}")
    b = Builder(a.opt_off)
    fails = 0
    for path in files:
        entries = tomllib.load(open(path, "rb")).get("expect", [])
        for e in entries:
            if names and not any(n in e["name"] for n in names):
                continue
            if e["kind"] not in KINDS:
                print(f"FAIL {e['name']}: unknown kind {e['kind']}")
                fails += 1
                continue
            if e["kind"] not in kinds:
                continue
            tag = f"{os.path.basename(path)[:-5]}: {e['name']}"
            if a.list:
                print(f"{e['kind']:<12} {tag}")
                continue
            try:
                got = EVAL[e["kind"]](b, e)
            except Skip as s:
                print(f"skip {tag}: {s}")
                continue
            except (measure.Fail, KeyError, OSError, json.JSONDecodeError) as x:
                print(f"FAIL {tag}: {type(x).__name__ if isinstance(x, KeyError) else ''}{x}")
                fails += 1
                continue
            v = judge(e, got)
            load = ""
            if e["kind"] == "time-ratio":
                load = f" (load average {' '.join(f'{x:.2f}' for x in os.getloadavg())})"
            if v == "FAIL":
                fails += 1
                print(f"FAIL {tag}: {fmt(got)}, pinned {fmt(e['value'])} "
                      f"(tolerance {e.get('tolerance', 'default')}, better {e.get('better', 'lower')}){load}")
            elif v == "improved":
                print(f"ok   {tag}: {fmt(got)}, pinned {fmt(e['value'])}; improved: re-pin {e['name']}{load}")
            else:
                print(f"ok   {tag}: {fmt(got)}{load}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
