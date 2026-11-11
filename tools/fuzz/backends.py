"""Run one Clever program on every target and normalise the outcomes.

Targets (all compared with the reference interpreter, which is compared with the model):

  interp  `clever run` per call (exact output, trap reasons included; the fast
          interpreter, SPEC-v3 §6.11)
  ispec   `clever run --interp=check`: the reference interpreter, after the fast one's
          whole result was compared with it. Compared exactly with `interp`.
  c0      `clever c` + clang -O0 + the tools/c_harness.py driver
  c2      the same at -O2
  csan    the same at -O1 with -fsanitize=address,undefined (UB or a memory error in the
          emitted C shows up as `ERROR exit N`, not as a trap)
  wasm    `clever wasm` (the default LLVM route: wasm32 C linked by clang) + Node
          (tools/wasm_run.mjs)
  wasm-direct  `clever wasm --direct` (the reference wasm emitter) + Node, the same harness
  lean    (optional, not in the default set: ~2 s per program) `clever lean --calls` +
          `lake env lean`; the Lean model is emitted from Core, so it is independent of
          Lower / Legalize. Compared exactly with the interpreter, like `interp`.

Optimizer targets (OPT_TARGETS, `fuzz.py --targets opt`): c0, c2, csan, wasm and
wasm-direct above compile with Flow.Optimize on (the default); these add the unoptimized builds and the
optimized Flow itself:

  c0n c2n wasmn wasm-directn  the same as c0 / c2 / wasm / wasm-direct with `--no-opt`
  iopt    `clever run --target c`: the interpreter runs the Flow the C backend prints
          (loops expanded, optimized). Compared exactly with `interp`, trap reasons
          included, so a trap the optimizer drops, adds or reorders shows up by name.
  iwopt   `clever run --target wasm`: the same for the wasm Flow of the direct emitter
          (optimized, legalized to i32/i64, folded again).

V2 targets (V2_TARGETS, `fuzz.py --targets v2`) add `ielide` / `iwelide`: `clever run
--target c|wasm --check-elisions`, every guard the optimizer removed kept as an assumption
that the interpreter checks (SPEC-v2 §1.7); a violated one is an interpreter error, so it
shows up as a mismatch with `interp` naming the removal.

A native outcome is `R <value>` or `TRAP`; the interpreter's `<value>` / `trap: <reason>`
is mapped to that form for comparison.
"""
import json
import os
import signal
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(HERE)
ROOT = os.path.dirname(TOOLS)
sys.path.insert(0, TOOLS)

import c_harness  # noqa: E402
import clvsig  # noqa: E402

RUNTIME = os.path.join(ROOT, "runtime", "clever_rt.c")
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
CC = os.environ.get("CC", "clang")
NODE = os.environ.get("NODE", "node")
LAKE = os.environ.get("LAKE", os.path.join(os.path.expanduser("~"), ".elan", "bin", "lake"))
ALL_TARGETS = ("interp", "ispec", "c0", "c2", "csan", "wasm", "wasm-direct")
OPT_TARGETS = ("interp", "ispec", "iopt", "iwopt", "c0", "c2", "csan", "wasm", "wasm-direct",
               "c0n", "c2n", "wasmn", "wasm-directn")
# wasm targets: name -> extra `clever wasm` flags. A failing compile is reported under
# the stage "clever wasm" + flags.
WASM_TARGETS = {"wasm": [], "wasmn": ["--no-opt"],
                "wasm-direct": ["--direct"], "wasm-directn": ["--direct", "--no-opt"]}
WASM_STAGE = {t: " ".join(["clever wasm"] + f) for t, f in WASM_TARGETS.items()}
C_FLAGS = {"c0": ["-O0"], "c2": ["-O2"],
           "csan": ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                    "-fno-omit-frame-pointer"],
           "c0n": ["-O0"], "c2n": ["-O2"]}
NO_OPT = {"c0n", "c2n", "wasmn", "wasm-directn"}
# `clever run --target T` targets: the interpreter on the optimized Flow of target T.
FLOW_INTERP = {"ispec": ["--interp=check"],
               "iopt": ["--target", "c"], "iwopt": ["--target", "wasm"],
               "ielide": ["--target", "c", "--check-elisions"],
               "iwelide": ["--target", "wasm", "--check-elisions"]}
# `fuzz.py --targets v2` (with `--profile v2`): the optimizer's removals checked as assumptions
V2_TARGETS = ("interp", "ispec", "iopt", "iwopt", "ielide", "iwelide", "c0", "c2", "csan", "wasm",
              "wasm-direct")
NATIVE = ("c0", "c2", "csan", "c0n", "c2n") + tuple(WASM_TARGETS)
EXACT = ("lean", "ispec", "iopt", "iwopt", "ielide", "iwelide")


def sh(cmd, inp=None, timeout=60):
    """Run cmd in its own process group. The C harness forks one child per call, so on a
    timeout the whole group is killed: killing only the harness would leave a child that
    never terminates (a miscompiled loop) running after the campaign."""
    p = subprocess.Popen(cmd, stdin=subprocess.PIPE if inp is not None else None,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, cwd=ROOT,
                         start_new_session=True)
    try:
        so, se = p.communicate(inp, timeout=timeout)
        return p.returncode, so, se
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.communicate()
        return -999, "", f"timeout after {timeout}s: {' '.join(cmd)}"
    finally:
        # a forked call still running after its harness returned (never expected)
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass


def short(s, n=400):
    s = " ".join(s.split())
    return s if len(s) <= n else s[:n] + "..."


def native(want):
    """Interpreter / model text -> the native form `R v` / `TRAP`."""
    if want.startswith("trap:"):
        return "TRAP"
    return "R " + want.split("\n")[0]


class Result:
    def __init__(self):
        self.errors = {}   # stage -> message (compile failures, crashes)
        self.out = {}      # target -> [outcome per call]


def run_all(src_path, calls, targets=ALL_TARGETS, work=None, timeout=60):
    """calls: [(fn, [arg text])]. Returns a Result."""
    res = Result()
    work = work or os.path.dirname(src_path)
    code, so, se = sh([CLEVER, "check", src_path], timeout=timeout)
    if code != 0:
        res.errors["check"] = short(se or so)
        return res
    src = open(src_path).read()
    sigs = clvsig.signatures(src)
    for t in ("interp",) + tuple(FLOW_INTERP):
        if t not in targets:
            continue
        extra = FLOW_INTERP.get(t, [])
        outs = []
        for fn, args in calls:
            code, so, se = sh([CLEVER, "run", src_path, fn] + list(args) + extra,
                              timeout=timeout)
            got = so.rstrip("\n")
            if code not in (0, 3) or (code == 3) != got.startswith("trap:"):
                got = f"ERROR exit {code}: {short(se or so, 200)}"
            outs.append(got)
        res.out[t] = outs
    ctargets = [t for t in targets if t in C_FLAGS]
    cfiles = {}
    for opt in (True, False):
        if not any((t in NO_OPT) != opt for t in ctargets):
            continue
        cfile = os.path.join(work, "p.c" if opt else "p_noopt.c")
        code, so, se = sh([CLEVER, "c", src_path, "-o", cfile] + ([] if opt else ["--no-opt"]),
                          timeout=timeout)
        if code != 0:
            res.errors["clever c" + ("" if opt else " --no-opt")] = short(se or so)
        else:
            cfiles[opt] = cfile
    if cfiles:
        exports = [s for s in sigs.values() if s.kind == "export" and s.scalar]
        hfile = os.path.join(work, "harness.c")
        with open(hfile, "w") as fh:
            fh.write(c_harness.generate(exports, []))
        inp = "".join(f"{fn} {' '.join(a)}\n" for fn, a in calls)
        for t in ctargets:
            cfile = cfiles.get(t not in NO_OPT)
            if cfile is None:
                continue
            exe = os.path.join(work, f"p_{t}")
            # `par for` loops run through the thread runtime (SPEC-v1 §10.4)
            rt = [RUNTIME] if "clv_par_for(" in open(cfile).read() else []
            code, so, se = sh([CC, "-std=c11", "-w"] + C_FLAGS[t] +
                              [hfile, cfile, *rt, "-o", exe], timeout=timeout * 3)
            if code != 0:
                res.errors[f"clang {t}"] = short(se)
                continue
            code, so, se = sh([exe], inp=inp, timeout=timeout * 3)
            lines = so.splitlines()
            res.out[t] = [lines[i] if i < len(lines) else f"ERROR missing ({short(se, 200)})"
                          for i in range(len(calls))]
            if t == "csan" and ("runtime error" in se or "AddressSanitizer" in se):
                res.errors["sanitizer"] = short(se, 600)
    for t, flags in WASM_TARGETS.items():
        if t not in targets:
            continue
        wfile = os.path.join(work, f"p_{t}.wasm")
        code, so, se = sh([CLEVER, "wasm", src_path, *flags, "-o", wfile], timeout=timeout)
        if code != 0:
            res.errors[WASM_STAGE[t]] = short(se or so)
        else:
            spec = {"wasm": wfile, "sigs": {n: s.json() for n, s in sigs.items()},
                    "calls": [[fn, list(a)] for fn, a in calls]}
            sfile = os.path.join(work, f"{t}.json")
            with open(sfile, "w") as fh:
                json.dump(spec, fh)
            code, so, se = sh([NODE, os.path.join(TOOLS, "wasm_run.mjs"), sfile],
                              timeout=timeout * 3)
            if code != 0 and not so:
                res.errors["node " + t] = short(se)
            else:
                lines = so.splitlines()
                res.out[t] = [lines[i] if i < len(lines) else "ERROR missing"
                              for i in range(len(calls))]
    if "lean" in targets:
        run_lean(src_path, calls, work, res, timeout)
    return res


def run_lean(src_path, calls, work, res, timeout):
    lfile = os.path.join(work, "FuzzModel.lean")
    cfile = os.path.join(work, "lean.calls")
    with open(cfile, "w") as fh:
        fh.write("".join(f"{fn} {' '.join(a)}\n" for fn, a in calls))
    code, so, se = sh([CLEVER, "lean", src_path, "-o", lfile, "--calls", cfile], timeout=timeout)
    if code != 0:
        res.errors["clever lean"] = short(se or so)
        return
    code, so, se = subprocess_lean(lfile, timeout * 10)
    prefix = lfile + ":"
    out, diags = [], []
    for line in so.splitlines():
        if line.startswith(prefix):
            diags.append(line[len(prefix):])
        elif diags and line.startswith(" "):
            diags[-1] += " | " + line.strip()
        else:
            out.append(line)
    if code != 0 or diags or se.strip():
        res.errors["lean"] = short(f"exit {code}: " + (" || ".join(diags) or se or so))
        return
    blocks, cur = [], None
    for line in out:
        if line.startswith(">>> "):
            cur = []
            blocks.append(cur)
        elif cur is not None:
            cur.append(line)
    res.out["lean"] = ["\n".join(b) if i < len(blocks) else "ERROR missing"
                       for i, b in enumerate(blocks[:len(calls)])] + \
        ["ERROR missing"] * max(0, len(calls) - len(blocks))


def subprocess_lean(lfile, timeout):
    return sh([LAKE, "env", "lean", lfile], timeout=timeout) if os.path.exists(LAKE) else \
        sh(["lake", "env", "lean", lfile], timeout=timeout)


def compare(calls, expected, res):
    """Mismatches [(kind, call index, want, got)].

    kind: `interp-vs-model` (exact text, trap reasons included) or `<target>-vs-interp`
    (native form). A compile / tool failure is `error:<stage>` with call index None."""
    mm = []
    for stage, msg in res.errors.items():
        mm.append((f"error:{stage}", None, "", msg))
    interp = res.out.get("interp")
    for i, (fn, args) in enumerate(calls):
        if interp is not None and expected is not None and interp[i] != expected[i]:
            mm.append(("interp-vs-model", i, expected[i], interp[i]))
        for t in EXACT:
            outs = res.out.get(t)
            if outs is not None and interp is not None and outs[i] != interp[i]:
                mm.append((f"{t}-vs-interp", i, interp[i], outs[i]))
        ref = interp[i] if interp is not None else (expected[i] if expected else None)
        if ref is None or ref.startswith("ERROR"):
            continue
        want = native(ref)
        for t in NATIVE:
            outs = res.out.get(t)
            if outs is not None and outs[i] != want:
                mm.append((f"{t}-vs-interp", i, want, outs[i]))
    return mm
