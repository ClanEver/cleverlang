#!/usr/bin/env python3
"""Consistency of the Poseidon2 constants (what tools/gen_poseidon2_consts.py used to
generate; since SPEC-v3 §7.3 the round constants are computed at compile time by
examples/poseidon2_rc.clvr):

* the round constants `clever const` reports for examples/poseidon2.clvr and
  examples/poseidon2_lazy.clvr are the ones Plonky3 (p3-goldilocks 0.8.0) publishes
  (tests/vectors/poseidon2_constants.json), and so is the DIAG table;
* the table of Clever/Tests/LazyFieldConstants.lean (whose `decide` proof checks `b < P`
  for every round constant) lists the same values;
* the FIELD section of examples/poseidon2.clvr is the one of examples/goldilocks.clvr.

  python3 tools/check_poseidon2_consts.py [CLEVER]     # exit 1 on any difference
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def section(text, name):
    m = re.search(r"// BEGIN %s\n(.*?)// END %s\n" % (name, name), text, re.S)
    if not m:
        raise SystemExit(f"missing BEGIN/END {name} markers")
    return m.group(1)


def main(clever):
    ref = json.load(open(os.path.join(ROOT, "tests", "vectors", "poseidon2_constants.json")))
    want = {"INITIAL_RC": ref["INITIAL_EXTERNAL_CONSTANTS"],
            "INTERNAL_RC": ref["INTERNAL_CONSTANTS"],
            "TERMINAL_RC": ref["TERMINAL_EXTERNAL_CONSTANTS"],
            "DIAG": ref["MATRIX_DIAG"]}
    bad = []
    for prog in ("examples/poseidon2.clvr", "examples/poseidon2_lazy.clvr"):
        for name, vals in want.items():
            out = subprocess.run([clever, "const", prog, name], cwd=ROOT, capture_output=True,
                                 text=True)
            got = [int(x) for x in re.findall(r"\d+", out.stdout)]
            if out.returncode != 0 or got != vals:
                bad.append(f"{prog}: {name} is not the published table ({out.stderr.strip()})")
    lean = open(os.path.join(ROOT, "Clever", "Tests", "LazyFieldConstants.lean")).read()
    table = lean[lean.index("def roundConstants"):lean.index("theorem")]
    if [int(x, 16) for x in re.findall(r"0x([0-9A-Fa-f]+)", table)] != \
            want["INITIAL_RC"] + want["INTERNAL_RC"] + want["TERMINAL_RC"]:
        bad.append("Clever/Tests/LazyFieldConstants.lean: roundConstants is not the published table")
    gold = section(open(os.path.join(ROOT, "examples", "goldilocks.clvr")).read(), "FIELD")
    p2 = section(open(os.path.join(ROOT, "examples", "poseidon2.clvr")).read(), "FIELD")
    if p2.split("\n", 1)[1] != gold:
        bad.append("examples/poseidon2.clvr: the FIELD section differs from examples/goldilocks.clvr")
    for b in bad:
        print(b)
    print("poseidon2 constants: " + ("MISMATCH" if bad else "ok"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, ".lake/build/bin/clever")))
