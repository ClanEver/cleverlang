#!/usr/bin/env python3
"""Modules of `clever wasm --direct` must validate.

Clever's own Wasm emitter keeps v128 for the vector reductions it selects. `laneMask` is a
U64, and the i32 of `iNxM.bitmask` used as an i64 made an invalid module that the build
reported as fine. This builds the `DIRECT` cases, requires their instructions in the binary,
and validates each module with `wasm-validate` when it is installed, else by compiling it
in Node.

    python3 tests/wasm_direct/check.py
"""
import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
OUT = os.path.join(ROOT, "out", "wasm_direct")
BITMASK = bytes([0xFD, 0x64])   # i8x16.bitmask
SWIZZLE = bytes([0xFD, 0x0E])   # i8x16.swizzle: `tbl16`
DIRECT = [("vec_lanemask_u64", [BITMASK]), ("sec_tbl16", [SWIZZLE])]
NODE = "WebAssembly.Module(require('fs').readFileSync(process.argv[1]))"


def validator():
    if shutil.which("wasm-validate"):
        return ["wasm-validate"]
    if shutil.which("node"):
        return ["node", "-e", "new " + NODE]
    return None


def main():
    os.makedirs(OUT, exist_ok=True)
    bad = 0
    validate = validator()
    for name, need in DIRECT:
        out = os.path.join(OUT, name + ".wasm")
        r = subprocess.run([CLEVER, "wasm", "--direct", os.path.join(ROOT, "tests", "cases", name + ".clvr"),
                            "-o", out], capture_output=True, text=True)
        if r.returncode != 0:
            print(f"clever wasm --direct tests/cases/{name}.clvr failed:\n{r.stderr}")
            bad = 1
            continue
        code = open(out, "rb").read()
        for op in need:
            if op not in code:
                print(f"tests/cases/{name}.clvr --direct: no {op.hex()} instruction in the wasm")
                bad = 1
        if validate:
            v = subprocess.run(validate + [out], capture_output=True, text=True)
            if v.returncode != 0:
                print(f"clever wasm --direct tests/cases/{name}.clvr: invalid module:\n{v.stderr.strip()}")
                bad = 1
    if not bad:
        how = f"validated by {validate[0]}" if validate else "not validated: no wasm-validate, no node"
        print(f"wasm --direct: {len(DIRECT)} module(s) {how}")
    return bad


if __name__ == "__main__":
    sys.exit(main())
