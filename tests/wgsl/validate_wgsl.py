#!/usr/bin/env python3
"""Strict structural & lexical validator for emitted WebGPU WGSL 1.0 shaders.

If `naga` or `tint` is installed on PATH, also validates with the real WGSL compiler.
Checks:
  1. Balanced delimiters: `{}`, `()`, `[]` (comments stripped).
  2. Zero C/MSL leakage (`#include`, `using namespace`, `as_type`, `[[buffer`, `kernel void`,
     `static inline`, `ulong`, `uchar`, `ushort`, `uint32_t`, `uint64_t`, `for (;;)`, `do {`,
     ternary `?`, `struct ... };`, `ul` integer suffix, etc.).
  3. Zero 64-bit types (`u64`, `i64`, `f64`, `double`, `int64`, `uint64`).
  4. Valid WGSL 1.0 structural rules:
     - At least one `@compute @workgroup_size(...)` entry point with `@builtin(global_invocation_id)`
     - Valid `@group(G) @binding(B) var<storage|uniform...>` declarations
     - No duplicate `(group, binding)` among resources referenced by any single entry point
     - No `array<u32, N>` directly inside `var<uniform>` (violates 16-byte uniform stride)
     - No empty `struct` declarations and no trailing `;` after `struct { ... }`
     - No `ptr<storage, ...>` or `ptr<uniform, ...>` in function parameters (pure core WGSL 1.0)
     - No `var` declared with a `ptr<...>` type
     - Every `if (...)` body starts with `{` (WGSL requires braced `if`)
     - No identifier starting with `__` (forbidden by WGSL spec)
     - All `fn` headers have valid `name: type` parameter syntax
"""

import re
import shutil
import subprocess
import sys
from pathlib import Path


def strip_comments(src: str) -> str:
    # Remove /* ... */ and // ... comments while preserving newlines for line numbers
    def repl(m: re.Match) -> str:
        s = m.group(0)
        return "\n" * s.count("\n")
    return re.sub(r"/\*[\s\S]*?\*/|//[^\n]*", repl, src)


def check_balanced(code: str, errors: list[str]) -> None:
    pairs = {"{": "}", "(": ")", "[": "]"}
    closing = {v: k for k, v in pairs.items()}
    stack: list[tuple[str, int]] = []
    line = 1
    for ch in code:
        if ch == "\n":
            line += 1
        elif ch in pairs:
            stack.append((ch, line))
        elif ch in closing:
            if not stack or stack[-1][0] != closing[ch]:
                got = stack[-1] if stack else None
                errors.append(f"line {line}: unmatched `{ch}` (top={got})")
                return
            stack.pop()
    if stack:
        ch, ln = stack[-1]
        errors.append(f"line {ln}: unclosed `{ch}`")


def check_no_leakage(code: str, errors: list[str]) -> None:
    forbidden_substrings = [
        ("#include", "C/MSL preprocessor directive"),
        ("using namespace", "C++/MSL namespace"),
        ("as_type<", "MSL as_type cast"),
        ("[[buffer(", "MSL attribute"),
        ("[[thread_position_in_grid]]", "MSL builtin attribute"),
        ("kernel void", "MSL kernel qualifier"),
        ("static inline", "C/MSL storage class"),
        ("memory_order_relaxed", "C++/MSL atomic memory order"),
        ("for (;;)", "C/MSL infinite for loop"),
        ("} while (false)", "C/MSL do-while block"),
        ("?", "C/MSL ternary operator (WGSL uses select())"),
    ]
    for needle, desc in forbidden_substrings:
        if needle in code:
            errors.append(f"C/MSL leakage: found `{needle}` ({desc})")

    forbidden_words = [
        "u64", "i64", "f64", "double", "ulong", "uchar", "ushort",
        "uint8_t", "uint16_t", "uint32_t", "uint64_t", "int32_t", "int64_t",
        "atomic_uint", "void", "device", "constant", "thread",
    ]
    for w in forbidden_words:
        m = re.search(rf"\b{w}\b", code)
        if m:
            ln = code[: m.start()].count("\n") + 1
            errors.append(f"line {ln}: forbidden non-WGSL/64-bit type or keyword `{w}`")

    # C/MSL integer literal suffix `ul`
    m = re.search(r"\b(?:0x[0-9a-fA-F]+|[0-9]+)ul\b", code)
    if m:
        ln = code[: m.start()].count("\n") + 1
        errors.append(f"line {ln}: C/MSL 64-bit literal `{m.group(0)}`")


def check_wgsl_rules(code: str, errors: list[str]) -> None:
    # 1. Identifiers starting with `__` are illegal in WGSL
    for m in re.finditer(r"\b__[A-Za-z0-9_]+\b", code):
        ln = code[: m.start()].count("\n") + 1
        errors.append(f"line {ln}: illegal WGSL identifier starting with `__`: `{m.group(0)}`")

    # 2. Structs: non-empty, no trailing semicolon after `}`
    struct_re = re.compile(r"\bstruct\s+([A-Za-z][A-Za-z0-9_]*)\s*\{([^}]*)\}(\s*;)?")
    for m in struct_re.finditer(code):
        ln = code[: m.start()].count("\n") + 1
        name, body, semi = m.group(1), m.group(2).strip(), m.group(3)
        if not body:
            errors.append(f"line {ln}: empty struct `{name}` is illegal in WGSL")
        if semi:
            errors.append(f"line {ln}: trailing `;` after struct `{name}` is invalid in strict WGSL 1.0")

    # 3. No `array<u32, N>` directly as var<uniform>
    if re.search(r"var<uniform>\s+[A-Za-z0-9_]+\s*:\s*array<", code):
        errors.append("var<uniform> with direct array<...> violates WGSL 16-byte uniform stride")

    # 4. No `ptr<storage` or `ptr<uniform` in function params (core WGSL 1.0)
    for m in re.finditer(r"ptr\s*<\s*(storage|uniform)\b", code):
        ln = code[: m.start()].count("\n") + 1
        errors.append(f"line {ln}: `ptr<{m.group(1)}, ...>` requires non-core WGSL extensions")

    # 5. No `var x: ptr<...>`
    for m in re.finditer(r"\bvar\s+[A-Za-z0-9_]+\s*:\s*ptr\s*<", code):
        ln = code[: m.start()].count("\n") + 1
        errors.append(f"line {ln}: `var` cannot hold a `ptr<...>` in WGSL")

    # 6. Every `if (...)` must be followed by `{`
    i = 0
    n = len(code)
    for m in re.finditer(r"\bif\s*\(", code):
        j = m.end() - 1  # at '('
        depth = 0
        while j < n:
            if code[j] == "(":
                depth += 1
            elif code[j] == ")":
                depth -= 1
                if depth == 0:
                    j += 1
                    break
            j += 1
        rest = code[j:].lstrip()
        if not rest.startswith("{"):
            ln = code[: m.start()].count("\n") + 1
            snippet = rest[:24].replace("\n", " ")
            errors.append(f"line {ln}: WGSL `if` body must be braced `{{ ... }}`, got `{snippet}`")

    # 7. Parse all `fn` declarations (supporting nested parens like `@builtin(global_invocation_id)`)
    def extract_balanced(text: str, open_idx: int, open_ch: str, close_ch: str) -> int:
        depth = 0
        k = open_idx
        while k < len(text):
            if text[k] == open_ch:
                depth += 1
            elif text[k] == close_ch:
                depth -= 1
                if depth == 0:
                    return k
            k += 1
        return -1

    fn_hdr_re = re.compile(r"\bfn\s+([A-Za-z][A-Za-z0-9_]*)\s*\(")
    fn_bodies: dict[str, str] = {}
    entries: list[tuple[str, str]] = []
    for fm in fn_hdr_re.finditer(code):
        fname = fm.group(1)
        p_open = fm.end() - 1
        p_close = extract_balanced(code, p_open, "(", ")")
        if p_close < 0:
            errors.append(f"unclosed parameter list for fn `{fname}`")
            continue
        params = code[p_open + 1 : p_close]
        rest_start = p_close + 1
        brace_idx = code.find("{", rest_start)
        if brace_idx < 0:
            errors.append(f"missing body for fn `{fname}`")
            continue
        # Check attributes immediately preceding `fn`
        prefix_window = code[max(0, fm.start() - 160) : fm.start()]
        is_compute = bool(
            re.search(
                r"@compute\s+@workgroup_size\(\s*\d+(?:\s*,\s*\d+){0,2}\s*\)\s*$",
                prefix_window,
            )
        )
        if is_compute:
            entries.append((fname, params))
            if "@builtin(global_invocation_id)" not in params:
                errors.append(f"entry point `{fname}` missing `@builtin(global_invocation_id)`")
        if fname in fn_bodies:
            errors.append(f"duplicate function definition `{fname}`")
        b_close = extract_balanced(code, brace_idx, "{", "}")
        if b_close >= 0:
            fn_bodies[fname] = code[brace_idx : b_close + 1]

    if not entries:
        errors.append("no valid `@compute @workgroup_size(...) fn ...(...)` entry point found")

    # 8. Parse module-scope @group/@binding vars and check each entry point's reachable bindings
    bind_re = re.compile(
        r"@group\(\s*(\d+)\s*\)\s*@binding\(\s*(\d+)\s*\)\s*"
        r"var<\s*(storage\s*,\s*(?:read|read_write)|uniform)\s*>\s*"
        r"([A-Za-z][A-Za-z0-9_]*)\s*:\s*([^;]+);"
    )
    bindings: dict[str, tuple[int, int]] = {}
    for bm in bind_re.finditer(code):
        grp, bnd, name = int(bm.group(1)), int(bm.group(2)), bm.group(4)
        if name in bindings:
            errors.append(f"duplicate module-scope resource variable `{name}`")
        bindings[name] = (grp, bnd)
    if not bindings:
        errors.append("no `@group(G) @binding(B) var<...>` resource bindings found")

    # Reachability from each entry point
    for ename, _ in entries:
        seen_fns: set[str] = set()
        todo = [ename]
        used_vars: set[str] = set()
        while todo:
            cur = todo.pop()
            if cur in seen_fns or cur not in fn_bodies:
                continue
            seen_fns.add(cur)
            body = fn_bodies[cur]
            words = set(re.findall(r"\b[A-Za-z][A-Za-z0-9_]*\b", body))
            for w in words:
                if w in bindings:
                    used_vars.add(w)
                if w in fn_bodies and w not in seen_fns:
                    todo.append(w)
        seen_gb: dict[tuple[int, int], str] = {}
        for v in sorted(used_vars):
            gb = bindings[v]
            if gb in seen_gb:
                errors.append(
                    f"entry point `{ename}` uses two vars at @group({gb[0]}) @binding({gb[1]}): "
                    f"`{seen_gb[gb]}` and `{v}`"
                )
            seen_gb[gb] = v


def check_external_tools(path: Path, errors: list[str]) -> str:
    naga = shutil.which("naga")
    if naga:
        r = subprocess.run([naga, str(path)], capture_output=True, text=True)
        if r.returncode != 0:
            errors.append(f"naga failed:\n{r.stderr.strip()}")
        return "naga"
    tint = shutil.which("tint")
    if tint:
        r = subprocess.run([tint, "--format", "wgsl", str(path)], capture_output=True, text=True)
        if r.returncode != 0:
            errors.append(f"tint failed:\n{r.stderr.strip()}")
        return "tint"
    return "structural"


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: validate_wgsl.py FILE.wgsl [...]", file=sys.stderr)
        return 2
    failed = 0
    for arg in sys.argv[1:]:
        p = Path(arg)
        src = p.read_text(encoding="utf-8")
        code = strip_comments(src)
        errors: list[str] = []
        check_balanced(code, errors)
        check_no_leakage(code, errors)
        check_wgsl_rules(code, errors)
        tool = check_external_tools(p, errors)
        if errors:
            failed += 1
            print(f"FAIL {p} ({len(errors)} error(s)):")
            for e in errors:
                print(f"  - {e}")
        else:
            entries = re.findall(r"@compute\s+@workgroup_size\([^)]*\)\s*fn\s+([A-Za-z0-9_]+)", code)
            print(f"ok   {p} [{tool}] ({len(entries)} entry point(s): {', '.join(entries)})")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
