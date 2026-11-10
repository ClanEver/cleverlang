"""Read function signatures out of a `.clv` source (just enough for the test harnesses).

Only `export fun` / `extern fun` headers are parsed. A signature is *native* when the C
and wasm harnesses can call it: scalars (Bool, U8..U128) by value, arrays of scalars by
value or borrowed, slices borrowed, and a scalar, Unit, tuple or array result (SPEC-v1 §2
F6). Everything else (records, borrowed scalars) runs in the interpreter and the model only.
"""
import os
import re

SCALARS = {"Bool", "U8", "U16", "U32", "U64", "U128"}


IMPORT = re.compile(r'^\s*import\s+"([^"]+)"\s*(//.*)?$')


def load_source(path):
    """The text of a `.clv` file with its `import "file.clv"` lines expanded the way
    `Clever.Driver.loadSource` does it: each import line becomes an empty line and the
    imported files (each once) are appended."""
    seen = {os.path.realpath(path)}

    def go(p):
        own, tail = [], ""
        for line in open(p).read().split("\n"):
            m = IMPORT.match(line)
            if not m:
                own.append(line)
                continue
            own.append("")
            target = os.path.join(os.path.dirname(p), m.group(1))
            real = os.path.realpath(target)
            if real not in seen:
                seen.add(real)
                tail += f"\n// ---- import: {m.group(1)} ----\n" + go(target)
        return "\n".join(own) + tail

    return go(path)


def strip_comments(src):
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith("//", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src.startswith("/*", i):
            depth += 1
            i += 2
        elif depth > 0 and src.startswith("*/", i):
            depth -= 1
            i += 2
        elif depth > 0:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def split_top(s, sep=","):
    parts, depth, cur = [], 0, []
    for c in s:
        if c in "<([":
            depth += 1
        elif c in ">)]":
            depth -= 1
        if c == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    if "".join(cur).strip():
        parts.append("".join(cur))
    return [p.strip() for p in parts]


CONST = re.compile(r"\bconst\s+(\w+)\s*:\s*U(?:8|16|32|64)\s*=\s*([0-9][0-9a-fA-FxX_]*)(?:u\d+)?\s*$",
                   re.M)


def parse_type(t, consts=None):
    """A type string as a tree, or None when the harnesses cannot pass it:
    ("scalar", name) | ("array", elem, n) | ("slice", elem) | ("tuple", [elems])."""
    consts = consts or {}
    t = t.strip()
    if t in SCALARS:
        return ("scalar", t)
    if t == "Bytes":
        return ("slice", ("scalar", "U8"))
    m = re.match(r"Secret\s*<(.*)>$", t, re.S)
    if m:  # Secret<T> is T at the ABI (SPEC-v1 §9.3)
        return parse_type(m.group(1), consts)
    m = re.match(r"Slice\s*<(.*)>$", t, re.S)
    if m:
        e = parse_type(m.group(1), consts)
        return ("slice", e) if e and e[0] == "scalar" else None
    m = re.match(r"Array\s*<(.*)>$", t, re.S)
    if m:
        parts = split_top(m.group(1))
        if len(parts) != 2:
            return None
        e = parse_type(parts[0], consts)
        n = parts[1].replace("_", "")
        if n in consts:
            n = consts[n]
        else:
            try:
                n = int(n, 0)
            except ValueError:
                return None
        return ("array", e, n) if e and e[0] in ("scalar", "array") else None
    if t.startswith("(") and t.endswith(")"):
        es = [parse_type(x, consts) for x in split_top(t[1:-1])]
        if len(es) >= 2 and all(e and e[0] == "scalar" for e in es):
            return ("tuple", es)
    return None


def elem_of(ty):
    """(scalar name, total element count) of an array / slice type tree."""
    n = 1
    while ty[0] == "array":
        n *= ty[2]
        ty = ty[1]
    if ty[0] == "slice":
        ty = ty[1]
    return ty[1], n


def dims_of(ty):
    d = []
    while ty[0] == "array":
        d.append(ty[2])
        ty = ty[1]
    return d


class Sig:
    def __init__(self, name, params, ret, kind, consts=None):
        self.name = name
        self.params = params  # [(name, mode, type)] mode in "", "&", "&mut"
        self.ret = ret        # type string; "Unit" if absent; None if unknown (expr body)
        self.kind = kind      # "export" | "extern"
        self.ptypes = [parse_type(t, consts) for _, _, t in params]
        self.rtype = None if ret is None else (("unit",) if ret == "Unit" else parse_type(ret, consts))

    @property
    def scalar(self):
        return (self.ret is not None and (self.ret in SCALARS or self.ret == "Unit")
                and all(m == "" and t in SCALARS for _, m, t in self.params))

    @property
    def native(self):
        """Can the C and wasm harnesses call it? Scalars by value; arrays of scalars by
        value or borrowed; slices borrowed; a scalar, Unit, tuple or array result."""
        if self.rtype is None or self.rtype[0] == "slice":
            return False
        for (_, mode, _), ty in zip(self.params, self.ptypes):
            if ty is None or ty[0] == "tuple":
                return False
            if ty[0] == "slice" and mode == "":
                return False
            if ty[0] == "scalar" and mode != "":
                return False  # a borrowed scalar: interpreter and model only
        return True

    def json(self):
        return {"params": [{"mode": m, "ty": ty} for (_, m, _), ty in zip(self.params, self.ptypes)],
                "names": [n for n, _, _ in self.params], "ret": self.rtype}


HEADER = re.compile(r"\b(export|extern)\s+fun\s+(\w+)\s*\(")


def signatures(src):
    src = strip_comments(src)
    consts = {m.group(1): int(m.group(2).replace("_", ""), 0) for m in CONST.finditer(src)}
    sigs = {}
    for m in HEADER.finditer(src):
        kind, name = m.group(1), m.group(2)
        # find the matching ')'
        i, depth = m.end(), 1
        while i < len(src) and depth:
            if src[i] == "(":
                depth += 1
            elif src[i] == ")":
                depth -= 1
            i += 1
        params = []
        for p in split_top(src[m.end():i - 1]):
            pm = re.match(r"(\w+)\s*:\s*(&\s*mut\s+|&\s*)?(.+)$", p, re.S)
            if not pm:
                raise ValueError(f"cannot parse parameter `{p}` of {name}")
            mode = re.sub(r"\s+", "", pm.group(2) or "")
            mode = "&mut" if mode == "&mut" else mode
            params.append((pm.group(1), mode, re.sub(r"\s+", " ", pm.group(3).strip())))
        rest = src[i:]
        rm = re.match(r"\s*:\s*([^={\n]+?)\s*(=|\{|\n|$)", rest)
        if rm and rm.group(1).strip() in ("requires", "ensures"):
            rm = None
        if rm:
            ret = rm.group(1).strip()
        else:
            em = re.match(r"\s*(=|\{|\n|$)", rest)
            # block body (or extern without result): Unit; expression body: inferred (unknown)
            ret = None if em and em.group(1) == "=" else "Unit"
        sigs[name] = Sig(name, params, ret, kind, consts)
    return sigs
