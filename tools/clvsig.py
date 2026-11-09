"""Read function signatures out of a `.clv` source (just enough for the test harnesses).

Only `export fun` / `extern fun` headers are parsed. A signature is *scalar* when every
parameter is passed by value with a scalar type (Bool, U8..U128) and the result is scalar
or Unit; only scalar exports are called through the C and wasm harnesses (the ABI stays
trivial), everything else runs in the interpreter only.
"""
import re

SCALARS = {"Bool", "U8", "U16", "U32", "U64", "U128"}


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


class Sig:
    def __init__(self, name, params, ret, kind):
        self.name = name
        self.params = params  # [(name, mode, type)] mode in "", "&", "&mut"
        self.ret = ret        # type string; "Unit" if absent; None if unknown (expr body)
        self.kind = kind      # "export" | "extern"

    @property
    def scalar(self):
        return (self.ret is not None and (self.ret in SCALARS or self.ret == "Unit")
                and all(m == "" and t in SCALARS for _, m, t in self.params))

    def json(self):
        return {"params": [t for _, _, t in self.params], "ret": self.ret}


HEADER = re.compile(r"\b(export|extern)\s+fun\s+(\w+)\s*\(")


def signatures(src):
    src = strip_comments(src)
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
        if rm:
            ret = rm.group(1).strip()
        else:
            em = re.match(r"\s*(=|\{|\n|$)", rest)
            # block body (or extern without result): Unit; expression body: inferred (unknown)
            ret = None if em and em.group(1) == "=" else "Unit"
        sigs[name] = Sig(name, params, ret, kind)
    return sigs
