"""Read function signatures out of a `.clvr` source (just enough for the test harnesses).

Only `export fun` / `extern fun` headers are parsed. A signature is *native* when the C
and wasm harnesses can call it: scalars (Bool, U8..U128, I8..I128) by value, arrays of scalars by
value or borrowed, slices borrowed, and a scalar, Unit, tuple or array result (SPEC-v1 §2
F6). A slice of a plain record (SPEC-v2 §4.4) is passed as the packed little-endian bytes of
its records: the harnesses see `("rslice", R, size)` and a byte list, and `native_args` /
`native_got` translate between that and `clever run`'s `[R(..), ..]`. Enums, `Option`, `Result`
and value classes, and records holding them (SPEC-v3 §1.3), cross as their bytes with the
layout `Layouts` models: the harnesses see a byte array (a parameter) or an array result,
and `native_args` / `native_got` encode and decode the `clever run` syntax. Everything else
(plain records by value, borrowed scalars) runs in the interpreter and the model only.
"""
import json
import os
import re
import subprocess

SCALARS = {"Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128"}


CLEVER = os.environ.get("CLEVER") or os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), ".lake", "build", "bin", "clever")
HEADER_LINE = re.compile(r"\s*(?://[^\n]*\n\s*)*(package|import)\b")


def load_source(path):
    """The text of a `.clvr` program. A file that starts with `package` or `import` lines is
    read with `clever expand` (SPEC-v3 §8.1): the entry file, then every other file of its
    build after a `// ---- clever ...` marker. Only the entry file's `export`s are exports of
    the program, so the other files' `export` keywords are dropped here; their `data`,
    `const` and `extern` declarations stay visible to the signature reader."""
    text = open(path).read()
    if not HEADER_LINE.match(text):
        return text
    out = subprocess.run([CLEVER, "expand", path], capture_output=True, text=True, check=True).stdout
    i = out.find("\n// ---- clever ")
    if i < 0:
        return out
    return out[:i] + re.sub(r"\bexport\s+", "", out[i:])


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


DATA = re.compile(r"\bdata\s+(\w+)\s*\(")
WIDTH = {"U8": 1, "U16": 2, "U32": 4, "U64": 8}


def records_of(src, consts):
    """Plain records of the source (SPEC-v2 §4.3): name -> [(field, layout)], where a layout
    is ("int", bytes) | ("array", layout, n) | ("rec", name). Others are left out."""
    raw = {}
    for m in DATA.finditer(src):
        i, depth = m.end(), 1
        while i < len(src) and depth:
            depth += {"(": 1, ")": -1}.get(src[i], 0)
            i += 1
        fields = []
        for f in split_top(src[m.end():i - 1]):
            fm = re.match(r"(?:val\s+)?(\w+)\s*:\s*(.+)$", f.strip(), re.S)
            if fm:
                fields.append((fm.group(1), re.sub(r"\s+", " ", fm.group(2).strip())))
        raw[m.group(1)] = fields

    def lay(t):
        t = t.strip()
        if t in WIDTH:
            return ("int", WIDTH[t])
        m = re.match(r"Secret\s*<(.*)>$", t, re.S)
        if m:
            return lay(m.group(1))
        m = re.match(r"Array\s*<(.*)>$", t, re.S)
        if m:
            parts = split_top(m.group(1))
            n = parts[1].replace("_", "") if len(parts) == 2 else ""
            n = consts.get(n, n)
            e = lay(parts[0]) if len(parts) == 2 else None
            try:
                return ("array", e, int(n, 0) if isinstance(n, str) else n) if e else None
            except ValueError:
                return None
        return ("rec", t) if t in raw else None

    recs = {}
    for name, fields in raw.items():
        ls = [(f, lay(t)) for f, t in fields]
        if fields and all(l for _, l in ls):
            recs[name] = ls
    # drop records whose nested records are not plain
    changed = True
    while changed:
        changed = False
        for name in list(recs):
            if any(not _plain_nested(l, recs) for _, l in recs[name]):
                del recs[name]
                changed = True
    return recs


def _plain_nested(l, recs):
    if l[0] == "array":
        return _plain_nested(l[1], recs)
    return l[0] != "rec" or l[1] in recs


def lay_size(l, recs):
    if l[0] == "int":
        return l[1]
    if l[0] == "array":
        return l[2] * lay_size(l[1], recs)
    return sum(lay_size(fl, recs) for _, fl in recs[l[1]])


def parse_value(text):
    """A `clever run` value: an int, a list, or (record name, [fields])."""
    pos = 0

    def ws():
        nonlocal pos
        while pos < len(text) and text[pos] in " \t":
            pos += 1

    def val():
        nonlocal pos
        ws()
        if text[pos] == "[":
            pos += 1
            return items("]")
        m = re.compile(r"[A-Za-z_]\w*|[0-9][0-9a-fA-FxXbB_]*(?:u\d+)?").match(text, pos)
        if not m:
            raise ValueError(f"bad value {text!r}")
        tok = m.group(0)
        pos = m.end()
        ws()
        if pos < len(text) and text[pos] == "(":
            pos += 1
            return (tok, items(")"))
        tok = re.sub(r"u\d+$", "", tok.replace("_", ""))
        return int(tok, 0)

    def items(close):
        nonlocal pos
        out = []
        ws()
        if text[pos] == close:
            pos += 1
            return out
        while True:
            out.append(val())
            ws()
            c = text[pos]
            pos += 1
            if c == close:
                return out
            if c != ",":
                raise ValueError(f"bad value {text!r}")

    v = val()
    ws()
    if pos != len(text):
        raise ValueError(f"bad value {text!r}")
    return v


def encode_value(v, l, recs):
    """The packed little-endian bytes of value `v` with layout `l`."""
    if l[0] == "int":
        return list(int(v).to_bytes(l[1], "little"))
    if l[0] == "array":
        return [b for x in v for b in encode_value(x, l[1], recs)]
    return [b for x, (_, fl) in zip(v[1], recs[l[1]]) for b in encode_value(x, fl, recs)]


def decode_value(bs, l, recs):
    """`(value text, bytes used)` of the bytes `bs` read with layout `l`."""
    if l[0] == "int":
        return str(int.from_bytes(bytes(bs[:l[1]]), "little")), l[1]
    if l[0] == "array":
        out, k = [], 0
        for _ in range(l[2]):
            t, u = decode_value(bs[k:], l[1], recs)
            out.append(t)
            k += u
        return "[" + ", ".join(out) + "]", k
    out, k = [], 0
    for _, fl in recs[l[1]]:
        t, u = decode_value(bs[k:], fl, recs)
        out.append(t)
        k += u
    return f"{l[1]}(" + ", ".join(out) + ")", k


def parse_type(t, consts=None, recs=None):
    """A type string as a tree, or None when the harnesses cannot pass it:
    ("scalar", name) | ("array", elem, n) | ("slice", elem) | ("tuple", [elems]) |
    ("rslice", record, size) for a slice of a plain record."""
    consts = consts or {}
    recs = recs or {}
    t = t.strip()
    if t in SCALARS:
        return ("scalar", t)
    if t == "Bytes":
        return ("slice", ("scalar", "U8"))
    m = re.match(r"Secret\s*<(.*)>$", t, re.S)
    if m:  # Secret<T> is T at the ABI (SPEC-v1 §9.3)
        return parse_type(m.group(1), consts, recs)
    m = re.match(r"Slice\s*<(.*)>$", t, re.S)
    if m:
        r = m.group(1).strip()
        if r in recs:
            return ("rslice", r, lay_size(("rec", r), recs))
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


def owned_bytes(t, mode):
    """`("bytes",)` for an owned `Bytes` / `Buf<U8>` (SPEC-v3 §2.4: a heap handle made with
    `clv_bytes_new`); `&Bytes` / `&mut Bytes` stay byte views (slices)."""
    t = re.sub(r"\s+", "", t)
    # an owned `String` (SPEC-v3 §2.2) crosses as its UTF-8 bytes: `native_args` and
    # `native_got` translate from and to the JSON strings of `clever run`
    if t == "Buf<U8>" or (t in ("Bytes", "String") and mode == ""):
        return ("bytes",)
    return None


def elem_of(ty):
    """(scalar name, total element count) of an array / slice type tree."""
    n = 1
    while ty[0] == "array":
        n *= ty[2]
        ty = ty[1]
    if ty[0] == "slice":
        ty = ty[1]
    if ty[0] == "rslice":
        return "U8", n
    return ty[1], n


def dims_of(ty):
    d = []
    while ty[0] == "array":
        d.append(ty[2])
        ty = ty[1]
    return d


# ---------------------------------------------------------------------------------------
# SPEC-v3 §1.3 layouts: enums, Option, Result, value classes and records holding them cross
# the C and wasm ABI as their bytes (by-value aggregates are pointers to caller copies, an
# aggregate result is a hidden first pointer). This is an independent model of the layout
# of `Clever/Core/Types.lean`: scalars little-endian and naturally aligned (U128 to 16),
# records like C structs; an enum has its tag (the repr type, else U8 for at most 256
# variants, else U16) at offset 0, its payload at alignUp(tag, a) for the largest payload
# alignment a, each variant laid out like a record from there, size alignUp(payload offset
# + largest payload, max(tag, a)), every byte not in the current variant zero.

ENUM = re.compile(r"\benum\s+(\w+)\s*(?::\s*(\w+))?\s*\{")
VALUE_CLASS = re.compile(r"\bvalue\s+class\s+(\w+)\s*\(")
INTS = {"U8": 1, "U16": 2, "U32": 4, "U64": 8, "U128": 16,
        "I8": 1, "I16": 2, "I32": 4, "I64": 8, "I128": 16}


def _close(src, i, open_="(", close=")"):
    """Index just past the bracket matching the one before `i`."""
    depth = 1
    while i < len(src) and depth:
        depth += {open_: 1, close: -1}.get(src[i], 0)
        i += 1
    return i


def _fields(text):
    out = []
    for f in split_top(text):
        fm = re.match(r"(?:val\s+|var\s+)?(\w+)\s*:\s*(.+?)(?:\s*=\s*.*)?$", f.strip(), re.S)
        if fm:
            out.append((fm.group(1), re.sub(r"\s+", " ", fm.group(2).strip())))
    return out


class Layouts:
    """The records, value classes and enums of a source, laid out per SPEC-v3 §1.3."""

    def __init__(self, src, consts=None):
        self.consts = consts or {}
        self.recs, self.values, self.enums = {}, set(), {}
        for m in DATA.finditer(src):
            self.recs[m.group(1)] = _fields(src[m.end():_close(src, m.end()) - 1])
        for m in VALUE_CLASS.finditer(src):
            self.recs[m.group(1)] = _fields(src[m.end():_close(src, m.end()) - 1])
            self.values.add(m.group(1))
        for m in ENUM.finditer(src):
            body = src[m.end():_close(src, m.end(), "{", "}") - 1]
            cut = re.search(r"\b(?:inline\s+)?fun\b", body)
            body = body[:cut.start()] if cut else body
            variants = []
            for k, v in enumerate(x for x in split_top(body) if x):
                vm = re.match(r"(\w+)\s*(\((.*)\))?\s*(?:=\s*([0-9xXa-fA-F_]+))?$", v.strip(), re.S)
                if not vm:
                    raise ValueError(f"cannot parse variant `{v}` of enum {m.group(1)}")
                d = int(vm.group(4).replace("_", ""), 0) if vm.group(4) else k
                variants.append((vm.group(1), d, _fields(vm.group(3) or "")))
            self.enums[m.group(1)] = (m.group(2), variants)

    def tree(self, t):
        """A type string as a layout tree, or None."""
        t = t.strip()
        if t.endswith("?"):
            e = self.tree(t[:-1])
            return ("enum", "Option", (e,)) if e else None
        if t == "Bool":
            return ("bool",)
        if t == "Unit":
            return ("unit",)
        if t in INTS:
            return ("int", INTS[t], t.startswith("I"))
        m = re.match(r"(\w+)\s*<(.*)>$", t, re.S)
        if m:
            args = [self.tree(a) for a in split_top(m.group(2))]
            if m.group(1) == "Secret" and len(args) == 1:
                return args[0]
            if m.group(1) == "Array" and len(args) == 2:
                parts = split_top(m.group(2))
                n = parts[1].replace("_", "")
                n = self.consts.get(n, n)
                try:
                    n = int(n, 0) if isinstance(n, str) else n
                except ValueError:
                    return None
                e = self.tree(parts[0])
                return ("array", e, n) if e else None
            if m.group(1) in ("Option", "Result") and all(args):
                if len(args) == (1 if m.group(1) == "Option" else 2):
                    return ("enum", m.group(1), tuple(args))
            return None
        if t in self.enums:
            return ("enum", t, ())
        if t in self.recs:
            return ("rec", t)
        return None

    def variants(self, tr):
        """(tag bytes, [(name, discriminant, [field trees])]) of an enum tree."""
        _, name, args = tr
        if name == "Option":
            return 1, [("None", 0, []), ("Some", 1, [args[0]])]
        if name == "Result":
            return 1, [("Ok", 0, [args[0]]), ("Err", 1, [args[1]])]
        repr_, vs = self.enums[name]
        out = [(v, d, [self.tree(ft) for _, ft in fs]) for v, d, fs in vs]
        tag = INTS[repr_] if repr_ else (1 if len(vs) <= 256 else 2)
        return tag, out

    def fields(self, name):
        return [self.tree(ft) for _, ft in self.recs[name]]

    def align(self, tr):
        k = tr[0]
        if k == "int":
            return tr[1]
        if k in ("bool", "unit"):
            return 1
        if k == "array":
            return self.align(tr[1])
        if k == "rec":
            return max([1] + [self.align(f) for f in self.fields(tr[1])])
        tag, vs = self.variants(tr)
        return max([tag] + [self.align(f) for _, _, fs in vs for f in fs])

    def offsets(self, fs):
        """Offsets of fields laid out like a record from 0, and the end offset."""
        off, out = 0, []
        for f in fs:
            off = -(-off // self.align(f)) * self.align(f)
            out.append(off)
            off += self.size(f)
        return out, off

    def payload(self, tr):
        tag, vs = self.variants(tr)
        a = max([1] + [self.align(f) for _, _, fs in vs for f in fs])
        return -(-tag // a) * a

    def size(self, tr):
        k = tr[0]
        if k == "int":
            return tr[1]
        if k == "bool":
            return 1
        if k == "unit":
            return 0
        if k == "array":
            return tr[2] * self.size(tr[1])
        if k == "rec":
            fs = self.fields(tr[1])
            _, end = self.offsets(fs)
            a = self.align(tr)
            return -(-end // a) * a
        tag, vs = self.variants(tr)
        a = max([1] + [self.align(f) for _, _, fs in vs for f in fs])
        end = self.payload(tr) + max([0] + [self.offsets(fs)[1] for _, _, fs in vs])
        m = max(tag, a)
        return -(-end // m) * m

    def ok(self, tr):
        """Can every part of the tree be laid out?"""
        if tr is None:
            return False
        if tr[0] == "array":
            return self.ok(tr[1])
        if tr[0] == "rec":
            return all(self.ok(f) for f in self.fields(tr[1]))
        if tr[0] == "enum":
            return all(self.ok(f) for _, _, fs in self.variants(tr)[1] for f in fs)
        return True

    def blob(self, tr):
        """Does the tree cross the ABI as bytes here (it holds an enum or a value class)?"""
        if tr[0] == "array":
            return self.blob(tr[1])
        if tr[0] == "rec":
            return tr[1] in self.values or any(self.blob(f) for f in self.fields(tr[1]))
        return tr[0] == "enum"

    # -- values: the `clever run` syntax (SPEC-v3 §0.8 F7) to bytes and back

    def encode(self, v, tr):
        out = bytearray(self.size(tr))
        self._put(out, 0, v, tr)
        return list(out)

    def _put(self, out, at, v, tr):
        k = tr[0]
        if k == "bool":
            out[at] = {"true": 1, "false": 0}[v]
        elif k == "int":
            n = _int(v)
            out[at:at + tr[1]] = (n % (1 << (8 * tr[1]))).to_bytes(tr[1], "little")
        elif k == "array":
            if not isinstance(v, list) or len(v) != tr[2]:
                raise ValueError(f"bad array {v!r}")
            for i, x in enumerate(v):
                self._put(out, at + i * self.size(tr[1]), x, tr[1])
        elif k == "rec":
            name, args = v if isinstance(v, tuple) else (v, [])
            if name not in ("", tr[1]):
                raise ValueError(f"expected a {tr[1]}, got {name}")
            fs = self.fields(tr[1])
            for o, f, x in zip(self.offsets(fs)[0], fs, args):
                self._put(out, at + o, x, f)
        elif k == "enum":
            name, args = v if isinstance(v, tuple) else (v, [])
            vn = name if tr[1] in ("Option", "Result") else name.split(".", 1)[-1]
            tag, vs = self.variants(tr)
            vd = next((x for x in vs if x[0] == vn), None)
            if vd is None or len(vd[2]) != len(args):
                raise ValueError(f"bad value {name} of {tr[1]}")
            out[at:at + tag] = vd[1].to_bytes(tag, "little")
            p = self.payload(tr)
            for o, f, x in zip(self.offsets(vd[2])[0], vd[2], args):
                self._put(out, at + p + o, x, f)

    def decode(self, bs, tr, at=0):
        k = tr[0]
        if k == "bool":
            return {0: "false", 1: "true"}.get(bs[at], f"badbool({bs[at]})")
        if k == "int":
            n = int.from_bytes(bytes(bs[at:at + tr[1]]), "little")
            if tr[2] and n >> (8 * tr[1] - 1):
                n -= 1 << (8 * tr[1])
            return str(n)
        if k == "unit":
            return "()"
        if k == "array":
            es = self.size(tr[1])
            return "[" + ", ".join(self.decode(bs, tr[1], at + i * es) for i in range(tr[2])) + "]"
        if k == "rec":
            fs = self.fields(tr[1])
            return tr[1] + "(" + ", ".join(self.decode(bs, f, at + o)
                                           for o, f in zip(self.offsets(fs)[0], fs)) + ")"
        tag, vs = self.variants(tr)
        t = int.from_bytes(bytes(bs[at:at + tag]), "little")
        vd = next((x for x in vs if x[1] == t), None)
        if vd is None:
            return f"badtag({t})"
        pre = vd[0] if tr[1] in ("Option", "Result") else f"{tr[1]}.{vd[0]}"
        if not vd[2]:
            return pre
        p = self.payload(tr)
        return pre + "(" + ", ".join(self.decode(bs, f, at + p + o)
                                     for o, f in zip(self.offsets(vd[2])[0], vd[2])) + ")"


def _int(s):
    neg = s.startswith("-")
    t = s[1:] if neg else s
    t = re.sub(r"[ui]\d+$", "", t.replace("_", ""))
    n = int(t, 0)
    return -n if neg else n


def parse_run_value(text):
    """A `clever run` argument as a tree: a string atom (`5`, `true`, `E.V`, `None`), a list,
    or `(name, [args])` for `R(..)`, `E.V(..)`, `Some(..)`, `(..)`."""
    pos = 0

    def val():
        nonlocal pos
        while text[pos] == " ":
            pos += 1
        if text[pos] == "[":
            pos += 1
            return items("]")
        if text[pos] == "(":
            pos += 1
            return ("", items(")"))
        m = re.compile(r"-?[\w.]+").match(text, pos)
        if not m:
            raise ValueError(f"bad value {text!r}")
        pos = m.end()
        if pos < len(text) and text[pos] == "(":
            pos += 1
            return (m.group(0), items(")"))
        return m.group(0)

    def items(close):
        nonlocal pos
        out = []
        while text[pos] == " ":
            pos += 1
        if text[pos] == close:
            pos += 1
            return out
        while True:
            out.append(val())
            while text[pos] == " ":
                pos += 1
            c = text[pos]
            pos += 1
            if c == close:
                return out
            if c != ",":
                raise ValueError(f"bad value {text!r}")

    v = val()
    if text[pos:].strip():
        raise ValueError(f"bad value {text!r}")
    return v


FLOAT_TY = re.compile(r"\bF(32|64)\b")
ATOM = re.compile(r"[^\[\](),\s]+")


def _float_width(t):
    """32 or 64 when the type is built from one float type only (`F32`, `Array<F64, 4>`,
    `Slice<F32>`): the harnesses pass it as the same-width unsigned bits (SPEC-v3 §5.7)."""
    ws = set(FLOAT_TY.findall(t or ""))
    if len(ws) != 1 or re.search(r"[A-Z]\w*", FLOAT_TY.sub("", re.sub(r"\b(Array|Slice|Secret)\b", "", t))):
        return None
    return int(ws.pop())


def _float_atoms(text, f):
    return ATOM.sub(lambda m: f(m.group(0)), text)


class Sig:
    def __init__(self, name, params, ret, kind, consts=None, recs=None, lays=None):
        # floats (SPEC-v3 §5.7) cross the C and wasm ABI as their bits: an F32 is a U32 there
        import sys as _sys
        _sys.path.insert(0, os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tests", "models"))
        import floatmodel
        self.fm = floatmodel
        self.fparams = {k: _float_width(t) for k, (_, _, t) in enumerate(params) if _float_width(t)}
        self.fret = _float_width(ret)
        params = [(n, m, FLOAT_TY.sub(lambda g: "U" + g.group(1), t) if k in self.fparams else t)
                  for k, (n, m, t) in enumerate(params)]
        if self.fret:
            ret = FLOAT_TY.sub(lambda g: "U" + g.group(1), ret)
        self.name = name
        self.params = params  # [(name, mode, type)] mode in "", "&", "&mut"
        self.ret = ret        # type string; "Unit" if absent; None if unknown (expr body)
        self.kind = kind      # "export" | "extern"
        self.recs = recs or {}
        self.ptypes = [owned_bytes(t, m) or parse_type(t, consts, self.recs) for _, m, t in params]
        # a borrowed plain record (SPEC-v3 §4.6: a capability parameter in model mode is its
        # model value) is passed by pointer to its bytes: the harnesses see a byte array
        self.rrefs = {}
        for k, (_, mode, t) in enumerate(params):
            t = t.strip()
            if mode in ("&", "&mut") and t in self.recs:
                self.rrefs[k] = t
                self.ptypes[k] = ("array", ("scalar", "U8"), lay_size(("rec", t), self.recs))
        self.strs = {k for k, (_, m, t) in enumerate(params) if m == "" and t.strip() == "String"}
        self.strret = ret is not None and ret.strip() == "String"
        self.rtype = None if ret is None else (("unit",) if ret == "Unit" else
                                               owned_bytes(ret, "") or parse_type(ret, consts))
        # SPEC-v3 §1.3: enums, Option, Result and value classes (and records holding them)
        # cross as their bytes: a parameter is a byte array, a result an array result
        self.lays = lays
        self.blobs, self.rblob = {}, None
        if lays is not None:
            for k, (_, mode, t) in enumerate(params):
                tr = lays.tree(t)
                if self.ptypes[k] is None and lays.ok(tr) and lays.blob(tr):
                    self.blobs[k] = tr
                    self.ptypes[k] = ("array", ("scalar", "U8"), lays.size(tr))
            tr = lays.tree(ret) if ret not in (None, "Unit") else None
            if self.rtype is None and ret is not None and lays.ok(tr) and lays.blob(tr):
                self.rblob = tr
                self.rtype = ("array", ("scalar", "U8"), lays.size(tr))

    @property
    def scalar(self):
        return (self.ret is not None and (self.ret in SCALARS or self.ret == "Unit")
                and all(m == "" and t in SCALARS for _, m, t in self.params))

    @property
    def native(self):
        """Can the C and wasm harnesses call it? Scalars by value; arrays of scalars by
        value or borrowed; slices borrowed; a scalar, Unit, tuple or array result."""
        if self.rtype is None or self.rtype[0] in ("slice", "rslice"):
            return False
        # an owned `Bytes` (SPEC-v3 §2.4) crosses by value only: `&Buf<U8>` stays interp-only
        if any(ty == ("bytes",) and mode != "" for (_, mode, _), ty in zip(self.params, self.ptypes)):
            return False
        for (_, mode, _), ty in zip(self.params, self.ptypes):
            if ty is None or ty[0] == "tuple":
                return False
            if ty[0] in ("slice", "rslice") and mode == "":
                return False
            if ty[0] == "scalar" and mode != "":
                return False  # a borrowed scalar: interpreter and model only
        return True

    def native_args(self, args):
        """The harness form of the `clever run` arguments: a record slice as its bytes."""
        out = []
        for k, (a, ty) in enumerate(zip(args, self.ptypes)):
            if k in self.fparams:
                w = self.fparams[k]
                a = _float_atoms(a, lambda t: str(self.fm.bits(w, t)))
            if k in self.strs:
                a = "[" + ",".join(map(str, json.loads(a).encode("utf-8"))) + "]"
            elif k in self.blobs:
                # a byte list is passed as it is: what a host may send (SPEC-v3 §1.3)
                if not a.startswith("["):
                    a = "[" + ",".join(map(str, self.lays.encode(parse_run_value(a), self.blobs[k]))) + "]"
            elif k in self.rrefs:
                bs = encode_value(parse_value(a), ("rec", self.rrefs[k]), self.recs)
                a = "[" + ",".join(map(str, bs)) + "]"
            elif ty and ty[0] == "rslice":
                v = parse_value(a)
                bs = [b for r in v for b in encode_value(r, ("rec", ty[1]), self.recs)]
                a = "[" + ",".join(map(str, bs)) + "]"
            out.append(a)
        return out

    def native_got(self, got):
        """A harness output line with each `&mut` record slice decoded from its bytes."""
        if self.strret and got.startswith('R x"'):
            raw = got[4:].split('"', 1)
            text = json.dumps(bytes.fromhex(raw[0]).decode("utf-8", "replace"), ensure_ascii=False)
            got = "R " + text + raw[1]
        if not got.startswith("R "):
            return got
        parts = got.split(" ; ")
        if self.fret:
            parts[0] = "R " + _float_atoms(parts[0][2:], lambda t: self.fm.render(self.fret, int(t)))
        for k, j in enumerate([j for j, (_, m, _) in enumerate(self.params) if m == "&mut"], 1):
            n = self.params[j][0]
            if j in self.fparams and k < len(parts) and parts[k].startswith(n + " = "):
                w = self.fparams[j]
                parts[k] = f"{n} = " + _float_atoms(parts[k][len(n) + 3:], lambda t: self.fm.render(w, int(t)))
        if self.rblob is not None:
            parts[0] = "R " + self.lays.decode(parse_value(parts[0][2:]), self.rblob)
        muts = [(n, ty, j) for j, ((n, m, _), ty) in enumerate(zip(self.params, self.ptypes)) if m == "&mut"]
        for k, (n, ty, j) in enumerate(muts, 1):
            if j in self.blobs and k < len(parts) and parts[k].startswith(n + " = "):
                bs = parse_value(parts[k][len(n) + 3:])
                parts[k] = f"{n} = " + self.lays.decode(bs, self.blobs[j])
            elif j in self.rrefs and k < len(parts) and parts[k].startswith(n + " = "):
                bs = parse_value(parts[k][len(n) + 3:])
                parts[k] = f"{n} = " + decode_value(bs, ("rec", self.rrefs[j]), self.recs)[0]
            elif ty and ty[0] == "rslice" and k < len(parts) and parts[k].startswith(n + " = "):
                bs = parse_value(parts[k][len(n) + 3:])
                size = ty[2]
                recs = [decode_value(bs[i:i + size], ("rec", ty[1]), self.recs)[0]
                        for i in range(0, len(bs), size)]
                parts[k] = f"{n} = [" + ", ".join(recs) + "]"
        return " ; ".join(parts)

    def json(self):
        return {"params": [{"mode": m, "ty": ty} for (_, m, _), ty in zip(self.params, self.ptypes)],
                "names": [n for n, _, _ in self.params], "ret": self.rtype}


HEADER = re.compile(r"\b(export|extern)\s+(partial\s+|suspend\s+|unsafe\s+)?fun\s+(\w+)\s*\(")
# unsafe code (SPEC-v3 §11.4): the Lean model does not model it (U2)
UNSAFE = re.compile(r"\bunsafe\s*(\{|fun\b|partial\b)")


def signatures(src):
    # the entry file's own text (load_source puts the other files of a package build after
    # a `// ---- clever ...` marker line)
    entry = strip_comments(src.split("\n// ---- clever ")[0])
    src = strip_comments(src)
    consts = {m.group(1): int(m.group(2).replace("_", ""), 0) for m in CONST.finditer(src)}
    recs = records_of(src, consts)
    lays = Layouts(src, consts)
    # a capability parameter is passed as its model value (SPEC-v3 §4.5, model mode)
    caps = dict(re.findall(r"\bcap\s+class\s+(\w+)\s+models\s+(\w+)", src))
    sigs = {}
    for m in HEADER.finditer(src):
        kind, name = m.group(1), m.group(3)
        # `export suspend fun` (SPEC-v3 §10.2): the program fragment, not in the Lean model
        suspend = (m.group(2) or "").strip() == "suspend"
        # find the matching ')'
        i, depth = m.end(), 1
        while i < len(src) and depth:
            if src[i] == "(":
                depth += 1
            elif src[i] == ")":
                depth -= 1
            i += 1
        params = []
        # a member of a `cap class` (SPEC-v3 §4.4) has the receiver `this` and is not callable
        # by the harness: in model mode it is its model function
        if re.match(r"\s*(&\s*(mut\s+)?)?this\b", src[m.end():i - 1]):
            continue
        for p in split_top(src[m.end():i - 1]):
            pm = re.match(r"(\w+)\s*:\s*(&\s*mut\s+|&\s*)?(.+)$", p, re.S)
            if not pm:
                raise ValueError(f"cannot parse parameter `{p}` of {name}")
            mode = re.sub(r"\s+", "", pm.group(2) or "")
            mode = "&mut" if mode == "&mut" else mode
            pt = re.sub(r"\s+", " ", pm.group(3).strip())
            params.append((pm.group(1), mode, caps.get(pt, pt)))
        rest = src[i:]
        rm = re.match(r"\s*:\s*([^={\n]+?)\s*(=|\{|\n|$)", rest)
        if rm and rm.group(1).strip() in ("requires", "ensures"):
            rm = None
        if rm:
            # `: T decreases (m) = ..` (SPEC-v3 §3.7): the clause is not part of the type
            ret = re.split(r"\s+(?:decreases|requires|ensures)\b", rm.group(1).strip())[0]
        else:
            em = re.match(r"\s*(=|\{|\n|$)", rest)
            # block body (or extern without result): Unit; expression body: inferred (unknown)
            ret = None if em and em.group(1) == "=" else "Unit"
        sigs[name] = Sig(name, params, ret, kind, consts, recs, lays)
        sigs[name].suspend = suspend
        # only the entry file's own text: an unsafe function of a dependency can be called
        # only from an `unsafe` block, which is then in the entry file
        sigs[name].unsafe = bool(UNSAFE.search(entry))
    return sigs
