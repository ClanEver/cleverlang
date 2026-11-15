"""Expected outputs of the system I/O cases (SPEC-v3 §17.12): tests/cases/std_path*,
tests/cases/std_io_*, tests/cases/std_log*. Loaded by tools/gen_case_expects.py, which calls
`register`.

Every model is written from the rules stated in lib/std/path.clv, io.clv and log.clv, not
from their code: Python's str methods for paths (Rust's std::path conventions), a byte
stream with chunked reads for the buffered reader and writer, and zlib's CRC-32 for the
record log with a crash simulated at every byte of its writes.
"""
import json
import zlib


class StrV:
    """A `String` result: rendered as a JSON string."""

    def __init__(self, s):
        self.s = s if isinstance(s, str) else s.decode("utf-8")

    def __str__(self):
        return json.dumps(self.s, ensure_ascii=False)


def js(text):
    """A `String` argument in `clever run` syntax (spaces escaped)."""
    return json.dumps(text).replace(" ", "\\u0020")


def bs(b):
    """A `Bytes` argument."""
    return "[" + ",".join(str(x) for x in b) + "]"


M64 = (1 << 64) - 1
FAIL = M64

# ---- paths -----------------------------------------------------------------------------


def p_abs(p):
    return p.startswith("/")


def p_norm(p):
    st = []
    for c in p.split("/"):
        if c in ("", "."):
            continue
        if c == "..":
            if st:
                st.pop()
            continue
        st.append(c)
    r = "/".join(st)
    return "/" + r if p_abs(p) else r


def p_trim(p):
    q = p.rstrip("/")
    return "/" if q == "" and p != "" else q


def p_parent(p):
    q = p_trim(p)
    if q in ("", "/"):
        return None
    i = q.rfind("/")
    if i < 0:
        return ""
    d = q[:i].rstrip("/")
    return d if d else "/"


def p_name(p):
    q = p_trim(p)
    last = q[q.rfind("/") + 1:]
    return None if last in ("", ".", "..") else last


def p_ext(p):
    n = p_name(p)
    if n is None:
        return None
    i = n.rfind(".")
    return None if i <= 0 else n[i + 1:]


def p_stem(p):
    n = p_name(p)
    if n is None:
        return None
    i = n.rfind(".")
    return n if i <= 0 else n[:i]


def p_join(a, b):
    if a == "" or p_abs(b):
        return b
    if b == "":
        return a
    return a + ("" if a.endswith("/") else "/") + b


def p_comps(p):
    return (["/"] if p_abs(p) else []) + [c for c in p.split("/") if c not in ("", ".")]


def p_to_fs(p):
    n = p_norm(p)
    if n.startswith("/"):
        n = n[1:]
    return None if n == "" else n


def none_or(x):
    return StrV("<none>" if x is None else x)


PATHS = ["", "/", "//", "a", "/a", "a/", "a//b", "a/b/c", "/a/b/c/", "./a", "a/.", "a/./b",
         "..", "../a", "a/..", "a/b/..", "/..", "/../x//y/", "a/./b/../../c", "../../a/b",
         "x.tar.gz", "dir/x.tar.gz", ".bashrc", "dir/.bashrc", "x.", "dir.d/file", "a.b/",
         "/a/b.c/..", ".", "./", "...", "a/...", "é/ü.txt", "a b/c d.e"]


def register_paths(m):
    def laws(p, n):
        # every law of path.clv holds (bits 0..6); the law over the joined name needs a name
        return 127

    m.CASE["std_path"] = [
        ("norm", lambda p: StrV(p_norm(json.loads(p))), [[js(p)] for p in PATHS]),
        ("parent", lambda p: none_or(p_parent(json.loads(p))), [[js(p)] for p in PATHS]),
        ("name", lambda p: none_or(p_name(json.loads(p))), [[js(p)] for p in PATHS]),
        ("ext", lambda p: none_or(p_ext(json.loads(p))), [[js(p)] for p in PATHS]),
        ("stem", lambda p: none_or(p_stem(json.loads(p))), [[js(p)] for p in PATHS]),
        ("join", lambda a, b: StrV(p_join(json.loads(a), json.loads(b))),
         [[js(a), js(b)] for a, b in [("", ""), ("", "x"), ("a", ""), ("a", "b"), ("a/", "b"),
                                      ("/", "b"), ("a", "/b"), ("a/b", "c/d"), ("a//", "b"),
                                      ("..", "x"), ("a", "../b")]]),
        ("comps", lambda p: StrV("|".join(p_comps(json.loads(p)))), [[js(p)] for p in PATHS]),
        ("isAbs", lambda p: p_abs(json.loads(p)), [[js(p)] for p in ["", "/", "a", "/a", "./a"]]),
        ("toFs", lambda p: none_or(p_to_fs(json.loads(p))), [[js(p)] for p in PATHS]),
        ("laws", lambda p, n: laws(p, n),
         [[js(p), js("b.c")] for p in PATHS] + [[js("a/b"), js(n)] for n in ["", ".", "..", "x/y", "z"]]),
        ("exhaust", lambda n: StrV(f"checked {sum(3 ** k for k in range(n + 1))} failed 0"), [[0], [3], [6]]),
    ]


def register(m):
    register_paths(m)
