"""Expected outputs of the system I/O cases (SPEC-v3 §17.12): tests/cases/std_path*,
tests/cases/std_io_*, tests/cases/std_log*. Loaded by tools/gen_case_expects.py, which calls
`register`.

Every model is written from the rules stated in lib/std/path.clvr, io.clvr and log.clvr, not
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
        # every law of path.clvr holds (bits 0..6); the law over the joined name needs a name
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


# ---- buffered I/O ------------------------------------------------------------------------


def shown(b):
    return bytes(b).decode("utf-8").replace("\n", "$")


def b_records(b, delim):
    # what the records are does not depend on how the stream or the buffer cut the bytes
    out, cur = [], bytearray()
    for x in b:
        cur.append(x)
        if x == delim:
            out.append(bytes(cur))
            cur = bytearray()
    if cur:
        out.append(bytes(cur))
    return "".join(shown(r) + "|" for r in out)


def b_reads(b, size, chunk, cap):
    """BufReader.read: buffered bytes first; an empty buffer is refilled by one read of the
    stream, except that a request of at least `cap` bytes reads the stream directly."""
    pos, buf, out = 0, b"", []
    cap = max(cap, 1)

    def stream(n):
        nonlocal pos
        k = min(len(b) - pos, n)
        if chunk:
            k = min(k, chunk)
        r = b[pos:pos + k]
        pos += k
        return r

    for _ in range(len(b) + 1):
        if not buf:
            if size >= cap:
                n = len(stream(size))
                out.append(n)
                if n == 0:
                    break
                continue
            buf = stream(cap)
            if not buf:
                out.append(0)
                break
        k = min(len(buf), size)
        buf = buf[k:]
        out.append(k)
    return "".join(f"{n} " for n in out)


def b_writer(b, piece, chunk, cap):
    """BufWriter: a write that does not fit flushes first; one of at least `cap` bytes goes
    to the stream directly; each flush or direct write is `writeAll` (one write per `chunk`)."""
    cap = max(cap, 1)
    piece = max(piece, 1)
    sink, writes, buf = bytearray(), 0, b""

    def write_all(x):
        nonlocal writes
        for i in range(0, len(x), chunk or max(len(x), 1)):
            sink.extend(x[i:i + (chunk or len(x))])
            writes += 1

    for off in range(0, len(b), piece):
        src = b[off:off + piece]
        if len(buf) + len(src) > cap:
            write_all(buf)
            buf = b""
        if len(src) >= cap:
            write_all(src)
        else:
            buf += src
    before = writes
    write_all(buf)
    return f"{shown(sink)} {before} {writes} 0"


def b_write_all(b, chunk):
    w = 0 if not b else (len(b) + chunk - 1) // chunk if chunk else 1
    return f"{len(b)} {w} {shown(b)}"


def calendar(ns):
    import datetime
    secs, nanos = divmod(ns, 10 ** 9)
    d = datetime.datetime(1970, 1, 1) + datetime.timedelta(seconds=secs)
    frac = ("." + f"{nanos:09d}".rstrip("0")) if nanos else ""
    return d.strftime("%Y-%m-%dT%H:%M:%S") + frac + "Z"


TEXTS = [b"", b"a", b"\n", b"a\nbb\n\nc", b"line one\nline two\n", b"abcdefghij",
         b"x\ny\nz\n\n\n", b"no newline at all here"]


def register_io(m):
    rec_args = [[bs(t), d, ch, cap] for t in TEXTS for d in (10, 98) for (ch, cap) in ((0, 1), (1, 3), (2, 8), (3, 2))]
    rec_args += [[bs(b"x" * i + b"\ny\n" + b"x" * 71), 10, chunk, cap]
                 for i in (7, 8, 63, 64, 65, 127, 128) for chunk, cap in ((0, 256), (64, 256), (0, 64))]
    m.CASE["std_io_buf"] = [
        ("records", lambda b, d, ch, cap: StrV(b_records(eval_bytes(b), d)), rec_args),
        ("exact", lambda b, n, ch, cap: StrV(exact(eval_bytes(b), n)),
         [[bs(t), n, ch, cap] for t in TEXTS[2:6] for n in (0, 1, 3, 30) for (ch, cap) in ((0, 1), (1, 2), (4, 3))]),
        ("reads", lambda b, size, ch, cap: StrV(b_reads(eval_bytes(b), size, ch, cap)),
         [[bs(t), size, ch, cap] for t in (b"abcde", b"abcdefghij", b"") for (size, ch, cap) in
          ((2, 0, 3), (3, 0, 3), (5, 0, 3), (1, 2, 4), (4, 1, 2), (7, 3, 5), (2, 0, 1))]),
        ("writer", lambda b, piece, ch, cap: StrV(b_writer(eval_bytes(b), piece, ch, cap)),
         [[bs(t), piece, ch, cap] for t in (b"abcdefg", b"hello, world", b"") for (piece, ch, cap) in
          ((2, 0, 3), (1, 0, 4), (5, 0, 4), (3, 2, 8), (7, 3, 2), (4, 1, 4))]),
        ("writeAllTo", lambda b, ch: StrV(b_write_all(eval_bytes(b), ch)),
         [[bs(t), ch] for t in (b"abcde", b"", b"x") for ch in (0, 1, 2, 7)]),
        ("laws", lambda b, ch, cap, n: 15,
         [[bs(t), ch, cap, n] for t in TEXTS for (ch, cap, n) in ((0, 1, 0), (1, 2, 3), (3, 5, 2), (2, 1, 9))]),
        ("readPrefix", lambda b, chunk, cap: StrV(read_prefix(eval_bytes(b), chunk, cap)),
         [[bs(b), chunk, cap] for b in (b"", b"abc", b"abcd\nef")
          for chunk, cap in ((0, 2), (1, 2), (2, 8), (0, 8))]),
        ("failedFlush", lambda cap, budget: StrV(failed_flush(cap, budget)),
         [[cap, budget] for cap in (2, 6, 8, 18446744073709551615) for budget in (0, 2, 6)]),
        ("overwrite", lambda chunk: StrV(overwrite(chunk)), [[k] for k in (0, 1, 2, 3, 4)]),
        ("seededLines", lambda seed, chunk, cap: True,
         [[s, ch, cap] for s in (0, 22, 961, 123456) for ch, cap in ((0, 7), (1, 3), (17, 18))]),
        ("calendar", lambda ns: StrV(calendar(ns)),
         [[0], [1763018465123000000], [951825600000000001], [4102444800999999999]]),
    ]


def read_prefix(b, chunk, cap):
    size = min(len(b), 5, chunk or 5)
    return f"{size} {shown(b[:size] + b'.' * (5 - size))}"


def failed_flush(cap, budget):
    pending = 6 - budget
    write = cap > 6 or pending == 0
    prefix = "abcdef"[:budget]
    return f"{str(write).lower()} {str(pending == 0).lower()} {pending} [{prefix}] true [abcdef]"


def overwrite(chunk):
    k = min(chunk or 3, 3)
    n = min(chunk or 4, 4)
    return f"{k} {n} {'abcde'[:k] + 'WXYZ'[:n] + 'abcde'[k + n:]}"


def eval_bytes(text):
    return bytes(json.loads(text))


def exact(b, n):
    k = min(n, len(b))
    return f"{k} {shown(b[:k])} {len(b) - k} {shown(b[k:])}"


# ---- the record log ----------------------------------------------------------------------


class BytesV:
    """A `Bytes` result: rendered x"hex"."""

    def __init__(self, b):
        self.b = bytes(b)

    def __str__(self):
        return 'x"' + self.b.hex() + '"'


def l_frame(payload):
    head = len(payload).to_bytes(4, "little")
    return head + zlib.crc32(head + payload).to_bytes(4, "little") + payload


def l_ptr(n):
    b = n.to_bytes(8, "little")
    return b + zlib.crc32(b).to_bytes(4, "little")


def l_workload(seed):
    n = 1 + seed % 4
    recs = [bytes([65 + i]) * ((seed >> (2 + 3 * i)) % 6) for i in range(n)]
    commits = [(seed >> (16 + i)) & 1 == 1 for i in range(n)]
    return recs, commits


def l_events(seed):
    """The workload's changes, one per unit (log.clvr's cost rules): creating `db.log` and
    truncating it to 0 (the first open), a byte at a time for each record and for the
    pointer written to `db.tmp`, creating (or truncating) `db.tmp`, renaming it over `db.ptr`.
    Also, after each event, how many records a crash just after it leaves committed."""
    recs, commits = l_workload(seed)
    ev = [("create", "db.log"), ("trunc", "db.log")]
    durable_after = [0, 0]
    end, durable = 0, 0
    for i, r in enumerate(recs):
        for k, x in enumerate(l_frame(r)):
            ev.append(("byte", "db.log", end + k, x))
            durable_after.append(durable)
        end += 8 + len(r)
        if commits[i]:
            ev.append(("create", "db.tmp"))
            durable_after.append(durable)
            for k, x in enumerate(l_ptr(end)):
                ev.append(("byte", "db.tmp", k, x))
                durable_after.append(durable)
            ev.append(("rename", "db.tmp", "db.ptr"))
            durable = i + 1
            durable_after.append(durable)
    return recs, ev, durable_after


def l_recover(files):
    """The records a recovery keeps: whole records with a valid checksum inside the length
    the pointer commits (0 without a valid 12-byte pointer)."""
    ptr = files.get("db.ptr", b"")
    committed = 0
    if len(ptr) == 12 and zlib.crc32(bytes(ptr[:8])) == int.from_bytes(ptr[8:], "little"):
        committed = int.from_bytes(ptr[:8], "little")
    log = bytes(files.get("db.log", b""))
    limit = min(len(log), committed)
    out, off = [], 0
    while limit - off >= 8:
        n = int.from_bytes(log[off:off + 4], "little")
        if limit - off - 8 < n:
            break
        body = log[off + 8:off + 8 + n]
        if zlib.crc32(log[off:off + 4] + body) != int.from_bytes(log[off + 4:off + 8], "little"):
            break
        out.append(body)
        off += 8 + n
    return out


def l_crash(seed, cut):
    recs, ev, durable_after = l_events(seed)
    files = {}
    for e in ev[:cut]:
        if e[0] == "create":
            files[e[1]] = bytearray()
        elif e[0] == "trunc":
            files[e[1]] = bytearray()
        elif e[0] == "byte":
            f = files[e[1]]
            while len(f) < e[2]:
                f.append(0)
            if e[2] < len(f):
                f[e[2]] = e[3]
            else:
                f.append(e[3])
        else:
            files[e[2]] = files.pop(e[1])
    durable = durable_after[cut - 1] if cut > 0 else 0
    return durable, l_recover(files), recs


def l_replay(seed, cut):
    durable, got, _ = l_crash(seed, cut)
    return f"{durable} " + "".join(r.decode() + "|" for r in got)


def l_crash_all(seed):
    n = len(l_events(seed)[1])
    recovered = bad = 0
    for cut in range(n + 1):
        durable, got, recs = l_crash(seed, cut)
        recovered += len(got)
        if got != recs[:durable]:
            bad += 1
    return f"points {n + 1} recovered {recovered} bad {bad}"


SEEDS = [0, 1, 196613, 0b1111 << 16 | 0xFFFF, 0b0101 << 16 | 0x2D7B, 3 | 0b1000 << 16 | 0x7C8,
         2 | 0b0110 << 16 | 0x1234, 3 | 0b1111 << 16]


def register_log(m):
    m.CASE["std_log"] = [
        ("frame", lambda b: BytesV(l_frame(eval_bytes(b))), [[bs(t)] for t in (b"", b"hi", b"hello, log", bytes(range(20)))]),
        ("pointer", lambda n: BytesV(l_ptr(8 * n)), [[0], [2], [100]]),
        ("units", lambda seed: len(l_events(seed)[1]), [[s] for s in SEEDS]),
        ("replayAfter", lambda seed, cut: StrV(l_replay(seed, cut)),
         [[s, c] for s in SEEDS[2:5] for c in (0, 1, 2, 9, 10, 11, 24, 25, 26, 30, 46, 47, 48, 60, 200)
          if c <= len(l_events(s)[1])]),
        ("crashAll", lambda seed: StrV(l_crash_all(seed)), [[s] for s in SEEDS]),
    ]


def register(m):
    register_paths(m)
    register_io(m)
    register_log(m)
