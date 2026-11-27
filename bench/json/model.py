"""Independent models of bench/json/json.clvr, written from RFC 8259 byte by byte.

  validate(b)   is `b` one JSON text (RFC 8259 §2) in UTF-8, nested at most 1024 deep?
  minify(b)     `b` without the whitespace outside strings, or None if it ends in a string
  tape(b)       (tape words, string bytes) in the format of README.md, or None if invalid
  decode(...)   a tape back to a Python value, to compare with Python's `json` module

None of these share code or tables with the Clever source: the grammar is a recursive
descent, UTF-8 is Python's strict decoder, strings are unescaped by hand.
"""
import json
import struct

MAX_DEPTH = 1024
WS = b" \t\n\r"
TERMINATORS = b" \t\n\r,:[]{}"


class Invalid(Exception):
    pass


class Parser:
    """A recursive-descent parser of RFC 8259 that also writes the tape."""

    def __init__(self, b):
        self.b = b
        self.i = 0
        self.tape = [0]
        self.strs = bytearray()

    def ws(self):
        while self.i < len(self.b) and self.b[self.i] in WS:
            self.i += 1

    def peek(self):
        return self.b[self.i] if self.i < len(self.b) else None

    def word(self, kind, payload):
        self.tape.append((ord(kind) << 56) | payload)

    def value(self, depth):
        self.ws()
        c = self.peek()
        if c is None:
            raise Invalid("value expected")
        if c in b"{[":
            return self.container(c, depth + 1)
        if c == 0x22:
            return self.string()
        for lit, kind in ((b"true", "t"), (b"false", "f"), (b"null", "n")):
            if self.b.startswith(lit, self.i):
                end = self.i + len(lit)
                if end < len(self.b) and self.b[end] not in TERMINATORS:
                    raise Invalid("literal runs on")
                self.i = end
                self.word(kind, 0)
                return
        return self.number()

    def container(self, c, depth):
        if depth > MAX_DEPTH:
            raise Invalid("too deep")
        close = c + 2
        start = len(self.tape)
        self.tape.append(None)
        self.i += 1
        count = 0
        self.ws()
        if self.peek() == close:
            self.i += 1
        else:
            while True:
                if c == ord("{"):
                    self.ws()
                    if self.peek() != 0x22:
                        raise Invalid("key expected")
                    self.string()
                    self.ws()
                    if self.peek() != ord(":"):
                        raise Invalid("colon expected")
                    self.i += 1
                self.value(depth)
                count += 1
                self.ws()
                d = self.peek()
                if d == ord(","):
                    self.i += 1
                    continue
                if d == close:
                    self.i += 1
                    break
                raise Invalid("comma or close expected")
        end = len(self.tape)
        self.tape[start] = (c << 56) | (min(count, 0xFFFFFF) << 32) | (end + 1)
        self.word(chr(close), start)

    def string(self):
        b = self.b
        self.i += 1
        out = bytearray()
        while True:
            if self.i >= len(b):
                raise Invalid("unclosed string")
            c = b[self.i]
            if c == 0x22:
                self.i += 1
                break
            if c < 0x20:
                raise Invalid("control character in a string")
            if c != 0x5C:
                out.append(c)
                self.i += 1
                continue
            e = b[self.i + 1] if self.i + 1 < len(b) else None
            simple = {0x22: 0x22, 0x5C: 0x5C, 0x2F: 0x2F, 0x62: 8, 0x66: 12, 0x6E: 10,
                      0x72: 13, 0x74: 9}
            if e in simple:
                out.append(simple[e])
                self.i += 2
                continue
            if e != 0x75:
                raise Invalid("bad escape")
            u = self.hex4(self.i + 2)
            self.i += 6
            if 0xD800 <= u < 0xDC00 and b[self.i:self.i + 2] == b"\\u":
                try:
                    w = self.hex4(self.i + 2)
                except Invalid:
                    w = None
                if w is not None and 0xDC00 <= w < 0xE000:
                    u = 0x10000 + ((u - 0xD800) << 10) + (w - 0xDC00)
                    self.i += 6
            out += chr(u).encode("utf-8", "surrogatepass")
        off = len(self.strs)
        self.strs += len(out).to_bytes(4, "little") + out + b"\0"
        self.word('"', off)

    def hex4(self, p):
        h = self.b[p:p + 4]
        if len(h) != 4 or any(x not in b"0123456789abcdefABCDEF" for x in h):
            raise Invalid("bad \\u escape")
        return int(h, 16)

    def number(self):
        b, start = self.b, self.i
        i = start
        if i < len(b) and b[i] == ord("-"):
            i += 1
        if i < len(b) and b[i] == ord("0"):
            i += 1
        elif i < len(b) and ord("1") <= b[i] <= ord("9"):
            while i < len(b) and ord("0") <= b[i] <= ord("9"):
                i += 1
        else:
            raise Invalid("number expected")
        integer = True
        if i < len(b) and b[i] == ord("."):
            integer = False
            i += 1
            if not (i < len(b) and ord("0") <= b[i] <= ord("9")):
                raise Invalid("digit expected")
            while i < len(b) and ord("0") <= b[i] <= ord("9"):
                i += 1
        if i < len(b) and b[i] in b"eE":
            integer = False
            i += 1
            if i < len(b) and b[i] in b"+-":
                i += 1
            if not (i < len(b) and ord("0") <= b[i] <= ord("9")):
                raise Invalid("digit expected")
            while i < len(b) and ord("0") <= b[i] <= ord("9"):
                i += 1
        if i < len(b) and b[i] not in TERMINATORS:
            raise Invalid("number runs on")
        self.i = i
        text = b[start:i]
        if integer:
            v = int(text)
            if -(1 << 63) <= v < (1 << 63):
                self.word("l", 0)
                self.tape.append(v & ((1 << 64) - 1))
                return
            if 0 <= v < (1 << 64):
                self.word("u", 0)
                self.tape.append(v)
                return
        # the nearest double, unless the text has more than 19 significant digits or more
        # than 100000 fraction digits, or the value is beyond the doubles
        mant = text.lstrip(b"-").split(b"e")[0].split(b"E")[0]
        frac = mant.split(b".")[1] if b"." in mant else b""
        sig = mant.replace(b".", b"").lstrip(b"0")
        f = float(text)
        if len(sig) <= 19 and len(frac) <= 100000 and f not in (float("inf"), float("-inf")):
            self.word("d", 0)
            self.tape.append(struct.unpack("<Q", struct.pack("<d", f))[0])
            return
        self.word("R", start)
        self.tape.append(i - start)


def tape(b):
    """(tape, strs) of `b`, or None if `b` is not a JSON text in UTF-8."""
    try:
        b.decode("utf-8")
    except UnicodeDecodeError:
        return None
    p = Parser(b)
    try:
        p.value(0)
        p.ws()
        if p.i != len(b):
            raise Invalid("trailing bytes")
    except Invalid:
        return None
    end = len(p.tape)
    p.tape[0] = (ord("r") << 56) | end
    p.tape.append(ord("r") << 56)
    return p.tape, bytes(p.strs)


def validate(b):
    return tape(b) is not None


def minify(b):
    """The bytes of `b` that are not whitespace outside a string, or None if `b` ends in
    a string. Like simdjson's minify, nothing else is validated, and strings are found the
    way stage 1 finds them on any input: a backslash that is not itself escaped escapes the
    next byte, inside a string or not; quotes that are not escaped open and close strings."""
    out, inside, escaped = bytearray(), False, False
    for c in b:
        if escaped:
            escaped = False
        elif c == 0x5C:
            escaped = True
        elif c == 0x22:
            inside = not inside
            out.append(c)
            continue
        if inside or c not in WS:
            out.append(c)
    if inside:
        return None
    return bytes(out)


def decode(words, strs, doc):
    """The Python value a tape describes (numbers 'R' through Python's float), checking
    the links between opens and closes on the way."""
    assert words[0] >> 56 == ord("r") and words[-1] == ord("r") << 56
    assert words[0] & ((1 << 56) - 1) == len(words) - 1

    def string(off):
        n = int.from_bytes(strs[off:off + 4], "little")
        assert strs[off + 4 + n] == 0
        return strs[off + 4:off + 4 + n].decode("utf-8", "surrogatepass")

    def val(i):
        w = words[i]
        kind, pay = chr(w >> 56), w & ((1 << 56) - 1)
        if kind in "{[":
            end = pay & 0xFFFFFFFF
            close = words[end - 1]
            assert chr(close >> 56) == chr(ord(kind) + 2) and close & 0xFFFFFFFF == i
            items, j = [], i + 1
            while j < end - 1:
                if kind == "{":
                    k = string(words[j] & ((1 << 56) - 1))
                    v, j = val(j + 1)
                    items.append((k, v))
                else:
                    v, j = val(j)
                    items.append(v)
            assert pay >> 32 == min(len(items), 0xFFFFFF)
            return (dict(items) if kind == "{" else items), end
        if kind == '"':
            return string(pay), i + 1
        if kind == "l":
            v = words[i + 1]
            return (v - (1 << 64) if v >> 63 else v), i + 2
        if kind == "u":
            return words[i + 1], i + 2
        if kind == "d":
            return struct.unpack("<d", struct.pack("<Q", words[i + 1]))[0], i + 2
        if kind == "R":
            return float(doc[pay:pay + words[i + 1]]), i + 2
        return {"t": True, "f": False, "n": None}[kind], i + 1

    v, j = val(1)
    assert j == len(words) - 1
    return v


def python_value(b):
    """Python's json module on `b`: what the tape must decode to (big integers and
    fractions as floats, as `decode` reads 'R')."""
    def num(s):
        return float(s)
    return json.loads(b.decode("utf-8", "surrogatepass"), parse_float=num,
                      parse_int=lambda s: int(s) if -(1 << 63) <= int(s) < (1 << 64) else float(s))
