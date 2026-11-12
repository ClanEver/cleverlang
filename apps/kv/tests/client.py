#!/usr/bin/env python3
"""A RESP2 client for apps/kv/test.sh: sends commands to 127.0.0.1:PORT, one at a time and
then pipelined in pieces of a few bytes, and checks the replies. Exit 0 when all match."""
import socket, sys

def enc(*args):
    out = b"*%d\r\n" % len(args)
    for a in args:
        a = a if isinstance(a, bytes) else str(a).encode()
        out += b"$%d\r\n%s\r\n" % (len(a), a)
    return out

def read_reply(f):
    line = f.readline()
    t, rest = line[:1], line[1:-2]
    if t in (b"+", b"-", b":"):
        return line[:-2]
    if t == b"$":
        n = int(rest)
        if n < 0:
            return None
        data = f.read(n + 2)
        return data[:-2]
    if t == b"*":
        n = int(rest)
        return None if n < 0 else [read_reply(f) for _ in range(n)]
    raise ValueError(line)

def aof(port, mode):
    """`aof-write`: data for the append-only file; `aof-read`: the same data, replayed."""
    s = socket.create_connection(("127.0.0.1", port))
    f = s.makefile("rb")
    if mode == "aof-write":
        for args in [("SET", "a", "1"), ("INCR", "a"), ("RPUSH", "l", "x", "y"), ("LPOP", "l"),
                     ("SET", "gone", "1"), ("DEL", "gone"), ("SET", "t", "v", "EX", "1000")]:
            s.sendall(enc(*args))
            read_reply(f)
        return 0
    want = [(("GET", "a"), b"2"), (("LRANGE", "l", "0", "-1"), [b"y"]), (("EXISTS", "gone"), b":0"),
            (("GET", "t"), b"v"), (("DBSIZE",), b":3")]
    bad = 0
    for args, w in want:
        s.sendall(enc(*args))
        got = read_reply(f)
        if got != w:
            print("kv client: after replay %r gave %r" % (args, got))
            bad += 1
    return bad

def main():
    port = int(sys.argv[1])
    if len(sys.argv) > 2:
        sys.exit(1 if aof(port, sys.argv[2]) else 0)
    s = socket.create_connection(("127.0.0.1", port))
    f = s.makefile("rb")
    big = bytes(range(256)) * 4096                       # 1 MiB, every byte value
    cases = [
        (("PING",), b"+PONG"),
        (("SET", "k", "v"), b"+OK"),
        (("GET", "k"), b"v"),
        (("SET", "big", big), b"+OK"),
        (("STRLEN", "big"), b":%d" % len(big)),
        (("GET", "big"), big),
        (("INCR", "ctr"), b":1"),
        (("RPUSH", "l", "a", "b"), b":2"),
        (("LRANGE", "l", "0", "-1"), [b"a", b"b"]),
        (("DEL", "k", "big", "l"), b":3"),
        (("DBSIZE",), b":1"),
    ]
    bad = 0
    for args, want in cases:
        s.sendall(enc(*args))
        got = read_reply(f)
        if got != want:
            print("kv client: %r gave %r" % (args[0], got if len(repr(got)) < 200 else repr(got)[:200]))
            bad += 1
    # 1000 commands pipelined, sent a few bytes at a time
    blob = b"".join(enc("INCR", "p") for _ in range(1000))
    for i in range(0, len(blob), 7):
        s.sendall(blob[i:i + 7])
    for i in range(1000):
        got = read_reply(f)
        if got != b":%d" % (i + 1):
            print("kv client: pipelined INCR %d gave %r" % (i, got))
            bad += 1
            break
    s.sendall(enc("FLUSHALL"))
    read_reply(f)
    s.close()
    sys.exit(1 if bad else 0)

main()
