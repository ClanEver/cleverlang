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

def shards(port):
    """`shards`: commands over many keys (so over every shard of a sharded server), checked
    against a Python model: pipelined batches whose replies must come back in order, the
    multi-key commands, KEYS, SCAN, DBSIZE, QUIT behind waiting replies, and clients that
    leave with replies in flight."""
    import random
    rnd = random.Random(7)
    bad = 0
    def conn():
        s = socket.create_connection(("127.0.0.1", port))
        return s, s.makefile("rb")
    s, f = conn()
    s.sendall(enc("FLUSHALL")); read_reply(f)
    model = {}
    keys = ["key:%d" % i for i in range(300)]
    for rnd_batch in range(40):
        cmds, want = [], []
        for _ in range(rnd.randrange(1, 60)):
            k = rnd.choice(keys)
            op = rnd.randrange(8)
            if op == 0:
                v = "v%d" % rnd.randrange(1000)
                cmds.append(("SET", k, v)); want.append(b"+OK"); model[k] = v.encode()
            elif op == 1:
                cmds.append(("GET", k)); want.append(model.get(k))
            elif op == 2:
                ks = rnd.sample(keys, rnd.randrange(1, 12))
                cmds.append(("MGET",) + tuple(ks)); want.append([model.get(x) for x in ks])
            elif op == 3:
                ks = rnd.sample(keys, rnd.randrange(1, 6))
                args = []
                for x in ks:
                    v = "m%d" % rnd.randrange(1000); args += [x, v]; model[x] = v.encode()
                cmds.append(("MSET",) + tuple(args)); want.append(b"+OK")
            elif op == 4:
                ks = rnd.sample(keys, rnd.randrange(1, 6))
                n = sum(1 for x in ks if x in model)
                for x in ks: model.pop(x, None)
                cmds.append(("DEL",) + tuple(ks)); want.append(b":%d" % n)
            elif op == 5:
                ks = [rnd.choice(keys) for _ in range(rnd.randrange(1, 6))]
                cmds.append(("EXISTS",) + tuple(ks)); want.append(b":%d" % sum(1 for x in ks if x in model))
            elif op == 6:
                cmds.append(("DBSIZE",)); want.append(b":%d" % len(model))
            else:
                cmds.append(("PING",)); want.append(b"+PONG")
        s.sendall(b"".join(enc(*c) for c in cmds))
        for c, w in zip(cmds, want):
            got = read_reply(f)
            if got != w:
                print("kv client (shards): %r gave %r, want %r" % (c[:4], got, w)); bad += 1
                return bad
    s.sendall(enc("KEYS", "key:1*"))
    got = sorted(read_reply(f)); w = sorted(k.encode() for k in model if k.startswith("key:1"))
    if got != w: print("kv client (shards): KEYS gave %d keys, want %d" % (len(got), len(w))); bad += 1
    seen, cur, rounds = [], b"0", 0
    while True:
        s.sendall(enc("SCAN", cur, "COUNT", "7")); cur, ks = read_reply(f); seen += ks; rounds += 1
        if cur == b"0" or rounds > 10000: break
    if sorted(set(seen)) != sorted(k.encode() for k in model):
        print("kv client (shards): SCAN saw %d keys, want %d" % (len(set(seen)), len(model))); bad += 1
    # QUIT behind replies from other shards: every reply before it, then the close
    s.sendall(b"".join(enc("GET", k) for k in keys[:50]) + enc("QUIT") + enc("GET", keys[0]))
    for k in keys[:50]:
        got = read_reply(f)
        if got != model.get(k): print("kv client (shards): GET before QUIT gave %r" % got); bad += 1; break
    if read_reply(f) != b"+OK": print("kv client (shards): no +OK for QUIT"); bad += 1
    if f.read(1) != b"": print("kv client (shards): open after QUIT"); bad += 1
    # clients that leave with replies in flight, then new clients on the reused handles
    for _ in range(20):
        t, _ = conn()
        t.sendall(b"".join(enc("MGET", *keys[i:i + 9]) for i in range(0, 270, 9)))
        t.close()
    s, f = conn()
    for k in keys[:30]:
        s.sendall(enc("GET", k))
        if read_reply(f) != model.get(k): print("kv client (shards): a new client got a stale reply"); bad += 1; break
    s.sendall(enc("FLUSHALL")); read_reply(f)
    s.sendall(enc("DBSIZE"))
    if read_reply(f) != b":0": print("kv client (shards): FLUSHALL left keys"); bad += 1
    return bad

def main():
    port = int(sys.argv[1])
    if len(sys.argv) > 2 and sys.argv[2] == "shards":
        sys.exit(1 if shards(port) else 0)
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
