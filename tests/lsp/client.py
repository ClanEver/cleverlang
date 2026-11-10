#!/usr/bin/env python3
"""Scripted LSP session against `clever lsp` (SPEC-v3 §7.6).

  python3 tests/lsp/client.py CLEVER SESSION.json > transcript.jsonl

SESSION is a JSON list of steps. A step is a message to send, with two conveniences:
"text_of": PATH puts the content of PATH (relative to the repository) into
params.textDocument.text, and "$URI(PATH)" anywhere in a string is replaced by the file URI
of the repository path PATH. Requests get ids 1, 2, ... in order. The client frames each
message with Content-Length, reads every message the server sends until the response to the
last request (and the diagnostics of the last notification), and prints one line per
received message: the JSON with sorted keys, with the repository root replaced by "$ROOT"
so the transcript does not depend on where the repository is.
"""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def uri(rel):
    return "file://" + os.path.join(ROOT, rel)


def subst(x):
    if isinstance(x, str):
        while "$URI(" in x:
            a = x.index("$URI(")
            b = x.index(")", a)
            x = x[:a] + uri(x[a + 5:b]) + x[b + 1:]
        return x
    if isinstance(x, list):
        return [subst(v) for v in x]
    if isinstance(x, dict):
        return {k: subst(v) for k, v in x.items()}
    return x


def send(p, msg):
    body = json.dumps(msg).encode()
    p.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
    p.stdin.flush()


def recv(p):
    n = None
    while True:
        line = p.stdout.readline()
        if not line:
            return None
        line = line.strip()
        if not line:
            break
        if line.lower().startswith(b"content-length:"):
            n = int(line.split(b":")[1])
    return json.loads(p.stdout.read(n))


def show(msg):
    s = json.dumps(msg, sort_keys=True, ensure_ascii=False)
    print(s.replace("file://" + ROOT, "file://$ROOT"))


def main(clever, session):
    steps = json.load(open(session))
    p = subprocess.Popen([clever, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    next_id = 1
    for step in steps:
        step = subst(step)
        if "text_of" in step:
            path = step.pop("text_of")
            step["params"]["textDocument"]["text"] = open(os.path.join(ROOT, path)).read()
        msg = {"jsonrpc": "2.0", **step}
        is_request = step.get("request", True) and step["method"] not in (
            "initialized", "exit") and not step["method"].startswith("textDocument/did")
        msg.pop("request", None)
        if is_request:
            msg["id"] = next_id
            next_id += 1
        send(p, msg)
        if step["method"] == "exit":
            break
        if is_request:
            while True:
                r = recv(p)
                if r is None:
                    sys.exit("server closed the connection")
                show(r)
                if r.get("id") == msg["id"]:
                    break
        elif step["method"].startswith("textDocument/did"):
            show(recv(p))  # its publishDiagnostics
    p.stdin.close()
    code = p.wait(timeout=60)
    print(json.dumps({"exit": code}))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
