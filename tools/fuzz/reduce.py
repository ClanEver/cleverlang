#!/usr/bin/env python3
"""Minimise a failing fuzz seed to a small program that still shows the same mismatch.

    python3 tools/fuzz/reduce.py SEED KIND [--call I] [-o out.clv]

KIND is a mismatch kind from the fuzz report (`c2-vs-interp`, `interp-vs-model`,
`error:clang c0`, ...). The reducer regenerates the seed's AST and greedily applies
shrinking steps, keeping a step when the reduced program still compiles (unless KIND is a
compile error) and still shows KIND on the chosen call:

* drop functions, records and consts, statements, `else` branches;
* inline the body of an `if` / `for` / `when` statement;
* replace an expression by a literal (0, 1, false, true) or by a same-typed child;
* drop unused parameters of the exported entry point.

For `*-vs-interp` kinds the interpreter result is also required to equal the model's (so
the reduced program does not drift into a different disagreement). The result is printed
with the call and every target's outcome.
"""
import argparse
import copy
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import backends  # noqa: E402
import clvast as A  # noqa: E402
import gen  # noqa: E402

STMT_TYPES = (A.Let, A.Assign, A.For, A.IfS, A.WhenS, A.Return, A.ExprS)


# ------------------------------------------------------------------ AST traversal

def holes(prog):
    """Every expression slot as (node, setter) and every statement list, in a fixed order."""
    exprs, lists = [], []

    def visit(obj):
        for a in obj.__slots__:
            v = getattr(obj, a)
            handle(v, lambda nv, o=obj, a=a: setattr(o, a, nv))

    def handle(v, setter):
        if isinstance(v, A.Node):
            exprs.append((v, setter))
            visit(v)
        elif isinstance(v, (A.Place,) + STMT_TYPES):
            visit(v)
        elif isinstance(v, list):
            if v and all(isinstance(x, STMT_TYPES) for x in v):
                lists.append(v)
            for i, x in enumerate(v):
                handle(x, lambda nv, l=v, i=i: l.__setitem__(i, nv))
        elif isinstance(v, tuple) and any(isinstance(x, (A.Node, list)) for x in v):
            for j, x in enumerate(v):
                handle(x, lambda nv, v=v, j=j, s=setter: s(v[:j] + (nv,) + v[j + 1:]))
    for f in prog.funcs.values():
        if f.ebody is not None:
            handle(f.ebody, lambda nv, f=f: setattr(f, "ebody", nv))
        else:
            if f.body.res is not None:
                pass
            visit(f.body)
            if isinstance(f.body.stmts, list):
                lists.append(f.body.stmts)
    for i, (n, t, e) in enumerate(prog.consts):
        handle(e, lambda nv, i=i: prog.consts.__setitem__(i, prog.consts[i][:2] + (nv,)))
    return exprs, lists


def mentions(prog, name):
    src = A.Printer(prog).program()
    return re.search(r"\b" + re.escape(name) + r"\b", src) is not None


# ------------------------------------------------------------------ predicate

class Reducer:
    def __init__(self, seed, kind, call_idx, fails=None):
        fails = fails or os.path.join(backends.ROOT, "out", "fuzz", "fail")
        pkl = os.path.join(fails, str(seed), "case.pkl")
        if os.path.exists(pkl):
            import pickle
            with open(pkl, "rb") as fh:
                case = pickle.load(fh)
        else:
            case = gen.generate(seed)
        self.prog = case.prog
        self.kind = kind
        fn, args, _ = case.calls[call_idx]
        self.fn = fn
        # Case.calls holds argument *text* (`5`, `true`); the model needs values
        self.args = [a if not isinstance(a, str) else
                     (a == "true") if a in ("true", "false") else int(a, 0) for a in args]
        self.targets = self.targets_for(kind)
        self.tmp = tempfile.mkdtemp(prefix="clvreduce")
        self.key = None
        self.tests = 0
        ok, info = self.test(self.prog, self.args)
        if not ok:
            raise SystemExit(f"seed {seed}: {kind} does not reproduce on call {call_idx} "
                             f"({info})")
        self.key = self.errkey(info)

    @staticmethod
    def targets_for(kind):
        if kind.startswith("error:"):
            stage = kind[6:]
            if stage.startswith("clang"):
                return (stage.split()[1],)
            if stage == "clever wasm" or stage == "node" or stage == "node wasm":
                return ("wasm",)
            if stage == "clever wasm --no-opt" or stage == "node wasmn":
                return ("wasmn",)
            if stage == "clever wasm-llvm" or stage == "node wasm-llvm":
                return ("wasm-llvm",)
            if stage == "clever c":
                return ("c2",)
            if stage == "clever c --no-opt":
                return ("c2n",)
            if stage == "sanitizer":
                return ("interp", "csan")
            return ()
        t = kind.split("-vs-")[0]
        return ("interp",) if t == "interp" else ("interp", t)

    def errkey(self, info):
        if not self.kind.startswith("error:") or info is None:
            return None
        m = re.sub(r"^.*?(error:|p\.clv:\d+:\d+:|p\.clv:)", "", info)
        return re.sub(r"\d+", "N", m)[:60]

    def args_text(self, f, args):
        return [gen.fmt_arg(a) if not isinstance(a, str) else a for a in args]

    def test(self, prog, args):
        """(still failing?, info)"""
        self.tests += 1
        prog = copy.deepcopy(prog)
        try:
            src = A.emit_program(prog)
        except Exception as e:  # noqa: BLE001 - a reduction broke the AST
            return False, f"emit: {e}"
        if self.fn not in prog.funcs:
            return False, "no entry"
        f = prog.funcs[self.fn]
        if len(f.params) != len(args):
            return False, "arity"
        path = os.path.join(self.tmp, "p.clv")
        with open(path, "w") as fh:
            fh.write(src)
        argt = [gen.fmt_arg(a) for a in args]
        calls = [(self.fn, argt)]
        exp = None
        if not self.kind.startswith("error:") or self.kind == "error:sanitizer":
            try:
                exp = [A.Model(prog).run_export(self.fn, args)]
            except (A.ModelError, RecursionError, KeyError, TypeError, IndexError,
                    AttributeError) as e:
                return False, f"model: {e}"
        res = backends.run_all(path, calls, self.targets, self.tmp)
        mm = backends.compare(calls, exp, res)
        if self.kind.startswith("error:"):
            msg = res.errors.get(self.kind[6:])
            if msg is None:
                return False, "no error"
            if self.key is not None and self.errkey(msg) != self.key:
                return False, f"other error: {msg}"
            return True, msg
        kinds = {k for k, *_ in mm}
        if self.kind not in kinds:
            return False, f"kinds {kinds}"
        if self.kind != "interp-vs-model" and "interp-vs-model" in kinds:
            return False, "interp drifted from model"
        if any(k.startswith("error:") for k in kinds):
            return False, f"errors {res.errors}"
        return True, mm

    # -------------------------------------------------------------- steps
    def candidates(self, prog, args):
        """Yield (description, new program, new args) for one round of shrinking."""
        # functions, records, consts
        for name in list(prog.funcs):
            if name == self.fn:
                continue
            q = copy.deepcopy(prog)
            del q.funcs[name]
            q.order.remove(name)
            if not mentions(q, name):
                yield f"drop fun {name}", q, args
        for r in list(prog.rec_order):
            q = copy.deepcopy(prog)
            del q.records[r]
            q.rec_order.remove(r)
            if not mentions(q, r):
                yield f"drop data {r}", q, args
        for i in range(len(prog.consts)):
            q = copy.deepcopy(prog)
            name = q.consts[i][0]
            del q.consts[i]
            if not mentions(q, name):
                yield f"drop const {name}", q, args
        # unused entry parameters
        f = prog.funcs[self.fn]
        for i, (pn, _, _) in enumerate(f.params):
            q = copy.deepcopy(prog)
            q.funcs[self.fn].params.pop(i)
            body = A.Printer(q).func(q.funcs[self.fn])
            if not re.search(r"\b" + re.escape(pn) + r"\b", body.split("{", 1)[-1]
                             if f.ebody is None else body.split("=", 1)[-1]):
                yield f"drop param {pn}", q, args[:i] + args[i + 1:]
        for i, a in enumerate(args):
            # only toward smaller arguments: trying both 0 and 1 for a 0 / 1 argument
            # made the reducer flip it back and forth forever
            for v in (False, 0, 1):
                if type(v) is type(a) and (a > v if type(a) is int else a != v):
                    yield f"arg {i} := {v}", prog, args[:i] + [v] + args[i + 1:]
        # statements
        _, lists = holes(prog)
        for li in range(len(lists)):
            for si in range(len(lists[li])):
                for mode in ("drop", "inline", "noelse"):
                    q = copy.deepcopy(prog)
                    _, ql = holes(q)
                    lst = ql[li]
                    if si >= len(lst):
                        continue
                    s = lst[si]
                    if mode == "drop":
                        del lst[si]
                    elif mode == "inline":
                        if isinstance(s, A.IfS):
                            lst[si:si + 1] = s.t
                        elif isinstance(s, A.WhenS):
                            lst[si:si + 1] = s.arms[0][1]
                        else:
                            continue
                    else:
                        if isinstance(s, A.IfS) and s.e is not None:
                            s.e = None
                        elif isinstance(s, A.WhenS) and len(s.arms) > 1:
                            s.arms = s.arms[:1]
                        else:
                            continue
                    yield f"{mode} stmt {li}.{si}", q, args
        # expressions
        exprs, _ = holes(prog)
        for k in range(len(exprs)):
            node = exprs[k][0]
            reps = []
            t = getattr(node, "ty", None)
            if t == A.BOOL and not isinstance(node, A.BLit):
                reps += [lambda n: A.BLit(False), lambda n: A.BLit(True)]
            elif t is not None and A.is_u(t) and not (isinstance(node, A.Lit) and node.v <= 1):
                reps += [lambda n: A.Lit(n.ty, 0, "dec", True),
                         lambda n: A.Lit(n.ty, 1, "dec", True)]
            for j, ch in enumerate(node.kids()):
                if getattr(ch, "ty", None) == t and not isinstance(ch, A.Block):
                    reps.append(lambda n, j=j: n.kids()[j])
            if isinstance(node, A.If):
                for side in ("t", "e"):
                    reps.append(lambda n, side=side: getattr(n, side).res
                                if getattr(n, side).res is not None and
                                not getattr(n, side).stmts else None)
            if isinstance(node, A.Block) and node.stmts:
                reps.append(lambda n: A.Block([], n.res, n.ty) if n.res is not None else None)
            for rep in reps:
                q = copy.deepcopy(prog)
                qe, _ = holes(q)
                if k >= len(qe):
                    continue
                qn, setter = qe[k]
                nv = rep(qn)
                if nv is None:
                    continue
                setter(nv)
                yield f"expr {k} ({type(node).__name__})", q, args

    def size(self, prog):
        return len(A.Printer(copy.deepcopy(prog)).program())

    def run(self, verbose=True):
        prog, args = self.prog, self.args
        improved = True
        while improved:
            improved = False
            for desc, q, a in self.candidates(prog, args):
                if self.size(q) > self.size(prog) or (q is prog and a == args):
                    continue
                ok, _ = self.test(q, a)
                if ok:
                    if verbose:
                        print(f"  {desc}: {self.size(q)} chars", file=sys.stderr, flush=True)
                    prog, args = q, a
                    improved = True
                    break
        self.prog, self.args = prog, args
        return prog, args


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("seed", type=int)
    ap.add_argument("kind")
    ap.add_argument("--call", type=int, default=None,
                    help="call index (default: the first call showing KIND)")
    ap.add_argument("-o", "--out")
    ap.add_argument("--fails", default=os.path.join(backends.ROOT, "out", "fuzz", "fail"),
                    help="the campaign's fail directory (fuzz.py --out DIR: DIR/fail)")
    o = ap.parse_args(argv)
    call = o.call
    if call is None:
        rep = os.path.join(o.fails, str(o.seed), "report.json")
        mm = json.load(open(rep))["mismatches"]
        idx = [i for k, i, *_ in mm if k == o.kind]
        call = idx[0] if idx and idx[0] is not None else 0
    r = Reducer(o.seed, o.kind, call, o.fails)
    prog, args = r.run()
    src = A.emit_program(copy.deepcopy(prog))
    argt = " ".join(gen.fmt_arg(a) for a in args)
    path = os.path.join(r.tmp, "p.clv")
    with open(path, "w") as fh:
        fh.write(src)
    res = backends.run_all(path, [(r.fn, argt.split())], backends.OPT_TARGETS, r.tmp)
    try:
        model = A.Model(prog).run_export(r.fn, args)
    except Exception as e:  # noqa: BLE001
        model = f"model error {e}"
    report = [f"// >>> {r.fn} {argt}", f"// model : {model}"]
    for t, outs in res.out.items():
        report.append(f"// {t:6}: {outs[0]}")
    for st, msg in res.errors.items():
        report.append(f"// error {st}: {msg[:300]}")
    text = src + "\n" + "\n".join(report) + "\n"
    if o.out:
        with open(o.out, "w") as fh:
            fh.write(text)
    print(text)
    print(f"({r.tests} tests)", file=sys.stderr)


if __name__ == "__main__":
    main(sys.argv[1:])
