"""Expected outputs of the `data` cases of SPEC-v3 §1 (tests/cases/adt_*.clvr): enums,
`Option` / `Result`, smart casts and the Kotlin sugar `?.`, `?:`, `?`, `!!`. Loaded by
tools/gen_case_expects.py, which calls `register`.

Each model mirrors the Clever source operation by operation, in Clever's evaluation order,
and raises `Trap` where the program traps. Enum values are Python tuples `(variant, fields..)`
and are rendered here with SPEC-v3 §0.8 F7 (`E.V`, `E.V(a, b)`, `Some(x)`, `None`, `Ok(x)`,
`Err(e)`). Nothing here is derived from `clever run`.
"""

M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))
UNWRAP = "unwrapped an empty value"


def register(m):
    Trap, OVF = m.Trap, m.OVF
    add, sub, mul = m.add, m.sub, m.mul
    CASE = m.CASE

    def show(enum, v):
        """Render an enum value `(variant, fields..)` of enum `enum` (F7)."""
        name, *fs = v
        pre = name if enum is None else f"{enum}.{name}"
        return pre if not fs else pre + "(" + ", ".join(m.render(f) for f in fs) + ")"

    # ------------------------------------------------------------------ adt_enum

    def mk_err(k):
        if k == 0:
            return ("Short",)
        if k == 1:
            return ("NonCanonical",)
        return ("BadTag", k & M8)

    def code(e):
        if e[0] == "Short":
            return 1
        if e[0] == "NonCanonical":
            return 2
        return add(32, 100, e[1])

    def mk_shape(k, x):
        r = k % 4
        if r == 0:
            return ("Dot",)
        if r == 1:
            return ("Circle", x)
        if r == 2:
            h = add(32, x, 1)          # named arguments: `h` is written first
            return ("Rect", x, h)
        return ("Tri", x & M16, mul(64, x, 3), x % 2 == 0)

    def area(s):
        if s[0] == "Dot":
            return 0
        if s[0] == "Circle":
            return mul(64, mul(64, 3, s[1]), s[1])
        if s[0] == "Rect":
            return mul(64, s[1], s[2])
        _, a, b, c = s
        return add(64, a, b) if c else sub(64, b, a)

    def lazy(k, x):
        s = mk_shape(k, x)
        if s[0] == "Circle":
            return add(32, s[1], M32)
        return 7

    def stmt_when(k, x):
        acc = 10
        s = mk_shape(k, x)
        if s[0] in ("Dot", "Rect"):
            acc = add(32, acc, 1)
        elif s[0] == "Circle":
            acc = add(32, acc, s[1])
        return acc

    def is_tests(k, x):
        s = mk_shape(k, x)
        r = 0
        if s[0] == "Rect":
            r = add(32, r, s[2])
        if s[0] != "Circle":
            return add(32, r, 1000)
        b = s[0] == "Circle"
        return add(32, add(32, r, s[1]), 1 if b else 0)

    def bool_when(b, x):
        if b:
            if x in (0, 1):
                return 10
            if x == 255:
                return 20
            return x
        return 30

    PALLET = {0: "System", 2: "Balances", 9: "Utility", 255: "Max"}
    PCODE = {"System": 1, "Balances": 2, "Utility": 3, "Max": 4}

    def pallet_code(n):
        if n not in PALLET:
            return 1000
        return add(32, mul(32, PCODE[PALLET[n]], 100), n)

    def wide_round(n):
        return n if n in (1, 4000000000) else 0

    def tagged(k, x):
        s = mk_shape(k, x)
        arr = [("Dot",), s, ("Circle", 2)]
        acc = 0
        for a in arr:
            acc = add(64, acc, area(a))
        return add(64, acc, k & M8)

    def show_pallet(n):
        return f"Some(Pallet.{PALLET[n]})" if n in PALLET else "None"

    CASE["adt_enum"] = [
        ("codeOf", lambda k: code(mk_err(k)), [[0], [1], [2], [255], [256], [M32]]),
        ("areaOf", lambda k, x: area(mk_shape(k, x)), [
            [0, 9], [1, 5], [1, M32], [2, 3], [2, M32], [3, 4], [3, 5], [7, 6], [3, M32]]),
        ("lazy", lazy, [[1, 0], [1, 1], [2, 1], [0, 0], [3, M32]]),
        ("stmtWhen", stmt_when, [[0, 5], [1, 5], [2, 5], [3, 5], [1, M32]]),
        ("isTests", is_tests, [[0, 5], [1, 5], [2, 5], [3, 5], [1, M32]]),
        ("boolWhen", bool_when, [[True, 0], [True, 1], [True, 255], [True, 9], [False, 0]]),
        ("eqShapes", lambda a, b, c, d: mk_shape(a, b) == mk_shape(c, d), [
            [0, 1, 4, 2], [0, 1, 1, 1], [1, 3, 1, 3], [1, 3, 1, 4], [2, 3, 6, 3], [2, 3, 2, 4],
            [3, 4, 3, 4], [3, 4, 3, 6], [3, 4, 2, 4]]),
        ("neErr", lambda a, b: mk_err(a) != mk_err(b), [[0, 0], [0, 1], [5, 5], [5, 261], [5, 6]]),
        ("isShort", lambda a: mk_err(a) == ("Short",), [[0], [1], [2]]),
        ("palletCode", pallet_code, [[0], [1], [2], [9], [10], [255]]),
        ("wideRound", wide_round, [[0], [1], [4], [4000000000], [M32]]),
        ("tagged", tagged, [[0, 0], [1, 3], [2, 3], [3, 4], [258, 1]]),
        ("showShape", lambda k, x: show("Shape", mk_shape(k, x)), [[0, 1], [1, 2], [2, 3], [3, 7]]),
        ("showErr", lambda k: show("DecodeError", mk_err(k)), [[0], [1], [300]]),
        ("showPallet", show_pallet, [[2], [1], [255]]),
    ]

    # ------------------------------------------------------------------ adt_option
    # `None` stands for `null`

    TABLE = [5, 6, 7, 8]

    def find(x):
        for i, v in enumerate(TABLE):
            if v == x:
                return i
        return None

    def opt_show(v, f=m.render):
        return "None" if v is None else f"Some({f(v)})"

    def elvis_break(a, b, c):
        s = 0
        for k in (a, b, c):
            i = find(k)
            if i is None:
                break
            s = add(32, add(32, s, i), 1)
        return s

    def elvis_chain(x, y):
        i = find(x)
        if i is not None:
            return i
        j = find(y)
        if j is not None:
            return j
        return add(32, 4000000000, 300000000)

    def outer(k):
        r = k % 3
        if r == 0:
            return None
        if r == 1:
            return (k, None)
        return (k, mul(32, k, 2))

    def chain(k):
        o = outer(k)
        if o is None or o[1] is None:
            return 7
        return o[1]

    def chain_a(k):
        o = outer(k)
        return 7 if o is None else o[0]

    def two_finds(x, y):
        i = find(x)
        if i is None:
            return None
        j = find(y)
        if j is None:
            return None
        return add(32, mul(32, i, 10), j)

    def or_(v, d):
        return d if v is None else v

    def methods_o(x, d):
        o = find(x)
        a = 1 if o is not None else 0
        b = 10 if o is None else 0
        return add(32, add(32, a, b), mul(32, or_(o, d), 100))

    def nested(k):
        # Option<Option<U32>>: 0 -> null, 1 -> Some(null), else Some(Some(k))
        if k == 0:
            return 1
        if k == 1:
            return 2
        return k

    def show_outer(k):
        o = outer(k)
        if o is None:
            return "None"
        inner = "None" if o[1] is None else f"Some(Inner({o[1]}))"
        return f"Some(Outer({o[0]}, {inner}))"

    def bang(v):
        if v is None:
            raise Trap(UNWRAP)
        return v

    def cast_not_null(x):
        o = find(x)
        return mul(32, o, 2) if o is not None else 9

    CASE["adt_option"] = [
        ("findOr", lambda x: or_(find(x), 99), [[5], [8], [1], [M64]]),
        ("findBang", lambda x: bang(find(x)), [[7], [1]]),
        ("elvisReturn", lambda x: 1000 if find(x) is None else add(32, find(x), 1), [[1], [8]]),
        ("elvisBreak", elvis_break, [[5, 6, 7], [5, 6, 9], [9, 6, 7], [8, 1, 8]]),
        ("elvisChain", elvis_chain, [[6, 1], [1, 6], [1, 2], [8, 2]]),
        ("chain", chain, [[0], [1], [2], [5], [2147483648], [2147483650]]),
        ("chainA", chain_a, [[3], [4], [5]]),
        ("safeMethod", lambda k: k > 10, [[3], [11]]),
        ("twoFindsOr", lambda x, y: or_(two_finds(x, y), 77), [[6, 7], [1, 7], [6, 1], [8, 8]]),
        ("castNotNull", cast_not_null, [[6], [1]]),
        ("castElse", lambda x: 1000 if find(x) is None else add(32, find(x), 100), [[6], [1]]),
        ("castAfterReturn", lambda x: 1000 if find(x) is None else add(32, find(x), 200), [[8], [0]]),
        ("castWhen", lambda x: 5000 if find(x) is None else add(32, find(x), 300), [[8], [1]]),
        ("castParam", lambda x: 0 if find(x) is None else add(32, find(x), 1), [[5], [4]]),
        ("methods", methods_o, [[5, 3], [9, 3], [9, 42949673]]),
        ("nested", nested, [[0], [1], [5]]),
        ("eqOpt", lambda x, y: find(x) == find(y), [[5, 5], [5, 6], [1, 2], [1, 6], [6, 1]]),
        ("showFind", lambda x: opt_show(find(x)), [[7], [1]]),
        ("showOuter", show_outer, [[0], [1], [2]]),
    ]

    # ------------------------------------------------------------------ adt_result
    # results are ("Ok", v) / ("Err", e); errors ("Empty",), ("TooLong", n), ("BadDigit", at, d)

    def digits(x, y):
        return [(x >> s) & M8 for s in (0, 8, 16, 24)] + [(y >> s) & M8 for s in (0, 8, 16, 24)]

    def parse(b, n):
        if n == 0:
            return ("Err", ("Empty",))
        if n > 4:
            return ("Err", ("TooLong", n))
        v = 0
        for i in range(n):
            c = b[i]
            if c < 48 or c > 57:
                return ("Err", ("BadDigit", i, c))
            v = add(32, mul(32, v, 10), sub(8, c, 48))
        return ("Ok", v)

    def err_code(e):
        if e[0] == "Empty":
            return 1
        if e[0] == "TooLong":
            return add(32, 2000, e[1])
        return add(32, add(32, 3000, mul(32, e[1], 1000)), e[2])

    def parse_code(x, y, n):
        r = parse(digits(x, y), n)
        return r[1] if r[0] == "Ok" else add(32, 100000, err_code(r[1]))

    def sum_two(x, y, n, mm):
        a = parse(digits(x, 0), n)
        if a[0] == "Err":
            return a
        b = parse(digits(y, 0), mm)
        if b[0] == "Err":
            return b
        return ("Ok", add(32, a[1], b[1]))

    def bang_r(x, n):
        r = parse(digits(x, 0), n)
        if r[0] == "Err":
            raise Trap(UNWRAP)
        return r[1]

    def methods_r(x, n):
        r = parse(digits(x, 0), n)
        a = 1 if r[0] == "Ok" else 0
        b = 10 if r[0] == "Err" else 0
        c = r[1] if r[0] == "Ok" else 5
        return add(32, add(32, a, b), mul(32, c, 100))

    def in_record(x, n):
        r = parse(digits(x, 0), n)
        return add(32, r[1], 3) if r[0] == "Ok" else 0

    def show_err(e):
        return show("ParseError", e)

    def show_parse(x, n):
        r = parse(digits(x, 0), n)
        return f"Ok({r[1]})" if r[0] == "Ok" else f"Err({show_err(r[1])})"

    S1234 = 0x34333231          # "1234"
    S12 = 0x3231                # "12"
    S34 = 0x3433                # "34"
    SBAD = 0x34303A31           # "1:04": a bad digit at index 1

    CASE["adt_result"] = [
        ("parseCode", parse_code, [[S1234, 0, 4], [S1234, 0, 0], [S1234, 0, 5], [S1234, 0, 3],
                                   [SBAD, 0, 4], [SBAD, 0, 1], [S1234, M32, 8], [0x39393939, 0, 4]]),
        ("sumTwoCode", lambda x, y, n, mm: (lambda r: r[1] if r[0] == "Ok" else 4000000000)(
            sum_two(x, y, n, mm)), [[S12, S34, 2, 2], [S12, S34, 2, 0], [S12, SBAD, 0, 4],
                                     [S12, SBAD, 2, 4]]),
        ("bang", bang_r, [[S12, 2], [S12, 0]]),
        ("methods", methods_r, [[S12, 2], [0, 2]]),
        ("inRecord", in_record, [[S12, 2], [S12, 9]]),
        ("eqRes", lambda x, n, y, mm: parse(digits(x, 0), n) == parse(digits(y, 0), mm),
         [[S12, 2, S12, 2], [S12, 2, S34, 2], [0, 0, 1, 0], [0, 5, 0, 6], [0, 5, 0, 5],
          [SBAD, 4, SBAD, 3], [S12, 2, 0, 0]]),
        ("showParse", show_parse, [[S12, 2], [S12, 7], [65, 1], [1, 0]]),
    ]

    # ------------------------------------------------------------------ adt_sugar
    # one model per pair: the sugar and its definition must agree

    def opt3(k):
        return None if k % 2 == 0 else mul(32, k, 3)

    def opt_p(k):
        return None if k % 3 == 0 else (k, add(32, k, 1))

    def res(k):
        return ("Err", sub(32, k, 100) & M8) if k > 100 else ("Ok", add(32, k, 1))

    def elvis(k, d):
        o = opt3(k)
        return o if o is not None else mul(32, d, 2)

    def safe(k):
        o = opt_p(k)
        return None if o is None else o[1]

    def try_f(k, j):
        a = res(k)
        if a[0] == "Err":
            return add(32, 1000000, a[1])
        b = res(j)
        if b[0] == "Err":
            return add(32, 1000000, b[1])
        return mul(32, a[1], b[1])

    def bang_s(k):
        return bang(opt3(k))

    def hand_bang(k):
        o = opt3(k)
        return 0 if o is None else o

    elvis_args = [[3, 4], [4, 4], [2, M32], [1431655765, 0], [1431655766, 1]]
    safe_args = [[0], [1], [2], [M32 - 1], [M32]]
    try_args = [[5, 6], [101, 300], [5, 300], [356, 5], [99, 65535], [65535, 99]]
    CASE["adt_sugar"] = [
        ("sugarElvis", elvis, elvis_args), ("handElvis", elvis, elvis_args),
        ("sugarSafe", lambda k: opt_show(safe(k)), [[3], [4]]),
        ("handSafe", lambda k: opt_show(safe(k)), [[3], [4]]),
        ("sugarSafeOr", lambda k: or_(safe(k), 0), safe_args),
        ("handSafeOr", lambda k: or_(safe(k), 0), safe_args),
        ("sugarTryF", try_f, try_args), ("handTryF", try_f, try_args),
        ("sugarBang", bang_s, [[2], [3], [M32]]), ("handBang", hand_bang, [[2], [3], [M32]]),
    ]

    # ------------------------------------------------------------------ adt_tagwidth

    def payload(k, last):
        if k == 0:
            return 7
        if k == 1:
            return 1
        return k

    CASE["adt_tagwidth"] = [
        ("round256", lambda n: n, [[0], [1], [254], [255]]),
        ("round257", lambda n: n if n < 257 else 100000, [[0], [255], [256], [257], [M16]]),
        ("last257", lambda n: n == 256, [[256], [0], [255], [257]]),
        ("payload256", lambda k: payload(k, 255), [[0], [1], [2], [M64]]),
        ("payload257", lambda k: payload(k, 256), [[0], [1], [2], [M64]]),
        ("show257", lambda n: f"Some(U257.V{n})" if n < 257 else "None", [[0], [256], [257]]),
        ("showP257", lambda k: "P257.V0" if k == 0 else "P257.V255" if k == 1 else f"P257.P({k})",
         [[0], [1], [M64]]),
    ]

    # ------------------------------------------------------------------ adt_named

    BASE = 7

    def mix(a, b=None, c=None):
        # written arguments first (the caller evaluates them), then the defaults in order
        if b is None:
            b = add(32, a, 1)
        if c is None:
            c = BASE
        return add(32, add(32, mul(32, a, 100), mul(32, b, 10)), c)

    class Counter:
        def __init__(self):
            self.n = 0

        def tick(self, k):
            self.n = add(32, self.n, 1)
            return add(32, mul(32, self.n, 10), k)

    def three(x, y, z):
        return add(32, add(32, mul(32, x, 1000000), mul(32, y, 1000)), z)

    def order(k, written):
        # `written` lists the parameters in the order the call writes them
        c = Counter()
        vals = {}
        for name in written:
            vals[name] = c.tick(k)
        return add(32, three(vals["x"], vals["y"], vals["z"]), c.n)

    def order_default(k):
        c = Counter()
        cc = c.tick(k)
        a = c.tick(k)
        return add(32, mix(a, c=cc), c.n)

    def inc(a, b=None):
        return add(32, a, 1) if b is None else b

    def sum_from(xs, frm=0, scale=None):
        if scale is None:
            scale = add(32, frm, 1)
        s = 0
        for i in range(frm, 4):
            s = add(32, s, xs[i])
        return mul(32, s, scale)

    def borrow_defaults(a, frm):
        xs = [a, 1, 2, 3]
        return add(32, mul(32, sum_from(xs), 1000), sum_from(xs, frm))

    def account(free, reserved=0, nonce=None):
        return ("Account", free, reserved, free % 10 if nonce is None else nonce)

    def total(acc):
        _, f, r, n = acc
        return add(64, add(64, f, mul(64, r, 1000)), mul(64, n, 1000000))

    small = [[0], [5], [99], [42949672]]
    # ------------------------------------------------------------------ adt_variant_defaults

    def vd_area(shape, a=None, b=None):
        if shape == "Rect":
            return mul(32, a, b)
        return add(32, mul(32, a, 100), b)

    def vd_ring(r=None, t=None):
        if r is None:
            r = 9
        if t is None:
            t = r // 3
        return vd_area("Ring", r, t)

    CASE["adt_variant_defaults"] = [
        ("square", lambda w: vd_area("Rect", w, w), [[0], [7], [65535], [65536]]),
        ("rect", lambda w, h: vd_area("Rect", w, h), [[3, 4], [0, M32], [65536, 65536]]),
        ("rectNamed", lambda w, h: vd_area("Rect", w, h), [[3, 4], [2, M32]]),
        ("ringDefault", lambda: vd_ring(), [[]]),
        ("ringR", lambda r: vd_ring(r), [[0], [10], [42949672], [42949673]]),
        ("ringT", lambda t: vd_ring(t=t), [[0], [5], [M32 - 900], [M32 - 899]]),
    ]

    CASE["adt_named"] = [
        ("defaultsAll", lambda a: mix(a), small + [[42949673], [M32]]),
        ("defaultsLast", lambda a: mix(a, c=2), small + [[M32]]),
        ("defaultsMid", lambda a, b: mix(a, b), [[1, 2], [3, 0], [5, 429496729], [0, M32]]),
        ("namedFirst", lambda a: mix(a, c=1), small),
        ("orderXYZ", lambda k: order(k, "xyz"), [[0], [1], [9]]),
        ("orderZYX", lambda k: order(k, "zyx"), [[0], [1], [9]]),
        ("orderYXZ", lambda k: order(k, "xzy"), [[0], [1], [9]]),
        ("orderDefault", order_default, [[0], [2], [M32]]),
        ("defaultTraps", lambda a: inc(a), [[0], [M32 - 1], [M32]]),
        ("defaultGiven", lambda a: inc(a, 0), [[0], [M32]]),
        ("borrowDefaults", borrow_defaults, [[9, 2], [0, 0], [5, 3], [7, 4], [M32, 1], [M32, 0]]),
        ("recordDefaults", lambda f: total(account(f)), [[0], [123], [M64]]),
        ("recordNamed", lambda f, r: total(account(f, reserved=r)), [[5, 6], [0, 0], [M64, 1]]),
        ("recordShow", lambda f: account(f, nonce=1), [[4], [M64]]),
    ]

    # ------------------------------------------------------------------ adt_ext

    def i32(x):
        return x - (1 << 32) if x >= 1 << 31 else x

    def clamp_to(x, hi=100):
        return hi if x > hi else x

    def arr(a, k):
        xs = [a, 1, 2, 3]
        before = 0
        for x in xs:
            before = add(32, before, x)
        xs = [add(32, x, k) for x in xs]
        after = 0
        for x in xs:
            after = add(32, after, x)
        return add(32, mul(32, before, 100000), after)

    def point(x, y):
        norm1 = add(64, x, y)
        scaled = add(64, mul(64, x, 1000), y)
        moved = add(64, add(64, x, 1), add(64, y, 1))
        return add(64, add(64, mul(64, norm1, 1000000), scaled), moved)

    def counter(a, b):
        n, hits = 0, 0
        for k in (a, b):
            n, hits = add(32, n, k), add(32, hits, 1)
        return ("Counter", n, hits)

    def mk_op(k):
        return ("Neg",) if k == 0 else ("Add", k) if k % 2 == 0 else ("Mul", k)

    def apply_op(o, x):
        if o[0] == "Add":
            return add(32, x, o[1])
        if o[0] == "Mul":
            return mul(32, x, o[1])
        return sub(32, 0, x)

    def op_unit(k):
        o = mk_op(k)
        return (o[0] == "Add" and o[1] == 0) or (o[0] == "Mul" and o[1] == 1)

    CASE["adt_ext"] = [
        ("pow2", lambda x: x != 0 and x & (x - 1) == 0, [[0], [1], [64], [65], [1 << 63], [M64]]),
        ("clamp", lambda x: add(64, mul(64, clamp_to(x), 1000), clamp_to(x, 7)),
         [[0], [5], [50], [100], [101], [M64]]),
        ("sign", lambda x: -1 if x < 0 else 0 if x == 0 else 1,
         [[-5], [0], [3], [-2147483648], [2147483647]]),
        ("bits", lambda a, b: int(a) * 2 + int(b),
         [[False, False], [False, True], [True, False], [True, True]]),
        ("arr", arr, [[4, 1], [0, 0], [M32 - 6, 0], [M32 - 6, 1], [5, M32]]),
        ("point", point, [[3, 4], [0, 0], [M64, 0], [1 << 40, 7]]),
        ("pointShow", lambda x, y: ("Point", add(64, x, 2), add(64, y, 5)),
         [[1, 1], [M64 - 2, 0], [M64 - 1, 0]]),
        ("counter", counter, [[3, 4], [0, 0], [M32, 1]]),
        ("op", lambda k, x: apply_op(mk_op(k), x),
         [[0, 0], [0, 5], [2, 5], [3, 5], [2, M32], [3, 1431655766]]),
        ("opUnit", op_unit, [[0], [1], [2], [3]]),
    ]

    # ------------------------------------------------------------------ adt_value

    PRE = "precondition failed"

    def percent(v):
        if not v <= 100:
            raise Trap(PRE)
        return v

    def p_of(v, x):
        return mul(64, x, v) // 100

    def slot_read(i, k):
        if not i < 8:
            raise Trap(PRE)
        return add(32, 10 + i, k)

    def fee(rate, mn, x):
        c = p_of(percent(rate), x)
        return mn if c < mn else c

    def pay(k):
        return ("Fixed", k) if k > 100 else ("Share", percent(k))

    def pay_of(k, x):
        p = pay(k)
        return p[1] if p[0] == "Fixed" else p_of(p[1], x)

    CASE["adt_value"] = [
        ("percentOf", lambda p, x: p_of(percent(p), x),
         [[50, 7], [0, 9], [100, M64], [101, 1], [M32, 0], [1, 1 << 60]]),
        ("percentShow", lambda p: ("Percent", percent(p)), [[0], [100], [101]]),
        ("percentCopy", lambda p, q: (percent(p), ("Percent", percent(q)))[1],
         [[5, 6], [5, 101], [101, 5], [0, 100]]),
        ("slotRead", slot_read, [[0, 0], [7, 1], [8, 1], [M32, 0], [3, M32]]),
        ("ids", lambda a, b: a == b, [[1, 1], [1, 2], [255, 255]]),
        ("idsNe", lambda a, b: a != b, [[1, 1], [1, 2]]),
        ("amounts", lambda a, b: ("Amount", add(64, a, b)), [[3, 4], [M64, 0], [M64, 1]]),
        ("fee", fee, [[10, 5, 1000], [10, 500, 1000], [101, 0, 0], [100, 0, M64]]),
        ("feeEq", lambda a, b: percent(a) == percent(b), [[1, 1], [1, 2], [101, 1], [1, 101]]),
        ("payOf", pay_of, [[200, 5], [50, 10], [100, 7], [101, 7]]),
        ("payEq", lambda a, b: pay(a) == pay(b), [[3, 3], [200, 3], [200, 200], [101, 101], [3, 4]]),
    ]

    # ------------------------------------------------------------------ adt_copy

    def mk_msg(k):
        if k == 0:
            return ("Ping",)
        return ("Data", k & M8, mul(32, k, 2), k % 2 == 0)

    def msg_show(m):
        return show("Msg", m)

    def retag(k, t):
        m = mk_msg(k)
        return m if m[0] == "Ping" else ("Data", t, m[2], m[3])

    def reorder(k):
        m = mk_msg(k)
        if m[0] == "Data":
            last = 1 == 1            # first tick: n = 1
            ln = mul(32, 2, 100)     # second tick: n = 2
            return ("Data", m[1], ln, last)
        return m

    def bigger(k):
        m = mk_msg(k)
        return 0 if m[0] != "Data" else add(32, m[2], 1)

    CASE["adt_copy"] = [
        ("retag", lambda k, t: msg_show(retag(k, t)), [[0, 1], [3, 9], [256, 255], [2147483648, 0]]),
        ("reorder", lambda k: msg_show(reorder(k)), [[0], [4], [7]]),
        ("bigger", bigger, [[0], [5], [2147483647], [2147483648]]),
    ]

    # ------------------------------------------------------------------ adt_boundary
    # Arguments are written in the `clever run` syntax; the C and wasm harnesses lay them
    # out with tools/clvsig.py (SPEC-v3 §1.3). Shapes are ("Circle", r) | ("Rect", w, h,
    # filled) | ("Empty",).

    BND = "invalid value at a boundary"

    def shape_area(s):
        if s[0] == "Circle":
            return mul(64, mul(64, 3, s[1]), s[1])
        if s[0] == "Rect":
            return mul(64, s[1], s[2]) if s[3] else 0
        return 1

    def shape_ref(s):
        if s[0] == "Circle":
            return s[1]
        if s[0] == "Rect":
            return add(64, s[1], s[2])
        return 7

    def mk_shape_b(k):
        if k == 0:
            return ("Empty",)
        if k % 2 == 1:
            return ("Circle", k)
        return ("Rect", k, add(32, k, 1), k % 4 == 0)

    def grow(s, by):
        if s[0] == "Circle":
            n = ("Circle", add(32, s[1], by))
        elif s[0] == "Rect":
            n = ("Rect", add(32, s[1], by), s[2], s[3])
        else:
            n = ("Circle", by)
        return m.Out(None, ("s", show("Shape", n)))

    PALLETS = {0: "System", 2: "Balances", 9: "Utility"}

    def opt_add(a, b):
        return "None" if a is None else f"Some({add(32, a, b)})"

    def percent_b(v):
        if not v <= 100:
            raise Trap(BND)
        return v

    def fee_of(rate, mn, x):
        c = mul(64, x, percent_b(rate)) // 100
        return mn if c < mn else c

    def slot(i, k):
        if not i < 4:
            raise Trap(BND)
        return add(32, (i + 1) * 10, k)

    shapes = [("Circle(2)", ("Circle", 2)), ("Circle(4294967295)", ("Circle", M32)),
              ("Rect(2,3,true)", ("Rect", 2, 3, True)), ("Rect(2,3,false)", ("Rect", 2, 3, False)),
              ("Rect(4294967295,4294967295,true)", ("Rect", M32, M32, True)), ("Empty", ("Empty",))]
    entries = [
        ("area", shape_area, [["Shape." + t] for t, _ in shapes], [[v] for _, v in shapes]),
        ("areaRef", shape_ref, [["Shape." + t] for t, _ in shapes], [[v] for _, v in shapes]),
        ("mkShape", lambda k: show("Shape", mk_shape_b(k)), [[0], [3], [4], [6], [M32]]),
        ("grow", grow, [["Shape.Circle(1)", 2], ["Shape.Rect(1,2,false)", 5], ["Shape.Empty", 9],
                        ["Shape.Circle(4294967295)", 1]],
         [[("Circle", 1), 2], [("Rect", 1, 2, False), 5], [("Empty",), 9], [("Circle", M32), 1]]),
        ("pallet", lambda d: d, [["Pallet." + n] for n in PALLETS.values()], [[d] for d in PALLETS]),
        ("palletOf", lambda n: f"Some(Pallet.{PALLETS[n]})" if n in PALLETS else "None",
         [[0], [1], [2], [9], [10], [255]]),
        ("optAdd", opt_add, [["Some(4)", 5], ["None", 5], ["Some(4294967295)", 1]],
         [[4, 5], [None, 5], [M32, 1]]),
        ("resFlat", lambda r: r[1] if r[0] == "Ok" else add(64, 1000000, r[1]),
         [["Ok(7)"], ["Err(3)"], ["Ok(18446744073709551615)"], ["Err(255)"]],
         [[("Ok", 7)], [("Err", 3)], [("Ok", M64)], [("Err", 255)]]),
        ("resMk", lambda k: f"Ok({k})" if k > 255 else f"Err({k & M8})", [[0], [255], [256], [M64]]),
        ("pct", lambda p, x: mul(64, x, percent_b(p)) // 100,
         [["Percent(50)", 9], ["Percent(100)", M64], ["Percent(101)", 9], ["Percent(4294967295)", 0]],
         [[50, 9], [100, M64], [101, 9], [M32, 0]]),
        ("feeOf", fee_of, [["Fee(Percent(10),5)", 1000], ["Fee(Percent(10),500)", 1000],
                           ["Fee(Percent(200),5)", 1000]],
         [[10, 5, 1000], [10, 500, 1000], [200, 5, 1000]]),
        ("mkFee", lambda r: f"Fee(Percent({r}), 5)" if r <= 100 else (_ for _ in ()).throw(
            Trap("precondition failed")), [[7], [100], [101]]),
        ("slot", slot, [["Slot(0)", 0], ["Slot(3)", 1], ["Slot(4)", 1], ["Slot(3)", M32]],
         [[0, 0], [3, 1], [4, 1], [3, M32]]),
    ]

    # entries with separate model arguments: one case per call (the texts are what
    # `clever run` and the harnesses read, the models get the Python values)
    out = []
    for e in entries:
        if len(e) == 3:
            out.append(e)
            continue
        fn, f, texts, vals = e
        for t, v in zip(texts, vals):
            out.append((fn, lambda *_, f=f, v=v: f(*v), [t]))
    CASE["adt_boundary"] = out

    # ------------------------------------------------------------------ adt_vc_facts

    BNDV = "invalid value at a boundary"

    def window(w):
        if not (2 <= w <= 16):
            raise Trap(PRE)
        return w

    def vc_pick(x):
        p = percent(x % 101)
        return add(32, 3 * p, 100 - p)

    def vc_bumped(v, n):
        p = percent(v)
        for _ in range(n):
            p = p + 1 if p < 100 else 0
        return 100 - p

    def vc_direct(p):
        if p > 100:
            raise Trap(BNDV)
        return 100

    vc_entries = [
        ("pick", vc_pick, [[0], [100], [205], [M32]]),
        ("buckets", lambda w: (1 << window(w)) - 1 + (window(w) - 2), [[2], [9], [16], [1], [17], [255]]),
        ("add", lambda v, x: add(32, percent(v), x), [[100, M32 - 100], [100, M32 - 99], [101, 0], [0, M32]]),
        ("bumped", vc_bumped, [[98, 3], [0, 0], [100, 1], [101, 0]]),
    ]
    vc_entries.append(("direct", vc_direct,
                       [["Percent(40)"], ["Percent(100)"], ["Percent(101)"], ["Percent(4294967295)"]],
                       [[40], [100], [101], [M32]]))
    out = []
    for e in vc_entries:
        if len(e) == 3:
            out.append(e)
            continue
        fn, f, texts, vals = e
        for t, v in zip(texts, vals):
            out.append((fn, lambda *_, f=f, v=v: f(*v), [t]))
    CASE["adt_vc_facts"] = out

    # ------------------------------------------------------------------ adt_rec_*
    # (in a function of their own: their helper names stay apart from the cases above)
    def rec_cases():
        # Recursive enums (SPEC-v3 §1.7 D4). Lists are Python lists, trees nested tuples
        # ("Node", left, key, right) | ("Leaf",). The drops are checked by the interpreter on
        # every call (a leak or a double free is an error), not modelled here.
        W64 = 1 << 64

        def q(s):
            return '"' + s + '"'

        def rng(n):
            return list(range(n))

        def lsum(xs):
            s = 0
            for x in reversed(xs):      # `xs.head + sum(xs.tail)`: the innermost add first
                s = add(64, x, s)
            return s

        def show_list(xs):
            out = "List.Nil"
            for x in reversed(xs):
                out = f"List.Cons({x}, {out})"
            return out

        def scale_l(xs, k):
            return [mul(64, x, k) for x in xs]

        def basics(n):
            l = rng(n)
            r = list(reversed(l))
            s = scale_l(r, 3)
            nth = r[1] if len(r) > 1 else 999
            acc = add(64, mul(64, len(l), 1000000), mul(64, lsum(l), 1000))
            return add(64, add(64, acc, lsum(s)), nth)

        def sharing(n):
            l = rng(n)
            a = [100] + l
            b = [200] + l
            c = a + b
            t = add(64, lsum([7] + l), len(l))
            last = b[-1]
            acc = add(64, mul(64, len(c), 1000000), mul(64, lsum(c), 100))
            return add(64, add(64, acc, t), last)

        def compare_l(a, b):
            x, y = rng(a), rng(b)
            return (1 if x == y else 0) + (10 if x < y else 0) + (100 if scale_l(x, 2) > y else 0)

        def matching(n):
            hits = 0
            cur = rng(n)
            for _ in range(n + 1):
                if not cur:
                    hits += 1000
                else:
                    if cur[0] % 2 == 0:
                        hits += 1
                    cur = cur[1:]
            return hits

        CASE["adt_rec_list"] = [
            ("basics", basics, [[0], [1], [5], [100]]),
            ("sharing", sharing, [[0], [1], [4], [50]]),
            ("compare", compare_l, [[3, 3], [3, 4], [4, 3], [0, 0], [0, 2], [5, 2]]),
            ("shown", lambda n: q(show_list(scale_l(rng(n), 5))), [[0], [1], [3]]),
            ("matching", matching, [[0], [1], [7], [30]]),
        ]

        LEAF = ("Leaf",)

        def t_insert(t, x):
            if t == LEAF:
                return ("Node", LEAF, x, LEAF)
            _, l, k, r = t
            if x < k:
                return ("Node", t_insert(l, x), k, r)
            if x > k:
                return ("Node", l, k, t_insert(r, x))
            return t

        def t_contains(t, x):
            while t != LEAF:
                _, l, k, r = t
                if x == k:
                    return True
                t = l if x < k else r
            return False

        def t_size(t):
            return 0 if t == LEAF else t_size(t[1]) + 1 + t_size(t[3])

        def t_height(t):
            return 0 if t == LEAF else 1 + max(t_height(t[1]), t_height(t[3]))

        def t_walk(t, acc):
            if t == LEAF:
                return acc
            return t_walk(t[3], (t_walk(t[1], acc) * 31 + t[2]) % W64)

        def t_build(n, seed):
            t = LEAF
            for i in range(n):
                t = t_insert(t, ((i * seed) % W64 + 7) % W64 % 1009)
            return t

        def t_show(t):
            if t == LEAF:
                return "Tree.Leaf"
            return f"Tree.Node({t_show(t[1])}, {t[2]}, {t_show(t[3])})"

        def bst(n, seed):
            t = t_build(n, seed)
            hits = 1 if t_contains(t, 7) else 0
            acc = add(64, mul(64, t_size(t), 100000000), mul(64, t_height(t), 1000000))
            return add(64, add(64, acc, t_walk(t, 0) % 1000000), hits)

        def same_shape(n):
            a = t_build(n, 13)
            b = t_build(n, 13)
            c = t_insert(b, 2000)
            return (1 if a == b else 0) + (10 if a == c else 0) + mul(64, t_size(c), 100)

        def rose(k, v):
            kids = [rose2(k - 1, v * 10 + i) for i in range(k)] if k > 0 else []
            return (v, kids)

        def rose2(k, v):
            return (v, [(v * 10 + i, []) for i in range(k)])

        def rose_sum(r):
            return r[0] + sum(rose_sum(c) for c in r[1])

        def rose_depth(r):
            return 1 + max([rose_depth(c) for c in r[1]], default=0)

        def roses(k):
            r = rose(k, 1)
            return rose_sum(r) * 100 + rose_depth(r) * 10 + 1

        CASE["adt_rec_tree"] = [
            ("bst", bst, [[0, 1], [1, 5], [10, 13], [300, 97], [1000, 7]]),
            ("sameShape", same_shape, [[0], [1], [20]]),
            ("tiny", lambda: q(t_show(t_insert(t_insert(LEAF, 2), 1))), [[]]),
            ("roses", roses, [[0], [1], [3], [5]]),
        ]

        # expressions: ("Num", v) | ("Var", i) | ("Add", l, r) | ("Mul", l, r) | ("Let", b, body)
        # | ("If0", c, t, e); environments are Python lists, innermost binding first
        def ev(e, env):
            k = e[0]
            if k == "Num":
                return e[1]
            if k == "Var":
                return env[e[1]] if e[1] < len(env) else 0
            if k == "Add":
                a = ev(e[1], env)
                return add(64, a, ev(e[2], env))
            if k == "Mul":
                a = ev(e[1], env)
                return mul(64, a, ev(e[2], env))
            if k == "Let":
                v = ev(e[1], env)
                return ev(e[2], [v] + env)
            return ev(e[2], env) if ev(e[1], env) == 0 else ev(e[3], env)

        def fold(e):
            k = e[0]
            if k in ("Add", "Mul"):
                l, r = fold(e[1]), fold(e[2])
                if l[0] == "Num" and r[0] == "Num":
                    return ("Num", (l[1] + r[1]) % W64 if k == "Add" else (l[1] * r[1]) % W64)
                return (k, l, r)
            if k == "Let":
                return ("Let", fold(e[1]), fold(e[2]))
            if k == "If0":
                return ("If0", fold(e[1]), fold(e[2]), fold(e[3]))
            return e

        def esize(e):
            return 1 + sum(esize(x) for x in e[1:] if isinstance(x, tuple))

        def eshow(e):
            if e[0] in ("Num", "Var"):
                return f"Expr.{e[0]}({e[1]})"
            return f"Expr.{e[0]}(" + ", ".join(eshow(x) for x in e[1:]) + ")"

        def sample(a):
            return ("Let", ("Num", a),
                    ("Mul", ("Add", ("Var", 0), ("Num", 3)),
                     ("Let", ("Mul", ("Var", 0), ("Num", 2)), ("Add", ("Var", 0), ("Var", 0)))))

        def arith_l(d, s):
            if d == 0:
                return ("Num", s)
            if d == 1:
                return ("Mul", ("Num", s), ("Num", s + 1))
            return ("Add", ("Num", s), ("Mul", ("Num", d), ("Num", s)))

        def arith(d, s):
            if d == 0:
                return ("Num", s)
            return ("Add" if d % 2 == 0 else "Mul", arith_l(d - 1, s), arith_l(d - 1, s + 1))

        def folded(a):
            e = sample(a)
            f = fold(e)
            return add(64, add(64, mul(64, ev(f, []), 1000), esize(f) * 10), 1 if f == e else 0)

        def const_fold(d, s):
            e = arith(d, s)
            n = fold(e)[1]                 # closed arithmetic folds to a number
            return add(64, 1 + esize(e) * 10, mul(64, n % 1000, 10000))

        CASE["adt_rec_expr"] = [
            ("evalSample", lambda a: ev(sample(a), []), [[0], [4], [1000000], [4294967296]]),
            ("folded", folded, [[0], [5], [99]]),
            ("constFold", const_fold, [[0, 9], [1, 3], [2, 3], [3, 1], [5, 1000], [4, 18446744073709551000]]),
            ("shown", lambda a: q(eshow(fold(("Add", ("Num", a), ("Mul", ("Var", 1), ("Num", 2)))))),
             [[7], [0]]),
            ("branches", lambda a: ev(("If0", ("Var", 0), ("Num", 10), ("Add", ("Var", 0), ("Num", 5))), [a]),
             [[0], [9], [18446744073709551610], [18446744073709551611]]),
        ]

        def total(xs, n):
            s = 0
            for x in xs[:n + 1]:
                s = (s + x) % W64
            return s

        def chain(n):
            return list(range(n - 1, -1, -1))

        def rebuilt(n):
            return total(chain(n // 4 + 3), n)

        DEEP = [
            ("longChain", lambda n: total(chain(n), n)),
            ("sharedTail", lambda n: (total([1] + chain(n), n + 1) + total([2] + chain(n), n + 1)) % W64),
            ("leftSpine", lambda n: n - 1 if n > 0 else 0),
            ("rebuilt", rebuilt),
        ]
        CASE["adt_rec_deep"] = [(fn, f, [[0], [1], [10], [3000]]) for fn, f in DEEP]

        # ---------------------------------------------------------- adt_rec_nil
        # A boxed payload-free variant is a shared immortal cell (SPEC-v3 §2.4): a list of n
        # conses holds n - 1 cells of cost(32 + 24) = 80 bytes against the 1 MiB limit.
        def nil_fits(n):
            if max(n - 1, 0) * 80 > 1 << 20:
                raise Trap("out of memory")
            return n * (n - 1) // 2 % W64

        STOP, HALT = ("Stop",), ("Halt",)

        def sh_code(s):
            if s[0] == "Wrap":
                return (10 * sh_code(s[2]) + 3 + s[1]) % W64
            if s[0] == "Pair":
                return (100 * sh_code(s[1]) + sh_code(s[2]) + 4) % W64
            return 1 if s == STOP else 2

        def sh_mk(n, halt):
            s = HALT if halt else STOP
            for i in range(n):
                s = ("Pair", s, STOP if i % 2 == 0 else HALT) if i % 3 == 2 else ("Wrap", i % 5, s)
            return s

        def sh_shapes(n, halt):
            s, u = sh_mk(n, halt), sh_mk(n, not halt)
            return (sh_code(s) * 100 + 1 + (0 if n > 0 and s == u else 10)) % W64

        def sh_moved(halt):
            v = "Sh.Halt" if halt else "Sh.Stop"
            return q(f"Sh.Pair({v}, Sh.Wrap(1, {v}))")

        CASE["adt_rec_nil"] = [
            ("fits", nil_fits, [[0], [1], [2], [13107], [13108], [13109], [20000]]),
            ("shapes", sh_shapes, [[0, True], [0, False], [1, True], [7, True], [7, False], [40, True]]),
            ("moved", sh_moved, [[True], [False]]),
            ("nils", lambda n: n * 106 % W64, [[0], [1], [100000]]),
        ]

        # ---------------------------------------------------------- adt_heap_fields
        def hf_mk(k):
            if k % 3 == 0:
                return ("Ping",)
            if k % 3 == 1:
                return ("Text", [i & 255 for i in range(k)], k & M32)
            return ("Pair", b"a%d" % k, b"bb%d" % k)

        def hf_weight(m):
            if m[0] == "Ping":
                return 1
            if m[0] == "Text":
                b = m[1]
                return add(64, add(64, mul(64, sum(b), 10), m[2]), b[0] if b else 0)
            return add(64, mul(64, len(m[1]), 100), len(m[2]))

        def hf_run(k):
            a = hf_mk(k)
            w1 = hf_weight(a)
            keep = a[1] if a[0] == "Text" else [9]
            b = hf_mk(k + 2)
            c = ("Text", a[1], 7) if a[0] == "Text" else ("Ping",)
            r = add(64, mul(64, w1, 1000000), mul(64, add(64, hf_weight(b), 1000), 100))
            return add(64, add(64, r, hf_weight(c)), mul(64, len(keep), 7))

        def hf_many(n):
            return sum(hf_weight(hf_mk(i)) for i in range(n) if i != 5)

        CASE["adt_heap_fields"] = [
            ("run", hf_run, [[0], [1], [2], [4], [300]]),
            ("many", hf_many, [[0], [10], [100]]),
        ]

        CASE["adt_rec_laws"] = [("check", lambda n: True, [[0], [1], [100]])]

        # ---------------------------------------------------------- adt_heap_opt
        def ho_bytes(n):
            return [(i * 3) & M8 for i in range(n)]

        def ho_mk(n):
            return None if n == 0 else ho_bytes(n)

        def ho_reassign(n):
            x = ho_mk(n)
            acc = 0
            for i in range(3):
                acc = add(64, acc, 100 if x is None else len(x))
                x = ho_mk(n + i)
            return add(64, acc, 1000)

        def ho_records(n):
            if n % 2 == 1:
                return 7
            return add(64, mul(64, len(b"n%d" % n), 100), n)

        def ho_lists(n):
            return 0 if n > 5 else add(64, sum(range(n)), 1)

        def ho_parse(b):
            if not b:
                return ("Err", 1)
            if b[0] > 127:
                return ("Err", 2)
            try:
                bytes(b).decode("utf-8")
            except UnicodeDecodeError:
                return ("Err", 3)
            return ("Ok", len(b))

        def ho_results(n):
            r = ho_parse(ho_bytes(n))
            return mul(64, r[1], 10) if r[0] == "Ok" else add(64, 1000, r[1])

        def ho_stringy(n):
            try:
                bytes(ho_bytes(n)).decode("utf-8")
                return n
            except UnicodeDecodeError:
                return 9999

        def ho_many(n):
            s = 0
            for i in range(n):
                o = ho_mk(i % 4)
                s = add(64, s, 50 if o is None else len(o))
                s = add(64, s, i + 1)
            return s

        def ho_inplace(n):
            if n == 0:
                return 5
            c = n + (1 if n > 1 else 0)
            return n * 1000 + n * 100 + c * 10 + n

        class HexB:
            def __init__(self, d):
                self.d = d

            def __str__(self):
                return 'x"' + "".join(f"{x:02x}" for x in self.d) + '"'

        def ho_bang(n):
            if n == 0:
                raise Trap(UNWRAP)
            return n

        def ho_keys(n):
            m = {}
            for i in range(n):
                m[b"k%d" % (i * 7 % 10)] = i
            return sorted(m)

        def ho_map_first(n):
            ks = ho_keys(n)
            s = sorted({bytes([(50 - i) & M8]) for i in range(n)})
            a = len(ks[0]) if ks else 0
            z = len(ks[-1]) if ks else 0
            f = s[0][0] if s else 0
            l = len(s[-1]) if s else 9
            return a * 1000 + z * 100 + f * 10 + l

        class Str:
            def __init__(self, t):
                self.t = t

            def __str__(self):
                return '"' + self.t + '"'

        def ho_map_last(n):
            ks = ho_keys(n)
            return Str(ks[-1].decode() if ks else "none")

        CASE["adt_heap_opt"] = [
            ("reassign", ho_reassign, [[0], [3], [9]]),
            ("records", ho_records, [[0], [2], [3], [12]]),
            ("lists", ho_lists, [[0], [4], [5], [9]]),
            ("results", ho_results, [[0], [5], [42], [43], [50]]),
            ("stringy", ho_stringy, [[0], [3], [42], [60]]),
            ("many", ho_many, [[0], [10], [100]]),
            ("inPlace", ho_inplace, [[0], [1], [3]]),
            ("unwrapped", lambda n: HexB([0] * n), [[0], [2]]),
            ("bang", ho_bang, [[0], [4]]),
            ("mapFirst", ho_map_first, [[0], [1], [5], [20]]),
            ("mapLast", ho_map_last, [[0], [1], [5], [20]]),
        ]

    rec_cases()
