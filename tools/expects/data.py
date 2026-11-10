"""Expected outputs of the `data` cases of SPEC-v3 §1 (tests/cases/adt_*.clv): enums,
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
