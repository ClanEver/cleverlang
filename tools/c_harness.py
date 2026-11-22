"""Generate a C driver that calls the exports of a program compiled by `clever c`.

The driver is a separate translation unit linked with the emitted C (so header names in
the driver cannot clash with Clever names). It reads calls from stdin, one per line:
`fn arg1 arg2 ...` (integers in decimal / 0x hex / 0b binary with `_` separators and an
optional u8..u128 suffix, true/false, and `[1,2,3]` for an array or a slice, nested for
arrays of arrays, without spaces). Each call runs in a forked child, so a trap only ends
that call. Output, one line per call:

  `R <value>[ ; name = <value>]...`  the result as `clever run` prints it, then every
                                     `&mut` parameter, joined by ` ; ` instead of newlines
  `TRAP`                             the child died of the signal `__builtin_trap()` raises
                                     on this target (SIGTRAP on arm64, SIGILL on x86-64)
  `ERROR <message>`                  anything else: a bad argument, any other signal
                                     (SIGSEGV, SIGBUS, SIGABRT from a sanitizer), a nonzero
                                     exit. Never counted as a trap (SPEC-v1 §1.2, §2 F6).

With `bench=True` the driver instead takes `fn args...` on the command line, runs the call
once to warm up and `reps` more times, and prints `R <value>` and `TIME <best ms>`.

C types follow `Clever/Backend/C.lean`: Bool -> uint8_t (0/1), U8..U64 and I8..I64 ->
uintN_t (a signed value crosses the ABI as its two's-complement bits, SPEC-v2 §2.4),
U128 -> unsigned __int128, Unit result -> void; an array is a pointer to its elements, a
slice a pointer and a `uint64_t` element count, a tuple result a struct of its components,
an array result a hidden first pointer parameter. Buffers are `malloc`ed with their exact
size, so a sanitizer build sees any access outside them.
"""

CTYPE = {"Bool": "uint8_t", "U8": "uint8_t", "U16": "uint16_t", "U32": "uint32_t",
         "U64": "uint64_t", "U128": "unsigned __int128", "Unit": "void",
         "I8": "uint8_t", "I16": "uint16_t", "I32": "uint32_t", "I64": "uint64_t",
         "I128": "unsigned __int128"}

PRELUDE = r"""
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <signal.h>
#include <unistd.h>
#include <sys/types.h>
#include <sys/wait.h>

typedef unsigned __int128 clvh_u128;

/* `bits` < 0: a signed integer of -bits bits (an optional leading `-`; the result is its
   two's-complement bits). */
static int clvh_parse(const char *s, int bits, clvh_u128 *out) {
  int sgn = bits < 0, neg = 0;
  if (sgn) { bits = -bits; if (*s == '-') { neg = 1; s++; } }
  if (bits == 1) {
    if (strcmp(s, "true") == 0) { *out = 1; return 1; }
    if (strcmp(s, "false") == 0) { *out = 0; return 1; }
    return 0;
  }
  char buf[256];
  size_t n = 0;
  for (const char *p = s; *p && n + 1 < sizeof buf; p++) if (*p != '_') buf[n++] = *p;
  buf[n] = 0;
  static const char *sufs[] = {"u128", "u64", "u32", "u16", "u8", "i128", "i64", "i32", "i16", "i8"};
  for (int k = 0; k < 10; k++) {
    size_t L = strlen(sufs[k]);
    if (n > L && strcmp(buf + n - L, sufs[k]) == 0) { n -= L; buf[n] = 0; break; }
  }
  const char *p = buf;
  unsigned base = 10;
  if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) { base = 16; p += 2; }
  else if (p[0] == '0' && (p[1] == 'b' || p[1] == 'B')) { base = 2; p += 2; }
  if (!*p) return 0;
  clvh_u128 v = 0;
  for (; *p; p++) {
    unsigned d;
    if (*p >= '0' && *p <= '9') d = (unsigned)(*p - '0');
    else if (*p >= 'a' && *p <= 'f') d = (unsigned)(*p - 'a' + 10);
    else if (*p >= 'A' && *p <= 'F') d = (unsigned)(*p - 'A' + 10);
    else return 0;
    if (d >= base) return 0;
    clvh_u128 nv = v * base + d;
    if ((nv - d) / base != v) return 0; /* overflow past 128 bits */
    v = nv;
  }
  if (sgn) {
    clvh_u128 lim = (clvh_u128)1 << (bits - 1);   /* |MIN| */
    if (neg ? v > lim : v >= lim) return 0;
    v = neg ? (clvh_u128)0 - v : v;
    if (bits < 128) v &= ((clvh_u128)1 << bits) - 1;
    *out = v;
    return 1;
  }
  if (bits < 128 && (v >> bits) != 0) return 0;
  *out = v;
  return 1;
}

static void clvh_fmt(clvh_u128 v, char *buf) {
  char tmp[64];
  int n = 0;
  do { tmp[n++] = (char)('0' + (int)(v % 10)); v /= 10; } while (v);
  for (int i = 0; i < n; i++) buf[i] = tmp[n - 1 - i];
  buf[n] = 0;
}

static double clvh_now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec / 1e6;
}
"""


def bits_of(ty):
    """The width of a scalar type name; negative for a signed one (`I64` -> -64), which is
    how the driver's parse and render helpers are told to read and print it signed."""
    return 1 if ty == "Bool" else (-1 if ty.startswith("I") else 1) * int(ty[1:])


def bytes_of(ty):
    return 1 if ty == "Bool" else int(ty[1:]) // 8


LISTS = r"""
/* The allocator of argument buffers: `-DCLVH_ALLOC=clv_cuda_device_alloc` puts them in CUDA
   device memory (tools/cuda_test.py). They are never freed. */
#ifndef CLVH_ALLOC
#define CLVH_ALLOC malloc
#else
void *CLVH_ALLOC(size_t);
#endif

/* Parse `[a,b,[c,d]]`: every integer (or true/false) in order, each stored little-endian
   in `bits/8` bytes (a Bool in one byte). The buffer has exactly the size of its elements. */
static int clvh_parse_list(const char *s, int bits, uint8_t **out, size_t *count) {
  int ab = bits < 0 ? -bits : bits;
  size_t eb = ab == 1 ? 1 : (size_t)ab / 8, n = 0, cap = 16;
  uint8_t *buf = malloc(cap * eb);
  if (!buf || *s != '[') return 0;
  const char *p = s;
  while (*p) {
    if (*p == '[' || *p == ']' || *p == ',') { p++; continue; }
    char tok[128];
    size_t k = 0;
    while (*p && *p != ',' && *p != ']' && *p != '[' && k + 1 < sizeof tok) tok[k++] = *p++;
    tok[k] = 0;
    clvh_u128 v;
    if (!clvh_parse(tok, bits, &v)) { free(buf); return 0; }
    if (n == cap) { cap *= 2; buf = realloc(buf, cap * eb); if (!buf) return 0; }
    for (size_t j = 0; j < eb; j++) buf[n * eb + j] = (uint8_t)(v >> (8 * j));
    n++;
  }
  uint8_t *exact = CLVH_ALLOC(n * eb ? n * eb : 1);
  if (!exact) return 0;
  memcpy(exact, buf, n * eb);
  free(buf);
  *out = exact;
  *count = n;
  return 1;
}

static char *clvh_render_val(char *o, const uint8_t *p, int bits) {
  if (bits == 1) return o + sprintf(o, "%s", *p == 1 ? "true" : *p == 0 ? "false" : "badbool");
  int sgn = bits < 0;
  if (sgn) bits = -bits;
  clvh_u128 v = 0;
  for (int j = bits / 8 - 1; j >= 0; j--) v = (v << 8) | p[j];
  if (sgn && ((v >> (bits - 1)) & 1)) {
    /* negative: print `-` and the magnitude 2^bits - v */
    v = bits == 128 ? (clvh_u128)0 - v : ((clvh_u128)1 << bits) - v;
    *o++ = '-';
  }
  clvh_fmt(v, o);
  return o + strlen(o);
}

/* Render the array at `p` with dimensions `dims[0..nd)` like `clever run`: `[1, 2]`. */
static char *clvh_render_arr(char *o, const uint8_t *p, int bits, const size_t *dims, int nd) {
  if (nd == 0) return clvh_render_val(o, p, bits);
  int ab = bits < 0 ? -bits : bits;
  size_t stride = ab == 1 ? 1 : (size_t)ab / 8;
  for (int k = 1; k < nd; k++) stride *= dims[k];
  *o++ = '[';
  for (size_t i = 0; i < dims[0]; i++) {
    if (i) { *o++ = ','; *o++ = ' '; }
    o = clvh_render_arr(o, p + i * stride, bits, dims + 1, nd - 1);
  }
  *o++ = ']';
  *o = 0;
  return o;
}

#if defined(__x86_64__) || defined(__i386__)
#define CLVH_TRAP_SIGNAL SIGILL
#else
#define CLVH_TRAP_SIGNAL SIGTRAP
#endif
"""


def _clvsig():
    import clvsig
    return clvsig


def proto(s):
    """C prototype of export `s` (a native signature), and the struct for a tuple result."""
    pre = ""
    ps = []
    if s.rtype[0] == "array":
        ps.append("uint8_t *")
    for (_, mode, _), ty in zip(s.params, s.ptypes):
        if ty[0] == "scalar":
            ps.append(CTYPE[ty[1]])
        elif ty[0] == "bytes":
            ps.append("uint8_t *")
        else:
            ps.append("const uint8_t *" if mode == "&" else "uint8_t *")
            if ty[0] in ("slice", "rslice"):
                ps.append("uint64_t")
    if s.rtype[0] == "scalar":
        ret = CTYPE[s.rtype[1]]
    elif s.rtype[0] == "bytes":
        ret = "uint8_t *"
    elif s.rtype[0] == "tuple":
        fields = " ".join(f"{CTYPE[e[1]]} r{k};" for k, e in enumerate(s.rtype[1]))
        pre = f"struct clvh_ret_{s.name} {{ {fields} }};\n"
        ret = f"struct clvh_ret_{s.name}"
    else:
        ret = "void"
    return pre + f"{ret} {s.name}({', '.join(ps) or 'void'});"


def call_code(s):
    """C statements of `clvh_call_<name>`: parse the arguments, call, render into `clvh_out`."""
    sig = _clvsig()
    out, args, after = [], [], []
    if s.rtype[0] == "array":
        elem, total = sig.elem_of(s.rtype)
        out.append(f"    uint8_t *clvh_sret = calloc(1, {max(1, total * bytes_of(elem))});")
        args.append("clvh_sret")
    for i, ((name, mode, _), ty) in enumerate(zip(s.params, s.ptypes)):
        bad = f"{{ sprintf(clvh_out, \"bad argument %s\", argv[{i}]); return 0; }}"
        if ty[0] == "scalar":
            out.append(f"    clvh_u128 clvh_a{i}; if (!clvh_parse(argv[{i}], {bits_of(ty[1])}, &clvh_a{i})) {bad}")
            args.append(f"({CTYPE[ty[1]]})clvh_a{i}")
            continue
        if ty[0] == "bytes":
            # an owned Bytes (SPEC-v3 §2.4): made by the module, filled, ownership passes
            out.append(f"    uint8_t *clvh_p{i}; size_t clvh_n{i}; "
                       f"if (!clvh_parse_list(argv[{i}], 8, &clvh_p{i}, &clvh_n{i})) {bad}")
            out.append(f"    uint8_t *clvh_h{i} = clv_bytes_new((uint64_t)clvh_n{i}); "
                       f"if (clvh_n{i}) memcpy(clv_bytes_data(clvh_h{i}), clvh_p{i}, clvh_n{i});")
            args.append(f"clvh_h{i}")
            continue
        elem, total = sig.elem_of(ty)
        out.append(f"    uint8_t *clvh_p{i}; size_t clvh_n{i}; "
                   f"if (!clvh_parse_list(argv[{i}], {bits_of(elem)}, &clvh_p{i}, &clvh_n{i})) {bad}")
        if ty[0] == "array":
            out.append(f"    if (clvh_n{i} != {total}) {bad}")
            args.append(f"clvh_p{i}")
            dims = sig.dims_of(ty)
            dimdecl = f"static const size_t clvh_d{i}[] = {{{', '.join(map(str, dims))}}};"
            render = f"clvh_render_arr(clvh_o, clvh_p{i}, {bits_of(elem)}, clvh_d{i}, {len(dims)})"
        elif ty[0] == "rslice":
            # a record slice arrives as the bytes of its records; its length counts records
            out.append(f"    if (clvh_n{i} % {ty[2]} != 0) {bad}")
            args += [f"clvh_p{i}", f"(uint64_t)(clvh_n{i} / {ty[2]})"]
            dimdecl = f"size_t clvh_d{i}[1]; clvh_d{i}[0] = clvh_n{i};"
            render = f"clvh_render_arr(clvh_o, clvh_p{i}, 8, clvh_d{i}, 1)"
        else:
            args += [f"clvh_p{i}", f"(uint64_t)clvh_n{i}"]
            dimdecl = f"size_t clvh_d{i}[1]; clvh_d{i}[0] = clvh_n{i};"
            render = f"clvh_render_arr(clvh_o, clvh_p{i}, {bits_of(elem)}, clvh_d{i}, 1)"
        if mode == "&mut":
            after.append(f"    {{ {dimdecl} clvh_o += sprintf(clvh_o, \" ; {name} = \"); clvh_o = {render}; }}")
    call = f"{s.name}({', '.join(args)})"
    out.append("    char *clvh_o = clvh_out;")
    if s.rtype[0] == "unit":
        out.append(f"    {call}; clvh_o += sprintf(clvh_o, \"()\");")
    elif s.rtype[0] == "scalar":
        b = bits_of(s.rtype[1])
        out.append(f"    {{ clvh_u128 clvh_r = (clvh_u128){call}; uint8_t clvh_rb[16]; "
                   f"for (int clvh_j = 0; clvh_j < 16; clvh_j++) clvh_rb[clvh_j] = (uint8_t)(clvh_r >> (8 * clvh_j)); "
                   f"clvh_o = clvh_render_val(clvh_o, clvh_rb, {b}); }}")
    elif s.rtype[0] == "bytes":
        # rendered `x"0a0b"` like `clever run`; the host drops what it received
        out.append(f"    {{ uint8_t *clvh_r = {call}; uint64_t clvh_rn = clv_bytes_len(clvh_r); "
                   f"const uint8_t *clvh_rd = clv_bytes_data(clvh_r); *clvh_o++ = 'x'; *clvh_o++ = '\"'; "
                   f"for (uint64_t clvh_j = 0; clvh_j < clvh_rn; clvh_j++) clvh_o += sprintf(clvh_o, \"%02x\", clvh_rd[clvh_j]); "
                   f"*clvh_o++ = '\"'; *clvh_o = 0; clv_drop(clvh_r); }}")
    elif s.rtype[0] == "tuple":
        out.append(f"    {{ struct clvh_ret_{s.name} clvh_r = {call}; uint8_t clvh_rb[16]; clvh_u128 clvh_v; *clvh_o++ = '(';")
        for k, e in enumerate(s.rtype[1]):
            sep = "*clvh_o++ = ','; *clvh_o++ = ' '; " if k else ""
            out.append(f"      {sep}clvh_v = (clvh_u128)clvh_r.r{k}; for (int clvh_j = 0; clvh_j < 16; clvh_j++) "
                       f"clvh_rb[clvh_j] = (uint8_t)(clvh_v >> (8 * clvh_j)); clvh_o = clvh_render_val(clvh_o, clvh_rb, {bits_of(e[1])});")
        out.append("      *clvh_o++ = ')'; *clvh_o = 0; }")
    else:
        elem, _ = sig.elem_of(s.rtype)
        dims = sig.dims_of(s.rtype)
        out.append(f"    {{ static const size_t clvh_dr[] = {{{', '.join(map(str, dims))}}}; {call}; "
                   f"clvh_o = clvh_render_arr(clvh_o, clvh_sret, {bits_of(elem)}, clvh_dr, {len(dims)}); }}")
    return out + after


def generate(exports, externs, bench=False):
    """exports: native export Sigs to make callable; externs: extern Sigs to stub."""
    out = [PRELUDE, LISTS]
    if any(t == ("bytes",) for s in exports for t in s.ptypes + [s.rtype]):
        out.append("uint8_t *clv_bytes_new(uint64_t); uint8_t *clv_bytes_data(uint8_t *); "
                   "uint64_t clv_bytes_len(uint8_t *); void clv_drop(uint8_t *);")
    for s in exports:
        out.append(proto(s))
    for s in externs:
        if not s.scalar:
            out.append(f"/* extern {s.name}: non-scalar signature, not stubbed */")
            continue
        ps = ", ".join(f"{CTYPE[t]} p{i}" for i, (_, _, t) in enumerate(s.params)) or "void"
        body = " ".join(f"(void)p{i};" for i in range(len(s.params)))
        out.append(f"{CTYPE[s.ret]} {s.name}({ps}) {{ {body} "
                   f"fprintf(stdout, \"ERROR extern {s.name} called\\n\"); fflush(stdout); _exit(4); }}")
    # dispatch
    out.append("static char clvh_buf[1 << 20];")
    out.append("static int clvh_dispatch(const char *fn, int argc, char **argv, char *clvh_out) {")
    for s in exports:
        n = len(s.params)
        out.append(f"  if (strcmp(fn, \"{s.name}\") == 0) {{")
        out.append(f"    if (argc != {n}) {{ sprintf(clvh_out, \"wrong argument count\"); return 0; }}")
        out += call_code(s)
        out.append("    return 1;")
        out.append("  }")
    out.append("  sprintf(clvh_out, \"no export %s\", fn);")
    out.append("  return 0;")
    out.append("}")
    if bench:
        out.append(r"""
int main(int argc, char **argv) {
  char *res = clvh_buf;
  if (argc < 3) { fprintf(stderr, "usage: %s REPS fn args...\n", argv[0]); return 2; }
  int reps = atoi(argv[1]);
  if (!clvh_dispatch(argv[2], argc - 3, argv + 3, res)) { printf("ERROR %s\n", res); return 1; }
  double best = 1e300;
  for (int k = 0; k < reps; k++) {
    double t0 = clvh_now_ms();
    clvh_dispatch(argv[2], argc - 3, argv + 3, res);
    double t = clvh_now_ms() - t0;
    if (t < best) best = t;
  }
  printf("R %s\nTIME %.3f\n", res, best);
  return 0;
}
""")
    else:
        out.append(r"""
int main(void) {
  static char line[1 << 20];
  while (fgets(line, sizeof line, stdin)) {
    char *argv[64];
    int argc = 0;
    for (char *tok = strtok(line, " \t\r\n"); tok && argc < 64; tok = strtok(NULL, " \t\r\n"))
      argv[argc++] = tok;
    if (argc == 0) continue;
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0) { printf("ERROR fork failed\n"); continue; }
    if (pid == 0) {
      char *res = clvh_buf;
      if (clvh_dispatch(argv[0], argc - 1, argv + 1, res)) printf("R %s\n", res);
      else printf("ERROR %s\n", res);
      fflush(stdout);
      _exit(0);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    /* only the signal of __builtin_trap() is a trap; any other death is a compiler bug */
    if (WIFSIGNALED(st)) {
      if (WTERMSIG(st) == CLVH_TRAP_SIGNAL) printf("TRAP\n");
      else printf("ERROR signal %d\n", WTERMSIG(st));
    }
    else if (WEXITSTATUS(st) != 0 && WEXITSTATUS(st) != 4) printf("ERROR exit %d\n", WEXITSTATUS(st));
    fflush(stdout);
  }
  return 0;
}
""")
    return "\n".join(out) + "\n"
