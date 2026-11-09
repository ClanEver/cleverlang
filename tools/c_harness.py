"""Generate a C driver that calls the scalar exports of a program compiled by `clever c`.

The driver is a separate translation unit linked with the emitted C (so header names in
the driver cannot clash with Clever names). It reads calls from stdin, one per line:
`fn arg1 arg2 ...` (integers in decimal / 0x hex / 0b binary with `_` separators and an
optional u8..u128 suffix, or true/false). Each call runs in a forked child, so a trap
(`__builtin_trap()`, a fatal signal) only ends that call. Output, one line per call:
`R <value>`, `TRAP` (child killed by a signal) or `ERROR <message>`.

With `bench=True` the driver instead takes `fn args...` on the command line, runs the call
once to warm up and `reps` more times, and prints `R <value>` and `TIME <best ms>`.

C types follow `Clever/Backend/C.lean`: Bool -> uint8_t (0/1), U8..U64 -> uintN_t,
U128 -> unsigned __int128, Unit result -> void.
"""

CTYPE = {"Bool": "uint8_t", "U8": "uint8_t", "U16": "uint16_t", "U32": "uint32_t",
         "U64": "uint64_t", "U128": "unsigned __int128", "Unit": "void"}

PRELUDE = r"""
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/types.h>
#include <sys/wait.h>

typedef unsigned __int128 clvh_u128;

static int clvh_parse(const char *s, int bits, clvh_u128 *out) {
  if (bits == 1) {
    if (strcmp(s, "true") == 0) { *out = 1; return 1; }
    if (strcmp(s, "false") == 0) { *out = 0; return 1; }
    return 0;
  }
  char buf[256];
  size_t n = 0;
  for (const char *p = s; *p && n + 1 < sizeof buf; p++) if (*p != '_') buf[n++] = *p;
  buf[n] = 0;
  static const char *sufs[] = {"u128", "u64", "u32", "u16", "u8"};
  for (int k = 0; k < 5; k++) {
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
    return 1 if ty == "Bool" else int(ty[1:])


def call_expr(sig, argv):
    args = ", ".join(f"({CTYPE[t]})clvh_a[{i}]" for i, (_, _, t) in enumerate(sig.params))
    return f"{sig.name}({args})"


def result_code(sig):
    """C statements computing the rendered result into `clvh_out` from a call."""
    call = call_expr(sig, "clvh_a")
    if sig.ret == "Unit":
        return f"{call}; strcpy(clvh_out, \"()\");"
    if sig.ret == "Bool":
        return (f"uint8_t clvh_r = (uint8_t){call}; "
                f"if (clvh_r == 1) strcpy(clvh_out, \"true\"); "
                f"else if (clvh_r == 0) strcpy(clvh_out, \"false\"); "
                f"else sprintf(clvh_out, \"badbool(%u)\", (unsigned)clvh_r);")
    return f"clvh_u128 clvh_r = (clvh_u128){call}; clvh_fmt(clvh_r, clvh_out);"


def generate(exports, externs, bench=False):
    """exports: scalar export Sigs to make callable; externs: extern Sigs to stub."""
    out = [PRELUDE]
    for s in exports:
        ps = ", ".join(CTYPE[t] for _, _, t in s.params) or "void"
        out.append(f"{CTYPE[s.ret]} {s.name}({ps});")
    for s in externs:
        if not s.scalar:
            out.append(f"/* extern {s.name}: non-scalar signature, not stubbed */")
            continue
        ps = ", ".join(f"{CTYPE[t]} p{i}" for i, (_, _, t) in enumerate(s.params)) or "void"
        body = " ".join(f"(void)p{i};" for i in range(len(s.params)))
        out.append(f"{CTYPE[s.ret]} {s.name}({ps}) {{ {body} "
                   f"fprintf(stdout, \"ERROR extern {s.name} called\\n\"); fflush(stdout); _exit(4); }}")
    # dispatch
    out.append("static int clvh_dispatch(const char *fn, int argc, char **argv, char *clvh_out) {")
    out.append("  clvh_u128 clvh_a[16];")
    for s in exports:
        n = len(s.params)
        out.append(f"  if (strcmp(fn, \"{s.name}\") == 0) {{")
        out.append(f"    if (argc != {n}) {{ sprintf(clvh_out, \"wrong argument count\"); return 0; }}")
        for i, (_, _, t) in enumerate(s.params):
            out.append(f"    if (!clvh_parse(argv[{i}], {bits_of(t)}, &clvh_a[{i}])) "
                       f"{{ sprintf(clvh_out, \"bad argument %s\", argv[{i}]); return 0; }}")
        out.append(f"    {result_code(s)}")
        out.append("    return 1;")
        out.append("  }")
    out.append("  sprintf(clvh_out, \"no export %s\", fn);")
    out.append("  return 0;")
    out.append("}")
    if bench:
        out.append(r"""
int main(int argc, char **argv) {
  char res[256];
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
  char line[8192];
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
      char res[256];
      if (clvh_dispatch(argv[0], argc - 1, argv + 1, res)) printf("R %s\n", res);
      else printf("ERROR %s\n", res);
      fflush(stdout);
      _exit(0);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    if (WIFSIGNALED(st)) printf("TRAP\n");
    else if (WEXITSTATUS(st) != 0 && WEXITSTATUS(st) != 4) printf("ERROR exit %d\n", WEXITSTATUS(st));
    fflush(stdout);
  }
  return 0;
}
""")
    return "\n".join(out) + "\n"
