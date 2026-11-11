/* Clever standard capabilities, C host (SPEC-v3 §4.4, §4.9): the members of
 * Clever/Prelude/io.clv for a native executable (`clever c F.clv --exe -o F`, which appends
 * this file and an entry point to the program's C). Each function receives the address of
 * its capability's model value and keeps it up to date, as the interpreter's host functions
 * do (Clever/Flow/Interp.lean, `ioCall`): OutLog {stream, bytes, lines}, InPos {stream, pos},
 * ClockAt {next}, RngAt {next}, each field a little-endian 64-bit word.
 *
 * Clock and randomness: with CLEVER_CLOCK=T set, the n-th reading is T + n; with
 * CLEVER_SEED=S set, the n-th random word is SplitMix64 of S + (n + 1) * 0x9E3779B97F4A7C15
 * (both as in the interpreter, `clever run --clock T --seed S`). Otherwise the clock is
 * CLOCK_MONOTONIC in nanoseconds and the words come from the operating system.
 *
 * A `&Bytes` argument of an extern is `(ptr, len)`, as for every v1 slice (SPEC-v3 §2.4). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/random.h>
#include <unistd.h>

static uint64_t clv_io_ld(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static void clv_io_st(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static void clv_io_out(uint8_t *log, const uint8_t *data, uint64_t n, int nl) {
  FILE *f = clv_io_ld(log) == 2 ? stderr : stdout;
  if (n) fwrite(data, 1, (size_t)n, f);
  if (nl) fputc('\n', f);
  clv_io_st(log + 8, clv_io_ld(log + 8) + n + (uint64_t)nl);
  clv_io_st(log + 16, clv_io_ld(log + 16) + (uint64_t)nl);
}

void clever_io_write(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 0); }

void clever_io_println(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 1); }

void clever_io_print_u64(uint8_t *a0, uint64_t a1) {
  char buf[24];
  int n = snprintf(buf, sizeof buf, "%llu", (unsigned long long)a1);
  clv_io_out(a0, (const uint8_t *)buf, (uint64_t)n, 1);
}

uint64_t clever_io_read_byte(uint8_t *a0) {
  if (clv_io_ld(a0) != 0) return 256;
  int c = getchar();
  if (c == EOF) return 256;
  clv_io_st(a0 + 8, clv_io_ld(a0 + 8) + 1);
  return (uint64_t)(unsigned char)c;
}

static int clv_io_env(const char *name, uint64_t *v) {
  const char *s = getenv(name);
  if (!s || !*s) return 0;
  *v = strtoull(s, 0, 0);
  return 1;
}

uint64_t clever_io_clock_now(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0), t0;
  clv_io_st(a0, n + 1);
  if (clv_io_env("CLEVER_CLOCK", &t0)) return t0 + n;
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

uint64_t clever_io_random(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0), seed;
  clv_io_st(a0, n + 1);
  if (clv_io_env("CLEVER_SEED", &seed)) {
    uint64_t z = seed + (n + 1) * UINT64_C(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
  }
  uint64_t r;
  if (getentropy(&r, sizeof r) != 0) abort();
  return r;
}
