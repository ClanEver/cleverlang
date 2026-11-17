/* bench/text/run.py: time one export of text.clv. Usage: driver OP ARG REPS; prints
 * `OP clever checksum best_ns` (best of REPS runs), as text_bench does for Rust. The
 * formatters' timed runs return the text's length; their checksum comes from one more run.
 * Their 10^5 values are generated here, untimed (as text_bench collects them first).
 * OP: fmt_f64 / fmt_u64 (ARG = mode), parse_f64 / parse_u64 / utf8 (ARG = file),
 * find (ARG = FILE:NEEDLE; 10 passes per run, the time is per pass); utf8 of an input
 * shorter than 1 MiB makes 1 MiB / len calls per run (the time is per call); b64enc /
 * b64dec (ARG = file: its bytes / their encoding). */
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

uint64_t fmtF64(const uint8_t *v, uint64_t len, bool check);
uint64_t fmtU64(const uint8_t *v, uint64_t len, bool check);
uint64_t parseF64s(const uint8_t *b, uint64_t len);
uint64_t parseU64s(const uint8_t *b, uint64_t len);
bool utf8Valid(const uint8_t *b, uint64_t len);
uint64_t b64Enc(const uint8_t *b, uint64_t len);
uint64_t b64Dec(const uint8_t *b, uint64_t len);
uint64_t findCount(const uint8_t *b, uint64_t len, const uint8_t *n, uint64_t nlen, uint64_t reps);

/* the formatters' inputs, as text_bench's gen_f64 / gen_u64 */
static uint64_t mix(uint64_t z) {
  z = (z ^ (z >> 30)) * 13787848793156543929ull;
  z = (z ^ (z >> 27)) * 10723151780598845931ull;
  return z ^ (z >> 31);
}
static uint64_t gen(int f64, uint64_t i, uint64_t mode) {
  uint64_t r = mix(i * 0x9e3779b97f4a7c15ull);
  if (f64) {
    double d;
    if (mode == 0) return ((r >> 52) & 0x7ff) == 0x7ff ? r ^ (1ull << 62) : r;
    d = (double)(r % 10000000ull) / 100.0;
    memcpy(&r, &d, 8);
    return r;
  }
  return mode == 0 ? r : r >> (mix(r) % 64);
}

static double now(void) { return (double)clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }

static uint8_t *slurp(const char *path, uint64_t *len) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  fseek(f, 0, SEEK_END);
  long n = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = malloc(n + 1);
  if (fread(b, 1, n, f) != (size_t)n) exit(2);
  fclose(f);
  *len = n;
  return b;
}

int main(int argc, char **argv) {
  if (argc < 4) return 2;
  const char *op = argv[1];
  char arg[4096];
  snprintf(arg, sizeof arg, "%s", argv[2]);
  int reps = atoi(argv[3]);
  uint64_t len = 0, nlen = 0, r = 0, passes = 1;
  uint8_t *b = 0;
  const uint8_t *needle = 0;
  if (!strcmp(op, "find")) {
    char *c = strchr(arg, ':');
    *c = 0;
    needle = (const uint8_t *)(c + 1);
    nlen = strlen(c + 1);
    passes = 10;
  }
  if (strncmp(op, "fmt", 3)) b = slurp(arg, &len);
  /* b64dec: the encoding of the file, made by b64 (once, untimed) */
  uint8_t *b2 = 0;
  uint64_t len2 = 0;
  if (!strcmp(op, "b64dec")) {
    static const char A[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    len2 = (len + 2) / 3 * 4;
    b2 = malloc(len2);
    for (uint64_t i = 0, j = 0; i < len; i += 3, j += 4) {
      uint32_t x = (uint32_t)b[i] << 16 | (i + 1 < len ? (uint32_t)b[i + 1] << 8 : 0) | (i + 2 < len ? b[i + 2] : 0);
      b2[j] = A[x >> 18]; b2[j + 1] = A[(x >> 12) & 63];
      b2[j + 2] = i + 1 < len ? A[(x >> 6) & 63] : '=';
      b2[j + 3] = i + 2 < len ? A[x & 63] : '=';
    }
  }
  /* the formatters: the checksum of the text from an untimed run, the length when timed */
  uint64_t sum = 0;
  if (!strncmp(op, "fmt", 3)) {
    int f64 = !strcmp(op, "fmt_f64");
    uint64_t mode = strtoull(arg, 0, 10);
    len = 100000 * 8;
    b = malloc(len);
    for (uint64_t i = 0; i < 100000; i++) { uint64_t x = gen(f64, i, mode); memcpy(b + 8 * i, &x, 8); }
    sum = f64 ? fmtF64(b, len, true) : fmtU64(b, len, true);
  }
  double best = 1e30;
  for (int k = 0; k < reps; k++) {
    double t0 = now();
    if (!strcmp(op, "fmt_f64")) r = fmtF64(b, len, false);
    else if (!strcmp(op, "fmt_u64")) r = fmtU64(b, len, false);
    else if (!strcmp(op, "parse_f64")) r = parseF64s(b, len);
    else if (!strcmp(op, "parse_u64")) r = parseU64s(b, len);
    else if (!strcmp(op, "utf8")) {
      /* short inputs: enough calls for about 1 MiB, the time per call */
      passes = len < (1 << 20) ? (1 << 20) / len : 1;
      r = 0;
      for (uint64_t p = 0; p < passes; p++) r += utf8Valid(b, len);
      r /= passes;
    }
    else if (!strcmp(op, "b64enc")) r = b64Enc(b, len);
    else if (!strcmp(op, "b64dec")) r = b64Dec(b2, len2);
    else if (!strcmp(op, "find")) r = findCount(b, len, needle, nlen, passes) / passes;
    else return 2;
    double t = (now() - t0) / passes;
    if (t < best) best = t;
  }
  if (!strncmp(op, "fmt", 3)) r = sum;
  printf("%s clever %" PRIu64 " %.0f\n", op, r, best);
  return 0;
}
