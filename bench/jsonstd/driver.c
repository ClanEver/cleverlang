/* bench/jsonstd: time one export of jsonstd.clv, with the command line of
 * bench/jsonstd/rust (parse FILE REPS | stringify FILE REPS | encode N REPS | decode FILE REPS).
 * Prints `clever result best_seconds` (see below for what one rep is). stringify and encode write their
 * text to FILE.out.clever and people-N.clever. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

uint64_t parse(const uint8_t *inp, uint64_t len, uint64_t reps);
uint64_t stringify(const uint8_t *inp, uint64_t len, uint64_t reps, uint8_t *out, uint64_t out_len);
uint64_t encode(uint64_t n, uint64_t reps, uint8_t *out, uint64_t out_len);
uint64_t decode(const uint8_t *inp, uint64_t len, uint64_t reps, uint8_t *out, uint64_t out_len);

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static uint8_t *slurp(const char *path, uint64_t *n) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(1); }
  fseek(f, 0, SEEK_END);
  *n = (uint64_t)ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = malloc(*n + 1);
  if (fread(b, 1, *n, f) != *n) exit(1);
  fclose(f);
  return b;
}

static void spit(const char *path, const uint8_t *b, uint64_t n) {
  FILE *f = fopen(path, "wb");
  fwrite(b, 1, n, f);
  fclose(f);
}

int main(int argc, char **argv) {
  if (argc < 4) return 2;
  const char *op = argv[1], *arg = argv[2];
  int reps = atoi(argv[3]);
  uint64_t n = 0, cap = 64u << 20;
  uint8_t *in = 0, *out = malloc(cap);
  if (strcmp(op, "encode")) in = slurp(arg, &n);
  /* parse: one call per rep (it copies the text and checks its UTF-8 first, as serde's
   * from_slice checks it). stringify, encode, decode: the export parses, builds or copies once
   * and then repeats the measured work `reps` times, so one rep's time is
   * (best T(1 + N) - best T(1)) / N, N = 10. */
  const uint64_t N = 10;
  double best1 = 1e9, bestN = 1e9;
  uint64_t r = 0;
  for (int k = 0; k < reps; k++) {
    for (int pass = 0; pass < 2; pass++) {
      uint64_t m = !strcmp(op, "parse") ? 1 : (pass ? 1 + N : 1);
      if (!strcmp(op, "parse") && pass) break;
      double t0 = now();
      if (!strcmp(op, "parse")) r = parse(in, n, m);
      else if (!strcmp(op, "stringify")) r = stringify(in, n, m, out, cap);
      else if (!strcmp(op, "encode")) r = encode(strtoull(arg, 0, 10), m, out, cap);
      else if (!strcmp(op, "decode")) r = decode(in, n, m, out, cap);
      else return 2;
      double t = now() - t0;
      if (pass) { if (t < bestN) bestN = t; } else { if (t < best1) best1 = t; }
    }
  }
  double best = !strcmp(op, "parse") ? best1 : (bestN - best1) / N;
  char path[4096];
  if (!strcmp(op, "stringify")) { snprintf(path, sizeof path, "%s.out.clever", arg); spit(path, out, r); }
  if (!strcmp(op, "encode")) { snprintf(path, sizeof path, "people-%s.clever", arg); spit(path, out, r); }
  if (!strcmp(op, "decode")) { snprintf(path, sizeof path, "%s.again.clever", arg); spit(path, out, r >> 32); r &= 0xFFFFFFFFu; }
  printf("clever %" PRIu64 " %.6f\n", r, best);
  return 0;
}
