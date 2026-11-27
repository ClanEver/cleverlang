/* bench/map/run.sh: time one export of map.clvr. Usage: driver OP N REPS; prints
 * `OP N result best_seconds` (best of REPS runs). The ops `finsert`, `flookup`, `fremove` run
 * the `*Fresh` exports with seed 1 + 1000003 k on repetition k (fresh keys every time); their
 * result is the sum over the repetitions. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

uint64_t insert(uint64_t n);
uint64_t lookup(uint64_t n);
uint64_t erase(uint64_t n);
uint64_t iterate(uint64_t n, uint64_t reps);
uint64_t insertFresh(uint64_t n, uint64_t seed);
uint64_t lookupFresh(uint64_t n, uint64_t seed);
uint64_t eraseFresh(uint64_t n, uint64_t seed);

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  if (argc < 4) return 2;
  const char *op = argv[1];
  uint64_t n = strtoull(argv[2], 0, 10);
  int reps = atoi(argv[3]);
  double best = 1e9;
  uint64_t r = 0;
  for (int k = 0; k < reps; k++) {
    uint64_t seed = 1 + (uint64_t)k * 1000003u;
    double t0 = now();
    if (!strcmp(op, "finsert")) r += insertFresh(n, seed);
    else if (!strcmp(op, "flookup")) r += lookupFresh(n, seed);
    else if (!strcmp(op, "fremove")) r += eraseFresh(n, seed);
    else if (!strcmp(op, "insert")) r = insert(n);
    else if (!strcmp(op, "lookup")) r = lookup(n);
    else if (!strcmp(op, "remove")) r = erase(n);
    else if (!strcmp(op, "iterate")) r = iterate(n, 10);
    else return 2;
    double t = now() - t0;
    if (t < best) best = t;
  }
  printf("%s %" PRIu64 " %" PRIu64 " %.6f\n", op, n, r, best);
  return 0;
}
