/* bench/hashmap/run.sh: time one export of hashmap.clvr. Usage: driver OP N REPS MODE; prints
 * `OP N result best_seconds` (best of REPS runs). MODE: 0 HashMap (FoldHasher), 1 HashMap
 * (SipHash-1-3), 2 Map (B+tree). The separate shared op uses mode 0 or 1. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

uint64_t insert(uint64_t n, uint64_t mode);
uint64_t lookup(uint64_t n, uint64_t mode);
uint64_t erase(uint64_t n, uint64_t mode);
uint64_t iterate(uint64_t n, uint64_t reps, uint64_t mode);
uint64_t bytesLookup(uint64_t n, uint64_t mode);
uint64_t insertReserved(uint64_t n, uint64_t mode);
uint64_t mutateShared(uint64_t n, uint64_t mode);

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  if (argc < 5) return 2;
  const char *op = argv[1];
  uint64_t n = strtoull(argv[2], 0, 10);
  int reps = atoi(argv[3]);
  uint64_t mode = strtoull(argv[4], 0, 10);
  double best = 1e9;
  uint64_t r = 0;
  for (int k = 0; k < reps; k++) {
    double t0 = now();
    if (!strcmp(op, "insert")) r = insert(n, mode);
    else if (!strcmp(op, "lookup")) r = lookup(n, mode);
    else if (!strcmp(op, "remove")) r = erase(n, mode);
    else if (!strcmp(op, "iterate")) r = iterate(n, 10, mode);
    else if (!strcmp(op, "bytes")) r = bytesLookup(n, mode);
    else if (!strcmp(op, "reserved")) r = insertReserved(n, mode);
    else if (!strcmp(op, "shared")) r = mutateShared(n, mode);
    else return 2;
    double t = now() - t0;
    if (t < best) best = t;
  }
  printf("%s %" PRIu64 " %" PRIu64 " %.6f\n", op, n, r, best);
  return 0;
}
