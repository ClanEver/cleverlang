/* bench/vec/run.sh: time one export of vec.clv. Usage: driver OP N REPS; prints
 * `OP N result best_seconds` (best of REPS runs). */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

uint64_t recPush(uint64_t n);
uint64_t recIter(uint64_t n);
uint64_t recSort(uint64_t n);
uint64_t strPush(uint64_t n);
uint64_t strSort(uint64_t n);
uint64_t mapInsert(uint64_t n);
uint64_t mapLookup(uint64_t n);
uint64_t u64Push(uint64_t n);
uint64_t bytePush(uint64_t n);
uint64_t capPush(uint64_t n);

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
    double t0 = now();
    if (!strcmp(op, "recPush")) r = recPush(n);
    else if (!strcmp(op, "recIter")) r = recIter(n);
    else if (!strcmp(op, "recSort")) r = recSort(n);
    else if (!strcmp(op, "strPush")) r = strPush(n);
    else if (!strcmp(op, "strSort")) r = strSort(n);
    else if (!strcmp(op, "mapInsert")) r = mapInsert(n);
    else if (!strcmp(op, "mapLookup")) r = mapLookup(n);
    else if (!strcmp(op, "u64Push")) r = u64Push(n);
    else if (!strcmp(op, "bytePush")) r = bytePush(n);
    else if (!strcmp(op, "capPush")) r = capPush(n);
    else return 2;
    double t = now() - t0;
    if (t < best) best = t;
  }
  printf("%s %" PRIu64 " %" PRIu64 " %.6f\n", op, n, r, best);
  return 0;
}
