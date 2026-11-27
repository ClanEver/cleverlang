/* bench/vec/run.sh: time one export of vec.clvr. Usage: driver OP N REPS; prints
 * `OP N result best_seconds best_cycles` (best of REPS runs each). */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <libproc.h>
#include <sys/resource.h>

#define OPS(X) X(recPush) X(recIter) X(recSort) X(recSortU) X(strPush) X(strSort) X(strSortU) \
  X(u64Push) X(bytePush) X(capPush) X(mixPush) X(u64Sort) X(u64SortU) X(dupSort) X(binSearch) \
  X(extend) X(retain) X(dedup) X(insRem) X(deque) X(heap) X(mapInsert) X(mapLookup) X(recSortKey) \
  X(u64SortKey)
#define DECL(f) uint64_t f(uint64_t n);
OPS(DECL)
#define ENTRY(f) {#f, f},
static const struct { const char *name; uint64_t (*fn)(uint64_t); } ops[] = {OPS(ENTRY)};

/* this thread's own cycles (all threads of the process; the benchmark has one): far less
 * disturbed by a loaded host than wall time */
static uint64_t cycles(void) {
  struct rusage_info_v4 ri;
  if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ri)) return 0;
  return ri.ri_cycles;
}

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
  uint64_t (*fn)(uint64_t) = 0;
  for (size_t i = 0; i < sizeof ops / sizeof ops[0]; i++)
    if (!strcmp(op, ops[i].name)) fn = ops[i].fn;
  if (!fn) return 2;
  double best = 1e9;
  uint64_t bestc = UINT64_MAX, r = 0;
  for (int k = 0; k < reps; k++) {
    uint64_t c0 = cycles();
    double t0 = now();
    r = fn(n);
    double t = now() - t0;
    uint64_t c = cycles() - c0;
    if (t < best) best = t;
    if (c < bestc) bestc = c;
  }
  printf("%s %" PRIu64 " %" PRIu64 " %.6f %" PRIu64 "\n", op, n, r, best, bestc);
  return 0;
}
