/* bench/tasks/run.sh: times one export of bench/tasks/tasks.clvr, best of REPS runs.
 * Usage: driver PROG A B C REPS -> "PROG A B C RESULT SECONDS". */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

uint64_t crawl(uint64_t pages, uint64_t workers, uint64_t cost);
uint64_t pipeline(uint64_t n, uint64_t cost);
uint64_t fanout(uint64_t n, uint64_t cost);

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: driver PROG A B C REPS\n"); return 2; }
  const char *p = argv[1];
  uint64_t a = strtoull(argv[2], 0, 10), b = strtoull(argv[3], 0, 10), c = strtoull(argv[4], 0, 10);
  int reps = atoi(argv[5]);
  double best = 1e30;
  uint64_t r = 0;
  for (int k = 0; k < reps; k++) {
    double t0 = now();
    if (!strcmp(p, "crawl")) r = crawl(a, b, c);
    else if (!strcmp(p, "pipeline")) r = pipeline(a, b);
    else if (!strcmp(p, "fanout")) r = fanout(a, b);
    else { fprintf(stderr, "unknown program %s\n", p); return 2; }
    double t = now() - t0;
    if (t < best) best = t;
  }
  printf("%s %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %.6f\n", p, a, b, c, r, best);
  return 0;
}
