/* Collections driver for bench/scoreboard.py (the `vec` rows; SPEC-v3 §17.4): FN (-DFN=symbol)
   is an export of bench/vec/vec.clvr, `uint64_t FN(uint64_t n)`, which builds its input of n
   elements and runs one operation over it (a sort, n searches, n deque steps, ...), returning
   a checksum. Rust's side of the same work is bench/vec/run.sh.

     ./vecops N ITERS

   calls FN(N) ITERS times (one tenth of them first, untimed) and prints FN(N) and the
   nanoseconds per element. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

uint64_t FN(uint64_t n);

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: vecops N ITERS\n"); return 2; }
  uint64_t n = strtoull(argv[1], NULL, 10);
  long iters = atol(argv[2]);
  volatile uint64_t sink = 0;
  for (long k = 0; k < iters / 10 + 1; k++) sink ^= FN(n);
  double t0 = now_ns();
  for (long k = 0; k < iters; k++) sink ^= FN(n);
  double dt = now_ns() - t0;
  printf("%016llx %.3f\n", (unsigned long long)FN(n), dt / ((double)iters * (double)n));
  return 0;
}
