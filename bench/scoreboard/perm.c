/* Poseidon2 driver for bench/scoreboard.py, shared by Clever (examples/poseidon2.clv,
   poseidon2_lazy.clv) and qp-poseidon-core (bench/poseidon2/rust-baseline): FN (-DFN=symbol) is
   `uint64_t FN(uint32_t n)`, n chained width-12 Goldilocks permutations from the state
   [0..11], returning the xor of the output lanes.

     ./perm N ITERS

   calls FN(N) ITERS times (one tenth of them first, untimed) and prints FN(N) and the
   nanoseconds per permutation. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

uint64_t FN(uint32_t n);

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: perm N ITERS\n"); return 2; }
  uint32_t n = (uint32_t)strtoul(argv[1], NULL, 10);
  long iters = atol(argv[2]);
  volatile uint64_t sink = 0;
  for (long k = 0; k < iters / 10 + 1; k++) sink ^= FN(n);
  double t0 = now_ns();
  for (long k = 0; k < iters; k++) sink ^= FN(n);
  double dt = now_ns() - t0;
  printf("%016llx %.3f\n", (unsigned long long)FN(n), dt / ((double)iters * n));
  return 0;
}
