/* Benchmark driver shared by Clever and the Rust baselines (SPEC-v1 §14.1): the same
   buffers, the same call sequence, one implementation chosen at link time (-DMUL=name
   -DLIMBS=n). Prints the checksum of the final value and the time per multiplication.

     ./driver ITERS

   The loop is a dependency chain, x <- x * y (through a second buffer, because the
   destination of a Clever `&mut` may not alias a source), so it measures latency. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

void MUL(uint64_t *r, const uint64_t *a, const uint64_t *b);

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
  long iters = argc > 1 ? atol(argv[1]) : 1000000;
  /* reduced Montgomery-form inputs: small limbs keep them below both moduli */
  uint64_t x[LIMBS], y[LIMBS], t[LIMBS];
  for (int i = 0; i < LIMBS; i++) {
    x[i] = 0x0123456789abcdefULL * (uint64_t)(i + 1) + 0x9e3779b97f4a7c15ULL * (uint64_t)(i * i + 3);
    y[i] = 0xfedcba9876543210ULL * (uint64_t)(i + 7) + 0xbf58476d1ce4e5b9ULL * (uint64_t)(i + 1);
  }
  x[LIMBS - 1] &= 0x0fffffffffffffffULL;
  y[LIMBS - 1] &= 0x0fffffffffffffffULL;
  for (int k = 0; k < 1000; k++) { MUL(t, x, y); MUL(x, t, y); }   /* warm up */
  double t0 = now_ns();
  for (long k = 0; k < iters; k += 2) { MUL(t, x, y); MUL(x, t, y); }
  double dt = now_ns() - t0;
  uint64_t sum = 0;
  for (int i = 0; i < LIMBS; i++) sum ^= x[i] * (uint64_t)(2 * i + 1);
  printf("%016llx %.3f\n", (unsigned long long)sum, dt / (double)iters);
  return 0;
}
