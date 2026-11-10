/* Benchmark driver shared by Clever and the Rust baselines: the same buffers, the same
   call sequence, one implementation chosen at link time (-DFN=name). Prints the
   checksum of the final value and the time per scalar multiplication.

     ./driver ITERS

   The loop is the iteration of RFC 7748 §5.2: (k, u) <- (X25519(k, u), k), starting from
   k = u = 9. After 1 and 1000 iterations k is the value the RFC publishes; the driver
   prints the first 8 bytes of k as the checksum. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void FN(uint8_t *out, const uint8_t *k, const uint8_t *u);

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
  long iters = argc > 1 ? atol(argv[1]) : 1000;
  uint8_t k[32] = {9}, u[32] = {9}, r[32];
  for (int i = 0; i < 50; i++) { FN(r, k, u); }   /* warm up, result discarded */
  double t0 = now_ns();
  for (long i = 0; i < iters; i++) {
    FN(r, k, u);
    memcpy(u, k, 32);
    memcpy(k, r, 32);
  }
  double dt = now_ns() - t0;
  for (int i = 0; i < 32; i++) printf("%02x", k[i]);
  printf(" %.1f\n", dt / (double)iters);
  return 0;
}
