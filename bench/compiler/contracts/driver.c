/* Driver for the "proofs pay rent" pair (SPEC-v1 §14.3): the same source,
   examples/goldilocks_contracts.clvr, built without and with --use-proofs. It calls
   sumFirst over a 4096-element buffer REPS times and prints the result and ns per element. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

uint64_t sumFirst(const uint8_t *xs, uint64_t len, uint64_t n);

int main(int argc, char **argv) {
  long reps = argc > 1 ? atol(argv[1]) : 20000;
  enum { N = 4096 };
  static uint64_t xs[N];
  uint64_t s = 0x9e3779b97f4a7c15ULL;
  for (int i = 0; i < N; i++) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; xs[i] = s; }
  uint64_t acc = 0;
  for (int k = 0; k < 200; k++) acc ^= sumFirst((const uint8_t *)xs, N, N);
  struct timespec a, b;
  clock_gettime(CLOCK_MONOTONIC, &a);
  for (long k = 0; k < reps; k++) { xs[k & (N - 1)] ^= (uint64_t)k; acc ^= sumFirst((const uint8_t *)xs, N, N); }
  clock_gettime(CLOCK_MONOTONIC, &b);
  double ns = (double)(b.tv_sec - a.tv_sec) * 1e9 + (double)(b.tv_nsec - a.tv_nsec);
  printf("%016llx %.4f\n", (unsigned long long)acc, ns / ((double)reps * N));
  return 0;
}
