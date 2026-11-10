/* Benchmark driver shared by Clever and every baseline (SPEC-v1 §14.1): the same buffer,
   the same call sequence, one implementation chosen at link time
   (-DHASH=symbol -DDLEN=digest bytes). The symbol has the signature of the Clever export:

     void HASH(uint8_t *out, const uint8_t *msg, uint64_t len);

     ./driver SIZE ITERS

   hashes a SIZE-byte buffer ITERS times. After each call the digest is copied over the
   start of the buffer, so the calls form a dependency chain (nothing can be hoisted or
   run ahead) and the final digest depends on every call. Prints that digest and the
   nanoseconds per call. One tenth of ITERS calls run first, untimed, as warm-up. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void HASH(uint8_t *out, const uint8_t *msg, uint64_t len);

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
  size_t size = argc > 1 ? (size_t)atol(argv[1]) : 1024;
  long iters = argc > 2 ? atol(argv[2]) : 100000;
  uint8_t *buf = malloc(size + DLEN);
  uint8_t out[DLEN];
  if (!buf) return 2;
  uint64_t x = 0x9e3779b97f4a7c15ULL;
  for (size_t i = 0; i < size; i++) {   /* xorshift64 */
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    buf[i] = (uint8_t)(x >> 32);
  }
  size_t fb = size < DLEN ? size : DLEN;
  for (long k = 0; k < iters / 10 + 1; k++) { HASH(out, buf, size); memcpy(buf, out, fb); }
  double t0 = now_ns();
  for (long k = 0; k < iters; k++) { HASH(out, buf, size); memcpy(buf, out, fb); }
  double dt = now_ns() - t0;
  for (int i = 0; i < DLEN; i++) printf("%02x", out[i]);
  printf(" %.3f\n", dt / (double)iters);
  free(buf);
  return 0;
}
