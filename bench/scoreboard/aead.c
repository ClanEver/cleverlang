/* ChaCha20-Poly1305 seal driver for bench/scoreboard.py: FN (-DFN=symbol) is the seal of
   lib/crypto/chacha20poly1305.clvr,

     void FN(uint8_t *ct, uint64_t ct_len, uint8_t *tag, const uint8_t *key,
             const uint8_t *nonce, const uint8_t *aad, uint64_t aad_len,
             const uint8_t *pt, uint64_t pt_len);

     ./aead SIZE ITERS

   seals one SIZE-byte message (12 bytes of associated data) ITERS times (one tenth of them
   first, untimed) and prints the tag and the nanoseconds per seal. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

void FN(uint8_t *ct, uint64_t ct_len, uint8_t *tag, const uint8_t *key, const uint8_t *nonce,
        const uint8_t *aad, uint64_t aad_len, const uint8_t *pt, uint64_t pt_len);

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: aead SIZE ITERS\n"); return 2; }
  size_t n = (size_t)strtoull(argv[1], NULL, 10);
  long iters = atol(argv[2]);
  uint8_t key[32], nonce[12] = {0, 0, 0, 0, 0, 0, 0, 0x4a, 0, 0, 0, 0}, aad[12], tag[16];
  for (int i = 0; i < 32; i++) key[i] = (uint8_t)i;
  for (int i = 0; i < 12; i++) aad[i] = (uint8_t)(0x50 + i);
  uint8_t *pt = malloc(n + 1), *ct = malloc(n + 1);
  for (size_t j = 0; j < n; j++) pt[j] = (uint8_t)((j * 7) & 0xff);
  for (long k = 0; k < iters / 10 + 1; k++) FN(ct, n, tag, key, nonce, aad, 12, pt, n);
  double t0 = now_ns();
  for (long k = 0; k < iters; k++) FN(ct, n, tag, key, nonce, aad, 12, pt, n);
  double dt = now_ns() - t0;
  FN(ct, n, tag, key, nonce, aad, 12, pt, n);
  for (int i = 0; i < 16; i++) printf("%02x", tag[i]);
  printf(" %.3f\n", dt / (double)iters);
  free(pt);
  free(ct);
  return 0;
}
