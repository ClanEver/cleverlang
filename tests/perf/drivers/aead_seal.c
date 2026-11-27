/* ChaCha20-Poly1305 seals (lib/crypto/chacha20poly1305.clvr) between clv_prof_begin /
   clv_prof_end, for tests/perf/expect/chacha20poly1305.toml and `clever profile`.
   Usage: aead_seal SIZE REPS
   Seals one SIZE-byte message (12 bytes of associated data) REPS times in the region and
   prints the tag. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "clever_prof.h"
void chacha20poly1305_seal(uint8_t *ct, uint64_t ct_len, uint8_t *tag, const uint8_t *key,
                           const uint8_t *nonce, const uint8_t *aad, uint64_t aad_len,
                           const uint8_t *pt, uint64_t pt_len);
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s SIZE REPS\n", argv[0]); return 2; }
  uint64_t n = strtoull(argv[1], 0, 10);
  long reps = strtol(argv[2], 0, 10);
  uint8_t key[32], nonce[12] = {0, 0, 0, 0, 0, 0, 0, 0x4a, 0, 0, 0, 0}, aad[12], tag[16];
  for (int i = 0; i < 32; i++) key[i] = (uint8_t)i;
  for (int i = 0; i < 12; i++) aad[i] = (uint8_t)(0x50 + i);
  uint8_t *pt = malloc(n + 1), *ct = malloc(n + 1);
  if (!pt || !ct) return 2;
  for (uint64_t j = 0; j < n; j++) pt[j] = (uint8_t)((j * 7) & 0xff);
  chacha20poly1305_seal(ct, n, tag, key, nonce, aad, 12, pt, n);
  clv_prof_begin();
  for (long r = 0; r < reps; r++) chacha20poly1305_seal(ct, n, tag, key, nonce, aad, 12, pt, n);
  clv_prof_end();
  for (int i = 0; i < 16; i++) printf("%02x", tag[i]);
  printf("\n");
  return 0;
}
