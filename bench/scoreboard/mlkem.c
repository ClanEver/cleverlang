/* ML-KEM-768 driver for bench/scoreboard.py, shared by Clever (lib/crypto/mlkem768.clvr)
   and libcrux: the implementation is chosen at link time with -DPFX= (empty for Clever,
   rs_ for the baseline), the operation at run time.

     ./mlkem keygen|encaps|decaps ITERS

   keygen: (ek, dk) = KeyGen_internal(d, z), then d <- ek[0..32], z <- dk[0..32] (a chain).
   encaps: one untimed keygen, then (ct, ss) = Encaps_internal(ek, m), m <- ss.
   decaps: one untimed keygen and encaps, then ss = Decaps(dk, ct), ct[0..32] ^= ss: after
           the first call the ciphertexts are invalid and every call takes the implicit
           rejection path, which costs the same (no branch on the comparison).
   One tenth of ITERS calls run first, untimed. Prints a checksum of the final outputs
   and the nanoseconds per call; every implementation must print the same checksum. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define KEYGEN CAT(PFX, mlkem768Keygen)
#define ENCAPS CAT(PFX, mlkem768Encaps)
#define DECAPS CAT(PFX, mlkem768Decaps)
void KEYGEN(uint8_t *ek, uint8_t *dk, const uint8_t *d, const uint8_t *z);
void ENCAPS(uint8_t *ct, uint8_t *ss, const uint8_t *ek, const uint8_t *m);
void DECAPS(uint8_t *ss, const uint8_t *dk, const uint8_t *ct);

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static uint8_t ek[1184], dk[2400], ct[1088], ss[32], d[32], z[32], m[32];

static void step(int op) {
  if (op == 0) { KEYGEN(ek, dk, d, z); memcpy(d, ek, 32); memcpy(z, dk, 32); }
  else if (op == 1) { ENCAPS(ct, ss, ek, m); memcpy(m, ss, 32); }
  else { DECAPS(ss, dk, ct); for (int i = 0; i < 32; i++) ct[i] ^= ss[i]; }
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: mlkem keygen|encaps|decaps ITERS\n"); return 2; }
  int op = !strcmp(argv[1], "keygen") ? 0 : !strcmp(argv[1], "encaps") ? 1 : 2;
  long iters = atol(argv[2]);
  uint64_t x = 0x9e3779b97f4a7c15ULL;
  for (int i = 0; i < 32; i++) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17; d[i] = (uint8_t)(x >> 32);
    x ^= x << 13; x ^= x >> 7; x ^= x << 17; z[i] = (uint8_t)(x >> 32);
    x ^= x << 13; x ^= x >> 7; x ^= x << 17; m[i] = (uint8_t)(x >> 32);
  }
  if (op > 0) KEYGEN(ek, dk, d, z);
  if (op > 1) ENCAPS(ct, ss, ek, m);
  for (long k = 0; k < iters / 10 + 1; k++) step(op);
  double t0 = now_ns();
  for (long k = 0; k < iters; k++) step(op);
  double dt = now_ns() - t0;
  uint64_t h = 0xcbf29ce484222325ULL;
  const uint8_t *o = op == 0 ? ek : op == 1 ? ct : ss;
  size_t len = op == 0 ? sizeof ek : op == 1 ? sizeof ct : sizeof ss;
  for (size_t i = 0; i < len; i++) h = (h ^ o[i]) * 0x100000001b3ULL;
  for (size_t i = 0; op != 0 && i < 32; i++) h = (h ^ ss[i]) * 0x100000001b3ULL;
  printf("%016llx %.3f\n", (unsigned long long)h, dt / (double)iters);
  return 0;
}
