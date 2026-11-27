/* bench/hash/run.sh: time one export of hash.clvr. Usage:
 *   driver bytes LEN COUNT REPS IMPL     (IMPL: fold, fold-seeded, sip13, sip24)
 *   driver u64 COUNT REPS IMPL
 * prints `IMPL sum best_seconds` (best of REPS), as bench/hash/rust does. The input is the
 * splitmix64 byte stream of bench/hash/rust's `input`. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

uint64_t foldBytes(const uint8_t *inp, uint64_t inp_len, uint64_t len, uint64_t count);
uint64_t sip13Bytes(const uint8_t *inp, uint64_t inp_len, uint64_t len, uint64_t count);
uint64_t sip24Bytes(const uint8_t *inp, uint64_t inp_len, uint64_t len, uint64_t count);
uint64_t foldU64(uint64_t count);
uint64_t foldSeededBytes(const uint8_t *inp, uint64_t inp_len, uint64_t len, uint64_t count,
                         uint64_t seed);
uint64_t foldSeededU64(uint64_t count, uint64_t seed);
/* -DSEEDED: linked with seeded.clvr (fold-seeded only); else with hash.clvr */
uint64_t sip13U64(uint64_t count);
uint64_t sip24U64(uint64_t count);

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  if (argc < 5) return 2;
  int bytes = !strcmp(argv[1], "bytes");
  uint64_t len = bytes ? strtoull(argv[2], 0, 10) : 0;
  uint64_t count = strtoull(argv[bytes ? 3 : 2], 0, 10);
  int reps = atoi(argv[argc - 2]);
  const char *impl = argv[argc - 1];
  uint64_t n = 4096 + len;
  uint8_t *buf = malloc(n + 8);
  uint64_t s = 1;
  for (uint64_t i = 0; i < n; i += 8) {
    s += 0x9E3779B97F4A7C15ull;
    uint64_t z = s;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    z ^= z >> 31;
    for (int k = 0; k < 8 && i + k < n; k++) buf[i + k] = (uint8_t)(z >> (8 * k));
  }
  /* a seed the compiler cannot see: the process's own clock */
  uint64_t seed = (uint64_t)now() * 0x9E3779B97F4A7C15ull ^ (uint64_t)(uintptr_t)buf;
  double best = 1e9;
  uint64_t r = 0;
  for (int k = 0; k < reps; k++) {
    double t0 = now();
#ifdef SEEDED
    if (bytes && !strcmp(impl, "fold-seeded")) r = foldSeededBytes(buf, n, len, count, seed);
    else if (!strcmp(impl, "fold-seeded")) r = foldSeededU64(count, seed);
    else return 2;
#else
    (void)seed;
    if (bytes && !strcmp(impl, "fold")) r = foldBytes(buf, n, len, count);
    else if (bytes && !strcmp(impl, "sip13")) r = sip13Bytes(buf, n, len, count);
    else if (bytes && !strcmp(impl, "sip24")) r = sip24Bytes(buf, n, len, count);
    else if (!strcmp(impl, "fold")) r = foldU64(count);
    else if (!strcmp(impl, "sip13")) r = sip13U64(count);
    else if (!strcmp(impl, "sip24")) r = sip24U64(count);
    else return 2;
#endif
    double t = now() - t0;
    if (t < best) best = t;
  }
  printf("%s %" PRIu64 " %.6f\n", impl, r, best);
  return 0;
}
