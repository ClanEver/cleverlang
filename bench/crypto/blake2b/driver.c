/* BLAKE2b timing: Clever (lib/crypto/blake2b.clvr through `clever c`) against the Rust
 * crates blake2b_simd and blake2 (RustCrypto), all in one process, one thread, the
 * variants alternating round by round; per size the best round of each is reported.
 * Every variant's digest is compared with the others first. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void blake2b512(uint8_t *out, const uint8_t *msg, uint64_t len);
uint8_t *blake2b(const uint8_t *msg, uint64_t len, uint64_t outLen);
uint8_t *clv_bytes_data(uint8_t *);
void clv_drop(uint8_t *);
void rs_simd_512(const uint8_t *msg, size_t len, uint8_t *out);
void rs_rc_512(const uint8_t *msg, size_t len, uint8_t *out);

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void clv_array(const uint8_t *m, size_t n, uint8_t *out) { blake2b512(out, m, n); }
static void clv_bytes(const uint8_t *m, size_t n, uint8_t *out) {
  uint8_t *h = blake2b(m, n, 64);
  memcpy(out, clv_bytes_data(h), 64);
  clv_drop(h);
}

typedef void (*hashfn)(const uint8_t *, size_t, uint8_t *);
static const char *names[] = {"clever (array out)", "clever (Bytes out)", "blake2b_simd", "blake2 (RustCrypto)"};
static hashfn fns[] = {clv_array, clv_bytes, rs_simd_512, rs_rc_512};
enum { NV = 4 };

int main(int argc, char **argv) {
  int rounds = argc > 1 ? atoi(argv[1]) : 15;
  static const size_t sizes[] = {64, 1024, 16384, 1 << 20};
  uint8_t *msg = malloc(1 << 20);
  for (size_t i = 0; i < (1u << 20); i++) msg[i] = (uint8_t)(i * 131 + 7);
  for (size_t s = 0; s < sizeof sizes / sizeof *sizes; s++) {
    size_t n = sizes[s];
    uint8_t ref[64], out[64];
    fns[0](msg, n, ref);
    for (int v = 1; v < NV; v++) {
      fns[v](msg, n, out);
      if (memcmp(out, ref, 64)) { printf("MISMATCH %s at %zu bytes\n", names[v], n); return 1; }
    }
    /* about 20 ms of hashing per round per variant */
    size_t iters = (size_t)(20e6 / (n + 128)) + 1;
    double best[NV];
    for (int v = 0; v < NV; v++) best[v] = 1e30;
    volatile uint8_t sink = 0;
    for (int r = 0; r < rounds; r++) {
      for (int v = 0; v < NV; v++) {
        double t0 = now();
        for (size_t k = 0; k < iters; k++) { fns[v](msg, n, out); sink ^= out[k & 63]; }
        double t = (now() - t0) / (double)iters;
        if (t < best[v]) best[v] = t;
      }
    }
    for (int v = 0; v < NV; v++)
      printf("%8zu B  %-22s %10.1f ns/hash  %8.1f MB/s  (clever-array / this = %.3f)\n",
             n, names[v], best[v] * 1e9, (double)n / best[v] / 1e6, best[v] > 0 ? best[0] / best[v] : 0);
    (void)sink;
  }
  return 0;
}
