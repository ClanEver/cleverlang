/* Pasta field arithmetic: lib/crypto/pasta.clvr (Clever) against zakura-pasta-curves 4.0.0
   with Zakura's aarch64 features (hand-written assembly multiply and square).
   First checks 1.6 million random and edge-case operations per field for equality, then
   times multiply latency, square latency and multiply throughput (four independent chains),
   alternating the two implementations, best of 9.  bench/crypto/pasta/run.sh builds it. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
typedef void (*F2)(uint64_t *, const uint64_t *, const uint64_t *);
typedef void (*F1)(uint64_t *, const uint64_t *);
typedef void (*FC)(uint64_t *, const uint64_t *, uint32_t);
typedef void (*FS)(uint64_t *, uint32_t);
#define DECL(p) void p##_mul(uint64_t*,const uint64_t*,const uint64_t*); void p##_sq(uint64_t*,const uint64_t*); \
  void p##_add(uint64_t*,const uint64_t*,const uint64_t*); void p##_sub(uint64_t*,const uint64_t*,const uint64_t*); \
  void p##_mul_chain(uint64_t*,const uint64_t*,uint32_t); void p##_sq_chain(uint64_t*,uint32_t); void p##_mul_tput(uint64_t*,const uint64_t*,uint32_t);
DECL(fp) DECL(fq) DECL(rs_fp) DECL(rs_fq)
struct impl { F2 mul, add, sub; F1 sq; FC chain, tput; FS sqchain; };
#define IMPL(p) { p##_mul, p##_add, p##_sub, p##_sq, p##_mul_chain, p##_mul_tput, p##_sq_chain }
static const struct impl CLV[2] = { IMPL(fp), IMPL(fq) }, RS[2] = { IMPL(rs_fp), IMPL(rs_fq) };
static const uint64_t MOD[2][4] = {{0x992d30ed00000001, 0x224698fc094cf91b, 0, 0x4000000000000000},
                                   {0x8c46eb2100000001, 0x224698fc0994a8dd, 0, 0x4000000000000000}};
static uint64_t r64(void) { return ((uint64_t)rand() << 62) ^ ((uint64_t)rand() << 31) ^ (uint64_t)rand(); }
static int below(const uint64_t *a, const uint64_t *m) {
  for (int i = 3; i >= 0; i--) { if (a[i] < m[i]) return 1; if (a[i] > m[i]) return 0; }
  return 0;
}
static void rnd(uint64_t *a, int kind, const uint64_t *m) {
  do {
    for (int i = 0; i < 4; i++) a[i] = r64();
    a[3] &= 0x7fffffffffffffff;
    if (kind == 1) { memcpy(a, m, 32); a[0] -= 1 + (uint64_t)(rand() % 3); }   /* m-1, m-2, m-3 */
    if (kind == 2) { memset(a, 0, 32); a[0] = (uint64_t)(rand() % 3); }        /* 0, 1, 2 */
    if (kind == 3) { a[3] = 0x3fffffffffffffff; a[2] = ~0ull; }                /* just below 2^254 */
  } while (!below(a, m));
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
int main(void) {
  for (int f = 0; f < 2; f++) {
    const struct impl *c = &CLV[f], *r = &RS[f];
    srand(5 + f);
    int bad = 0;
    uint64_t a[4], b[4], o1[4], o2[4];
    for (int i = 0; i < 400000; i++) {
      rnd(a, i % 5, MOD[f]); rnd(b, (i / 5) % 5, MOD[f]);
      c->mul(o1, a, b); r->mul(o2, a, b); bad += !!memcmp(o1, o2, 32);
      c->sq(o1, a); r->sq(o2, a); bad += !!memcmp(o1, o2, 32);
      c->add(o1, a, b); r->add(o2, a, b); bad += !!memcmp(o1, o2, 32);
      c->sub(o1, a, b); r->sub(o2, a, b); bad += !!memcmp(o1, o2, 32);
    }
    printf("%s: mismatches against zakura-pasta-curves: %d / 1600000\n", f ? "Fq" : "Fp", bad);
    const uint32_t N = 2000000;
    uint64_t x[16], y[4];
    double best[6] = {1e9, 1e9, 1e9, 1e9, 1e9, 1e9}, t;
#define TIME(k, expr) do { t = now(); expr; t = (now() - t) / N; if (t < best[k]) best[k] = t; } while (0)
    for (int round = 0; round < 9; round++) {
      for (int j = 0; j < 16; j += 4) rnd(x + j, 0, MOD[f]);
      rnd(y, 0, MOD[f]);
      if (round & 1) { TIME(0, c->chain(x, y, N)); TIME(1, r->chain(x, y, N)); }
      else { TIME(1, r->chain(x, y, N)); TIME(0, c->chain(x, y, N)); }
      if (round & 1) { TIME(2, c->sqchain(x, N)); TIME(3, r->sqchain(x, N)); }
      else { TIME(3, r->sqchain(x, N)); TIME(2, c->sqchain(x, N)); }
      if (round & 1) { TIME(4, c->tput(x, y, N / 4)); TIME(5, r->tput(x, y, N / 4)); }
      else { TIME(5, r->tput(x, y, N / 4)); TIME(4, c->tput(x, y, N / 4)); }
    }
    printf("  ns per operation, best of 9   Clever  Zakura   Clever/Zakura\n");
    printf("  multiply latency             %6.2f  %6.2f   %.3f\n", best[0], best[1], best[0] / best[1]);
    printf("  square latency               %6.2f  %6.2f   %.3f\n", best[2], best[3], best[2] / best[3]);
    printf("  multiply throughput          %6.2f  %6.2f   %.3f\n", best[4], best[5], best[4] / best[5]);
  }
  return 0;
}
