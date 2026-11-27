/* SPEC-v3 §4.11: model mode and host mode of tests/cases/eff_storage.clvr on the same 1,000
 * random operation sequences. Built twice: against `clever c` (model mode: the storage is
 * the `Table` record the driver passes) and, with -DHOST, against `clever c --caps=host` and
 * storage_host.c. Each build prints, per sequence, every result and the final entries
 * sorted by key; tests/caps/run.sh compares the two transcripts. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifdef HOST
uint64_t apply(uint64_t op, uint64_t k, uint64_t v);
bool move(uint64_t a, uint64_t b, uint64_t x);
void storage_host_reset(void);
size_t storage_host_dump(uint64_t *keys, uint64_t *vals);
#define APPLY(op, k, v) apply(op, k, v)
#define MOVE(a, b, x) move(a, b, x)
#else
/* the layout of `data Table(val keys: Array<U64, 16>, val vals: Array<U64, 16>, val n: U64)` */
struct Table { uint64_t keys[16]; uint64_t vals[16]; uint64_t n; };
uint64_t apply(uint8_t *s, uint64_t op, uint64_t k, uint64_t v);
bool move(uint8_t *s, uint64_t a, uint64_t b, uint64_t x);
static struct Table table;
#define APPLY(op, k, v) apply((uint8_t *)&table, op, k, v)
#define MOVE(a, b, x) move((uint8_t *)&table, a, b, x)
#endif

static uint64_t rng = UINT64_C(0x2545F4914F6CDD1D);
static uint64_t next(void) { /* xorshift64 */
  rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
  return rng;
}

/* a value: small, near 2^64 (to reach the overflow guards) or anything */
static uint64_t value(void) {
  uint64_t r = next();
  switch (r % 4) {
  case 0: return r >> 56;
  case 1: return UINT64_MAX - (r >> 58);
  default: return next();
  }
}

static void sort(uint64_t *k, uint64_t *v, size_t n) {
  for (size_t i = 1; i < n; i++)
    for (size_t j = i; j > 0 && k[j - 1] > k[j]; j--) {
      uint64_t t = k[j]; k[j] = k[j - 1]; k[j - 1] = t;
      t = v[j]; v[j] = v[j - 1]; v[j - 1] = t;
    }
}

int main(void) {
  uint64_t pool[24];
  for (int i = 0; i < 24; i++) pool[i] = next();
  for (int seq = 0; seq < 1000; seq++) {
#ifdef HOST
    storage_host_reset();
#else
    memset(&table, 0, sizeof table);
#endif
    printf("%d:", seq);
    for (int op = 0; op < 20; op++) {
      uint64_t r = next();
      uint64_t a = pool[next() % 24], b = pool[next() % 24];
      if (r % 5 == 4) printf(" %d", MOVE(a, b, value()) ? 1 : 0);
      else printf(" %llu", (unsigned long long)APPLY(r % 5, a, value()));
    }
    uint64_t ks[16], vs[16];
#ifdef HOST
    size_t n = storage_host_dump(ks, vs);
#else
    size_t n = (size_t)table.n;
    memcpy(ks, table.keys, sizeof ks);
    memcpy(vs, table.vals, sizeof vs);
#endif
    sort(ks, vs, n);
    printf(" |");
    for (size_t i = 0; i < n; i++)
      printf(" %llx=%llx", (unsigned long long)ks[i], (unsigned long long)vs[i]);
    printf("\n");
  }
  return 0;
}
