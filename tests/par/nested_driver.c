/* tests/par/run.sh: the nested fork-join programs of tests/cases/conc_nested.clvr at sizes
 * where the work-stealing runtime forks deeply (recursion, a `par for` in a `par for`,
 * parallel `let`s in components, zipped chunks). Prints one line per call: a result or an
 * FNV-1a-64 of the output buffer. Every build and thread count must print the same lines
 * as the -DCLEVER_RT_SEQUENTIAL build, and the TSan builds must stay silent. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

uint64_t pfib(uint64_t n);
uint64_t treeSum(const uint8_t *v, uint64_t v_len);
void sort(uint8_t *a, uint64_t a_len, uint8_t *t, uint64_t t_len);
void zipSizes(uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len);
uint64_t nqueens(uint64_t n);
void nest(uint8_t *buf, uint64_t buf_len, uint64_t n);
void nestCall(uint8_t *buf, uint64_t buf_len, uint64_t n);
uint64_t mixed(uint64_t a);

static uint64_t fnv(const void *p, uint64_t n) {
  const uint8_t *b = p;
  uint64_t h = 0xcbf29ce484222325u;
  for (uint64_t k = 0; k < n; k++) h = (h ^ b[k]) * 0x100000001b3u;
  return h;
}

int main(void) {
  printf("pfib %" PRIu64 "\n", pfib(22));
  uint64_t n = 100003;
  uint64_t *a = malloc(n * 8), *t = calloc(n, 8);
  for (uint64_t i = 0; i < n; i++) a[i] = (i * 0x9E3779B97F4A7C15u) >> 20;
  printf("treeSum %" PRIu64 "\n", treeSum((uint8_t *)a, n));
  sort((uint8_t *)a, n, (uint8_t *)t, n);
  for (uint64_t i = 1; i < n; i++)
    if (a[i - 1] > a[i]) { printf("sort: not sorted at %" PRIu64 "\n", i); return 1; }
  printf("sort %016" PRIx64 "\n", fnv(a, n * 8));
  uint32_t *x = calloc(n / 3 + 1, 4), *y = malloc(n * 4);
  for (uint64_t i = 0; i < n; i++) y[i] = (uint32_t)(i * 2654435761u);
  zipSizes((uint8_t *)x, n / 3 + 1, (uint8_t *)y, n);
  printf("zipSizes %016" PRIx64 "\n", fnv(x, (n / 3 + 1) * 4));
  printf("nqueens %" PRIu64 "\n", nqueens(9));
  for (uint64_t i = 0; i < n; i++) a[i] = 0;
  nest((uint8_t *)a, n, 97);
  printf("nest %016" PRIx64 "\n", fnv(a, n * 8));
  nestCall((uint8_t *)a, n, 31);
  printf("nestCall %016" PRIx64 "\n", fnv(a, n * 8));
  printf("mixed %" PRIu64 "\n", mixed(12345));
  return 0;
}
