#include <stdint.h>
#include <stdio.h>

extern uint64_t compute(uint64_t x, uint64_t y);

#ifdef HOST
static int host_called = 0;

/* Foreign C implementation called ONLY in --caps=host mode! */
uint64_t fastMix(uint64_t x, uint64_t y) {
  host_called++;
  return x * 3u + y + 999u;
}
#endif

int main(void) {
  uint64_t r = compute(10u, 5u);
#ifdef HOST
  if (host_called != 1 || r != 1034u) {
    fprintf(stderr, "FAIL host: called=%d r=%llu\n", host_called, (unsigned long long)r);
    return 1;
  }
  printf("host ok: %llu\n", (unsigned long long)r);
#else
  if (r != 135u) {
    fprintf(stderr, "FAIL model: r=%llu\n", (unsigned long long)r);
    return 1;
  }
  printf("model ok: %llu\n", (unsigned long long)r);
#endif
  return 0;
}
