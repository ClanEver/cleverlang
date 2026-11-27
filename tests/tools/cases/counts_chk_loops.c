/* Counting build of tests/cases/chk_loops.clvr (tests/tools/profile.py): calls whose guard
   executions are counted by hand there. */
#include <stdint.h>
#include <stdio.h>
uint64_t halves(const uint8_t *, uint64_t, uint64_t);
uint64_t grows(const uint8_t *, uint64_t, uint64_t);
uint64_t even(const uint8_t *, uint64_t);
uint64_t twice4(const uint8_t *, uint64_t);
uint64_t wrapped(const uint8_t *, uint64_t);
int main(void) {
  uint64_t a[16];
  for (int i = 0; i < 16; i++) a[i] = 100 + i;
  const uint8_t *p = (const uint8_t *)a;
  uint64_t r = grows(p, 0, 5) + halves(p, 3, 10) + even(p, 4) + twice4(p, 3) + wrapped(p, 5);
  printf("%llu\n", (unsigned long long)r);
  return 0;
}
