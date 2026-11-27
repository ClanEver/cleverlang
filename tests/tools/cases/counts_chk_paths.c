/* Counting build of tests/cases/chk_paths.clvr (tests/tools/profile.py). */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
uint64_t paths8(const uint8_t *, bool, bool, bool);
uint64_t paths16(const uint8_t *, bool, bool, bool, bool);
uint64_t afterArm(const uint8_t *, uint64_t);
uint64_t afterLoop(const uint8_t *, uint64_t, uint64_t);
uint64_t reassigned(const uint8_t *, uint64_t, uint64_t);
int main(void) {
  uint64_t a[16];
  for (int i = 0; i < 16; i++) a[i] = 100 + i;
  const uint8_t *p = (const uint8_t *)a;
  uint64_t r = paths8(p, 1, 1, 0) + paths16(p, 1, 0, 1, 0) + afterArm(p, 3) +
               afterLoop(p, 3, 10) + reassigned(p, 2, 7) + reassigned(p, 9, 7);
  printf("%llu\n", (unsigned long long)r);
  return 0;
}
