/* tests/heap/poison/run.sh: the calls of peek.expect against a C build of peek.clvr, one
 * line each. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

uint64_t fresh(uint64_t n);
uint8_t slack(uint64_t n);
uint64_t grown(uint64_t n, bool twice);

int main(void) {
  static const uint64_t fs[] = {4, 100, 20000};
  for (unsigned i = 0; i < 3; i++) printf("fresh %llu: %llu\n", (unsigned long long)fs[i], (unsigned long long)fresh(fs[i]));
  static const uint64_t ss[] = {8, 13};
  for (unsigned i = 0; i < 2; i++) printf("slack %llu: %u\n", (unsigned long long)ss[i], (unsigned)slack(ss[i]));
  printf("grown 100000 false: %llu\n", (unsigned long long)grown(100000, false));
  printf("grown 100000 true: %llu\n", (unsigned long long)grown(100000, true));
  return 0;
}
