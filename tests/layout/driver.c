// Driver of tests/layout/run.sh: one line per call, `name value`. Built with the counts of
// the deep runs on the command line.
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef TRAP_RETURN
uint32_t trapCycle(uint64_t n, uint64_t d, uint64_t *out);
uint32_t cycle(uint64_t n, uint64_t *out);
void clv_reset(void);
int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 10, r = 0;
  uint32_t s = trapCycle(n, 2, &r);
  printf("trapCycle %u %" PRIu64 "\n", s, r);
  s = trapCycle(n, 0, &r);
  printf("trapCycle %u\n", s);
  s = cycle(5, &r);
  printf("trapped %u\n", s);
  clv_reset();
  s = cycle(n, &r);
  printf("cycle %u %" PRIu64 "\n", s, r);
  return 0;
}
#else
uint64_t cycle(uint64_t n);
uint64_t unitCycle(uint64_t n);
uint64_t interpret(const uint8_t *code, uint64_t len, uint64_t fuel);
uint64_t selfCall(uint64_t n);
uint64_t trapCycle(uint64_t n, uint64_t d);
uint64_t handles(uint64_t n);
int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 10;
  const uint8_t code[5] = {0, 1, 2, 1, 0};
  printf("cycle %" PRIu64 "\n", cycle(n));
  printf("unitCycle %" PRIu64 "\n", unitCycle(n));
  printf("interpret %" PRIu64 "\n", interpret(code, 5, n));
  printf("selfCall %" PRIu64 "\n", selfCall(n));
  printf("trapCycle %" PRIu64 "\n", trapCycle(n, 2));
  printf("handles %" PRIu64 "\n", handles(9));
  return 0;
}
#endif
