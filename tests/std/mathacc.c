/* tests/models/mathref.py acc: read `name a [b]` lines (float bits in hex), print each result's bits. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

uint64_t exp64(uint64_t), ln64(uint64_t), log2_64(uint64_t), log10_64(uint64_t),
    pow64(uint64_t, uint64_t), sin64(uint64_t), cos64(uint64_t), tan64(uint64_t),
    atan64(uint64_t), atan2_64(uint64_t, uint64_t);
uint32_t exp32(uint32_t), ln32(uint32_t), tanh32(uint32_t), pow32(uint32_t, uint32_t), sin32(uint32_t),
    cos32(uint32_t), tan32(uint32_t), atan2_32(uint32_t, uint32_t);

int main(void) {
  char name[32];
  uint64_t a, b;
  char line[256];
  while (fgets(line, sizeof line, stdin)) {
    b = 0;
    if (sscanf(line, "%31s %" SCNx64 " %" SCNx64, name, &a, &b) < 2) continue;
    uint64_t r = 0;
#define F1(n) else if (!strcmp(name, #n)) r = n(a);
#define F2(n) else if (!strcmp(name, #n)) r = n(a, b);
#define G1(n) else if (!strcmp(name, #n)) r = n((uint32_t)a);
#define G2(n) else if (!strcmp(name, #n)) r = n((uint32_t)a, (uint32_t)b);
    if (0) {}
    F1(exp64) F1(ln64) F1(log2_64) F1(log10_64) F2(pow64) F1(sin64) F1(cos64) F1(tan64)
    F1(atan64) F2(atan2_64) G1(exp32) G1(ln32) G1(tanh32) G2(pow32) G1(sin32) G1(cos32) G1(tan32)
    G2(atan2_32)
    else { printf("?\n"); continue; }
    printf("%" PRIx64 "\n", r);
  }
  return 0;
}
