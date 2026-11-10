/* Driver of tests/tools/profile.sh: hot(n) and cold(n / 50) inside the region; with a
   third argument M, touches M MiB of memory first (for the RSS check). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "clever_prof.h"
uint64_t hot(uint64_t, uint64_t);
uint64_t cold(uint64_t, uint64_t);
int main(int argc, char** argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 100000000;
  uint64_t mib = argc > 2 ? strtoull(argv[2], 0, 10) : 0;
  volatile unsigned char* m = 0;
  if (mib) {
    m = malloc(mib << 20);
    if (!m) return 2;
    for (uint64_t i = 0; i < (mib << 20); i += 4096) m[i] = (unsigned char)i;
  }
  clv_prof_begin();
  uint64_t r = hot(1, n) ^ cold(2, n / 50);
  clv_prof_end();
  printf("%llu %d\n", (unsigned long long)r, m ? m[4096] : 0);
  return 0;
}
