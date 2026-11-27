/* One Vesta MSM (lib/crypto/vesta.clvr) between clv_prof_begin / clv_prof_end, for
   `clever profile` and counting builds (SPEC-v2 §7.1, §7.3, tests/perf/expect).
   Usage: vesta_msm DATA n c [reps]
   DATA: 8n canonical base limbs (x, y) then 4n scalar limbs, little-endian u64, as
   bench/crypto/pasta/msm_census.py --data-only writes it (bases lifted by the Python model).
   Prints the affine result limbs (checked by the caller against DATA.expect). With reps > 1
   the MSM runs reps times inside the region (for profiles that need more samples). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "clever_prof.h"
uint64_t vesta_msm_scratch_len(uint64_t, uint64_t);
_Bool vesta_msm(uint64_t*, const uint64_t*, uint64_t, const uint64_t*, uint64_t, uint64_t*,
                uint64_t, uint64_t, uint64_t);
void vesta_to_mont(uint64_t*, uint64_t, uint64_t);
int main(int argc, char** argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s DATA n c [reps]\n", argv[0]); return 2; }
  uint64_t n = strtoull(argv[2], 0, 10), c = strtoull(argv[3], 0, 10);
  long reps = argc > 4 ? strtol(argv[4], 0, 10) : 1;
  uint64_t* p = malloc(64 * n); uint64_t* s = malloc(32 * n);
  FILE* f = fopen(argv[1], "rb");
  if (!p || !s || !f || fread(p, 8, 8 * n, f) != 8 * n || fread(s, 8, 4 * n, f) != 4 * n) {
    fprintf(stderr, "cannot read %s\n", argv[1]); return 2;
  }
  fclose(f);
  vesta_to_mont(p, 8 * n, n);
  uint64_t L = vesta_msm_scratch_len(n, c);
  uint64_t* sc = calloc(L, 8);
  uint64_t out[8] = {0};
  _Bool id = 0;
  clv_prof_begin();
  for (long r = 0; r < reps; r++) id = vesta_msm(out, p, 8 * n, s, 4 * n, sc, L, n, c);
  clv_prof_end();
  printf("%d", (int)id);
  for (int i = 0; i < 8; i++) printf(" %llu", (unsigned long long)out[i]);
  printf("\n");
  return 0;
}
