/* SPEC-v3 §2.13: borrowed heap values read by generic code are second references.
 * Compiled together with the C of tests/cases/heap_generic_borrow_share.clvr (included
 * below, so `clv_heap_used`, a static of the runtime, is visible): every export runs a few
 * times and the heap must be empty after each call (every block made by the call dropped
 * exactly once). tests/heap/borrow_share/run.sh builds it plain and with ASan + UBSan. */
#include CLV_GENERATED

#include <stdio.h>

static int fails;

static void check(const char *name, uint64_t (*f)(uint64_t), uint64_t n, uint64_t want) {
  for (int round = 0; round < 3; round++) {
    uint64_t got = f(n);
    if (got != want || clv_heap_used != 0) {
      printf("FAIL %s(%llu) round %d: %llu (want %llu), clv_heap_used = %llu\n", name,
             (unsigned long long)n, round, (unsigned long long)got, (unsigned long long)want,
             (unsigned long long)clv_heap_used);
      fails++;
      return;
    }
  }
  printf("ok   %s(%llu) = %llu, 3 calls, clv_heap_used == 0 after each\n", name,
         (unsigned long long)n, (unsigned long long)want);
}

int main(void) {
  check("keyValueLists", keyValueLists, 5, 5077748u);
  check("keyValueLists", keyValueLists, 0, 3051765u);
  check("setToBuf", setToBuf, 5, 49840u);
  check("nested", nested, 5, 46072u);
  check("closures", closures, 5, 53150u);
  check("audit", audit, 3, 179u);
  return fails ? 1 : 0;
}
