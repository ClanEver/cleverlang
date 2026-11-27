/* SPEC-v3 §4.6: the host's storage for a `--caps=host` build of tests/io/ledger.clvr: the
 * members `Storage_get` / `Storage_set` (their default host symbols) over four balances kept
 * by the host. Written for the test; only the observable behaviour is meant to agree with
 * the model `Ledger`. */
#include <stdint.h>

static uint64_t balance[4];

uint64_t Storage_get(uint64_t k) { return k < 4 ? balance[k] : 0; }

void Storage_set(uint64_t k, uint64_t v) {
  if (k < 4) balance[k] = v;
}
