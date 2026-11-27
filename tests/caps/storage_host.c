/* SPEC-v3 §4.6, §4.11: a host's key-value storage for `--caps=host` builds of
 * tests/cases/eff_storage.clvr: an open-addressing hash map of 64 slots that holds at most
 * 16 keys (a new key is refused when it is full, as the program's model `Table` refuses it).
 * It implements the members' host symbols `storage_get`, `storage_set` and `storage_remove`;
 * `storage_host_reset` empties it and `storage_host_dump` lists its entries. Written for the
 * test, independently of the model: only the observable behaviour is meant to agree. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { SLOTS = 64, CAPACITY = 16 };
enum { EMPTY = 0, FULL = 1, GONE = 2 };

static struct { uint64_t key, val; int state; } slot[SLOTS];
static unsigned count;

static unsigned home(uint64_t k) { return (unsigned)((k * UINT64_C(0x9E3779B97F4A7C15)) >> 58); }

/* the slot holding `k`, or -1 */
static int find(uint64_t k) {
  unsigned h = home(k);
  for (unsigned i = 0; i < SLOTS; i++) {
    unsigned j = (h + i) % SLOTS;
    if (slot[j].state == EMPTY) return -1;
    if (slot[j].state == FULL && slot[j].key == k) return (int)j;
  }
  return -1;
}

uint64_t storage_get(uint64_t k) {
  int j = find(k);
  return j < 0 ? 0 : slot[j].val;
}

bool storage_set(uint64_t k, uint64_t v) {
  int j = find(k);
  if (j >= 0) { slot[j].val = v; return true; }
  if (count >= CAPACITY) return false;
  unsigned h = home(k);
  for (unsigned i = 0; i < SLOTS; i++) {
    unsigned t = (h + i) % SLOTS;
    if (slot[t].state != FULL) {
      slot[t].key = k; slot[t].val = v; slot[t].state = FULL;
      count++;
      return true;
    }
  }
  return false; /* unreachable: 16 keys never fill 64 slots */
}

bool storage_remove(uint64_t k) {
  int j = find(k);
  if (j < 0) return false;
  slot[j].state = GONE;
  count--;
  return true;
}

void storage_host_reset(void) {
  for (unsigned j = 0; j < SLOTS; j++) slot[j].state = EMPTY;
  count = 0;
}

size_t storage_host_dump(uint64_t *keys, uint64_t *vals) {
  size_t n = 0;
  for (unsigned j = 0; j < SLOTS; j++)
    if (slot[j].state == FULL) { keys[n] = slot[j].key; vals[n] = slot[j].val; n++; }
  return n;
}
