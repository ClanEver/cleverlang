/* The host implementation of dep's `ext_mix` (a `pure extern` modelled by `mixModel`):
   compiled by `clever build` with fixed flags (SPEC-v3 §8.5). */
#include <stdint.h>
uint64_t ext_mix(uint64_t x) { return x * 31u + 7u; }
