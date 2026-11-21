/* Link and execution test for -DCLEVER_RT_SEQUENTIAL (no -lpthread!). */
#include "../../runtime/clever_rt.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void st64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static uint64_t ld64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

static void sum_fn(void *ctx, uint64_t lo, uint64_t hi) {
  uint64_t *acc = (uint64_t *)ctx;
  for (uint64_t i = lo; i < hi; i++) *acc += i;
}

typedef struct {
  uint8_t sched[32];
  uint8_t tbl[32 * 3];
  int ready;
  uint64_t result;
} seq_env_t;

static uint64_t seq_dispatch(uint64_t fn, uint8_t *frame, uint8_t *s) {
  seq_env_t *env = (seq_env_t *)frame;
  const uint64_t KEY = ((uint64_t)3 << 60) + 42;
  if (fn == 0) {
    clv_tasks_lock(s);
    if (!env->ready) {
      clv_tasks_wait_key(KEY);
      clv_tasks_unlock(s);
      return 2;
    }
    env->result += 100;
    clv_tasks_unlock(s);
    return 0;
  } else {
    clv_tasks_lock(s);
    env->ready = 1;
    env->result += 23;
    clv_tasks_signal(KEY);
    clv_tasks_unlock(s);
    return 0;
  }
}

int main(void) {
  assert(clv_rt_threads() == 1);
  uint64_t sum = 0;
  clv_par_for(100, &sum, sum_fn);
  assert(sum == 4950);

  seq_env_t env;
  memset(&env, 0, sizeof env);
  st64(env.sched + 8, 2);
  st64(env.sched + 24, (uint64_t)(uintptr_t)env.tbl);
  /* Task 0 (waits on KEY), Task 1 (signals KEY) */
  st64(env.tbl + 0, (uint64_t)(uintptr_t)&env);
  st64(env.tbl + 8, 0);
  st64(env.tbl + 16, 0);
  st64(env.tbl + 24, 0);
  st64(env.tbl + 32, (uint64_t)(uintptr_t)&env);
  st64(env.tbl + 40, 1);
  st64(env.tbl + 48, 0);
  st64(env.tbl + 56, 0);

  clv_tasks_run(env.sched, seq_dispatch);
  assert(env.result == 123);
  assert(ld64(env.tbl + 24) == 2);
  assert(ld64(env.tbl + 56) == 2);
  puts("test_seq: ALL OK");
  return 0;
}
