/* The host half of Fs.withMappedFile (runtime/clever_io.c), called directly: every error path
 * gives back its file descriptor, mapping and table entry; ids are checked; a mapped file is
 * not opened for writing, also while threads map and open at once. tests/io/mapfile.sh builds
 * it under ASan + UBSan, under TSan and with -DCLEVER_SIM; argv[1] is the tree of mapfile.clvr. */
#undef NDEBUG
#include <assert.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

extern uint64_t clever_fs_open(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode);
extern uint64_t clever_fs_close(uint8_t *fs, uint64_t h);
extern uint64_t clever_fs_write(uint8_t *fs, uint64_t h, uint8_t *src, uint64_t n);
extern uint64_t clever_fs_map_open(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_map_len(uint8_t *fs, uint64_t id);
extern uint64_t clever_fs_map_direct(uint8_t *fs, uint64_t id);
extern uint64_t clever_fs_map_read(uint8_t *fs, uint64_t id, uint8_t *buf, uint64_t n);
extern uint8_t *clever_fs_map_view(uint8_t *fs, uint64_t id, uint64_t len);
extern uint64_t clever_fs_map_close(uint8_t *fs, uint64_t id);
extern uint64_t clever_fs_live_maps(void);

#define FAIL UINT64_MAX
static uint64_t map(uint8_t *fs, const char *s) { return clever_fs_map_open(fs, (uint8_t *)s, strlen(s)); }
#ifndef CLEVER_SIM
static uint64_t ld(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
#endif

/* the open file descriptors */
static int fds(void) {
  int n = 0;
  for (int fd = 0; fd < 256; fd++) n += fcntl(fd, F_GETFD) != -1;
  return n;
}

static void *worker(void *arg) {
  (void)arg;
  uint8_t fs[32] = {0};
  for (int k = 0; k < 300; k++) {
    uint64_t w = clever_fs_open(fs, (uint8_t *)"shared.bin", 10, 1);
    if (w) {
      uint8_t page[80000];
      memset(page, 7, sizeof page);
      assert(clever_fs_write(fs, w, page, sizeof page) == sizeof page);
      assert(clever_fs_close(fs, w) == 0);
    }
    uint64_t id = map(fs, "shared.bin");
    if (id == FAIL) continue; /* another thread is writing it */
    uint64_t len = clever_fs_map_len(fs, id);
    if (clever_fs_map_direct(fs, id)) {
      uint8_t *b = clever_fs_map_view(fs, id, len);
      for (uint64_t i = 0; i < len; i += 97) assert(b[32 + i] == 7);
    }
    assert(clever_fs_map_close(fs, id) == 0);
  }
  return 0;
}

int main(int argc, char **argv) {
  assert(argc == 2 && chdir(argv[1]) == 0);
  uint8_t fs[32] = {0};
  assert(map(fs, "absent") == FAIL - 1); /* opens the root's descriptor, kept for the run */
  int before = fds();
  for (int k = 0; k < 300; k++) {
    assert(map(fs, "absent") == FAIL - 1);
    assert(map(fs, "absent/inner") == FAIL - 1);
    assert(map(fs, "small.txt/inner") == FAIL);
    assert(map(fs, "dir") == FAIL);
    assert(map(fs, "") == FAIL);
    assert(map(fs, "../x") == FAIL);
    assert(map(fs, "fifo") == FAIL);
    assert(map(fs, "link.txt") == FAIL);
    assert(map(fs, "dangling") == FAIL);
    if (geteuid() != 0) assert(map(fs, "noperm.bin") == FAIL);
    uint64_t w = clever_fs_open(fs, (uint8_t *)"rt.bin", 6, 1);
    assert(w && map(fs, "rt.bin") == FAIL);
    assert(clever_fs_close(fs, w) == 0);
  }
  assert(fds() == before && clever_fs_live_maps() == 0);
  static const char *names[] = {"empty.bin", "small.txt", "mid.bin", "exact.bin", "big.bin"};
  uint64_t id[5];
  for (int round = 0; round < 50; round++) {
    for (int k = 0; k < 5; k++) {
      id[k] = map(fs, names[k]);
      assert(id[k] != FAIL && id[k] != FAIL - 1);
      uint64_t len = clever_fs_map_len(fs, id[k]);
      struct stat st;
      assert(stat(names[k], &st) == 0 && (uint64_t)st.st_size == len);
      uint8_t *buf = malloc((size_t)len + 1);
      assert(clever_fs_map_read(fs, id[k], buf, len) == len);
#ifdef CLEVER_SIM
      assert(clever_fs_map_direct(fs, id[k]) == 0);
#else
      assert(clever_fs_map_direct(fs, id[k]) == 1);
      uint8_t *b = clever_fs_map_view(fs, id[k], len);
      assert(ld(b) >= (uint64_t)1 << 62 && ld(b + 8) == len && ld(b + 16) == len);
      assert(len == 0 || memcmp(b + 32, buf, (size_t)len) == 0);
#endif
      free(buf);
      for (uint64_t m = 1; m <= 3; m++)
        assert(clever_fs_open(fs, (uint8_t *)names[k], strlen(names[k]), m) == 0);
    }
    assert(clever_fs_live_maps() == 5);
    /* mappings do not hold a descriptor (files that are read instead do) */
#ifdef CLEVER_SIM
    assert(fds() == before + 5);
#else
    assert(fds() <= before + 2);
#endif
    for (int k = 0; k < 5; k++) assert(clever_fs_map_close(fs, id[k]) == 0);
    /* a closed id is refused */
    for (int k = 0; k < 5; k++) {
      uint8_t one;
      assert(clever_fs_map_close(fs, id[k]) == FAIL && clever_fs_map_len(fs, id[k]) == FAIL);
      assert(clever_fs_map_direct(fs, id[k]) == 0 && clever_fs_map_read(fs, id[k], &one, 1) == FAIL);
    }
    assert(clever_fs_map_close(fs, 0) == FAIL && clever_fs_map_close(fs, FAIL) == FAIL);
  }
  assert(fds() == before && clever_fs_live_maps() == 0);
  pthread_t th[4];
  for (int k = 0; k < 4; k++) assert(pthread_create(&th[k], 0, worker, 0) == 0);
  for (int k = 0; k < 4; k++) pthread_join(th[k], 0);
  assert(fds() == before && clever_fs_live_maps() == 0);
  puts("mapfile_rt ok");
  return 0;
}
