/* Clever standard capabilities, C host (SPEC-v3 §4.4, §4.9): the members of
 * Clever/Prelude/io.clv for a native executable (`clever c F.clv --exe -o F`, which appends
 * this file and an entry point to the program's C). Each function receives the address of
 * its capability's model value and keeps it up to date, as the interpreter's host functions
 * do (Clever/Flow/Interp.lean, `ioCall`): OutLog {stream, bytes, lines}, InPos {stream, pos},
 * ClockAt {next, stream}, RngAt {next}, each field a little-endian 64-bit word.
 *
 * Clock and randomness: with CLEVER_CLOCK=T set, the n-th reading is T + n; with
 * CLEVER_SEED=S set, the n-th random word is SplitMix64 of S + (n + 1) * 0x9E3779B97F4A7C15
 * (both as in the interpreter, `clever run --clock T --seed S`). Otherwise the clock is
 * CLOCK_MONOTONIC in nanoseconds and the words come from the operating system.
 *
 * A `&Bytes` argument of an extern is `(ptr, len)`, as for every v1 slice (SPEC-v3 §2.4).
 *
 * Files (`Fs`, model FsAt {dir, ro, ops}): confined to the run's root, CLEVER_ROOT or else the
 * current directory; a path is relative, its components neither empty, `.` nor `..` (as in the
 * interpreter). Directory handle 0 is the root, `under` adds one per directory.
 * Network (`Net`, model NetAt {stream, ops}): TCP over IPv4, listeners on the loopback
 * interface; handles are file descriptors + 1. With CLEVER_NET=FILE set, the network is the
 * oracle the interpreter runs (`clever run --net FILE`): one peer per line of FILE, in the
 * order connections are made, its sends written to standard error as `net H: <bytes>`.
 * Readiness (SPEC-v3 §4.13, amended 2026-11-13): `poller` is a kqueue (epoll on Linux), `watch`
 * makes a handle non-blocking and sets what the poller reports for it, `wait` fills 16-byte
 * events (handle, flags: 1 readable, 2 writable, 4 the peer closed, 8 an error). On a
 * non-blocking handle `recv`, `send` and `accept` answer CLV_AGAIN / 0 instead of blocking.
 * Under the oracle a listener is readable while peers are left, a watched connection is
 * readable (and writable, when asked) until it is closed, and `wait` answers CLV_FAIL when no
 * watched handle will ever be ready (the network has ended). SIGPIPE is ignored.
 * Arguments (`Io.args`): the process's, after the program name. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#ifdef __linux__
#include <sys/epoll.h>
#else
#include <sys/event.h>
#endif
#include <arpa/inet.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/random.h>
#include <unistd.h>

static uint64_t clv_io_ld(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static void clv_io_st(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static void clv_io_out(uint8_t *log, const uint8_t *data, uint64_t n, int nl) {
  FILE *f = clv_io_ld(log) == 2 ? stderr : stdout;
  if (n) fwrite(data, 1, (size_t)n, f);
  if (nl) fputc('\n', f);
  clv_io_st(log + 8, clv_io_ld(log + 8) + n + (uint64_t)nl);
  clv_io_st(log + 16, clv_io_ld(log + 16) + (uint64_t)nl);
}

void clever_io_write(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 0); }

void clever_io_println(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 1); }

void clever_io_print_u64(uint8_t *a0, uint64_t a1) {
  char buf[24];
  int n = snprintf(buf, sizeof buf, "%llu", (unsigned long long)a1);
  clv_io_out(a0, (const uint8_t *)buf, (uint64_t)n, 1);
}

uint64_t clever_io_read_byte(uint8_t *a0) {
  if (clv_io_ld(a0) != 0) return 256;
  int c = getchar();
  if (c == EOF) return 256;
  clv_io_st(a0 + 8, clv_io_ld(a0 + 8) + 1);
  return (uint64_t)(unsigned char)c;
}

static int clv_io_env(const char *name, uint64_t *v) {
  const char *s = getenv(name);
  if (!s || !*s) return 0;
  *v = strtoull(s, 0, 0);
  return 1;
}

/* CLEVER_CLOCK and CLEVER_SEED, read once (a server reads the clock once per loop) */
static int clv_io_clock_set = -1, clv_io_seed_set = -1;
static uint64_t clv_io_clock0, clv_io_seed0;

uint64_t clever_io_clock_now(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  if (clv_io_clock_set < 0) clv_io_clock_set = clv_io_env("CLEVER_CLOCK", &clv_io_clock0);
  if (clv_io_clock_set) return clv_io_clock0 + n;
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

uint64_t clever_io_random(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0), seed;
  clv_io_st(a0, n + 1);
  if (clv_io_seed_set < 0) clv_io_seed_set = clv_io_env("CLEVER_SEED", &clv_io_seed0);
  seed = clv_io_seed0;
  if (clv_io_seed_set) {
    uint64_t z = seed + (n + 1) * UINT64_C(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
  }
  uint64_t r;
  if (getentropy(&r, sizeof r) != 0) abort();
  return r;
}

/* ---- arguments ---------------------------------------------------------------------- */

static int clv_io_argc;
static char **clv_io_argv;

uint64_t ioArgCount(void) { return (uint64_t)clv_io_argc; }
uint64_t ioArgLen(uint64_t i) { return i < (uint64_t)clv_io_argc ? strlen(clv_io_argv[i]) : 0; }
uint64_t ioArgByte(uint64_t i, uint64_t k) {
  return i < (uint64_t)clv_io_argc && k < strlen(clv_io_argv[i]) ? (unsigned char)clv_io_argv[i][k] : 0;
}

/* ---- files -------------------------------------------------------------------------- */

#define CLV_FAIL UINT64_MAX
#define CLV_AGAIN (UINT64_MAX - 1)
static char **clv_fs_dirs;      /* directory handle -> path below the root ("" the root) */
static size_t clv_fs_ndirs;

static const char *clv_fs_root(void) {
  const char *r = getenv("CLEVER_ROOT");
  return r && *r ? r : ".";
}

static void clv_fs_init(void) {
  if (clv_fs_ndirs) return;
  clv_fs_dirs = malloc(sizeof(char *));
  clv_fs_dirs[0] = strdup("");
  clv_fs_ndirs = 1;
}

/* The host path of `rel` (n bytes) in directory handle `dir`, or 0 (a bad path). */
static char *clv_fs_path(uint64_t dir, const uint8_t *rel, uint64_t n) {
  clv_fs_init();
  if (dir >= clv_fs_ndirs || n == 0) return 0;
  uint64_t start = 0;
  for (uint64_t i = 0; i <= n; i++) {
    if (i == n || rel[i] == '/') {
      uint64_t len = i - start;
      if (len == 0) return 0;
      if (len == 1 && rel[start] == '.') return 0;
      if (len == 2 && rel[start] == '.' && rel[start + 1] == '.') return 0;
      start = i + 1;
    } else if (rel[i] == 0) return 0;
  }
  const char *root = clv_fs_root(), *base = clv_fs_dirs[dir];
  size_t m = strlen(root) + strlen(base) + n + 3;
  char *p = malloc(m);
  snprintf(p, m, "%s%s%s/%.*s", root, *base ? "/" : "", base, (int)n, (const char *)rel);
  return p;
}

static uint64_t clv_fs_op(uint8_t *fs) {   /* counts the operation; is the view read only? */
  clv_io_st(fs + 16, clv_io_ld(fs + 16) + 1);
  return clv_io_ld(fs + 8);
}

uint64_t clever_fs_open(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode) {
  uint64_t ro = clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  if (!path) return 0;
  int fd = -1;
  struct stat st;
  if (mode == 0) {
    if (stat(path, &st) == 0 && S_ISREG(st.st_mode)) fd = open(path, O_RDONLY);
  } else if (!ro && (mode == 1 || mode == 2)) {
    if (!(stat(path, &st) == 0 && S_ISDIR(st.st_mode)))
      fd = open(path, O_WRONLY | O_CREAT | (mode == 1 ? O_TRUNC : O_APPEND), 0666);
  }
  free(path);
  return fd < 0 ? 0 : (uint64_t)fd + 1;
}

uint64_t clever_fs_read(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t n) {
  clv_fs_op(fs);
  if (h == 0) return CLV_FAIL;
  uint64_t got = 0;
  while (got < n) {
    ssize_t r = read((int)(h - 1), buf + got, (size_t)(n - got));
    if (r < 0) return got ? got : CLV_FAIL;
    if (r == 0) break;
    got += (uint64_t)r;
  }
  return got;
}

uint64_t clever_fs_write(uint8_t *fs, uint64_t h, uint8_t *src, uint64_t n) {
  clv_fs_op(fs);
  if (h == 0) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    ssize_t r = write((int)(h - 1), src + put, (size_t)(n - put));
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_fs_close(uint8_t *fs, uint64_t h) {
  clv_fs_op(fs);
  return h && close((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_fs_size(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  struct stat st;
  uint64_t r = path && stat(path, &st) == 0 && S_ISREG(st.st_mode) ? (uint64_t)st.st_size : CLV_FAIL;
  free(path);
  return r;
}

uint64_t clever_fs_is_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  struct stat st;
  uint64_t r = path && stat(path, &st) == 0 && S_ISDIR(st.st_mode) ? 1 : 0;
  free(path);
  return r;
}

uint64_t clever_fs_mkdir(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  uint64_t r = path && !ro && mkdir(path, 0777) == 0 ? 0 : CLV_FAIL;
  free(path);
  return r;
}

uint64_t clever_fs_remove(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = clv_fs_op(fs);
  char *path = clv_fs_path(clv_io_ld(fs), p, n);
  struct stat st;
  uint64_t r = CLV_FAIL;
  if (path && !ro && stat(path, &st) == 0)
    r = (S_ISDIR(st.st_mode) ? rmdir(path) : unlink(path)) == 0 ? 0 : CLV_FAIL;
  free(path);
  return r;
}

static int clv_fs_cmp(const void *a, const void *b) {
  return strcmp(*(char *const *)a, *(char *const *)b);
}

uint64_t clever_fs_entry(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t k, uint8_t *name, uint64_t m) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  char *path;
  if (n == 1 && p[0] == '.') {   /* the view's own directory */
    clv_fs_init();
    if (dir >= clv_fs_ndirs) return CLV_FAIL;
    const char *root = clv_fs_root(), *base = clv_fs_dirs[dir];
    size_t len = strlen(root) + strlen(base) + 2;
    path = malloc(len);
    snprintf(path, len, "%s%s%s", root, *base ? "/" : "", base);
  } else path = clv_fs_path(dir, p, n);
  if (!path) return CLV_FAIL;
  DIR *d = opendir(path);
  free(path);
  if (!d) return CLV_FAIL;
  char **names = 0;
  size_t count = 0;
  struct dirent *e;
  while ((e = readdir(d))) {
    if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
    names = realloc(names, (count + 1) * sizeof(char *));
    names[count++] = strdup(e->d_name);
  }
  closedir(d);
  qsort(names, count, sizeof(char *), clv_fs_cmp);
  uint64_t r = CLV_FAIL;
  if (k < count) {
    r = strlen(names[k]);
    memcpy(name, names[k], (size_t)(r < m ? r : m));
  }
  for (size_t i = 0; i < count; i++) free(names[i]);
  free(names);
  return r;
}

uint64_t clever_fs_open_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  char *path = clv_fs_path(dir, p, n);
  struct stat st;
  if (!path || stat(path, &st) != 0 || !S_ISDIR(st.st_mode)) { free(path); return CLV_FAIL; }
  free(path);
  const char *base = clv_fs_dirs[dir];
  size_t len = strlen(base) + n + 2;
  char *rel = malloc(len);
  snprintf(rel, len, "%s%s%.*s", base, *base ? "/" : "", (int)n, (const char *)p);
  clv_fs_dirs = realloc(clv_fs_dirs, (clv_fs_ndirs + 1) * sizeof(char *));
  clv_fs_dirs[clv_fs_ndirs] = rel;
  return clv_fs_ndirs++;
}

/* ---- network ------------------------------------------------------------------------ */

/* the oracle (CLEVER_NET): each peer's bytes; handles from 1 in creation order */
/* kind: 0 connection, 1 listener, 2 poller; watch/interest: the poller that reports it */
typedef struct { int listener; uint64_t port; uint8_t *data; size_t len, pos; int open; uint64_t watch, interest; } clv_net_h;
static int clv_net_mode = -1;   /* -1 unknown, 0 sockets, 1 oracle */
static uint8_t **clv_net_peers;
static size_t *clv_net_peer_len, clv_net_npeers, clv_net_next;
static clv_net_h *clv_net_hs;
static size_t clv_net_nhs;

static int clv_hexv(int c) {
  return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : 0;
}

static void clv_net_init(void) {
  if (clv_net_mode >= 0) return;
  signal(SIGPIPE, SIG_IGN);
  const char *f = getenv("CLEVER_NET");
  if (!f || !*f) { clv_net_mode = 0; return; }
  clv_net_mode = 1;
  FILE *in = fopen(f, "rb");
  if (!in) return;
  char line[65536];
  while (fgets(line, sizeof line, in)) {
    size_t L = strlen(line);
    if (L && line[L - 1] == '\n') line[--L] = 0;
    if (!L) continue;
    uint8_t *b = malloc(L + 1);
    size_t m = 0;
    for (size_t i = 0; i < L; i++) {
      if (line[i] == '\\' && i + 1 < L) {
        char c = line[i + 1];
        if (c == 'n') { b[m++] = 10; i++; }
        else if (c == 'x' && i + 3 < L) { b[m++] = (uint8_t)(clv_hexv(line[i + 2]) * 16 + clv_hexv(line[i + 3])); i += 3; }
        else { b[m++] = (uint8_t)c; i++; }
      } else b[m++] = (uint8_t)line[i];
    }
    clv_net_peers = realloc(clv_net_peers, (clv_net_npeers + 1) * sizeof(uint8_t *));
    clv_net_peer_len = realloc(clv_net_peer_len, (clv_net_npeers + 1) * sizeof(size_t));
    clv_net_peers[clv_net_npeers] = b;
    clv_net_peer_len[clv_net_npeers++] = m;
  }
  fclose(in);
}

static uint64_t clv_net_new(clv_net_h h) {
  clv_net_hs = realloc(clv_net_hs, (clv_net_nhs + 1) * sizeof(clv_net_h));
  clv_net_hs[clv_net_nhs++] = h;
  return clv_net_nhs;
}

static clv_net_h *clv_net_get(uint64_t h) {
  return h >= 1 && h <= clv_net_nhs && clv_net_hs[h - 1].open ? &clv_net_hs[h - 1] : 0;
}

static uint64_t clv_net_peer(void) {
  if (clv_net_next >= clv_net_npeers) return 0;
  clv_net_h h = {0, 0, clv_net_peers[clv_net_next], clv_net_peer_len[clv_net_next], 0, 1, 0, 0};
  clv_net_next++;
  return clv_net_new(h);
}

static void clv_net_op(uint8_t *net) { clv_io_st(net + 8, clv_io_ld(net + 8) + 1); clv_net_init(); }

uint64_t clever_net_connect(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port) {
  clv_net_op(net);
  if (clv_net_mode == 1) return clv_net_peer();
  char name[256];
  if (n >= sizeof name) return 0;
  memcpy(name, host, (size_t)n);
  name[n] = 0;
  char ps[16];
  snprintf(ps, sizeof ps, "%llu", (unsigned long long)port);
  struct addrinfo hints = {0}, *res;
  hints.ai_family = AF_INET;
  hints.ai_socktype = SOCK_STREAM;
  if (getaddrinfo(name, ps, &hints, &res) != 0) return 0;
  int fd = socket(res->ai_family, res->ai_socktype, res->ai_protocol);
  if (fd >= 0 && connect(fd, res->ai_addr, res->ai_addrlen) != 0) { close(fd); fd = -1; }
  freeaddrinfo(res);
  return fd < 0 ? 0 : (uint64_t)fd + 1;
}

uint64_t clever_net_listen(uint8_t *net, uint64_t port) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h h = {1, port ? port : 40000, 0, 0, 0, 1, 0, 0};
    return clv_net_new(h);
  }
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  struct sockaddr_in a = {0};
  a.sin_family = AF_INET;
  a.sin_port = htons((uint16_t)port);
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (port > 65535 || bind(fd, (struct sockaddr *)&a, sizeof a) != 0 || listen(fd, 1024) != 0) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_port(uint8_t *net, uint64_t l) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(l);
    return h && h->listener == 1 ? h->port : 0;
  }
  if (l == 0) return 0;
  struct sockaddr_in a;
  socklen_t len = sizeof a;
  if (getsockname((int)(l - 1), (struct sockaddr *)&a, &len) != 0) return 0;
  return ntohs(a.sin_port);
}

uint64_t clever_net_accept(uint8_t *net, uint64_t l) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(l);
    return h && h->listener == 1 ? clv_net_peer() : 0;
  }
  if (l == 0) return 0;
  int fd = accept((int)(l - 1), 0, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  return (uint64_t)fd + 1;
}

uint64_t clever_net_recv(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(c);
    if (!h || h->listener) return CLV_FAIL;
    size_t k = h->len - h->pos < n ? h->len - h->pos : (size_t)n;
    memcpy(buf, h->data + h->pos, k);
    h->pos += k;
    return k;
  }
  if (c == 0) return CLV_FAIL;
  ssize_t r = recv((int)(c - 1), buf, (size_t)n, 0);
  if (r < 0) return errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR ? CLV_AGAIN : CLV_FAIL;
  return (uint64_t)r;
}

uint64_t clever_net_send(uint8_t *net, uint64_t c, uint8_t *src, uint64_t n) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *h = clv_net_get(c);
    if (!h || h->listener) return CLV_FAIL;
    fflush(stdout);
    fprintf(stderr, "net %llu: ", (unsigned long long)c);
    for (uint64_t i = 0; i < n; i++) {
      uint8_t b = src[i];
      if (b == 10) fputs("\\n", stderr);
      else if (b == 92) fputs("\\\\", stderr);
      else if (b >= 32 && b < 127) fputc(b, stderr);
      else fprintf(stderr, "\\x%02x", b);
    }
    fputc('\n', stderr);
    return n;
  }
  if (c == 0) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    ssize_t r = send((int)(c - 1), src + put, (size_t)(n - put), 0);
    if (r < 0 && errno == EINTR) continue;
    if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return put ? put : CLV_AGAIN;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_net_close(uint8_t *net, uint64_t h) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *x = clv_net_get(h);
    if (!x) return CLV_FAIL;
    x->open = 0;
    return 0;
  }
  return h && close((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

/* ---- readiness ---------------------------------------------------------------------- */

uint64_t clever_net_poller(uint8_t *net) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h h = {2, 0, 0, 0, 0, 1, 0, 0};
    return clv_net_new(h);
  }
#ifdef __linux__
  int fd = epoll_create1(0);
#else
  int fd = kqueue();
#endif
  return fd < 0 ? 0 : (uint64_t)fd + 1;
}

uint64_t clever_net_watch(uint8_t *net, uint64_t p, uint64_t h, uint64_t interest) {
  clv_net_op(net);
  if (clv_net_mode == 1) {
    clv_net_h *x = clv_net_get(p), *y = clv_net_get(h);
    if (!x || x->listener != 2 || !y || y->listener == 2 || interest > 3) return CLV_FAIL;
    y->watch = interest ? p : 0;
    y->interest = interest;
    return 0;
  }
  if (p == 0 || h == 0 || interest > 3) return CLV_FAIL;
  int fd = (int)(h - 1);
  int fl = fcntl(fd, F_GETFL, 0);
  if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) return CLV_FAIL;
#ifdef __linux__
  struct epoll_event ev = {0};
  ev.events = (interest & 1 ? EPOLLIN | EPOLLRDHUP : 0) | (interest & 2 ? EPOLLOUT : 0);
  ev.data.u64 = h;
  if (epoll_ctl((int)(p - 1), EPOLL_CTL_MOD, fd, &ev) != 0 &&
      epoll_ctl((int)(p - 1), EPOLL_CTL_ADD, fd, &ev) != 0) return CLV_FAIL;
#else
  struct kevent ch[2];
  EV_SET(&ch[0], fd, EVFILT_READ, EV_ADD | (interest & 1 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  EV_SET(&ch[1], fd, EVFILT_WRITE, EV_ADD | (interest & 2 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  if (kevent((int)(p - 1), ch, 2, 0, 0, 0) != 0) return CLV_FAIL;
#endif
  return 0;
}

uint64_t clever_net_wait(uint8_t *net, uint64_t p, uint8_t *evs, uint64_t n, uint64_t ms) {
  clv_net_op(net);
  uint64_t max = n / 16;
  if (clv_net_mode == 1) {
    clv_net_h *x = clv_net_get(p);
    if (!x || x->listener != 2) return CLV_FAIL;
    uint64_t k = 0;
    for (size_t i = 0; i < clv_net_nhs && k < max; i++) {
      clv_net_h *y = &clv_net_hs[i];
      if (!y->open || y->watch != p || !y->interest) continue;
      uint64_t fl = 0;
      if (y->listener == 1) fl = (y->interest & 1) && clv_net_next < clv_net_npeers ? 1 : 0;
      else fl = (y->interest & 1) | (y->interest & 2);
      if (!fl) continue;
      clv_io_st(evs + 16 * k, (uint64_t)i + 1);
      clv_io_st(evs + 16 * k + 8, fl);
      k++;
    }
    return k ? k : CLV_FAIL;
  }
  if (p == 0) return CLV_FAIL;
  if (max > 1024) max = 1024;
#ifdef __linux__
  struct epoll_event ev[1024];
  int r;
  do r = epoll_wait((int)(p - 1), ev, (int)max, ms == UINT64_MAX ? -1 : (int)(ms > 1000000000 ? 1000000000 : ms));
  while (r < 0 && errno == EINTR);
  if (r < 0) return CLV_FAIL;
  for (int i = 0; i < r; i++) {
    uint64_t fl = (ev[i].events & EPOLLIN ? 1 : 0) | (ev[i].events & EPOLLOUT ? 2 : 0) |
      (ev[i].events & (EPOLLHUP | EPOLLRDHUP) ? 4 : 0) | (ev[i].events & EPOLLERR ? 8 : 0);
    clv_io_st(evs + 16 * i, ev[i].data.u64);
    clv_io_st(evs + 16 * i + 8, fl);
  }
#else
  struct kevent ev[1024];
  struct timespec ts, *tp = 0;
  if (ms != UINT64_MAX) { ts.tv_sec = (time_t)(ms / 1000); ts.tv_nsec = (long)(ms % 1000) * 1000000; tp = &ts; }
  int r;
  do r = kevent((int)(p - 1), 0, 0, ev, (int)max, tp);
  while (r < 0 && errno == EINTR);
  if (r < 0) return CLV_FAIL;
  for (int i = 0; i < r; i++) {
    uint64_t fl = (ev[i].filter == EVFILT_READ ? 1 : 0) | (ev[i].filter == EVFILT_WRITE ? 2 : 0) |
      (ev[i].flags & EV_EOF ? 4 : 0) | (ev[i].flags & EV_ERROR ? 8 : 0);
    clv_io_st(evs + 16 * i, (uint64_t)(uintptr_t)ev[i].udata);
    clv_io_st(evs + 16 * i + 8, fl);
  }
#endif
  return (uint64_t)r;
}

uint64_t clever_net_pair(uint8_t *net) {
  clv_net_op(net);
  if (clv_net_mode == 1) return 0;
  int sv[2];
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return 0;
  /* room for a loop iteration's traffic between two threads: the default buffers (8 KiB
     on macOS) split a batch of pipelined commands into many writes and wake-ups */
  for (int i = 0; i < 2; i++) {
    int sz = 4 << 20;
    setsockopt(sv[i], SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz);
    setsockopt(sv[i], SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz);
  }
  return ((uint64_t)sv[0] + 1) << 32 | ((uint64_t)sv[1] + 1);
}
