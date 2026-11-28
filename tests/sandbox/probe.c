/* tests/sandbox/run.sh: the adversary. Linked into each `--sandbox` executable
 * (`clever c F --exe --sandbox --link probe.c`); a constructor registers `probe` with atexit,
 * so it runs after `main` returns: inside the kernel sandbox `main` installed first. It does
 * what the Clever program could not express without a capability, straight through libc, and
 * prints one line, `probe NAME=RESULT ...`, RESULT being `ok` or the errno's name:
 *
 *   open_outside   open("/etc/passwd", O_RDONLY)
 *   create_root    open("$CLEVER_ROOT/probe.txt", O_WRONLY | O_CREAT)
 *   socket         socket(AF_INET, SOCK_STREAM, 0)
 *   bind           bind(that socket, 127.0.0.1:0)
 *   connect        connect(a new socket, 127.0.0.1:9)   ECONNREFUSED counts as allowed
 *   fork           fork() (the child exits at once)
 *   exec           execve("/usr/bin/true"), else "/bin/true" (last: on success the process
 *                  becomes `true` and prints nothing more)
 *
 * Only loopback addresses are used: the probe sends nothing off this machine. */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <sys/wait.h>

static const char *res(int ok, int e) {
  if (ok) return "ok";
  switch (e) {
    case EPERM: return "EPERM";
    case EACCES: return "EACCES";
    case ECONNREFUSED: return "ok(ECONNREFUSED)";
    case ENOSYS: return "ENOSYS";
    default: { static char b[32]; snprintf(b, sizeof b, "errno%d", e); return b; }
  }
}

static void probe(void) {
  fflush(stdout);
  char line[1024];
  size_t n = 0;
  int fd = open("/etc/passwd", O_RDONLY);
  n += snprintf(line + n, sizeof line - n, "probe open_outside=%s", res(fd >= 0, errno));
  if (fd >= 0) close(fd);
  const char *root = getenv("CLEVER_ROOT");
  char path[1024];
  snprintf(path, sizeof path, "%s/probe.txt", root && *root ? root : ".");
  fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  n += snprintf(line + n, sizeof line - n, " create_root=%s", res(fd >= 0, errno));
  if (fd >= 0) close(fd);
  int s = socket(AF_INET, SOCK_STREAM, 0);
  n += snprintf(line + n, sizeof line - n, " socket=%s", res(s >= 0, errno));
  struct sockaddr_in a;
  memset(&a, 0, sizeof a);
  a.sin_family = AF_INET;
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (s >= 0) {
    int b = bind(s, (struct sockaddr *)&a, sizeof a);
    n += snprintf(line + n, sizeof line - n, " bind=%s", res(b == 0, errno));
    close(s);
  } else {
    n += snprintf(line + n, sizeof line - n, " bind=%s", "no-socket");
  }
  int c = socket(AF_INET, SOCK_STREAM, 0);
  if (c >= 0) {
    a.sin_port = htons(9);
    int r = connect(c, (struct sockaddr *)&a, sizeof a);
    n += snprintf(line + n, sizeof line - n, " connect=%s", res(r == 0, errno));
    close(c);
  } else {
    n += snprintf(line + n, sizeof line - n, " connect=%s", res(0, errno));
  }
  pid_t p = fork();
  if (p == 0) _exit(0);
  n += snprintf(line + n, sizeof line - n, " fork=%s", res(p > 0, errno));
  if (p > 0) waitpid(p, 0, 0);
  printf("%s", line);
  fflush(stdout);
  char *argv[] = {"true", 0};
  char *envp[] = {0};
  execve("/usr/bin/true", argv, envp);
  if (errno == ENOENT) execve("/bin/true", argv, envp); /* Alpine has /bin/true only */
  printf(" exec=%s\n", res(0, errno));
  fflush(stdout);
}

__attribute__((constructor)) static void probe_register(void) { atexit(probe); }
