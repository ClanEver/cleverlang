"""The cores the sections of tests/run.sh share, as a token pool (like make's jobserver).

tools/run_sections.py creates a FIFO holding one byte per core and exports its path as
CLEVER_JOBSERVER. A tool that runs child processes in parallel (tools/difftest.py,
tests/kernel/sweep.py) takes a token before starting each child and puts it back when the
child exits, so the sections running at once start at most one child per core between them,
and a section running alone (the differential run, last) gets every core. A child must not
take a second token while it holds one: tools that take tokens only run leaf processes.

Without CLEVER_JOBSERVER (a tool run by hand) `slot()` takes nothing and each tool's own
--jobs bound applies.
"""
import contextlib
import os
import threading

ENV = "CLEVER_JOBSERVER"
_fd = None
_lock = threading.Lock()


def _pool():
    global _fd
    path = os.environ.get(ENV)
    if not path:
        return None
    with _lock:
        if _fd is None:
            _fd = os.open(path, os.O_RDWR)  # read-write: never sees end of file
    return _fd


@contextlib.contextmanager
def slot():
    """Hold one core while the body runs."""
    fd = _pool()
    if fd is None:
        yield
        return
    tok = os.read(fd, 1)  # blocks until a token is free
    try:
        yield
    finally:
        os.write(fd, tok)


def create(path, n):
    """Make the pool at `path` with `n` tokens; returns the descriptor that keeps it open."""
    if os.path.exists(path):
        os.remove(path)
    os.mkfifo(path)
    fd = os.open(path, os.O_RDWR)
    os.write(fd, b"+" * n)
    return fd
