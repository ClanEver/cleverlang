// bench/json: Clever's json.clvr next to simdjson. Modes:
//
//   bench info                         simdjson's active implementation
//   bench dump LIST OUTDIR             for every file named in LIST (one per line): both
//                                      validators, both minifiers and the Clever tape,
//                                      written to OUTDIR/<line number>.* for check.py
//   bench time IMPL OP FILE ITERS      IMPL clever|simdjson, OP validate|minify|parse
//                                      (and stage1, Clever's stage 1 alone):
//                                      prints "ns-per-call checksum" after checking that
//                                      every call gave the same result
//
// Every input of `dump` ends at a page boundary followed by an inaccessible page (for the
// padded parse, the 64 bytes of padding end there and are filled with junk), so a read
// beyond the buffer a function was given faults.
#include "simdjson.h"
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include <sys/mman.h>
#include <unistd.h>

extern "C" {
bool json_validate(const uint8_t *inp, uint64_t inp_len, uint32_t *idx, uint64_t idx_len,
                   uint64_t *stack, uint64_t stack_len);
uint64_t json_stage1(const uint8_t *inp, uint64_t inp_len, uint32_t *idx, uint64_t idx_len);
uint64_t json_minify(const uint8_t *inp, uint64_t inp_len, uint8_t *out, uint64_t out_len);
uint64_t json_parse(const uint8_t *buf, uint64_t buf_len, uint64_t len, uint32_t *idx,
                    uint64_t idx_len, uint64_t *tape, uint64_t tape_len, uint8_t *strs,
                    uint64_t strs_len, uint64_t *stack, uint64_t stack_len);
}

static const uint64_t NO_RESULT = ~uint64_t(0);

static std::string slurp(const std::string &path) {
  std::ifstream f(path, std::ios::binary);
  if (!f) { std::fprintf(stderr, "cannot read %s\n", path.c_str()); std::exit(2); }
  std::ostringstream s;
  s << f.rdbuf();
  return s.str();
}

static void spit(const std::string &path, const void *p, size_t n) {
  FILE *f = std::fopen(path.c_str(), "wb");
  if (!f || std::fwrite(p, 1, n, f) != n) { std::fprintf(stderr, "cannot write %s\n", path.c_str()); std::exit(2); }
  std::fclose(f);
}

// n bytes that end where an inaccessible page starts
struct Guarded {
  uint8_t *base = nullptr, *data = nullptr;
  size_t total = 0;
  explicit Guarded(size_t n) {
    size_t page = size_t(sysconf(_SC_PAGESIZE));
    size_t pages = (n + page - 1) / page + 1;
    total = (pages + 1) * page;
    base = static_cast<uint8_t *>(mmap(nullptr, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0));
    if (base == MAP_FAILED || mprotect(base + pages * page, page, PROT_NONE)) std::exit(2);
    data = base + pages * page - n;
  }
  ~Guarded() { munmap(base, total); }
};

// Buffers sized as json.clvr requires; allocated once, outside any timed loop.
struct Work {
  std::vector<uint32_t> idx;
  std::vector<uint64_t> tape, stack;
  std::vector<uint8_t> strs, out;
  explicit Work(size_t n) : idx(n + 320), tape(2 * n + 4), stack(2048), strs(2 * n + 64), out(n + 320) {}
};

static bool clever_validate(const uint8_t *p, size_t n, Work &w) {
  return json_validate(p, n, w.idx.data(), w.idx.size(), w.stack.data(), w.stack.size());
}
static uint64_t clever_minify(const uint8_t *p, size_t n, Work &w) {
  return json_minify(p, n, w.out.data(), w.out.size());
}
static uint64_t clever_parse(const uint8_t *p, size_t n, Work &w) {
  return json_parse(p, n + simdjson::SIMDJSON_PADDING, n, w.idx.data(), w.idx.size(),
                    w.tape.data(), w.tape.size(), w.strs.data(), w.strs.size(), w.stack.data(),
                    w.stack.size());
}

static int dump(const char *list, const std::string &dir) {
  std::ifstream names(list);
  std::string path;
  simdjson::dom::parser parser;
  size_t line = 0;
  while (std::getline(names, path)) {
    std::string doc = slurp(path);
    size_t n = doc.size();
    Work w(n);
    std::string stem = dir + "/" + std::to_string(line++);
    Guarded g(n);
    std::memcpy(g.data, doc.data(), n);
    bool cv = clever_validate(g.data, n, w);
    uint64_t cm = clever_minify(g.data, n, w);
    if (cm != NO_RESULT) spit(stem + ".min", w.out.data(), cm);
    Guarded gp(n + simdjson::SIMDJSON_PADDING);
    std::memcpy(gp.data, doc.data(), n);
    for (size_t k = 0; k < simdjson::SIMDJSON_PADDING; k++) gp.data[n + k] = uint8_t(0xA5 ^ (k * 37));
    uint64_t words = clever_parse(gp.data, n, w);
    if (words) {
      spit(stem + ".tape", w.tape.data(), words * 8);
      spit(stem + ".strs", w.strs.data(), w.strs.size());
    }
    // simdjson: the DOM parse validates (input padded as simdjson requires), minify does not
    simdjson::padded_string ps(doc);
    auto r = parser.parse(ps);
    bool sv = !r.error();
    std::vector<char> smin(n + simdjson::SIMDJSON_PADDING);
    size_t slen = 0;
    auto merr = simdjson::minify(doc.data(), n, smin.data(), slen);
    if (!merr) spit(stem + ".smin", smin.data(), slen);
    std::printf("%zu %d %d %llu %d %lld %lld\n", line - 1, int(cv), int(sv),
                (unsigned long long)words, int(merr == simdjson::SUCCESS),
                cm == NO_RESULT ? -1LL : (long long)cm, merr ? -1LL : (long long)slen);
  }
  return 0;
}

// FNV-1a over the result of one call, so that every timed call can be compared
static uint64_t fnv(const void *p, size_t n, uint64_t h = 1469598103934665603ull) {
  auto b = static_cast<const uint8_t *>(p);
  for (size_t i = 0; i < n; i++) h = (h ^ b[i]) * 1099511628211ull;
  return h;
}

static int timeit(const std::string &impl, const std::string &op, const std::string &file, size_t iters) {
  std::string doc = slurp(file);
  size_t n = doc.size();
  // both read the same padded buffer; Clever's validate and minify do not need the padding
  simdjson::padded_string ps(doc);
  const uint8_t *p = reinterpret_cast<const uint8_t *>(ps.data());
  Work w(n);
  simdjson::dom::parser parser;
  if (parser.allocate(n + 64)) return 3;
  std::vector<char> smin(n + simdjson::SIMDJSON_PADDING);
  bool clever = impl == "clever";
  if (!clever && impl != "simdjson") return 2;
  // one call's result: its digest, compared with every timed call's
  auto once = [&]() -> uint64_t {
    if (op == "validate") {
      if (clever) return clever_validate(p, n, w) ? 1 : 0;
      return parser.parse(p, n, false).error() ? 0 : 1;
    }
    if (op == "minify") {
      if (clever) {
        uint64_t m = clever_minify(p, n, w);
        return m == NO_RESULT ? 0 : m;
      }
      size_t len = 0;
      return simdjson::minify(ps.data(), n, smin.data(), len) ? 0 : len;
    }
    if (op == "stage1" && clever) {
      uint64_t k = json_stage1(p, n, w.idx.data(), w.idx.size());
      return k == NO_RESULT ? 0 : k;
    }
    if (op == "parse") {
      if (clever) return clever_parse(p, n, w);
      auto r = parser.parse(p, n, false);
      return r.error() ? 0 : 1;
    }
    std::exit(2);
  };
  auto digest = [&](uint64_t r) -> uint64_t {
    if (op == "minify") return clever ? fnv(w.out.data(), r) : fnv(smin.data(), r);
    if (op == "parse" && clever) return fnv(w.tape.data(), 8 * r);
    return r;
  };
  uint64_t first = once(), want = digest(first);
  if (!first) { std::fprintf(stderr, "%s %s failed on %s\n", impl.c_str(), op.c_str(), file.c_str()); return 1; }
  for (int k = 0; k < 10; k++) if (digest(once()) != want) return 1;
  // the timed calls; each result's size is checked, the digest again at the end
  auto start = std::chrono::steady_clock::now();
  uint64_t bad = 0;
  for (size_t i = 0; i < iters; i++) bad += once() != first;
  auto end = std::chrono::steady_clock::now();
  if (bad || digest(first) != want) return 1;
  double ns = std::chrono::duration<double, std::nano>(end - start).count() / double(iters);
  std::printf("%.3f %016llx\n", ns, (unsigned long long)want);
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 2 && std::string(argv[1]) == "info") {
    std::puts(simdjson::get_active_implementation()->name().c_str());
    return 0;
  }
  if (argc == 4 && std::string(argv[1]) == "dump") return dump(argv[2], argv[3]);
  if (argc == 6 && std::string(argv[1]) == "time")
    return timeit(argv[2], argv[3], argv[4], std::strtoull(argv[5], nullptr, 10));
  std::fprintf(stderr, "usage: bench info | dump LIST OUTDIR | time IMPL OP FILE ITERS\n");
  return 2;
}
