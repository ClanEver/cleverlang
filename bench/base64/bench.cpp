#include "simdutf.h"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <sys/mman.h>
#include <unistd.h>

extern "C" uint64_t base64_encode(uint8_t *, uint64_t, const uint8_t *, uint64_t);
extern "C" uint64_t base64_scalar(uint8_t *, uint64_t, const uint8_t *, uint64_t);
using Encode = uint64_t (*)(uint8_t *, uint64_t, const uint8_t *, uint64_t);

static uint64_t competitor(uint8_t *out, uint64_t, const uint8_t *in, uint64_t n) {
  return simdutf::binary_to_base64(reinterpret_cast<const char *>(in), n,
                                 reinterpret_cast<char *>(out));
}
static uint64_t reference(uint8_t *out, uint64_t, const uint8_t *in, uint64_t n) {
  constexpr char alphabet[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  size_t j = 0;
  for (size_t i = 0; i < n; i += 3) {
    uint32_t w = uint32_t(in[i]) << 16;
    if (i + 1 < n) w |= uint32_t(in[i + 1]) << 8;
    if (i + 2 < n) w |= in[i + 2];
    out[j++] = alphabet[w >> 18];
    out[j++] = alphabet[(w >> 12) & 63];
    out[j++] = i + 1 < n ? alphabet[(w >> 6) & 63] : '=';
    out[j++] = i + 2 < n ? alphabet[w & 63] : '=';
  }
  return j;
}
static uint64_t state = 0x592183fabc80d213ULL;
static uint8_t random_byte() {
  state ^= state << 13; state ^= state >> 7; state ^= state << 17;
  return uint8_t(state);
}
static void fail(size_t n, const char *message) {
  std::fprintf(stderr, "FAIL n=%zu: %s\n", n, message); std::exit(1);
}
static void check(const uint8_t *in, size_t n, size_t align) {
  size_t m = (n + 2) / 3 * 4;
  std::vector<uint8_t> ref(m + 1), out(m + align + 32, 0xa5);
  reference(ref.data(), m, in, n);
  for (auto f : {base64_scalar, base64_encode, competitor}) {
    std::fill(out.begin(), out.end(), 0xa5);
    if (f(out.data() + align, m, in, n) != m) fail(n, "length");
    if (std::memcmp(out.data() + align, ref.data(), m)) fail(n, "bytes");
    for (size_t k = 0; k < align; ++k) if (out[k] != 0xa5) fail(n, "prefix overwritten");
    for (size_t k = m + align; k < out.size(); ++k)
      if (out[k] != 0xa5) fail(n, "suffix overwritten");
  }
}
static void validate() {
  const char *inputs[] = {"", "f", "fo", "foo", "foob", "fooba", "foobar"};
  const char *outputs[] = {"", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"};
  for (int k = 0; k < 7; ++k) {
    uint8_t out[32]; size_t n = std::strlen(inputs[k]);
    auto m = base64_encode(out, sizeof(out), reinterpret_cast<const uint8_t *>(inputs[k]), n);
    if (m != std::strlen(outputs[k]) || std::memcmp(out, outputs[k], m)) fail(n, "RFC 4648 vector");
  }
  std::vector<uint8_t> input(8192 + 32);
  for (auto &v : input) v = random_byte();
  for (size_t n = 0; n <= 4096; ++n)
    for (size_t alignment = 0; alignment < 16; ++alignment)
      check(input.data() + alignment, n, (alignment * 7) % 16);
  // Every possible 24-bit input group, through the vector loop and scalar path.
  std::vector<uint8_t> exhaustive(3 * (1ULL << 24));
  for (size_t k = 0; k < (1ULL << 24); ++k) {
    exhaustive[3*k] = uint8_t(k >> 16);
    exhaustive[3*k+1] = uint8_t(k >> 8);
    exhaustive[3*k+2] = uint8_t(k);
  }
  check(exhaustive.data(), exhaustive.size(), 3);
  // Immediately inaccessible memory after both buffers catches any overread/write.
  size_t page = size_t(sysconf(_SC_PAGESIZE));
  auto in = static_cast<uint8_t *>(mmap(nullptr, 2*page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0));
  auto out = static_cast<uint8_t *>(mmap(nullptr, 2*page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0));
  if (in == MAP_FAILED || out == MAP_FAILED) fail(0, "mmap");
  if (mprotect(in + page, page, PROT_NONE) || mprotect(out + page, page, PROT_NONE)) fail(0, "mprotect");
  for (size_t n = 0; n <= 1024; ++n) {
    size_t m = (n+2)/3*4;
    for (size_t i = 0; i < n; ++i) in[page-n+i] = random_byte();
    std::vector<uint8_t> ref(m+1);
    reference(ref.data(), m, in+page-n, n);
    for (auto f : {base64_scalar, base64_encode, competitor}) {
      if (f(out+page-m, m, in+page-n, n) != m || std::memcmp(out+page-m, ref.data(), m))
        fail(n, "guard-page result");
    }
  }
  munmap(in, 2*page); munmap(out, 2*page);
  std::puts("PASS: RFC vectors, 65,552 length/alignment cases, all 2^24 triples, 1,025 guard-page lengths");
}

int main(int argc, char **argv) {
  // Force runtime dispatch before either validation or timing, and report the backend.
  uint8_t dummy[4]; competitor(dummy, 4, dummy, 0);
  if (argc == 2 && std::string(argv[1]) == "check") { validate(); return 0; }
  if (argc == 2 && std::string(argv[1]) == "info") {
    std::puts(std::string(simdutf::get_active_implementation()->name()).c_str()); return 0;
  }
  if (argc != 4) return 2;
  std::string impl = argv[1];
  Encode f = impl == "clever" ? base64_encode : impl == "scalar" ? base64_scalar : competitor;
  size_t n = std::strtoull(argv[2], nullptr, 10), iters = std::strtoull(argv[3], nullptr, 10);
  size_t m = (n+2)/3*4;
  std::vector<uint8_t> in(n+1), out(m+1), ref(m+1);
  for (auto &v : in) v = random_byte();
  reference(ref.data(), m, in.data(), n);
  for (size_t i = 0; i < 100; ++i) f(out.data(), m, in.data(), n);
  auto start = std::chrono::steady_clock::now();
  uint64_t lengths = 0;
  for (size_t i = 0; i < iters; ++i) lengths += f(out.data(), m, in.data(), n);
  auto end = std::chrono::steady_clock::now();
  if (lengths != m*iters || std::memcmp(out.data(), ref.data(), m)) fail(n, "timed result");
  uint64_t checksum = 0;
  for (size_t i = 0; i < m; ++i) checksum = checksum * 31 + out[i];
  double ns = std::chrono::duration<double, std::nano>(end-start).count() / iters;
  std::printf("%.6f %llu\n", ns, static_cast<unsigned long long>(checksum));
}
