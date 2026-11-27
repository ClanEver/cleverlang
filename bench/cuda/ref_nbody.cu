/* Hand-written CUDA C++ N-body baseline (exact IEEE-754 F32 and FastF32) matching
 * bench/gpu/nbody.clvr algorithm and checksum bit-for-bit. Compiled with `nvcc -O3`. */
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

__global__ void nbody_exact_kernel(float* __restrict__ out, const float* __restrict__ p, uint64_t n) {
  uint64_t i = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= n) return;
  float xi = p[4 * i], yi = p[4 * i + 1], zi = p[4 * i + 2];
  float ax = 0.0f, ay = 0.0f, az = 0.0f;
  for (uint64_t j = 0; j < n; j++) {
    float dx = __fsub_rn(p[4 * j], xi);
    float dy = __fsub_rn(p[4 * j + 1], yi);
    float dz = __fsub_rn(p[4 * j + 2], zi);
    float d2 = __fadd_rn(__fadd_rn(__fadd_rn(__fmul_rn(dx, dx), __fmul_rn(dy, dy)),
                                   __fmul_rn(dz, dz)), 0.01f);
    float inv = __fdiv_rn(1.0f, __fsqrt_rn(d2));
    float s = __fmul_rn(__fmul_rn(__fmul_rn(p[4 * j + 3], inv), inv), inv);
    ax = __fadd_rn(ax, __fmul_rn(dx, s));
    ay = __fadd_rn(ay, __fmul_rn(dy, s));
    az = __fadd_rn(az, __fmul_rn(dz, s));
  }
  out[3 * i] = ax;
  out[3 * i + 1] = ay;
  out[3 * i + 2] = az;
}

__global__ void nbody_fast_kernel(float* __restrict__ out, const float* __restrict__ p, uint64_t n) {
  uint64_t i = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= n) return;
  float xi = p[4 * i], yi = p[4 * i + 1], zi = p[4 * i + 2];
  float ax = 0.0f, ay = 0.0f, az = 0.0f;
  for (uint64_t j = 0; j < n; j++) {
    float dx = p[4 * j] - xi;
    float dy = p[4 * j + 1] - yi;
    float dz = p[4 * j + 2] - zi;
    float d2 = dx * dx + dy * dy + dz * dz + 0.01f;
    float inv = __fdividef(1.0f, sqrtf(d2));
    float s = p[4 * j + 3] * inv * inv * inv;
    ax += dx * s;
    ay += dy * s;
    az += dz * s;
  }
  out[3 * i] = ax;
  out[3 * i + 1] = ay;
  out[3 * i + 2] = az;
}

static double now_s(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static uint64_t checksum_u32(const float *a, uint64_t len) {
  uint64_t h = 1469598103934665603ull;
  for (uint64_t i = 0; i < len; i++) {
    uint32_t b;
    memcpy(&b, &a[i], 4);
    h = (h ^ b) * 1099511628211ull;
  }
  return h;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 32768;
  int reps = argc > 2 ? atoi(argv[2]) : 5;
  int fast = argc > 3 && strcmp(argv[3], "fast") == 0;

  float *hp = NULL, *ha = NULL;
  cudaMallocHost(&hp, 16 * n);
  cudaMallocHost(&ha, 12 * n);
  uint64_t s = 0x9E3779B97F4A7C15ull;
  for (uint64_t i = 0; i < 4 * n; i++) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    hp[i] = (float)((s >> 40) & 0xFFFFFF) / 16777216.0f * ((i & 3) == 3 ? 1.0f : 100.0f);
  }

  float *dp = NULL, *da = NULL;
  cudaMalloc(&dp, 16 * n);
  cudaMalloc(&da, 12 * n);
  int tpb = 256;
  int grid = (int)((n + tpb - 1) / tpb);

  cudaEvent_t ev0, ev1;
  cudaEventCreate(&ev0);
  cudaEventCreate(&ev1);

  /* Warm-up */
  cudaMemcpy(dp, hp, 16 * n, cudaMemcpyHostToDevice);
  if (fast) nbody_fast_kernel<<<grid, tpb>>>(da, dp, n);
  else nbody_exact_kernel<<<grid, tpb>>>(da, dp, n);
  cudaMemcpy(ha, da, 12 * n, cudaMemcpyDeviceToHost);
  cudaDeviceSynchronize();

  double best_wall = 1e30, best_gpu = 1e30;
  for (int r = 0; r < reps; r++) {
    double t0 = now_s();
    cudaMemcpy(dp, hp, 16 * n, cudaMemcpyHostToDevice);
    cudaEventRecord(ev0);
    if (fast) nbody_fast_kernel<<<grid, tpb>>>(da, dp, n);
    else nbody_exact_kernel<<<grid, tpb>>>(da, dp, n);
    cudaEventRecord(ev1);
    cudaMemcpy(ha, da, 12 * n, cudaMemcpyDeviceToHost);
    cudaDeviceSynchronize();
    double wall = now_s() - t0;
    float ms = 0.0f;
    cudaEventElapsedTime(&ms, ev0, ev1);
    if (wall < best_wall) best_wall = wall;
    if (ms * 1e-3 < best_gpu) best_gpu = ms * 1e-3;
  }

  double pairs = (double)n * (double)n;
  double flops = 20.0 * pairs;
  printf("n=%llu kernel=%.3fms (%.1f GFLOPS, %.2f pairs/ns) e2e=%.3fms checksum=%016llx\n",
         (unsigned long long)n, best_gpu * 1e3, flops / (best_gpu * 1e9),
         pairs / (best_gpu * 1e9), best_wall * 1e3,
         (unsigned long long)checksum_u32(ha, 3 * n));
  return 0;
}
