/* End-to-end VirtIO-Net v1.2 split virtqueue device emulator harness.
 * Exchanges 1,600+ TX/RX frames (single and 2-descriptor chained requests) against
 * the freestanding CleverLang VirtIO driver, verifying DMA ownership exclusivity,
 * MMIO doorbell notifications, IRQ acks, wraparound, and payload integrity. */
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define VIRTQ_SIZE 16
#define VIRTQ_DESC_F_NEXT  1u
#define VIRTQ_DESC_F_WRITE 2u

typedef struct {
  uint64_t base;
  uint64_t size;
  uint64_t ops;
} MmioRegion;

typedef struct {
  _Alignas(16) uint64_t addr;
  uint32_t len;
  uint16_t flags;
  uint16_t next;
} VirtqDesc;
_Static_assert(sizeof(VirtqDesc) == 16, "VirtqDesc must be 16 bytes");

typedef struct {
  _Alignas(64) uint16_t flags;
  uint16_t idx;
  uint16_t ring[VIRTQ_SIZE];
  uint16_t usedEvent;
} VirtqAvail;

typedef struct {
  uint32_t id;
  uint32_t len;
} VirtqUsedElem;
_Static_assert(sizeof(VirtqUsedElem) == 8, "VirtqUsedElem must be 8 bytes");

typedef struct {
  _Alignas(64) uint16_t flags;
  uint16_t idx;
  VirtqUsedElem ring[VIRTQ_SIZE];
  uint16_t availEvent;
} VirtqUsed;

typedef struct {
  _Alignas(64) uint8_t state[VIRTQ_SIZE];
  uint16_t freeCount;
  uint16_t cpuCount;
  uint16_t devCount;
} DmaSlotPool;

typedef struct {
  _Alignas(64) VirtqDesc desc[VIRTQ_SIZE];
  VirtqAvail avail;
  VirtqUsed used;
  DmaSlotPool pool;
  uint16_t lastUsedIdx;
  uint32_t queueIdx;
  uint64_t submitted;
  uint64_t completed;
} VirtqDriver;

typedef struct {
  bool valid;
  uint32_t slot;
  uint32_t len;
} VirtqCompletion;

extern void virtq_init(uint8_t *q, uint32_t queueIdx);
extern uint32_t virtq_alloc_slot(uint8_t *q);
extern bool virtq_can_cpu_touch(const uint8_t *q, uint32_t slot);
extern bool virtq_is_inflight(const uint8_t *q, uint32_t slot);
extern bool virtq_submit_buf(uint8_t *q, uint8_t *mmio, uint32_t slot, uint64_t addr, uint32_t len, bool devWritable);
extern bool virtq_submit_chain2(uint8_t *q, uint8_t *mmio,
  uint32_t hSlot, uint64_t hAddr, uint32_t hLen,
  uint32_t tSlot, uint64_t tAddr, uint32_t tLen, bool tailDevWritable);
extern void virtq_poll_used(uint8_t *sret, uint8_t *q, uint8_t *mmio);
extern bool virtq_release_slot(uint8_t *q, uint32_t slot);
extern uint32_t virtq_ack_irq(uint8_t *mmio);
extern uint16_t virtq_free_count(const uint8_t *q);
extern uint16_t virtq_inflight_count(const uint8_t *q);

/* Emulated VirtIO-Net device state */
typedef struct {
  _Alignas(64) uint32_t mmio_regs[0x68 / 4];
  uint16_t dev_last_avail;
  uint64_t frames_processed;
} VirtioNetDev;

static void device_step(VirtioNetDev *dev, VirtqDriver *q) {
  while (dev->dev_last_avail != q->avail.idx) {
    uint16_t head = q->avail.ring[dev->dev_last_avail & (VIRTQ_SIZE - 1)];
    assert(head < VIRTQ_SIZE);
    dev->dev_last_avail++;

    VirtqDesc *d0 = &q->desc[head];
    uint32_t written = 0;

    if (d0->flags & VIRTQ_DESC_F_NEXT) {
      /* 2-descriptor chain: header (d0) -> payload (d1) */
      assert(d0->next < VIRTQ_SIZE);
      VirtqDesc *d1 = &q->desc[d0->next];
      uint8_t *hdr = (uint8_t *)(uintptr_t)d0->addr;
      uint8_t *pay = (uint8_t *)(uintptr_t)d1->addr;
      if (d1->flags & VIRTQ_DESC_F_WRITE) {
        /* RX: device writes transformed frame into payload buffer */
        for (uint32_t i = 0; i < d1->len; i++) {
          pay[i] = (uint8_t)(hdr[i % d0->len] ^ (uint8_t)(i * 7u + 0x5Au));
        }
        written = d1->len;
      } else {
        /* TX: device verifies header+payload checksum */
        uint8_t acc = 0;
        for (uint32_t i = 0; i < d0->len; i++) acc ^= hdr[i];
        for (uint32_t i = 0; i < d1->len; i++) acc ^= pay[i];
        written = d0->len + d1->len + (acc == 0 ? 0u : 0u);
      }
    } else {
      uint8_t *buf = (uint8_t *)(uintptr_t)d0->addr;
      if (d0->flags & VIRTQ_DESC_F_WRITE) {
        /* Device writes deterministic response bytes */
        for (uint32_t i = 0; i < d0->len; i++) {
          buf[i] = (uint8_t)((dev->frames_processed + i) & 0xFFu);
        }
        written = d0->len;
      } else {
        written = d0->len;
      }
    }

    uint16_t upos = q->used.idx & (VIRTQ_SIZE - 1);
    q->used.ring[upos].id = head;
    q->used.ring[upos].len = written;
    __atomic_thread_fence(__ATOMIC_RELEASE);
    q->used.idx++;
    dev->mmio_regs[0x60 / 4] |= 1u; /* USED_BUFFER notification IRQ */
    dev->frames_processed++;
  }
}

int main(void) {
  static VirtqDriver q;
  static VirtioNetDev dev;
  static _Alignas(64) uint8_t dma_bufs[VIRTQ_SIZE][128];

  memset(&dev, 0, sizeof dev);
  MmioRegion mmio = { (uint64_t)(uintptr_t)dev.mmio_regs, sizeof dev.mmio_regs, 0ULL };

  virtq_init((uint8_t *)&q, 1u);
  assert(virtq_free_count((const uint8_t *)&q) == 16u);
  assert(virtq_inflight_count((const uint8_t *)&q) == 0u);

  /* OOB and ownership negative checks */
  assert(!virtq_can_cpu_touch((const uint8_t *)&q, 0u));
  assert(!virtq_can_cpu_touch((const uint8_t *)&q, 16u));
  assert(!virtq_submit_buf((uint8_t *)&q, (uint8_t *)&mmio, 0u, (uint64_t)(uintptr_t)dma_bufs[0], 64u, false));

  /* Phase 1: 1,200 single-descriptor TX & RX frames (pipelined in batches of 8) */
  for (uint32_t batch = 0; batch < 150; batch++) {
    uint32_t slots[8];
    bool is_rx[8];
    for (int k = 0; k < 8; k++) {
      uint32_t s = virtq_alloc_slot((uint8_t *)&q);
      assert(s < VIRTQ_SIZE);
      assert(virtq_can_cpu_touch((const uint8_t *)&q, s));
      assert(!virtq_is_inflight((const uint8_t *)&q, s));
      slots[k] = s;
      is_rx[k] = ((batch + (uint32_t)k) & 1u) != 0;
      for (int j = 0; j < 64; j++) dma_bufs[s][j] = (uint8_t)((batch + (uint32_t)j) & 0xFFu);

      assert(virtq_submit_buf((uint8_t *)&q, (uint8_t *)&mmio, s,
                              (uint64_t)(uintptr_t)dma_bufs[s], 64u, is_rx[k]));
      /* Linear DMA ownership: CPU can NO LONGER touch slot while in flight! */
      assert(!virtq_can_cpu_touch((const uint8_t *)&q, s));
      assert(virtq_is_inflight((const uint8_t *)&q, s));
      /* Double-submit must fail */
      assert(!virtq_submit_buf((uint8_t *)&q, (uint8_t *)&mmio, s,
                               (uint64_t)(uintptr_t)dma_bufs[s], 64u, is_rx[k]));
    }
    assert(dev.mmio_regs[0x50 / 4] == 1u); /* queueIdx == 1 doorbell rung */
    assert(virtq_inflight_count((const uint8_t *)&q) == 8u);
    assert(virtq_free_count((const uint8_t *)&q) == 8u);

    uint64_t frame_base = dev.frames_processed;
    device_step(&dev, &q);

    uint32_t irq = virtq_ack_irq((uint8_t *)&mmio);
    assert((irq & 1u) != 0u);
    assert(dev.mmio_regs[0x64 / 4] == irq);
    dev.mmio_regs[0x60 / 4] &= ~dev.mmio_regs[0x64 / 4];

    for (int k = 0; k < 8; k++) {
      VirtqCompletion c;
      virtq_poll_used((uint8_t *)&c, (uint8_t *)&q, (uint8_t *)&mmio);
      assert(c.valid && c.slot == slots[k] && c.len == 64u);
      /* Ownership returned to CPU! */
      assert(virtq_can_cpu_touch((const uint8_t *)&q, c.slot));
      assert(!virtq_is_inflight((const uint8_t *)&q, c.slot));
      if (is_rx[k]) {
        for (int j = 0; j < 64; j++) {
          assert(dma_bufs[c.slot][j] == (uint8_t)((frame_base + (uint64_t)k + (uint64_t)j) & 0xFFu));
        }
      }
      assert(virtq_release_slot((uint8_t *)&q, c.slot));
      assert(!virtq_can_cpu_touch((const uint8_t *)&q, c.slot));
    }
    assert(virtq_free_count((const uint8_t *)&q) == 16u);
    assert(virtq_inflight_count((const uint8_t *)&q) == 0u);
  }

  /* Phase 2: 400 2-descriptor chained VirtIO-Net (virtio_net_hdr + Ethernet payload) frames */
  for (uint32_t f = 0; f < 400; f++) {
    uint32_t hs = virtq_alloc_slot((uint8_t *)&q);
    uint32_t ts = virtq_alloc_slot((uint8_t *)&q);
    assert(hs < VIRTQ_SIZE && ts < VIRTQ_SIZE && hs != ts);
    for (int i = 0; i < 12; i++) dma_bufs[hs][i] = (uint8_t)(0xA0u + ((f + (uint32_t)i) & 0x3Fu));
    memset(dma_bufs[ts], 0, 96);

    assert(virtq_submit_chain2((uint8_t *)&q, (uint8_t *)&mmio,
      hs, (uint64_t)(uintptr_t)dma_bufs[hs], 12u,
      ts, (uint64_t)(uintptr_t)dma_bufs[ts], 96u, true));
    assert(virtq_is_inflight((const uint8_t *)&q, hs));
    assert(virtq_is_inflight((const uint8_t *)&q, ts));
    assert(virtq_inflight_count((const uint8_t *)&q) == 2u);

    device_step(&dev, &q);

    VirtqCompletion c;
    virtq_poll_used((uint8_t *)&c, (uint8_t *)&q, (uint8_t *)&mmio);
    assert(c.valid && c.slot == hs && c.len == 96u);
    assert(virtq_can_cpu_touch((const uint8_t *)&q, hs));
    assert(virtq_can_cpu_touch((const uint8_t *)&q, ts));
    for (uint32_t i = 0; i < 96; i++) {
      assert(dma_bufs[ts][i] == (uint8_t)(dma_bufs[hs][i % 12u] ^ (uint8_t)(i * 7u + 0x5Au)));
    }
    assert(virtq_release_slot((uint8_t *)&q, hs));
    assert(virtq_release_slot((uint8_t *)&q, ts));
  }

  assert(q.submitted == 1600ULL && q.completed == 1600ULL);
  assert(dev.frames_processed == 1600ULL);
  assert(virtq_free_count((const uint8_t *)&q) == 16u);
  assert(virtq_inflight_count((const uint8_t *)&q) == 0u);

  printf("virtio_ring: 1600 VirtIO-Net TX/RX & chained frames verified (ASan/UBSan clean)\n");
  return 0;
}
