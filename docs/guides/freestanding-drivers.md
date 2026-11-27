# Freestanding Systems & Formally Verified Hardware Drivers

CleverLang supports building **freestanding, zero-heap, zero-trap, formally verified hardware drivers** with zero `unsafe` blocks, zero raw pointer arithmetic in user code, and zero C standard library or runtime dependencies.

## 1. `--freestanding` Compilation Mode

```bash
CLEVER_TV=strict clever c examples/drivers/pl011_uart.clvr --freestanding --require-noabort -o pl011_uart.c
clang -std=c11 -ffreestanding -nostdlib -fno-builtin -O2 -Wall -Wextra -Werror -c pl011_uart.c -o pl011_uart.o
nm -u pl011_uart.o   # 0 undefined external symbols
```

What `--freestanding` enforces at compile time:
- **Pure freestanding C11 headers only**: emits `#include <stdint.h>`, `<stdbool.h>`, and `<stddef.h>` — zero `<stdlib.h>`, `<stdio.h>`, `<string.h>`, or `<pthread.h>`.
- **Zero libc / runtime dependencies**: emits self-contained `static inline` `clv_memcpy`, `clv_memmove`, `clv_memset`, and `clv_memcmp` helpers annotated with `no_builtin`, plus `no_stack_protector` so objects link cleanly with `clang -ffreestanding -nostdlib -fno-builtin` and `nm -u` reports **0 undefined symbols**.
- **Zero heap allocations**: rejects any reachable `Buf`/`Bytes`/`String` heap allocation primitives (`halloc`, `hfree`, `hrealloc`, `outOfMemory`) at compile time.
- **Zero runtime traps**: implies `--require-noabort` and verifies that **every exported and reachable function** has **0 remaining traps** (no `__builtin_trap()`, no unchecked arithmetic, no unchecked array bounds, no unproven preconditions).
- **Zero hosted runtime**: rejects `--exe`, `--count-checks`, `par for`, `suspend` tasks, and hosted OS I/O calls.
- **Translation Validation**: fully compatible with `CLEVER_TV=strict` (`--tv=strict`).

## 2. Capability-Based Hardware MMIO & Memory Barriers (`Mmio`)

`Mmio` is an embedded `@world cap class` (`Clever/Prelude/mmio.clvr`) representing exclusive, affine authority over a bounded physical register window `(base: U64, size: U64)`:

| Method | Contract (statically proven under `@noabort(strict)`) | Freestanding C11 Emission |
|---|---|---|
| `read8(&mut this, off: U64): U8` | `off < this.size` | `*(volatile uint8_t *)(base + off)` |
| `write8(&mut this, off: U64, v: U8)` | `off < this.size` | `*(volatile uint8_t *)(base + off) = v` |
| `read32(&mut this, off: U64): U32` | `size >= 4 && off <= size -% 4 && (off & 3) == 0` | `*(volatile uint32_t *)(base + off)` |
| `write32(&mut this, off: U64, v: U32)` | `size >= 4 && off <= size -% 4 && (off & 3) == 0` | `*(volatile uint32_t *)(base + off) = v` |
| `read64(&mut this, off: U64): U64` | `size >= 8 && off <= size -% 8 && (off & 7) == 0` | `*(volatile uint64_t *)(base + off)` |
| `write64(&mut this, off: U64, v: U64)` | `size >= 8 && off <= size -% 8 && (off & 7) == 0` | `*(volatile uint64_t *)(base + off) = v` |
| `fenceRead(&mut this)` | total | `__atomic_thread_fence(__ATOMIC_ACQUIRE)` |
| `fenceWrite(&mut this)` | total | `__atomic_thread_fence(__ATOMIC_RELEASE)` |
| `fenceFull(&mut this)` | total | `__atomic_thread_fence(__ATOMIC_SEQ_CST)` |
| `subWindow(this, off: U64, len: U64): Mmio` | `off <= size && len <= size -% off` | Owned capability attenuation |
| `withWindowBool/U32/U64(&mut this, off, len, fallback, body)` | checked once at entry (zero traps) | Borrowed sub-window with statically known `len` |

### Why `withWindow*` Eliminates Every Bounds & Alignment Check
At an exported C boundary, the caller supplies an arbitrary `MmioRegion { base, size, ops }`. Wrapping register accesses in `mmio.withWindowBool(0u64, MIN_SIZE, false) { dev -> ... }` checks `size >= MIN_SIZE` once at entry (returning `false` without trapping if undersized) and binds a local attenuated `Mmio` whose window length is statically known (`MIN_SIZE`). Because hardware MMIO ops pass `base` by value without escaping the capability handle, the optimizer statically proves and eliminates every bounds and alignment check across loops and multiple register reads/writes. Any out-of-bounds offset or misaligned access (e.g. `dev.read32(0x02u64)`) fails to discharge and is rejected at compile time under `--freestanding`.

### Deterministic Host Simulation & Formal Model
- **Interpreter (`clever run`)**: `Mmio` is backed by a deterministic byte-addressed simulated MMIO register map (`Clever/Flow/Interp.lean`), allowing driver logic to be executed and tested on host without physical hardware.
- **Lean Model (`clever lean` / `clever prove`)**: `Mmio` lowers to its pure functional model `MmioRegion` with pure oracle functions (`mmioOracle8/32/64`), enabling kernel-checked `proof by bv` and Lean proofs alongside driver code.

## 3. Alignment Control (`@align(N)`)

Records may declare an explicit power-of-two minimum alignment (`1..4096` bytes) for cacheline- or page-aligned DMA rings and hardware descriptors:

```clever
@align(16)
data VirtqDesc(val addr: U64, val len: U32, val flags: U16, val next: U16)

@align(64)
data VirtqAvail(val flags: U16, val idx: U16, val ring: Array<U16, 16>, val usedEvent: U16)
```

`@align(N)` propagates uniformly through `Core.Ty.alignOf`, `Core.Ty.sizeOf`, Flow `alloca` (`_Alignas(N)`), data segments, and `clever header` C/Rust FFI headers.

## 4. Linear DMA Ownership (`lib/std/dma.clvr`) & Verified Reference Drivers

Three freestanding drivers demonstrate end-to-end verified systems programming:

1. **ARM64 PrimeCell PL011 UART (`examples/drivers/pl011_uart.clvr`)**
   - Full PL011 register map (`DR`, `FR`, `IBRD`, `FBRD`, `LCR_H`, `CR`, `IMSC`, `ICR`), baud-rate divider math (`pl011_calc_baud`), init, bounded-spin polled TX/RX byte and buffer I/O, flush, and `subWindow` / `withWindowU32` capability attenuation.
   - Kernel-proven `proof by bv` laws verifying 6-bit FBRD, 16-bit IBRD, zero-baud rejection, QEMU `virt` 24 MHz @ 115200 baud (`IBRD=13, FBRD=1`), and exact `FR` bit independence.
2. **VirtIO v1.2 Split Virtqueue Driver Core (`examples/drivers/virtio_ring.clvr` + `lib/std/dma.clvr`)**
   - Exact VirtIO v1.2 §2.7 split descriptor (16B), `VirtqAvail`, and `VirtqUsed` layouts (`@align(16)` / `@align(64)`), single and 2-descriptor chained (`VIRTQ_DESC_F_NEXT`) submissions, MMIO doorbell writes (`0x50`) and IRQ ack (`0x60`/`0x64`) with acquire/release/seq_cst fences.
   - Linear DMA ownership table (`DmaSlotPool`: `FREE -> CPU -> DEV -> CPU -> FREE`) preventing CPU access to hardware-owned in-flight DMA buffers until reclaimed from `used`.
   - Kernel-proven `proof by bv` laws for 16-bit ring wraparound, slot conservation (`free + cpu + dev == 16`), OOB rejection, and CPU/device ownership exclusivity.
   - Verified end-to-end against a C VirtIO-Net device emulator exchanging 1,600 TX/RX and chained frames under ASan+UBSan.
3. **NVMe 2.0 SQE/CQE Command Codec & Doorbell Core (`examples/drivers/nvme_sqe.clvr`)**
   - Exact 64-byte NVMe 2.0 SQE (`Admin Identify`, `NVM Read`, `NVM Write`, `NVM Flush`) and 16-byte CQE little-endian bit layouts, phase-tag CQE polling with wraparound phase inversion, status decoding (`SC`, `SCT`, `CRD`, `MORE`, `DNR`), and MMIO doorbell rings (`0x1000 + idx * 4`).
   - Kernel-proven `proof by bv` roundtrip laws on all SQE/CQE bit fields and phase-tag parity.

Run the entire driver verification suite with:
```bash
tests/drivers/run.sh
```

## 5. Roadmap: Phase 3 (Audited `unsafe`, Interrupts & Bare-Metal Targets)

What works today covers pure, trap-free, zero-heap driver cores compiled to freestanding C11 object files and linked into a C/assembly kernel or simulator. Planned Phase 3 additions:
- **Audited `unsafe` DMA Physical Mapping**: connect `lib/std/dma.clvr` slot tokens with `Perm` fractional permissions (`Clever/Prelude/unsafe.clvr`) and IOMMU/physical-address constructors inside a tiny audited `unsafe` kernel layer.
- **Interrupt Service Routines (`@isr`)**: stack-bounded, non-blocking ISR entry points with compile-time irq-safe capability splitting (disjoint MMIO IRQ-ack windows vs. bottom-half queue windows).
- **Bare-Metal Cross-Targets**: first-class `--target=aarch64-none-elf` / `riscv64-none-elf` flags and linker scripts for booting verified CleverLang drivers directly on QEMU `virt` and real hardware boards.
