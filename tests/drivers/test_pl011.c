/* Host C test harness for the freestanding ARM64 PL011 UART CleverLang driver. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct {
  uint64_t base;
  uint64_t size;
  uint64_t ops;
} MmioRegion;

typedef struct {
  uint32_t ibrd;
  uint32_t fbrd;
  bool valid;
} Pl011Baud;

extern void pl011_calc_baud(uint8_t *sret, uint64_t uartClk, uint64_t baud);
extern bool pl011_init(uint8_t *mmio, uint64_t uartClk, uint64_t baud);
extern bool pl011_try_tx(uint8_t *mmio, uint8_t byte);
extern bool pl011_tx_poll(uint8_t *mmio, uint8_t byte, uint32_t maxSpins);
extern uint64_t pl011_tx_buf(uint8_t *mmio, const uint8_t *buf, uint64_t len, uint32_t maxSpinsPerByte);
extern uint32_t pl011_try_rx(uint8_t *mmio);
extern uint64_t pl011_rx_buf(uint8_t *mmio, uint8_t *dst, uint64_t len);
extern bool pl011_flush(uint8_t *mmio, uint32_t maxSpins);
extern uint32_t pl011_read_flags_attenuated(uint8_t *mmio);

#define REG_DR    (0x00 / 4)
#define REG_FR    (0x18 / 4)
#define REG_IBRD  (0x24 / 4)
#define REG_FBRD  (0x28 / 4)
#define REG_LCR_H (0x2C / 4)
#define REG_CR    (0x30 / 4)
#define REG_IMSC  (0x38 / 4)
#define REG_ICR   (0x44 / 4)

int main(void) {
  _Alignas(64) uint32_t regs[0x48 / 4];
  memset(regs, 0, sizeof regs);

  /* 1. Baud-rate math check (24 MHz ARM QEMU virt clock @ 115200 baud) */
  Pl011Baud b;
  pl011_calc_baud((uint8_t *)&b, 24000000ULL, 115200ULL);
  assert(b.valid && b.ibrd == 13u && b.fbrd == 1u);

  pl011_calc_baud((uint8_t *)&b, 24000000ULL, 0ULL);
  assert(!b.valid);

  /* 2. Undersized MMIO window safely rejected without trapping */
  MmioRegion tiny = { (uint64_t)(uintptr_t)regs, 0x20ULL, 0ULL };
  assert(!pl011_init((uint8_t *)&tiny, 24000000ULL, 115200ULL));
  assert(!pl011_try_tx((uint8_t *)&tiny, 'A'));
  assert(pl011_try_rx((uint8_t *)&tiny) == 0x100u);

  /* 3. Full PL011 initialization */
  MmioRegion mmio = { (uint64_t)(uintptr_t)regs, sizeof regs, 0ULL };
  assert(pl011_init((uint8_t *)&mmio, 24000000ULL, 115200ULL));
  assert(regs[REG_IBRD] == 13u);
  assert(regs[REG_FBRD] == 1u);
  assert(regs[REG_LCR_H] == 0x70u);
  assert(regs[REG_CR] == 0x0301u);
  assert(regs[REG_IMSC] == 0u);
  assert(regs[REG_ICR] == 0x07FFu);
  assert(mmio.ops >= 9ULL);

  /* 4. TX when TXFF is set (FIFO full) vs clear */
  regs[REG_FR] = 0x20u; /* TXFF = 1 */
  assert(!pl011_try_tx((uint8_t *)&mmio, 'X'));
  assert(!pl011_tx_poll((uint8_t *)&mmio, 'X', 8u));

  regs[REG_FR] = 0x80u; /* TXFE = 1, TXFF = 0, BUSY = 0 */
  assert(pl011_try_tx((uint8_t *)&mmio, 'H'));
  assert((regs[REG_DR] & 0xFFu) == 'H');
  assert(pl011_flush((uint8_t *)&mmio, 4u));

  /* 5. TX buffer streaming */
  const uint8_t msg[] = "CleverLang-PL011!";
  uint64_t sent = pl011_tx_buf((uint8_t *)&mmio, msg, sizeof(msg) - 1, 4u);
  assert(sent == sizeof(msg) - 1);
  assert((regs[REG_DR] & 0xFFu) == '!');

  /* 6. RX when RXFE is set vs clear */
  regs[REG_FR] = 0x10u; /* RXFE = 1 */
  assert(pl011_try_rx((uint8_t *)&mmio) == 0x100u);

  regs[REG_FR] = 0x00u; /* RXFE = 0 */
  regs[REG_DR] = 0x0000055Au; /* upper status bits masked off */
  assert(pl011_try_rx((uint8_t *)&mmio) == 0x5Au);

  uint8_t rxbuf[4] = {0};
  regs[REG_DR] = 0x42u;
  uint64_t got = pl011_rx_buf((uint8_t *)&mmio, rxbuf, 4);
  assert(got == 4 && rxbuf[0] == 0x42u && rxbuf[3] == 0x42u);

  /* 7. Capability attenuation: subWindow(PL011_FR, 4) reads exact FR register */
  regs[REG_FR] = 0x98u;
  MmioRegion copy = mmio; /* by-value copy for C ABI call */
  assert(pl011_read_flags_attenuated((uint8_t *)&copy) == 0x98u);

  printf("pl011_uart: all MMIO register, baud, TX/RX, and subWindow checks passed\n");
  return 0;
}
