/* Inline hot-path x86_64 MMIO / barrier HAL helpers for SiloX86 Lean IR modules.
 *
 * Included via -include x86_uefi/x86_hal_inline.h ONLY when compiling Lean IR
 * modules (not uefi_boot.c), eliminating cross-TU MS x64 call/ret overhead on
 * every packet descriptor and header read/write.
 */
#ifndef SILO_X86_HAL_INLINE_H
#define SILO_X86_HAL_INLINE_H

extern inline __attribute__((gnu_inline, always_inline))
uint8_t x86_hal_rd8(uint64_t pa) {
    return *(volatile uint8_t *)(uintptr_t)pa;
}

extern inline __attribute__((gnu_inline, always_inline))
uint16_t x86_hal_rd16(uint64_t pa) {
    return *(volatile uint16_t *)(uintptr_t)pa;
}

extern inline __attribute__((gnu_inline, always_inline))
uint32_t x86_hal_rd32(uint64_t pa) {
    return *(volatile uint32_t *)(uintptr_t)pa;
}

extern inline __attribute__((gnu_inline, always_inline))
uint64_t x86_hal_rd64(uint64_t pa) {
    return *(volatile uint64_t *)(uintptr_t)pa;
}

extern inline __attribute__((gnu_inline, always_inline))
lean_object * x86_hal_wr8(uint64_t pa, uint8_t v) {
    *(volatile uint8_t *)(uintptr_t)pa = v;
    return lean_box(0);
}

extern inline __attribute__((gnu_inline, always_inline))
lean_object * x86_hal_wr16(uint64_t pa, uint16_t v) {
    *(volatile uint16_t *)(uintptr_t)pa = v;
    return lean_box(0);
}

extern inline __attribute__((gnu_inline, always_inline))
lean_object * x86_hal_wr32(uint64_t pa, uint32_t v) {
    *(volatile uint32_t *)(uintptr_t)pa = v;
    return lean_box(0);
}

extern inline __attribute__((gnu_inline, always_inline))
lean_object * x86_hal_wr64(uint64_t pa, uint64_t v) {
    *(volatile uint64_t *)(uintptr_t)pa = v;
    return lean_box(0);
}

extern inline __attribute__((gnu_inline, always_inline))
lean_object * x86_hal_mfence(void) {
    __asm__ volatile ("mfence" ::: "memory");
    return lean_box(0);
}

extern inline __attribute__((gnu_inline, always_inline))
lean_object * x86_hal_pause(void) {
    __asm__ volatile ("pause" ::: "memory");
    return lean_box(0);
}

#endif
