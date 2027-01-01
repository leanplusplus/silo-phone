/* Freestanding x86_64 PIE linker script for Silo Ring-3 Guest Apps.
 * Exports 4 KiB-aligned W^X boundary symbols:
 *   RX : [_r3_rx_start, _r3_rx_end)
 *   RO : [_r3_ro_start, _r3_ro_end)
 *   RW : [_r3_rw_start, _r3_rw_end) (contains .got, .data.rel.ro, .data, .bss)
 */
ENTRY(_r3_start)

SECTIONS
{
    . = 0x0;

    .text : {
        _r3_rx_start = .;
        *(.text.entry)
        *(.text*)
        . = ALIGN(4096);
        _r3_rx_end = .;
    }

    .rodata : ALIGN(4096) {
        _r3_ro_start = .;
        *(.rodata*)
    }

    .rela.dyn : ALIGN(8) {
        _r3_rela_start = .;
        *(.rela.dyn)
        *(.rela*)
        _r3_rela_end = .;
    }

    . = ALIGN(4096);
    _r3_ro_end = .;
    _r3_rw_start = .;

    .got : ALIGN(8) {
        *(.got*)
    }

    .data.rel.ro : ALIGN(8) {
        *(.data.rel.ro*)
    }

    .data : ALIGN(16) {
        *(.data*)
    }

    .bss (NOLOAD) : ALIGN(16) {
        _r3_bss_start = .;
        *(.bss*)
        *(COMMON)
        . = ALIGN(4096);
        _r3_bss_end = .;
    }

    _r3_rw_end = .;

    /DISCARD/ : {
        *(.comment)
        *(.note*)
        *(.eh_frame*)
        *(.dynamic)
        *(.dynsym)
        *(.dynstr)
        *(.hash)
        *(.gnu.hash)
    }
}
