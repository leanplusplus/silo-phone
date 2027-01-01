ENTRY(_el1_start)

SECTIONS
{
    . = 0x0;

    .text : {
        _el1_rx_start = .;
        *(.text.entry)
        *(.text*)
        . = ALIGN(4096);
        _el1_rx_end = .;
    }

    .rodata : ALIGN(4096) {
        _el1_ro_start = .;
        *(.rodata*)
    }

    .rela.dyn : ALIGN(8) {
        _el1_rela_start = .;
        *(.rela.dyn)
        *(.rela*)
        _el1_rela_end = .;
    }

    . = ALIGN(4096);
    _el1_ro_end = .;
    _el1_rw_start = .;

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
        _el1_bss_start = .;
        *(.bss*)
        *(COMMON)
        . = ALIGN(4096);
        _el1_bss_end = .;
    }

    _el1_rw_end = .;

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
