ENTRY(_el1_start)

SECTIONS
{
    . = 0x0;

    .text : {
        *(.text.entry)
        *(.text*)
    }

    .rodata : ALIGN(4096) {
        *(.rodata*)
    }

    .rela.dyn : ALIGN(4096) {
        _el1_rela_start = .;
        *(.rela.dyn)
        *(.rela*)
        _el1_rela_end = .;
    }

    .got : ALIGN(8) {
        *(.got*)
    }

    .data : ALIGN(4096) {
        *(.data*)
    }

    .bss (NOLOAD) : ALIGN(16) {
        _el1_bss_start = .;
        *(.bss*)
        *(COMMON)
        . = ALIGN(16);
        _el1_bss_end = .;
    }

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
