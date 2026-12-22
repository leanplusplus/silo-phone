ENTRY(_image_start)

SECTIONS
{
    . = 0x0;

    .text : {
        *(.text.head)
        *(.text.boot)
        . = ALIGN(0x800);
        *(.text.vectors)
        *(.text*)
    }

    .rodata : ALIGN(4096) {
        *(.rodata*)
    }

    .rela.dyn : ALIGN(8) {
        _rela_start = .;
        *(.rela.dyn)
        *(.rela*)
        _rela_end = .;
    }

    .got : ALIGN(8) {
        *(.got*)
    }

    .data : ALIGN(4096) {
        *(.data*)
    }

    .bss (NOLOAD) : ALIGN(4096) {
        _bss_start = .;
        *(.bss*)
        *(COMMON)
        . = ALIGN(16);
        _bss_end = .;
    }

    . = ALIGN(4096);
    . += 0x40000; /* 256 KiB EL2 stack */
    _el2_stack_top = .;
    _image_end = .;

    /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) *(.dynamic) *(.dynsym) *(.dynstr) *(.hash) *(.gnu.hash) }
}
