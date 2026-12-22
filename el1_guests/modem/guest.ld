ENTRY(_el1_start)

PHDRS
{
    text   PT_LOAD FLAGS(5); /* R | X */
    rodata PT_LOAD FLAGS(4); /* R */
    data   PT_LOAD FLAGS(6); /* R | W */
}

SECTIONS
{
    . = 0x0;

    .text : ALIGN(4096) {
        _el1_text_start = .;
        *(.text.entry)
        *(.text*)
        . = ALIGN(4096);
        _el1_text_end = .;
    } :text

    .rodata : ALIGN(4096) {
        _el1_rodata_start = .;
        *(.rodata*)
        . = ALIGN(4096);
        _el1_rodata_end = .;
    } :rodata

    .rela.dyn : ALIGN(16) {
        _el1_rela_start = .;
        *(.rela.dyn)
        *(.rela*)
        _el1_rela_end = .;
    } :rodata

    .data : ALIGN(4096) {
        _el1_data_start = .;
        *(.got*)
        *(.data*)
        . = ALIGN(4096);
        _el1_data_end = .;
    } :data

    .bss (NOLOAD) : ALIGN(4096) {
        _el1_bss_start = .;
        *(.bss*)
        *(COMMON)
        . = ALIGN(4096);
        _el1_bss_end = .;
    } :data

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
