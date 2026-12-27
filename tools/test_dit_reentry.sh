#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# QEMU test: `el2_call_el1` must start a guest with PSTATE.DIT=1, since the MailVault and Winnow guests
# work with keys; DIT must be 1 in EL2 whenever a guest traps back in, by `hvc` or by interrupt, even
# if the guest turned it off; and a guest's own DIT setting must survive the trip.
# Links the real vectors and trap entries of pixel_boot.S (needs tools/build_el2.sh to have run).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
CC="$LLVM_TC/bin/clang"
LD="$ROOT_DIR/build/ld.lld"
OUT="build/faultcheck"
mkdir -p "$OUT"
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"
[[ -f build/el2/pixel_boot.o ]] || { echo "test_dit_reentry.sh: missing build/el2/pixel_boot.o (run tools/build_el2.sh first)" >&2; exit 2; }

cat > "$OUT/dit.ld" <<'EOF'
ENTRY(dc_start)
SECTIONS {
  . = 0x40080000;
  .text : { *(.text.dc) . = ALIGN(2048); dc_vectors = .; KEEP(*(.text.vectors)) *(.text*) }
  .rodata : { *(.rodata*) }
  .data : { *(.data*) }
  .bss : { *(.bss*) *(COMMON) }
  . = ALIGN(4096);
  . += 0x8000;
  dc_el2_stack_top = .;
}
EOF

cat > "$OUT/dit.S" <<'EOF'
#define DIT      S3_3_C4_C2_5
#define DIT_BIT  (1 << 24)
.macro puts label
    adr  x0, \label
    bl   dc_puts
.endm
.section .text.dc, "ax"
.global dc_start
dc_start:
    adrp x0, dc_el2_stack_top
    mov  sp, x0
    adrp x0, dc_vectors
    add  x0, x0, :lo12:dc_vectors
    msr  vbar_el2, x0
    /* GICv3: route SGI 0 of this core to EL2 */
    mov  x0, #9
    msr  S3_4_C12_C9_5, x0          /* ICC_SRE_EL2 = SRE | Enable */
    isb
    movz x1, #0x0800, lsl #16       /* GICD */
    mov  w0, #0x12
    str  w0, [x1]
    movz x1, #0x080a, lsl #16       /* GICR of CPU 0 */
    ldr  w0, [x1, #0x14]
    bic  w0, w0, #2
    str  w0, [x1, #0x14]
1:  ldr  w0, [x1, #0x14]
    tbnz w0, #2, 1b
    movz x1, #0x080b, lsl #16       /* its SGI frame */
    mov  w0, #1
    str  w0, [x1, #0x80]
    str  w0, [x1, #0x100]
    mov  x0, #0xff
    msr  S3_0_C4_C6_0, x0           /* ICC_PMR_EL1 */
    mov  x0, #1
    msr  S3_0_C12_C12_7, x0         /* ICC_IGRPEN1_EL1 */
    movz x0, #0x8000, lsl #16       /* HCR_EL2.RW */
    orr  x0, x0, #(1 << 4)          /* IMO */
    msr  hcr_el2, x0
    /* Stage 2, which `el2_call_el1` turns on: 0..1 GiB device, 1..2 GiB memory, one to one */
    adrp x0, dc_s2
    mov  x1, #0x4c5
    str  x1, [x0]
    movz x1, #0x4000, lsl #16
    movk x1, #0x07fd
    str  x1, [x0, #8]
    msr  vttbr_el2, x0
    ldr  x0, =0x80023559            /* 39-bit IPA from level 1, 4 KiB granule */
    msr  vtcr_el2, x0
    dsb  sy
    tlbi alle1
    dsb  sy
    isb

    bl   el2_enable_dit
    cbz  x0, dc_nodit
    adrp x0, dc_ret
    adr  x1, dc_guest
    mov  x2, xzr
    bl   el2_call_el1
dc_nodit:
    puts msg_nodit
    b    dc_off

dc_guest:                           /* EL1 */
    mrs  x1, DIT
    mov  x0, #4
    hvc  #0
    msr  DIT, xzr
    mov  x0, #0
    hvc  #0
    mov  x0, #1
    hvc  #0                         /* handler sends SGI 0, taken on return to EL1 */
    nop
    nop
    msr  DIT, xzr
    mrs  x1, DIT
    cbnz x1, 2f
    mov  x1, #DIT_BIT
    msr  DIT, x1
    mov  x0, #0
    hvc  #0
    mrs  x1, DIT
    cbz  x1, 2f
    mov  x0, #2
    hvc  #0
2:  mov  x0, #3
    hvc  #0
    b    .

/* Report DIT as the Lean trap handler would find it */
.global el2_handle_lower_sync
el2_handle_lower_sync:
    mrs  x9, DIT
    stp  x29, x30, [sp, #-32]!
    ldr  x10, [x0]                  /* guest x0 */
    stp  x9, x10, [sp, #16]
    cmp  x10, #4
    b.eq dc_start_bit
    cmp  x10, #2
    b.eq dc_ok
    b.hi dc_bad
    puts msg_sync
    bl   dc_bit
    ldr  x10, [sp, #24]
    cbz  x10, 1f
    mov  x0, #1
    msr  S3_0_C12_C11_5, x0         /* ICC_SGI1R_EL1: SGI 0 to CPU 0 */
    isb
1:  ldp  x29, x30, [sp], #32
    ret

.global el2_handle_lower_irq
el2_handle_lower_irq:
    mrs  x9, DIT
    stp  x29, x30, [sp, #-32]!
    str  x9, [sp, #16]
    mrs  x0, S3_0_C12_C12_0         /* ICC_IAR1_EL1 */
    msr  S3_0_C12_C12_1, x0         /* ICC_EOIR1_EL1 */
    isb
    puts msg_irq
    bl   dc_bit
    ldp  x29, x30, [sp], #32
    ret

dc_start_bit:
    ldr  x9, [x0, #8]               /* guest x1 */
    str  x9, [sp, #16]
    puts msg_start
    bl   dc_bit
    ldp  x29, x30, [sp], #32
    ret
dc_ok:
    puts msg_ok
    b    dc_off
dc_bad:
    puts msg_bad
dc_off:
    movz x0, #0x8400, lsl #16
    movk x0, #0x0008                /* PSCI SYSTEM_OFF */
    smc  #0
    b    .

/* Prints bit 24 of the word at sp+16 of the caller */
dc_bit:
    ldr  x9, [sp, #16]
    ubfx x9, x9, #24, #1
    add  w9, w9, #'0'
    movz x2, #0x0900, lsl #16
    strb w9, [x2]
    mov  w9, #'\n'
    strb w9, [x2]
    ret
dc_puts:
    movz x2, #0x0900, lsl #16
3:  ldrb w1, [x0], #1
    cbz  w1, 4f
    strb w1, [x2]
    b    3b
4:  ret

msg_start: .asciz "DITCHECK: guest starts with DIT="
msg_sync:  .asciz "DITCHECK: sync entry DIT="
msg_irq:   .asciz "DITCHECK: irq entry DIT="
msg_ok:    .asciz "DITCHECK: guest DIT kept\n"
msg_bad:   .asciz "DITCHECK: guest DIT lost\n"
msg_nodit: .asciz "DITCHECK: CPU has no DIT\n"
.balign 8
.ltorg
.section .bss
.balign 4096
dc_s2:  .skip 4096
dc_ret: .skip 128
EOF

"$CC" -c --target=aarch64-unknown-none-elf -ffreestanding -nostdinc -mstrict-align \
  -o "$OUT/dit.o" "$OUT/dit.S"
"$LD" -static -nostdlib --gc-sections -T "$OUT/dit.ld" --unresolved-symbols=ignore-all \
  -o "$OUT/dit.elf" "$OUT/dit.o" build/el2/pixel_boot.o

python3 - "$OUT/dit.elf" <<'PY'
import subprocess, sys
try:
    out = subprocess.run(["qemu-system-aarch64", "-M", "virt,virtualization=on,gic-version=3",
                          "-cpu", "max", "-smp", "1", "-m", "128M", "-nographic", "-kernel", sys.argv[1]],
                         stdin=subprocess.DEVNULL, capture_output=True, timeout=30).stdout
except subprocess.TimeoutExpired as e:
    out = e.stdout or b""
got = [l for l in out.decode("utf-8", "replace").splitlines() if l.startswith("DITCHECK: ")]
print("\n".join(got))
want = ["guest starts with DIT=1", "sync entry DIT=1", "sync entry DIT=1", "irq entry DIT=1", "sync entry DIT=1", "guest DIT kept"]
if [l[10:] for l in got] != want:
    print("=== DIT RE-ENTRY TEST FAILED ===")
    sys.exit(1)
print("=== DIT RE-ENTRY TEST PASSED ===")
PY
