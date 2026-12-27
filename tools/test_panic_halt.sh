#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# QEMU fail-stop test: every panic function of the EL1 guest runtimes must reach its halt loop and
# never return, those of the EL2 core must raise the fatal fault that shows the crash screen and
# restarts the phone, and Lean guest code that reads or writes past the end of an array must stop
# instead of going on with a zero. MailVault and Winnow, which are entered again in the same memory
# for the next tap, must also forget that they were started.
#
# Each case runs at EL1 under a tiny EL2 monitor that lets `hvc` return (the worst case for a
# guest: nobody stops it from outside), steps over `brk`, and reports the first trapped `wfe`/`wfi`
# as HALTED, or FAULTED for the fault of `el2_fatal_halt`. Any other exception is a failure, not a halt.
#
# Needs `tools/build_el2.sh`, `tools/build_phase2_guests.sh` and `tools/build_phase3_guests.sh`
# (with LEAN_SILICON) to have run. Compiles the MailVault and Winnow runtimes itself with
# LEAN_SILICON_V435.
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

: "${LEAN_SILICON:?set LEAN_SILICON to the lean-silicon v0.2.2 binary}"
: "${LEAN_SILICON_V435:?set LEAN_SILICON_V435 to the lean-silicon binary built for Lean 4.35.0}"
for f in build/el2/el2_init_rt.o build/el2/el2_native_hal.o build/el2/pixel_boot.o \
         build/phase2/rt/guest_hal.o build/phase2/net_tls/Common_ServiceAbi.o \
         build/phase3/rt/guest_hal.o; do
  [[ -f "$f" ]] || { echo "test_panic_halt.sh: missing $f (run build_el2.sh, build_phase2_guests.sh and build_phase3_guests.sh first)" >&2; exit 2; }
done

echo "1. Compiling the MailVault and Winnow runtimes and the out-of-range probe..."
SILICON_FLAGS=(--arch arm64 --format elf64 --visibility hidden --function-sections --no-main --no-init --quiet)
(cd el1_mailvault
 lake env "$LEAN_SILICON_V435" "${SILICON_FLAGS[@]}" --no-boxed compile-file MailVaultNativeHal.lean "$ROOT_DIR/$OUT/mv_native_hal.o"
 lake env "$LEAN_SILICON_V435" "${SILICON_FLAGS[@]}" compile-file MailVaultInitRt.lean "$ROOT_DIR/$OUT/mv_init_rt.o")
(cd el1_winnow
 lake env "$LEAN_SILICON_V435" "${SILICON_FLAGS[@]}" --no-boxed compile-file WinnowNativeHal.lean "$ROOT_DIR/$OUT/wn_native_hal.o"
 lake env "$LEAN_SILICON_V435" "${SILICON_FLAGS[@]}" --no-boxed compile-file WinnowInitRt.lean "$ROOT_DIR/$OUT/wn_init_rt.o")

# Ordinary guest code: same imports as the service guests, compiled the same way.
cat > "$OUT/OobProbe.lean" <<'EOF'
import Common.ServiceAbi

private def eight (x : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 8
  for _ in [:8] do b := b.push x.toUInt8
  return b

@[export oob_read_ok]    def oobReadOk    (x : UInt64) : UInt64 := ((eight x).get! (x.toNat - 1)).toUInt64
@[export oob_write_ok]   def oobWriteOk   (x : UInt64) : UInt64 := ((eight 0).set! (x.toNat - 1) x.toUInt8).get! 7 |>.toUInt64
@[export oob_read]       def oobRead      (x : UInt64) : UInt64 := ((eight x).get! x.toNat).toUInt64
@[export oob_read_be]    def oobReadBe    (x : UInt64) : UInt64 := (SiloPlatform.read32Be (eight x) (x.toNat - 2)).toUInt64
@[export oob_read_le]    def oobReadLe    (x : UInt64) : UInt64 := SiloPlatform.read64Le (eight x) (x.toNat - 7)
@[export oob_write]      def oobWrite     (x : UInt64) : UInt64 := ((eight x).set! x.toNat 1).size.toUInt64
@[export oob_bracket_ok] def oobBracketOk (x : UInt64) : UInt64 := ((eight x)[x.toNat - 1]!).toUInt64
@[export oob_bracket]    def oobBracket   (x : UInt64) : UInt64 := ((eight x)[x.toNat]!).toUInt64
@[export oob_usize]      def oobUSize     (x : UInt64) : UInt64 := ((eight x)[x.toUSize]!).toUInt64
@[export oob_array_read] def oobArrayRead (x : UInt64) : UInt64 := (#[x, x][x.toNat]!)
@[export oob_array_write] def oobArrayWrite (x : UInt64) : UInt64 := (#[x, x].set! x.toNat 1).size.toUInt64
EOF
(cd SiloGuests && lake env "$LEAN_SILICON" "${SILICON_FLAGS[@]}" --no-boxed \
  compile-file "$ROOT_DIR/$OUT/OobProbe.lean" "$ROOT_DIR/$OUT/oob_probe.o")

cat > "$OUT/fc.ld" <<'EOF'
ENTRY(fc_start)
SECTIONS {
  . = 0x40080000;
  .text : { *(.text.fc) *(.text*) }
  .rodata : { *(.rodata*) }
  .got : { *(.got*) }
  .data : { *(.data*) }
  .bss : { *(.bss*) *(COMMON) }
  . = ALIGN(4096);
  _el1_bss_end = .;
  . += 0x40000;
  fc_stack_top = .;
  . += 0x4000;
  fc_mon_stack_top = .;
}
EOF

cat > "$OUT/fc_monitor.S" <<'EOF'
.section .text.fc, "ax"
.global fc_start
fc_start:
    adrp x0, fc_mon_stack_top
    mov  sp, x0
    adrp x0, fc_vectors
    add  x0, x0, :lo12:fc_vectors
    msr  vbar_el2, x0
    msr  vbar_el1, x0
    msr  cptr_el2, xzr
    mov  x0, #(3 << 20)
    msr  cpacr_el1, x0
    mov  x0, #0x100                 /* MDCR_EL2.TDE: brk goes to the monitor */
    msr  mdcr_el2, x0
    movz x0, #0x8000, lsl #16       /* HCR_EL2.RW */
    orr  x0, x0, #(3 << 13)         /* TWI | TWE */
    msr  hcr_el2, x0
    /* Identity map as the guests see it: 0..1 GiB device, 1..2 GiB normal memory */
    adrp x0, fc_l1
    movz x1, #0x0401                /* block | AF | Attr0 */
    str  x1, [x0]
    movz x1, #0x4000, lsl #16
    movk x1, #0x0705                /* block | AF | inner shareable | Attr1 */
    str  x1, [x0, #8]
    msr  ttbr0_el1, x0
    movz x0, #0xff00                /* Attr0 device, Attr1 write-back */
    msr  mair_el1, x0
    ldr  x0, =0x200803519           /* 39-bit VA, 4 KiB granule, no TTBR1 walks */
    msr  tcr_el1, x0
    dsb  sy
    ldr  x0, =0x30d01805            /* MMU and caches on */
    msr  sctlr_el1, x0
    adrp x0, fc_stack_top
    msr  sp_el1, x0
    adr  x0, fc_guest
    msr  elr_el2, x0
    mov  x0, #0x3c5
    msr  spsr_el2, x0
    isb
    eret

fc_guest:
    adr  x0, fc_msg_call
    bl   fc_puts
    /* As after a first start: the next entry would go on in the same memory */
    ldr  x0, =g_mv_init_magic
    bl   fc_mark
    ldr  x0, =g_winnow_init_magic
    bl   fc_mark
    ldr  x0, =fc_arg
    adr  x1, fc_string
    bl   FC_SYM
    adr  x0, fc_msg_ret
    bl   fc_puts
1:  wfi
    b    1b

fc_mark:
    cbz  x0, 2f
    mov  x1, #1
    str  x1, [x0]
2:  ret

.weak g_mv_init_magic
.weak g_winnow_init_magic
.weak el2_fatal_halt
.global el1_call_hvc
.global guest_hvc4
el1_call_hvc:
guest_hvc4:
    hvc  #0
    ret

fc_puts:
    movz x2, #0x0900, lsl #16
2:  ldrb w1, [x0], #1
    cbz  w1, 3f
    strb w1, [x2]
    b    2b
3:  ret

.balign 2048
fc_vectors:
.rept 4
    b    fc_stray
    .balign 128
.endr
    b    fc_el1_fault
    .balign 128
.rept 3
    b    fc_stray
    .balign 128
.endr
    b    fc_lower
    .balign 128
.rept 7
    b    fc_stray
    .balign 128
.endr

fc_lower:                           /* synchronous exception from EL1 */
    stp  x0, x1, [sp, #-32]!
    stp  x2, x30, [sp, #16]
    mrs  x0, esr_el2
    lsr  x0, x0, #26
    cmp  x0, #0x01                  /* wfi / wfe */
    b.eq fc_halted
    cmp  x0, #0x3c                  /* brk */
    b.eq 4f
    cmp  x0, #0x16                  /* hvc */
    b.ne fc_stray
    ldr  x0, [sp]
    cmp  x0, #10                    /* guest log line: text in x1, length in x2 */
    b.ne 5f
    adr  x0, fc_msg_log
    bl   fc_puts
    ldp  x1, x2, [sp, #8]
    movz x0, #0x0900, lsl #16
6:  cbz  x2, 7f
    ldrb w30, [x1], #1
    strb w30, [x0]
    sub  x2, x2, #1
    b    6b
7:  mov  w30, #'\n'
    strb w30, [x0]
5:  ldp  x2, x30, [sp, #16]
    ldp  x0, x1, [sp], #32
    mov  x0, xzr                    /* hvc returns 0, even for "exit" */
    eret
4:  mrs  x0, elr_el2
    add  x0, x0, #4
    msr  elr_el2, x0
    ldp  x2, x30, [sp, #16]
    ldp  x0, x1, [sp], #32
    eret

fc_el1_fault:
    mrs  x0, esr_el1
    lsr  x0, x0, #26
    cbnz x0, fc_stray               /* not an undefined instruction */
    mrs  x0, elr_el1
    ldr  x1, =el2_fatal_halt
    cbz  x1, fc_stray
    cmp  x0, x1
    b.ne fc_stray
    adr  x0, fc_msg_fault
    b    10f
fc_halted:
    ldr  x0, =g_mv_init_magic
    cbz  x0, 11f
    ldr  x0, [x0]
    cbnz x0, 12f
11: ldr  x0, =g_winnow_init_magic
    cbz  x0, 13f
    ldr  x0, [x0]
    cbz  x0, 13f
12: adr  x0, fc_msg_kept
    b    10f
13: adr  x0, fc_msg_halt
10:
    bl   fc_puts
8:  wfe
    b    8b
fc_stray:
    adr  x0, fc_msg_stray
    bl   fc_puts
9:  wfe
    b    9b

fc_msg_call:  .asciz "FAULTCHECK: calling\n"
fc_msg_ret:   .asciz "FAULTCHECK: RETURNED\n"
fc_msg_halt:  .asciz "FAULTCHECK: HALTED\n"
fc_msg_fault: .asciz "FAULTCHECK: FAULTED\n"
fc_msg_kept:  .asciz "FAULTCHECK: HALTED_BUT_READY_FOR_THE_NEXT_TAP\n"
fc_msg_stray: .asciz "FAULTCHECK: STRAY_EXCEPTION\n"
fc_msg_log:   .asciz "FAULTCHECK: LOG "
.balign 8
/* A default value that looks like text: it must never reach the log. */
.global fc_object
fc_object: .asciz "OBJECT-BYTES"
.balign 8
/* A static Lean `String` object holding the panic message "x". */
fc_string: .word 0
           .hword 0
           .byte 0, 249
           .quad 2, 2, 1
           .asciz "x"
.balign 8
.ltorg
.section .bss
.balign 4096
fc_l1: .skip 4096
EOF

FAILED=0
# run_case <label> <symbol> <arg> <HALTED|FAULTED|RETURNED> <objects...>
run_case() {
  local label="$1" sym="$2" arg="$3" want="$4"
  shift 4
  local elf="$OUT/${label//[^A-Za-z0-9]/_}_${sym}.elf"
  "$CC" -c --target=aarch64-unknown-none-elf -ffreestanding -nostdinc -mstrict-align \
    "-DFC_SYM=$sym" -o "$OUT/fc_monitor.o" -x assembler-with-cpp "$OUT/fc_monitor.S"
  # Symbols a case never calls may stay unresolved; a call to one is a STRAY_EXCEPTION.
  "$LD" -static -nostdlib --gc-sections -T "$OUT/fc.ld" --defsym="fc_arg=$arg" \
    --unresolved-symbols=ignore-all -o "$elf" "$OUT/fc_monitor.o" "$@"
  python3 - "$elf" "$label" "$sym" "$want" <<'PY' || FAILED=1
import select, subprocess, sys, time
elf, label, sym, want = sys.argv[1:5]
p = subprocess.Popen(["qemu-system-aarch64", "-M", "virt,virtualization=on,gic-version=3",
                      "-cpu", "max", "-smp", "1", "-m", "128M", "-nographic", "-kernel", elf],
                     stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
buf, t0 = b"", time.time()
ends = (b"HALTED\n", b"FAULTED\n", b"_NEXT_TAP\n", b"RETURNED\n", b"STRAY_EXCEPTION\n")
try:
    while time.time() - t0 < 20.0 and not any(e in buf for e in ends):
        if select.select([p.stdout], [], [], 0.1)[0]:
            chunk = p.stdout.read1(1024)
            if not chunk:
                break
            buf += chunk
finally:
    p.kill()
    p.wait()
lines = [l for l in buf.decode("utf-8", "replace").splitlines() if l.startswith("FAULTCHECK: ")]
got = lines[-1][12:] if lines else "NO OUTPUT"
leak = any("OBJECT-BYTES" in l for l in lines)
ok = got == want and lines[0] == "FAULTCHECK: calling" and not leak
print(f"{'PASS' if ok else 'FAIL'}: {label}: {sym} -> {got}" + (" and logged the default value as text" if leak else ""))
sys.exit(0 if ok else 1)
PY
}

EL2_OBJS=(build/el2/el2_init_rt.o build/el2/el2_native_hal.o build/el2/pixel_boot.o)
rt_objs() { printf '%s\n' "$1"/{guest_hal,el2_init_rt,mini_rt,mini_alloc,mini_free,mini_array,mini_string,mini_hash,mini_utf8,SiloPlatform_Types}.o; [[ ! -f "$1/SiloPlatform_StopOnBadIndex.o" ]] || printf '%s\n' "$1/SiloPlatform_StopOnBadIndex.o"; }
P2_OBJS=($(rt_objs build/phase2/rt))
P3_OBJS=($(rt_objs build/phase3/rt))
MV_OBJS=("$OUT/mv_native_hal.o" "$OUT/mv_init_rt.o")
WN_OBJS=("$OUT/wn_native_hal.o" "$OUT/wn_init_rt.o")
ARRAY_PANICS=(lean_byte_array_get_panic lean_byte_array_set_panic lean_array_get_borrowed_panic)

echo "2. Panic functions must stop..."
for sym in lean_panic_fn "${ARRAY_PANICS[@]}"; do
  run_case "EL2 core" "$sym" fc_object FAULTED "${EL2_OBJS[@]}"
  run_case "Net and voice guests" "$sym" fc_object HALTED "${P2_OBJS[@]}"
  run_case "Wi-Fi, modem and camera guests" "$sym" fc_object HALTED "${P3_OBJS[@]}"
done
for sym in lean_panic_fn l_outOfBounds___redArg "${ARRAY_PANICS[@]}"; do
  run_case "MailVault" "$sym" fc_object HALTED "${MV_OBJS[@]}"
  run_case "Winnow" "$sym" fc_object HALTED "${WN_OBJS[@]}"
done

echo "3. Guest code that goes past the end of an array must halt..."
PROBE_OBJS=("$OUT/oob_probe.o" build/phase2/net_tls/Common_ServiceAbi.o "${P2_OBJS[@]}")
run_case "Guest code, in range" oob_read_ok 8 RETURNED "${PROBE_OBJS[@]}"
run_case "Guest code, in range" oob_write_ok 8 RETURNED "${PROBE_OBJS[@]}"
run_case "Guest code, in range" oob_bracket_ok 8 RETURNED "${PROBE_OBJS[@]}"
for sym in oob_read oob_read_be oob_read_le oob_bracket oob_usize oob_write oob_array_read oob_array_write; do
  run_case "Guest code, past the end" "$sym" 8 HALTED "${PROBE_OBJS[@]}"
done

if [[ "$FAILED" != 0 ]]; then
  echo "=== PANIC HALT TEST FAILED ===" >&2
  exit 1
fi
echo "=== ALL PANIC HALT CHECKS PASSED ==="
