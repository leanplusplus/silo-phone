#!/usr/bin/env bash
# Builds & runs the x86_64 4-Core SMP + Ring-3 CR3/PCID Crossbar Test Suite on QEMU q35 + OVMF
# Emits (without overwriting build/netgate6100/):
#   build/x86_ring3_test/EFI/BOOT/BOOTX64.EFI
#   build/x86_ring3_test/silo-x86-ring3-test-usb.img
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

if [ -z "${STACK_TC:-}" ]; then
  if [ -d "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.5" ]; then
    STACK_TC="$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.5"
  elif [ -d "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3" ]; then
    STACK_TC="$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3"
  else
    STACK_TC="$HOME/.elan/toolchains/lean4-stack-v4"
  fi
fi
CC="$STACK_TC/bin/clang"
LD_PE="$STACK_TC/bin/ld64.lld"
LN_DIR="${LN_DIR:-$HOME/code/leannative-journey-v2}"
LN_UK_DIR="${LN_UK_DIR:-$LN_DIR/framework/native/unikernel}"
OVMF="${OVMF:-/opt/homebrew/Cellar/qemu/11.1.3/share/qemu/edk2-x86_64-code.fd}"

OUT_DIR="build/x86_ring3_test"
OBJ_DIR="$OUT_DIR/obj"
G_DIR="$OUT_DIR/guests"
OUT_EFI="$OUT_DIR/EFI/BOOT/BOOTX64.EFI"
OUT_IMG="$OUT_DIR/silo-x86-ring3-test-usb.img"
LOG="$OUT_DIR/qemu_serial.log"
LD_ELF="$OUT_DIR/ld.lld"

mkdir -p "$OBJ_DIR" "$G_DIR" "$(dirname "$OUT_EFI")"
ln -sf "$LD_PE" "$LD_ELF"

LAKE_TOOLCHAIN="${LAKE_TOOLCHAIN:-leanplusplus/lean4:v4.38.0-lnpp.5}"
echo "1. Building SiloNet, SiloApps.DnsApp, SiloX86.Ring3Guests, and SiloX86.Sandbox via Lake..."
elan run "$LAKE_TOOLCHAIN" lake build SiloNet SiloApps.DnsApp SiloX86.Ring3Guests SiloX86.Sandbox

# ----------------------------------------------------------------------------
# 2. Assemble real-mode SIPI trampoline -> flat binary C header
# ----------------------------------------------------------------------------
echo "2. Assembling x86_uefi/smp_trampoline.S -> flat binary header..."
"$CC" --target=x86_64-unknown-elf -ffreestanding -nostdinc -c x86_uefi/smp_trampoline.S -o "$OBJ_DIR/smp_trampoline.o"
"$LD_ELF" -nostdlib --image-base=0 --oformat binary -Ttext 0x0 -e _tramp_start "$OBJ_DIR/smp_trampoline.o" -o "$OBJ_DIR/smp_trampoline.bin"
python3 - "$OBJ_DIR/smp_trampoline.bin" "$OBJ_DIR/smp_trampoline_blob.h" <<'PY'
import sys
data = open(sys.argv[1], "rb").read()
assert len(data) < 0xEF0, f"Trampoline too large: {len(data)} B"
with open(sys.argv[2], "w") as f:
    f.write(f"static const unsigned char g_smp_trampoline_bin[{len(data)}] = {{\n")
    for i in range(0, len(data), 16):
        f.write("  " + ",".join(f"0x{b:02x}" for b in data[i:i+16]) + ",\n")
    f.write("};\n")
print(f"   Trampoline binary: {len(data)} B")
PY

# ----------------------------------------------------------------------------
# 3. Build & audit standalone SysV-ELF PIE Ring-3 Guests (App 1 DNS, App 2 Mon)
# ----------------------------------------------------------------------------
GUEST_CFLAGS=(
  --target=x86_64-unknown-elf
  -ffreestanding -nostdinc
  -isystem "$STACK_TC/include/clang"
  -fpie -fvisibility=hidden
  -mno-red-zone -mno-sse -mno-mmx -mno-sse2
  -fno-stack-protector
  -ffp-contract=off -std=c99
  -ffunction-sections -fdata-sections
  -fno-vectorize -fno-slp-vectorize
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR"
)

echo "3. Compiling shared Ring-3 guest shim + runtime + Lean IR..."
"$CC" "${GUEST_CFLAGS[@]}" -O2 -Wall -Wextra -Werror -c x86_uefi/ring3_guest_shim.c -o "$G_DIR/ring3_guest_shim.o"
"$CC" "${GUEST_CFLAGS[@]}" -Oz -Wall -Wextra -Werror \
  -Dlean_string_to_utf8=ln_uk_lean_string_to_utf8_borrowed \
  -c "$LN_UK_DIR/ln_unikernel_rt.c" -o "$G_DIR/ln_unikernel_rt.o"
"$CC" "${GUEST_CFLAGS[@]}" -O2 -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w \
  -c .lake/build/ir/SiloNet/Packet.c -o "$G_DIR/SiloNet_Packet.o"
"$CC" "${GUEST_CFLAGS[@]}" -O2 -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w \
  -c .lake/build/ir/SiloNet/Crossbar.c -o "$G_DIR/SiloNet_Crossbar.o"
"$CC" "${GUEST_CFLAGS[@]}" -O2 -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w \
  -c .lake/build/ir/SiloApps/DnsApp.c -o "$G_DIR/SiloApps_DnsApp.o"
"$CC" "${GUEST_CFLAGS[@]}" -O2 -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w \
  -c .lake/build/ir/SiloX86/Ring3Guests.c -o "$G_DIR/SiloX86_Ring3Guests.o"

audit_r3_guest() {
  local elf_p="$1"
  local bin_p="$2"
  local label="$3"
  python3 - "$elf_p" "$bin_p" "$label" <<'PY'
import os, struct, sys

elf_p, bin_p, label = sys.argv[1:4]
data = open(elf_p, "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, _ = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]

syms = {}
undefs = []
for s in secs:
    if s[1] == 2: # SHT_SYMTAB
        strtab = secs[s[6]]
        sb = data[strtab[4]:strtab[4] + strtab[5]]
        for o in range(s[4], s[4] + s[5], s[9]):
            sn, _, _, shndx, sval, _ = struct.unpack_from("<IBBHQQ", data, o)
            end = sb.find(b"\x00", sn)
            nm = sb[sn:end].decode("utf-8", "replace") if end >= 0 else ""
            if shndx == 0 and sn != 0:
                undefs.append(nm)
            elif nm:
                syms[nm] = sval

for rs in ["_r3_rx_start", "_r3_rx_end", "_r3_ro_start", "_r3_ro_end", "_r3_rw_start", "_r3_rw_end", "_r3_bss_start", "_r3_bss_end"]:
    if rs not in syms:
        sys.exit(f"Missing linker symbol {rs} in {elf_p}")

rx_s, rx_e = syms["_r3_rx_start"], syms["_r3_rx_end"]
ro_s, ro_e = syms["_r3_ro_start"], syms["_r3_ro_end"]
rw_s, rw_e = syms["_r3_rw_start"], syms["_r3_rw_end"]
bss_s, bss_e = syms["_r3_bss_start"], syms["_r3_bss_end"]
for lbl, v in [("rx_s", rx_s), ("rx_e", rx_e), ("ro_s", ro_s), ("ro_e", ro_e), ("rw_s", rw_s), ("rw_e", rw_e), ("bss_e", bss_e)]:
    if (v & 0xFFF) != 0:
        sys.exit(f"{elf_p}: {lbl}=0x{v:x} not 4 KiB aligned")
if not (rx_s <= rx_e <= ro_s <= ro_e <= rw_s <= bss_s <= bss_e <= rw_e):
    sys.exit(f"{elf_p}: bad section order")
if bss_e >= 0x0E0000:
    sys.exit(f"{elf_p}: bss_end=0x{bss_e:x} encroaches stack")

rela_cnt = non_rel = wx_bad = 0
for s in secs:
    if s[1] == 4: # SHT_RELA
        for o in range(s[4], s[4] + s[5], 24):
            r_off, r_info, _ = struct.unpack_from("<QQq", data, o)
            rela_cnt += 1
            if (r_info & 0xFFFFFFFF) != 8: # R_X86_64_RELATIVE
                non_rel += 1
            if not (rw_s <= r_off < rw_e):
                wx_bad += 1

print(
    f"   Audit {label}: UNDEF={len(undefs)} rela={rela_cnt} non_R_X86_64_REL={non_rel} "
    f"wx_bad_reloc={wx_bad} RX=[0x{rx_s:x}..0x{rx_e:x}) RO=[0x{ro_s:x}..0x{ro_e:x}) "
    f"RW=[0x{rw_s:x}..0x{rw_e:x}) elf={os.path.getsize(elf_p):,} B bin={os.path.getsize(bin_p):,} B"
)
if undefs:
    sys.exit(f"Undefined symbols in {elf_p}: {undefs[:20]}")
if non_rel != 0 or wx_bad != 0:
    sys.exit(f"Relocation audit failed in {elf_p}")
PY
}

build_r3_guest() {
  local tag="$1"
  local main_sym="$2"

  cat > "$G_DIR/${tag}_glue.c" <<EOF
#include "lean/lean.h"
extern lean_object * initialize_silo_SiloX86_Ring3Guests(uint8_t builtin);
extern uint64_t      ${main_sym}(void);
LEAN_EXPORT lean_object * r3_lean_init(uint8_t builtin) { return initialize_silo_SiloX86_Ring3Guests(builtin); }
LEAN_EXPORT uint64_t      r3_guest_main(void) { return ${main_sym}(); }
EOF
  "$CC" "${GUEST_CFLAGS[@]}" -O2 -Wall -Wextra -Werror -c "$G_DIR/${tag}_glue.c" -o "$G_DIR/${tag}_glue.o"

  local elf_out="$G_DIR/r3_${tag}_guest.elf"
  local bin_out="$G_DIR/r3_${tag}_guest.bin"
  local objs=(
    "$G_DIR/ring3_guest_shim.o"
    "$G_DIR/ln_unikernel_rt.o"
    "$G_DIR/${tag}_glue.o"
    "$G_DIR/SiloNet_Packet.o"
    "$G_DIR/SiloNet_Crossbar.o"
    "$G_DIR/SiloApps_DnsApp.o"
    "$G_DIR/SiloX86_Ring3Guests.o"
  )
  "$LD_ELF" -pie -nostdlib --no-dynamic-linker --gc-sections --icf=all \
    -T x86_uefi/ring3_guest.ld -o "$elf_out" "${objs[@]}"
  "$LD_ELF" -pie -nostdlib --no-dynamic-linker --gc-sections --icf=all \
    --oformat binary -T x86_uefi/ring3_guest.ld -o "$bin_out" "${objs[@]}"
  audit_r3_guest "$elf_out" "$bin_out" "r3_${tag}"
}

build_r3_guest "dns" "silo_x86_r3_dns_main"
build_r3_guest "mon" "silo_x86_r3_mon_main"

# Embed both audited Ring-3 guests into host C header
python3 - "$G_DIR" "$OBJ_DIR/r3_guest_blobs.h" <<'PY'
import os, struct, sys
gdir, out_h = sys.argv[1:3]

def elf_syms(path):
    elf = open(path, "rb").read()
    e_shoff, = struct.unpack_from("<Q", elf, 40)
    e_shentsize, e_shnum = struct.unpack_from("<HH", elf, 58)
    secs = [struct.unpack_from("<IIQQQQIIQQ", elf, e_shoff + i * e_shentsize) for i in range(e_shnum)]
    out = {}
    for s in secs:
        if s[1] == 2:
            st = secs[s[6]][4]
            for o in range(s[4], s[4] + s[5], s[9]):
                sn, _, _, shndx, sval, _ = struct.unpack_from("<IBBHQQ", elf, o)
                if shndx != 0 and sn != 0:
                    nm = elf[st + sn:elf.index(b"\x00", st + sn)].decode("utf-8", "replace")
                    if nm.startswith("_r3_"):
                        out[nm] = sval
    return out

with open(out_h, "w") as f:
    for tag in ("dns", "mon"):
        elf_p = os.path.join(gdir, f"r3_{tag}_guest.elf")
        bin_p = os.path.join(gdir, f"r3_{tag}_guest.bin")
        syms = elf_syms(elf_p)
        up = tag.upper()
        f.write(f"#define R3_{up}_RX_END 0x{syms['_r3_rx_end']:x}ULL\n")
        f.write(f"#define R3_{up}_RO_END 0x{syms['_r3_ro_end']:x}ULL\n")
        f.write(f"#define R3_{up}_RW_END 0x{syms['_r3_rw_end']:x}ULL\n")
        for kind, p in (("bin", bin_p), ("elf", elf_p)):
            raw = open(p, "rb").read()
            f.write(f"static const unsigned char g_r3_{tag}_{kind}[{len(raw)}] = {{\n")
            for i in range(0, len(raw), 16):
                f.write("  " + ",".join(f"0x{b:02x}" for b in raw[i:i+16]) + ",\n")
            f.write("};\n")
PY

# ----------------------------------------------------------------------------
# 4. Build Host UEFI Test Harness PE32+ EFI_APPLICATION (MS x64 ABI)
# ----------------------------------------------------------------------------
HOST_CFLAGS=(
  --target=x86_64-unknown-windows
  -ffreestanding -nostdinc
  -isystem "$STACK_TC/include/clang"
  -march=goldmont
  -mno-red-zone -mno-sse -mno-mmx -mno-sse2
  -mno-stack-arg-probe -fno-stack-protector
  -ffp-contract=off -std=c99
  -ffunction-sections -fdata-sections
  -fno-vectorize -fno-slp-vectorize
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR" -I "$OBJ_DIR" -I x86_uefi
)

cat > "$OBJ_DIR/x86_r3_test_entry.c" <<'EOF'
#include <stdint.h>
#include "lean/lean.h"
#include "r3_guest_blobs.h"

extern lean_object * initialize_silo_SiloX86_Sandbox(uint8_t builtin);
extern lean_object * silo_x86_sandbox_main(uint64_t boot_info_pa);

lean_object * initialize_silo_SiloX86_Core(uint8_t builtin) {
    return initialize_silo_SiloX86_Sandbox(builtin);
}

lean_object * silo_x86_lean_main(uint64_t boot_info_pa) {
    return silo_x86_sandbox_main(boot_info_pa);
}

LEAN_EXPORT uint64_t x86_blob_dns_bin_ptr(void) { return (uint64_t)(uintptr_t)g_r3_dns_bin; }
LEAN_EXPORT uint64_t x86_blob_dns_bin_len(void) { return (uint64_t)sizeof(g_r3_dns_bin); }
LEAN_EXPORT uint64_t x86_blob_dns_elf_ptr(void) { return (uint64_t)(uintptr_t)g_r3_dns_elf; }
LEAN_EXPORT uint64_t x86_blob_dns_elf_len(void) { return (uint64_t)sizeof(g_r3_dns_elf); }
LEAN_EXPORT uint64_t x86_blob_dns_rx_end(void)  { return R3_DNS_RX_END; }
LEAN_EXPORT uint64_t x86_blob_dns_ro_end(void)  { return R3_DNS_RO_END; }
LEAN_EXPORT uint64_t x86_blob_dns_rw_end(void)  { return R3_DNS_RW_END; }

LEAN_EXPORT uint64_t x86_blob_mon_bin_ptr(void) { return (uint64_t)(uintptr_t)g_r3_mon_bin; }
LEAN_EXPORT uint64_t x86_blob_mon_bin_len(void) { return (uint64_t)sizeof(g_r3_mon_bin); }
LEAN_EXPORT uint64_t x86_blob_mon_elf_ptr(void) { return (uint64_t)(uintptr_t)g_r3_mon_elf; }
LEAN_EXPORT uint64_t x86_blob_mon_elf_len(void) { return (uint64_t)sizeof(g_r3_mon_elf); }
LEAN_EXPORT uint64_t x86_blob_mon_rx_end(void)  { return R3_MON_RX_END; }
LEAN_EXPORT uint64_t x86_blob_mon_ro_end(void)  { return R3_MON_RO_END; }
LEAN_EXPORT uint64_t x86_blob_mon_rw_end(void)  { return R3_MON_RW_END; }

/* Freestanding String.splitOnAux used by SiloNet.Crossbar.encodeDnsName. */
LEAN_EXPORT lean_object * l_String_splitOnAux(
    b_lean_obj_arg s, b_lean_obj_arg sep,
    b_lean_obj_arg b_obj, b_lean_obj_arg i_obj, b_lean_obj_arg j_obj,
    lean_obj_arg r) {
    (void)b_obj; (void)i_obj; (void)j_obj;
    if (!lean_is_scalar(r)) lean_dec(r);
    const char * str = lean_string_cstr(s);
    size_t slen = lean_string_size(s);
    if (slen > 0u) slen--;
    const char * p = lean_string_cstr(sep);
    size_t plen = lean_string_size(sep);
    if (plen > 0u) plen--;
    if (plen == 0u) {
        lean_object * cell = lean_alloc_ctor(1, 2, 0);
        lean_inc(s);
        lean_ctor_set(cell, 0, s);
        lean_ctor_set(cell, 1, lean_box(0));
        return cell;
    }
    size_t starts[64], lens[64], count = 0u;
    size_t cur = 0u, pos = 0u;
    while (pos + plen <= slen && count < 63u) {
        size_t k = 0u;
        while (k < plen && str[pos + k] == p[k]) k++;
        if (k == plen) {
            starts[count] = cur;
            lens[count] = pos - cur;
            count++;
            pos += plen;
            cur = pos;
        } else {
            pos++;
        }
    }
    if (count < 64u) {
        starts[count] = cur;
        lens[count] = slen - cur;
        count++;
    }
    lean_object * acc = lean_box(0);
    for (size_t idx = count; idx > 0u; idx--) {
        lean_object * part = lean_mk_string_from_bytes(str + starts[idx - 1u], lens[idx - 1u]);
        lean_object * cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, part);
        lean_ctor_set(cell, 1, acc);
        acc = cell;
    }
    return acc;
}

/* Unused SiloNet.Crossbar Repr/BEq/DecidableEq instance symbols retained by COFF link */
LEAN_EXPORT lean_object * l_List_repr___redArg(lean_object * inst, lean_object * xs) {
    (void)inst;
    if (!lean_is_scalar(xs)) lean_dec(xs);
    return lean_mk_string_from_bytes("[]", 2u);
}
LEAN_EXPORT uint8_t l_List_beq___redArg(lean_object * inst, lean_object * a, lean_object * b) {
    (void)inst;
    uint8_t eq = (a == b) ? 1u : 0u;
    if (!lean_is_scalar(a)) lean_dec(a);
    if (!lean_is_scalar(b)) lean_dec(b);
    return eq;
}
LEAN_EXPORT lean_object * l_instDecidableEqUInt16___boxed(lean_object * a, lean_object * b) {
    uint16_t va = lean_unbox(a);
    uint16_t vb = lean_unbox(b);
    return lean_box((va == vb) ? 1u : 0u);
}
LEAN_EXPORT uint8_t l_Option_instDecidableEq___redArg(lean_object * inst, lean_object * a, lean_object * b) {
    (void)inst;
    uint8_t eq = (a == b) ? 1u : 0u;
    if (!lean_is_scalar(a)) lean_dec(a);
    if (!lean_is_scalar(b)) lean_dec(b);
    return eq;
}
EOF

echo "4. Compiling Host UEFI + SMP Ring-3 runtime + Lean IR..."
"$CC" "${HOST_CFLAGS[@]}" -O2 -Wall -Wextra -Werror -c x86_uefi/uefi_boot.c -o "$OBJ_DIR/uefi_boot.o"
"$CC" "${HOST_CFLAGS[@]}" -O2 -Wall -Wextra -Werror -c x86_uefi/smp_ring3.c -o "$OBJ_DIR/smp_ring3.o"
"$CC" "${HOST_CFLAGS[@]}" -O2 -Wall -Wextra -Werror -c "$OBJ_DIR/x86_r3_test_entry.c" -o "$OBJ_DIR/x86_r3_test_entry.o"
"$CC" "${HOST_CFLAGS[@]}" -Oz -Wall -Wextra -Werror \
  -Dlean_string_to_utf8=ln_uk_lean_string_to_utf8_borrowed \
  -c "$LN_UK_DIR/ln_unikernel_rt.c" -o "$OBJ_DIR/ln_unikernel_rt.o"
"$CC" "${HOST_CFLAGS[@]}" -Oz -Wall -Wextra -Werror -I el2 \
  -c x86_uefi/lean_rt_compat.c -o "$OBJ_DIR/lean_rt_compat.o"

HOST_MODS=(
  ".lake/build/ir/SiloNet/Packet.c"
  ".lake/build/ir/SiloNet/Crossbar.c"
  ".lake/build/ir/SiloX86/Hal.c"
  ".lake/build/ir/SiloX86/Sandbox.c"
)
OBJS=(
  "$OBJ_DIR/uefi_boot.o"
  "$OBJ_DIR/smp_ring3.o"
  "$OBJ_DIR/x86_r3_test_entry.o"
  "$OBJ_DIR/ln_unikernel_rt.o"
  "$OBJ_DIR/lean_rt_compat.o"
)
for cfile in "${HOST_MODS[@]}"; do
  base="$(echo "$cfile" | sed 's|.lake/build/ir/||; s|/|_|g; s|\.c$||')"
  "$CC" "${HOST_CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h -O2 -DNDEBUG -w \
    -c "$cfile" -o "$OBJ_DIR/${base}.o"
  OBJS+=("$OBJ_DIR/${base}.o")
done

echo "5. Linking PE32+ EFI_APPLICATION + packing test USB image..."
"$LD_PE" -flavor link \
  /subsystem:efi_application \
  /entry:efi_main \
  /nodefaultlib \
  /opt:ref \
  /opt:icf \
  /out:"$OUT_EFI" \
  "${OBJS[@]}"

python3 tools/mk_uefi_usb.py "$OUT_EFI" "$OUT_IMG"
ls -lh "$OUT_EFI" "$OUT_IMG"

echo "6. Running QEMU q35 + OVMF 4-core SMP + Ring-3 CR3/PCID suite..."
rm -f "$LOG"
qemu-system-x86_64 \
  -machine q35 -cpu max -smp 4 -m 512M -nographic \
  -serial file:"$LOG" -monitor none \
  -drive if=pflash,format=raw,readonly=on,file="$OVMF" \
  -drive format=raw,file="$OUT_IMG" &
QEMU_PID=$!

cleanup() {
  if kill -0 "$QEMU_PID" 2>/dev/null; then
    kill "$QEMU_PID" 2>/dev/null || true
    wait "$QEMU_PID" 2>/dev/null || true
  fi
}
trap cleanup EXIT

DONE=0
for _ in $(seq 1 90); do
  if ! kill -0 "$QEMU_PID" 2>/dev/null; then
    DONE=1
    break
  fi
  if [ -f "$LOG" ] && grep -q "STATUS: ALL X86 RING-3 SMP THESIS PROOFS" "$LOG"; then
    DONE=1
    break
  fi
  sleep 0.5
done

echo "=== QEMU X86 RING-3 SMP SERIAL LOG ==="
cat "$LOG"
if [ "$DONE" != "1" ]; then
  echo "FAIL: QEMU timed out before completion" >&2
  exit 1
fi
for marker in \
  "X86-R3 Test 1 (4-Core SMP + CR3 4K W^X + Disjoint Rings) : PASS" \
  "X86-R3 Test 2 (Core 0 Host NAT44 + Ring-3 DNS & Telemetry Benchmark) : PASS" \
  "X86-R3 Test 3 (Ring-3 DNS #PF Fault + Core 0 Fail-Open + Hot Restart) : PASS" \
  "STATUS: ALL X86 RING-3 SMP THESIS PROOFS PASSED!"; do
  if ! grep -Fq "$marker" "$LOG"; then
    echo "FAIL: missing marker: $marker" >&2
    exit 1
  fi
done
echo "=== X86 RING-3 SMP SUITE PASSED ==="
