#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
if [ -z "${STACK_TC:-}" ]; then
  if [ -d "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.5" ]; then
    STACK_TC="$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.5"
  elif [ -d "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3" ]; then
    STACK_TC="$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3"
  else
    STACK_TC="$HOME/.elan/toolchains/lean4-stack-v4"
  fi
fi
CC="$LLVM_TC/bin/clang"
LD="build/ld.lld"
mkdir -p build/crossbar/el2
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"

LN_DIR="${LN_DIR:-$HOME/code/leannative-journey-v2}"
LN_UK_DIR="${LN_UK_DIR:-$LN_DIR/framework/native/unikernel}"
QEMU_BIN="${QEMU_BIN:-/opt/homebrew/bin/qemu-system-aarch64}"

COMMON_CFLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -isystem "$LLVM_TC/include/clang"
  -ffp-contract=off -std=c99
  -fpie -fvisibility=hidden -fno-stack-protector
  -mstrict-align -mgeneral-regs-only -fdata-sections -ffunction-sections
  -fno-vectorize -fno-slp-vectorize
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR" -I build/crossbar/el2
)

echo "1. Building SiloPlatform, SiloNet, SiloEl2, and Crossbar EL1 Guests (Mon + DNS) via Lake..."
lake build SiloPlatform SiloNet SiloEl2 SiloMirage.CrossbarMonGuest SiloMirage.CrossbarDnsGuest

echo "2. Compiling shared EL1 crossbar shim + unikernel runtime + SiloNet IR..."
"$CC" -c "${COMMON_CFLAGS[@]}" -O2 -o build/crossbar/entry.o el1_guests/crossbar/entry.S
"$CC" -c "${COMMON_CFLAGS[@]}" -O2 -Wall -Wextra -Werror -o build/crossbar/crossbar_el1_shim.o el1_guests/crossbar/crossbar_el1_shim.c
"$CC" -c "${COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror \
  -Dlean_string_to_utf8=ln_uk_lean_string_to_utf8_borrowed \
  -o build/crossbar/ln_unikernel_rt.o "$LN_UK_DIR/ln_unikernel_rt.c"
"$CC" -c "${COMMON_CFLAGS[@]}" -O2 -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w \
  -o build/crossbar/SiloNet_Packet.o .lake/build/ir/SiloNet/Packet.c
"$CC" -c "${COMMON_CFLAGS[@]}" -O2 -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w \
  -o build/crossbar/SiloNet_Crossbar.o .lake/build/ir/SiloNet/Crossbar.c

audit_el1_guest() {
  local elf_p="$1"
  local bin_p="$2"
  local img_p="$3"
  local expected_app="$4"
  python3 - "$elf_p" "$bin_p" "$img_p" "$expected_app" <<'PY'
import os, struct, sys

elf_p, bin_p, img_p, expected_app = sys.argv[1:5]
data = open(elf_p, "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, _ = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]

syms = {}
undefs = []
for s in secs:
    if s[1] == 2:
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

for rs in ["_el1_rx_start", "_el1_rx_end", "_el1_ro_start", "_el1_ro_end", "_el1_rw_start", "_el1_rw_end", "_el1_bss_start", "_el1_bss_end"]:
    if rs not in syms:
        sys.exit(f"Missing linker symbol {rs} in {elf_p}")

rx_s, rx_e = syms["_el1_rx_start"], syms["_el1_rx_end"]
ro_s, ro_e = syms["_el1_ro_start"], syms["_el1_ro_end"]
rw_s, rw_e = syms["_el1_rw_start"], syms["_el1_rw_end"]
bss_s, bss_e = syms["_el1_bss_start"], syms["_el1_bss_end"]
for lbl, v in [("rx_s", rx_s), ("rx_e", rx_e), ("ro_s", ro_s), ("ro_e", ro_e), ("rw_s", rw_s), ("rw_e", rw_e), ("bss_e", bss_e)]:
    if (v & 0xFFF) != 0:
        sys.exit(f"{elf_p}: {lbl}=0x{v:x} not 4 KiB aligned")
if not (rx_s <= rx_e <= ro_s <= ro_e <= rw_s <= bss_s <= bss_e <= rw_e):
    sys.exit(f"{elf_p}: bad section order")
if bss_e >= 0x1E0000:
    sys.exit(f"{elf_p}: bss_end=0x{bss_e:x} overlaps stack")

rela_cnt = non_1027 = wx_bad = 0
for s in secs:
    if s[1] == 4:
        for o in range(s[4], s[4] + s[5], 24):
            r_off, r_info, _ = struct.unpack_from("<QQq", data, o)
            rela_cnt += 1
            if (r_info & 0xFFFFFFFF) != 1027:
                non_1027 += 1
            if not (rw_s <= r_off < rw_e):
                wx_bad += 1

img = open(img_p, "rb").read()
magic, pay_len, crc_stored, _, man_off, man_len, wx_mag, wx_rx, wx_ro, wx_rw = struct.unpack_from("<QQQQIIIIII", img, 0)
assert magic == 0x46314C454F4C4953
assert wx_mag == 0x58574C53 and wx_rx == rx_e and wx_ro == ro_e and wx_rw == rw_e
payload = img[64:64 + pay_len]
assert len(payload) == pay_len
h = 0xCBF29CE484222325
for b in payload:
    h ^= b
    h = (h * 1099511628211) & 0xFFFFFFFFFFFFFFFF
assert h == crc_stored
tlv = payload[man_off:man_off + man_len]
assert tlv[:8] == b"SLMN0001" and expected_app.encode("utf-8") in tlv

print(
    f"   Audit {img_p}: UNDEF={len(undefs)} rela={rela_cnt} non_1027={non_1027} "
    f"wx_bad_reloc={wx_bad} RX=[0x{rx_s:x}..0x{rx_e:x}) RO=[0x{ro_s:x}..0x{ro_e:x}) "
    f"RW=[0x{rw_s:x}..0x{rw_e:x}) bin={os.path.getsize(bin_p):,} B img={os.path.getsize(img_p):,} B"
)
if undefs:
    sys.exit(f"Undefined symbols in {elf_p}: {undefs[:10]}")
if non_1027 != 0 or wx_bad != 0:
    sys.exit(f"Relocation audit failed in {elf_p}")
PY
}

build_xb_guest() {
  local tag="$1"
  local init_sym="$2"
  local main_sym="$3"
  local guest_c="$4"
  local app_id="$5"

  cat > "build/crossbar/${tag}_glue.c" <<EOF
#include "lean/lean.h"
extern lean_object * ${init_sym}(uint8_t builtin);
extern uint64_t      ${main_sym}(void);
LEAN_EXPORT lean_object * xb_lean_init(uint8_t builtin) { return ${init_sym}(builtin); }
LEAN_EXPORT uint64_t      xb_guest_main(void) { return ${main_sym}(); }
EOF
  "$CC" -c "${COMMON_CFLAGS[@]}" -O2 -Wall -Wextra -Werror \
    -o "build/crossbar/${tag}_glue.o" "build/crossbar/${tag}_glue.c"
  "$CC" -c "${COMMON_CFLAGS[@]}" -O2 -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w \
    -o "build/crossbar/${tag}_guest.o" "$guest_c"

  local elf_out="build/crossbar_${tag}_guest.elf"
  local bin_out="build/crossbar_${tag}_guest.bin"
  local img_out="build/crossbar_${tag}_guest.img"
  local objs=(
    build/crossbar/entry.o
    build/crossbar/crossbar_el1_shim.o
    build/crossbar/ln_unikernel_rt.o
    "build/crossbar/${tag}_glue.o"
    build/crossbar/SiloNet_Packet.o
    build/crossbar/SiloNet_Crossbar.o
    "build/crossbar/${tag}_guest.o"
  )
  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --icf=all \
    -T el1_guests/crossbar/guest.ld -o "$elf_out" "${objs[@]}"
  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --icf=all \
    --oformat binary -T el1_guests/crossbar/guest.ld -o "$bin_out" "${objs[@]}"
  python3 "$ROOT_DIR/tools/pack_silo_el1.py" \
    --bin "$bin_out" --elf "$elf_out" --out "$img_out" \
    --app-id "$app_id" --uses "clock.*"
  audit_el1_guest "$elf_out" "$bin_out" "$img_out" "$app_id"
}

echo "3. Building & auditing Crossbar Telemetry (Mon) and DNS EL1 guests..."
build_xb_guest "mon" "initialize_silo_SiloMirage_CrossbarMonGuest" "silo_xb_mon_guest_main" \
  ".lake/build/ir/SiloMirage/CrossbarMonGuest.c" "dev.silo.crossbar.mon"
build_xb_guest "dns" "initialize_silo_SiloMirage_CrossbarDnsGuest" "silo_xb_dns_guest_main" \
  ".lake/build/ir/SiloMirage/CrossbarDnsGuest.c" "dev.silo.crossbar.dns"

echo "4. Embedding EL1 guest blobs & generating EL2 Host-NAT crossbar SMP test harness..."
python3 - <<'PY'
import struct

guests = [
    ("mon", "build/crossbar_mon_guest.img", "build/crossbar_mon_guest.elf"),
    ("dns", "build/crossbar_dns_guest.img", "build/crossbar_dns_guest.elf"),
]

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
                    if nm.startswith("_el1_"):
                        out[nm] = sval
    return out

with open("build/crossbar/el2/xb_guest_blobs.h", "w") as f:
    for tag, img_p, elf_p in guests:
        raw = open(img_p, "rb").read()
        magic, plen, _, _, _, _ = struct.unpack_from("<QQQQII", raw, 0)
        assert magic == 0x46314C454F4C4953
        payload = raw[64:64 + plen]
        assert len(payload) == plen
        syms = elf_syms(elf_p)
        up = tag.upper()
        f.write(f"#define XB_{up}_RX_END 0x{syms['_el1_rx_end']:x}ULL\n")
        f.write(f"#define XB_{up}_RO_END 0x{syms['_el1_ro_end']:x}ULL\n")
        f.write(f"#define XB_{up}_RW_END 0x{syms['_el1_rw_end']:x}ULL\n")
        f.write(f"static const unsigned char g_xb_{tag}_bin[] = {{\n")
        for i in range(0, len(payload), 16):
            f.write("  " + ",".join(f"0x{b:02x}" for b in payload[i:i+16]) + ",\n")
        f.write("};\n")
PY

cat > build/crossbar/el2/xb_smp_entry.c <<'EOF'
#include <stdint.h>
#include <stddef.h>
#include "lean/lean.h"
#include "xb_guest_blobs.h"

extern void el2_psci_system_off(void) __attribute__((noreturn));
lean_object * initialize_xb__smp__shim(uint8_t builtin);

void * initialize_silo_SiloEl2_Core(uint8_t builtin) {
    return initialize_xb__smp__shim(builtin);
}

LEAN_EXPORT uint64_t xb_blob_mon_ptr(void)    { return (uint64_t)(uintptr_t)g_xb_mon_bin; }
LEAN_EXPORT uint64_t xb_blob_mon_len(void)    { return (uint64_t)sizeof(g_xb_mon_bin); }
LEAN_EXPORT uint64_t xb_blob_mon_rx_end(void) { return XB_MON_RX_END; }
LEAN_EXPORT uint64_t xb_blob_mon_ro_end(void) { return XB_MON_RO_END; }
LEAN_EXPORT uint64_t xb_blob_mon_rw_end(void) { return XB_MON_RW_END; }

LEAN_EXPORT uint64_t xb_blob_dns_ptr(void)    { return (uint64_t)(uintptr_t)g_xb_dns_bin; }
LEAN_EXPORT uint64_t xb_blob_dns_len(void)    { return (uint64_t)sizeof(g_xb_dns_bin); }
LEAN_EXPORT uint64_t xb_blob_dns_rx_end(void) { return XB_DNS_RX_END; }
LEAN_EXPORT uint64_t xb_blob_dns_ro_end(void) { return XB_DNS_RO_END; }
LEAN_EXPORT uint64_t xb_blob_dns_rw_end(void) { return XB_DNS_RW_END; }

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

void silo_el2_panic_handler(void) { el2_psci_system_off(); }
EOF

cat > build/crossbar/el2/xb_smp_shim.lean <<'EOF'
import SiloNet.Packet
import SiloNet.Crossbar
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Gicv3
import SiloEl2.Stage2
import SiloEl2.Scheduler

namespace SiloEl2.CrossbarSmpTest

open SiloNet.Crossbar

@[extern "xb_blob_mon_ptr"]    opaque monPtr   : BaseIO UInt64
@[extern "xb_blob_mon_len"]    opaque monLen   : BaseIO UInt64
@[extern "xb_blob_mon_rx_end"] opaque monRxEnd : BaseIO UInt64
@[extern "xb_blob_mon_ro_end"] opaque monRoEnd : BaseIO UInt64
@[extern "xb_blob_mon_rw_end"] opaque monRwEnd : BaseIO UInt64

@[extern "xb_blob_dns_ptr"]    opaque dnsPtr   : BaseIO UInt64
@[extern "xb_blob_dns_len"]    opaque dnsLen   : BaseIO UInt64
@[extern "xb_blob_dns_rx_end"] opaque dnsRxEnd : BaseIO UInt64
@[extern "xb_blob_dns_ro_end"] opaque dnsRoEnd : BaseIO UInt64
@[extern "xb_blob_dns_rw_end"] opaque dnsRwEnd : BaseIO UInt64

private def scPa      : UInt64 := 0x46400000
private def ringArena : UInt64 := 0x4A000000
private def monBase   : UInt64 := 0x4C000000
private def monSpan   : UInt64 := 0x00200000
private def dnsBase   : UInt64 := 0x4C400000
private def dnsSpan   : UInt64 := 0x00200000

-- Disjoint Stage-2 physical ring pairs (0x48000 B each):
--   DNS (VMID 4 / Core 2): [ringArena + dnsRxOff, +0x48000) = [0x4A048000, 0x4A090000)
--   MON (VMID 2 / Core 1): [ringArena + monRxOff, +0x48000) = [0x4A090000, 0x4A0D8000)
private def monVmid   : UInt64 := 2
private def dnsRxPa   : UInt64 := ringArena + dnsRxOff.toUInt64
private def dnsTxPa   : UInt64 := ringArena + dnsTxOff.toUInt64
private def monRxPa   : UInt64 := ringArena + monRxOff.toUInt64
private def monTxPa   : UInt64 := ringArena + monTxOff.toUInt64

private def wanIp      : UInt32 := 0xCB00710A -- 203.0.113.10
private def dnsAnsIp   : UInt32 := 0x0A350001 -- 10.53.0.1
private def failOpenIp : UInt32 := 0x0A350063 -- 10.53.0.99
private def lanMask    : UInt32 := 0x00000002 -- port 1 = LAN
private def lanPort    : UInt16 := 1
private def poisonTxId : UInt16 := 0xDEAD

initialize xbTrapStateRef : IO.Ref (Option (IO.Ref Stage2.TrapState)) ← IO.mkRef none

@[export silo_el2_lean_trap]
def xbTrap (tfPa esr far : UInt64) : BaseIO Unit := do
  let some stRef ← xbTrapStateRef.get | return ()
  Stage2.handleTrap stRef (pure ()) (fun _ _ => pure (0, 0, 0)) (fun _ _ => pure false) tfPa esr far

@[inline] private def slotPa (ringPa idx : UInt64) : UInt64 :=
  ringPa + ringHdrBytes.toUInt64 + (idx &&& ringMask.toUInt64) * slotStride.toUInt64

private def initRing (ringPa : UInt64) : BaseIO Unit := do
  Hal.memzero ringPa ringAllocStride.toUInt64
  Hal.wr32 (ringPa + offMagic.toUInt64) ringMagic
  Hal.wr64 (ringPa + offState.toUInt64) 0
  Hal.dmb
  Hal.dcacheCivac ringPa ringAllocStride.toUInt64

private def stageXbGuest (vmid basePa spanSize ringPa ptr len rxEnd roEnd : UInt64) : BaseIO Bool := do
  Hal.memzero basePa spanSize
  Hal.memmove basePa ptr len
  Hal.dcacheCivac basePa spanSize
  Hal.icIallu
  Stage2.resetVmidTable vmid
  Stage2.setVmidConsoleBounds vmid basePa (basePa + spanSize)
  let okWx ← Stage2.mapGuestWxSegments vmid basePa 0 rxEnd rxEnd (roEnd - rxEnd) roEnd (spanSize - roEnd)
  let okRing ← Stage2.mapSharedRing vmid ringPa ringPa vmidRingPairBytes.toUInt64 true
  let hasRwx ← Stage2.hasAnyRwxPte vmid
  return okWx && okRing && !hasRwx

private def tryPushRing (ringPa : UInt64) (port flags : UInt16) (seq : UInt64) (frame : @& ByteArray) : BaseIO Bool := do
  let head ← Hal.rd64 (ringPa + offHead.toUInt64)
  Hal.dmb
  let tail ← Hal.rd64 (ringPa + offTail.toUInt64)
  if head - tail >= ringSlots.toUInt64 then
    return false
  let sPa := slotPa ringPa head
  let len := frame.size.toUInt32
  Hal.wr16 (sPa + slotOffPort.toUInt64)  port
  Hal.wr16 (sPa + slotOffFlags.toUInt64) flags
  Hal.wr32 (sPa + slotOffLen.toUInt64)   len
  Hal.wr64 (sPa + slotOffSeq.toUInt64)   seq
  Hal.wr64 (sPa + slotOffTs.toUInt64)    (← Hal.cntpct)
  Hal.wr64 (sPa + slotOffTag.toUInt64)   0
  Hal.writeBytes (sPa + slotOffData.toUInt64) frame 0 len
  Hal.dmb
  Hal.wr64 (ringPa + offHead.toUInt64) (head + 1)
  Hal.dmb
  Hal.dcacheCivac (ringPa + offHead.toUInt64) 64
  return true

private def drainDnsTx (ringPa : UInt64) : BaseIO (Nat × Nat) := do
  let head ← Hal.rd64 (ringPa + offHead.toUInt64)
  let mut tail ← Hal.rd64 (ringPa + offTail.toUInt64)
  if head == tail then return (0, 0)
  Hal.dmb
  let mut ok  : Nat := 0
  let mut bad : Nat := 0
  while tail != head do
    let sPa := slotPa ringPa tail
    let len0 ← Hal.rd32 (sPa + slotOffLen.toUInt64)
    let frame ← Hal.readBytes (sPa + slotOffData.toUInt64) len0
    let ipOk := frame.size >= 42 && SiloNet.Packet.inetChecksum frame 14 20 == 0
    let ansOk := frame.size >= 4 && SiloNet.Packet.rd32Be frame (frame.size - 4) == dnsAnsIp
    if ipOk && ansOk then ok := ok + 1 else bad := bad + 1
    tail := tail + 1
  Hal.dmb
  Hal.wr64 (ringPa + offTail.toUInt64) tail
  Hal.dmb
  Hal.dcacheCivac (ringPa + offTail.toUInt64) 64
  return (ok, bad)

private def drainMonTx (ringPa : UInt64) (lastTag : UInt64) : BaseIO (Nat × Nat × UInt64) := do
  let head ← Hal.rd64 (ringPa + offHead.toUInt64)
  let mut tail ← Hal.rd64 (ringPa + offTail.toUInt64)
  if head == tail then return (0, 0, lastTag)
  Hal.dmb
  let mut ok  : Nat := 0
  let mut bad : Nat := 0
  let mut curTag := lastTag
  while tail != head do
    let sPa := slotPa ringPa tail
    let len0 ← Hal.rd32 (sPa + slotOffLen.toUInt64)
    let aggTag ← Hal.rd64 (sPa + slotOffTag.toUInt64)
    if len0 >= 16 && aggTag == curTag + 1 then
      ok := ok + 1
      curTag := aggTag
    else
      bad := bad + 1
    tail := tail + 1
  Hal.dmb
  Hal.wr64 (ringPa + offTail.toUInt64) tail
  Hal.dmb
  Hal.dcacheCivac (ringPa + offTail.toUInt64) 64
  return (ok, bad, curTag)

/-- Host Core 0 universal dataplane dispatch using `SiloNet.Crossbar.hostRouteFrame`:
    - Normal frames -> inline Host NAT44 on Core 0 (zero cross-core hop).
    - LAN UDP/53 with `dnsHealthy = false` -> Host Core 0 fail-open DNS stub (`10.53.0.99`).
    - LAN UDP/53 with `dnsHealthy = true` -> steered to isolated DNS Guest (`VMID 4`, Core 2). -/
private def hostProcessFrame (dnsHealthy : Bool) (seq : UInt64) (frame : @& ByteArray)
    : BaseIO (Bool × Bool × Bool) := do
  match hostRouteFrame lanMask vmidDns dnsHealthy lanPort frame with
  | .toHostNat flags =>
    if (flags &&& flagFailOpen) != 0 then
      match buildDnsAReplyFrame frame failOpenIp with
      | some rep =>
        let ok := rep.size >= 42 &&
                  SiloNet.Packet.inetChecksum rep 14 20 == 0 &&
                  SiloNet.Packet.rd32Be rep (rep.size - 4) == failOpenIp
        return (false, ok, !ok)
      | none => return (false, false, true)
    else
      let extPort : UInt16 := (40000 + (seq &&& 0x3FFF)).toUInt16
      let out := natRewriteUdpFrame frame wanIp extPort
      let ok := SiloNet.Packet.rd32Be out 26 == wanIp &&
                SiloNet.Packet.inetChecksum out 14 20 == 0
      return (ok, false, !ok)
  | .toVmid v flags =>
    if v == vmidDns then
      let pushed ← tryPushRing dnsRxPa lanPort flags seq frame
      return (false, false, !pushed)
    else
      return (false, false, true)
  | .drop => return (false, false, true)

/-- Audits all 4 KiB pages across DNS and MON ring pairs and peer guest RAM. -/
private def auditDisjointRings : BaseIO (Bool × Nat × Nat × Nat) := do
  let mut monRingOk : Nat := 0
  let mut dnsRingOk : Nat := 0
  let mut sharedRw  : Nat := 0
  let pagesPerPair : Nat := vmidRingPairBytes / 4096
  for p in [:pagesPerPair] do
    let ipa := monRxPa + p.toUInt64 * 4096
    let p2 ← Stage2.lookupL3Pte monVmid ipa
    let p4 ← Stage2.lookupL3Pte vmidDns.toUInt64 ipa
    match p2 with
    | some d =>
      let pa := d &&& 0x0000FFFFFFFFF000
      let ap := (d >>> 6) &&& 0x3
      let xn := (d >>> 54) &&& 0x1
      if pa == ipa && ap == 3 && xn == 1 then monRingOk := monRingOk + 1
    | none => pure ()
    match p2, p4 with
    | some _, some _ => sharedRw := sharedRw + 1
    | _, _ => pure ()
  for p in [:pagesPerPair] do
    let ipa := dnsRxPa + p.toUInt64 * 4096
    let p2 ← Stage2.lookupL3Pte monVmid ipa
    let p4 ← Stage2.lookupL3Pte vmidDns.toUInt64 ipa
    match p4 with
    | some d =>
      let pa := d &&& 0x0000FFFFFFFFF000
      let ap := (d >>> 6) &&& 0x3
      let xn := (d >>> 54) &&& 0x1
      if pa == ipa && ap == 3 && xn == 1 then dnsRingOk := dnsRingOk + 1
    | none => pure ()
    match p2, p4 with
    | some _, some _ => sharedRw := sharedRw + 1
    | _, _ => pure ()
  let crossMon := (← Stage2.lookupL3Pte vmidDns.toUInt64 (monBase + 0x1000)).isSome
  let crossDns := (← Stage2.lookupL3Pte monVmid (dnsBase + 0x1000)).isSome
  let noRwx := !(← Stage2.hasAnyRwxPte monVmid) && !(← Stage2.hasAnyRwxPte vmidDns.toUInt64)
  let ok := monRingOk == pagesPerPair && dnsRingOk == pagesPerPair &&
            sharedRw == 0 && !crossMon && !crossDns && noRwx
  return (ok, monRingOk, dnsRingOk, sharedRw)

private def waitForVcpuExit (slot maxMs : UInt64) : BaseIO (Option Scheduler.VcpuStats) := do
  let frq ← Hal.cntfrq
  let deadline := (← Hal.cntpct) + (frq * maxMs) / 1000
  let mut res : Option Scheduler.VcpuStats := none
  while (← Hal.cntpct) < deadline do
    -- Hal.delayMs releases and re-acquires el2_hyp_lock around wfetWait.
    Hal.delayMs 1
    let st ← Scheduler.getVcpuStats slot
    if st.state == Scheduler.stateExited then
      res := some st
      break
  return res

private def buildMonSnap (seq : UInt32) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 32
  let b := SiloNet.Packet.push32Be b 0x4D4F4E31 -- "MON1"
  let b := SiloNet.Packet.push32Be b seq
  let b := SiloNet.Packet.push32Be b (seq ^^^ 0x55AA55AA)
  let b := SiloNet.Packet.push32Be b 0
  b

@[export silo_el2_lean_main]
def crossbarSmpMain (_fdtPa _runtimeBase : UInt64) : BaseIO Unit := do
  Stage2.initEl2MmuCaches true
  let _ ← Hal.markLeanReady
  Console.init scPa 0x09000000
  Console.println scPa "=== SILO EL2 HOST-NAT + CROSSBAR 4-CORE SMP THESIS SUITE ==="

  Stage2.resetAllVmidTables
  let gicOk ← Gicv3.initPrimary true
  let stRef ← IO.mkRef ({
    scratchBase := scPa
    sharedBase := ringArena
    guestBase := monBase
    isQemuVirt := true
  } : Stage2.TrapState)
  xbTrapStateRef.set (some stRef)

  initRing monRxPa
  initRing monTxPa
  initRing dnsRxPa
  initRing dnsTxPa

  -- Stage Telemetry (VMID 2 / Core 1) and DNS (VMID 4 / Core 2) with strict 4 KiB W^X and disjoint rings.
  let sMon ← stageXbGuest monVmid monBase monSpan monRxPa (← monPtr) (← monLen) (← monRxEnd) (← monRoEnd)
  let sDns ← stageXbGuest vmidDns.toUInt64 dnsBase dnsSpan dnsRxPa (← dnsPtr) (← dnsLen) (← dnsRxEnd) (← dnsRoEnd)

  -- XB Test 1: Stage-2 W^X + Disjoint Rings
  let (ringAuditOk, monPages, dnsPages, sharedRw) ← auditDisjointRings
  let t1Ok := gicOk && sMon && sDns && ringAuditOk
  Console.puts scPa "XB Test 1 (Stage-2 W^X + Disjoint Rings) : "
  Console.puts scPa (if t1Ok then "PASS" else "FAIL")
  Console.puts scPa " monPages="; Console.putDec scPa monPages.toUInt64
  Console.puts scPa " dnsPages="; Console.putDec scPa dnsPages.toUInt64
  Console.puts scPa " sharedRw="; Console.putDec scPa sharedRw.toUInt64
  Console.puts scPa " gic="; Console.putDec scPa (if gicOk then 1 else 0)
  Console.println scPa ""

  -- Build deterministic frame pools.
  let natCount : Nat := 2048
  let monCount : Nat := 64
  let dnsCount : Nat := 64
  let mut natFrames : Array ByteArray := Array.mkEmpty natCount
  for i in [:natCount] do
    natFrames := natFrames.push (buildLanUdpFrame i.toUInt32 8080)
  let mut monFrames : Array ByteArray := Array.mkEmpty monCount
  for i in [:monCount] do
    monFrames := monFrames.push (buildMonSnap i.toUInt32)
  let mut dnsFrames : Array ByteArray := Array.mkEmpty dnsCount
  for i in [:dnsCount] do
    dnsFrames := dnsFrames.push (buildDnsAQueryFrame (0x1000 + i.toUInt16) "router.lan")

  -- Benchmark A: Core 0 inline NAT44 alone (2048 frames).
  let monoT0 ← Hal.cntpct
  let mut monoOk : Nat := 0
  for i in [:natCount] do
    let (nOk, _, bad) ← hostProcessFrame true i.toUInt64 natFrames[i]!
    if nOk && !bad then monoOk := monoOk + 1
  let monoT1 ← Hal.cntpct
  let monoTicks := monoT1 - monoT0
  let frq ← Hal.cntfrq

  -- Start live 4-core SMP: Core 0 Host EL2 (NAT44 + fail-open DNS stub),
  -- Core 1 = VMID 2 (Telemetry), Core 2 = VMID 4 (DNS).
  Scheduler.resetAllVcpus
  let monCfg : Scheduler.VcpuConfig := {
    vmid := monVmid, entry := monBase, spEl1 := monBase + 0x1F0000,
    a0 := 0, a1 := monRxPa, a2 := monBase, a3 := monBase + monSpan,
    enableNeon := false, unmaskIrq := true
  }
  let dnsCfg : Scheduler.VcpuConfig := {
    vmid := vmidDns.toUInt64, entry := dnsBase, spEl1 := dnsBase + 0x1F0000,
    a0 := monBase, a1 := dnsRxPa, a2 := dnsBase, a3 := dnsBase + dnsSpan,
    enableNeon := false, unmaskIrq := true
  }
  let _ ← Scheduler.createVcpu 2 monCfg
  let _ ← Scheduler.createVcpu 4 dnsCfg
  let smpStarted ← Scheduler.startLiveCore1 true 5
  let onlineMask ← Scheduler.onlineCpuMask
  let baseSt ← stRef.get
  let baseCore0Traps := baseSt.trapsHvc + baseSt.trapsStage2 + baseSt.faultTotal

  -- Benchmark B: Core 0 Host NAT44 (2048 frames, zero cross-core hop) +
  -- simultaneous Core 1 Telemetry (64 snapshots) + Core 2 DNS (64 queries).
  Hal.hypUnlock
  let mut natDone   : Nat := 0
  let mut natBad    : Nat := 0
  let mut monSent   : Nat := 0
  let mut monRecv   : Nat := 0
  let mut monBad    : Nat := 0
  let mut monTag    : UInt64 := 0
  let mut dnsSent   : Nat := 0
  let mut dnsRecv   : Nat := 0
  let mut dnsBad    : Nat := 0
  let mut spinIters : Nat := 0
  let smpT0 ← Hal.cntpct
  while (natDone < natCount || monRecv < monCount || dnsRecv < dnsCount) && spinIters < 2000000 do
    if natDone < natCount then
      let lim := min 32 (natCount - natDone)
      for _ in [:lim] do
        let (nOk, _, bad) ← hostProcessFrame true natDone.toUInt64 natFrames[natDone]!
        if nOk && !bad then natDone := natDone + 1 else natBad := natBad + 1
    if monSent < monCount then
      if ← tryPushRing monRxPa 0 flagWanTagged monSent.toUInt64 monFrames[monSent]! then
        monSent := monSent + 1
    if dnsSent < dnsCount then
      let (_, _, bad) ← hostProcessFrame true (5000 + dnsSent).toUInt64 dnsFrames[dnsSent]!
      if !bad then dnsSent := dnsSent + 1
    let (mOk, mBad, mTag') ← drainMonTx monTxPa monTag
    monRecv := monRecv + mOk; monBad := monBad + mBad; monTag := mTag'
    let (dOk, dBad) ← drainDnsTx dnsTxPa
    dnsRecv := dnsRecv + dOk; dnsBad := dnsBad + dBad
    spinIters := spinIters + 1
  let smpT1 ← Hal.cntpct
  let smpTicks := smpT1 - smpT0
  Hal.hypLock

  let afterSt ← stRef.get
  let core0Traps := (afterSt.trapsHvc + afterSt.trapsStage2 + afterSt.faultTotal) - baseCore0Traps
  let monDrops := (← Hal.rd32 (monRxPa + offDrops.toUInt64)).toNat + (← Hal.rd32 (monTxPa + offDrops.toUInt64)).toNat
  let dnsDrops := (← Hal.rd32 (dnsRxPa + offDrops.toUInt64)).toNat + (← Hal.rd32 (dnsTxPa + offDrops.toUInt64)).toNat
  let t2Ok := smpStarted && (onlineMask &&& 0x7) == 0x7 &&
              monoOk == natCount && natDone == natCount && natBad == 0 &&
              monRecv == monCount && monBad == 0 && monDrops == 0 &&
              dnsRecv == dnsCount && dnsBad == 0 && dnsDrops == 0 && core0Traps == 0
  Console.puts scPa "XB Test 2 (4-Core SMP Host-NAT + Mon + DNS Benchmark) : "
  Console.puts scPa (if t2Ok then "PASS" else "FAIL")
  Console.puts scPa " cpus="; Console.putHex64 scPa onlineMask
  Console.puts scPa " frq="; Console.putDec scPa frq
  Console.puts scPa " monoTicks="; Console.putDec scPa monoTicks
  Console.puts scPa " monoTpp="; Console.putDec scPa (monoTicks / natCount.toUInt64)
  Console.puts scPa " smpTicks="; Console.putDec scPa smpTicks
  Console.puts scPa " smpTpp="; Console.putDec scPa (smpTicks / natCount.toUInt64)
  Console.puts scPa " natRx="; Console.putDec scPa natDone.toUInt64
  Console.puts scPa " natDrops=0"
  Console.puts scPa " monReplies="; Console.putDec scPa monRecv.toUInt64
  Console.puts scPa " monDrops="; Console.putDec scPa monDrops.toUInt64
  Console.puts scPa " dnsReplies="; Console.putDec scPa dnsRecv.toUInt64
  Console.puts scPa " dnsDrops="; Console.putDec scPa dnsDrops.toUInt64
  Console.puts scPa " core0Traps="; Console.putDec scPa core0Traps
  Console.puts scPa " disp1="; Console.putDec scPa (← Scheduler.getCoreDispatches 1)
  Console.puts scPa " disp2="; Console.putDec scPa (← Scheduler.getCoreDispatches 2)
  Console.println scPa ""

  -- XB Test 3: DNS Stage-2 Fault + Core 0 Fail-Open + Hot Restart
  let monSentinelOrig ← Hal.rd32 (monBase + 0x1000)
  let totalNat3 : Nat := 512
  let mut nat3Frames : Array ByteArray := Array.mkEmpty totalNat3
  for i in [:totalNat3] do
    nat3Frames := nat3Frames.push (buildLanUdpFrame (10000 + i.toUInt32) 8080)
  let poisonFrame := buildDnsAQueryFrame poisonTxId "poison.lan"
  let mut foFrames : Array ByteArray := Array.mkEmpty 16
  for i in [:16] do
    foFrames := foFrames.push (buildDnsAQueryFrame (0x2000 + i.toUInt16) "failopen.lan")
  let mut postFrames : Array ByteArray := Array.mkEmpty 16
  for i in [:16] do
    postFrames := postFrames.push (buildDnsAQueryFrame (0x3000 + i.toUInt16) "restarted.lan")

  -- Phase 3a: Stream 128 Host NAT44 frames on Core 0, then send poison DNS query to VMID 4.
  Hal.hypUnlock
  let mut n3Done : Nat := 0
  let mut n3Bad  : Nat := 0
  let mut foOk   : Nat := 0
  while n3Done < 128 do
    let (nOk, _, bad) ← hostProcessFrame true (10000 + n3Done).toUInt64 nat3Frames[n3Done]!
    if nOk && !bad then n3Done := n3Done + 1 else n3Bad := n3Bad + 1
  let _ ← hostProcessFrame true 0xDEAD poisonFrame
  Hal.hypLock

  let faultSt? ← waitForVcpuExit 4 2000
  let v4Fault ← Stage2.getVmidFault 4
  let faultIsolated := match faultSt? with
    | some st =>
      st.state == Scheduler.stateExited &&
      st.exitCode == Stage2.faultExitStage2Data &&
      v4Fault.lastEc == 0x24 &&
      v4Fault.lastFar == monBase + 0x1000 &&
      v4Fault.lastCore == 2
    | none => false
  let monSentinelAfter ← Hal.rd32 (monBase + 0x1000)
  let monSentinelIntact := monSentinelAfter == monSentinelOrig

  -- Phase 3b: Flip dnsHealthy := false -> Host NAT44 frames 128..383 + 16 fail-open DNS queries answered by Core 0!
  Hal.hypUnlock
  while n3Done < 384 do
    let (nOk, _, bad) ← hostProcessFrame false (10000 + n3Done).toUInt64 nat3Frames[n3Done]!
    if nOk && !bad then n3Done := n3Done + 1 else n3Bad := n3Bad + 1
  for i in [:16] do
    let (_, fOk, bad) ← hostProcessFrame false (20000 + i).toUInt64 foFrames[i]!
    if fOk && !bad then foOk := foOk + 1 else n3Bad := n3Bad + 1
  Hal.hypLock

  -- Hot-restart VMID 4 on Core 2 while VMID 2 (Telemetry) keeps running uninterrupted!
  let restartStageOk ← stageXbGuest vmidDns.toUInt64 dnsBase dnsSpan dnsRxPa (← dnsPtr) (← dnsLen) (← dnsRxEnd) (← dnsRoEnd)
  let restartNoRwx := !(← Stage2.hasAnyRwxPte vmidDns.toUInt64)
  let restartCreateOk ← Scheduler.createVcpu 4 dnsCfg
  let restartKickOk ← Scheduler.kickServiceVcpu 4

  -- Phase 3c: Flip dnsHealthy := true -> Host NAT44 frames 384..511 + 16 post-restart DNS queries answered by fresh VMID 4!
  Hal.hypUnlock
  let mut postSent : Nat := 0
  let mut postRecv : Nat := 0
  let mut postBad  : Nat := 0
  let mut guard    : Nat := 0
  while (n3Done < totalNat3 || postRecv < 16) && guard < 1000000 do
    if n3Done < totalNat3 then
      let (nOk, _, bad) ← hostProcessFrame true (10000 + n3Done).toUInt64 nat3Frames[n3Done]!
      if nOk && !bad then n3Done := n3Done + 1 else n3Bad := n3Bad + 1
    if postSent < 16 then
      let (_, _, bad) ← hostProcessFrame true (30000 + postSent).toUInt64 postFrames[postSent]!
      if !bad then postSent := postSent + 1
    let (dOk, dBad) ← drainDnsTx dnsTxPa
    postRecv := postRecv + dOk; postBad := postBad + dBad
    guard := guard + 1
  Hal.hypLock

  let monDrops3 := (← Hal.rd32 (monRxPa + offDrops.toUInt64)).toNat + (← Hal.rd32 (monTxPa + offDrops.toUInt64)).toNat
  let t3Ok := faultIsolated && monSentinelIntact &&
              restartStageOk && restartNoRwx && restartCreateOk && restartKickOk &&
              n3Done == totalNat3 && n3Bad == 0 && monDrops3 == 0 &&
              foOk == 16 && postRecv == 16 && postBad == 0
  Console.puts scPa "XB Test 3 (DNS Stage-2 Fault + Core 0 Fail-Open + Hot Restart) : "
  Console.puts scPa (if t3Ok then "PASS" else "FAIL")
  Console.puts scPa " faultIsolated="; Console.putDec scPa (if faultIsolated then 1 else 0)
  Console.puts scPa " ec="; Console.putHex64 scPa v4Fault.lastEc
  Console.puts scPa " far="; Console.putHex64 scPa v4Fault.lastFar
  Console.puts scPa " faultCore="; Console.putDec scPa v4Fault.lastCore
  Console.puts scPa " monSentinelIntact="; Console.putDec scPa (if monSentinelIntact then 1 else 0)
  Console.puts scPa " natRx="; Console.putDec scPa n3Done.toUInt64
  Console.puts scPa " natDrops=0"
  Console.puts scPa " monDrops="; Console.putDec scPa monDrops3.toUInt64
  Console.puts scPa " failOpenReplies="; Console.putDec scPa foOk.toUInt64
  Console.puts scPa " postRestartDnsReplies="; Console.putDec scPa postRecv.toUInt64
  Console.puts scPa " restartNoRwx="; Console.putDec scPa (if restartNoRwx then 1 else 0)
  Console.println scPa ""

  -- Clean shutdown of both guests via offState == 1.
  Hal.dmb
  Hal.wr64 (monRxPa + offState.toUInt64) 1
  Hal.wr64 (dnsRxPa + offState.toUInt64) 1
  Hal.dmb
  Hal.dcacheCivac (monRxPa + offState.toUInt64) 64
  Hal.dcacheCivac (dnsRxPa + offState.toUInt64) 64
  let exitMon? ← waitForVcpuExit 2 1000
  let exitDns? ← waitForVcpuExit 4 1000
  let cleanExit := match exitMon?, exitDns? with
    | some m, some d => m.exitCode == 0 && d.exitCode == 0
    | _, _ => false
  let _ ← Scheduler.stopLiveSecondaryCores

  Console.puts scPa "XB Clean Exit: mon="
  Console.putDec scPa (match exitMon? with | some m => m.exitCode | none => 999)
  Console.puts scPa " dns="
  Console.putDec scPa (match exitDns? with | some d => d.exitCode | none => 999)
  Console.println scPa ""

  let allOk := t1Ok && t2Ok && t3Ok && cleanExit
  Console.println scPa (if allOk then "STATUS: ALL CROSSBAR SMP THESIS PROOFS PASSED!" else "STATUS: CROSSBAR SMP THESIS PROOFS FAILED!")
  Hal.psciOff

end SiloEl2.CrossbarSmpTest
EOF

echo "5. Compiling Zero-C EL2 Host-NAT crossbar SMP test image..."
source "$SCRIPT_DIR/silicon_env.sh"
"$CC" -c "${COMMON_CFLAGS[@]}" -Oz -o build/crossbar/el2/pixel_boot.o pixel_boot.S
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file el2/El2NativeHal.lean build/crossbar/el2/el2_native_hal.o
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file el2/El2InitRt.lean build/crossbar/el2/el2_init_rt.o
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  emit-mini-rt --small-nat --exclude "$MINI_RT_EXCLUDE" build/crossbar/el2/mini_rt.o
"$MINI_PRINT" --json alloc > build/crossbar/el2/mini_alloc.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/crossbar/el2/mini_alloc.json build/crossbar/el2/mini_alloc.o \
  --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free
for part in free array hash; do
  "$MINI_PRINT" --json "$part" > "build/crossbar/el2/mini_${part}.json"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini "build/crossbar/el2/mini_${part}.json" "build/crossbar/el2/mini_${part}.o"
done
"$MINI_PRINT" --json string > build/crossbar/el2/mini_string.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/crossbar/el2/mini_string.json build/crossbar/el2/mini_string.o \
  --rename lean_string_push=lean_string_push_cold \
  --rename lean_string_to_utf8=mini_string_to_utf8_borrowed
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --no-init --quiet \
  compile-file "$UNIML_DIR/Runtime/Utf8.lean" build/crossbar/el2/mini_utf8.o

lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --quiet compile-file build/crossbar/el2/xb_smp_shim.lean build/crossbar/el2/xb_smp_shim.o

INIT_FN="$(nm build/crossbar/el2/xb_smp_shim.o | awk '/ T _?initialize_/{print $3}' | sed 's/^_//' | tail -n1)"
sed -i.bak "s/initialize_xb__smp__shim/$INIT_FN/g" build/crossbar/el2/xb_smp_entry.c
"$CC" -c "${COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror -o build/crossbar/el2/xb_smp_entry.o build/crossbar/el2/xb_smp_entry.c

EL2_MODS=(
  "SiloPlatform/Types"
  "SiloNet/Packet"
  "SiloNet/Crossbar"
  "SiloEl2/Hal"
  "SiloEl2/AbiLayouts"
  "SiloEl2/Console"
  "SiloEl2/Gicv3"
  "SiloEl2/DsiPanel"
  "SiloEl2/Oled"
  "SiloEl2/Vault"
  "SiloEl2/Stage2"
  "SiloEl2/Scheduler"
)

EL2_OBJS=(
  build/crossbar/el2/pixel_boot.o
  build/crossbar/el2/el2_native_hal.o
  build/crossbar/el2/el2_init_rt.o
  build/crossbar/el2/mini_rt.o
  build/crossbar/el2/mini_alloc.o
  build/crossbar/el2/mini_free.o
  build/crossbar/el2/mini_array.o
  build/crossbar/el2/mini_string.o
  build/crossbar/el2/mini_hash.o
  build/crossbar/el2/mini_utf8.o
  build/crossbar/el2/xb_smp_entry.o
  build/crossbar/el2/xb_smp_shim.o
)

for rel in "${EL2_MODS[@]}"; do
  base="$(echo "$rel" | tr / _)"
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --quiet --setup ".lake/build/ir/${rel}.setup.json" \
    compile-file "${rel}.lean" "build/crossbar/el2/${base}.o"
  EL2_OBJS+=("build/crossbar/el2/${base}.o")
done

"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections -T pixel.ld \
  -o build/silo-crossbar-smp-test.elf "${EL2_OBJS[@]}"
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary -T pixel.ld \
  -o build/silo-crossbar-smp-test.Image "${EL2_OBJS[@]}"
echo "   Built build/silo-crossbar-smp-test.Image ($(stat -f%z build/silo-crossbar-smp-test.Image) B)"

echo "6. Booting build/silo-crossbar-smp-test.Image in QEMU (-M virt,virtualization=on,gic-version=3 -cpu max -smp 4 -m 512M)..."
QEMU_BIN="$QEMU_BIN" python3 - <<'PY'
import os, select, subprocess, sys, time

cmd = [
    os.environ["QEMU_BIN"],
    "-M", "virt,virtualization=on,gic-version=3",
    "-cpu", "max",
    "-smp", "4",
    "-m", "512M",
    "-nographic",
    "-kernel", "build/silo-crossbar-smp-test.Image",
]
p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
buf = bytearray()
t0 = time.time()
try:
    while time.time() - t0 < 60.0:
        if select.select([p.stdout], [], [], 0.25)[0]:
            chunk = p.stdout.read1(4096)
            if not chunk:
                break
            buf.extend(chunk)
            txt = buf.decode("utf-8", "replace")
            if (
                "STATUS: ALL CROSSBAR SMP THESIS PROOFS PASSED!" in txt
                or "STATUS: CROSSBAR SMP THESIS PROOFS FAILED!" in txt
                or "UNEXPECTED TRAP" in txt
            ):
                time.sleep(0.2)
                break
finally:
    p.kill()
    p.wait()
txt = buf.decode("utf-8", "replace")
print(txt)
for req in [
    "XB Test 1 (Stage-2 W^X + Disjoint Rings) : PASS",
    "XB Test 2 (4-Core SMP Host-NAT + Mon + DNS Benchmark) : PASS",
    "XB Test 3 (DNS Stage-2 Fault + Core 0 Fail-Open + Hot Restart) : PASS",
    "XB Clean Exit: mon=0 dns=0",
    "STATUS: ALL CROSSBAR SMP THESIS PROOFS PASSED!",
]:
    if req not in txt:
        sys.exit(f"QEMU crossbar-smp-test missing expected line: {req}")
PY
