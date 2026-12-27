#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
CC="$LLVM_TC/bin/clang"
LD="$ROOT_DIR/build/ld.lld"
mkdir -p build/phase2/rt build/phase2/net_tls build/phase2/voice
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"

GIT_COMMON_PARENT="$(cd "$(git rev-parse --git-common-dir)/../.." 2>/dev/null && pwd || (cd "$ROOT_DIR/.." && pwd))"
if [ -z "${LEAN_SILICON:-}" ]; then
  if [ -x "$(cd "$ROOT_DIR/.." && pwd)/lean-silicon/.lake/build/bin/lean-silicon" ]; then
    LEAN_SILICON="$(cd "$ROOT_DIR/.." && pwd)/lean-silicon/.lake/build/bin/lean-silicon"
  else
    LEAN_SILICON="$GIT_COMMON_PARENT/lean-silicon/.lake/build/bin/lean-silicon"
  fi
fi
if [ -z "${UNIML_DIR:-}" ]; then
  if [ -d "$(cd "$ROOT_DIR/.." && pwd)/port-4pr-stack/uniml" ]; then
    UNIML_DIR="$(cd "$ROOT_DIR/.." && pwd)/port-4pr-stack/uniml"
  else
    UNIML_DIR="$GIT_COMMON_PARENT/port-4pr-stack/uniml"
  fi
fi
MINI_PRINT="${MINI_PRINT:-$UNIML_DIR/.lake/build/bin/mini-print}"

if [ ! -x "$CC" ]; then
  echo "Missing LLVM clang assembler at $CC" >&2
  exit 1
fi
if [ ! -x "$LEAN_SILICON" ]; then
  echo "Missing lean-silicon at $LEAN_SILICON" >&2
  exit 1
fi
if [ ! -x "$MINI_PRINT" ]; then
  echo "Missing mini-print at $MINI_PRINT" >&2
  exit 1
fi

echo "1. Building SiloPlatform + SiloGuests (Common, NetGuest, VoiceGuest) via Lake..."
lake build SiloPlatform
(cd "$ROOT_DIR/SiloGuests" && lake build Common NetGuest VoiceGuest)

echo "2. Compiling ZERO-C EL1 service guest runtime (GuestHal + El2InitRt + MiniRt + Mini)..."
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file SiloGuests/Common/GuestHal.lean build/phase2/rt/guest_hal.o
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file el2/El2InitRt.lean build/phase2/rt/el2_init_rt.o
MINI_RT_EXCLUDE="lean_byte_array_copy_slice,lean_byte_array_push,lean_copy_sarray_nonlinear,lean_dec_ref_cold,lean_initialize_runtime_module,lean_internal_panic_out_of_memory,lean_internal_panic_overflow,lean_internal_panic_unreachable,lean_mk_string_unchecked,lean_sarray_eq_cold,lean_string_append,lean_string_eq_cold,lean_string_mk,lean_string_to_utf8"
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  emit-mini-rt --small-nat --exclude "$MINI_RT_EXCLUDE" build/phase2/rt/mini_rt.o

"$MINI_PRINT" --json alloc > build/phase2/rt/mini_alloc.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/phase2/rt/mini_alloc.json build/phase2/rt/mini_alloc.o \
  --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free
for part in free array hash; do
  "$MINI_PRINT" --json "$part" > "build/phase2/rt/mini_${part}.json"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini "build/phase2/rt/mini_${part}.json" "build/phase2/rt/mini_${part}.o"
done
"$MINI_PRINT" --json string > build/phase2/rt/mini_string.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/phase2/rt/mini_string.json build/phase2/rt/mini_string.o \
  --rename lean_string_push=lean_string_push_cold \
  --rename lean_string_to_utf8=mini_string_to_utf8_borrowed
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --no-init --quiet \
  compile-file "$UNIML_DIR/Runtime/Utf8.lean" build/phase2/rt/mini_utf8.o

lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
  --setup ".lake/build/ir/SiloPlatform/Types.setup.json" \
  compile-file SiloPlatform/Types.lean build/phase2/rt/SiloPlatform_Types.o
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
  --setup ".lake/build/ir/SiloPlatform/StopOnBadIndex.setup.json" \
  compile-file SiloPlatform/StopOnBadIndex.lean build/phase2/rt/SiloPlatform_StopOnBadIndex.o

RT_OBJS=(
  build/phase2/rt/guest_hal.o
  build/phase2/rt/el2_init_rt.o
  build/phase2/rt/mini_rt.o
  build/phase2/rt/mini_alloc.o
  build/phase2/rt/mini_free.o
  build/phase2/rt/mini_array.o
  build/phase2/rt/mini_string.o
  build/phase2/rt/mini_hash.o
  build/phase2/rt/mini_utf8.o
  build/phase2/rt/SiloPlatform_Types.o
  build/phase2/rt/SiloPlatform_StopOnBadIndex.o
)

ASM_FLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -fpie -mstrict-align -Oz
)

audit_elf_and_img() {
  local elf_p="$1"
  local bin_p="$2"
  local img_p="$3"
  local expected_app="$4"
  python3 - "$elf_p" "$bin_p" "$img_p" "$expected_app" <<'PY'
import struct, sys, os

elf_p, bin_p, img_p, expected_app = sys.argv[1:5]
data = open(elf_p, "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, _ = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]

syms = {}
undef_names = []
for s in secs:
    if s[1] == 2:  # SHT_SYMTAB
        strtab = secs[s[6]]
        strbytes = data[strtab[4]:strtab[4] + strtab[5]]
        for o in range(s[4], s[4] + s[5], s[9]):
            st_name, st_info, _, st_shndx, st_value, _ = struct.unpack_from("<IBBHQQ", data, o)
            end = strbytes.find(b"\x00", st_name)
            name = strbytes[st_name:end].decode("utf-8", "replace") if end >= 0 else ""
            if st_shndx == 0 and st_name != 0:
                undef_names.append(name)
            elif name:
                syms[name] = st_value

req_syms = [
    "_el1_rx_start", "_el1_rx_end",
    "_el1_ro_start", "_el1_ro_end",
    "_el1_rw_start", "_el1_rw_end",
    "_el1_bss_start", "_el1_bss_end",
]
for rs in req_syms:
    if rs not in syms:
        sys.exit(f"Missing linker symbol {rs} in {elf_p}")

rx_s, rx_e = syms["_el1_rx_start"], syms["_el1_rx_end"]
ro_s, ro_e = syms["_el1_ro_start"], syms["_el1_ro_end"]
rw_s, rw_e = syms["_el1_rw_start"], syms["_el1_rw_end"]
bss_s, bss_e = syms["_el1_bss_start"], syms["_el1_bss_end"]

for label, val in [("rx_start", rx_s), ("rx_end", rx_e), ("ro_start", ro_s), ("ro_end", ro_e),
                   ("rw_start", rw_s), ("rw_end", rw_e), ("bss_end", bss_e)]:
    if val % 4096 != 0:
        sys.exit(f"W^X alignment violation in {elf_p}: {label}=0x{val:x} not 4KiB aligned")

if not (rx_s <= rx_e <= ro_s <= ro_e <= rw_s <= bss_s <= bss_e <= rw_e):
    sys.exit(f"Section order violation in {elf_p}: RX=[{rx_s:x},{rx_e:x}) RO=[{ro_s:x},{ro_e:x}) RW=[{rw_s:x},{rw_e:x})")
if bss_e >= 0x1E0000:
    sys.exit(f"BSS overlaps guest stack in {elf_p}: bss_end=0x{bss_e:x} >= 0x1e0000")

rela_cnt = non_1027 = ro_rx_relocs = 0
for s in secs:
    if s[1] == 4:  # SHT_RELA
        for o in range(s[4], s[4] + s[5], 24):
            r_off, r_info, _ = struct.unpack_from("<QQq", data, o)
            rela_cnt += 1
            if (r_info & 0xffffffff) != 1027:
                non_1027 += 1
            if not (rw_s <= r_off < rw_e):
                ro_rx_relocs += 1

img = open(img_p, "rb").read()
magic, pay_len, crc_stored, tag_val, man_off, man_len, wx_mag, wx_rx, wx_ro, wx_rw = struct.unpack_from("<QQQQIIIIII", img, 0)
if magic != 0x46314C454F4C4953:
    sys.exit(f"Bad SILOEL1F magic in {img_p}: 0x{magic:016x}")
if wx_mag != 0x58574C53 or wx_rx != rx_e or wx_ro != ro_e or wx_rw != rw_e:
    sys.exit(f"Invalid SLWX metadata in {img_p}: mag=0x{wx_mag:x} rx=0x{wx_rx:x} ro=0x{wx_ro:x} rw=0x{wx_rw:x}")
payload = img[64:64 + pay_len]
if len(payload) != pay_len:
    sys.exit(f"Truncated payload in {img_p}")
h = 0xCBF29CE484222325
for b in payload:
    h ^= b
    h = (h * 1099511628211) & 0xFFFFFFFFFFFFFFFF
if h != crc_stored:
    sys.exit(f"FNV1a mismatch in {img_p}")
tlv = payload[man_off:man_off + man_len]
if man_len < 16 or tlv[:8] != b"SLMN0001":
    sys.exit(f"Invalid SILO_MANIFEST magic in {img_p}")
if expected_app.encode("utf-8") not in tlv:
    sys.exit(f"Manifest missing appId {expected_app} in {img_p}")

bsz = os.path.getsize(bin_p)
isz = os.path.getsize(img_p)
print(
    f"Audit[ZERO-C] {img_p}: C_FILES=0 UNDEF={len(undef_names)} rela={rela_cnt} non_1027={non_1027} "
    f"wx_bad_reloc={ro_rx_relocs} SLWX=OK RX=[0x{rx_s:x}..0x{rx_e:x}) RO=[0x{ro_s:x}..0x{ro_e:x}) "
    f"RW=[0x{rw_s:x}..0x{rw_e:x}) bin={bsz:,} B img={isz:,} B manifest={man_len} B"
)
if undef_names:
    sys.exit(f"Undefined symbols in {elf_p}: {undef_names[:10]}")
if non_1027 != 0 or ro_rx_relocs != 0:
    sys.exit(f"Relocation audit failed in {elf_p}")
PY
}

build_guest() {
  local name="$1"
  local guest_dir="$2"
  local entry_lean="$3"
  local app_id="$4"
  local uses="$5"
  shift 5
  local lean_mods=("$@")

  local obj_dir="build/phase2/${name}"
  echo "3[${name}]. Compiling ZERO-C entry.S + ${entry_lean} + ${#lean_mods[@]} Lean modules via lean-silicon (0 C files!)..."
  "$CC" -c "${ASM_FLAGS[@]}" -o "${obj_dir}/entry.o" "${guest_dir}/entry.S"
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --no-boxed --quiet compile-file "${guest_dir}/${entry_lean}" "${obj_dir}/entry_lean.o"

  local objs=(
    "${obj_dir}/entry.o"
    "${obj_dir}/entry_lean.o"
    "${RT_OBJS[@]}"
  )
  for rel in "${lean_mods[@]}"; do
    local base
    base="$(echo "$rel" | tr / _)"
    (cd "$ROOT_DIR/SiloGuests" && lake env "$LEAN_SILICON" \
      --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
      --setup ".lake/build/ir/${rel}.setup.json" \
      compile-file "${rel}.lean" "$ROOT_DIR/${obj_dir}/${base}.o")
    objs+=("${obj_dir}/${base}.o")
  done

  local elf_out="build/guest_${name}.elf"
  local bin_out="build/guest_${name}.bin"
  local img_out="build/guest_${name}.img"

  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --icf=all \
    -T "${guest_dir}/guest.ld" -o "$elf_out" "${objs[@]}"
  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --icf=all \
    --oformat binary -T "${guest_dir}/guest.ld" -o "$bin_out" "${objs[@]}"

  python3 "$ROOT_DIR/tools/pack_silo_el1.py" \
    --bin "$bin_out" \
    --elf "$elf_out" \
    --out "$img_out" \
    --app-id "$app_id" \
    --uses "$uses"

  audit_elf_and_img "$elf_out" "$bin_out" "$img_out" "$app_id"
}

NET_MODS=(
  "Common/ServiceAbi"
  "NetGuest/NetStack"
  "NetGuest/DhcpClient"
  "NetGuest/Tls13Client"
  "NetGuest/TlsProxy"
  "NetGuest/BeeperClient"
  "NetGuest/Main"
)

VOICE_MODS=(
  "Common/ServiceAbi"
  "VoiceGuest/SipClient"
  "VoiceGuest/VoicePump"
  "VoiceGuest/Main"
)

build_guest "net_tls" "el1_guests/net_tls" "NetTlsEntry.lean" "dev.silo.netguest" "random.bytes,clock.*,key.*,keychain.*" "${NET_MODS[@]}"
build_guest "voice"   "el1_guests/voice"   "VoiceEntry.lean"  "dev.silo.voiceguest" "random.bytes,clock.*,audio.*" "${VOICE_MODS[@]}"
echo "PHASE 2 ZERO-C EL1 GUEST BUILD & W^X AUDIT COMPLETE (0 C FILES)!"
