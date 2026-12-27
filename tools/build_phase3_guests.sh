#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
CC="$LLVM_TC/bin/clang"
OBJDUMP="${OBJDUMP:-$(command -v llvm-objdump || command -v objdump)}"
mkdir -p build/phase3/rt build/phase3/wifi build/phase3/modem build/phase3/media
ln -sf "$LLVM_TC/bin/ld64.lld" build/ld.lld
LD="$PWD/build/ld.lld"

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
  echo "ERROR: Missing clang assembler at $CC" >&2
  exit 1
fi
if [ ! -x "$LEAN_SILICON" ]; then
  echo "ERROR: Missing lean-silicon at $LEAN_SILICON" >&2
  exit 1
fi
if [ ! -x "$MINI_PRINT" ]; then
  echo "ERROR: Missing mini-print at $MINI_PRINT" >&2
  exit 1
fi

echo "1. Building SiloPlatform (root) + SiloGuestsRadioMedia (RadioGuest, MediaGuest)..."
lake build SiloPlatform
(cd SiloGuestsRadioMedia && lake build RadioGuest MediaGuest)

echo "2. Running Host Lean Unit Tests / KATs..."
(cd SiloGuestsRadioMedia && lake env lean --stdin <<'EOF'
import RadioGuest.Main
import MediaGuest.Main
#eval do
  let radioOk := RadioGuest.runHostKats
  let mediaOk :=
    MediaGuest.CameraSensorGuest.isAllowedCamI2cOp 3 0x1A &&
    !(MediaGuest.CameraSensorGuest.isAllowedCamI2cOp 3 0x75) &&
    (MediaGuest.CameraDebayerGuest.bayer2x2ToArgb 1023 0 0 0 0 0 == 0xFFFF0000) &&
    (MediaGuest.CameraDebayerGuest.aeStepPure 50 100 200 == 400)
  IO.println s!"HOST_TESTS: radio={radioOk} media={mediaOk}"
  if !radioOk || !mediaOk then
    throw (IO.userError "Host KATs failed")
EOF
)

echo "3. Compiling ZERO-C EL1 service guest runtime (GuestHal + El2InitRt + MiniRt + Mini)..."
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file SiloGuests/Common/GuestHal.lean build/phase3/rt/guest_hal.o
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file el2/El2InitRt.lean build/phase3/rt/el2_init_rt.o
MINI_RT_EXCLUDE="lean_byte_array_copy_slice,lean_byte_array_push,lean_copy_sarray_nonlinear,lean_dec_ref_cold,lean_initialize_runtime_module,lean_internal_panic_out_of_memory,lean_internal_panic_overflow,lean_internal_panic_unreachable,lean_mk_string_unchecked,lean_sarray_eq_cold,lean_string_append,lean_string_eq_cold,lean_string_mk,lean_string_to_utf8"
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  emit-mini-rt --small-nat --exclude "$MINI_RT_EXCLUDE" build/phase3/rt/mini_rt.o

"$MINI_PRINT" --json alloc > build/phase3/rt/mini_alloc.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/phase3/rt/mini_alloc.json build/phase3/rt/mini_alloc.o \
  --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free
for part in free array hash; do
  "$MINI_PRINT" --json "$part" > "build/phase3/rt/mini_${part}.json"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini "build/phase3/rt/mini_${part}.json" "build/phase3/rt/mini_${part}.o"
done
"$MINI_PRINT" --json string > build/phase3/rt/mini_string.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/phase3/rt/mini_string.json build/phase3/rt/mini_string.o \
  --rename lean_string_push=lean_string_push_cold \
  --rename lean_string_to_utf8=mini_string_to_utf8_borrowed
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --no-init --quiet \
  compile-file "$UNIML_DIR/Runtime/Utf8.lean" build/phase3/rt/mini_utf8.o

lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
  --setup ".lake/build/ir/SiloPlatform/Types.setup.json" \
  compile-file SiloPlatform/Types.lean build/phase3/rt/SiloPlatform_Types.o
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
  --setup ".lake/build/ir/SiloPlatform/StopOnBadIndex.setup.json" \
  compile-file SiloPlatform/StopOnBadIndex.lean build/phase3/rt/SiloPlatform_StopOnBadIndex.o

RT_OBJS=(
  build/phase3/rt/guest_hal.o
  build/phase3/rt/el2_init_rt.o
  build/phase3/rt/mini_rt.o
  build/phase3/rt/mini_alloc.o
  build/phase3/rt/mini_free.o
  build/phase3/rt/mini_array.o
  build/phase3/rt/mini_string.o
  build/phase3/rt/mini_hash.o
  build/phase3/rt/mini_utf8.o
  build/phase3/rt/SiloPlatform_Types.o
  build/phase3/rt/SiloPlatform_StopOnBadIndex.o
)

RADIO_ASM_FLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -fpie -mstrict-align -Oz
)

MEDIA_ASM_FLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -fpie -mstrict-align -O2 -march=armv8-a+simd
)

build_one_guest() {
  local name="$1"
  local dir="$2"
  local entry_lean="$3"
  local app_id="$4"
  local uses="$5"
  local neon_mode="$6"
  shift 6
  local lean_mods=("$@")

  local obj_dir="build/phase3/$name"
  local -a asm_flags
  if [ "$neon_mode" = "neon" ]; then
    asm_flags=("${MEDIA_ASM_FLAGS[@]}")
  else
    asm_flags=("${RADIO_ASM_FLAGS[@]}")
  fi

  echo "4[$name]. Compiling ZERO-C entry.S + ${entry_lean} + ${#lean_mods[@]} Lean modules via lean-silicon (0 C files!)..."
  "$CC" -c "${asm_flags[@]}" -o "$obj_dir/entry.o" "$dir/entry.S"
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --no-boxed --quiet compile-file "$dir/$entry_lean" "$obj_dir/entry_lean.o"

  local objs=(
    "$obj_dir/entry.o"
    "$obj_dir/entry_lean.o"
    "${RT_OBJS[@]}"
  )

  for rel in "${lean_mods[@]}"; do
    local base
    base="$(echo "$rel" | tr / _)"
    (cd "$ROOT_DIR/SiloGuestsRadioMedia" && lake env "$LEAN_SILICON" \
      --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
      --setup ".lake/build/ir/${rel}.setup.json" \
      compile-file "../SiloGuests/${rel}.lean" "$ROOT_DIR/${obj_dir}/${base}.o")
    objs+=("$obj_dir/${base}.o")
  done

  local elf_out="build/guest_${name}.elf"
  local bin_out="build/guest_${name}.bin"
  local img_out="build/guest_${name}.img"

  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections \
    -T "$dir/guest.ld" -o "$elf_out" "${objs[@]}"
  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections \
    --oformat binary -T "$dir/guest.ld" -o "$bin_out" "${objs[@]}"

  python3 - "$elf_out" "$bin_out" "$name" "$neon_mode" <<'PY'
import struct, sys, os

elf_p, bin_p, name, neon_mode = sys.argv[1:5]
data = open(elf_p, "rb").read()
assert data[:4] == b"\x7fELF" and data[4] == 2 and data[5] == 1, f"{elf_p}: not ELF64 LE"

e_phoff, e_shoff = struct.unpack_from("<QQ", data, 32)
e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHHHH", data, 54)

# 1. Audit W^X and 4 KiB alignment on all PT_LOAD segments
PT_LOAD = 1
PF_X, PF_W, PF_R = 1, 2, 4
load_segs = []
for i in range(e_phnum):
    p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from(
        "<IIQQQQQQ", data, e_phoff + i * e_phentsize
    )
    if p_type == PT_LOAD:
        if (p_flags & PF_W) and (p_flags & PF_X):
            sys.exit(f"{elf_p}: W^X violation on PT_LOAD[{i}] flags={p_flags:#x}")
        if (p_vaddr % 4096) != 0 or (p_offset % 4096) != 0:
            sys.exit(f"{elf_p}: PT_LOAD[{i}] not 4KiB aligned (vaddr={p_vaddr:#x}, off={p_offset:#x})")
        if p_align < 4096:
            sys.exit(f"{elf_p}: PT_LOAD[{i}] p_align={p_align} < 4096")
        load_segs.append((i, p_flags, p_vaddr, p_filesz, p_memsz))

if len(load_segs) < 2:
    sys.exit(f"{elf_p}: expected >=2 W^X PT_LOAD segments, got {len(load_segs)}")

# 2. Audit UNDEF == 0, non_1027 == 0, and BSS bounds
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
undef = []
syms = {}
for s in secs:
    if s[1] == 2:  # SHT_SYMTAB
        stro = secs[s[6]][4]
        strsz = secs[s[6]][5]
        strtab = data[stro:stro + strsz]
        for o in range(s[4], s[4] + s[5], s[9]):
            st_name, st_info, _, st_shndx, st_val, _ = struct.unpack_from("<IBBHQQ", data, o)
            if o > s[4] and st_name != 0:
                end = strtab.find(b"\x00", st_name)
                nm = strtab[st_name:end].decode("utf-8", "replace")
                if st_shndx == 0 and (st_info & 0xF) != 0:
                    if nm != "_GLOBAL_OFFSET_TABLE_":
                        undef.append(nm)
                elif st_shndx != 0:
                    syms[nm] = st_val

bss_end = syms.get("_el1_bss_end", 0)
data_start = syms.get("_el1_data_start", 0)
bss_cap = 0x180000 if name == "media" else 0x1E0000
if bss_end == 0 or bss_end >= bss_cap:
    sys.exit(f"{elf_p}: _el1_bss_end=0x{bss_end:x} exceeds limit 0x{bss_cap:x}")

rela_cnt = non_1027 = wx_bad_reloc = 0
for s in secs:
    if s[1] == 4:  # SHT_RELA
        for o in range(s[4], s[4] + s[5], 24):
            r_off, r_info, _ = struct.unpack_from("<QQq", data, o)
            rela_cnt += 1
            if (r_info & 0xFFFFFFFF) != 1027:
                non_1027 += 1
            if not (data_start <= r_off < bss_end):
                wx_bad_reloc += 1

bsz = os.path.getsize(bin_p)
seg_desc = ", ".join(
    f"seg{i}(flags={'R' if f&4 else ''}{'W' if f&2 else ''}{'X' if f&1 else ''},va=0x{v:x},fsz=0x{fs:x},msz=0x{ms:x})"
    for i, f, v, fs, ms in load_segs
)
print(
    f"   Audit[ZERO-C,{name}]: C_FILES=0 UNDEF={len(undef)} rela={rela_cnt} non_1027={non_1027} "
    f"wx_bad_reloc={wx_bad_reloc} bss_end=0x{bss_end:x} bin={bsz:,} B | {seg_desc}"
)
if undef:
    sys.exit(f"{elf_p}: UNDEF symbols: {undef}")
if non_1027 != 0 or wx_bad_reloc != 0:
    sys.exit(f"{elf_p}: relocation audit failed (non_1027={non_1027}, wx_bad_reloc={wx_bad_reloc})")
PY

  if [ "$neon_mode" = "neon" ]; then
    "$OBJDUMP" -d "$elf_out" | grep -E "\b(tbl|st4|uaddlv|umull)\b" | head -n 5 || {
      echo "ERROR: $elf_out missing expected NEON instructions!" >&2
      exit 1
    }
  fi

  python3 tools/pack_silo_el1.py \
    --bin "$bin_out" \
    --elf "$elf_out" \
    --out "$img_out" \
    --app-id "$app_id" \
    --uses "$uses" \
    --max-bytes 2097152

  python3 - "$img_out" "$app_id" <<'PY'
import struct, sys

img_p, exp_app = sys.argv[1:3]
blob = open(img_p, "rb").read()
magic, plen, fhash, tag, man_off, man_len, wx_mag, wx_rx, wx_ro, wx_rw = struct.unpack_from("<QQQQIIIIII", blob, 0)
assert magic == 0x46314C454F4C4953, f"bad SILOEL1F magic: {magic:#x}"
assert wx_mag == 0x58574C53 and wx_rx > 0 and wx_rx <= wx_ro <= wx_rw, f"bad SLWX: 0x{wx_mag:x}"
assert (wx_rx & 0xFFF) == 0 and (wx_ro & 0xFFF) == 0 and (wx_rw & 0xFFF) == 0, "unaligned SLWX"
payload = blob[64:]
assert len(payload) == plen
h = 14695981039346656037
for b in payload:
    h = ((h ^ b) * 1099511628211) & 0xFFFFFFFFFFFFFFFF
assert h == fhash, f"FNV1a mismatch: {h:#x} != {fhash:#x}"
assert man_len >= 32 and man_off + man_len == plen
man = payload[man_off:man_off + man_len]
assert man[:8] == b"SLMN0001", "bad SLMN0001 magic"
ver, tot, cap_mask64, flags, app_len, tlv_cnt = struct.unpack_from("<IIQIHH", man, 8)
assert ver == 1 and tot == man_len
pos = 32
app_seen = None
uses_seen = []
for _ in range(tlv_cnt):
    ty, tlen = struct.unpack_from("<HH", man, pos)
    val = man[pos + 4:pos + 4 + tlen].decode("utf-8")
    pos += 4 + tlen
    if ty == 1:
        app_seen = val
    elif ty == 2:
        uses_seen.append(val)
assert pos == tot and app_seen == exp_app, f"app mismatch {app_seen} != {exp_app}"
print(f"   Manifest[{img_p}]: app={app_seen} capMask64=0x{cap_mask64:x} uses={uses_seen} SLWX=OK fnv1a=OK")
PY
}

build_one_guest \
  wifi \
  "$ROOT_DIR/el1_guests/wifi" \
  "WifiEntry.lean" \
  "dev.silo.driver.wifi" \
  "key,random.bytes,clock.now" \
  "no-neon" \
  "RadioGuest/WifiWpaGuest" \
  "RadioGuest/WifiCtrlGuest"

build_one_guest \
  modem \
  "$ROOT_DIR/el1_guests/modem" \
  "ModemEntry.lean" \
  "dev.silo.driver.modem" \
  "random.bytes,clock.now" \
  "no-neon" \
  "RadioGuest/ModemFsGuest" \
  "RadioGuest/ModemCtrlGuest"

build_one_guest \
  media \
  "$ROOT_DIR/el1_guests/media" \
  "MediaEntry.lean" \
  "dev.silo.media" \
  "camera.*,fb.flip,clock.now" \
  "neon" \
  "MediaGuest/CameraSensorGuest" \
  "MediaGuest/CameraDebayerGuest" \
  "MediaGuest/Main"

echo "ALL PHASE 3 ZERO-C GUEST IMAGES BUILT & AUDITED (0 C FILES)!"
