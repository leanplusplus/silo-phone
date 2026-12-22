#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
mkdir -p build

TOOLCHAIN="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
CC="$TOOLCHAIN/bin/clang"
ln -sf "$TOOLCHAIN/bin/ld64.lld" build/ld.lld
LD="build/ld.lld"
LN_FB_DIR="${LN_FB_DIR:-$HOME/code/leannative-journey-v2/framework/native/fb}"

EL1_FB_CFLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -isystem "$TOOLCHAIN/include/clang"
  -O2 -ffp-contract=off -std=c99 -fpie -fno-stack-protector
  -mstrict-align -fdata-sections -ffunction-sections
)

echo "Building shared PIE EL1 entry + FramebufferShell objects..."
"$CC" -c "${EL1_FB_CFLAGS[@]}" -o build/pixel_el1_fb_entry.o el1_fb/pixel_el1_fb_entry.S
"$CC" -c "${EL1_FB_CFLAGS[@]}" -I "$LN_FB_DIR" -Wall -Wextra -Werror -o build/pixel_el1_ln_ttf.o "$LN_FB_DIR/ln_ttf.c"
"$CC" -c "${EL1_FB_CFLAGS[@]}" -I "$LN_FB_DIR" -Wall -Wextra -Werror -o build/pixel_el1_ln_fb_core.o "$LN_FB_DIR/ln_fb_core.c"

build_el1_app() {
  local mode_num="$1"
  local base_name="$2"
  local app_id="$3"
  local uses="$4"
  local tag="$5"

  echo "Building $app_id (SILO_APP_MODE=$mode_num -> build/${base_name}.img)..."
  "$CC" -c "${EL1_FB_CFLAGS[@]}" -DSILO_APP_MODE="$mode_num" \
    -I el1_fb -I build -I "$LN_FB_DIR" -Wall -Wextra -Werror \
    -o "build/${base_name}.o" el1_fb/pixel_el1_fb.c

  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections -T el1_fb/pixel_el1_fb.ld \
    -o "build/${base_name}.elf" \
    build/pixel_el1_fb_entry.o "build/${base_name}.o" build/pixel_el1_ln_ttf.o build/pixel_el1_ln_fb_core.o

  python3 - "build/${base_name}.elf" "$base_name" <<'PY'
import struct, sys
elf_path, base_name = sys.argv[1], sys.argv[2]
data = open(elf_path, "rb").read()
assert data[:4] == b"\x7fELF" and data[4] == 2 and data[5] == 1, "bad ELF64 LE"
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum = struct.unpack_from("<HH", data, 58)
undef = []
rela_cnt = 0
bad_rel = []
for i in range(e_shnum):
    off = e_shoff + i * e_shentsize
    sh_name, sh_type, _, _, sh_off, sh_sz, sh_link, _, _, sh_entsize = struct.unpack_from("<IIQQQQIIQQ", data, off)
    if sh_type == 2:  # SHT_SYMTAB
        sym_off, sym_sz, str_idx = sh_off, sh_sz, sh_link
        stro = e_shoff + str_idx * e_shentsize
        str_off, str_sz = struct.unpack_from("<QQ", data, stro + 24)
        strtab = data[str_off:str_off + str_sz]
        for j in range(0, sym_sz, 24):
            st_name, st_info, _, st_shndx, st_val, _ = struct.unpack_from("<IBBHQQ", data, sym_off + j)
            if j > 0 and st_shndx == 0 and (st_info & 0xF) != 0:
                end = strtab.find(b"\x00", st_name)
                undef.append(strtab[st_name:end].decode("utf-8", "replace"))
    elif sh_type == 4:  # SHT_RELA
        for j in range(0, sh_sz, 24):
            _, r_info, _ = struct.unpack_from("<QQq", data, sh_off + j)
            rtype = r_info & 0xFFFFFFFF
            rela_cnt += 1
            if rtype != 1027:
                bad_rel.append(rtype)
print(f"EL1 {base_name} ELF check: UNDEF={len(undef)} rela_count={rela_cnt} non_1027={len(bad_rel)}")
if undef or bad_rel:
    sys.stderr.write(f"ERROR: EL1 {base_name} ELF failed check: undef={undef} bad_rel={bad_rel}\n")
    sys.exit(1)
PY

  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary -T el1_fb/pixel_el1_fb.ld \
    -o "build/${base_name}.bin" \
    build/pixel_el1_fb_entry.o "build/${base_name}.o" build/pixel_el1_ln_ttf.o build/pixel_el1_ln_fb_core.o

  local pack_args=(
    --bin "build/${base_name}.bin"
    --out "build/${base_name}.img"
    --app-id "$app_id"
    --uses "$uses"
    --max-bytes 2097152
  )
  if [ -n "$tag" ]; then
    pack_args+=(--tag "$tag")
  fi
  python3 tools/pack_silo_el1.py "${pack_args[@]}"
}

build_el1_app 0 pixel_el1_fb dev.silo.launcher "clock.*,fb.flip" ""
build_el1_app 1 phone_el1    dev.silo.phone    "audio.*,clock.*,fb.flip" "SPHONE01"
build_el1_app 2 beeper_el1   dev.silo.beeper   "http.*,keychain.*,clock.*,fb.flip" "BEEPER01"
build_el1_app 3 vault_el1    dev.silo.vault    "clock.*,fb.flip" "SVAULT01"
build_el1_app 4 settings_el1 dev.silo.settings "ble.*,clock.*,fb.flip" "SSETT001"
