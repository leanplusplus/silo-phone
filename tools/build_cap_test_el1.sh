#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
mkdir -p build

TOOLCHAIN="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
CC="$TOOLCHAIN/bin/clang"
ln -sf "$TOOLCHAIN/bin/ld64.lld" build/ld.lld
LD="build/ld.lld"

CFLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -isystem "$TOOLCHAIN/include/clang"
  -O2 -ffp-contract=off -std=c99 -fpie -fno-stack-protector
  -mstrict-align -mgeneral-regs-only -fno-vectorize -fno-slp-vectorize -fdata-sections -ffunction-sections
)

"$CC" -c "${CFLAGS[@]}" -o build/cap_test_entry.o el1_cap_test/cap_test_entry.S
"$CC" -c "${CFLAGS[@]}" -Wall -Wextra -Werror -o build/cap_test_main.o el1_cap_test/cap_test_main.c

"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections -T el1_cap_test/cap_test.ld \
  -o build/cap_test_el1.elf \
  build/cap_test_entry.o build/cap_test_main.o

python3 - <<'PY'
import struct, sys
data = open("build/cap_test_el1.elf", "rb").read()
assert data[:4] == b"\x7fELF" and data[4] == 2 and data[5] == 1
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum = struct.unpack_from("<HH", data, 58)
undef, bad_rel, rela_cnt = [], [], 0
for i in range(e_shnum):
    off = e_shoff + i * e_shentsize
    _, sh_type, _, _, sh_off, sh_sz, sh_link, _, _, _ = struct.unpack_from("<IIQQQQIIQQ", data, off)
    if sh_type == 2:
        stro = e_shoff + sh_link * e_shentsize
        str_off, str_sz = struct.unpack_from("<QQ", data, stro + 24)
        strtab = data[str_off:str_off + str_sz]
        for j in range(0, sh_sz, 24):
            st_name, st_info, _, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", data, sh_off + j)
            if j > 0 and st_shndx == 0 and (st_info & 0xF) != 0:
                end = strtab.find(b"\x00", st_name)
                undef.append(strtab[st_name:end].decode("utf-8", "replace"))
    elif sh_type == 4:
        for j in range(0, sh_sz, 24):
            _, r_info, _ = struct.unpack_from("<QQq", data, sh_off + j)
            rela_cnt += 1
            if (r_info & 0xFFFFFFFF) != 1027:
                bad_rel.append(r_info & 0xFFFFFFFF)
print(f"CAP_TEST EL1 ELF check: UNDEF={len(undef)} rela_count={rela_cnt} non_1027={len(bad_rel)}")
if undef or bad_rel:
    sys.exit(1)
PY

"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary -T el1_cap_test/cap_test.ld \
  -o build/cap_test_el1.bin \
  build/cap_test_entry.o build/cap_test_main.o

python3 tools/pack_silo_el1.py \
  --bin build/cap_test_el1.bin \
  --out build/cap_test_el1.img \
  --app-id test.silo.alpha \
  --uses "key.*,keychain.*,random.bytes,clock.*,audio.*,camera.*,ble.*,fb.flip" \
  --max-bytes 2097152
