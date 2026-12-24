#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
CC="$LLVM_TC/bin/clang"
LD="build/ld.lld"
LEAN_SILICON="${LEAN_SILICON:-$(cd "$ROOT_DIR/.." && pwd)/lean-silicon/.lake/build/bin/lean-silicon}"
UNIML_DIR="${UNIML_DIR:-$(cd "$ROOT_DIR/.." && pwd)/port-4pr-stack/uniml}"
MINI_PRINT="${MINI_PRINT:-$UNIML_DIR/.lake/build/bin/mini-print}"

mkdir -p build/el1_lean
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"

if [ ! -x "$LEAN_SILICON" ]; then
  echo "build_el1_lean.sh: missing lean-silicon at $LEAN_SILICON" >&2
  exit 1
fi
if [ ! -x "$MINI_PRINT" ]; then
  echo "build_el1_lean.sh: missing mini-print at $MINI_PRINT" >&2
  exit 1
fi

echo "1. Building SiloEl1 via Lake (leanplusplus/lean4:v4.38.0-lnpp.3)..."
lake build SiloEl1

echo "2. Compiling ZERO-C EL1 runtime (el1_entry.S + El1NativeHal + El2InitRt + MiniRt + Mini)..."
"$CC" -c --target=aarch64-unknown-none-elf -ffreestanding -nostdinc \
  -fpie -mstrict-align -Oz -o build/el1_lean/el1_entry.o el1_lean/el1_entry.S

lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file el1_lean/El1NativeHal.lean build/el1_lean/el1_native_hal.o
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file el2/El2InitRt.lean build/el1_lean/el1_init_rt.o
MINI_RT_EXCLUDE="lean_byte_array_copy_slice,lean_byte_array_push,lean_copy_sarray_nonlinear,lean_dec_ref_cold,lean_initialize_runtime_module,lean_internal_panic_out_of_memory,lean_internal_panic_overflow,lean_internal_panic_unreachable,lean_mk_string_unchecked,lean_sarray_eq_cold,lean_string_append,lean_string_eq_cold,lean_string_mk,lean_string_to_utf8"
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  emit-mini-rt --small-nat --exclude "$MINI_RT_EXCLUDE" build/el1_lean/mini_rt.o

"$MINI_PRINT" --json alloc > build/el1_lean/mini_alloc.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/el1_lean/mini_alloc.json build/el1_lean/mini_alloc.o \
  --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free
for part in free array hash; do
  "$MINI_PRINT" --json "$part" > "build/el1_lean/mini_${part}.json"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini "build/el1_lean/mini_${part}.json" "build/el1_lean/mini_${part}.o"
done
"$MINI_PRINT" --json string > build/el1_lean/mini_string.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/el1_lean/mini_string.json build/el1_lean/mini_string.o \
  --rename lean_string_push=lean_string_push_cold \
  --rename lean_string_to_utf8=mini_string_to_utf8_borrowed
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --no-init --quiet \
  compile-file "$UNIML_DIR/Runtime/Utf8.lean" build/el1_lean/mini_utf8.o

echo "3. Compiling all 10 SiloEl1 Lean modules natively with lean-silicon (0 C files!)..."
for rel in SiloEl1/Hal SiloEl1/FontAtlas SiloEl1/Fb SiloEl1/WireRender SiloEl1/SelfTest SiloEl1/Launcher SiloEl1/Phone SiloEl1/Beeper SiloEl1/Vault SiloEl1/Settings; do
  base="$(echo "$rel" | tr / _)"
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
    --setup ".lake/build/ir/${rel}.setup.json" compile-file "${rel}.lean" "build/el1_lean/${base}.o"
done

RT_OBJS=(
  build/el1_lean/el1_entry.o
  build/el1_lean/el1_native_hal.o
  build/el1_lean/el1_init_rt.o
  build/el1_lean/mini_rt.o
  build/el1_lean/mini_alloc.o
  build/el1_lean/mini_free.o
  build/el1_lean/mini_array.o
  build/el1_lean/mini_string.o
  build/el1_lean/mini_hash.o
  build/el1_lean/mini_utf8.o
  build/el1_lean/SiloEl1_Hal.o
  build/el1_lean/SiloEl1_FontAtlas.o
  build/el1_lean/SiloEl1_Fb.o
  build/el1_lean/SiloEl1_WireRender.o
  build/el1_lean/SiloEl1_SelfTest.o
)

build_zero_c_app() {
  local mod_name="$1"
  local base_name="$2"
  local app_id="$3"
  local uses="$4"
  local tag="$5"

  local app_obj="build/el1_lean/SiloEl1_${mod_name}.o"
  local init_sym="initialize_silo_SiloEl1_${mod_name}"

  echo "4. Linking ZERO-C PIE EL1 app $app_id -> build/${base_name}.img..."
  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections \
    --defsym="initialize_silo_SiloEl1_App=${init_sym}" \
    -T el1_fb/pixel_el1_fb.ld \
    -o "build/${base_name}.elf" "${RT_OBJS[@]}" "$app_obj"

  python3 - "build/${base_name}.elf" "$base_name" <<'PY'
import struct, sys
elf_path, base_name = sys.argv[1], sys.argv[2]
data = open(elf_path, "rb").read()
assert data[:4] == b"\x7fELF" and data[4] == 2 and data[5] == 1, "bad ELF64 LE"
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
undef = []
rela_cnt = 0
bad_rel = []
max_end = 0
for s in secs:
    sh_name, sh_type, sh_flags, sh_addr, sh_off, sh_sz, sh_link, _, _, _ = s
    if sh_flags & 2:
        max_end = max(max_end, sh_addr + sh_sz)
    if sh_type == 2:
        str_off = secs[sh_link][4]
        for j in range(0, sh_sz, 24):
            st_name, st_info, _, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", data, sh_off + j)
            if j > 0 and st_shndx == 0 and (st_info & 0xF) != 0:
                end = data.index(b"\x00", str_off + st_name)
                undef.append(data[str_off + st_name:end].decode("utf-8", "replace"))
    elif sh_type == 4:
        for j in range(0, sh_sz, 24):
            _, r_info, _ = struct.unpack_from("<QQq", data, sh_off + j)
            rela_cnt += 1
            if (r_info & 0xFFFFFFFF) != 1027:
                bad_rel.append(r_info & 0xFFFFFFFF)
print(f"ZERO-C EL1 {base_name} ELF: UNDEF={len(undef)} rela={rela_cnt} non_1027={len(bad_rel)} max_end=0x{max_end:x}")
if undef or bad_rel or max_end >= 0x200000:
    sys.stderr.write(f"ERROR: EL1 {base_name} check failed: undef={undef} bad_rel={bad_rel} max_end=0x{max_end:x}\n")
    sys.exit(1)
PY

  "$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary \
    --defsym="initialize_silo_SiloEl1_App=${init_sym}" \
    -T el1_fb/pixel_el1_fb.ld \
    -o "build/${base_name}.bin" "${RT_OBJS[@]}" "$app_obj"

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

build_zero_c_app Launcher pixel_el1_fb dev.silo.launcher "clock.*,fb.flip" ""
build_zero_c_app Phone    phone_el1    dev.silo.phone    "audio.*,clock.*,fb.flip" "SPHONE01"
build_zero_c_app Beeper   beeper_el1   dev.silo.beeper   "http.*,keychain.*,clock.*,fb.flip" "BEEPER01"
build_zero_c_app Vault    vault_el1    dev.silo.vault    "clock.*,fb.flip" "SVAULT01"
build_zero_c_app Settings settings_el1 dev.silo.settings "ble.*,clock.*,fb.flip" "SSETT001"
