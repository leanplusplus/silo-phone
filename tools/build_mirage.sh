#!/usr/bin/env bash
set -euo pipefail

APP="${1:-}"
if [ -z "$APP" ]; then
  echo "Usage: $0 <HelloMirage|DnsHttpClient>" >&2
  exit 1
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
CC="$LLVM_TC/bin/clang"
LD="build/ld.lld"
mkdir -p build/mirage
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"

LN_DIR="${LN_DIR:-$HOME/code/leannative-journey-v2}"
LN_UK_DIR="${LN_UK_DIR:-$LN_DIR/framework/native/unikernel}"

case "$APP" in
  HelloMirage)
    INIT_SYM="initialize_silo_SiloMirage_HelloMirage"
    MAIN_SYM="silo_hello_main"
    MOD_CS=(
      ".lake/build/ir/SiloPlatform/Types.c"
      ".lake/build/ir/SiloMirage/El1Runtime.c"
      ".lake/build/ir/SiloMirage/HelloMirage.c"
    )
    ;;
  DnsHttpClient)
    INIT_SYM="initialize_silo_SiloMirage_DnsHttpClient"
    MAIN_SYM="silo_dns_http_main"
    MOD_CS=(
      ".lake/build/ir/SiloPlatform/Types.c"
      ".lake/build/ir/SiloMirage/El1Runtime.c"
      ".lake/build/ir/SiloMirage/NetStack.c"
      ".lake/build/ir/SiloMirage/DnsHttpClient.c"
    )
    ;;
  *)
    echo "Unknown SiloMirage app: $APP" >&2
    exit 1
    ;;
esac

echo "1. Building SiloPlatform + SiloMirage via Lake (leanplusplus/lean4:v4.38.0-lnpp.3)..."
lake build SiloPlatform SiloMirage

GLUE_C="build/mirage/${APP}_glue.c"
cat > "$GLUE_C" <<EOF
#include "lean/lean.h"
extern lean_object * ${INIT_SYM}(uint8_t builtin);
extern uint64_t      ${MAIN_SYM}(void);
LEAN_EXPORT lean_object * mirage_lean_init(uint8_t builtin) { return ${INIT_SYM}(builtin); }
LEAN_EXPORT uint64_t      mirage_main(void) { return ${MAIN_SYM}(); }
EOF

CFLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -isystem "$LLVM_TC/include/clang"
  -Oz -ffp-contract=off -std=c99
  -fpie -fvisibility=hidden -fno-stack-protector
  -mstrict-align -mgeneral-regs-only -fdata-sections -ffunction-sections
  -fno-vectorize -fno-slp-vectorize
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR"
)

echo "2. Compiling MirageOS EL1 runtime + Lean C IR ($APP)..."
"$CC" -c "${CFLAGS[@]}" -o build/mirage/ln_mirage_entry.o "$LN_UK_DIR/ln_mirage_entry.S"
"$CC" -c "${CFLAGS[@]}" -Wall -Wextra -Werror -o build/mirage/ln_unikernel_rt.o "$LN_UK_DIR/ln_unikernel_rt.c"
"$CC" -c "${CFLAGS[@]}" -Wall -Wextra -Werror -o build/mirage/ln_mirage_shim.o "$LN_UK_DIR/ln_mirage_shim.c"
"$CC" -c "${CFLAGS[@]}" -Wall -Wextra -Werror -o "build/mirage/${APP}_glue.o" "$GLUE_C"

OBJS=(
  build/mirage/ln_mirage_entry.o
  build/mirage/ln_mirage_shim.o
  build/mirage/ln_unikernel_rt.o
  "build/mirage/${APP}_glue.o"
)
for cfile in "${MOD_CS[@]}"; do
  base="$(echo "$cfile" | sed 's|.lake/build/ir/||; s|/|_|g; s|\.c$||')"
  "$CC" -c "${CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w -o "build/mirage/${base}.o" "$cfile"
  OBJS+=("build/mirage/${base}.o")
done

ELF_OUT="build/mirage_${APP}.elf"
BIN_OUT="build/mirage_${APP}.bin"
IMG_OUT="build/mirage_${APP}.img"

"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --icf=all \
  -T "$LN_UK_DIR/ln_mirage.ld" -o "$ELF_OUT" "${OBJS[@]}"
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --icf=all \
  --oformat binary -T "$LN_UK_DIR/ln_mirage.ld" -o "$BIN_OUT" "${OBJS[@]}"

python3 - "$ELF_OUT" "$BIN_OUT" <<'PY'
import struct, sys, os
elf_p, bin_p = sys.argv[1], sys.argv[2]
data = open(elf_p, "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
undef = 0
for s in secs:
    if s[1] == 2:
        for o in range(s[4], s[4] + s[5], s[9]):
            st_name, _, _, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", data, o)
            if st_shndx == 0 and st_name != 0:
                undef += 1
rela_cnt = non_1027 = 0
for s in secs:
    if s[1] == 4:
        for o in range(s[4], s[4] + s[5], 24):
            _, r_info, _ = struct.unpack_from("<QQq", data, o)
            rela_cnt += 1
            if (r_info & 0xffffffff) != 1027:
                non_1027 += 1
bsz = os.path.getsize(bin_p)
print(f"3. Audit ({bin_p}): UNDEF={undef} rela={rela_cnt} non_1027={non_1027} size={bsz:,} B ({bsz/1024:.2f} KiB)")
if undef != 0 or non_1027 != 0:
    sys.exit("Mirage ELF audit failed!")
PY

python3 mkbootv4.py --wrap-el1-fb "$BIN_OUT" "$IMG_OUT"
