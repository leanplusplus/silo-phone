#!/usr/bin/env bash
# Builds Silo x86_64 UEFI Unikernel for Netgate 6100 (Intel Atom C3558 Denverton)
# Emits:
#   build/netgate6100/EFI/BOOT/BOOTX64.EFI  (PE32+ EFI_APPLICATION, MS x64 ABI)
#   build/netgate6100/silo-netgate6100-usb.img (40 MiB GPT+FAT32 bootable USB image)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

if [ -z "${STACK_TC:-}" ]; then
  for tc_cand in \
    "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.5" \
    "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3" \
    "$HOME/.elan/toolchains/lean4-stack-v4"; do
    if [ -d "$tc_cand" ]; then
      STACK_TC="$tc_cand"
      break
    fi
  done
  STACK_TC="${STACK_TC:-$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.5}"
fi
CC="$STACK_TC/bin/clang"
if [ -x "$STACK_TC/bin/ld64.lld" ]; then
  LD="$STACK_TC/bin/ld64.lld"
elif [ -x "$STACK_TC/bin/lld" ]; then
  LD="$STACK_TC/bin/lld"
else
  LD="$(command -v lld)"
fi
LN_DIR="${LN_DIR:-$HOME/code/leannative-journey-v2}"
LN_UK_DIR="${LN_UK_DIR:-$LN_DIR/framework/native/unikernel}"

OBJ_DIR="build/netgate6100/obj"
OUT_EFI="build/netgate6100/EFI/BOOT/BOOTX64.EFI"
OUT_IMG="build/netgate6100/silo-netgate6100-usb.img"
OUT_INST_IMG="build/netgate6100/silo-netgate6100-installer-usb.img"
mkdir -p "$OBJ_DIR" "$(dirname "$OUT_EFI")"

echo "1. Building SiloNet + SiloApps + SiloX86 via Lake..."
if [ -n "${LAKE_TOOLCHAIN:-}" ]; then
  elan run "$LAKE_TOOLCHAIN" lake build SiloNet SiloApps SiloX86
else
  lake build SiloNet SiloApps SiloX86
fi

CFLAGS=(
  --target=x86_64-unknown-windows
  -ffreestanding -nostdinc
  -isystem "$STACK_TC/include/clang"
  -march=goldmont
  -mno-red-zone -mno-sse -mno-mmx -mno-sse2
  -mno-stack-arg-probe -fno-stack-protector
  -ffp-contract=off -std=c99
  -ffunction-sections -fdata-sections
  -fno-vectorize -fno-slp-vectorize
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR"
)

echo "2. Compiling x86_64 UEFI loader + freestanding Lean runtime..."
"$CC" "${CFLAGS[@]}" -O2 -Wall -Wextra -Werror -c x86_uefi/uefi_boot.c -o "$OBJ_DIR/uefi_boot.o"
"$CC" "${CFLAGS[@]}" -Oz -Wall -Wextra -Werror -Dlean_string_to_utf8=ln_uk_lean_string_to_utf8_borrowed -c "$LN_UK_DIR/ln_unikernel_rt.c" -o "$OBJ_DIR/ln_unikernel_rt.o"
"$CC" "${CFLAGS[@]}" -Oz -Wall -Wextra -Werror -I el2 -c x86_uefi/lean_rt_compat.c -o "$OBJ_DIR/lean_rt_compat.o"

OBJS=("$OBJ_DIR/uefi_boot.o" "$OBJ_DIR/ln_unikernel_rt.o" "$OBJ_DIR/lean_rt_compat.o")

MOD_CS=(
  ".lake/build/ir/Secp/Bytes.c"
  ".lake/build/ir/Secp/Sha256.c"
  ".lake/build/ir/SecpCt/Word.c"
  ".lake/build/ir/SecpCt/Field.c"
  ".lake/build/ir/SecpCt/Scalar.c"
  ".lake/build/ir/SecpCt/Point.c"
  ".lake/build/ir/SecpCt/SecretOps.c"
  ".lake/build/ir/SecpCt/SecretLadderSteps.c"
  ".lake/build/ir/SecpCt/SecretLadder.c"
  ".lake/build/ir/SecpCt/Sha256Words.c"
  ".lake/build/ir/SecpCt/SecretShaSteps.c"
  ".lake/build/ir/SecpCt/SecretSha.c"
  ".lake/build/ir/SecpCt/SecretNonce.c"
  ".lake/build/ir/SecpCt/Schnorr.c"
  ".lake/build/ir/SecpCt/Keys.c"
  ".lake/build/ir/SiloNet/Packet.c"
  ".lake/build/ir/SiloNet/Bip340Auth.c"
  ".lake/build/ir/SiloNet/Sha256Slice.c"
  ".lake/build/ir/SiloNet/Crossbar.c"
  ".lake/build/ir/SiloNet/Goldilocks.c"
  ".lake/build/ir/SiloNet/WhirZkp.c"
  ".lake/build/ir/SiloNet/TripleRatchetZkp.c"
  ".lake/build/ir/SiloNet/ManifestV2.c"
  ".lake/build/ir/SiloNet/Sdv2Auth.c"
  ".lake/build/ir/SiloApps/Manifests.c"
  ".lake/build/ir/SiloApps/DnsApp.c"
  ".lake/build/ir/SiloApps/UptimeApp.c"
  ".lake/build/ir/SiloApps/RatchetApp.c"
  ".lake/build/ir/SiloApps/Runtime.c"
  ".lake/build/ir/SiloX86/Hal.c"
  ".lake/build/ir/SiloX86/Pci.c"
  ".lake/build/ir/SiloX86/Watchdog.c"
  ".lake/build/ir/SiloX86/IntelNic.c"
  ".lake/build/ir/SiloX86/BlockDev.c"
  ".lake/build/ir/SiloX86/Nat44.c"
  ".lake/build/ir/SiloX86/DnsProxy.c"
  ".lake/build/ir/SiloX86/WanProbe.c"
  ".lake/build/ir/SiloX86/Router.c"
  ".lake/build/ir/SiloX86/NetControl.c"
  ".lake/build/ir/SiloX86/Core.c"
)

echo "3. Compiling ${#MOD_CS[@]} Lean IR modules for x86_64-unknown-windows (goldmont)..."
for cfile in "${MOD_CS[@]}"; do
  base="$(echo "$cfile" | sed 's|.lake/build/ir/||; s|/|_|g; s|\.c$||')"
  case "$cfile" in
    .lake/build/ir/SecpCt/*|*Sha256Slice.c|*IntelNic.c|*BlockDev.c|*Nat44.c|*Router.c|*NetControl.c) opt="-O2" ;;
    *) opt="-Oz" ;;
  esac
  "$CC" "${CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h "$opt" -DNDEBUG -w -c "$cfile" -o "$OBJ_DIR/${base}.o"
  OBJS+=("$OBJ_DIR/${base}.o")
done

echo "4. Linking PE32+ EFI_APPLICATION via lld-link..."
"$LD" -flavor link \
  /subsystem:efi_application \
  /entry:efi_main \
  /nodefaultlib \
  /opt:ref \
  /opt:icf \
  /out:"$OUT_EFI" \
  "${OBJS[@]}"

echo "5. Auditing PE32+ EFI_APPLICATION header..."
python3 - "$OUT_EFI" <<'PY'
import struct, sys
path = sys.argv[1]
data = open(path, "rb").read()
assert data[:2] == b"MZ", "Missing MZ signature"
pe_off, = struct.unpack_from("<I", data, 0x3C)
assert data[pe_off:pe_off+4] == b"PE\x00\x00", "Missing PE signature"
machine, nsec = struct.unpack_from("<HH", data, pe_off + 4)
opt_off = pe_off + 24
magic, = struct.unpack_from("<H", data, opt_off)
entry_rva, = struct.unpack_from("<I", data, opt_off + 16)
subsystem, = struct.unpack_from("<H", data, opt_off + 68)
assert machine == 0x8664, f"Expected AMD64 0x8664, got 0x{machine:04x}"
assert magic == 0x020B, f"Expected PE32+ 0x020B, got 0x{magic:04x}"
assert subsystem == 10, f"Expected EFI_APPLICATION (10), got {subsystem}"
print(f"   PE32+ OK: machine=0x{machine:04x} magic=0x{magic:04x} subsystem={subsystem} (EFI_APPLICATION) sections={nsec} entry_rva=0x{entry_rva:x} size={len(data):,} B")
PY

echo "6. Packing GPT+FAT32 UEFI USB images (live + dual-boot installer)..."
python3 tools/mk_uefi_usb.py "$OUT_EFI" "$OUT_IMG"
python3 tools/mk_uefi_usb.py --install-flag "$OUT_EFI" "$OUT_INST_IMG"
echo "=== NETGATE 6100 BUILD READY ==="
ls -lh "$OUT_EFI" "$OUT_IMG" "$OUT_INST_IMG"
