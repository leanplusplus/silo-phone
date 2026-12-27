#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# QEMU test of the vault's Bitcoin signer, from the finger to the signed transaction: the image that ships, the real
# Winnow app, and an app with bad intentions. Needs tools/build_winnow_el1.sh and tools/build_el2.sh with LEAN_SILICON
# to have run. What is checked is in tools/btc_wallet_test.py; `tools/test_btc_wallet.sh NAME` runs one part of it.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
CC="$LLVM_TC/bin/clang"
LD="$ROOT_DIR/build/ld.lld"
OUT="build/wallettest"
mkdir -p "$OUT"
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"
: "${LEAN_SILICON:?set LEAN_SILICON to the lean-silicon v0.2.2 binary}"
for f in build/silo-lean-el2.Image build/el2/SiloEl2_Core.o build/winnow_el1.img build/winnow_el1.elf; do
  [[ -f "$f" ]] || { echo "test_btc_wallet.sh: missing $f (run tools/build_winnow_el1.sh and tools/build_el2.sh first)" >&2; exit 2; }
done

# The app with bad intentions, once under Winnow's name and once under another one that asks for the same rights
"$CC" -c --target=aarch64-unknown-none-elf -o "$OUT/guest.o" tools/wallet_test_guest.S
"$LD" -pie -nostdlib --no-dynamic-linker --oformat binary -e _el1_start -Ttext=0 -o "$OUT/guest.bin" "$OUT/guest.o"
python3 tools/pack_silo_el1.py --bin "$OUT/guest.bin" --out "$OUT/as_winnow.img" --tag WINNOW01 \
  --app-id com.btcswift.app --uses "bitcoin.*,keychain.*,http.*"
python3 tools/pack_silo_el1.py --bin "$OUT/guest.bin" --out "$OUT/as_other.img" --tag WINNOW01 \
  --app-id test.silo.alpha --uses "bitcoin.*,keychain.*"

# The same EL2 with a disk in QEMU's memory: the shim comes first, so its definitions replace the hardware ones.
lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
  --mod-name wallet_test_shim compile-file tools/wallet_test_shim.lean "$OUT/shim.o"
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --allow-multiple-definition --oformat binary -T pixel.ld \
  -o "$OUT/with_flash.Image" "$OUT/shim.o" build/el2/pixel_boot.o build/el2/el2_init_rt.o build/el2/el2_native_hal.o \
  build/el2/mini_*.o build/el2/SiloPlatform_Types.o build/el2/Secp_*.o build/el2/SecpCt_*.o build/el2/SiloEl2_*.o

exec python3 tools/btc_wallet_test.py "$@"
