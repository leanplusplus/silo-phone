#!/usr/bin/env bash
# Builds Silo EL2 for Banana Pi BPI-R4 (MediaTek MT7988A + MT7996 Wi-Fi 7)
# Emits:
#   build/silo-bpi-r4.elf   (ARM64 PIE ELF64, audited with lean-bincheck --isa arm64 --sail --strict)
#   build/silo-bpi-r4.Image (standard 64-byte ARM64 U-Boot booti Image)
#   build/silo-bpi-r4.itb   (U-Boot FIT image compiled via dtc for TFTP/SD/eMMC boot)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

USE_ARMV80=0
EXTRA_ARGS=()
for arg in "$@"; do
  if [ "$arg" = "--armv80" ]; then
    USE_ARMV80=1
  else
    EXTRA_ARGS+=("$arg")
  fi
done

# Auto-detect lean-silicon v0.2.2 and uniml mini-print unless --armv80 (Cortex-A73 no-LSE) is requested
if [ "$USE_ARMV80" = "1" ]; then
  unset LEAN_SILICON
  export SKIP_BINCHECK=1
elif [ -z "${LEAN_SILICON:-}" ]; then
  CAND="$HOME/.gemini/antigravity/scratch/silicon-v0.2.2/darwin/lean-silicon-v0.2.2-darwin-arm64/bin/lean-silicon"
  if [ -x "$CAND" ]; then
    export LEAN_SILICON="$CAND"
  fi
fi
if [ -z "${UNIML_DIR:-}" ]; then
  UNIML_CAND="$HOME/.gemini/antigravity/scratch/port-4pr-stack/uniml"
  if [ -x "$UNIML_CAND/.lake/build/bin/mini-print" ]; then
    export UNIML_DIR="$UNIML_CAND"
  fi
fi

bash tools/build_el2.sh ${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"}

cp -f build/silo-lean-el2.elf build/silo-bpi-r4.elf
cp -f build/silo-lean-el2.Image build/silo-bpi-r4.Image
python3 tools/bpi_r4_pack.py build/silo-bpi-r4.Image build/silo-bpi-r4.itb
echo "=== BPI-R4 BUILD READY ==="
ls -lh build/silo-bpi-r4.elf build/silo-bpi-r4.Image build/silo-bpi-r4.itb
