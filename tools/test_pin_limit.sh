#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# QEMU test of the boot PIN (try limit, change; USB, Wi-Fi and touch), of what the cable can do before it, and of what
# is saved under it, the vault's wallet above all, across resets, power loss and a flash that fails in every way we
# know. Links the real EL2 objects with
# tools/pin_test_shim.lean in front (needs tools/build_el2.sh with LEAN_SILICON to have run).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
CC="$LLVM_TC/bin/clang"
LD="$ROOT_DIR/build/ld.lld"
OUT="build/pintest"
mkdir -p "$OUT"
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"
: "${LEAN_SILICON:?set LEAN_SILICON to the lean-silicon v0.2.2 binary}"
[[ -f build/el2/SiloEl2_Core.o ]] || { echo "test_pin_limit.sh: missing build/el2/SiloEl2_Core.o (run tools/build_el2.sh first)" >&2; exit 2; }

lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
  --mod-name pin_test_shim compile-file tools/pin_test_shim.lean "$OUT/pin_test_shim.o"
INIT_FN="$(nm -g "$OUT/pin_test_shim.o" | awk '$2=="T" && $3 ~ /^initialize_/{print $3}' | tail -n1)"

cat > "$OUT/pt_keep.S" <<'EOF'
.global pt_keep
pt_keep:                    /* take one more reference: the caller only lent us these bytes */
    tbnz x0, #0, 1f
    ldr  w1, [x0]
    cmp  w1, #0
    b.le 1f
    add  w1, w1, #1
    str  w1, [x0]
1:  ret
EOF
"$CC" -c --target=aarch64-unknown-none-elf -ffreestanding -nostdinc -o "$OUT/pt_keep.o" "$OUT/pt_keep.S"

# The shim comes first, so its definitions replace the hardware ones.
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --allow-multiple-definition \
  --defsym="pt_init=$INIT_FN" --oformat binary -T pixel.ld -o "$OUT/pin_test.Image" \
  "$OUT/pin_test_shim.o" "$OUT/pt_keep.o" build/el2/pixel_boot.o build/el2/el2_init_rt.o build/el2/el2_native_hal.o \
  build/el2/mini_*.o build/el2/SiloPlatform_Types.o build/el2/Secp_*.o build/el2/SecpCt_*.o build/el2/SiloEl2_*.o

python3 - "$OUT/pin_test.Image" <<'PY'
import subprocess, sys
try:
    out = subprocess.run(["qemu-system-aarch64", "-M", "virt,virtualization=on,gic-version=3",
                          "-cpu", "max", "-smp", "1", "-m", "2G", "-nographic", "-kernel", sys.argv[1]],
                         stdin=subprocess.DEVNULL, capture_output=True, timeout=600).stdout
except subprocess.TimeoutExpired as e:
    out = e.stdout or b""
text = out.decode("utf-8", "replace")
print(text)
ok = "PINCHECK DONE: " in text and " 0 failed" in text and "PINCHECK FAIL" not in text
print("=== PIN LIMIT TEST " + ("PASSED ===" if ok else "FAILED ==="))
sys.exit(0 if ok else 1)
PY
