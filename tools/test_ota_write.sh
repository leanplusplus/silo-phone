#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# QEMU test that a failed flash write, flush or read-back is never reported as success, and that it never makes the
# phone choose slot B, or call it good, before boot_b was verified: the boot_b update, the "slot B booted well" mark and
# the way back to slot A, over a RAM disk that fails on request. If the marking itself fails after that, slot B may be
# the active one already; if it was active before the update, it stays so.
# Links the real EL2 objects with tools/ota_test_shim.lean in front (needs tools/build_el2.sh with
# LEAN_SILICON to have run).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
LD="$ROOT_DIR/build/ld.lld"
OUT="build/otatest"
mkdir -p "$OUT"
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"
: "${LEAN_SILICON:?set LEAN_SILICON to the lean-silicon v0.2.2 binary}"
[[ -f build/el2/SiloEl2_Core.o ]] || { echo "test_ota_write.sh: missing build/el2/SiloEl2_Core.o (run tools/build_el2.sh first)" >&2; exit 2; }

lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
  --mod-name ota_test_shim compile-file tools/ota_test_shim.lean "$OUT/ota_test_shim.o"
INIT_FN="$(nm -g "$OUT/ota_test_shim.o" | awk '$2=="T" && $3 ~ /^initialize_/{print $3}' | tail -n1)"

# The shim comes first, so its definitions replace the hardware ones.
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --allow-multiple-definition \
  --defsym="ot_init=$INIT_FN" --oformat binary -T pixel.ld -o "$OUT/ota_test.Image" \
  "$OUT/ota_test_shim.o" build/el2/pixel_boot.o build/el2/el2_init_rt.o build/el2/el2_native_hal.o \
  build/el2/mini_*.o build/el2/SiloPlatform_Types.o build/el2/Secp_*.o build/el2/SecpCt_*.o build/el2/SiloEl2_*.o

python3 - "$OUT/ota_test.Image" <<'PY'
import subprocess, sys
try:
    out = subprocess.run(["qemu-system-aarch64", "-M", "virt,virtualization=on,gic-version=3",
                          "-cpu", "max", "-smp", "1", "-m", "2G", "-nographic", "-kernel", sys.argv[1]],
                         stdin=subprocess.DEVNULL, capture_output=True, timeout=600).stdout
except subprocess.TimeoutExpired as e:
    out = e.stdout or b""
text = out.decode("utf-8", "replace")
open("build/otatest/ota_test.log", "w").write(text)
# The updater logs every refused flash itself; show the verdicts and what went wrong
print("\n".join(l for l in text.splitlines() if l.startswith(("OTACHECK", "    ", "UNEXPECTED"))))
ok = "OTACHECK DONE: " in text and " 0 failed" in text and "OTACHECK FAIL" not in text
print("=== OTA WRITE TEST " + ("PASSED ===" if ok else "FAILED ==="))
sys.exit(0 if ok else 1)
PY
