#!/usr/bin/env bash
# Boots build/silo-bpi-r4.Image in qemu-system-aarch64 (GICv3, 4-core, 2 GiB)
# and verifies all 6 BPI-R4 hardware/router/PPE/mesh/PCIe/MT7996 self-tests pass live at EL2.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

if [ ! -f build/silo-bpi-r4.Image ]; then
  bash tools/build_bpi_r4.sh
fi

QEMU_CPU="${QEMU_CPU:-max}"
LOG="build/bpi-r4-qemu-test.log"
rm -f "$LOG"

echo "Booting build/silo-bpi-r4.Image on qemu-system-aarch64 (-cpu $QEMU_CPU, 4-core GICv3, BPI-R4 mode)..."
python3 - "$LOG" "$QEMU_CPU" <<'PY'
import subprocess, sys
log_path, cpu = sys.argv[1], sys.argv[2]
cmd = [
    "qemu-system-aarch64",
    "-M", "virt,virtualization=on,gic-version=3",
    "-cpu", cpu, "-smp", "4", "-m", "2048",
    "-nographic", "-monitor", "none",
    "-kernel", "build/silo-bpi-r4.Image",
    "-append", "silo_board=bpi-r4",
]
try:
    r = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=45)
    out = r.stdout
except subprocess.TimeoutExpired as e:
    out = e.stdout or b""
open(log_path, "wb").write(out)
PY

grep -E "SILO EL2|Model|QEMU Oled/Touch/Usb|BPI-R4|STATUS:" "$LOG" || true

for marker in \
  "QEMU Oled/Touch/Usb : PASS" \
  "BPI-R4 MtkEth     : PASS" \
  "BPI-R4 MtkPpe     : PASS" \
  "BPI-R4 Router     : PASS" \
  "BPI-R4 MeshTransit: PASS" \
  "BPI-R4 MtkPcie    : PASS" \
  "BPI-R4 Mt7996     : PASS" \
  "BPI-R4 Wpa3Sae    : PASS" \
  "BPI-R4 WifiAp     : PASS" \
  "BPI-R4 BpiRemote  : PASS"; do
  if ! grep -Fq "$marker" "$LOG"; then
    echo "ERROR: missing expected marker: $marker" >&2
    tail -n 60 "$LOG" >&2
    exit 1
  fi
done

echo "=== ALL BPI-R4 QEMU EL2 TESTS PASSED ==="
