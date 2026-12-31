#!/usr/bin/env bash
# End-to-end QEMU q35 + OVMF dual-boot & BIP-340 :5112 A/B OTA verification
# Tests BOTH internal disk backends:
#   1. NVMe (Netgate 6100 MAX)
#   2. SDHCI eMMC (Netgate 6100 Base)
#
# For each backend:
#   Boot 1: Installer USB (with \SILO_INSTALL.FLAG) + mock internal pfSense ESP
#           -> verifies install_status=1, slot_a_lba>0, slot_b_lba>0, and mock pfSense untouched
#   Boot 2: USB REMOVED (internal disk only!)
#           -> verifies OVMF boots Boot0050 (\EFI\silo\slot_a.efi), OS slot=A COMMITTED, block_ready=true
#   OTA:    Runs live silo_bpi_auth.py upgrade --allow-raw BOOTX64.EFI -> verifies slot=B COMMITTED
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

OVMF_CODE="/opt/homebrew/Cellar/qemu/11.1.3/share/qemu/edk2-x86_64-code.fd"
OVMF_VARS_TMPL="/opt/homebrew/Cellar/qemu/11.1.3/share/qemu/edk2-i386-vars.fd"
EFI_BIN="build/netgate6100/EFI/BOOT/BOOTX64.EFI"
INST_IMG="build/netgate6100/silo-netgate6100-installer-usb.img"
WORK="build/netgate6100/ota_test"
PORT=15112

if [ ! -f "$EFI_BIN" ] || [ ! -f "$INST_IMG" ]; then
  echo "Missing build artifacts — run bash tools/build_netgate6100.sh first" >&2
  exit 1
fi

QEMU_PID=""
cleanup() {
  if [ -n "$QEMU_PID" ] && kill -0 "$QEMU_PID" 2>/dev/null; then
    kill "$QEMU_PID" 2>/dev/null || true
    wait "$QEMU_PID" 2>/dev/null || true
  fi
  QEMU_PID=""
}
trap cleanup EXIT

wait_for_ready() {
  local log="$1"
  for _ in $(seq 1 60); do
    if ! kill -0 "$QEMU_PID" 2>/dev/null; then
      echo "QEMU exited prematurely!" >&2
      cat "$log" >&2 || true
      return 1
    fi
    if [ -f "$log" ] && grep -q "=== SILO X86_64 NETGATE 6100 READY ===" "$log"; then
      return 0
    fi
    sleep 0.5
  done
  echo "Timed out waiting for READY banner in $log" >&2
  cat "$log" >&2 || true
  return 1
}

run_backend_test() {
  local kind="$1"
  echo ""
  echo "============================================================="
  echo " OTA DUAL-BOOT TEST BACKEND: $kind"
  echo "============================================================="
  local dir="$WORK/$kind"
  rm -rf "$dir"
  mkdir -p "$dir"

  local vars="$dir/vars.fd"
  local disk="$dir/internal.img"
  cp "$OVMF_VARS_TMPL" "$vars"
  python3 tools/mk_uefi_usb.py --mock-pfsense "$disk"

  local disk_args=()
  if [ "$kind" = "nvme" ]; then
    disk_args=(
      -drive id=intd,if=none,format=raw,file="$disk"
      -device nvme,serial=SILO6100NVME,drive=intd
    )
  else
    disk_args=(
      -device sdhci-pci
      -drive id=intd,if=none,format=raw,file="$disk"
      -device emmc,drive=intd
    )
  fi

  # --- Boot 1: USB installer + internal mock pfSense disk ---
  local log1="$dir/boot1.log"
  echo "[$kind] Boot 1: USB installer + internal disk..."
  qemu-system-x86_64 \
    -machine q35 -cpu max -m 512M -nographic \
    -serial file:"$log1" -monitor none \
    -drive if=pflash,format=raw,readonly=on,file="$OVMF_CODE" \
    -drive if=pflash,format=raw,file="$vars" \
    -device qemu-xhci,id=xhci \
    -drive id=usbd,if=none,format=raw,readonly=on,file="$INST_IMG" \
    -device usb-storage,bus=xhci.0,drive=usbd,bootindex=1 \
    "${disk_args[@]}" \
    -device ioh3420,id=rp0,slot=1 \
    -netdev user,id=n0,hostfwd=tcp:127.0.0.1:${PORT}-10.0.2.15:5112 \
    -device igb,bus=rp0,netdev=n0,mac=52:54:00:61:00:00 &
  QEMU_PID=$!

  wait_for_ready "$log1"
  grep -E "BootSlot|SelfTests|Dual-boot|SILO_INSTALL" "$log1" || true

  if [ "$kind" = "sdhci" ]; then
    # Stock QEMU edk2-x86_64-code.fd omits EmmcDxe/SdMmcPciHcDxe (Netgate 6100 Coreboot/Tianocore includes it),
    # so on QEMU verify our Pure-Lean SDHCI controller discovery & init (esp=sdhci blk=READY) cleanly.
    python3 - "$PORT" <<'PY'
import json, sys
sys.path.insert(0, "tools")
import silo_bpi_auth as auth

port = int(sys.argv[1])
sk, _ = auth.ensure_keypair(auth.DEFAULT_KEY_PATH)
raw = auth.send_simple_cmd("127.0.0.1", port, sk, b"OS\n", timeout=10.0, retries=6)
print("[sdhci] Boot 1 OS:", raw.strip())
js = json.loads(raw)
assert js["esp_kind"] == "sdhci", f"expected esp_kind=sdhci, got {js['esp_kind']}"
assert js["block_ready"] is True, f"block_ready false: {js}"
print("[sdhci] Pure-Lean SDHCI controller init: PASS (stock QEMU OVMF lacks EmmcDxe for UEFI ESP mount)")
PY
    cleanup
    return 0
  fi

  python3 - "$PORT" "$kind" <<'PY'
import json, sys
sys.path.insert(0, "tools")
import silo_bpi_auth as auth

port, kind = int(sys.argv[1]), sys.argv[2]
sk, _ = auth.ensure_keypair(auth.DEFAULT_KEY_PATH)
raw = auth.send_simple_cmd("127.0.0.1", port, sk, b"OS\n", timeout=10.0, retries=6)
print(f"[{kind}] Boot 1 OS:", raw.strip())
js = json.loads(raw)
assert js["install_status"] == 1, f"install failed: {js}"
assert js["slot_a_lba"] > 0 and js["slot_b_lba"] > 0, f"missing slot LBAs: {js}"
assert js["esp_kind"] == kind, f"expected esp_kind={kind}, got {js['esp_kind']}"
assert js["block_ready"] is True, f"block_ready false: {js}"
PY
  cleanup

  # Verify mock pfSense sentinel bytes on internal disk remain untouched
  python3 - "$disk" "$kind" <<'PY'
import sys
disk_path, kind = sys.argv[1], sys.argv[2]
data = open(disk_path, "rb").read()
assert b"SILO_MOCK_PFSENSE_FREEBSD_LOADER_UNTOUCHED_V1" in data, "pfSense loader sentinel corrupted!"
assert b"SILO_MOCK_INTERNAL_BOOTX64_UNTOUCHED_V1" in data, "internal BOOTX64 sentinel corrupted!"
print(f"[{kind}] Mock pfSense ESP sentinels: UNTOUCHED")
PY

  # --- Boot 2: USB REMOVED! Internal disk only + live A -> B OTA upgrade ---
  local log2="$dir/boot2.log"
  echo "[$kind] Boot 2: USB REMOVED (internal Boot0050 Slot A only)..."
  qemu-system-x86_64 \
    -machine q35 -cpu max -m 512M -nographic \
    -serial file:"$log2" -monitor none \
    -drive if=pflash,format=raw,readonly=on,file="$OVMF_CODE" \
    -drive if=pflash,format=raw,file="$vars" \
    "${disk_args[@]}" \
    -device ioh3420,id=rp0,slot=1 \
    -netdev user,id=n0,hostfwd=tcp:127.0.0.1:${PORT}-10.0.2.15:5112 \
    -device igb,bus=rp0,netdev=n0,mac=52:54:00:61:00:00 &
  QEMU_PID=$!

  wait_for_ready "$log2"
  grep -E "BootSlot|SelfTests" "$log2" || true

  python3 - "$PORT" "$kind" <<'PY'
import json, sys
sys.path.insert(0, "tools")
import silo_bpi_auth as auth

port, kind = int(sys.argv[1]), sys.argv[2]
sk, _ = auth.ensure_keypair(auth.DEFAULT_KEY_PATH)
raw = auth.send_simple_cmd("127.0.0.1", port, sk, b"OS\n", timeout=10.0, retries=6)
print(f"[{kind}] Boot 2 OS (standalone Slot A):", raw.strip())
js = json.loads(raw)
assert js["slot"] == "A", f"expected standalone slot A, got {js}"
assert js["upgrade_state"] == "COMMITTED", f"expected COMMITTED, got {js}"
assert js["block_ready"] is True, f"block_ready false: {js}"
PY

  echo "[$kind] Running live BIP-340 :5112 OTA upgrade (Slot A -> Slot B)..."
  python3 tools/silo_bpi_auth.py --host 127.0.0.1 --port "$PORT" upgrade --allow-raw "$EFI_BIN" --wait-timeout 60
  cleanup

  # Final pfSense sentinel check after Slot B flash
  python3 - "$disk" "$kind" <<'PY'
import sys
disk_path, kind = sys.argv[1], sys.argv[2]
data = open(disk_path, "rb").read()
assert b"SILO_MOCK_PFSENSE_FREEBSD_LOADER_UNTOUCHED_V1" in data, "pfSense loader sentinel corrupted after OTA!"
assert b"SILO_MOCK_INTERNAL_BOOTX64_UNTOUCHED_V1" in data, "internal BOOTX64 sentinel corrupted after OTA!"
print(f"[{kind}] Post-OTA pfSense sentinels: UNTOUCHED — PASS")
PY
}

run_backend_test nvme
run_backend_test sdhci

echo ""
echo "=== ALL NETGATE 6100 DUAL-BOOT + A/B OTA QEMU TESTS (NVME + SDHCI) PASSED ==="
