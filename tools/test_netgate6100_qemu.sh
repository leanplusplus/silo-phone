#!/usr/bin/env bash
# End-to-end QEMU q35 + OVMF + dual-igb verification for Silo Netgate 6100 UEFI image
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

OVMF="/opt/homebrew/Cellar/qemu/11.1.3/share/qemu/edk2-x86_64-code.fd"
USB_IMG="build/netgate6100/silo-netgate6100-usb.img"
LOG="build/netgate6100/qemu_serial.log"
PORT=15112
N1_QEMU_UDP=15114
N1_HOST_UDP=15115

if [ ! -f "$USB_IMG" ]; then
  echo "Missing $USB_IMG — run bash tools/build_netgate6100.sh first" >&2
  exit 1
fi
rm -f "$LOG"

echo "Booting $USB_IMG on QEMU q35 + OVMF with dual Intel igb (82576) NICs..."
qemu-system-x86_64 \
  -machine q35 -cpu max -m 512M -nographic \
  -serial file:"$LOG" -monitor none \
  -drive if=pflash,format=raw,readonly=on,file="$OVMF" \
  -drive format=raw,file="$USB_IMG" \
  -device ioh3420,id=rp0,slot=1 \
  -device ioh3420,id=rp1,slot=2 \
  -netdev user,id=n0,hostfwd=tcp:127.0.0.1:${PORT}-10.0.2.15:5112 \
  -device igb,bus=rp0,netdev=n0,mac=52:54:00:61:00:00 \
  -netdev socket,id=n1,udp=127.0.0.1:${N1_HOST_UDP},localaddr=127.0.0.1:${N1_QEMU_UDP} \
  -device igb,bus=rp1,netdev=n1,mac=52:54:00:61:00:01 &
QEMU_PID=$!

cleanup() {
  if kill -0 "$QEMU_PID" 2>/dev/null; then
    kill "$QEMU_PID" 2>/dev/null || true
    wait "$QEMU_PID" 2>/dev/null || true
  fi
}
trap cleanup EXIT

READY=0
for _ in $(seq 1 60); do
  if ! kill -0 "$QEMU_PID" 2>/dev/null; then
    echo "QEMU exited prematurely!" >&2
    cat "$LOG" >&2 || true
    exit 1
  fi
  if [ -f "$LOG" ] && grep -q "=== SILO X86_64 NETGATE 6100 READY ===" "$LOG"; then
    READY=1
    break
  fi
  sleep 0.5
done

echo "=== QEMU SERIAL LOG ==="
cat "$LOG"
if [ "$READY" != "1" ]; then
  echo "FAIL: did not reach READY banner within 30s" >&2
  exit 1
fi

for marker in "exitBootServices OK" "X86 PCI           : PASS" "X86 IntelNic      : PASS" "X86 Nat44         : PASS" "X86 NetControl    : PASS" "SelfTests: ALL PASS" "Initialized 2 port(s)"; do
  if ! grep -q "$marker" "$LOG"; then
    echo "FAIL: missing expected serial marker: $marker" >&2
    exit 1
  fi
done

echo "=== Testing live BIP-340 authenticated :5112 over QEMU igb DMA ==="
python3 - "$PORT" "$N1_QEMU_UDP" "$N1_HOST_UDP" <<'PY'
import json, os, socket, struct, sys, time
sys.path.insert(0, "tools")
import silo_bpi_auth as auth

port = int(sys.argv[1])
n1_qemu_udp = int(sys.argv[2])
n1_host_udp = int(sys.argv[3])
sk, _ = auth.ensure_keypair(auth.DEFAULT_KEY_PATH)

n1_sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
n1_sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
n1_sock.bind(("127.0.0.1", n1_host_udp))
n1_sock.setblocking(False)

def drain_n1():
    while True:
        try:
            n1_sock.recvfrom(2048)
        except BlockingIOError:
            break

def build_transit_udp_frame(seq_num: int) -> bytes:
    dst_mac = bytes.fromhex("020000000002")
    src_mac = bytes.fromhex("020000000001")
    eth_hdr = dst_mac + src_mac + b"\x08\x00"
    payload = b"SILO6100_TRANSIT_" + struct.pack(">I", seq_num) + (b"X" * 16)
    udp_len = 8 + len(payload)
    udp_hdr = struct.pack(">HHHH", 40000, 40001, udp_len, 0)
    ip_total = 20 + udp_len
    ip_hdr = bytearray(struct.pack(
        ">BBHHHBBH4s4s",
        0x45, 0x00, ip_total, seq_num & 0xFFFF, 0x4000,
        64, 17, 0,
        socket.inet_aton("198.51.100.10"),
        socket.inet_aton("198.51.100.20"),
    ))
    s = 0
    for i in range(0, 20, 2):
        s += (ip_hdr[i] << 8) | ip_hdr[i + 1]
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    csum = (~s) & 0xFFFF
    ip_hdr[10] = (csum >> 8) & 0xFF
    ip_hdr[11] = csum & 0xFF
    return eth_hdr + bytes(ip_hdr) + udp_hdr + payload

raw_gs = auth.send_simple_cmd("127.0.0.1", port, sk, b"GS\n", timeout=10.0, retries=6)
print("GS:", raw_gs.strip())
js = json.loads(raw_gs)
assert js["board"] == "netgate-6100-x86_64", f"bad board: {js}"
assert len(js["ports"]) == 2, f"expected 2 ports, got {len(js['ports'])}"
assert js["ports"][0]["family"] == "igb", f"expected igb, got {js['ports'][0]}"
assert js["ports"][0]["link"] is True, f"port 0 link down: {js['ports'][0]}"
assert js["ports"][1]["link"] is True, f"port 1 link down: {js['ports'][1]}"
assert js["ports"][0]["rx_pkts"] > 0, f"port 0 rx_pkts == 0: {js['ports'][0]}"
p0_tx_before = js["ports"][0]["tx_pkts"]
p1_rx_before = js["ports"][1]["rx_pkts"]

raw_nic = auth.send_simple_cmd("127.0.0.1", port, sk, b"NIC\n", timeout=10.0, retries=4)
print("NIC:\n" + raw_nic.strip())
assert "82576-IGB" in raw_nic

raw_fwd_on = auth.send_simple_cmd("127.0.0.1", port, sk, b"FWD ON 0 1\n", timeout=10.0, retries=4)
print("FWD ON:", raw_fwd_on.strip())
assert "FWD ON OK" in raw_fwd_on

# Inject 4 bursts x 32 non-local transit Ethernet frames on port 1 -> port 0 so
# IntelNic.forwardBurst (beyond pollAllPorts's 16-frame cap) executes on live DMA rings.
sent_transit = 0
for burst in range(4):
    for i in range(32):
        n1_sock.sendto(build_transit_udp_frame(sent_transit), ("127.0.0.1", n1_qemu_udp))
        sent_transit += 1
    time.sleep(0.025)
drain_n1()

# Assert forwardBurst forwarded transit frames AND heap_live does not grow across 10 consecutive GS polls.
heap_lives = []
for poll_idx in range(10):
    for i in range(8):
        n1_sock.sendto(build_transit_udp_frame(sent_transit), ("127.0.0.1", n1_qemu_udp))
        sent_transit += 1
    drain_n1()
    gs_line = auth.send_simple_cmd("127.0.0.1", port, sk, b"GS\n", timeout=10.0, retries=4)
    g = json.loads(gs_line)
    assert g["fwd_on"] is True, f"expected fwd_on=True on poll {poll_idx}: {g}"
    heap_lives.append(g["heap_live"])
    print(f"GS[{poll_idx}]: heap_live={g['heap_live']} heap_peak={g['heap_peak']} fwd_pkts={g['fwd_pkts']} fwd_bytes={g['fwd_bytes']}")
    if poll_idx == 0:
        assert g["fwd_pkts"] >= 64, f"expected forwardBurst fwd_pkts >= 64, got {g['fwd_pkts']}: {g}"
        assert g["ports"][1]["rx_pkts"] - p1_rx_before >= 64, f"port 1 rx_pkts did not advance: {g['ports'][1]}"
        assert g["ports"][0]["tx_pkts"] - p0_tx_before >= 64, f"port 0 tx_pkts did not advance: {g['ports'][0]}"

heap_delta = heap_lives[-1] - heap_lives[0]
heap_span = max(heap_lives) - min(heap_lives)
print(f"heap_live series={heap_lives} delta={heap_delta} span={heap_span}")
assert heap_lives[-1] <= heap_lives[0], f"heap_live leaked across 10 GS polls: {heap_lives}"
assert heap_span == 0, f"heap_live drifted across 10 GS polls: {heap_lives}"

raw_fwd_off = auth.send_simple_cmd("127.0.0.1", port, sk, b"FWD OFF\n", timeout=10.0, retries=4)
print("FWD OFF:", raw_fwd_off.strip())
assert "FWD OFF OK" in raw_fwd_off

raw_natcpu = auth.send_simple_cmd("127.0.0.1", port, sk, b"BENCH NATCPU 500\n", timeout=10.0, retries=4)
print("NATCPU:", raw_natcpu.strip())
assert "BENCH NATCPU OK" in raw_natcpu
n1_sock.close()
PY

echo "=== ALL NETGATE 6100 QEMU OVMF + IGB TESTS PASSED ==="
