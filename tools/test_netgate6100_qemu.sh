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

for marker in "exitBootServices OK" "X86 PCI           : PASS" "X86 Watchdog      : PASS" "X86 IntelNic      : PASS" "X86 Nat44         : PASS" "X86 DnsProxy      : PASS" "X86 WanProbe      : PASS" "X86 Router        : PASS" "X86 NetControl    : PASS" "SelfTests: ALL PASS" "Initialized 2 port(s)"; do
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

# --- End-to-end Multi-WAN Router + LAN DHCP + Live Stateful NAT44 Test ---
def ip_csum(hdr: bytes) -> int:
    s = 0
    for i in range(0, len(hdr), 2):
        w = (hdr[i] << 8) | (hdr[i + 1] if i + 1 < len(hdr) else 0)
        s += w
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return (~s) & 0xFFFF

def build_ipv4_frame(src_mac: bytes, dst_mac: bytes, src_ip: str, dst_ip: str, proto: int, payload: bytes) -> bytes:
    ip_total = 20 + len(payload)
    hdr = bytearray(struct.pack(
        ">BBHHHBBH4s4s",
        0x45, 0x00, ip_total, 0x2222, 0x4000, 64, proto, 0,
        socket.inet_aton(src_ip), socket.inet_aton(dst_ip),
    ))
    c = ip_csum(bytes(hdr))
    hdr[10] = (c >> 8) & 0xFF
    hdr[11] = c & 0xFF
    return dst_mac + src_mac + b"\x08\x00" + bytes(hdr) + payload

def build_dhcp_client(cli_mac: bytes, xid: int, msg_type: int, req_ip: str | None = None) -> bytes:
    p = bytearray(240)
    p[0], p[1], p[2], p[3] = 1, 1, 6, 0
    struct.pack_into(">I", p, 4, xid)
    struct.pack_into(">H", p, 10, 0x8000)
    p[28:34] = cli_mac
    p[236:240] = bytes([99, 130, 83, 99])
    opts = bytearray([53, 1, msg_type])
    if req_ip is not None:
        opts += bytes([50, 4]) + socket.inet_aton(req_ip)
    opts += bytes([55, 4, 1, 3, 6, 51, 255])
    bootp = bytes(p) + bytes(opts)
    if len(bootp) < 300:
        bootp += b"\x00" * (300 - len(bootp))
    udp = struct.pack(">HHHH", 68, 67, 8 + len(bootp), 0) + bootp
    return build_ipv4_frame(cli_mac, b"\xff" * 6, "0.0.0.0", "255.255.255.255", 17, udp)

def recv_n1_until(pred, timeout_s=3.0):
    deadline = time.time() + timeout_s
    while time.time() < deadline:
        try:
            pkt, _ = n1_sock.recvfrom(2048)
            if pred(pkt):
                return pkt
        except BlockingIOError:
            time.sleep(0.01)
    return None

print("=== Testing live ROUTER ON (WAN DHCP + LAN DHCP + Stateful NAT44) ===")
raw_ron = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER ON\n", timeout=10.0, retries=4)
print("ROUTER ON:", raw_ron.strip())
assert "ROUTER ON OK" in raw_ron

# Wait up to 8s for Port 0 DHCP client to bind 10.0.2.15, ARP 10.0.2.2, and become active_wan=0
wan_ready = False
rtr_st = ""
for _ in range(16):
    rtr_st = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER STATUS\n", timeout=10.0, retries=4)
    if "active_wan=0" in rtr_st and "10.0.2.15" in rtr_st and ("HEALTHY" in rtr_st or "GW_OK" in rtr_st):
        wan_ready = True
        break
    time.sleep(0.5)
print("ROUTER STATUS:\n" + rtr_st.strip())
assert wan_ready, f"WAN port 0 did not bind DHCP + ARP gateway in time:\n{rtr_st}"

# 1. LAN client DHCP DISCOVER -> OFFER -> REQUEST -> ACK on Port 1
cli_mac = bytes.fromhex("aabbccddeeff")
lan_mac = bytes.fromhex("525400610001")
xid = 0xCAFE1234
drain_n1()
n1_sock.sendto(build_dhcp_client(cli_mac, xid, 1), ("127.0.0.1", n1_qemu_udp))
def is_dhcp_reply(pkt: bytes, want_type: int) -> bool:
    if len(pkt) < 14 + 20 + 8 + 243 or pkt[12:14] != b"\x08\x00" or pkt[23] != 17:
        return False
    sp, dp = struct.unpack_from(">HH", pkt, 34)
    if sp != 67 or dp != 68:
        return False
    bootp = 42
    if pkt[bootp] != 2 or struct.unpack_from(">I", pkt, bootp + 4)[0] != xid:
        return False
    return bytes([53, 1, want_type]) in pkt[bootp + 240:]

offer = recv_n1_until(lambda p: is_dhcp_reply(p, 2), timeout_s=3.0)
assert offer is not None, "Did not receive LAN DHCPOFFER on Port 1"
offered_ip = socket.inet_ntoa(offer[42 + 16 : 42 + 20])
print("LAN DHCPOFFER assigned:", offered_ip)
assert offered_ip == "192.168.77.100", f"unexpected DHCP offer IP: {offered_ip}"

n1_sock.sendto(build_dhcp_client(cli_mac, xid, 3, offered_ip), ("127.0.0.1", n1_qemu_udp))
ack = recv_n1_until(lambda p: is_dhcp_reply(p, 5), timeout_s=3.0)
assert ack is not None, "Did not receive LAN DHCPACK on Port 1"
print("LAN DHCPACK confirmed:", offered_ip)
# Verify DHCP Option 6 advertises direct public DNS (1.1.1.1, 8.8.8.8) by default when dnsProxyEnabled=false
assert bytes([6, 8]) + socket.inet_aton("1.1.1.1") + socket.inet_aton("8.8.8.8") in ack[42 + 240:], "DHCP Option 6 must advertise 1.1.1.1,8.8.8.8 by default"
print("DHCP Option 6 DNS confirmed: 1.1.1.1, 8.8.8.8 (direct, dns_proxy=off)")

# 2. LAN ARP Request for 192.168.77.1 -> ARP Reply with Port 1 MAC
arp_req = (
    b"\xff" * 6 + cli_mac + b"\x08\x06"
    + struct.pack(">HHBBH", 1, 0x0800, 6, 4, 1)
    + cli_mac + socket.inet_aton(offered_ip)
    + b"\x00" * 6 + socket.inet_aton("192.168.77.1")
)
drain_n1()
n1_sock.sendto(arp_req, ("127.0.0.1", n1_qemu_udp))
arp_rep = recv_n1_until(
    lambda p: len(p) >= 42 and p[12:14] == b"\x08\x06" and struct.unpack_from(">H", p, 20)[0] == 2
    and socket.inet_ntoa(p[28:32]) == "192.168.77.1",
    timeout_s=2.0,
)
assert arp_rep is not None, "Did not receive LAN ARP Reply for 192.168.77.1"
gw_lan_mac = arp_rep[22:28]
print("LAN ARP Reply 192.168.77.1 ->", gw_lan_mac.hex(":"))

# 3. Live Stateful NAT44 ICMP Echo round-trip: LAN 192.168.77.100 -> WAN 10.0.2.2 -> NAT reply back to 192.168.77.100!
icmp_id, icmp_seq = 0x7711, 1
icmp_body = bytearray(struct.pack(">BBHHH", 8, 0, 0, icmp_id, icmp_seq) + b"SILONAT44!")
ic = ip_csum(bytes(icmp_body))
icmp_body[2] = (ic >> 8) & 0xFF
icmp_body[3] = ic & 0xFF
icmp_lan_frame = build_ipv4_frame(cli_mac, gw_lan_mac, offered_ip, "10.0.2.2", 1, bytes(icmp_body))
drain_n1()
n1_sock.sendto(icmp_lan_frame, ("127.0.0.1", n1_qemu_udp))
icmp_rep = recv_n1_until(
    lambda p: len(p) >= 42 and p[12:14] == b"\x08\x00" and p[23] == 1
    and socket.inet_ntoa(p[26:30]) == "10.0.2.2"
    and socket.inet_ntoa(p[30:34]) == offered_ip
    and p[34] == 0,
    timeout_s=3.0,
)
assert icmp_rep is not None, "Did not receive reverse-NAT44 ICMP Echo Reply from 10.0.2.2"
rep_id, rep_seq = struct.unpack_from(">HH", icmp_rep, 38)
assert rep_id == icmp_id and rep_seq == icmp_seq, f"Bad restored ICMP id/seq: {rep_id:#x}/{rep_seq}"
assert ip_csum(icmp_rep[14:34]) == 0, "Bad restored IPv4 header checksum on NAT44 ICMP reply"
assert ip_csum(icmp_rep[34 : 14 + struct.unpack_from(">H", icmp_rep, 16)[0]]) == 0, "Bad restored ICMP checksum"
print(f"Live NAT44 ICMP round-trip PASS: {offered_ip} -> 10.0.2.2 -> {offered_ip} (id={rep_id:#x}, csum=OK)")

# 4. Live Stateful NAT44 UDP outbound (DNS query to 10.0.2.3:53) + verify counters & flat heap_live
dns_q = struct.pack(">HHHHHH", 0xABCD, 0x0100, 1, 0, 0, 0) + b"\x07example\x03com\x00" + struct.pack(">HH", 1, 1)
udp_dns = struct.pack(">HHHH", 53000, 53, 8 + len(dns_q), 0) + dns_q
n1_sock.sendto(build_ipv4_frame(cli_mac, gw_lan_mac, offered_ip, "10.0.2.3", 17, udp_dns), ("127.0.0.1", n1_qemu_udp))
# 4b. Explicitly enable DnsProxy (off by default for direct public DNS Option 6) and query 192.168.77.1:53
r_dp_on = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER DNSPROXY ON\n", timeout=10.0, retries=4).strip()
assert "ROUTER DNSPROXY ON OK" in r_dp_on, r_dp_on
udp_dns_proxy = struct.pack(">HHHH", 54123, 53, 8 + len(dns_q), 0) + dns_q
n1_sock.sendto(build_ipv4_frame(cli_mac, gw_lan_mac, offered_ip, "192.168.77.1", 17, udp_dns_proxy), ("127.0.0.1", n1_qemu_udp))
time.sleep(0.25)

gs_rtr = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"GS\n", timeout=10.0, retries=4))
print("GS (router):", gs_rtr["router_on"], "active_wan=", gs_rtr["active_wan"], "wan_ip=", gs_rtr["wan_ip"],
      "leases=", gs_rtr["dhcp_leases"], "nat_out=", gs_rtr["nat_out_pkts"], "nat_in=", gs_rtr["nat_in_pkts"])
assert gs_rtr["router_on"] is True
assert gs_rtr["active_wan"] == 0
assert gs_rtr["wan_ip"] == "10.0.2.15"
assert gs_rtr["dhcp_leases"] >= 1
assert gs_rtr["nat_out_pkts"] >= 2
assert gs_rtr["nat_in_pkts"] >= 1

# Verify heap_live stays completely flat across 5 GS polls in ROUTER mode
rtr_heaps = []
for _ in range(5):
    g2 = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"GS\n", timeout=10.0, retries=4))
    rtr_heaps.append(g2["heap_live"])
print("Router heap_live series:", rtr_heaps)
assert max(rtr_heaps) - min(rtr_heaps) == 0, f"heap_live leaked in ROUTER mode: {rtr_heaps}"

print("=== Testing ROUTER JSON, anti-lockout guards, dynamic port/WAN config & NVRAM save/reset ===")
rj = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER JSON\n", timeout=10.0, retries=4))
print("ROUTER JSON:", json.dumps(rj))
assert rj["router_on"] is True
assert rj["active_wan"] == 0
assert rj["lan_ip"] == "192.168.77.1"
assert len(rj["ports"]) == 2
assert rj["ports"][0]["role"] == "wan" and rj["ports"][1]["role"] == "lan"
assert rj["wan_prio"] == [0]

# Anti-lockout guards on active :5112 WAN port 0
r_lock1 = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER PORT 0 off\n", timeout=10.0, retries=4).strip()
print("Guard PORT 0 off:", r_lock1)
assert "ERR active_mgmt_port" in r_lock1, f"expected active_mgmt_port error, got: {r_lock1}"

r_lock2 = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER PORT 0 lan\n", timeout=10.0, retries=4).strip()
print("Guard PORT 0 lan:", r_lock2)
assert "ERR active_mgmt_port" in r_lock2, f"expected active_mgmt_port error, got: {r_lock2}"

r_lock3 = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER MGMT WAN OFF\n", timeout=10.0, retries=4).strip()
print("Guard MGMT WAN OFF:", r_lock3)
assert "ERR active_wan_mgmt_session" in r_lock3, f"expected active_wan_mgmt_session error, got: {r_lock3}"

# Dynamic port role & WAN priority mutations
r_p1_off = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER PORT 1 off\n", timeout=10.0, retries=4).strip()
print("PORT 1 off:", r_p1_off)
assert r_p1_off.startswith("ROUTER PORT OK"), r_p1_off
rj2 = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER JSON\n", timeout=10.0, retries=4))
assert rj2["ports"][1]["role"] == "off", f"expected port 1 off: {rj2}"

r_p1_wan = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER PORT 1 wan\n", timeout=10.0, retries=4).strip()
print("PORT 1 wan:", r_p1_wan)
assert r_p1_wan.startswith("ROUTER PORT OK"), r_p1_wan

r_prio = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER WANPRIO 1 0\n", timeout=10.0, retries=4).strip()
print("WANPRIO 1 0:", r_prio)
assert r_prio.startswith("ROUTER WANPRIO OK"), r_prio
rj3 = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER JSON\n", timeout=10.0, retries=4))
assert rj3["wan_prio"] == [1, 0], f"expected wan_prio [1, 0]: {rj3}"

r_p1_lan = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER PORT 1 lan\n", timeout=10.0, retries=4).strip()
assert r_p1_lan.startswith("ROUTER PORT OK"), r_p1_lan

r_probe = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER PROBE 1.1.1.1\n", timeout=10.0, retries=4).strip()
assert r_probe.startswith("ROUTER PROBE OK"), r_probe

r_save = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER SAVE\n", timeout=10.0, retries=4).strip()
print("SAVE:", r_save)
assert "ROUTER SAVE OK" in r_save, r_save

# Test DNS config, Health Policy, Client Hint, and BW Probe trigger
r_dns = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER DNS 1.1.1.1 8.8.8.8\n", timeout=10.0, retries=4).strip()
print("DNS:", r_dns)
assert "ROUTER DNS OK" in r_dns, r_dns

r_pol = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER POLICY 15000 120 4 2500 90 128 1\n", timeout=10.0, retries=4).strip()
print("POLICY:", r_pol)
assert "ROUTER POLICY OK" in r_pol, r_pol

r_hint = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER HINT 0 degraded test_hint\n", timeout=10.0, retries=4).strip()
print("HINT:", r_hint)
assert "ROUTER HINT OK" in r_hint, r_hint

r_bwp = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER BWPROBE 0\n", timeout=10.0, retries=4).strip()
print("BWPROBE:", r_bwp)
assert "ROUTER BWPROBE OK" in r_bwp, r_bwp

rj_ext = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER JSON\n", timeout=10.0, retries=4))
assert rj_ext["dns_proxy"]["queries"] >= 1, f"expected dns_proxy.queries >= 1: {rj_ext}"
assert rj_ext["policy"]["min_bw_kbps"] == 15000, rj_ext["policy"]
assert rj_ext["policy"]["max_loss_pct"] == 4, rj_ext["policy"]
assert rj_ext["ports"][0]["client_hint"] == "degraded", rj_ext["ports"][0]
assert rj_ext["ports"][0]["degrade_reason"] == "test_hint", rj_ext["ports"][0]
assert "bw_down_kbps" in rj_ext["ports"][0] and "rx_kbps" in rj_ext["ports"][0]

# Verify new production features: /23 CIDR, static reservations, DNSPROXY OFF, STEER, WDT
r_dp_off = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER DNSPROXY OFF\n", timeout=10.0, retries=4).strip()
assert "ROUTER DNSPROXY OFF OK" in r_dp_off, r_dp_off

r_lan23 = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER LAN 192.168.2.1/23 192.168.2.30 192.168.3.252\n", timeout=10.0, retries=4).strip()
print("LAN /23:", r_lan23)
assert "ROUTER LAN OK ip=192.168.2.1/23" in r_lan23, r_lan23

r_st_add = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER STATIC ADD 72:af:09:a5:01:b8 192.168.2.80\n", timeout=10.0, retries=4).strip()
print("STATIC ADD:", r_st_add)
assert "ROUTER STATIC OK" in r_st_add, r_st_add
r_st_list = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER STATIC LIST\n", timeout=10.0, retries=4).strip()
assert "72:af:09:a5:01:b8 192.168.2.80" in r_st_list, r_st_list

r_steer = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER STEER STATUS\n", timeout=10.0, retries=4).strip()
print("STEER:", r_steer)
assert "STEER enabled=1" in r_steer, r_steer

r_wdt = auth.send_simple_cmd("127.0.0.1", port, sk, b"WDT STATUS\n", timeout=10.0, retries=4).strip()
print("WDT:", r_wdt)
assert "WDT supported=" in r_wdt and "status=qemu_skip" in r_wdt, r_wdt

rj_prod = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER JSON\n", timeout=10.0, retries=4))
assert rj_prod["lan_prefix"] == 23, rj_prod
assert rj_prod["lan_pool_min"] == "192.168.2.30" and rj_prod["lan_pool_max"] == "192.168.3.252", rj_prod
assert rj_prod["dns_proxy_enabled"] is False, rj_prod
assert rj_prod["syn_steer_enabled"] is True, rj_prod
assert len(rj_prod["static_leases"]) == 1 and rj_prod["static_leases"][0]["ip"] == "192.168.2.80", rj_prod
assert rj_prod["wdt_active"] is False, rj_prod

r_st_del = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER STATIC DEL 72:af:09:a5:01:b8\n", timeout=10.0, retries=4).strip()
assert "ROUTER STATIC DEL OK" in r_st_del, r_st_del

r_reset = auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER RESET\n", timeout=10.0, retries=4).strip()
print("RESET:", r_reset)
assert "ROUTER RESET OK" in r_reset, r_reset
rj4 = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER JSON\n", timeout=10.0, retries=4))
assert rj4["ports"][0]["role"] == "wan" and rj4["ports"][1]["role"] == "lan", rj4
assert rj4["probe_ip"] == "", f"expected empty probe_ip after reset: {rj4}"

# Confirm heap_live stays completely flat across repeated ROUTER JSON + GS polls
rj_heaps = []
for _ in range(5):
    _ = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"ROUTER JSON\n", timeout=10.0, retries=4))
    g3 = json.loads(auth.send_simple_cmd("127.0.0.1", port, sk, b"GS\n", timeout=10.0, retries=4))
    rj_heaps.append(g3["heap_live"])
print("Post-ROUTER-JSON heap_live series:", rj_heaps)
assert max(rj_heaps) - min(rj_heaps) == 0, f"heap_live drifted across ROUTER JSON polls: {rj_heaps}"

n1_sock.close()
PY

echo "=== ALL NETGATE 6100 QEMU OVMF + IGB TESTS PASSED ==="
