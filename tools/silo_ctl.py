#!/usr/bin/env python3
"""Hands-free Silo EL2 USB-C & Wi-Fi controller (macOS libusb / UDP SDV1, zero pip deps).
USB-C & Wi-Fi commands (`--wifi <ip>` / `--wifi-env <path>` / `SILO_WIFI_IP` + `SILO_WIFI_KEY`):
  log                Print full boot + probe log (`P` over USB, `LOG_READ` over Wi-Fi).
  send <str>         Send raw ASCII command char(s) over USB-C and print response.
  screenshot [--scale 1|2|4] <out.png>  Capture live OLED framebuffer over USB (`GR`) as PNG.
  symbolize <elf> [crash_log_or_stdin]  Resolve `+0x...` crash offsets against ELF `.symtab`.
  faults [--log F]   Dump Crash Guard fault registry (optional JSONL log).
  fault-test         Send '!' over USB-C and verify live recoverable EL2 Crash Guard trap.
  reboot-fb          Send 'F' over USB-C and wait until fastboot detects the device.
  dialer             Send 'U' over USB-C to toggle Console <-> Pure-Lean Phone Dialer UI.
  cell-up [--timeout S]  Send 'D' over USB-C and stream standalone LTE bring-up + ping/DNS.
  ping               Authenticated UDP/5111 health check (`--wifi`).
  load-el1-fb [path] Stream wrapped SILOEL1F app over USB-C ("GF") or Wi-Fi (`SDV1`) and run.
  kexec [Image] [el1_fb.img]  Upload ARM64 EL2 kernel (+ optional EL1 FB) over Wi-Fi and warm kexec!
  ota-boot-b [boot.img]  Authenticated fail-closed OTA flash of `boot_b` (`--wifi` SDV1 or USB `GO` fallback) + auto-failover reboot!
  set-dev-key [--key H]  Provision SDV1 64-bit devKey (`~/.silo/dev_key`) over USB-C (`GJ` fast-path) into `SILO_NV1`.
  speaker-test       Play safe moderate-volume 440->660 Hz speaker chime via AoC (`GA\x07`) + DMIC peak loopback.
  tap-el1 <x> <y>    Send live tap ("GT" over USB, `SDV1` over Wi-Fi) to interactive EL1 SiloPhone UI.
  scroll-el1 <dy>    Send live scroll ("GS" over USB, `SDV1` over Wi-Fi) to interactive EL1 SiloPhone UI.
  key-el1 <text>     Send UTF-8/control key bytes ("GK") to active interactive EL1 app.
  mv-cfg [origin_url] [--cf-env P] [--spki-hex H] [--device-name N] [--tz-offset-sec S]
                     Provision MailVault v3 origin, live SPKI SHA-256 pin & optional CF-Access ("GM").
  mv-enroll [origin_url] [--cf-env P] [--spki-hex H] [--device-name N] [--tz-offset-sec S]
                     Enroll phone as a MailVault v3 device via cloudflared + passphrase/kit & push SMVC ("GM").
  sip-cfg <ip> [port]  Provision LAN SIP gateway IPv4 + UDP port ("GV") into VoiceCall + NV1.
  sip-wan-cfg [host] [user] [pass] [--sip-domain D] [--mode 1|2] [--port P] [--gw-ip IP] [--spki-hex H]
                     Provision WAN SIP trunk + optional TWILIO_SIP_DOMAIN inbound registrar ("GW").
  sip-status         Query live SIP/VoiceCall state ("r").
  call-test [--number N]  End-to-end Phone app switch, dial, call, SIP status, and hangup latency test.
  home               Send 'H' (Vol-Up Home / exit viewfinder to Home Launcher).
  --qemu <sock>      Connect to interactive QEMU PL011 socket (`unix:/path` or `tcp:host:port`).
  --board <stallion|komodo>  Select USB PID (`stallion`=0x5111, `komodo`=0x5110).
  --pid <hex>        Override USB PID explicitly (e.g. `0x5111`).
  --self-test        Offline unit test for SILOEL1F, FNV-1a64, 512 B, GT/GS, SDV1, GR/PNG, and symbolize.
  deploy             If running Silo EL2, send 'F' -> wait for fastboot -> RAM-boot image -> wait for USB -> boot log.
"""
import base64, bisect, ctypes, getpass, hashlib, hmac, json, os, re, socket, ssl, struct, subprocess, sys, tempfile, time, urllib.error, urllib.parse, urllib.request, zlib

EL1_FB_MAGIC = 0x46314C454F4C4953
EL1_FB_HDR_SIZE = 64
EL1_FB_MAX_LEN = 0x00C00000
DEFAULT_EL1_FB_IMG = os.path.normpath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "build", "pixel_el1_fb.img")
)
DEFAULT_KERNEL_IMG = os.path.normpath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "build", "silo-pixel.Image")
)
EXPECTED_PARITY_STR = "fb=0xc3acec6511402486 owner=0xac49e30eed757a05 nodes=32 glyphs=343 issues=0"

SDV1_MAGIC = 0x31564453
SDV1_HDR20_FMT = "<IBBHIII"
SDV1_HDR28_FMT = "<IBBHIIIQ"
SDV1_DEFAULT_PORT = 5111
SDV1_CHUNK_BYTES = 1024
SDV1_OTA_FAST_CHUNK_BYTES = 1408
SDV1_MAX_PAYLOAD_BYTES = 1408
SILO_KEXEC_KERNEL_MAX = 0x00180000
ARM64_IMAGE_MAGIC = 0x644D5241
WDEV_CMD_PING = 0x01
WDEV_CMD_LOG_READ = 0x02
WDEV_CMD_FAULTS = 0x03
WDEV_CMD_TAP_EL1 = 0x04
WDEV_CMD_SCROLL_EL1 = 0x05
WDEV_CMD_STAGE_BEGIN = 0x10
WDEV_CMD_STAGE_CHUNK = 0x11
WDEV_CMD_COMMIT_EL1 = 0x12
WDEV_CMD_KEXEC = 0x13
WDEV_CMD_OTA_BEGIN = 0x14
WDEV_CMD_OTA_CHUNK = 0x15
WDEV_CMD_OTA_SYNC = 0x16
WDEV_CMD_OTA_COMMIT_BOOT_B = 0x17
WDEV_CMD_CONSOLE = 0x18
QEMU_WDEV_AUTH_VECTOR = 0x0CA53BBF92F5BF30
BOOT_B_MAX_BYTES = 0x04000000
ANDROID_BOOT_MAGIC = b"ANDROID!"
DEFAULT_DEV_KEY_PATH = os.path.expanduser("~/.silo/dev_key")
DEFAULT_EL2_BOOT_IMG = os.path.normpath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "build", "silo-lean-el2-boot.img")
)

VID = 0x18D1
BOARD_PIDS = {"komodo": 0x5110, "stallion": 0x5111, "bpi-r4": 0x5112}
PID = int(os.environ.get("SILO_USB_PID", "0x5110"), 0)
SILOFB_MAGIC = b"SILOFB01"
SILOFB_HDR_FMT = "<8sHHBBHI"
SILOFB_HDR_SIZE = struct.calcsize(SILOFB_HDR_FMT)
SERIAL = os.environ.get("ANDROID_SERIAL", "").strip()
DEFAULT_IMG = os.path.normpath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "build", "silo-pixel-boot.img")
)

QEMU_SOCK = os.environ.get("SILO_QEMU_SOCK", "").strip()
import ctypes.util

def _load_libusb():
    cands = [
        "/opt/homebrew/lib/libusb-1.0.dylib",
        "/usr/local/lib/libusb-1.0.dylib",
        "libusb-1.0.so.0",
        "libusb-1.0.so",
    ]
    found = ctypes.util.find_library("usb-1.0")
    if found:
        cands.append(found)
    for path in cands:
        try:
            lib = ctypes.CDLL(path)
            lib.libusb_init.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
            lib.libusb_exit.argtypes = [ctypes.c_void_p]
            lib.libusb_open_device_with_vid_pid.restype = ctypes.c_void_p
            lib.libusb_open_device_with_vid_pid.argtypes = [ctypes.c_void_p, ctypes.c_uint16, ctypes.c_uint16]
            lib.libusb_claim_interface.argtypes = [ctypes.c_void_p, ctypes.c_int]
            lib.libusb_release_interface.argtypes = [ctypes.c_void_p, ctypes.c_int]
            lib.libusb_close.argtypes = [ctypes.c_void_p]
            lib.libusb_bulk_transfer.argtypes = [
                ctypes.c_void_p, ctypes.c_ubyte, ctypes.c_void_p, ctypes.c_int,
                ctypes.POINTER(ctypes.c_int), ctypes.c_uint,
            ]
            return lib
        except OSError:
            continue
    return None

lib_real = _load_libusb()


class _QemuSockHandle:
    def __init__(self, sock):
        self.sock = sock


class _LibProxy:
    def __getattr__(self, name):
        if lib_real is None:
            raise RuntimeError(f"libusb-1.0 not available (needed for {name})")
        return getattr(lib_real, name)

    def libusb_init(self, ctx_ptr):
        if QEMU_SOCK or lib_real is None:
            return 0
        return lib_real.libusb_init(ctx_ptr)

    def libusb_exit(self, ctx):
        if QEMU_SOCK or lib_real is None:
            return None
        return lib_real.libusb_exit(ctx)

    def libusb_release_interface(self, h, iface):
        if isinstance(h, _QemuSockHandle):
            return 0
        return lib_real.libusb_release_interface(h, iface)

    def libusb_close(self, h):
        if isinstance(h, _QemuSockHandle):
            try:
                h.sock.close()
            except OSError:
                pass
            return
        lib_real.libusb_close(h)

    def libusb_bulk_transfer(self, h, ep, buf_ptr, length, transferred_ptr, timeout_ms):
        if not isinstance(h, _QemuSockHandle):
            return lib_real.libusb_bulk_transfer(h, ep, buf_ptr, length, transferred_ptr, timeout_ms)
        if ep == 0x01:
            data = ctypes.string_at(buf_ptr, length)
            h.sock.settimeout(max(0.05, timeout_ms / 1000.0))
            try:
                h.sock.sendall(data)
            except (TimeoutError, socket.timeout):
                transferred_ptr._obj.value = 0
                return -7
            except OSError:
                transferred_ptr._obj.value = 0
                return -1
            transferred_ptr._obj.value = len(data)
            return 0
        else:
            h.sock.settimeout(max(0.005, timeout_ms / 1000.0))
            try:
                chunk = h.sock.recv(length)
            except (TimeoutError, socket.timeout):
                transferred_ptr._obj.value = 0
                return -7
            except OSError:
                transferred_ptr._obj.value = 0
                return -1
            if not chunk:
                transferred_ptr._obj.value = 0
                return -1
            ctypes.memmove(buf_ptr, chunk, len(chunk))
            transferred_ptr._obj.value = len(chunk)
            return 0


lib = _LibProxy()


def _connect_qemu_sock(spec: str, timeout_s=10.0):
    t0 = time.monotonic()
    while time.monotonic() - t0 < timeout_s:
        try:
            if spec.startswith("tcp:"):
                host_port = spec[4:]
                host, _, port_s = host_port.rpartition(":")
                s = socket.create_connection((host or "127.0.0.1", int(port_s)), timeout=1.0)
            else:
                path = spec[5:] if spec.startswith("unix:") else spec
                s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                s.settimeout(1.0)
                s.connect(path)
            return _QemuSockHandle(s)
        except OSError:
            time.sleep(0.1)
    return None


def open_silo(ctx, timeout_s=30.0):
    t0 = time.time()
    if QEMU_SOCK:
        qh = _connect_qemu_sock(QEMU_SOCK, timeout_s)
        return qh, time.time() - t0
    while time.time() - t0 < timeout_s:
        h = lib_real.libusb_open_device_with_vid_pid(ctx, VID, PID)
        if h:
            if lib_real.libusb_claim_interface(h, 0) == 0:
                return h, time.time() - t0
            lib_real.libusb_close(h)
        time.sleep(0.25)
    return None, time.time() - t0


def send_cmd(h, ch):
    tx = (ctypes.c_ubyte * 1)(ord(ch))
    sent = ctypes.c_int(0)
    return lib.libusb_bulk_transfer(h, 0x01, tx, 1, ctypes.byref(sent), 1000)


def read_boot_log(h):
    buf = (ctypes.c_ubyte * 512)()
    # Drain stale telemetry
    for _ in range(40):
        got = ctypes.c_int(0)
        if lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 40) != 0:
            break
    if send_cmd(h, "P") != 0:
        raise RuntimeError("Failed to send 'P'")
    chunks = []
    text = ""
    t0 = time.time()
    while time.time() - t0 < 8.0:
        got = ctypes.c_int(0)
        r = lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 200)
        if r == 0 and got.value > 0:
            chunks.append(bytes(buf[:got.value]))
            text = b"".join(chunks).decode("utf-8", "replace")
            if "<EOF>" in text:
                break
        elif chunks and r == -7:
            break
    return text.split("<EOF>")[0]


def send_payload_read_text(h, payload, timeout_s=5.0, idle_stop_s=0.45, initial_wait_s=1.2):
    buf = (ctypes.c_ubyte * 512)()
    for _ in range(32):
        got = ctypes.c_int(0)
        if lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 25) != 0 or got.value == 0:
            break
    tx = (ctypes.c_ubyte * len(payload)).from_buffer_copy(payload)
    sent = ctypes.c_int(0)
    rc = lib.libusb_bulk_transfer(h, 0x01, tx, len(payload), ctypes.byref(sent), 1000)
    if rc != 0 or sent.value != len(payload):
        raise RuntimeError(f"USB send failed rc={rc} sent={sent.value}/{len(payload)}")
    out = bytearray()
    t0 = time.monotonic()
    t_last = None
    while time.monotonic() - t0 < timeout_s:
        got = ctypes.c_int(0)
        r = lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 150)
        if r == 0 and got.value > 0:
            out.extend(bytes(buf[:got.value]))
            t_last = time.monotonic()
        elif t_last is not None and (time.monotonic() - t_last) >= idle_stop_s:
            break
        elif t_last is None and (time.monotonic() - t0) >= initial_wait_s:
            break
    return out.decode("utf-8", "replace")


def parse_trap_lines(text):
    records = []
    for line in text.splitlines():
        if not (line.startswith("[TRAP] ") or line.startswith("[FATAL_TRAP] ")):
            continue
        rec = {"fatal": line.startswith("[FATAL_TRAP] "), "ts": time.time()}
        for tok in line.split()[1:]:
            if "=" in tok:
                k, v = tok.split("=", 1)
                rec[k] = v
        records.append(rec)
    return records


def has_fastboot_device(out):
    if SERIAL:
        return SERIAL in out
    return any("fastboot" in line for line in out.splitlines())


def wait_fastboot(timeout_s=28.0):
    t0 = time.time()
    while time.time() - t0 < timeout_s:
        out = subprocess.check_output(["fastboot", "devices"], text=True).strip()
        if has_fastboot_device(out):
            return time.time() - t0
        time.sleep(0.3)
    return None


def _fnv1a64(data: bytes) -> int:
    h = 14695981039346656037
    mask = 0xFFFFFFFFFFFFFFFF
    for b in data:
        h ^= b
        h = (h * 1099511628211) & mask
    return h


def parse_and_verify_el1_fb(img_bytes: bytes):
    if len(img_bytes) <= EL1_FB_HDR_SIZE:
        raise ValueError(f"SILOEL1F image too short ({len(img_bytes)} B)")
    magic, plen, ehash, _ = struct.unpack_from("<QQQ40s", img_bytes, 0)
    if magic != EL1_FB_MAGIC:
        raise ValueError(f"Bad SILOEL1F magic: 0x{magic:016x}")
    if plen == 0 or plen > EL1_FB_MAX_LEN or (EL1_FB_HDR_SIZE + plen) != len(img_bytes):
        raise ValueError(f"Invalid SILOEL1F payload len={plen} (file={len(img_bytes)})")
    payload = img_bytes[EL1_FB_HDR_SIZE:]
    got = _fnv1a64(payload)
    if got != ehash:
        raise ValueError(f"SILOEL1F fnv1a64 mismatch: got=0x{got:016x} exp=0x{ehash:016x}")
    return plen, ehash


def chunk_el1_fb_stream(img_bytes: bytes, chunk_size: int = 512):
    stream = b"GF" + img_bytes
    return [stream[i:i + chunk_size] for i in range(0, len(stream), chunk_size)]


def pack_tap_el1(x: int, y: int) -> bytes:
    if not (0 <= x <= 65535 and 0 <= y <= 65535):
        raise ValueError(f"tap-el1 coordinates out of range: ({x}, {y})")
    return b"GT" + struct.pack("<HH", x, y)


def pack_scroll_el1(dy: int) -> bytes:
    if not (-32768 <= dy <= 32767):
        raise ValueError(f"scroll-el1 dy out of range: {dy}")
    return b"GS" + struct.pack("<h", dy)


def pack_key_el1(data: bytes) -> bytes:
    if not (1 <= len(data) <= 32):
        raise ValueError(f"key-el1 payload length must be 1..32 (got {len(data)})")
    return b"GK" + struct.pack("<H", len(data)) + data


def pack_sip_cfg_usb(ip_str: str, port: int = 5060) -> bytes:
    parts = ip_str.strip().split(".")
    if len(parts) != 4:
        raise ValueError(f"Invalid IPv4 address: {ip_str!r}")
    octs = [int(p) for p in parts]
    if any(not (0 <= o <= 255) for o in octs):
        raise ValueError(f"Invalid IPv4 octet in: {ip_str!r}")
    if not (1 <= port <= 65535):
        raise ValueError(f"Invalid SIP port: {port}")
    ip_u32 = (octs[0] << 24) | (octs[1] << 16) | (octs[2] << 8) | octs[3]
    if ip_u32 == 0:
        raise ValueError("SIP gateway IPv4 cannot be 0.0.0.0")
    return b"GV" + struct.pack("<IH", ip_u32, port)


def merge_wan_sip_hosts(out_host: str, sip_domain: str = "") -> tuple[str, str]:
    h = out_host.strip()
    d = sip_domain.strip()
    if not h and d:
        return d, d
    if h and d and "|" not in h and h.lower() != d.lower():
        return f"{h}|{d}", f"{h}|{d}"
    return h, (d if d else h.split("|", 1)[0])


def pack_sip_wan_cfg_usb(
    host: str,
    user: str,
    password: str,
    domain: str = "",
    sip_domain_env: str = "",
    mode: int = 1,
    port: int = 0,
    gw_ip_str: str = "",
    spki_hex: str = "",
) -> bytes:
    if mode not in (1, 2):
        raise ValueError(f"Invalid WAN SIP mode: {mode} (expected 1=UDP or 2=TLS)")
    if not (0 <= port <= 65535):
        raise ValueError(f"Invalid WAN SIP port: {port}")
    gw_ip_u32 = 0
    if gw_ip_str.strip():
        parts = gw_ip_str.strip().split(".")
        if len(parts) != 4:
            raise ValueError(f"Invalid IPv4 address: {gw_ip_str!r}")
        octs = [int(p) for p in parts]
        if any(not (0 <= o <= 255) for o in octs):
            raise ValueError(f"Invalid IPv4 octet in: {gw_ip_str!r}")
        gw_ip_u32 = (octs[0] << 24) | (octs[1] << 16) | (octs[2] << 8) | octs[3]
    eff_host, eff_dom = merge_wan_sip_hosts(host, sip_domain_env)
    if domain.strip():
        eff_dom = domain.strip()
    host_b = eff_host.encode("ascii")
    dom_b = eff_dom.encode("ascii")
    user_b = user.strip().encode("ascii")
    pass_b = password.encode("utf-8")
    if len(host_b) > 64 or len(dom_b) > 64 or len(user_b) > 64 or len(pass_b) > 96:
        raise ValueError("WAN SIP field exceeds USB GW wire limits (host/dom/user<=64, pass<=96)")
    pin_b = b""
    if spki_hex.strip():
        pin_b = bytes.fromhex(spki_hex.strip())
        if len(pin_b) != 32:
            raise ValueError(f"SPKI SHA-256 pin must be 32 bytes (got {len(pin_b)})")
    hdr = struct.pack(
        "<BIHBBBBB",
        mode,
        gw_ip_u32,
        port,
        len(host_b),
        len(dom_b),
        len(user_b),
        len(pass_b),
        1 if pin_b else 0,
    )
    return b"GW" + hdr + pin_b + host_b + dom_b + user_b + pass_b


SMVC_MAGIC = 0x43564D53
SMVC_VERSION = 1
DEFAULT_MV_ORIGIN = "https://v3.wuli.nu"
DEFAULT_MV_CF_ENV_PATH = os.path.expanduser("~/.silo/mv_cf_access.env")


def pack_unlock_pin_usb(pin: str) -> bytes:
    s = pin.strip()
    if not (4 <= len(s) <= 12) or not s.isdigit():
        raise ValueError("Boot PIN must be 4..12 ASCII digits")
    return b"GU" + bytes([len(s)]) + s.encode("ascii")


def fetch_tls_spki_sha256(host: str, port: int = 443, timeout_s: float = 8.0) -> bytes:
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    with socket.create_connection((host, port), timeout=timeout_s) as raw_sock:
        with ctx.wrap_socket(raw_sock, server_hostname=host) as tls_sock:
            cert_der = tls_sock.getpeercert(binary_form=True)
    if not cert_der:
        raise RuntimeError(f"No leaf certificate returned by {host}:{port}")
    pem_pub = subprocess.check_output(
        ["/usr/bin/openssl", "x509", "-inform", "DER", "-pubkey", "-noout"],
        input=cert_der,
        stderr=subprocess.PIPE,
    )
    lines = [
        ln.strip() for ln in pem_pub.decode("ascii").splitlines()
        if ln.strip() and not ln.strip().startswith("-----")
    ]
    spki_der = base64.b64decode("".join(lines))
    if not spki_der:
        raise RuntimeError(f"Failed to extract SPKI DER for {host}:{port}")
    return hashlib.sha256(spki_der).digest()


def load_cf_access_env(env_path: str | None = None) -> tuple[str, str]:
    vals: dict[str, str] = {}
    chosen = env_path
    if chosen is None and os.path.exists(DEFAULT_MV_CF_ENV_PATH):
        chosen = DEFAULT_MV_CF_ENV_PATH
    if chosen:
        with open(chosen, "r", encoding="utf-8") as fh:
            for raw_line in fh:
                line = raw_line.strip()
                if not line or line.startswith("#"):
                    continue
                if line.startswith("export "):
                    line = line[7:].strip()
                if "=" not in line:
                    continue
                k, v = line.split("=", 1)
                vals[k.strip()] = v.strip().strip('"').strip("'")
    cf_id = vals.get("CF_ACCESS_CLIENT_ID", os.environ.get("CF_ACCESS_CLIENT_ID", "")).strip()
    cf_sec = vals.get("CF_ACCESS_CLIENT_SECRET", os.environ.get("CF_ACCESS_CLIENT_SECRET", "")).strip()
    return cf_id, cf_sec


def pack_smvc_blob(
    origin: str,
    spki_pin: bytes = b"",
    cf_id: str = "",
    cf_sec: str = "",
    dev_id: str = "",
    dev_sec: bytes = b"",
    dev_key: bytes = b"",
    dev_name: str = "Silo Phone",
    http_ip: int = 0,
    http_port: int = 0,
    zone_off_sec: int = 0,
) -> bytes:
    def _u16b(data: bytes, max_len: int, name: str) -> bytes:
        if len(data) > max_len:
            raise ValueError(f"SMVC field {name} exceeds {max_len} B (got {len(data)})")
        return struct.pack("<H", len(data)) + data

    origin_b = origin.strip().rstrip("/").encode("utf-8")
    if not origin_b or not (origin_b.startswith(b"https://") or origin_b.startswith(b"http://")):
        raise ValueError(f"Invalid MailVault origin URL: {origin!r}")
    if spki_pin and len(spki_pin) != 32:
        raise ValueError(f"SPKI pin must be 32 bytes (got {len(spki_pin)})")
    if dev_sec and len(dev_sec) != 32:
        raise ValueError(f"dev_sec must be 32 bytes (got {len(dev_sec)})")
    if dev_key and len(dev_key) != 32:
        raise ValueError(f"dev_key must be 32 bytes (got {len(dev_key)})")
    zone_u32 = zone_off_sec & 0xFFFFFFFF
    hdr = struct.pack("<IHHII", SMVC_MAGIC, SMVC_VERSION, http_port & 0xFFFF, http_ip & 0xFFFFFFFF, zone_u32)
    blob = (
        hdr
        + _u16b(origin_b, 128, "origin")
        + _u16b(spki_pin, 32, "spkiPin")
        + _u16b(cf_id.encode("utf-8"), 128, "cfId")
        + _u16b(cf_sec.encode("utf-8"), 128, "cfSec")
        + _u16b(dev_id.encode("utf-8"), 64, "devId")
        + _u16b(dev_sec, 32, "devSec")
        + _u16b(dev_key, 32, "devKey")
        + _u16b(dev_name.encode("utf-8"), 64, "devName")
    )
    if len(blob) > 1350:
        raise ValueError(f"SMVC blob too large: {len(blob)} B")
    return blob


def pack_mv_cfg_usb(smvc_blob: bytes) -> bytes:
    if not (16 <= len(smvc_blob) <= 1500):
        raise ValueError(f"SMVC blob size out of range: {len(smvc_blob)}")
    return b"GM" + struct.pack("<H", len(smvc_blob)) + smvc_blob


def build_mv_cfg_from_args(args: list[str]) -> tuple[bytes, str, str, bool]:
    origin = DEFAULT_MV_ORIGIN
    cf_env_path = None
    spki_hex = None
    dev_name = "Silo Phone"
    dev_id = ""
    dev_sec = b""
    dev_key = b""
    tz_off = int(time.localtime().tm_gmtoff)
    ai = 0
    origin_set = False
    while ai < len(args):
        tok = args[ai]
        if tok == "--cf-env" and ai + 1 < len(args):
            cf_env_path = args[ai + 1]
            ai += 2
        elif tok == "--spki-hex" and ai + 1 < len(args):
            spki_hex = args[ai + 1].strip()
            ai += 2
        elif tok == "--device-name" and ai + 1 < len(args):
            dev_name = args[ai + 1]
            ai += 2
        elif tok == "--dev-id" and ai + 1 < len(args):
            dev_id = args[ai + 1].strip()
            ai += 2
        elif tok == "--dev-sec-hex" and ai + 1 < len(args):
            dev_sec = bytes.fromhex(args[ai + 1].strip())
            ai += 2
        elif tok == "--dev-key-hex" and ai + 1 < len(args):
            dev_key = bytes.fromhex(args[ai + 1].strip())
            ai += 2
        elif tok == "--tz-offset-sec" and ai + 1 < len(args):
            tz_off = int(args[ai + 1], 0)
            ai += 2
        elif tok.startswith("--"):
            raise ValueError(f"Unknown mv-cfg option: {tok}")
        elif not origin_set:
            origin = tok.strip().rstrip("/")
            origin_set = True
            ai += 1
        else:
            raise ValueError(f"Unexpected mv-cfg argument: {tok}")
    parsed = urllib.parse.urlparse(origin)
    if parsed.scheme not in ("https", "http") or not parsed.hostname:
        raise ValueError(f"Invalid MailVault origin URL: {origin!r}")
    port = parsed.port or (443 if parsed.scheme == "https" else 80)
    if spki_hex is not None:
        spki_pin = bytes.fromhex(spki_hex) if spki_hex else b""
    elif parsed.scheme == "https":
        spki_pin = fetch_tls_spki_sha256(parsed.hostname, port)
    else:
        spki_pin = b""
    cf_id, cf_sec = load_cf_access_env(cf_env_path)
    has_cf = bool(cf_id and cf_sec)
    if bool(cf_id) != bool(cf_sec):
        raise ValueError("Both CF_ACCESS_CLIENT_ID and CF_ACCESS_CLIENT_SECRET must be set together")
    blob = pack_smvc_blob(
        origin=origin,
        spki_pin=spki_pin,
        cf_id=cf_id if has_cf else "",
        cf_sec=cf_sec if has_cf else "",
        dev_id=dev_id,
        dev_sec=dev_sec,
        dev_key=dev_key,
        dev_name=dev_name,
        zone_off_sec=tz_off,
    )
    return pack_mv_cfg_usb(blob), origin, spki_pin.hex(), has_cf


MV_KIT_ALPHABET = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"
MV_FEWEST_ROUNDS = 600000


def parse_mv_recovery_kit(typed: str) -> bytes | None:
    """Matches MailVault v3 `Vault.kitOf?`: 36 Crockford base32 chars -> 20-byte kit + 2-byte SHA-256 check."""
    cleaned = [c for c in typed.strip().upper() if c not in ("-", " ")]
    if len(cleaned) != 36:
        return None
    n = 0
    for c in cleaned:
        if c == "O":
            c = "0"
        elif c in ("I", "L"):
            c = "1"
        idx = MV_KIT_ALPHABET.find(c)
        if idx < 0:
            return None
        n = n * 32 + idx
    if n % 16 != 0:
        return None
    n //= 16
    out = bytearray(22)
    for i in range(21, -1, -1):
        out[i] = n % 256
        n //= 256
    k = bytes(out[:20])
    if bytes(out[20:22]) != hashlib.sha256(k).digest()[:2]:
        return None
    return k


MV_SWIFT_CRYPTO_SRC = r'''
import CommonCrypto
import CryptoKit
import Foundation
import Security

func hexOf(_ d: Data) -> String { d.map { String(format: "%02x", $0) }.joined() }

func fromHex(_ s: String) -> Data? {
  let chars = Array(s)
  guard chars.count % 2 == 0 else { return nil }
  var out = Data(capacity: chars.count / 2)
  var i = 0
  while i < chars.count {
    guard let b = UInt8(String(chars[i...i+1]), radix: 16) else { return nil }
    out.append(b)
    i += 2
  }
  return out
}

func symData(_ k: SymmetricKey) -> Data { k.withUnsafeBytes { Data($0) } }

func randBytes(_ n: Int) -> Data {
  var b = Data(count: n)
  let rc = b.withUnsafeMutableBytes { SecRandomCopyBytes(kSecRandomDefault, n, $0.baseAddress!) }
  precondition(rc == errSecSuccess)
  return b
}

func fail(_ msg: String) -> Never {
  let obj: [String: Any] = ["ok": false, "error": msg]
  if let d = try? JSONSerialization.data(withJSONObject: obj), let s = String(data: d, encoding: .utf8) {
    print(s)
  }
  exit(1)
}

func deriveOpener(by: String, master: Data) -> (P256.KeyAgreement.PrivateKey, Data) {
  let masterKey = SymmetricKey(data: master)
  var holderKey: P256.KeyAgreement.PrivateKey? = nil
  for i in 0..<8 {
    let cand = HKDF<SHA256>.deriveKey(
      inputKeyMaterial: masterKey, salt: Data(),
      info: Data("MailVault 3 holder \(i)".utf8), outputByteCount: 32
    )
    if let k = try? P256.KeyAgreement.PrivateKey(rawRepresentation: symData(cand)) {
      holderKey = k
      break
    }
  }
  guard let hk = holderKey else { fail("failed to derive P-256 opener key") }
  let proof = symData(HKDF<SHA256>.deriveKey(
    inputKeyMaterial: masterKey, salt: Data(),
    info: Data("MailVault 3 proof".utf8), outputByteCount: 32
  ))
  return (hk, proof)
}

func pbkdf2Master(password: Data, salt: Data, rounds: UInt32) -> Data {
  var out = Data(count: 32)
  let rc: Int32 = out.withUnsafeMutableBytes { outPtr in
    password.withUnsafeBytes { pwPtr in
      salt.withUnsafeBytes { saltPtr in
        CCKeyDerivationPBKDF(
          CCPBKDFAlgorithm(kCCPBKDF2),
          pwPtr.bindMemory(to: Int8.self).baseAddress, password.count,
          saltPtr.bindMemory(to: UInt8.self).baseAddress, salt.count,
          CCPseudoRandomAlgorithm(kCCPRFHmacAlgSHA256),
          rounds,
          outPtr.bindMemory(to: UInt8.self).baseAddress, 32
        )
      }
    }
  }
  guard rc == kCCSuccess else { fail("PBKDF2 failed: \(rc)") }
  return out
}

func resealKeys(holderId: String, holderKey: P256.KeyAgreement.PrivateKey, items: [[String: Any]]) -> [String: Any] {
  let suite = HPKE.Ciphersuite.P256_SHA256_AES_GCM_256
  let info = Data("MailVault 3 key".utf8)
  let devKey = P256.KeyAgreement.PrivateKey()
  let devId = hexOf(randBytes(16))
  let devSec = randBytes(32)
  var outKeys: [[String: Any]] = []
  for item in items {
    guard let epoch = item["epoch"] as? Int,
          let pubB64 = item["public"] as? String,
          let sealedB64 = item["sealed"] as? String,
          let pubData = Data(base64Encoded: pubB64),
          let sealedData = Data(base64Encoded: sealedB64),
          sealedData.count >= 65 + 16 else {
      fail("malformed key entry from vault")
    }
    let enc = sealedData.prefix(65)
    let ct = sealedData.dropFirst(65)
    let aadIn = Data("\(epoch)\n\(holderId)".utf8)
    guard var rec = try? HPKE.Recipient(privateKey: holderKey, ciphersuite: suite, info: info, encapsulatedKey: enc),
          let epochPriv = try? rec.open(ct, authenticating: aadIn),
          let epochKey = try? P256.KeyAgreement.PrivateKey(rawRepresentation: epochPriv),
          epochKey.publicKey.x963Representation == pubData else {
      fail("failed to open epoch \(epoch) key (wrong passphrase/kit or corrupted seal)")
    }
    let aadOut = Data("\(epoch)\n\(devId)".utf8)
    guard var snd = try? HPKE.Sender(recipientKey: devKey.publicKey, ciphersuite: suite, info: info),
          let newCt = try? snd.seal(epochPriv, authenticating: aadOut),
          snd.encapsulatedKey.count == 65 else {
      fail("failed to reseal epoch \(epoch) key for new device")
    }
    let locked = snd.encapsulatedKey + newCt
    outKeys.append(["epoch": epoch, "holder": devId, "sealed": locked.base64EncodedString()])
  }
  return [
    "ok": true,
    "dev_id": devId,
    "dev_pub_b64": devKey.publicKey.x963Representation.base64EncodedString(),
    "dev_sec_b64": devSec.base64EncodedString(),
    "dev_sec_hex": hexOf(devSec),
    "dev_key_hex": hexOf(devKey.rawRepresentation),
    "keys": outKeys,
  ]
}

let rawIn = FileHandle.standardInput.readDataToEndOfFile()
guard let req = (try? JSONSerialization.jsonObject(with: rawIn)) as? [String: Any],
      let mode = req["mode"] as? String else {
  fail("invalid JSON request")
}

var resp: [String: Any] = [:]
if mode == "derive_opener" {
  if let kitHex = req["kit_hex"] as? String, let kitData = fromHex(kitHex) {
    let master = symData(HKDF<SHA256>.deriveKey(
      inputKeyMaterial: SymmetricKey(data: kitData), salt: Data(),
      info: Data("MailVault 3 kit".utf8), outputByteCount: 32
    ))
    let (hk, proof) = deriveOpener(by: "kit", master: master)
    resp = ["ok": true, "by": "kit", "holder_priv_hex": hexOf(hk.rawRepresentation), "proof_b64": proof.base64EncodedString()]
  } else if let typed = req["typed"] as? String,
            let saltB64 = req["salt_b64"] as? String,
            let saltData = Data(base64Encoded: saltB64),
            let rounds = req["rounds"] as? Int, rounds > 0 {
    let master = pbkdf2Master(password: Data(typed.utf8), salt: saltData, rounds: UInt32(rounds))
    let (hk, proof) = deriveOpener(by: "passphrase", master: master)
    resp = ["ok": true, "by": "passphrase", "holder_priv_hex": hexOf(hk.rawRepresentation), "proof_b64": proof.base64EncodedString()]
  } else {
    fail("missing derive_opener inputs")
  }
} else if mode == "reseal_for_device" {
  guard let holderId = req["holder_id"] as? String,
        let privHex = req["holder_priv_hex"] as? String,
        let privData = fromHex(privHex),
        let hk = try? P256.KeyAgreement.PrivateKey(rawRepresentation: privData),
        let keys = req["keys"] as? [[String: Any]] else {
    fail("missing reseal_for_device inputs")
  }
  resp = resealKeys(holderId: holderId, holderKey: hk, items: keys)
} else if mode == "selftest" {
  let salt = Data(0..<16)
  let master = pbkdf2Master(password: Data("abandon scalar vector test words alpha".utf8), salt: salt, rounds: 1000)
  let (hk, proof) = deriveOpener(by: "passphrase", master: master)
  let epochKey = P256.KeyAgreement.PrivateKey()
  let suite = HPKE.Ciphersuite.P256_SHA256_AES_GCM_256
  let info = Data("MailVault 3 key".utf8)
  guard var snd = try? HPKE.Sender(recipientKey: hk.publicKey, ciphersuite: suite, info: info),
        let ct = try? snd.seal(epochKey.rawRepresentation, authenticating: Data("1\nholder01".utf8)) else {
    fail("selftest seal failed")
  }
  let locked = snd.encapsulatedKey + ct
  let out = resealKeys(holderId: "holder01", holderKey: hk, items: [[
    "epoch": 1,
    "public": epochKey.publicKey.x963Representation.base64EncodedString(),
    "sealed": locked.base64EncodedString(),
  ]])
  guard let devKeyHex = out["dev_key_hex"] as? String,
        let devKeyData = fromHex(devKeyHex),
        let devKey = try? P256.KeyAgreement.PrivateKey(rawRepresentation: devKeyData),
        let devId = out["dev_id"] as? String,
        let outKeys = out["keys"] as? [[String: Any]],
        let sealed2B64 = outKeys.first?["sealed"] as? String,
        let sealed2 = Data(base64Encoded: sealed2B64),
        var rec2 = try? HPKE.Recipient(privateKey: devKey, ciphersuite: suite, info: info, encapsulatedKey: sealed2.prefix(65)),
        let opened = try? rec2.open(sealed2.dropFirst(65), authenticating: Data("1\n\(devId)".utf8)),
        opened == epochKey.rawRepresentation,
        proof.count == 32 else {
    fail("selftest reseal verify failed")
  }
  resp = ["ok": true, "verified": true]
} else {
  fail("unknown mode: \(mode)")
}

let outData = try JSONSerialization.data(withJSONObject: resp)
print(String(data: outData, encoding: .utf8)!)
'''


def run_mv_swift_crypto(mode: str, payload: dict) -> dict:
    req = dict(payload)
    req["mode"] = mode
    fd, tmp_path = tempfile.mkstemp(prefix="silo_mv_", suffix=".swift")
    try:
        os.chmod(tmp_path, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(MV_SWIFT_CRYPTO_SRC)
        r = subprocess.run(
            ["/usr/bin/xcrun", "swift", "-target", "arm64-apple-macosx14.0", tmp_path],
            input=json.dumps(req),
            text=True,
            capture_output=True,
            timeout=60,
        )
    finally:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
    out_lines = [ln.strip() for ln in (r.stdout or "").splitlines() if ln.strip()]
    if r.returncode != 0 or not out_lines:
        err_msg = (out_lines[-1] if out_lines else "") or (r.stderr or "").strip()
        raise RuntimeError(f"MailVault Swift CryptoKit helper failed: {err_msg}")
    res = json.loads(out_lines[-1])
    if not res.get("ok"):
        raise RuntimeError(f"MailVault crypto error: {res.get('error', 'unknown')}")
    return res


def _mv_api_json(origin: str, method: str, path: str, cf_jwt: str, body_obj: dict | None = None) -> dict:
    url = origin.rstrip("/") + path
    hdrs = {
        "cf-access-token": cf_jwt,
        "Accept": "application/json",
        "User-Agent": "MailVault-Silo/1.0",
    }
    data = None
    if body_obj is not None:
        data = json.dumps(body_obj).encode("utf-8")
        hdrs["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=hdrs, method=method)
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            raw = resp.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        raw = e.read().decode("utf-8", "replace")
        raise RuntimeError(f"{method} {path} -> HTTP {e.code}: {raw[:200]}") from None
    obj = json.loads(raw)
    if not obj.get("ok"):
        raise RuntimeError(f"{method} {path} refused: {obj.get('error', raw[:200])}")
    return obj


def enroll_and_build_mv_cfg(args: list[str]) -> tuple[bytes, str, str, bool, str, str]:
    origin = DEFAULT_MV_ORIGIN
    cf_env_path = None
    spki_hex = None
    dev_name = "Silo Phone"
    tz_off = int(time.localtime().tm_gmtoff)
    ai = 0
    origin_set = False
    while ai < len(args):
        tok = args[ai]
        if tok == "--cf-env" and ai + 1 < len(args):
            cf_env_path = args[ai + 1]
            ai += 2
        elif tok == "--spki-hex" and ai + 1 < len(args):
            spki_hex = args[ai + 1].strip()
            ai += 2
        elif tok == "--device-name" and ai + 1 < len(args):
            dev_name = args[ai + 1]
            ai += 2
        elif tok == "--tz-offset-sec" and ai + 1 < len(args):
            tz_off = int(args[ai + 1], 0)
            ai += 2
        elif tok.startswith("--"):
            raise ValueError(f"Unknown mv-enroll option: {tok}")
        elif not origin_set:
            origin = tok.strip().rstrip("/")
            origin_set = True
            ai += 1
        else:
            raise ValueError(f"Unexpected mv-enroll argument: {tok}")

    parsed = urllib.parse.urlparse(origin)
    if parsed.scheme != "https" or not parsed.hostname:
        raise ValueError(f"MailVault origin must be https://... (got {origin!r})")
    port = parsed.port or 443
    spki_pin = bytes.fromhex(spki_hex) if spki_hex is not None else fetch_tls_spki_sha256(parsed.hostname, port)
    cf_id, cf_sec = load_cf_access_env(cf_env_path)
    has_cf = bool(cf_id and cf_sec)
    if bool(cf_id) != bool(cf_sec):
        raise ValueError("Both CF_ACCESS_CLIENT_ID and CF_ACCESS_CLIENT_SECRET must be set together")

    tok_res = subprocess.run(
        ["cloudflared", "access", "token", f"-app={origin}"],
        capture_output=True,
        text=True,
        timeout=15,
    )
    cf_jwt = (tok_res.stdout or "").strip()
    if tok_res.returncode != 0 or len(cf_jwt.split(".")) != 3:
        raise RuntimeError(f"No valid cloudflared Access token for {origin}. Run: cloudflared access login {origin}")

    typed = os.environ.get("SILO_MV_PASSPHRASE")
    if typed is None:
        typed = getpass.getpass("MailVault Passphrase (or Recovery Kit): ")
    typed = typed.strip()
    if not typed:
        raise ValueError("Empty passphrase / recovery kit")

    kit_bytes = parse_mv_recovery_kit(typed)
    if kit_bytes is not None:
        opener = run_mv_swift_crypto("derive_opener", {"kit_hex": kit_bytes.hex()})
    else:
        if not all(32 <= ord(c) <= 126 for c in typed):
            raise ValueError("Passphrase must contain only printable ASCII characters")
        rec = _mv_api_json(origin, "GET", "/api/recipe", cf_jwt)
        rounds = int(rec.get("rounds", 0))
        if rounds < MV_FEWEST_ROUNDS:
            raise RuntimeError(f"Refusing unsafe PBKDF2 rounds from vault: {rounds}")
        salt_b64 = rec.get("salt", "")
        opener = run_mv_swift_crypto("derive_opener", {"typed": typed, "salt_b64": salt_b64, "rounds": rounds})

    by_kind = opener["by"]
    proof_b64 = opener["proof_b64"]
    holder_priv_hex = opener["holder_priv_hex"]

    unl = _mv_api_json(origin, "POST", "/api/unlock", cf_jwt, {"by": by_kind, "proof": proof_b64})
    holder_id = unl["holder"]
    vault_keys = unl.get("keys", [])
    if not vault_keys:
        raise RuntimeError("Vault returned no epoch keys on /api/unlock")

    resealed = run_mv_swift_crypto(
        "reseal_for_device",
        {"holder_id": holder_id, "holder_priv_hex": holder_priv_hex, "keys": vault_keys},
    )
    dev_id = resealed["dev_id"]
    _mv_api_json(
        origin,
        "POST",
        "/api/devices",
        cf_jwt,
        {
            "by": by_kind,
            "proof": proof_b64,
            "device": {
                "id": dev_id,
                "name": dev_name,
                "public": resealed["dev_pub_b64"],
                "secret": resealed["dev_sec_b64"],
            },
            "keys": resealed["keys"],
        },
    )

    blob = pack_smvc_blob(
        origin=origin,
        spki_pin=spki_pin,
        cf_id=cf_id if has_cf else "",
        cf_sec=cf_sec if has_cf else "",
        dev_id=dev_id,
        dev_sec=bytes.fromhex(resealed["dev_sec_hex"]),
        dev_key=bytes.fromhex(resealed["dev_key_hex"]),
        dev_name=dev_name,
        zone_off_sec=tz_off,
    )
    return pack_mv_cfg_usb(blob), origin, spki_pin.hex(), has_cf, dev_id, dev_name


def pack_cloud_provision_usb(host: str, dev_id: str, port: int = 443, https: bool = True,
                             override_ip: str = "", spki_pin_hex: str = "") -> bytes:
    host_b = host.encode("utf-8")
    dev_b = dev_id.encode("utf-8")
    pin_b = bytes.fromhex(spki_pin_hex) if spki_pin_hex else b""
    if not (1 <= len(host_b) <= 64):
        raise ValueError("host must be 1..64 bytes")
    if not (1 <= len(dev_b) <= 64):
        raise ValueError("device_id must be 1..64 bytes")
    if https and len(pin_b) != 32:
        raise ValueError("https=True requires 32-byte SPKI SHA-256 pin")
    if (not https) and len(pin_b) not in (0, 32):
        raise ValueError("spki_pin must be 0 or 32 bytes")
    ip_u32 = 0
    if override_ip:
        parts = [int(x) for x in override_ip.strip().split(".")]
        if len(parts) != 4 or any(not (0 <= p <= 255) for p in parts):
            raise ValueError(f"bad override_ip: {override_ip}")
        ip_u32 = (parts[0] << 24) | (parts[1] << 16) | (parts[2] << 8) | parts[3]
    flags = 1 if https else 0
    body = struct.pack("<BIHBBB", flags, ip_u32, port, len(host_b), len(dev_b), len(pin_b)) + host_b + dev_b + pin_b
    return b"GY\x02" + struct.pack("<H", len(body)) + body


def resolve_usb_pid(board=None, pid_str=None) -> int:
    if pid_str is not None:
        s = pid_str.strip()
        if s.lower().startswith("0x"):
            return int(s, 16)
        if s in ("5110", "5111", "5112"):
            return int(s, 16)
        return int(s, 0)
    if board is not None:
        b = board.strip().lower()
        if b not in BOARD_PIDS:
            raise ValueError(f"Unknown board '{board}' (expected stallion, komodo, or bpi-r4)")
        return BOARD_PIDS[b]
    return int(os.environ.get("SILO_USB_PID", "0x5110"), 0)


def pack_screenshot_cmd(scale: int = 2) -> bytes:
    if scale not in (1, 2, 4):
        raise ValueError(f"screenshot scale must be 1, 2, or 4 (got {scale})")
    return b"GR" + bytes([scale])


def parse_silofb01_frame(blob: bytes):
    if len(blob) < SILOFB_HDR_SIZE:
        raise ValueError(f"SILOFB01 response too short ({len(blob)} B)")
    magic, w, h, scale, fmt, reserved, byte_len = struct.unpack_from(SILOFB_HDR_FMT, blob, 0)
    if magic != SILOFB_MAGIC:
        raise ValueError(f"Bad SILOFB01 magic: {magic!r}")
    if fmt != 1:
        raise ValueError(f"Unsupported SILOFB01 fmt={fmt} (expected 1=RGB24)")
    if scale not in (1, 2, 4):
        raise ValueError(f"Unsupported SILOFB01 scale={scale}")
    if w == 0 or h == 0:
        raise ValueError(f"Empty framebuffer dimensions: {w}x{h}")
    expected = w * h * 3
    if byte_len != expected:
        raise ValueError(f"SILOFB01 byteLen mismatch: got={byte_len} exp={expected}")
    if len(blob) < SILOFB_HDR_SIZE + byte_len:
        raise ValueError(f"Truncated SILOFB01 payload: got={len(blob) - SILOFB_HDR_SIZE} exp={byte_len}")
    return w, h, scale, blob[SILOFB_HDR_SIZE:SILOFB_HDR_SIZE + byte_len]


def _png_chunk(tag: bytes, data: bytes) -> bytes:
    crc = zlib.crc32(tag + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", crc)


def encode_png_rgb24(w: int, h: int, rgb: bytes) -> bytes:
    if w <= 0 or h <= 0:
        raise ValueError(f"Invalid PNG dimensions: {w}x{h}")
    row_bytes = w * 3
    if len(rgb) != row_bytes * h:
        raise ValueError(f"RGB24 buffer size {len(rgb)} != {w}*{h}*3 ({row_bytes * h})")
    ihdr = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
    scanlines = b"".join(b"\x00" + rgb[y * row_bytes:(y + 1) * row_bytes] for y in range(h))
    idat = zlib.compress(scanlines, level=6)
    return b"\x89PNG\r\n\x1a\n" + _png_chunk(b"IHDR", ihdr) + _png_chunk(b"IDAT", idat) + _png_chunk(b"IEND", b"")


def capture_screenshot(h, scale: int = 2, timeout_s: float = 20.0):
    drain_buf = (ctypes.c_ubyte * 512)()
    for _ in range(32):
        got = ctypes.c_int(0)
        if lib.libusb_bulk_transfer(h, 0x81, drain_buf, 512, ctypes.byref(got), 25) != 0 or got.value == 0:
            break
    cmd = pack_screenshot_cmd(scale)
    tx = (ctypes.c_ubyte * len(cmd)).from_buffer_copy(cmd)
    sent = ctypes.c_int(0)
    rc = lib.libusb_bulk_transfer(h, 0x01, tx, len(cmd), ctypes.byref(sent), 1000)
    if rc != 0 or sent.value != len(cmd):
        raise RuntimeError(f"USB GR send failed rc={rc} sent={sent.value}/{len(cmd)}")
    rx_buf = (ctypes.c_ubyte * 4096)()
    out = bytearray()
    expected_total = None
    t0 = time.monotonic()
    while time.monotonic() - t0 < timeout_s:
        got = ctypes.c_int(0)
        r = lib.libusb_bulk_transfer(h, 0x81, rx_buf, 4096, ctypes.byref(got), 300)
        if r == 0 and got.value > 0:
            out.extend(bytes(rx_buf[:got.value]))
            if expected_total is None and len(out) >= SILOFB_HDR_SIZE:
                if not out.startswith(SILOFB_MAGIC):
                    idx = out.find(SILOFB_MAGIC)
                    if idx > 0:
                        del out[:idx]
                if len(out) >= SILOFB_HDR_SIZE:
                    magic, w, hh, sc, fmt, _, byte_len = struct.unpack_from(SILOFB_HDR_FMT, out, 0)
                    if magic != SILOFB_MAGIC:
                        if isinstance(h, _QemuSockHandle) and len(out) < 8192:
                            continue
                        raise RuntimeError(f"Unexpected GR magic: {bytes(out[:8])!r}")
                    if w == 0 or hh == 0:
                        raise RuntimeError(f"Device reported empty OLED surface ({w}x{hh})")
                    expected_total = SILOFB_HDR_SIZE + byte_len
            if expected_total is not None and len(out) >= expected_total:
                break
        elif expected_total is not None and len(out) >= expected_total:
            break
    if expected_total is None or len(out) < expected_total:
        raise TimeoutError(f"Timed out reading SILOFB01 frame (got {len(out)}/{expected_total} bytes)")
    return parse_silofb01_frame(bytes(out))


def capture_hit_tree(h, timeout_s: float = 8.0) -> dict:
    drain_buf = (ctypes.c_ubyte * 512)()
    for _ in range(32):
        got = ctypes.c_int(0)
        if lib.libusb_bulk_transfer(h, 0x81, drain_buf, 512, ctypes.byref(got), 20) != 0 or got.value == 0:
            break
    cmd = b"GH"
    tx = (ctypes.c_ubyte * len(cmd)).from_buffer_copy(cmd)
    sent = ctypes.c_int(0)
    rc = lib.libusb_bulk_transfer(h, 0x01, tx, len(cmd), ctypes.byref(sent), 1000)
    if rc != 0 or sent.value != len(cmd):
        raise RuntimeError(f"USB GH send failed rc={rc} sent={sent.value}/{len(cmd)}")
    rx_buf = (ctypes.c_ubyte * 4096)()
    out = bytearray()
    expected_total = None
    t0 = time.monotonic()
    while time.monotonic() - t0 < timeout_s:
        got = ctypes.c_int(0)
        r = lib.libusb_bulk_transfer(h, 0x81, rx_buf, 4096, ctypes.byref(got), 250)
        if r == 0 and got.value > 0:
            out.extend(bytes(rx_buf[:got.value]))
            if expected_total is None and len(out) >= 8:
                if not out.startswith(b"SHT1"):
                    idx = out.find(b"SHT1")
                    if idx > 0:
                        del out[:idx]
                if len(out) >= 8 and out.startswith(b"SHT1"):
                    blen = struct.unpack_from("<I", out, 4)[0]
                    expected_total = 8 + blen
            if expected_total is not None and len(out) >= expected_total:
                break
        elif expected_total is not None and len(out) >= expected_total:
            break
    if expected_total is None or len(out) < expected_total:
        raise TimeoutError(f"Timed out reading SHT1 hit-tree (got {len(out)}/{expected_total} bytes)")
    payload = bytes(out[8:expected_total])
    if not payload:
        return {"kind": "empty", "nodes": [], "issues": []}
    return json.loads(payload.decode("utf-8", "replace"))


def load_elf_symbols(elf_path: str):
    data = open(elf_path, "rb").read()
    if data[:4] == b"\x7fELF" and len(data) >= 64 and data[4] == 2 and data[5] == 1:
        e_shoff, = struct.unpack_from("<Q", data, 40)
        e_shentsize, e_shnum = struct.unpack_from("<HH", data, 58)
        secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
        best_by_addr = {}
        for s in secs:
            if s[1] == 2:  # SHT_SYMTAB
                strtab = secs[s[6]][4]
                for o in range(s[4], s[4] + s[5], s[9]):
                    st_name, st_info, _, st_shndx, st_val, st_sz = struct.unpack_from("<IBBHQQ", data, o)
                    if st_shndx == 0 or st_name == 0 or st_shndx >= len(secs):
                        continue
                    if (secs[st_shndx][2] & 0x4) == 0:  # SHF_EXECINSTR
                        continue
                    st_type = st_info & 0xF
                    if st_type not in (0, 2):
                        continue
                    end = data.find(b"\x00", strtab + st_name)
                    if end < 0:
                        continue
                    nm = data[strtab + st_name:end].decode("utf-8", "replace")
                    if not nm or nm.startswith("$") or nm.startswith(".L"):
                        continue
                    prio = (
                        1 if (st_type == 2 and not nm.startswith("OUTLINED_FUNCTION_")) else 0,
                        1 if not nm.startswith("OUTLINED_FUNCTION_") else 0,
                        1 if st_type == 2 else 0,
                        1 if st_sz > 0 else 0,
                    )
                    prev = best_by_addr.get(st_val)
                    if prev is None or prio > prev[0]:
                        best_by_addr[st_val] = (prio, st_val, st_sz, nm)
        if best_by_addr:
            items = sorted((v[1], v[2], v[3]) for v in best_by_addr.values())
            return [it[0] for it in items], items
    for tool in ("llvm-nm", "nm"):
        try:
            out = subprocess.check_output([tool, "-n", elf_path], text=True, stderr=subprocess.DEVNULL)
            items = []
            for line in out.splitlines():
                parts = line.split()
                if len(parts) >= 3 and parts[1].lower() in ("t", "w"):
                    items.append((int(parts[0], 16), 0, parts[2]))
            if items:
                items.sort(key=lambda x: x[0])
                return [it[0] for it in items], items
        except (OSError, subprocess.CalledProcessError):
            continue
    raise RuntimeError(f"Could not extract symbols from ELF: {elf_path}")


def resolve_symbol(addrs, metas, offset: int) -> str:
    idx = bisect.bisect_right(addrs, offset) - 1
    if idx < 0:
        return f"<unknown>+0x{offset:x}"
    sym_addr, _, sym_name = metas[idx]
    return f"{sym_name}+0x{offset - sym_addr:x}"


_HEX_OFF_RE = re.compile(r"\+0x([0-9a-fA-F]+)(?!\s*\[)")


def symbolize_text(addrs, metas, text: str) -> str:
    def _repl(m):
        off = int(m.group(1), 16)
        return f"+0x{m.group(1)} [{resolve_symbol(addrs, metas, off)}]"
    return _HEX_OFF_RE.sub(_repl, text)


def wdev_auth64(key_u64: int, hdr20: bytes, payload: bytes) -> int:
    msg = hdr20 + struct.pack("<Q", _fnv1a64(payload))
    digest = hmac.new(struct.pack("<Q", key_u64 & 0xFFFFFFFFFFFFFFFF), msg, hashlib.md5).digest()
    return struct.unpack_from("<Q", digest, 0)[0]


def wdev_pack_pkt(key_u64: int, cmd: int, flags: int, seq: int, arg0: int, arg1: int, payload: bytes = b"") -> bytes:
    if len(payload) > SDV1_MAX_PAYLOAD_BYTES:
        raise ValueError(f"SDV1 payload too large: {len(payload)}")
    hdr20 = struct.pack(SDV1_HDR20_FMT, SDV1_MAGIC, cmd & 0xFF, flags & 0xFF, len(payload),
                        seq & 0xFFFFFFFF, arg0 & 0xFFFFFFFF, arg1 & 0xFFFFFFFF)
    auth64 = wdev_auth64(key_u64, hdr20, payload)
    return hdr20 + struct.pack("<Q", auth64) + payload


def wdev_unpack_pkt(key_u64: int, pkt: bytes):
    if len(pkt) < 28:
        raise ValueError(f"SDV1 packet too short: {len(pkt)}")
    magic, cmd, flags, pay_len, seq, arg0, arg1, got_auth = struct.unpack_from(SDV1_HDR28_FMT, pkt, 0)
    if magic != SDV1_MAGIC:
        raise ValueError(f"Bad SDV1 magic: 0x{magic:08x}")
    if pay_len > SDV1_MAX_PAYLOAD_BYTES or len(pkt) != 28 + pay_len:
        raise ValueError(f"Bad SDV1 length: pay_len={pay_len} total={len(pkt)}")
    payload = pkt[28:]
    exp_auth = wdev_auth64(key_u64, pkt[:20], payload)
    if not hmac.compare_digest(struct.pack("<Q", got_auth), struct.pack("<Q", exp_auth)):
        raise ValueError("SDV1 authentication failed")
    return cmd, flags, seq, arg0, arg1, payload


def parse_and_verify_kernel_image(img_bytes: bytes):
    if len(img_bytes) < 64 or len(img_bytes) > SILO_KEXEC_KERNEL_MAX:
        raise ValueError(f"ARM64 kernel Image size out of bounds: {len(img_bytes)} B")
    magic = struct.unpack_from("<I", img_bytes, 0x38)[0]
    if magic != ARM64_IMAGE_MAGIC:
        raise ValueError(f"Bad ARM64 Image magic at +0x38: 0x{magic:08x}")
    return len(img_bytes), _fnv1a64(img_bytes)


def parse_and_verify_boot_img(img_bytes: bytes):
    n = len(img_bytes)
    if n < 8192 or n > BOOT_B_MAX_BYTES:
        raise ValueError(f"boot.img size out of bounds for boot_b (64 MiB max): {n} B")
    if img_bytes[:8] != ANDROID_BOOT_MAGIC:
        raise ValueError(f"Bad Android boot.img magic: {img_bytes[:8]!r}")
    ksize, rsize = struct.unpack_from("<II", img_bytes, 8)
    hver, = struct.unpack_from("<I", img_bytes, 40)
    if hver not in (3, 4):
        raise ValueError(f"Unsupported Android boot.img header_version={hver} (expected 3 or 4)")
    arm_magic, = struct.unpack_from("<I", img_bytes, 4096 + 0x38)
    if arm_magic != ARM64_IMAGE_MAGIC:
        raise ValueError(f"Bad embedded ARM64 Image magic at page1+0x38: 0x{arm_magic:08x}")
    min_sz = 4096 + ((ksize + 4095) & ~4095) + ((rsize + 4095) & ~4095)
    if ksize < 4096 or min_sz > n:
        raise ValueError(f"boot.img truncated: ksize={ksize} rsize={rsize} min={min_sz} file={n}")
    return n, hashlib.sha256(img_bytes).digest()


def load_or_create_dev_key(path: str = DEFAULT_DEV_KEY_PATH, create: bool = False) -> int:
    if os.path.exists(path):
        raw = open(path, "r", encoding="utf-8").read().strip()
        if raw:
            val = int(raw, 16) if not raw.lower().startswith("0x") else int(raw, 0)
            if val != 0:
                return val & 0xFFFFFFFFFFFFFFFF
    if not create:
        raise FileNotFoundError(f"Missing SDV1 devKey at {path}; run `silo_ctl.py set-dev-key` first")
    os.makedirs(os.path.dirname(path), mode=0o700, exist_ok=True)
    val = int.from_bytes(os.urandom(8), "little") | 1
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    try:
        os.write(fd, f"0x{val:016x}\n".encode("ascii"))
    finally:
        os.close(fd)
    return val


def pack_set_dev_key_usb(key_u64: int) -> bytes:
    if key_u64 == 0:
        raise ValueError("devKey must be nonzero")
    return b"GJ" + struct.pack("<QBB", key_u64 & 0xFFFFFFFFFFFFFFFF, 0, 0)


def parse_wifi_env_file(path: str):
    vals = {}
    with open(path, "r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            vals[k.strip()] = v.strip().strip('"').strip("'")
    return vals


class SiloWifiClient:
    def __init__(self, ip: str, port: int, key_u64: int, iface: str = ""):
        self.ip = ip
        self.port = port
        self.key = key_u64
        self.seq = 1
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        if iface:
            if sys.platform == "darwin" and hasattr(socket, "if_nametoindex"):
                idx = socket.if_nametoindex(iface)
                self.sock.setsockopt(socket.IPPROTO_IP, 25, struct.pack("I", idx))  # IP_BOUND_IF
            elif hasattr(socket, "SO_BINDTODEVICE"):
                self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_BINDTODEVICE, iface.encode("utf-8"))

    def close(self):
        self.sock.close()

    def rpc(self, cmd: int, arg0: int = 0, arg1: int = 0, payload: bytes = b"",
            timeout_s: float = 0.35, retries: int = 8):
        s = self.seq
        self.seq = (self.seq + 1) & 0xFFFFFFFF
        if self.seq == 0:
            self.seq = 1
        pkt = wdev_pack_pkt(self.key, cmd, 0, s, arg0, arg1, payload)
        for _ in range(retries):
            self.sock.settimeout(timeout_s)
            try:
                self.sock.sendto(pkt, (self.ip, self.port))
            except OSError:
                time.sleep(0.08)
                continue
            deadline = time.monotonic() + timeout_s
            while time.monotonic() < deadline:
                rem = max(0.02, deadline - time.monotonic())
                self.sock.settimeout(rem)
                try:
                    raw, _ = self.sock.recvfrom(2048)
                except socket.timeout:
                    break
                try:
                    rcmd, rflags, rseq, rarg0, rarg1, rpay = wdev_unpack_pkt(self.key, raw)
                except ValueError:
                    continue
                if rcmd == (cmd & 0xFF) and rseq == s:
                    return rflags, rarg0, rarg1, rpay
        raise TimeoutError(f"Wi-Fi SDV1 cmd=0x{cmd:02x} timed out ({self.ip}:{self.port})")

    def stage_blob(self, target: int, blob: bytes, label: str):
        total_len = len(blob)
        digest = _fnv1a64(blob)
        fl, a0, a1, rpay = self.rpc(
            WDEV_CMD_STAGE_BEGIN, target, total_len, struct.pack("<Q", digest), timeout_s=0.4, retries=8
        )
        if fl != 1:
            raise RuntimeError(f"{label} STAGE_BEGIN failed: {rpay.decode('utf-8', 'replace').strip()}")
        for off in range(0, total_len, SDV1_CHUNK_BYTES):
            chunk = blob[off:off + SDV1_CHUNK_BYTES]
            fl, _, _, rpay = self.rpc(WDEV_CMD_STAGE_CHUNK, target, off, chunk, timeout_s=0.35, retries=8)
            if fl != 1:
                raise RuntimeError(f"{label} chunk @{off} failed: {rpay.decode('utf-8', 'replace').strip()}")
        return total_len, digest

    def ota_boot_b(self, img_bytes: bytes, window_chunks: int = 64):
        total_len, digest32 = parse_and_verify_boot_img(img_bytes)
        t0 = time.monotonic()
        chunk_bytes = SDV1_OTA_FAST_CHUNK_BYTES
        fl, _, _, rpay = self.rpc(
            WDEV_CMD_OTA_BEGIN, (chunk_bytes << 16), total_len, digest32, timeout_s=1.0, retries=6
        )
        if fl != 1 or b"OK OTA_BEGIN" not in rpay:
            # Automatic fallback to 1024 B chunks for older firmware builds
            chunk_bytes = SDV1_CHUNK_BYTES
            fl, _, _, rpay = self.rpc(
                WDEV_CMD_OTA_BEGIN, 0, total_len, digest32, timeout_s=1.0, retries=8
            )
            if fl != 1 or b"OK OTA_BEGIN" not in rpay:
                raise RuntimeError(f"OTA_BEGIN failed: {rpay.decode('utf-8', 'replace').strip()}")
        num_chunks = (total_len + chunk_bytes - 1) // chunk_bytes
        retransmits = 0
        pace_us = 150
        last_log = t0
        base = 0
        while base < num_chunks:
            cnt = min(window_chunks, num_chunks - base)
            want_mask = (1 << cnt) - 1
            got_mask = 0
            for attempt in range(16):
                sent_in_burst = 0
                for j in range(cnt):
                    if (got_mask & (1 << j)) != 0:
                        continue
                    ci = base + j
                    off = ci * chunk_bytes
                    chunk = img_bytes[off:off + chunk_bytes]
                    s = self.seq
                    self.seq = (self.seq + 1) & 0xFFFFFFFF
                    if self.seq == 0:
                        self.seq = 1
                    pkt = wdev_pack_pkt(self.key, WDEV_CMD_OTA_CHUNK, 0, s, ci, off, chunk)
                    self.sock.sendto(pkt, (self.ip, self.port))
                    sent_in_burst += 1
                    if attempt > 0:
                        retransmits += 1
                    if (sent_in_burst & 15) == 0 and pace_us > 0:
                        time.sleep(pace_us / 1_000_000.0)
                fl, lo, hi, spay = self.rpc(WDEV_CMD_OTA_SYNC, base, cnt, b"", timeout_s=0.35, retries=8)
                if fl != 1:
                    raise RuntimeError(f"OTA_SYNC @{base} failed: {spay.decode('utf-8', 'replace').strip()}")
                got_mask = (lo & 0xFFFFFFFF) | ((hi & 0xFFFFFFFF) << 32)
                if (got_mask & want_mask) == want_mask:
                    if attempt == 0 and pace_us > 100:
                        pace_us -= 10
                    break
                pace_us = min(500, pace_us + 80)
                time.sleep(0.002)
            else:
                missing = [base + j for j in range(cnt) if (got_mask & (1 << j)) == 0]
                raise RuntimeError(f"OTA window @{base} incomplete after retries (missing={missing[:8]})")
            base += cnt
            now = time.monotonic()
            if now - last_log >= 1.5 or base >= num_chunks:
                done_b = min(total_len, base * chunk_bytes)
                rate = done_b / max(0.001, now - t0) / (1024 * 1024)
                print(f"  OTA Wi-Fi staged {done_b}/{total_len} B ({100 * done_b // total_len}%, {rate:.2f} MB/s, chunk={chunk_bytes}B, retx={retransmits})", flush=True)
                last_log = now
        t_stage = time.monotonic() - t0
        t_c0 = time.monotonic()
        print(f"  Committing staged boot.img -> UFS boot_b (SHA-256={digest32.hex()[:16]}...)...", flush=True)
        fl, _, _, cpay = self.rpc(WDEV_CMD_OTA_COMMIT_BOOT_B, 0, 0, b"", timeout_s=90.0, retries=1)
        t_commit = time.monotonic() - t_c0
        ctxt = cpay.decode("utf-8", "replace")
        if fl != 1 or "OK OTA_BOOT_B" not in ctxt:
            raise RuntimeError(f"OTA_COMMIT_BOOT_B failed ({t_commit:.2f}s): {ctxt.strip()}")
        print(f"  Commit + NAND SHA-256 verify finished in {t_commit:.2f}s!", flush=True)
        return ctxt, total_len, digest32.hex(), t_stage, retransmits


def _extract_board_name(ping_text: str) -> str:
    for tok in ping_text.split():
        if tok.startswith("board="):
            return tok.split("=", 1)[1].strip()
    return ""


def discover_wifi_board(key: int, board: str = "", hint_ip: str = "", port: int = SDV1_DEFAULT_PORT, timeout_s: float = 0.9):
    """Authenticated UDP/5111 LAN discovery matching devKey (and optional board=...)."""
    prefixes = []
    if hint_ip and hint_ip.count(".") == 3:
        prefixes.append(hint_ip.rsplit(".", 1)[0])
    else:
        for iface in ("en0", "en1", "en2", "en3", "en4", "en5", "en6", "en7"):
            try:
                r = subprocess.run(["ipconfig", "getifaddr", iface], capture_output=True, text=True, timeout=1.0)
                ip0 = r.stdout.strip()
                if r.returncode == 0 and ip0.count(".") == 3:
                    p = ip0.rsplit(".", 1)[0]
                    if p not in prefixes:
                        prefixes.append(p)
            except Exception:
                pass
    if not prefixes:
        return None
    pkt = wdev_pack_pkt(key, WDEV_CMD_PING, 0, 1, 0, 0, b"")
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.settimeout(0.2)
    try:
        for _pass in range(2):
            for pfx in prefixes:
                for host in range(1, 255):
                    try:
                        sock.sendto(pkt, (f"{pfx}.{host}", port))
                    except OSError:
                        pass
            end = time.monotonic() + (timeout_s * 0.5)
            while time.monotonic() < end:
                try:
                    data, addr = sock.recvfrom(2048)
                    rcmd, fl, _, _, _, pay = wdev_unpack_pkt(key, data)
                    if rcmd == WDEV_CMD_PING and fl == 1:
                        txt = pay.decode("utf-8", "replace")
                        if "OK board=" in txt and (not board or _extract_board_name(txt) == board):
                            return (addr[0], txt)
                except socket.timeout:
                    break
                except ValueError:
                    pass
    finally:
        sock.close()
    return None


def _parse_kexec_count(ping_text: str):
    for tok in ping_text.split():
        if tok.startswith("kexec="):
            return int(tok.split("=", 1)[1])
    return None


def run_wifi_cli(client: SiloWifiClient, cmd: str, args: list[str]) -> int:
    if cmd == "ping":
        fl, a0, _, rpay = client.rpc(WDEV_CMD_PING)
        txt = rpay.decode("utf-8", "replace")
        sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        return 0 if fl == 1 else 1
    elif cmd == "faults":
        log_path = None
        if len(args) >= 2 and args[0] == "--log":
            log_path = args[1]
        fl, _, _, rpay = client.rpc(WDEV_CMD_FAULTS)
        txt = rpay.decode("utf-8", "replace")
        sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        if log_path:
            recs = parse_trap_lines(txt)
            with open(log_path, "a", encoding="utf-8") as fh:
                for rec in recs:
                    fh.write(json.dumps(rec) + "\n")
        return 0 if (fl == 1 and "FAULTS " in txt) else 1
    elif cmd == "log":
        out = bytearray()
        off = 0
        total = None
        while True:
            fl, tot, nread, rpay = client.rpc(WDEV_CMD_LOG_READ, off, SDV1_CHUNK_BYTES)
            if fl != 1:
                return 1
            if total is None:
                total = tot
            out.extend(rpay)
            off += len(rpay)
            if len(rpay) == 0 or off >= tot:
                break
        sys.stdout.write(out.decode("utf-8", "replace"))
        if out and not out.endswith(b"\n"):
            sys.stdout.write("\n")
        return 0
    elif cmd == "tap-el1":
        if len(args) < 2:
            print("Usage: silo_ctl.py --wifi ... tap-el1 <x> <y>", file=sys.stderr)
            return 1
        x, y = int(args[0]), int(args[1])
        pack_tap_el1(x, y)
        fl, _, _, rpay = client.rpc(WDEV_CMD_TAP_EL1, x, y, timeout_s=4.0, retries=2)
        txt = rpay.decode("utf-8", "replace")
        sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        return 0 if (fl == 1 and ("EL1 FB TAP: x=" in txt or "CAM TAP: x=" in txt)) else 1
    elif cmd == "scroll-el1":
        if len(args) < 1:
            print("Usage: silo_ctl.py --wifi ... scroll-el1 <dy>", file=sys.stderr)
            return 1
        dy = int(args[0])
        pack_scroll_el1(dy)
        fl, _, _, rpay = client.rpc(WDEV_CMD_SCROLL_EL1, dy & 0xFFFFFFFF, 0, timeout_s=1.0, retries=4)
        txt = rpay.decode("utf-8", "replace")
        sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        return 0 if (fl == 1 and "EL1 FB SCROLL:" in txt) else 1
    elif cmd == "send":
        if len(args) < 1 or not args[0]:
            print("Usage: silo_ctl.py --wifi ... send <chars>", file=sys.stderr)
            return 1
        payload = args[0].encode("latin-1")
        fl, _, _, rpay = client.rpc(WDEV_CMD_CONSOLE, 0, 0, payload, timeout_s=15.0, retries=2)
        txt = rpay.decode("utf-8", "replace")
        if txt:
            sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        return 0 if fl == 1 else 1
    elif cmd == "save-nv":
        fl, _, _, rpay = client.rpc(WDEV_CMD_CONSOLE, 0, 0, b"K", timeout_s=10.0, retries=2)
        txt = rpay.decode("utf-8", "replace")
        if txt:
            sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        return 0 if (fl == 1 and "NV1 SAVE: OK" in txt) else 1
    elif cmd == "sip-status":
        fl, _, _, rpay = client.rpc(WDEV_CMD_CONSOLE, 0, 0, b"r", timeout_s=5.0, retries=2)
        txt = rpay.decode("utf-8", "replace")
        if txt:
            sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        return 0 if (fl == 1 and "SIP STATUS:" in txt) else 1
    elif cmd == "unlock-pin":
        if len(args) < 1:
            print("Usage: silo_ctl.py --wifi ... unlock-pin <4-12 digits>", file=sys.stderr)
            return 1
        payload = pack_unlock_pin_usb(args[0])
        fl, _, _, rpay = client.rpc(WDEV_CMD_CONSOLE, 0, 0, payload, timeout_s=12.0, retries=2)
        txt = rpay.decode("utf-8", "replace")
        if txt:
            sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        return 0 if (fl == 1 and "PIN UNLOCK: OK" in txt) else 1
    elif cmd == "mv-cfg":
        payload, origin, spki_hex, has_cf = build_mv_cfg_from_args(args)
        fl, _, _, rpay = client.rpc(WDEV_CMD_CONSOLE, 0, 0, payload, timeout_s=12.0, retries=2)
        txt = rpay.decode("utf-8", "replace")
        if txt:
            sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        print(f"mv-cfg summary: origin={origin} spki={spki_hex[:16]}... cf={1 if has_cf else 0}")
        return 0 if (fl == 1 and "MV CFG: OK" in txt) else 1
    elif cmd == "mv-enroll":
        payload, origin, spki_hex, has_cf, dev_id, dev_name = enroll_and_build_mv_cfg(args)
        fl, _, _, rpay = client.rpc(WDEV_CMD_CONSOLE, 0, 0, payload, timeout_s=12.0, retries=2)
        txt = rpay.decode("utf-8", "replace")
        if txt:
            sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        print(f"mv-enroll summary: device={dev_name!r} id={dev_id[:8]}... origin={origin} spki={spki_hex[:16]}... cf={1 if has_cf else 0}")
        return 0 if (fl == 1 and "MV CFG: OK" in txt) else 1
    elif cmd == "load-el1-fb":
        img_path = args[0] if args else DEFAULT_EL1_FB_IMG
        with open(img_path, "rb") as fh:
            img_bytes = fh.read()
        parse_and_verify_el1_fb(img_bytes)
        t0 = time.monotonic()
        nbytes, _ = client.stage_blob(0, img_bytes, "EL1_FB")
        fl, _, _, rpay = client.rpc(WDEV_CMD_COMMIT_EL1, 0, 0, timeout_s=5.0, retries=3)
        dt = time.monotonic() - t0
        txt = rpay.decode("utf-8", "replace")
        sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
        ok_fb = (fl == 1 and "EL1 FB LOAD: OK" in txt and "passed=8/8" in txt and "el2_verify=MATCH" in txt)
        ok_mirage = (fl == 1 and "EL1 MIRAGE: OK" in txt)
        ok = ok_fb or ok_mirage
        if ok:
            kind = "MirageOS EL1" if ok_mirage else "EL1 FB"
            print(f"Wi-Fi {kind} ran ({nbytes} B) in {dt:.2f}s")
        return 0 if ok else 1
    elif cmd == "kexec":
        kpath = args[0] if len(args) >= 1 else DEFAULT_KERNEL_IMG
        epath = args[1] if len(args) >= 2 else None
        with open(kpath, "rb") as fh:
            kbytes = fh.read()
        klen, _ = parse_and_verify_kernel_image(kbytes)
        ebytes = None
        if epath:
            with open(epath, "rb") as fh:
                ebytes = fh.read()
            parse_and_verify_el1_fb(ebytes)
        fl, a0, _, rpay = client.rpc(WDEV_CMD_PING)
        ptxt = rpay.decode("utf-8", "replace")
        prev_kexec = _parse_kexec_count(ptxt)
        if fl != 1 or prev_kexec is None:
            print("ERROR: initial Wi-Fi PING failed before kexec", file=sys.stderr)
            return 1
        t0 = time.monotonic()
        client.stage_blob(1, kbytes, "EL2_KERNEL")
        if ebytes is not None:
            client.stage_blob(0, ebytes, "EL1_FB")
        fl, _, _, kpay = client.rpc(
            WDEV_CMD_KEXEC, 1 if ebytes is not None else 0, 0, timeout_s=1.0, retries=3
        )
        ktxt = kpay.decode("utf-8", "replace")
        sys.stdout.write(ktxt if ktxt.endswith("\n") else ktxt + "\n")
        if fl != 1 or "OK KEXEC" not in ktxt:
            return 1
        target_kexec = prev_kexec + 1
        deadline = time.monotonic() + 10.0
        while time.monotonic() < deadline:
            try:
                rfl, _, _, rrpay = client.rpc(WDEV_CMD_PING, timeout_s=0.25, retries=1)
                rtxt = rrpay.decode("utf-8", "replace")
                kc = _parse_kexec_count(rtxt)
                if rfl == 1 and kc is not None and kc >= target_kexec:
                    dt = time.monotonic() - t0
                    sys.stdout.write(rtxt if rtxt.endswith("\n") else rtxt + "\n")
                    print(f"Wi-Fi warm kexec verified ({klen} B) in {dt:.2f}s!")
                    return 0
            except TimeoutError:
                pass
            time.sleep(0.15)
        print(f"ERROR: kexec did not answer PING with kexec={target_kexec} within 10s", file=sys.stderr)
        return 1
    elif cmd == "ota-boot-b":
        no_wait = "--no-wait" in args
        pos_args = [a for a in args if a != "--no-wait"]
        img_path = pos_args[0] if pos_args else DEFAULT_EL2_BOOT_IMG
        with open(img_path, "rb") as fh:
            img_bytes = fh.read()
        target_board = ""
        try:
            pfl, _, _, ppay = client.rpc(WDEV_CMD_PING, timeout_s=0.8, retries=2)
            if pfl == 1:
                target_board = _extract_board_name(ppay.decode("utf-8", "replace"))
        except Exception:
            pass
        t0 = time.monotonic()
        ctxt, total_len, sha_hex, t_stage, retx = client.ota_boot_b(img_bytes)
        sys.stdout.write(ctxt if ctxt.endswith("\n") else ctxt + "\n")
        if no_wait:
            return 0
        print("  Waiting for cold reboot into new Slot B (auto-failover to Slot A armed)...", flush=True)
        # Wait past ABL + EL2 boot before sending UDP so macOS does not cache a negative ARP entry.
        time.sleep(10.0)
        deadline = time.monotonic() + 80.0
        sweep_at = time.monotonic() + 4.0
        while time.monotonic() < deadline:
            try:
                rfl, _, _, rrpay = client.rpc(WDEV_CMD_PING, timeout_s=0.8, retries=1)
                rtxt = rrpay.decode("utf-8", "replace")
                if rfl == 1 and "OK board=" in rtxt:
                    dt = time.monotonic() - t0
                    sys.stdout.write(rtxt if rtxt.endswith("\n") else rtxt + "\n")
                    print(f"Wi-Fi cable-free OTA -> boot_b VERIFIED ({total_len} B, sha256={sha_hex[:16]}, stage={t_stage:.2f}s, retx={retx}, total={dt:.2f}s)!")
                    return 0
            except TimeoutError:
                pass
            if time.monotonic() >= sweep_at:
                found = discover_wifi_board(client.key, board=target_board, hint_ip=client.ip, port=client.port, timeout_s=0.9)
                if found:
                    new_ip, rtxt = found
                    client.ip = new_ip
                    dt = time.monotonic() - t0
                    sys.stdout.write(rtxt if rtxt.endswith("\n") else rtxt + "\n")
                    print(f"Wi-Fi cable-free OTA -> boot_b VERIFIED ({total_len} B, sha256={sha_hex[:16]}, stage={t_stage:.2f}s, retx={retx}, total={dt:.2f}s, redetected_ip=yes)!")
                    return 0
                sweep_at = time.monotonic() + 4.0
            time.sleep(1.0)
        print("ERROR: device did not answer Wi-Fi PING within 90s after OTA reboot", file=sys.stderr)
        return 1
    else:
        print(f"Unsupported command in --wifi mode: {cmd}", file=sys.stderr)
        return 1


def run_self_test() -> int:
    sample = bytes((i * 37 + 13) & 0xFF for i in range(1200))
    digest = _fnv1a64(sample)
    wrapped = struct.pack("<QQQ40s", EL1_FB_MAGIC, len(sample), digest, b"\x00" * 40) + sample
    plen, ehash = parse_and_verify_el1_fb(wrapped)
    assert plen == len(sample) and ehash == digest
    chunks = chunk_el1_fb_stream(wrapped, 512)
    assert chunks[0].startswith(b"GF") and len(chunks[0]) == 512
    assert all(len(c) <= 512 for c in chunks)
    assert b"".join(chunks) == b"GF" + wrapped
    bad = bytearray(wrapped)
    bad[-1] ^= 0xFF
    failed = False
    try:
        parse_and_verify_el1_fb(bytes(bad))
    except ValueError:
        failed = True
    assert failed, "Corrupted SILOEL1F image must fail verification"
    tp = pack_tap_el1(168, 2890)
    assert len(tp) == 6 and tp[:2] == b"GT" and struct.unpack_from("<HH", tp, 2) == (168, 2890)
    sp = pack_scroll_el1(-300)
    assert len(sp) == 4 and sp[:2] == b"GS" and struct.unpack_from("<h", sp, 2)[0] == -300
    hdr20 = struct.pack(SDV1_HDR20_FMT, SDV1_MAGIC, 1, 0, 4, 1, 0, 0)
    assert wdev_auth64(0x0123456789ABCDEF, hdr20, b"PING") == QEMU_WDEV_AUTH_VECTOR
    pkt = wdev_pack_pkt(0x0123456789ABCDEF, 1, 0, 1, 10, 20, b"PING")
    ucmd, ufl, useq, ua0, ua1, upay = wdev_unpack_pkt(0x0123456789ABCDEF, pkt)
    assert (ucmd, ufl, useq, ua0, ua1, upay) == (1, 0, 1, 10, 20, b"PING")
    big_pay = bytes((i * 19 + 5) & 0xFF for i in range(SDV1_OTA_FAST_CHUNK_BYTES))
    bpkt = wdev_pack_pkt(0x0123456789ABCDEF, WDEV_CMD_OTA_CHUNK, 0, 2, 7, 7 * SDV1_OTA_FAST_CHUNK_BYTES, big_pay)
    assert wdev_unpack_pkt(0x0123456789ABCDEF, bpkt)[5] == big_pay
    bad_pkt = bytearray(pkt)
    bad_pkt[-1] ^= 0x01
    tamper_rejected = False
    try:
        wdev_unpack_pkt(0x0123456789ABCDEF, bytes(bad_pkt))
    except ValueError:
        tamper_rejected = True
    assert tamper_rejected, "Tampered SDV1 packet must fail auth"
    fake_kern = bytearray(128)
    struct.pack_into("<I", fake_kern, 0x38, ARM64_IMAGE_MAGIC)
    kl, _ = parse_and_verify_kernel_image(bytes(fake_kern))
    assert kl == 128

    # boot.img v4 + OTA SDV1 framing + set-dev-key frame unit tests
    fake_boot = bytearray(12288)
    fake_boot[:8] = ANDROID_BOOT_MAGIC
    struct.pack_into("<II", fake_boot, 8, 4096, 4096)
    struct.pack_into("<I", fake_boot, 40, 4)
    struct.pack_into("<I", fake_boot, 4096 + 0x38, ARM64_IMAGE_MAGIC)
    blen, bsha = parse_and_verify_boot_img(bytes(fake_boot))
    assert blen == 12288 and len(bsha) == 32
    bad_boot = bytearray(fake_boot)
    bad_boot[4096 + 0x38] ^= 0xFF
    bad_boot_rejected = False
    try:
        parse_and_verify_boot_img(bytes(bad_boot))
    except ValueError:
        bad_boot_rejected = True
    assert bad_boot_rejected, "Corrupt ARM64 magic in boot.img must be rejected"
    ota_begin_pkt = wdev_pack_pkt(0x0123456789ABCDEF, WDEV_CMD_OTA_BEGIN, 0, 7, 0, blen, bsha)
    ocmd, _, oseq, oa0, oa1, opay = wdev_unpack_pkt(0x0123456789ABCDEF, ota_begin_pkt)
    assert (ocmd, oseq, oa0, oa1, opay) == (WDEV_CMD_OTA_BEGIN, 7, 0, blen, bsha)
    dk_frame = pack_set_dev_key_usb(0x1122334455667789)
    assert len(dk_frame) == 12 and dk_frame[:2] == b"GJ" and dk_frame[10:] == b"\x00\x00"
    gk_frame = pack_key_el1(b"5")
    assert gk_frame == b"GK\x01\x005"
    gv_frame = pack_sip_cfg_usb("192.168.1.50", 5060)
    assert gv_frame == b"GV" + struct.pack("<IH", 0xC0A80132, 5060)
    gw_dual = pack_sip_wan_cfg_usb(
        "out.pstn.twilio.com", "ext100", "pw", sip_domain_env="in.sip.twilio.com", mode=1, port=5060
    )
    exp_dual_h = b"out.pstn.twilio.com|in.sip.twilio.com"
    assert gw_dual[:2] == b"GW"
    assert gw_dual[2:14] == struct.pack("<BIHBBBBB", 1, 0, 5060, len(exp_dual_h), len(exp_dual_h), 6, 2, 0)
    assert gw_dual[14:] == exp_dual_h + exp_dual_h + b"ext100pw"

    # Board/PID resolution
    assert resolve_usb_pid("stallion", None) == 0x5111
    assert resolve_usb_pid("komodo", None) == 0x5110
    assert resolve_usb_pid(None, "0x5111") == 0x5111
    assert resolve_usb_pid(None, "5111") == 0x5111

    # GR command + SILOFB01 frame + pure-stdlib PNG encoder
    assert pack_screenshot_cmd(1) == b"GR\x01"
    assert pack_screenshot_cmd(2) == b"GR\x02"
    assert pack_screenshot_cmd(4) == b"GR\x04"
    rgb_sample = bytes([0x22, 0xD3, 0xEE, 0xEF, 0x44, 0x44, 0x22, 0xC5, 0x5E, 0xF8, 0xFA, 0xFC])
    fb_pkt = struct.pack(SILOFB_HDR_FMT, SILOFB_MAGIC, 2, 2, 2, 1, 0, len(rgb_sample)) + rgb_sample
    sw, sh, ssc, srgb = parse_silofb01_frame(fb_pkt)
    assert (sw, sh, ssc, srgb) == (2, 2, 2, rgb_sample)
    png_bytes = encode_png_rgb24(sw, sh, srgb)
    assert png_bytes.startswith(b"\x89PNG\r\n\x1a\n")
    pos = 8
    chunks_seen = {}
    while pos < len(png_bytes):
        clen, ctag = struct.unpack_from(">I4s", png_bytes, pos)
        cdata = png_bytes[pos + 8:pos + 8 + clen]
        ccrc, = struct.unpack_from(">I", png_bytes, pos + 8 + clen)
        assert ccrc == (zlib.crc32(ctag + cdata) & 0xFFFFFFFF), f"Bad PNG CRC for {ctag}"
        chunks_seen[ctag] = cdata
        pos += 12 + clen
    assert set(chunks_seen.keys()) == {b"IHDR", b"IDAT", b"IEND"}
    assert struct.unpack(">IIBBBBB", chunks_seen[b"IHDR"]) == (2, 2, 8, 2, 0, 0, 0)
    raw_scan = zlib.decompress(chunks_seen[b"IDAT"])
    assert raw_scan == b"\x00" + rgb_sample[:6] + b"\x00" + rgb_sample[6:]

    # Symbolize test on synthetic ELF64 LE binary
    sym_str = b"\x00el2_debug_trigger_udf\x00silo_el2_lean_main\x00"
    symtab_ent = (
        struct.pack("<IBBHQQ", 0, 0, 0, 0, 0, 0) +
        struct.pack("<IBBHQQ", 1, 0x12, 0, 1, 0x04A0, 8) +
        struct.pack("<IBBHQQ", 23, 0x12, 0, 1, 0x1000, 128)
    )
    shstr = b"\x00.text\x00.symtab\x00.strtab\x00.shstrtab\x00"
    off_sym = 64
    off_str = off_sym + len(symtab_ent)
    off_shstr = off_str + len(sym_str)
    off_sh = off_shstr + len(shstr)
    elf_hdr = struct.pack("<16sHHIQQQIHHHHHH",
                          b"\x7fELF\x02\x01\x01" + b"\x00" * 9, 3, 183, 1,
                          0, 0, off_sh, 0, 64, 0, 0, 64, 5, 4)
    shdrs = (
        struct.pack("<IIQQQQIIQQ", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) +
        struct.pack("<IIQQQQIIQQ", 1, 1, 0x6, 0, 0, 0x2000, 0, 0, 4, 0) +
        struct.pack("<IIQQQQIIQQ", 7, 2, 0, 0, off_sym, len(symtab_ent), 3, 1, 8, 24) +
        struct.pack("<IIQQQQIIQQ", 15, 3, 0, 0, off_str, len(sym_str), 0, 0, 1, 0) +
        struct.pack("<IIQQQQIIQQ", 23, 3, 0, 0, off_shstr, len(shstr), 0, 0, 1, 0)
    )
    syn_elf = elf_hdr + symtab_ent + sym_str + shstr + shdrs
    import tempfile
    with tempfile.NamedTemporaryFile(suffix=".elf", delete=False) as tf:
        tf.write(syn_elf)
        tmp_elf = tf.name
    try:
        addrs, metas = load_elf_symbols(tmp_elf)
        sym_out = symbolize_text(addrs, metas, "ELR: 0x800804a0 (+0x4a0)\n#00 0x80081024 (+0x1024)\n")
        assert "el2_debug_trigger_udf+0x0" in sym_out
        assert "silo_el2_lean_main+0x24" in sym_out
    finally:
        os.unlink(tmp_elf)

    assert pack_unlock_pin_usb("123456") == b"GU\x06123456"
    try:
        pack_unlock_pin_usb("123")
        assert False, "short pin should fail"
    except ValueError:
        pass
    try:
        pack_unlock_pin_usb("12ab56")
        assert False, "non-digit pin should fail"
    except ValueError:
        pass

    smvc_b = pack_smvc_blob(
        origin="https://mail.example.invalid",
        spki_pin=bytes([0x42] * 32),
        cf_id="cid_test",
        cf_sec="csec_test",
        dev_name="Silo Phone",
        zone_off_sec=-14400,
    )
    gm_frame = pack_mv_cfg_usb(smvc_b)
    assert gm_frame[:2] == b"GM"
    assert struct.unpack_from("<H", gm_frame, 2)[0] == len(smvc_b)
    assert struct.unpack_from("<IHHII", smvc_b, 0) == (SMVC_MAGIC, SMVC_VERSION, 0, 0, 0xFFFFC7C0)
    assert b"https://mail.example.invalid" in smvc_b

    gm_dev, _, _, _ = build_mv_cfg_from_args([
        "https://mail.example.invalid",
        "--spki-hex", "42" * 32,
        "--cf-env", "",
        "--dev-id", "0123456789abcdef0123456789abcdef",
        "--dev-sec-hex", "aa" * 32,
        "--dev-key-hex", "bb" * 32,
        "--device-name", "Pixel Test",
        "--tz-offset-sec", "-14400",
    ])
    assert gm_dev[:2] == b"GM" and b"0123456789abcdef0123456789abcdef" in gm_dev
    # Verify Recovery Kit parser (round-trip with Vault.kitText rule)
    kit_raw = bytes(range(20))
    kit_chk = hashlib.sha256(kit_raw).digest()[:2]
    kit_int = int.from_bytes(kit_raw + kit_chk, "big") * 16
    kit_chars = []
    for _ in range(36):
        kit_chars.append(MV_KIT_ALPHABET[kit_int % 32])
        kit_int //= 32
    kit_str = "-".join("".join(reversed(kit_chars))[i:i+4] for i in range(0, 36, 4))
    assert parse_mv_recovery_kit(kit_str) == kit_raw
    assert parse_mv_recovery_kit(kit_str.lower().replace("-", " ").replace("0", "o").replace("1", "l")) == kit_raw
    assert parse_mv_recovery_kit("not a recovery kit") is None
    if sys.platform == "darwin" and os.path.exists("/usr/bin/xcrun"):
        st_mv = run_mv_swift_crypto("selftest", {})
        assert st_mv.get("verified") is True

    print("ALL silo_ctl.py --self-test checks PASSED! (SILOEL1F, FNV-1a64, 512B, GT/GS/GU/GM, MV-ENROLL, SDV1, GR/PNG, symbolize)")
    return 0


def load_el1_fb(h, img_path: str) -> int:
    with open(img_path, "rb") as fh:
        img_bytes = fh.read()
    plen, ehash = parse_and_verify_el1_fb(img_bytes)
    chunks = chunk_el1_fb_stream(img_bytes, 512)
    buf = (ctypes.c_ubyte * 512)()
    for _ in range(32):
        got = ctypes.c_int(0)
        if lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 25) != 0 or got.value == 0:
            break
    for idx, ch in enumerate(chunks):
        tx = (ctypes.c_ubyte * len(ch)).from_buffer_copy(ch)
        sent = ctypes.c_int(0)
        rc = lib.libusb_bulk_transfer(h, 0x01, tx, len(ch), ctypes.byref(sent), 5000)
        if rc != 0 or sent.value != len(ch):
            print(f"ERROR: USB chunk {idx}/{len(chunks)} failed rc={rc} sent={sent.value}/{len(ch)}", file=sys.stderr)
            return 1
    out = bytearray()
    t0 = time.monotonic()
    t_done = None
    while time.monotonic() - t0 < 25.0:
        got = ctypes.c_int(0)
        r = lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 250)
        if r == 0 and got.value > 0:
            out.extend(bytes(buf[:got.value]))
            txt = out.decode("utf-8", "replace")
            if ("EL1 FB LOAD: ERR" in txt or "EL1 FB LOAD: TRAP" in txt or
                    ("EL1 FB LOAD: OK" in txt and "EL1 FB VIEW:" in txt)):
                if t_done is None:
                    t_done = time.monotonic() + 0.35
        elif t_done is not None and time.monotonic() >= t_done:
            break
    txt = out.decode("utf-8", "replace")
    sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
    ok = (
        "EL1 FB LOAD: OK" in txt
        and "passed=8/8" in txt
        and EXPECTED_PARITY_STR in txt
        and "el2_verify=MATCH" in txt
        and "EL1 FB VIEW:" in txt
    )
    if not ok:
        print(f"ERROR: load-el1-fb verification failed (plen={plen}, hash=0x{ehash:016x})", file=sys.stderr)
        return 1
    return 0


def main():
    global PID, QEMU_SOCK
    argv = sys.argv[1:]
    wifi_ip = os.environ.get("SILO_WIFI_IP", "").strip()
    wifi_port = int(os.environ.get("SILO_WIFI_PORT", str(SDV1_DEFAULT_PORT)), 0)
    wifi_key_s = os.environ.get("SILO_WIFI_KEY", "").strip()
    wifi_iface = os.environ.get("SILO_WIFI_IFACE", "").strip()
    wifi_env_path = os.environ.get("SILO_WIFI_ENV", "").strip()

    cli_wifi_ip = None
    cli_wifi_port = None
    cli_wifi_key = None
    cli_wifi_iface = None
    cli_board = None
    cli_pid = None
    i = 0
    while i < len(argv):
        tok = argv[i]
        if tok == "--self-test":
            return run_self_test()
        elif tok == "--board" and i + 1 < len(argv):
            cli_board = argv[i + 1]
            i += 2
        elif tok == "--pid" and i + 1 < len(argv):
            cli_pid = argv[i + 1]
            i += 2
        elif tok == "--qemu" and i + 1 < len(argv):
            QEMU_SOCK = argv[i + 1]
            i += 2
        elif tok == "--wifi" and i + 1 < len(argv):
            cli_wifi_ip = argv[i + 1]
            i += 2
        elif tok == "--port" and i + 1 < len(argv):
            cli_wifi_port = int(argv[i + 1], 0)
            i += 2
        elif tok == "--key" and i + 1 < len(argv):
            cli_wifi_key = argv[i + 1]
            i += 2
        elif tok == "--iface" and i + 1 < len(argv):
            cli_wifi_iface = argv[i + 1]
            i += 2
        elif tok == "--wifi-env" and i + 1 < len(argv):
            wifi_env_path = argv[i + 1]
            i += 2
        elif tok.startswith("--"):
            print(f"Unknown option: {tok}", file=sys.stderr)
            return 1
        else:
            break

    PID = resolve_usb_pid(cli_board, cli_pid)

    if wifi_env_path:
        ev = parse_wifi_env_file(wifi_env_path)
        wifi_ip = ev.get("SILO_WIFI_IP", wifi_ip)
        if "SILO_WIFI_PORT" in ev:
            wifi_port = int(ev["SILO_WIFI_PORT"], 0)
        wifi_key_s = ev.get("SILO_WIFI_KEY", wifi_key_s)
        wifi_iface = ev.get("SILO_WIFI_IFACE", wifi_iface)

    if cli_wifi_ip is not None:
        wifi_ip = cli_wifi_ip
    if cli_wifi_port is not None:
        wifi_port = cli_wifi_port
    if cli_wifi_key is not None:
        wifi_key_s = cli_wifi_key
    if cli_wifi_iface is not None:
        wifi_iface = cli_wifi_iface

    pos = argv[i:]
    cmd = pos[0] if pos else "log"
    args = pos[1:]
    if cmd == "--self-test":
        return run_self_test()
    if cmd == "symbolize":
        if len(args) < 1:
            print("Usage: silo_ctl.py symbolize <elf> [crash_log_or_stdin]", file=sys.stderr)
            return 1
        elf_path = args[0]
        if len(args) >= 2 and args[1] != "-":
            with open(args[1], "r", encoding="utf-8", errors="replace") as fh:
                raw_log = fh.read()
        else:
            raw_log = sys.stdin.read()
        addrs, metas = load_elf_symbols(elf_path)
        sys.stdout.write(symbolize_text(addrs, metas, raw_log))
        return 0

    if wifi_ip:
        if not wifi_key_s:
            try:
                key_u64 = load_or_create_dev_key(DEFAULT_DEV_KEY_PATH, create=False)
            except FileNotFoundError:
                print("ERROR: --wifi requires --key 0x<hex>, SILO_WIFI_KEY, --wifi-env, or ~/.silo/dev_key", file=sys.stderr)
                return 1
        else:
            key_u64 = int(wifi_key_s, 16) if not wifi_key_s.lower().startswith("0x") else int(wifi_key_s, 0)
        if wifi_ip in ("auto", "stallion", "komodo", "bpi-r4"):
            want_board = "" if wifi_ip == "auto" else wifi_ip
            found = discover_wifi_board(key_u64, board=want_board, port=wifi_port, timeout_s=1.0)
            if not found:
                print(f"ERROR: no authenticated Silo SDV1 device ({wifi_ip}) found on LAN UDP/{wifi_port}", file=sys.stderr)
                return 1
            wifi_ip = found[0]
        client = SiloWifiClient(wifi_ip, wifi_port, key_u64, iface=wifi_iface)
        try:
            return run_wifi_cli(client, cmd, args)
        finally:
            client.close()

    sys.argv = [sys.argv[0], cmd] + args
    ctx = ctypes.c_void_p()
    assert lib.libusb_init(ctypes.byref(ctx)) == 0
    try:
        if cmd == "log":
            h, dt = open_silo(ctx, 10.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            print(read_boot_log(h))
            lib.libusb_release_interface(h, 0)
            lib.libusb_close(h)
            return 0
        elif cmd == "send":
            if len(sys.argv) < 3 or not sys.argv[2]:
                print("Usage: silo_ctl.py send <chars>", file=sys.stderr)
                return 1
            payload = sys.argv[2].encode("latin-1")
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload)
            except RuntimeError as exc:
                print(f"ERROR: {exc}", file=sys.stderr)
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
                return 1
            if txt:
                sys.stdout.write(txt if txt.endswith("\n") else txt + "\n")
            lib.libusb_release_interface(h, 0)
            lib.libusb_close(h)
            return 0
        elif cmd == "screenshot":
            scale = 2
            out_path = None
            j = 0
            sub_board = None
            sub_pid = None
            while j < len(args):
                if args[j] == "--scale" and j + 1 < len(args):
                    scale = int(args[j + 1], 0)
                    j += 2
                elif args[j] == "--board" and j + 1 < len(args):
                    sub_board = args[j + 1]
                    j += 2
                elif args[j] == "--pid" and j + 1 < len(args):
                    sub_pid = args[j + 1]
                    j += 2
                elif args[j].startswith("--"):
                    print(f"Unknown screenshot option: {args[j]}", file=sys.stderr)
                    return 1
                else:
                    out_path = args[j]
                    j += 1
            if sub_board is not None or sub_pid is not None:
                PID = resolve_usb_pid(sub_board or cli_board, sub_pid or cli_pid)
            if not out_path or scale not in (1, 2, 4):
                print("Usage: silo_ctl.py screenshot [--scale 1|2|4] <out.png>", file=sys.stderr)
                return 1
            h, _ = open_silo(ctx, 10.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                w, hh, sc, rgb = capture_screenshot(h, scale=scale)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            png_bytes = encode_png_rgb24(w, hh, rgb)
            with open(out_path, "wb") as fh:
                fh.write(png_bytes)
            print(f"Saved screenshot {out_path} ({w}x{hh}, scale={sc}, raw={len(rgb)} B -> png={len(png_bytes)} B)")
            return 0
        elif cmd == "gpt":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            txt = send_payload_read_text(h, b"g", timeout_s=15.0, idle_stop_s=0.8, initial_wait_s=1.5)
            lib.libusb_release_interface(h, 0)
            lib.libusb_close(h)
            sys.stdout.write(txt if txt.endswith("\n") or not txt else txt + "\n")
            return 0 if "LUN0 GPT AUDIT" in txt else 1
        elif cmd == "faults":
            log_path = None
            if len(sys.argv) >= 4 and sys.argv[2] == "--log":
                log_path = sys.argv[3]
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            txt = send_payload_read_text(h, b"EZ", timeout_s=3.0, idle_stop_s=0.35, initial_wait_s=1.0)
            lib.libusb_release_interface(h, 0)
            lib.libusb_close(h)
            sys.stdout.write(txt if txt.endswith("\n") or not txt else txt + "\n")
            if log_path:
                recs = parse_trap_lines(txt)
                with open(log_path, "a", encoding="utf-8") as fh:
                    for rec in recs:
                        fh.write(json.dumps(rec) + "\n")
                print(f"Appended {len(recs)} fault record(s) to {log_path}")
            return 0 if "FAULTS " in txt else 1
        elif cmd == "fault-test":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            txt = send_payload_read_text(h, b"!", timeout_s=3.0, idle_stop_s=0.35, initial_wait_s=1.0)
            lib.libusb_release_interface(h, 0)
            lib.libusb_close(h)
            sys.stdout.write(txt if txt.endswith("\n") or not txt else txt + "\n")
            ok = ("CRASH_GUARD_TEST: OK" in txt) and ("[TRAP] " in txt)
            return 0 if ok else 1
        elif cmd == "dialer":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            send_cmd(h, "U")
            print("Toggled Dialer UI over USB-C!")
            lib.libusb_release_interface(h, 0)
            lib.libusb_close(h)
            return 0
        elif cmd == "cell-up":
            timeout_s = 300.0
            if len(args) >= 2 and args[0] == "--timeout":
                timeout_s = float(args[1])
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            buf = (ctypes.c_ubyte * 512)()
            for _ in range(32):
                got = ctypes.c_int(0)
                if lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 25) != 0 or got.value == 0:
                    break
            rc = send_cmd(h, "c")
            if rc != 0:
                print(f"ERROR: Failed to send 'c' rc={rc}", file=sys.stderr)
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
                return 1
            out = bytearray()
            t0 = time.monotonic()
            done_at = None
            while time.monotonic() - t0 < timeout_s:
                got = ctypes.c_int(0)
                r = lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 250)
                if r == 0 and got.value > 0:
                    chunk = bytes(buf[:got.value])
                    out.extend(chunk)
                    sys.stdout.write(chunk.decode("utf-8", "replace"))
                    sys.stdout.flush()
                    txt_now = out.decode("utf-8", "replace")
                    if done_at is None and (
                        "MODEM UP:" in txt_now or "[CELL] post_c " in txt_now or
                        "[CELL-UP] DONE " in txt_now or "[CELL-UP] FAIL " in txt_now
                    ):
                        done_at = time.monotonic()
                elif done_at is not None and (time.monotonic() - done_at) >= 0.8:
                    break
            lib.libusb_release_interface(h, 0)
            lib.libusb_close(h)
            txt = out.decode("utf-8", "replace")
            if txt and not txt.endswith("\n"):
                sys.stdout.write("\n")
                sys.stdout.flush()
            ok = ("pdp=up" in txt) or ("[CELL-UP] DONE " in txt and "ping=OK(" in txt)
            return 0 if ok else 1
        elif cmd == "reboot-fb":
            h, _ = open_silo(ctx, 3.0)
            if h:
                send_cmd(h, "F")
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
                print("Sent 'F' over USB-C -> waiting for Fastboot...")
            dt = wait_fastboot(28.0)
            if dt is None:
                print("ERROR: Fastboot did not appear", file=sys.stderr)
                return 1
            print(f"Fastboot ready in {dt:.1f}s!")
            return 0
        elif cmd == "load-el1-fb":
            img_path = sys.argv[2] if len(sys.argv) > 2 else DEFAULT_EL1_FB_IMG
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                return load_el1_fb(h, img_path)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
        elif cmd == "set-dev-key":
            key_u64 = (
                int(wifi_key_s, 16) if (wifi_key_s and not wifi_key_s.lower().startswith("0x"))
                else int(wifi_key_s, 0) if wifi_key_s
                else load_or_create_dev_key(DEFAULT_DEV_KEY_PATH, create=True)
            )
            frame = pack_set_dev_key_usb(key_u64)
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, frame, timeout_s=8.0, idle_stop_s=0.5, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "WIFI DEVKEY: OK" in txt else 1
        elif cmd == "speaker-test":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, b"GA\x07", timeout_s=45.0, idle_stop_s=0.6, initial_wait_s=35.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "SPEAKER_TEST: OK" in txt else 1
        elif cmd == "ota-boot-b":
            img_path = sys.argv[2] if len(sys.argv) > 2 else DEFAULT_EL2_BOOT_IMG
            with open(img_path, "rb") as fh:
                img_bytes = fh.read()
            total_len, digest32 = parse_and_verify_boot_img(img_bytes)
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            t0 = time.monotonic()
            try:
                buf = (ctypes.c_ubyte * 512)()
                for _ in range(32):
                    got = ctypes.c_int(0)
                    if lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 25) != 0 or got.value == 0:
                        break
                stream = b"GO" + struct.pack("<I", total_len) + digest32 + img_bytes
                for off in range(0, len(stream), 4096):
                    ch = stream[off:off + 4096]
                    tx = (ctypes.c_ubyte * len(ch)).from_buffer_copy(ch)
                    sent = ctypes.c_int(0)
                    rc = lib.libusb_bulk_transfer(h, 0x01, tx, len(ch), ctypes.byref(sent), 10000)
                    if rc != 0 or sent.value != len(ch):
                        print(f"ERROR: USB GO stream failed @{off} rc={rc}", file=sys.stderr)
                        return 1
                out = bytearray()
                deadline = time.monotonic() + 120.0
                while time.monotonic() < deadline:
                    got = ctypes.c_int(0)
                    r = lib.libusb_bulk_transfer(h, 0x81, buf, 512, ctypes.byref(got), 250)
                    if r == 0 and got.value > 0:
                        out.extend(bytes(buf[:got.value]))
                        txt = out.decode("utf-8", "replace")
                        if "OK OTA_BOOT_B" in txt or "ERR OTA" in txt:
                            break
                txt = out.decode("utf-8", "replace")
                sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
                dt = time.monotonic() - t0
                if "OK OTA_BOOT_B" in txt:
                    print(f"USB-C OTA -> boot_b VERIFIED ({total_len} B, sha256={digest32.hex()[:16]}) in {dt:.2f}s!")
                    return 0
                return 1
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
        elif cmd == "hit-tree":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                tree = capture_hit_tree(h)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            print(json.dumps(tree))
            return 0
        elif cmd == "home":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, b"H", timeout_s=4.0, idle_stop_s=0.35, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "HOME: OK" in txt else 1
        elif cmd == "tap-el1":
            if len(sys.argv) < 4:
                print("Usage: silo_ctl.py tap-el1 <x> <y>", file=sys.stderr)
                return 1
            payload = pack_tap_el1(int(sys.argv[2]), int(sys.argv[3]))
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=4.0, idle_stop_s=0.35, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if ("EL1 FB TAP: x=" in txt or "CAM TAP: x=" in txt) else 1
        elif cmd == "scroll-el1":
            if len(sys.argv) < 3:
                print("Usage: silo_ctl.py scroll-el1 <dy>", file=sys.stderr)
                return 1
            payload = pack_scroll_el1(int(sys.argv[2]))
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=4.0, idle_stop_s=0.35, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "EL1 FB SCROLL: dy=" in txt else 1
        elif cmd == "key-el1":
            if len(args) < 1:
                print("Usage: silo_ctl.py key-el1 <text>", file=sys.stderr)
                return 1
            raw_s = args[0].encode("utf-8").decode("unicode_escape").encode("latin1")
            payload = pack_key_el1(raw_s)
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=4.0, idle_stop_s=0.35, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "EL1 FB KEY:" in txt else 1
        elif cmd == "mv-cfg":
            payload, origin, spki_hex, has_cf = build_mv_cfg_from_args(args)
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=10.0, idle_stop_s=0.5, initial_wait_s=2.5)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            print(f"mv-cfg summary: origin={origin} spki={spki_hex[:16]}... cf={1 if has_cf else 0}")
            return 0 if "MV CFG: OK" in txt else 1
        elif cmd == "mv-enroll":
            payload, origin, spki_hex, has_cf, dev_id, dev_name = enroll_and_build_mv_cfg(args)
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=10.0, idle_stop_s=0.5, initial_wait_s=2.5)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            print(f"mv-enroll summary: device={dev_name!r} id={dev_id[:8]}... origin={origin} spki={spki_hex[:16]}... cf={1 if has_cf else 0}")
            return 0 if "MV CFG: OK" in txt else 1
        elif cmd == "sip-cfg":
            if len(args) < 1:
                print("Usage: silo_ctl.py sip-cfg <gw_ip> [port=5060]", file=sys.stderr)
                return 1
            gw_ip = args[0]
            gw_port = int(args[1], 0) if len(args) >= 2 else 5060
            payload = pack_sip_cfg_usb(gw_ip, gw_port)
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=6.0, idle_stop_s=0.5, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "SIP CFG: ok" in txt else 1
        elif cmd == "sip-wan-cfg":
            pos_args = []
            sip_dom = os.environ.get("TWILIO_SIP_DOMAIN", "").strip()
            explicit_dom = ""
            mode = 1
            port = 0
            gw_ip_str = ""
            spki_hex = ""
            idx = 0
            while idx < len(args):
                a = args[idx]
                if a == "--sip-domain" and idx + 1 < len(args):
                    sip_dom = args[idx + 1]
                    idx += 2
                elif a == "--domain" and idx + 1 < len(args):
                    explicit_dom = args[idx + 1]
                    idx += 2
                elif a == "--mode" and idx + 1 < len(args):
                    mode = int(args[idx + 1], 0)
                    idx += 2
                elif a == "--port" and idx + 1 < len(args):
                    port = int(args[idx + 1], 0)
                    idx += 2
                elif a == "--gw-ip" and idx + 1 < len(args):
                    gw_ip_str = args[idx + 1]
                    idx += 2
                elif a == "--spki-hex" and idx + 1 < len(args):
                    spki_hex = args[idx + 1]
                    idx += 2
                else:
                    pos_args.append(a)
                    idx += 1
            out_host = pos_args[0] if len(pos_args) >= 1 else os.environ.get("TWILIO_SIP_HOST", "").strip()
            sip_user = pos_args[1] if len(pos_args) >= 2 else os.environ.get("TWILIO_SIP_USER", "").strip()
            sip_pass = pos_args[2] if len(pos_args) >= 3 else os.environ.get("TWILIO_SIP_PASS", "")
            if not out_host and not sip_dom:
                print(
                    "Usage: silo_ctl.py sip-wan-cfg <host> <user> <pass> [--sip-domain D] [--mode 1|2] [--port P]",
                    file=sys.stderr,
                )
                return 1
            payload = pack_sip_wan_cfg_usb(
                out_host,
                sip_user,
                sip_pass,
                domain=explicit_dom,
                sip_domain_env=sip_dom,
                mode=mode,
                port=port,
                gw_ip_str=gw_ip_str,
                spki_hex=spki_hex,
            )
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=10.0, idle_stop_s=0.5, initial_wait_s=2.5)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "SIP WAN:" in txt else 1
        elif cmd == "sip-status":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, b"r", timeout_s=4.0, idle_stop_s=0.35, initial_wait_s=1.5)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "SIP STATUS:" in txt else 1
        elif cmd == "unlock-pin":
            if len(args) < 1:
                print("Usage: silo_ctl.py unlock-pin <4-12 digits>", file=sys.stderr)
                return 1
            payload = pack_unlock_pin_usb(args[0])
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=12.0, idle_stop_s=0.5, initial_wait_s=2.5)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "PIN UNLOCK: OK" in txt else 1
        elif cmd == "cloud-status":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, b"GY\x01", timeout_s=6.0, idle_stop_s=0.4, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "CLOUD STATUS:" in txt else 1
        elif cmd == "cloud-provision":
            # Usage: silo_ctl.py cloud-provision <host> <device_id> [--port 443] [--http] [--ip <override_ip>] [--pin <64hex>]
            if len(args) < 2:
                print("Usage: silo_ctl.py cloud-provision <host> <device_id> [--port N] [--http] [--ip A.B.C.D] [--pin HEX]", file=sys.stderr)
                return 1
            c_host, c_dev = args[0], args[1]
            c_port, c_https, c_ip, c_pin = 443, True, "", ""
            ai = 2
            while ai < len(args):
                if args[ai] == "--port" and ai + 1 < len(args):
                    c_port = int(args[ai + 1]); ai += 2
                elif args[ai] == "--http":
                    c_https = False; ai += 1
                elif args[ai] == "--ip" and ai + 1 < len(args):
                    c_ip = args[ai + 1]; ai += 2
                elif args[ai] == "--pin" and ai + 1 < len(args):
                    c_pin = args[ai + 1]; ai += 2
                else:
                    ai += 1
            if c_https and not c_pin:
                c_pin = fetch_spki_pin_sha256(c_host, c_port).hex()
            payload = pack_cloud_provision_usb(c_host, c_dev, port=c_port, https=c_https, override_ip=c_ip, spki_pin_hex=c_pin)
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, payload, timeout_s=10.0, idle_stop_s=0.5, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "CLOUD CFG: OK" in txt else 1
        elif cmd == "cloud-clear":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, b"GY\x04", timeout_s=8.0, idle_stop_s=0.4, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "CLOUD CFG: CLEARED" in txt else 1
        elif cmd == "save-nv":
            h, _ = open_silo(ctx, 5.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                txt = send_payload_read_text(h, b"K", timeout_s=8.0, idle_stop_s=0.5, initial_wait_s=2.0)
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
            sys.stdout.write(txt if (not txt or txt.endswith("\n")) else txt + "\n")
            return 0 if "NV1 SAVE: OK" in txt else 1
        elif cmd == "call-test":
            number = "15550199"
            ai = 0
            while ai < len(args):
                if args[ai] == "--number" and ai + 1 < len(args):
                    number = args[ai + 1]
                    ai += 2
                else:
                    ai += 1
            h, _ = open_silo(ctx, 8.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} not found", file=sys.stderr)
                return 1
            try:
                t0 = time.monotonic()
                home_out = send_payload_read_text(h, b"H", timeout_s=5.0, idle_stop_s=0.35, initial_wait_s=2.0)
                t_home = (time.monotonic() - t0) * 1000.0
                print(f"[call-test] home ({t_home:.0f} ms): {home_out.strip()}")
                if "HOME: OK" not in home_out:
                    return 1
                # Tap 'Phone' on Launcher (hits Phone button on both 1080x2424 and 1344x2992)
                t1 = time.monotonic()
                tap_out = send_payload_read_text(h, pack_tap_el1(540, 380), timeout_s=6.0, idle_stop_s=0.35, initial_wait_s=2.0)
                t_sw = (time.monotonic() - t1) * 1000.0
                print(f"[call-test] open Phone ({t_sw:.0f} ms): {tap_out.strip()}")
                if "tab=1" not in tap_out:
                    print("ERROR: Did not switch to Phone EL1 (tab=1)", file=sys.stderr)
                    return 1
                # Dial digits one-by-one via GK key-el1 to verify digit entry + UI latency
                key_latencies = []
                for ch in number:
                    if not ("0" <= ch <= "9"):
                        continue
                    tk = time.monotonic()
                    kout = send_payload_read_text(h, pack_key_el1(ch.encode("ascii")), timeout_s=4.0, idle_stop_s=0.25, initial_wait_s=1.5)
                    dt_k = (time.monotonic() - tk) * 1000.0
                    m = re.search(r"\bms=(\d+)", kout)
                    key_latencies.append(int(m.group(1)) if m else int(dt_k))
                    if "EL1 FB KEY:" not in kout:
                        print(f"ERROR: digit {ch} failed: {kout!r}", file=sys.stderr)
                        return 1
                print(f"[call-test] dialed '{number}' ({len(key_latencies)} digits, EL2 step ms={key_latencies})")
                # Place call via Enter key (triggers actId=10 in Phone.lean)
                tc = time.monotonic()
                call_out = send_payload_read_text(h, pack_key_el1(b"\r"), timeout_s=8.0, idle_stop_s=0.4, initial_wait_s=2.0)
                t_call = (time.monotonic() - tc) * 1000.0
                print(f"[call-test] CALL trigger ({t_call:.0f} ms): {call_out.strip()}")
                sip_active = send_payload_read_text(h, b"r", timeout_s=4.0, idle_stop_s=0.3, initial_wait_s=1.5)
                print(f"[call-test] SIP during call: {sip_active.strip()}")
                # Hang up via 'k' (VoiceCall.hangupOrDecline) and verify idle state=0
                hang_out = send_payload_read_text(h, b"k", timeout_s=4.0, idle_stop_s=0.3, initial_wait_s=1.5)
                print(f"[call-test] SIP after hangup: {hang_out.strip()}")
                faults_out = send_payload_read_text(h, b"?", timeout_s=4.0, idle_stop_s=0.3, initial_wait_s=1.5)
                print(f"[call-test] status: {faults_out.strip()}")
                ok = ("EL1 FB KEY:" in call_out) and ("SIP STATUS:" in sip_active) and ("state=0" in hang_out) and ("faults=0" in faults_out)
                if QEMU_SOCK:
                    ok = ok and ("state=3" in sip_active)
                return 0 if ok else 1
            finally:
                lib.libusb_release_interface(h, 0)
                lib.libusb_close(h)
        elif cmd == "deploy":
            img = sys.argv[2] if len(sys.argv) > 2 else DEFAULT_IMG
            out = subprocess.check_output(["fastboot", "devices"], text=True).strip()
            if not has_fastboot_device(out):
                h, _ = open_silo(ctx, 3.0)
                if h:
                    send_cmd(h, "F")
                    lib.libusb_release_interface(h, 0)
                    lib.libusb_close(h)
                    print("Sent 'F' over USB-C -> waiting for Fastboot...", flush=True)
                dt = wait_fastboot(28.0)
                if dt is None:
                    print("ERROR: Fastboot did not appear", file=sys.stderr)
                    return 1
                print(f"Fastboot ready in {dt:.1f}s!", flush=True)
            fb_cmd = ["fastboot"] + (["-s", SERIAL] if SERIAL else []) + ["boot", img]
            subprocess.check_call(fb_cmd)
            h, dt = open_silo(ctx, 30.0)
            if not h:
                print(f"ERROR: 18d1:{PID:04x} did not enumerate within 30s", file=sys.stderr)
                return 1
            print(f"=== CONNECTED TO 18d1:{PID:04x} OVER USB-C IN {dt:.1f}s ===", flush=True)
            print(read_boot_log(h), flush=True)
            lib.libusb_release_interface(h, 0)
            lib.libusb_close(h)
            return 0
        else:
            print(__doc__)
            return 1
    finally:
        lib.libusb_exit(ctx)


if __name__ == "__main__":
    raise SystemExit(main())
