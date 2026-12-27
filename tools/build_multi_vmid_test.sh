#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
if [ -z "${STACK_TC:-}" ]; then
  if [ -d "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3" ]; then
    STACK_TC="$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3"
  else
    STACK_TC="$HOME/.elan/toolchains/lean4-stack-v4"
  fi
fi
CC="$LLVM_TC/bin/clang"
LD="build/ld.lld"
mkdir -p build/el2
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"

LN_DIR="${LN_DIR:-$HOME/code/leannative-journey-v2}"
LN_UK_DIR="${LN_UK_DIR:-$LN_DIR/framework/native/unikernel}"

for req in \
  build/guest_net_tls.img build/guest_net_tls.elf \
  build/guest_voice.img   build/guest_voice.elf \
  build/guest_wifi.img    build/guest_wifi.elf \
  build/guest_modem.img   build/guest_modem.elf \
  build/guest_media.img   build/guest_media.elf \
  build/cap_test_el1.img  build/cap_test_el1.elf; do
  if [ ! -f "$req" ]; then
    echo "Missing required EL1 artifact: $req" >&2
    exit 1
  fi
done

echo "4d. Building Multi-VMID (-smp 2) Concurrent System Integration ELF..."

python3 - <<'PY'
import struct

guests = [
    ("net_tls", "build/guest_net_tls.img", "build/guest_net_tls.elf", "p2"),
    ("voice",   "build/guest_voice.img",   "build/guest_voice.elf",   "p2"),
    ("wifi",    "build/guest_wifi.img",    "build/guest_wifi.elf",    "p3"),
    ("modem",   "build/guest_modem.img",   "build/guest_modem.elf",   "p3"),
    ("media",   "build/guest_media.img",   "build/guest_media.elf",   "p3"),
    ("captest", "build/cap_test_el1.img",  "build/cap_test_el1.elf",  "cap"),
]

def elf_syms(path):
    elf = open(path, "rb").read()
    e_shoff, = struct.unpack_from("<Q", elf, 40)
    e_shentsize, e_shnum = struct.unpack_from("<HH", elf, 58)
    secs = [struct.unpack_from("<IIQQQQIIQQ", elf, e_shoff + i * e_shentsize) for i in range(e_shnum)]
    out = {}
    for s in secs:
        if s[1] == 2:
            st = secs[s[6]][4]
            for o in range(s[4], s[4] + s[5], s[9]):
                sn, _, _, shndx, sval, _ = struct.unpack_from("<IBBHQQ", elf, o)
                if shndx != 0 and sn != 0:
                    nm = elf[st + sn:elf.index(b"\x00", st + sn)].decode("utf-8", "replace")
                    if nm.startswith("_el1_"):
                        out[nm] = sval
    return out

with open("build/el2/multi_vmid_blobs.h", "w") as f:
    for tag, img_p, elf_p, kind in guests:
        raw = open(img_p, "rb").read()
        magic, plen, ehash, hdr_tag, man_off, man_len = struct.unpack_from("<QQQQII", raw, 0)
        assert magic == 0x46314C454F4C4953, f"Bad SILOEL1F magic in {img_p}"
        payload = raw[64:64 + plen]
        assert len(payload) == plen
        syms = elf_syms(elf_p)
        if kind == "p2":
            rx_end = syms["_el1_rx_end"]
            ro_end = syms["_el1_ro_end"]
            rw_end = syms["_el1_rw_end"]
        elif kind == "p3":
            rx_end = syms["_el1_text_end"]
            ro_end = syms["_el1_data_start"]
            rw_end = syms["_el1_bss_end"]
        else:
            bss_page = syms["_el1_bss_start"] & ~0xFFF
            rx_end = bss_page
            ro_end = bss_page
            rw_end = (syms["_el1_bss_end"] + 0xFFF) & ~0xFFF

        up = tag.upper()
        f.write(f"#define MV_{up}_RX_END  0x{rx_end:x}ULL\n")
        f.write(f"#define MV_{up}_RO_END  0x{ro_end:x}ULL\n")
        f.write(f"#define MV_{up}_RW_END  0x{rw_end:x}ULL\n")
        f.write(f"#define MV_{up}_MAN_OFF 0x{man_off:x}ULL\n")
        f.write(f"#define MV_{up}_MAN_LEN 0x{man_len:x}ULL\n")
        f.write(f"static const unsigned char g_mv_{tag}_bin[] = {{\n")
        for i in range(0, len(payload), 16):
            f.write("  " + ",".join(f"0x{b:02x}" for b in payload[i:i+16]) + ",\n")
        f.write("};\n")
        print(f"   MV guest[{tag:7s}]: payload={len(payload):6d} B rx=[0,0x{rx_end:x}) ro=[0x{rx_end:x},0x{ro_end:x}) rw_end=0x{rw_end:x} man={man_len} B")
PY

cat > build/el2/multi_vmid_entry.c <<'EOF'
#include <stdint.h>
#include "lean/lean.h"
#include "multi_vmid_blobs.h"

extern void el2_psci_system_off(void) __attribute__((noreturn));
lean_object * initialize_multi__vmid__shim(uint8_t builtin);

void * initialize_silo_SiloEl2_Core(uint8_t builtin) {
    return initialize_multi__vmid__shim(builtin);
}

#define DEF_MV_ACCESSORS(tag, UP) \
LEAN_EXPORT uint64_t mv_##tag##_ptr(void)     { return (uint64_t)(uintptr_t)g_mv_##tag##_bin; } \
LEAN_EXPORT uint64_t mv_##tag##_len(void)     { return (uint64_t)sizeof(g_mv_##tag##_bin); } \
LEAN_EXPORT uint64_t mv_##tag##_rx_end(void)  { return MV_##UP##_RX_END; } \
LEAN_EXPORT uint64_t mv_##tag##_ro_end(void)  { return MV_##UP##_RO_END; } \
LEAN_EXPORT uint64_t mv_##tag##_rw_end(void)  { return MV_##UP##_RW_END; } \
LEAN_EXPORT uint64_t mv_##tag##_man_off(void) { return MV_##UP##_MAN_OFF; } \
LEAN_EXPORT uint64_t mv_##tag##_man_len(void) { return MV_##UP##_MAN_LEN; }

DEF_MV_ACCESSORS(net_tls, NET_TLS)
DEF_MV_ACCESSORS(voice,   VOICE)
DEF_MV_ACCESSORS(wifi,    WIFI)
DEF_MV_ACCESSORS(modem,   MODEM)
DEF_MV_ACCESSORS(media,   MEDIA)
DEF_MV_ACCESSORS(captest, CAPTEST)

void silo_el2_panic_handler(void) { el2_psci_system_off(); }
EOF

cat > build/el2/multi_vmid_shim.lean <<'EOF'
import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Gicv3
import SiloEl2.Oled
import SiloEl2.Power
import SiloEl2.Stage2
import SiloEl2.Scheduler
import SiloEl2.Vault
import SiloEl2.VaultStore
import SiloEl2.KeyBackend
import SiloEl2.CapBroker
import SiloEl2.ServiceHvcs

namespace SiloEl2
namespace MultiVmidTest

structure GuestSpec where
  ptr    : BaseIO UInt64
  len    : BaseIO UInt64
  rxEnd  : BaseIO UInt64
  roEnd  : BaseIO UInt64
  rwEnd  : BaseIO UInt64
  manOff : BaseIO UInt64
  manLen : BaseIO UInt64

@[extern "mv_net_tls_ptr"]     opaque netPtr    : BaseIO UInt64
@[extern "mv_net_tls_len"]     opaque netLen    : BaseIO UInt64
@[extern "mv_net_tls_rx_end"]  opaque netRxEnd  : BaseIO UInt64
@[extern "mv_net_tls_ro_end"]  opaque netRoEnd  : BaseIO UInt64
@[extern "mv_net_tls_rw_end"]  opaque netRwEnd  : BaseIO UInt64
@[extern "mv_net_tls_man_off"] opaque netManOff : BaseIO UInt64
@[extern "mv_net_tls_man_len"] opaque netManLen : BaseIO UInt64

@[extern "mv_voice_ptr"]       opaque voicePtr    : BaseIO UInt64
@[extern "mv_voice_len"]       opaque voiceLen    : BaseIO UInt64
@[extern "mv_voice_rx_end"]    opaque voiceRxEnd  : BaseIO UInt64
@[extern "mv_voice_ro_end"]    opaque voiceRoEnd  : BaseIO UInt64
@[extern "mv_voice_rw_end"]    opaque voiceRwEnd  : BaseIO UInt64
@[extern "mv_voice_man_off"]   opaque voiceManOff : BaseIO UInt64
@[extern "mv_voice_man_len"]   opaque voiceManLen : BaseIO UInt64

@[extern "mv_wifi_ptr"]        opaque wifiPtr    : BaseIO UInt64
@[extern "mv_wifi_len"]        opaque wifiLen    : BaseIO UInt64
@[extern "mv_wifi_rx_end"]     opaque wifiRxEnd  : BaseIO UInt64
@[extern "mv_wifi_ro_end"]     opaque wifiRoEnd  : BaseIO UInt64
@[extern "mv_wifi_rw_end"]     opaque wifiRwEnd  : BaseIO UInt64
@[extern "mv_wifi_man_off"]    opaque wifiManOff : BaseIO UInt64
@[extern "mv_wifi_man_len"]    opaque wifiManLen : BaseIO UInt64

@[extern "mv_modem_ptr"]       opaque modemPtr    : BaseIO UInt64
@[extern "mv_modem_len"]       opaque modemLen    : BaseIO UInt64
@[extern "mv_modem_rx_end"]    opaque modemRxEnd  : BaseIO UInt64
@[extern "mv_modem_ro_end"]    opaque modemRoEnd  : BaseIO UInt64
@[extern "mv_modem_rw_end"]    opaque modemRwEnd  : BaseIO UInt64
@[extern "mv_modem_man_off"]   opaque modemManOff : BaseIO UInt64
@[extern "mv_modem_man_len"]   opaque modemManLen : BaseIO UInt64

@[extern "mv_media_ptr"]       opaque mediaPtr    : BaseIO UInt64
@[extern "mv_media_len"]       opaque mediaLen    : BaseIO UInt64
@[extern "mv_media_rx_end"]    opaque mediaRxEnd  : BaseIO UInt64
@[extern "mv_media_ro_end"]    opaque mediaRoEnd  : BaseIO UInt64
@[extern "mv_media_rw_end"]    opaque mediaRwEnd  : BaseIO UInt64
@[extern "mv_media_man_off"]   opaque mediaManOff : BaseIO UInt64
@[extern "mv_media_man_len"]   opaque mediaManLen : BaseIO UInt64

@[extern "mv_captest_ptr"]     opaque capPtr    : BaseIO UInt64
@[extern "mv_captest_len"]     opaque capLen    : BaseIO UInt64
@[extern "mv_captest_rx_end"]  opaque capRxEnd  : BaseIO UInt64
@[extern "mv_captest_ro_end"]  opaque capRoEnd  : BaseIO UInt64
@[extern "mv_captest_rw_end"]  opaque capRwEnd  : BaseIO UInt64
@[extern "mv_captest_man_off"] opaque capManOff : BaseIO UInt64
@[extern "mv_captest_man_len"] opaque capManLen : BaseIO UInt64

initialize mvTrapStateRef : IO.Ref (Option (IO.Ref Stage2.TrapState)) ← IO.mkRef none

@[export silo_el2_lean_trap]
def mvTrap (tfPa esr far : UInt64) : BaseIO Unit := do
  let some stRef ← mvTrapStateRef.get | return ()
  let fbFlipFn : UInt64 → UInt64 → BaseIO Bool := fun fbOff seq => do
    let st ← stRef.get
    CapBroker.handleHvcFbFlip st.guestBase st.sharedBase fbOff seq
  Stage2.handleTrap stRef (pure ()) CapBroker.handleHvcCapCall fbFlipFn tfPa esr far

private def stageRealGuest (vmid basePa spanSize sharedPa : UInt64) (spec : GuestSpec) : BaseIO Bool := do
  let ptr ← spec.ptr
  let len ← spec.len
  let rxEnd ← spec.rxEnd
  let roEnd ← spec.roEnd
  Hal.memzero basePa spanSize
  Hal.memmove basePa ptr len
  Hal.dcacheCivac basePa spanSize
  Hal.icIallu
  Stage2.resetVmidTable vmid
  -- As ServiceManager does: a guest may print from its own memory, and from nobody else's.
  Stage2.setVmidConsoleBounds vmid basePa (basePa + spanSize)
  let okWx ← Stage2.mapGuestWxSegments vmid basePa 0 rxEnd rxEnd (roEnd - rxEnd) roEnd (spanSize - roEnd)
  let okSh ← Stage2.mapRange4K vmid sharedPa sharedPa Stage2.sharedSize .rwNoExec false
  let hasRwx ← Stage2.hasAnyRwxPte vmid
  return okWx && okSh && !hasRwx

private def runServiceMatrixTest (sc : UInt64) (sr : IO.Ref VaultStore.Store)
    (ctrRef : IO.Ref UInt64) (sharedMain : UInt64) : BaseIO Bool := do
  let scratchBuf := sc + 0x20000
  let modemBuf   : UInt64 := 0x4CE00000
  let wifiBuf    : UInt64 := 0x4C800000
  Hal.memzero scratchBuf 0x4000
  ServiceHvcs.installCallbacks true true sharedMain (some sr) (some ctrRef)
  ServiceHvcs.setVmidMasks (((1 : UInt64) <<< 4) ||| 1) (((1 : UInt64) <<< 5) ||| 1) (((1 : UInt64) <<< 6) ||| 1)
  ServiceHvcs.addUfsAllowSlice 34 4096
  ServiceHvcs.setKlogDenySlice 500 400
  ServiceHvcs.setVmidAccessProfile 2 sharedMain 0x4C000000 0x4C400000 ["beeper", "dev.silo.app", "dev.silo.netguest"]
  ServiceHvcs.setVmidAccessProfile 4 sharedMain 0x4C600000 0x4CC00000 []
  ServiceHvcs.setVmidAccessProfile 5 sharedMain 0x4CC00000 0x4D200000 []
  ServiceHvcs.setVmidAccessProfile 6 sharedMain 0x4D200000 0x4D800000 []

  -- Vault VSVC sign + cross-appId deny + origin-scoped unseal
  let vsvcPa := sharedMain + ServiceHvcs.vsvcShmOff
  Hal.memzero vsvcPa 1024
  Hal.wr32 vsvcPa ServiceHvcs.vsvcMagic
  Hal.wr32 (vsvcPa + 4) ServiceHvcs.vsvcOpSign
  Hal.wr32 (vsvcPa + 12) 6
  Hal.wr32 (vsvcPa + 16) 15
  Hal.wr32 (vsvcPa + 20) 4
  Hal.wr32 (vsvcPa + 24) 32
  Hal.writeBytes (vsvcPa + 32)  "beeper".toUTF8 0 6
  Hal.writeBytes (vsvcPa + 96)  "api.example.org".toUTF8 0 15
  Hal.writeBytes (vsvcPa + 224) "key0".toUTF8 0 4
  Hal.writeBytes (vsvcPa + 288) (ByteArray.mk (Array.replicate 32 0x5A)) 0 32
  let signOk := (← ServiceHvcs.onVaultHvc 2 ServiceHvcs.vsvcShmOff 0 0 0) == 1 &&
                (← Hal.rd32 (vsvcPa + 28)) == 64

  Hal.wr32 (vsvcPa + 12) 8
  Hal.writeBytes (vsvcPa + 32) "attacker".toUTF8 0 8
  let xappDenied := (← ServiceHvcs.onVaultHvc 2 ServiceHvcs.vsvcShmOff 0 0 0) == 0

  -- UFS RO allow vs klog deny vs EL2 RAM protect vs cross-VMID DST deny
  let blkOk     := (← ServiceHvcs.onBlkReadHvc 5 1000 1 modemBuf 0) == 1
  let klogDeny  := (← ServiceHvcs.onBlkReadHvc 5 600  1 modemBuf 0) == 0
  let el2Deny   := (← ServiceHvcs.onBlkReadHvc 5 1000 1 0x80001000 0) == 0
  let xvmidDeny := (← ServiceHvcs.onBlkReadHvc 5 1000 1 wifiBuf 0) == 0

  -- Doorbell kill-switch deny vs allow + wrong VMID deny
  ServiceHvcs.setKillSwitches false false
  let dbWifiOk  := (← ServiceHvcs.onDoorbellHvc 4 ServiceHvcs.dbDevWifiPcie1 0 1 0) == 1
  let dbModemOk := (← ServiceHvcs.onDoorbellHvc 5 ServiceHvcs.dbDevModemPcie0 1 0 0) == 1
  let dbCrossDenied := (← ServiceHvcs.onDoorbellHvc 3 ServiceHvcs.dbDevWifiPcie1 0 1 0) == 0
  ServiceHvcs.setKillSwitches true false
  let dbAirBlocked := (← ServiceHvcs.onDoorbellHvc 4 ServiceHvcs.dbDevWifiPcie1 0 1 0) == 0 &&
                      (← ServiceHvcs.onDoorbellHvc 5 ServiceHvcs.dbDevModemPcie0 1 0 0) == 0
  ServiceHvcs.setKillSwitches false false

  -- Camera I2C sensor allow vs PMIC deny
  let mSens : UInt64 := ((3 : UInt64) <<< 32) ||| ((0x1A : UInt64) <<< 16) ||| ((1 : UInt64) <<< 8) ||| 2
  let mPmic : UInt64 := ((3 : UInt64) <<< 32) ||| ((0x75 : UInt64) <<< 16) ||| ((1 : UInt64) <<< 8) ||| 2
  let i2cAllow := (← ServiceHvcs.onI2cCamHvc 6 mSens 0x0016 0 0) != 0
  let pmicDeny := (← ServiceHvcs.onI2cCamHvc 6 mPmic 0x0000 0 0) == 0

  let ok := signOk && xappDenied && blkOk && klogDeny && el2Deny && xvmidDeny &&
            dbWifiOk && dbModemOk && dbCrossDenied && dbAirBlocked && i2cAllow && pmicDeny
  Console.puts sc "MV Test 1 (ServiceHvcs Allow/Deny): "
  if ok then Console.println sc "PASS"
  else do
    Console.puts sc "FAIL bits="
    Console.putDec sc (if signOk then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if xappDenied then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if blkOk then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if klogDeny then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if el2Deny then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if xvmidDeny then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if dbWifiOk then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if dbModemOk then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if dbCrossDenied then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if dbAirBlocked then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if i2cAllow then 0 else 1)
    Console.puts sc ","; Console.putDec sc (if pmicDeny then 0 else 1)
    Console.println sc ""
  return ok

@[export silo_el2_lean_main]
def multiVmidMain (_fdtPa _runtimeBase : UInt64) : BaseIO Unit := do
  Stage2.initEl2MmuCaches true
  let _ ← Hal.markLeanReady
  let sc : UInt64 := 0x46400000
  Console.init sc 0x09000000
  Console.println sc "=== SILO EL2 MULTI-VMID (-smp 2, gic-version=3) SYSTEM SUITE ==="

  Stage2.resetAllVmidTables
  let gicOk ← Gicv3.initPrimary true

  -- Dual Stage-2 arenas & framebuffers
  let sharedMain : UInt64 := 0x4A000000
  let sharedCap  : UInt64 := 0x4A200000
  let fbA        : UInt64 := 0x46800000
  let fbB        : UInt64 := 0x47400000

  let netBase    : UInt64 := 0x4C000000; let netSpan   : UInt64 := 0x00400000
  let voiceBase  : UInt64 := 0x4C400000; let voiceSpan : UInt64 := 0x00200000
  let wifiBase   : UInt64 := 0x4C600000; let wifiSpan  : UInt64 := 0x00600000
  let modemBase  : UInt64 := 0x4CC00000; let modemSpan : UInt64 := 0x00600000
  let mediaBase  : UInt64 := 0x4D200000; let mediaSpan : UInt64 := 0x00600000
  let capBase    : UInt64 := 0x4E000000; let capSpan   : UInt64 := 0x00200000

  -- Initialize shared VaultStore for NetGuest & WifiDriverGuest
  let (be, _) ← VaultStore.mkRamBackend
  let sr ← VaultStore.init be
  let _ ← VaultStore.unlock sr 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
  let _ ← VaultStore.putKeychain sr "dev.silo.app" "origin:https://api.example.org:443" "bearer" "el2-unsealed-bearer-token".toUTF8
  let _ ← VaultStore.putKeychain sr "silo.wifi" "wifi" "wifi_slot_2" "el2-sealed-wifi-seed".toUTF8
  let ctrRef ← IO.mkRef 1

  let stRef ← IO.mkRef ({
    scratchBase := sc
    sharedBase := sharedMain
    guestBase := netBase
    isQemuVirt := true
  } : Stage2.TrapState)
  mvTrapStateRef.set (some stRef)

  -- Test 1: ServiceHvcs Allow/Deny policy matrix
  let t1Ok ← runServiceMatrixTest sc sr ctrRef sharedMain

  -- Prepare sharedMain rings & CapBroker for NetGuest + VoiceGuest + MediaGuest dual-scanout
  CapBroker.initContext sharedMain netBase sc true true (some sr) none
  Hal.wr64 (sharedMain + 0x0800) 0x4C4E554B30303031
  Hal.dcacheCivac (sharedMain + 0x0800) 64

  -- Stage all 5 Phase 2/3 service guests with strict 4 KiB W^X
  let netSpec   : GuestSpec := ⟨netPtr, netLen, netRxEnd, netRoEnd, netRwEnd, netManOff, netManLen⟩
  let voiceSpec : GuestSpec := ⟨voicePtr, voiceLen, voiceRxEnd, voiceRoEnd, voiceRwEnd, voiceManOff, voiceManLen⟩
  let wifiSpec  : GuestSpec := ⟨wifiPtr, wifiLen, wifiRxEnd, wifiRoEnd, wifiRwEnd, wifiManOff, wifiManLen⟩
  let modemSpec : GuestSpec := ⟨modemPtr, modemLen, modemRxEnd, modemRoEnd, modemRwEnd, modemManOff, modemManLen⟩
  let mediaSpec : GuestSpec := ⟨mediaPtr, mediaLen, mediaRxEnd, mediaRoEnd, mediaRwEnd, mediaManOff, mediaManLen⟩
  let capSpec   : GuestSpec := ⟨capPtr, capLen, capRxEnd, capRoEnd, capRwEnd, capManOff, capManLen⟩

  let s1 ← stageRealGuest 2 netBase   netSpan   sharedMain netSpec
  let s2 ← stageRealGuest 3 voiceBase voiceSpan sharedMain voiceSpec
  let s3 ← stageRealGuest 4 wifiBase  wifiSpan  sharedMain wifiSpec
  let s4 ← stageRealGuest 5 modemBase modemSpan sharedMain modemSpec
  let s5 ← stageRealGuest 6 mediaBase mediaSpan sharedMain mediaSpec

  -- NetGuest asks for random.bytes over its own ring, under its own manifest
  let netManOk := (← CapBroker.installManifestForVmid 2 netBase (← netSpec.manOff) (← netSpec.manLen)).isSome

  -- Map Stage-2 Dual-Scanout FB into VMID 6 (MediaGuest) & draw EL2 trusted top bar
  let fbSurface := Hal.mintDefaultFbSurface true true
  Oled.drawTrustedTopBar fbSurface "MV-SMP" true true 0
  let dualOk ← Oled.initDualScanout 6 fbA fbB 1080 2424 (1080 * 4) sharedMain Stage2.flipScanoutPerms

  -- Wire EL2 QEMU UFS loopback mirrors for ModemDriverGuest LBAs 1000..1015 & 2000
  ServiceHvcs.addQemuUfsMirror 1000 16 (modemBase + 0x002E0000)
  ServiceHvcs.addQemuUfsMirror 2000 1  (modemBase + 0x002F0000)

  -- Test 2: Launch all 5 service guests concurrently on Core 0 + Core 1 (-smp 2)
  Stage2.installStage2Vmid 2
  Scheduler.resetAllVcpus
  let _ ← Scheduler.createVcpu 0 { vmid := 2, entry := netBase,   spEl1 := netBase   + 0x1F0000, a0 := 0, a1 := sharedMain, a2 := netBase,   a3 := netBase   + netSpan,   enableNeon := false, unmaskIrq := true }
  let _ ← Scheduler.createVcpu 1 { vmid := 3, entry := voiceBase, spEl1 := voiceBase + 0x1F0000, a0 := 0, a1 := sharedMain, a2 := voiceBase, a3 := voiceBase + voiceSpan, enableNeon := false, unmaskIrq := true }
  let _ ← Scheduler.createVcpu 2 { vmid := 4, entry := wifiBase,  spEl1 := wifiBase  + 0x1F0000, a0 := 0, a1 := sharedMain, a2 := wifiBase,  a3 := wifiBase  + wifiSpan,  enableNeon := false, unmaskIrq := true }
  let _ ← Scheduler.createVcpu 3 { vmid := 5, entry := modemBase, spEl1 := modemBase + 0x1F0000, a0 := 0, a1 := sharedMain, a2 := modemBase, a3 := modemBase + modemSpan, enableNeon := false, unmaskIrq := true }
  let _ ← Scheduler.createVcpu 4 { vmid := 6, entry := mediaBase, spEl1 := mediaBase + 0x1F0000, a0 := 0, a1 := sharedMain, a2 := mediaBase, a3 := mediaBase + mediaSpan, enableNeon := true,  unmaskIrq := true }

  let smpOk ← Scheduler.runSmpBatch true 10 15000
  let v0 ← Scheduler.getVcpuStats 0
  let v1 ← Scheduler.getVcpuStats 1
  let v2 ← Scheduler.getVcpuStats 2
  let v3 ← Scheduler.getVcpuStats 3
  let v4 ← Scheduler.getVcpuStats 4
  let dualSt ← Oled.getDualScanoutState
  let topBarOk := (← Hal.rd32 (fbA + 10 * 4320 + 10 * 4)) == Oled.colBarBg &&
                  (← Hal.rd32 (fbB + 10 * 4320 + 10 * 4)) == Oled.colBarBg
  let (blkR, _, dbA, _, vOps, _, camA, _) ← ServiceHvcs.getCounters
  let noRwx26 := !(← Stage2.hasAnyRwxPte 2) && !(← Stage2.hasAnyRwxPte 3) &&
                 !(← Stage2.hasAnyRwxPte 4) && !(← Stage2.hasAnyRwxPte 5) && !(← Stage2.hasAnyRwxPte 6)
  let t2Ok := gicOk && s1 && s2 && s3 && s4 && s5 && netManOk && dualOk &&
              smpOk && (← Hal.cpuOnline 1) == 1 &&
              v0.exitCode == 0 && v1.exitCode == 0 && v2.exitCode == 0 &&
              v3.exitCode == 0 && v4.exitCode == 0 &&
              dualSt.flipCount >= 1 && topBarOk && noRwx26 &&
              blkR > 0 && dbA > 0 && vOps > 0 && camA > 0
  Console.puts sc "MV Test 2 (5-Guest SMP Co-Exec)   : "
  if t2Ok then Console.println sc "PASS"
  else do
    Console.puts sc "FAIL smp="; Console.putDec sc (if smpOk then 1 else 0)
    Console.puts sc " e="; Console.putDec sc v0.exitCode; Console.puts sc ","
    Console.putDec sc v1.exitCode; Console.puts sc ","
    Console.putDec sc v2.exitCode; Console.puts sc ","
    Console.putDec sc v3.exitCode; Console.puts sc ","
    Console.putDec sc v4.exitCode
    Console.puts sc " flip="; Console.putDec sc dualSt.flipCount
    Console.puts sc " blk="; Console.putDec sc blkR
    Console.puts sc " db="; Console.putDec sc dbA
    Console.puts sc " v="; Console.putDec sc vOps
    Console.puts sc " cam="; Console.putDec sc camA
    Console.puts sc " ticks="; Console.putDec sc v0.ticksRun; Console.puts sc ","
    Console.putDec sc v1.ticksRun; Console.puts sc ","
    Console.putDec sc v2.ticksRun; Console.puts sc ","
    Console.putDec sc v3.ticksRun; Console.puts sc ","
    Console.putDec sc v4.ticksRun
    Console.puts sc " cpu1="; Console.putDec sc (← Hal.cpuOnline 1)
    Console.puts sc " s2f="; Console.putDec sc (← stRef.get).trapsStage2
    Console.puts sc " far="; Console.putHex64 sc (← stRef.get).lastFaultFar
    Console.puts sc " elr="; Console.putHex64 sc (← stRef.get).lastFaultElr
    Console.println sc ""

  -- Test 3: CapBroker + cap_test_el1 (the app in front, VMID 0) + SPSC Proxy Ring (`NPRQ`/`NPRS`) round-trip on SMP
  Oled.disableDualScanout
  stRef.modify fun s => { s with sharedBase := sharedCap, guestBase := capBase }
  CapBroker.initContext sharedCap capBase sc true true (some sr) none
  let s6 ← stageRealGuest 0 capBase capSpan sharedCap capSpec
  let capManOk ← CapBroker.installManifestIfPresent capBase (← capSpec.manOff) (← capSpec.manLen)

  Stage2.installStage2Vmid 0
  Scheduler.resetAllVcpus
  let _ ← Scheduler.createVcpu 0 { vmid := 0, entry := capBase, spEl1 := capBase + 0x1F0000, a0 := 0, a1 := sharedCap, a2 := capBase, a3 := capBase + capSpan, enableNeon := false, unmaskIrq := true }
  let smpCapOk ← Scheduler.runSmpBatch true 2 4000
  let v5 ← Scheduler.getVcpuStats 0
  let noRwx0 := !(← Stage2.hasAnyRwxPte 0)
  Stage2.installStage2Vmid 0

  -- Verify CapBroker `http.get` over NPRQ/NPRS SPSC proxy ring + pump hook
  let _ ← CapBroker.installManifestBytes (CapBroker.encodeManifest "test.silo.alpha" ["http.get", "clock.*"])
  CapBroker.setAppOriginPolicy "test.silo.alpha" {
    scheme := "https", host := "api.example.invalid", port := 443,
    spkiPinSha256 := ByteArray.mk (Array.replicate 32 0x11),
    injectCfAccess := false
  } true
  CapBroker.setHttpProxyPumpHook (some do
    let reqR := sharedCap + 0x000D0000
    let respR := sharedCap + 0x000E0000
    let rh ← Hal.rd32 (reqR + 0x00)
    let rt ← Hal.rd32 (reqR + 0x40)
    if rh != rt then
      let sPa := reqR + 4096 + (rt % 8).toUInt64 * 4096
      let reqId ← Hal.rd64 sPa
      Hal.wr32 (reqR + 0x40) (rt + 1)
      let ph ← Hal.rd32 (respR + 0x00)
      let rPa := respR + 4096 + (ph % 8).toUInt64 * 4096
      Hal.memzero rPa 4096
      let hdrs := "Date: Thu, 17 Dec 2026 19:40:00 GMT\n".toUTF8
      let body := "{\"proxy\":\"ok\"}".toUTF8
      Hal.wr64 (rPa + 0) reqId
      Hal.wr16 (rPa + 12) 200
      Hal.wr16 (rPa + 18) hdrs.size.toUInt16
      Hal.wr32 (rPa + 20) body.size.toUInt32
      Hal.wr32 (rPa + 24) 0
      Hal.writeBytes (rPa + 32) hdrs 0 hdrs.size.toUInt32
      Hal.writeBytes (rPa + 32 + hdrs.size.toUInt64) body 0 body.size.toUInt32
      Hal.dcacheClean rPa 4096
      Hal.dmb
      Hal.wr32 (respR + 0x00) (ph + 1)
      Hal.dcacheCivac (respR + 0x00) 64
  )
  let httpReq := "{\"id\":99,\"name\":\"http.get\",\"args\":{\"url\":\"https://api.example.invalid/v1/ok\"}}".toUTF8
  let pushed ← CapBroker.pushJsonSlot (sharedCap + CapBroker.capReqRingOff) 99 0 httpReq
  let (hRc, _, _) ← CapBroker.handleHvcCapCall 0 0
  let popped ← CapBroker.popJsonSlot (sharedCap + CapBroker.capRespRingOff)
  CapBroker.setHttpProxyPumpHook none
  let (proxyRingOk, prxDiag) := match popped with
    | some (cid, _, pay) =>
      let hasStatus200 := match CapJson.parseBytes? pay with
        | some j =>
          match j.field? "result" with
          | some r => r.fieldUInt64? "status" == some 200
          | none => false
        | none => false
      (pushed && hRc == 1 && cid == 99 && hasStatus200, String.fromUTF8? pay |>.getD "bad-utf8")
    | none => (false, "none")

  let t3Ok := s6 && capManOk && smpCapOk && v5.exitCode == 0 && noRwx0 && proxyRingOk
  Console.puts sc "MV Test 3 (CapBroker + Proxy SPSC): "
  if t3Ok then Console.println sc "PASS"
  else do
    let st3 ← stRef.get
    Console.puts sc "FAIL s6="; Console.putDec sc (if s6 then 1 else 0)
    Console.puts sc " man="; Console.putDec sc (if capManOk then 1 else 0)
    Console.puts sc " smp="; Console.putDec sc (if smpCapOk then 1 else 0)
    Console.puts sc " e="; Console.putDec sc v5.exitCode
    Console.puts sc " s2f="; Console.putDec sc st3.trapsStage2
    Console.puts sc " ec="; Console.putHex64 sc st3.lastFaultEc
    Console.puts sc " far="; Console.putHex64 sc st3.lastFaultFar
    Console.puts sc " elr="; Console.putHex64 sc st3.lastFaultElr
    Console.puts sc " norwx="; Console.putDec sc (if noRwx0 then 1 else 0)
    Console.puts sc " prx="; Console.putDec sc (if proxyRingOk then 1 else 0)
    Console.puts sc " pushed="; Console.putDec sc (if pushed then 1 else 0)
    Console.puts sc " hRc="; Console.putDec sc hRc
    Console.puts sc " pay="; Console.println sc prxDiag

  let allOk := t1Ok && t2Ok && t3Ok
  Console.println sc (if allOk then "STATUS: ALL MULTI-VMID CHECKS PASSED!" else "STATUS: MULTI-VMID CHECKS FAILED!")
  Hal.psciOff

end MultiVmidTest
end SiloEl2
EOF

EL2_COMMON_CFLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -isystem "$LLVM_TC/include/clang"
  -ffp-contract=off -std=c99
  -fpie -fvisibility=hidden -fno-stack-protector
  -mstrict-align -mgeneral-regs-only -fdata-sections -ffunction-sections
  -fno-vectorize -fno-slp-vectorize
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR" -I build/el2
)

if [ -n "${LEAN_SILICON:-}" ] && [ -f "build/el2/el2_native_hal.o" ] && [ -f "build/el2/mini_rt.o" ]; then
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
    --mod-name multi_vmid_shim compile-file build/el2/multi_vmid_shim.lean build/el2/multi_vmid_shim.o
  INIT_FN="$(nm -g build/el2/multi_vmid_shim.o | awk '$2=="T" && $3 ~ /^initialize_/{print $3}' | tail -n1)"
  sed -i.bak "s/initialize_multi__vmid__shim/$INIT_FN/g" build/el2/multi_vmid_entry.c
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror -o build/el2/multi_vmid_entry.o build/el2/multi_vmid_entry.c
  MV_OBJS=(
    build/el2/pixel_boot.o
    build/el2/el2_native_hal.o
    build/el2/el2_init_rt.o
    build/el2/mini_rt.o
    build/el2/mini_alloc.o
    build/el2/mini_free.o
    build/el2/mini_array.o
    build/el2/mini_string.o
    build/el2/mini_hash.o
    build/el2/mini_utf8.o
    build/el2/multi_vmid_entry.o
    build/el2/multi_vmid_shim.o
  )
else
  LEAN_PATH=".lake/build/lib/lean" "$STACK_TC/bin/lean" \
    -Dcompiler.secret.emitManifest=false \
    -o build/el2/multi_vmid_shim.olean \
    -c build/el2/multi_vmid_shim.c \
    build/el2/multi_vmid_shim.lean

  INIT_FN="$(grep -oE 'LEAN_EXPORT lean_object\* initialize_[A-Za-z0-9_]+' build/el2/multi_vmid_shim.c | awk '{print $NF}' | tail -n1)"
  sed -i.bak "s/initialize_multi__vmid__shim/$INIT_FN/g" build/el2/multi_vmid_entry.c
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror -o build/el2/multi_vmid_entry.o build/el2/multi_vmid_entry.c
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -DNDEBUG -w -I .lake/build/ir -o build/el2/multi_vmid_shim.o build/el2/multi_vmid_shim.c

  MV_OBJS=(
    build/el2/pixel_boot.o
    build/el2/el2_hal.o
    build/el2/ln_unikernel_rt.o
    build/el2/multi_vmid_entry.o
    build/el2/multi_vmid_shim.o
  )
fi
MV_OBJS+=(
  build/el2/SiloPlatform_Types.o
  build/el2/SiloEl2_Hal.o
  build/el2/SiloEl2_AbiLayouts.o
  build/el2/SiloEl2_Console.o
  build/el2/SiloEl2_Gicv3.o
  build/el2/SiloEl2_Power.o
  build/el2/SiloEl2_DsiPanel.o
  build/el2/SiloEl2_Oled.o
  build/el2/SiloEl2_Touch.o
  build/el2/SiloEl2_Dvfs.o
  build/el2/SiloEl2_Usb.o
  build/el2/SiloEl2_Stage2.o
  build/el2/SiloEl2_Scheduler.o
  build/el2/SiloEl2_Vault.o
  build/el2/SiloEl2_AeadKdf.o
  build/el2/SiloEl2_Drbg.o
  build/el2/SiloEl2_TwoSlots.o
  build/el2/SiloEl2_VaultStore.o
  build/el2/SiloEl2_TrustyTipc.o
  build/el2/SiloEl2_SecElem.o
  build/el2/SiloEl2_KeyBackend.o
  build/el2/SiloEl2_Ufs.o
  build/el2/SiloEl2_Ext4.o
  build/el2/SiloEl2_WifiS2mpu.o
  build/el2/SiloEl2_WifiPcie.o
  build/el2/SiloEl2_WifiWpa.o
  build/el2/SiloEl2_Dhcp.o
  build/el2/SiloEl2_WifiBoot.o
  build/el2/SiloEl2_WifiKexec.o
  build/el2/SiloEl2_Tls13.o
  build/el2/SiloEl2_ModemPcie.o
  build/el2/SiloEl2_ModemFs.o
  build/el2/SiloEl2_Modem.o
  build/el2/SiloEl2_Beeper.o
  build/el2/SiloEl2_SipPhone.o
  build/el2/SiloEl2_CameraHw.o
  build/el2/SiloEl2_CameraSensor.o
  build/el2/SiloEl2_CameraCsis.o
  build/el2/SiloEl2_CameraDebayer.o
  build/el2/SiloEl2_CameraRing.o
  build/el2/SiloEl2_Camera.o
  build/el2/SiloEl2_Aoc.o
  build/el2/SiloEl2_Audio.o
  build/el2/SiloEl2_AudioRing.o
  build/el2/SiloEl2_Bluetooth.o
  build/el2/SiloEl2_VoiceCall.o
  build/el2/SiloEl2_Fdt.o
  build/el2/SiloEl2_CapJson.o
  build/el2/Secp_Bytes.o
  build/el2/Secp_Sha256.o
  build/el2/SecpCt_Word.o
  build/el2/SecpCt_Field.o
  build/el2/SecpCt_Scalar.o
  build/el2/SecpCt_Point.o
  build/el2/SecpCt_SecretOps.o
  build/el2/SecpCt_SecretLadderSteps.o
  build/el2/SecpCt_SecretLadder.o
  build/el2/SecpCt_Sha256Words.o
  build/el2/SecpCt_SecretShaSteps.o
  build/el2/SecpCt_SecretSha.o
  build/el2/SecpCt_SecretNonce.o
  build/el2/SecpCt_Schnorr.o
  build/el2/SecpCt_Keys.o
  build/el2/SiloEl2_Btc_Words.o
  build/el2/SiloEl2_Btc_Sha512Steps.o
  build/el2/SiloEl2_Btc_Sha512Block.o
  build/el2/SiloEl2_Btc_Sha512.o
  build/el2/SiloEl2_Btc_Keys.o
  build/el2/SiloEl2_Btc_Tx.o
  build/el2/SiloEl2_Btc_View.o
  build/el2/SiloEl2_Btc_Random.o
  build/el2/SiloEl2_Btc_Signer.o
  build/el2/SiloEl2_Btc_Calls.o
  build/el2/SiloEl2_CapBroker.o
  build/el2/SiloEl2_ServiceHvcs.o
)

"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections -T pixel.ld -o build/silo-multi-vmid-test.elf "${MV_OBJS[@]}"
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary -T pixel.ld -o build/silo-multi-vmid-test.Image "${MV_OBJS[@]}"
echo "   Multi-VMID Image built: build/silo-multi-vmid-test.Image ($(stat -f%z build/silo-multi-vmid-test.Image) B)"

export QEMU_CPU="${QEMU_CPU:-$(if [ -n "${LEAN_SILICON:-}" ]; then echo max; else echo cortex-a57; fi)}"
echo "6d. Booting build/silo-multi-vmid-test.Image in QEMU (-M virt,gic-version=3 -cpu $QEMU_CPU -smp 2)..."
python3 - <<'PY'
import os, select, subprocess, sys, time

cmd = [
    "qemu-system-aarch64",
    "-M", "virt,virtualization=on,gic-version=3",
    "-cpu", os.environ.get("QEMU_CPU", "cortex-a57"),
    "-smp", "2",
    "-m", "512M",
    "-nographic",
    "-kernel", "build/silo-multi-vmid-test.Image",
]
p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
buf = bytearray()
t0 = time.time()
try:
    while time.time() - t0 < 45.0:
        if select.select([p.stdout], [], [], 0.25)[0]:
            chunk = p.stdout.read1(4096)
            if not chunk:
                break
            buf.extend(chunk)
            txt = buf.decode("utf-8", "replace")
            if "STATUS: ALL MULTI-VMID CHECKS PASSED!" in txt or "STATUS: MULTI-VMID CHECKS FAILED!" in txt or "UNEXPECTED TRAP" in txt:
                time.sleep(0.2)
                break
finally:
    p.kill()
    p.wait()
txt = buf.decode("utf-8", "replace")
print(txt)
for req in [
    "MV Test 1 (ServiceHvcs Allow/Deny): PASS",
    "[NETGUEST] LOOPBACK PASS",
    "[VOICEGUEST] LOOPBACK PASS",
    "WIFI_GUEST: PASS",
    "MODEM_GUEST: PASS",
    "MEDIA_GUEST: PASS",
    "MV Test 2 (5-Guest SMP Co-Exec)   : PASS",
    "EL1 CAP TEST    : PASS",
    "MV Test 3 (CapBroker + Proxy SPSC): PASS",
    "STATUS: ALL MULTI-VMID CHECKS PASSED!",
]:
    if req not in txt:
        sys.exit(f"QEMU multi-vmid-test missing expected line: {req}")
PY
