import SiloX86.Hal
import SiloX86.Pci
import SiloX86.IntelNic
import SiloX86.BlockDev
import SiloX86.Nat44
import SiloX86.Router
import SiloX86.NetControl

/-! # SiloX86.Core — Netgate 6100 Pure-Lean 4 x86_64 UEFI Unikernel Entrypoint & Main Loop -/

namespace SiloX86

namespace Core

private def printHelp : BaseIO Unit := do
  Hal.serialPrintln "Commands: ? (help), s (JSON status), n (NIC table), r (CF9 reboot)"

private def pollSerial : BaseIO Unit := do
  let ch ← Hal.serialTryGetc
  if ch == 0xFFFFFFFF then return ()
  match ch.toUInt8 with
  | 0x3F => printHelp -- '?'
  | 0x73 => Hal.serialPuts (← NetControl.statusJson) -- 's'
  | 0x6E => Hal.serialPuts (← NetControl.formatNicTable) -- 'n'
  | 0x72 => -- 'r'
    Hal.serialPrintln "CF9 hardware reboot..."
    Hal.delayMs 50
    Hal.cf9Reset
  | _ => pure ()

@[export silo_x86_lean_main]
def leanMain (_bootInfoPa : UInt64) : BaseIO Unit := do
  let tscMhz := (← Hal.tscKhz) / 1000
  let ecam ← Hal.ecamBase
  let ecamEnd ← Hal.ecamEndBus
  let serAddr ← Hal.serialAddr
  let serMmio ← Hal.serialIsMmio
  let dmaBase ← Hal.dmaBase
  let dmaSize ← Hal.dmaSize

  Hal.serialPrintln ""
  Hal.serialPrintln "==================================================="
  Hal.serialPrintln " SILO X86_64 - PURE LEAN 4 NETGATE 6100 UNIKERNEL"
  Hal.serialPrintln "==================================================="
  Hal.serialPrintln ("TSC MHz  : " ++ Nat.repr tscMhz.toNat)
  Hal.serialPrintln ("ECAM     : 0x" ++ Hal.hexU64 ecam ++ " (end_bus=" ++ Nat.repr ecamEnd.toNat ++ ")")
  Hal.serialPrintln ("UART     : 0x" ++ Hal.hexU64 serAddr ++ (if serMmio != 0 then " (MMIO)" else " (I/O)"))
  Hal.serialPrintln ("DMA Arena: 0x" ++ Hal.hexU64 dmaBase ++ " (" ++ Nat.repr (dmaSize / (1024 * 1024)).toNat ++ " MiB)")

  -- Run Pure-Lean self-tests
  let pciOk ← Pci.selfTestPci
  let wdtOk ← Watchdog.selfTestWatchdog
  let nicOk ← IntelNic.selfTestIntelNic
  let blkOk ← BlockDev.selfTestBlockDev
  let natOk ← Nat44.selfTestNat44
  let dnsOk ← DnsProxy.selfTestDnsProxy
  let wpOk  ← WanProbe.selfTestWanProbe
  let rtrOk ← Router.selfTestRouter
  let netOk ← NetControl.selfTestNetControl
  let appsOk := SiloApps.Runtime.selfTest
  Hal.serialPrintln ("SelfTests: " ++ (if pciOk && wdtOk && nicOk && blkOk && natOk && dnsOk && wpOk && rtrOk && netOk && appsOk then "ALL PASS" else "FAIL"))

  -- Discover and initialize storage for A/B OTA slots
  let sCtrls ← Pci.scanStorageControllers
  let blkReady ← BlockDev.init sCtrls
  let bSlot ← Hal.bootSlot
  let instSt ← Hal.installStatus
  let sA ← Hal.slotALba
  let sB ← Hal.slotBLba
  let espK ← BlockDev.kindLabel
  let slotStr := if bSlot == 1 then "A" else if bSlot == 2 then "B" else "USB"
  Hal.serialPrintln ("BootSlot : " ++ slotStr ++
    " install_status=" ++ Nat.repr instSt.toNat ++
    " esp=" ++ espK ++
    " blk=" ++ (if blkReady then "READY" else "NONE") ++
    " slotA=" ++ Nat.repr sA.toNat ++
    " slotB=" ++ Nat.repr sB.toNat)

  -- Discover and initialize all Intel NICs
  let nics ← Pci.scanIntelNics
  Hal.serialPrintln ("Found " ++ Nat.repr nics.size ++ " Intel NIC(s)")
  let initCount ← IntelNic.initAll nics
  NetControl.init
  let st ← NetControl.getState
  Watchdog.init st.isQemu
  Router.init st.isQemu
  NetControl.initApps
  NetControl.tickApps (← Hal.timeMs)
  Hal.serialPrintln ("Apps     : " ++ (← NetControl.appsSummaryLine))
  if ← Router.isEnabled then
    Router.tick
  else if !st.isQemu && initCount >= 5 then
    NetControl.enableDefaultBridge
  Hal.serialPrintln ("Initialized " ++ Nat.repr initCount ++ " port(s), mgmt=" ++
    SiloNet.Packet.ipv4Str st.localIp ++ ":5112 (BIP-340)" ++
    (if ← Router.isEnabled then " [ROUTER: Multi-WAN Failover + LAN NAT44]" else ""))
  Hal.serialPuts (← NetControl.formatNicTable)
  Hal.serialPrintln "=== SILO X86_64 NETGATE 6100 READY ==="
  NetControl.sendBeacons

  let mut lastLinkMs ← Hal.timeMs
  let mut lastRouterMs := lastLinkMs
  let mut lastBeaconMs := lastLinkMs
  let mut lastWdtMs := lastLinkMs
  let mut loopIter : UInt32 := 0
  while true do
    loopIter := loopIter + 1
    let rtrOn ← Router.isEnabled
    let mut totPkts : UInt64 := 0
    let mut totBytes : UInt64 := 0
    if rtrOn then
      for _ in [:8] do
        let (p, b) ← Router.pollFastPath 128
        totPkts := totPkts + p
        totBytes := totBytes + b
        if p < 32 then break
    else
      let cst ← NetControl.getState
      if cst.fwdOn then
        if cst.bridgeMask != 0 then
          for _ in [:8] do
            let (p, b) ← IntelNic.bridgePollGroup cst.bridgeMask 128 cst.localIp
            totPkts := totPkts + p
            totBytes := totBytes + b
            if p < 32 then break
        else
          let (p1, b1) ← IntelNic.forwardBurst cst.fwdA cst.fwdB 64 cst.localIp
          let (p2, b2) ← IntelNic.forwardBurst cst.fwdB cst.fwdA 64 cst.localIp
          totPkts := p1 + p2
          totBytes := b1 + b2
        if totPkts > 0 then
          NetControl.recordForwardStats totPkts totBytes
    NetControl.pollAllPorts
    if totPkts == 0 || (loopIter &&& 63) == 0 then
      pollSerial
    let nowMs ← Hal.timeMs
    if nowMs - lastWdtMs >= 1000 then
      lastWdtMs := nowMs
      Watchdog.pet
    if rtrOn && nowMs - lastRouterMs >= 500 then
      lastRouterMs := nowMs
      Router.tick
    if nowMs - lastLinkMs >= 2000 then
      lastLinkMs := nowMs
      let n ← IntelNic.portCount
      for i in [:n] do
        let _ ← IntelNic.pollLink i
      NetControl.tickApps nowMs
      if rtrOn then
        Router.tick
    if nowMs - lastBeaconMs >= 5000 then
      lastBeaconMs := nowMs
      NetControl.sendBeacons

end Core

end SiloX86
