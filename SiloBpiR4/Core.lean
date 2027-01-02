import SiloNet
import SiloApps.Runtime
import SiloEl2.Hal
import SiloEl2.Fdt
import SiloEl2.Console
import SiloEl2.Gicv3
import SiloEl2.Oled
import SiloEl2.Usb
import SiloEl2.MtkEth
import SiloEl2.MtkPpe
import SiloEl2.Router
import SiloEl2.MeshTransit
import SiloEl2.MtkPcie
import SiloEl2.Mt7996
import SiloEl2.Mt7996Mcu
import SiloEl2.Wpa3Sae
import SiloEl2.WifiAp
import SiloEl2.MtkWdt
import SiloEl2.MtkMsdc
import SiloEl2.UbootEnv
import SiloEl2.OtaLifecycle
import SiloEl2.BpiRemote

/-! Lean Pure-Lean 4 ARM64 EL2 Entrypoint for Banana Pi BPI-R4 (MT7988A + MT7996 Wi-Fi 7).

Excludes Pixel phone subsystems (Camera, Audio/AoC, Bluetooth, Modem, SIP, Beeper, Vault, Btc,
Ext4, Ufs, Trusty/SecElem/KeyBackend, CapBroker/ServiceManager/Scheduler/Stage2/Tls13) while
preserving the full BPI-R4 router/Wi-Fi 7/A/B OTA/DeskPilot remote stack and all QEMU self-tests. -/

namespace SiloBpiR4

namespace Core

open SiloEl2

initialize lastDashDrawMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize lastLoopTicksRef  : IO.Ref UInt64 ← IO.mkRef 0
initialize prodAppsRef       : IO.Ref SiloApps.Runtime.ProdAppRuntime ← IO.mkRef {}

/-- Initializes EL2 Stage-1 identity MMU + I/D caches for QEMU virt or Banana Pi BPI-R4.
    On real BPI-R4 (`isBpiR4 = true`):
    - splits `L1[0]` (`0x00000000..0x3FFFFFFF`) via `L2` + `L3` so `MtkEth.ethSramBasePa`
      (`0x15400000..0x1547FFFF`, 512 KiB) is mapped `Normal-NC` (`Attr2=0x44`, UXN/PXN, `0x60B`)
      allowing unaligned `MutByteSlice` word loads/stores without `DFSC=0x21` alignment faults,
      while all surrounding MT7988A MMIO stays `Device-nGnRnE`;
    - splits `L1[1]` (`0x40000000..0x7FFFFFFF`) into 512 × 2 MiB blocks, unmapping
      `0x43000000..0x43200000` (TF-A BL31 TZ `no-map`) and mapping `0x54000000..0x56000000`
      as 32 MiB `Normal-NC` (`Attr2=0x44`, UXN/PXN, `0x609`) for DMA rings. -/
private def initBpiEl2MmuCaches (isLowDram : Bool) (isBpiR4 : Bool := false) : BaseIO Unit := do
  let l1Pa ← Hal.mmuL1Pa
  let l2Gb0Pa ← Hal.mmuL2Gb0Pa
  let l2Gb3Pa ← Hal.mmuL2Gb3Pa
  let l3SramPa ← Hal.mmuL3SramPa
  for i in [1:20] do
    let pa := (i.toUInt64 <<< 30)
    Hal.wr64 (l1Pa + i.toUInt64 * 8) (pa ||| 0x0000000000000705)
  Hal.memzero (l1Pa + 20 * 8) ((512 - 20) * 8)
  if isBpiR4 then
    for k in [:512] do
      let pagePa := (0x15400000 : UInt64) + (k.toUInt64 <<< 12)
      let pte :=
        if pagePa < 0x15480000 then
          pagePa ||| 0x004000000000060B -- 4 KiB L3 page: Normal-NC (Attr2), Outer-Shareable, XN
        else
          pagePa ||| 0x0040000000000403 -- 4 KiB L3 page: Device-nGnRnE (Attr0), XN
      Hal.wr64 (l3SramPa + k.toUInt64 * 8) pte
    for j in [:512] do
      let pa := (j.toUInt64 <<< 21)
      let desc :=
        if pa == 0x15400000 then
          l3SramPa ||| 0x3
        else
          pa ||| 0x0040000000000401
      Hal.wr64 (l2Gb0Pa + j.toUInt64 * 8) desc
    Hal.wr64 l1Pa (l2Gb0Pa ||| 0x3)
    for j in [:512] do
      let pa := (0x40000000 : UInt64) + (j.toUInt64 <<< 21)
      let desc :=
        if pa == 0x43000000 then
          0
        else if pa >= 0x54000000 && pa < 0x56000000 then
          pa ||| 0x0040000000000609
        else
          pa ||| 0x0000000000000705
      Hal.wr64 (l2Gb3Pa + j.toUInt64 * 8) desc
    Hal.wr64 (l1Pa + 1 * 8) (l2Gb3Pa ||| 0x3)
  else
    Hal.wr64 l1Pa 0x0040000000000401
    if !isLowDram then
      Hal.wr64 (l1Pa + 8) ((0x40000000 : UInt64) ||| 0x0040000000000401)
  let mmfr0 ← Hal.mmfr0
  let mut paRange := mmfr0 &&& 0x7
  if paRange > 5 then paRange := 5
  let tcr := (0x80803519 : UInt64) ||| (paRange <<< 16)
  Hal.enableMmu l1Pa tcr

/-- Tames MediaTek MT7988A `toprgu` watchdog (`0x1001C000`) to prevent 30s U-Boot reset. -/
private def wdtTameMtk : BaseIO Unit := do
  let wdtBase : UInt64 := 0x1001C000
  if (← Hal.probeRd32? wdtBase).isNone then return ()
  Hal.wr32 wdtBase 0x22000000
  Hal.wr32 (wdtBase + 0x08) 0x00001971
  Hal.dmb

private def fmtHex64 (v : UInt64) : String := Id.run do
  let mut chars : List Char := []
  for i in [:16] do
    let shift := ((15 - i) * 4).toUInt64
    let n := ((v >>> shift) &&& 0xF).toNat
    chars := chars ++ [if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)]
  return String.ofList chars

private def refreshBpiR4Dashboard (fb : @& Hal.FbSurface) (ethOk ppeOk : Bool)
    (fullRedraw : Bool := false) : BaseIO Unit := do
  let rem ← BpiRemote.getState
  let eth ← MtkEth.getState
  let rtr ← Router.getState
  let ppeFlows ← MtkPpe.activeBoundCount
  let w7 ← Mt7996.getState
  let ap ← WifiAp.getStatus
  let mut staCnt : Nat := 0
  for i in [:ap.stas.size] do
    if ap.stas[i]!.authorized then staCnt := staCnt + 1
  let ota ← OtaLifecycle.getState
  let wdtOn ← MtkWdt.isArmed
  let polStr ← OtaLifecycle.policySummary
  let upMs ← Hal.timeMs
  let isGw := rem.localIp == Router.anycastGwIp
  let wifiUp := ap.active || rem.wifi7Online || w7.fwLoaded || w7.initialized
  let wifiLbl := if w7.fwLoaded then "MT7996 FW ACTIVE" else if wifiUp then "WFDMA0 ACTIVE (MT7996)" else "AWAITING PCIe / FW UPLOAD"
  Oled.drawBpiR4Dashboard fb {
    mgmtIp        := BpiRemote.ipv4Str rem.localIp
    isGatewayMode := isGw
    dhcpLeases    := rtr.leases.size
    ethOk         := ethOk || eth.initialized
    ethTxPackets  := eth.txPackets
    ethRxPackets  := eth.rxPackets
    ethTxBytes    := eth.txBytes
    ethRxBytes    := eth.rxBytes
    wan0Up        := rtr.wan0.health == .up
    wan1Up        := rtr.wan1.health == .up
    wan0Label     := if rtr.wan0.lastReason == "" then (if rtr.wan0.health == .up then "UP" else "DOWN") else rtr.wan0.lastReason
    wan1Label     := if rtr.wan1.lastReason == "" then (if rtr.wan1.health == .up then "UP" else "DOWN") else rtr.wan1.lastReason
    ppeOk         := ppeOk
    ppeFlows      := ppeFlows
    wifi7Online   := wifiUp
    wifi7Label    := wifiLbl
    uptimeMs      := upMs
    authOkCount   := rem.authOkCount
    authErrCount  := rem.authErrCount
    otaReady      := rem.otaReady
    runningSlot   := ota.runningSlot
    upgradeState  := OtaLifecycle.upgradeStateLabel ota
    wdtArmed      := wdtOn
    healthPolicy  := polStr
    wifiApActive  := ap.active
    wifiSsid      := ap.ssid
    wifiChannel   := ap.channel
    wifiStaCount  := staCnt
  } fullRedraw

/-- Zero-UART physical LED state machine for Banana Pi BPI-R4 (Green=GPIO79, Blue=GPIO63). -/
private def computeBpiLeds (tMs ticks : UInt64) (bulkRx upgradePending gwMode wifiFwLoaded wifiApActive : Bool) : Bool × Bool :=
  if bulkRx then
    (true, (ticks &&& 1) == 0)
  else if upgradePending then
    let phase := ((tMs / 125) &&& 1) == 0
    (phase, !phase)
  else
    let blu :=
      if wifiApActive then
        true
      else if wifiFwLoaded then
        (tMs % 2000) < 150
      else
        false
    if gwMode then
      let p := tMs % 1500
      let grn := p < 200 || (p >= 350 && p < 550)
      (grn, blu)
    else
      (true, blu)

private def runBpiR4InteractiveLoop (scratchBase : UInt64) (fb : @& Hal.FbSurface)
    (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (ethOk ppeOk : Bool) (initUiMs initLedMs initArpMs initTicks : UInt64) : BaseIO Unit := do
  let mut lastUiMs  : UInt64 := initUiMs
  let mut lastLedMs : UInt64 := initLedMs
  let mut lastArpMs : UInt64 := initArpMs
  let mut ticks     : UInt64 := initTicks
  while true do
    let tMs ← Hal.timeMs
    let bulkRx ← BpiRemote.isReceivingBulk
    let apOn ← WifiAp.isActive
    if bulkRx || tMs - lastLedMs >= 100 then
      let rem ← BpiRemote.getState
      let ota ← OtaLifecycle.getState
      let w7 ← Mt7996.getState
      let (grnLed, bluLed) := computeBpiLeds tMs ticks bulkRx ota.slot.upgradePending
        (rem.localIp == Router.anycastGwIp) w7.fwLoaded apOn
      MtkEth.setBpiLeds false grnLed bluLed
      lastLedMs := tMs
    if tMs - lastUiMs >= 1000 then
      let prevTicks ← lastLoopTicksRef.get
      lastLoopTicksRef.set ticks
      Mt7996.recordLoopHz (ticks - prevTicks)
      let rem ← BpiRemote.getState
      let w7 ← Mt7996.getState
      let rtr ← Router.getState
      if ← MtkEth.checkTxStalled false ethWin dma then
        let ethSt ← MtkEth.getState
        let dtxNow ← Hal.rd32 (ethWin.feBase + MtkEth.pdmaV3BaseOff + MtkEth.pdmaTxDtxIdx 0)
        let slotIdx := ethSt.txIdx &&& (MtkEth.ringEntries - 1)
        let slotCtrl ← Hal.rd32 (dma.ethTxRing + slotIdx.toUInt64 * MtkEth.descStride + 4)
        let hLive ← Hal.heapLive
        let hPeak ← Hal.heapPeak
        let bcPa : UInt64 := 0x463F0000
        Hal.wr64 (bcPa + 0)  0x53494C4F43525348
        Hal.wr64 (bcPa + 8)  2 -- kind = TX_STALL
        Hal.wr64 (bcPa + 16) ethSt.txIdx.toUInt64
        Hal.wr64 (bcPa + 24) dtxNow.toUInt64
        Hal.wr64 (bcPa + 32) slotCtrl.toUInt64
        Hal.wr64 (bcPa + 40) ticks
        Hal.wr64 (bcPa + 48) hLive
        Hal.wr64 (bcPa + 56) hPeak
        Hal.dcacheCivac bcPa 64
        Mt7996.quiesceForReboot
        MtkWdt.triggerHwReset false
      else
        OtaLifecycle.tickHealthAndCommit false ethOk (rem.authOkCount > 0)
          (rtr.wan0.health == .up || rtr.wan1.health == .up)
          (rem.wifi7Online || w7.fwLoaded)
        let ethSt ← MtkEth.getState
        let mut rt ← prodAppsRef.get
        rt := SiloApps.Runtime.ingestWanSnapshot rt {
          portIdx := 0, wanName := "wan0", device := "gdma2",
          linkUp := rtr.wan0.health == .up, speedMbps := rtr.wan0.speedMbps,
          rxBytes := ethSt.rxBytes, txBytes := ethSt.txBytes,
          isActiveWan := rtr.wan0.health == .up, nowMs := tMs
        } tMs
        rt := SiloApps.Runtime.ingestWanSnapshot rt {
          portIdx := 1, wanName := "wan1", device := "gdma3",
          linkUp := rtr.wan1.health == .up, speedMbps := rtr.wan1.speedMbps,
          rxBytes := ethSt.rxBytes, txBytes := ethSt.txBytes,
          isActiveWan := rtr.wan0.health != .up && rtr.wan1.health == .up, nowMs := tMs
        } tMs
        prodAppsRef.set rt
      lastUiMs := tMs
    if !bulkRx && tMs - lastArpMs >= 10000 then
      let _ ← MtkEth.autoSelectWifiBridgePort false
      BpiRemote.sendGratuitousArp false ethWin dma
      BpiRemote.sendDiagBeacon false ethWin dma
      lastArpMs := tMs
    BpiRemote.pollOnce false ethWin dma scratchBase fb (fun pay => do
      if pay.size == 0 then return "ERR empty\n"
      let c0 := pay.get! 0
      if c0 == 0x4A then
        let line ← Router.statusLine
        let appsLine := SiloApps.Runtime.statusSummaryLine (← prodAppsRef.get)
        return line ++ " " ++ appsLine ++ "\n"
      else
        Usb.handleConsoleCmd false true 0 c0)
      (do
        let now ← Hal.timeMs
        let last ← lastDashDrawMsRef.get
        let apOnNow ← WifiAp.isActive
        let fbBusyNow ← BpiRemote.isFbStreaming
        if (!apOnNow || fbBusyNow) && now - last >= 1000 then
          lastDashDrawMsRef.set now
          refreshBpiR4Dashboard fb ethOk ppeOk false)
    if !bulkRx then
      BpiRemote.tickFbStream false ethWin dma fb
      let fbBusy ← BpiRemote.isFbStreaming
      if apOn then
        WifiAp.pollWifiAndBridge false ethWin dma
      else if !fbBusy then
        Hal.delayMs 2
    ticks := ticks + 1

@[export silo_el2_lean_trap]
def el2LeanTrap (_tfPa _esr _far : UInt64) : BaseIO Unit :=
  pure ()

@[export silo_el2_lean_irq]
def el2LeanIrq (_tfPa _intid : UInt64) : BaseIO Unit :=
  pure ()

@[export silo_el2_secondary_init]
def onSecondaryInit (_cpuId : UInt64) : BaseIO Unit :=
  pure ()

@[export silo_el2_secondary_schedule]
def onSecondarySchedule (_cpuId : UInt64) : BaseIO UInt64 :=
  pure 0xFFFFFFFFFFFFFFFE

@[export silo_el2_panic_handler]
def onPanicHandler (framePa : UInt64) : BaseIO Unit := do
  let scratchBase : UInt64 := 0x46400000
  Console.puts scratchBase "\n[BPI-R4 EL2 PANIC] frame=0x"
  Console.putHex64 scratchBase framePa
  Console.println scratchBase ""

@[export silo_el2_lean_main]
def el2LeanMain (fdtPa runtimeBase : UInt64) : BaseIO Unit := do
  -- On BPI-R4 (4 GB RAM 0x40000000..0x13FFFFFFF), U-Boot relocates fdtPa above 0x80000000
  -- while runtimeBase stays at 0x44000000 (< 0x80000000). Always key earlyLowDram off runtimeBase!
  let earlyLowDram := runtimeBase < 0x80000000
  initBpiEl2MmuCaches earlyLowDram false
  let _ ← Hal.markLeanReady
  let _ ← Hal.enableDit
  let fdt ← Fdt.discover fdtPa

  -- On real Banana Pi BPI-R4 (MT7988A): apply L2 map (protects BL31 @ 0x43000000 & maps 0x54000000 NC DMA)
  -- and tame MT7988A watchdog before touching peripherals.
  if fdt.isBpiR4 then
    initBpiEl2MmuCaches true true
    let wdtSta := (← Hal.probeRd32? 0x1001C00C).getD 0
    let bcPa : UInt64 := 0x463F0000
    let bcMagic ← Hal.rd64 (bcPa + 0)
    let rstBase := "wdt=0x" ++ fmtHex64 wdtSta.toUInt64
    if bcMagic == 0x53494C4F43525348 then
      let kind ← Hal.rd64 (bcPa + 8)
      let a ← Hal.rd64 (bcPa + 16)
      let b ← Hal.rd64 (bcPa + 24)
      let c ← Hal.rd64 (bcPa + 32)
      let hL ← Hal.rd64 (bcPa + 48)
      let hP ← Hal.rd64 (bcPa + 56)
      Hal.wr64 bcPa 0
      Hal.dcacheCivac bcPa 64
      BpiRemote.setLastResetInfo (rstBase ++
        " kind=" ++ Nat.repr kind.toNat ++
        " a=0x" ++ fmtHex64 a ++
        " b=0x" ++ fmtHex64 b ++
        " c=0x" ++ fmtHex64 c ++
        " live=" ++ Nat.repr hL.toNat ++
        " peak=" ++ Nat.repr hP.toNat)
    else
      BpiRemote.setLastResetInfo rstBase
    wdtTameMtk

  let useLowDram := fdt.isQemuVirt || fdt.isBpiR4
  let scratchBase : UInt64 ← if useLowDram then pure 0x46400000 else Hal.scratchPa
  let arenaBase   : UInt64 := if useLowDram then 0x4A000000 else 0x98000000
  let guestBase   := arenaBase + 0x00200000

  Console.init scratchBase fdt.uartBase fdt.uartIs16550
  if fdt.isBpiR4 then
    MtkEth.setBpiLeds false true true
  Console.println scratchBase "SILO EL2 - PURE LEAN 4 BPI-R4 CORE (SiloBpiR4)"
  Console.puts scratchBase "Model     : "
  Console.println scratchBase (if fdt.model == "" then "(unknown)" else fdt.model)
  Console.puts scratchBase "Load PA   : "; Console.putHex64 scratchBase runtimeBase; Console.println scratchBase ""

  if fdt.isQemuVirt then
    let fb ← Oled.probeSplash true true
    let oledOk ← Oled.selfTestOled fb guestBase scratchBase
    let usbOk ← Usb.selfTestUsb true true scratchBase
    Console.puts scratchBase "QEMU Oled/Touch/Usb : "
    Console.println scratchBase (if oledOk && usbOk then "PASS" else "FAIL")

    let siloNetOk := SiloNet.selfTestAll
    Console.puts scratchBase "BPI-R4 SiloNet    : "
    Console.println scratchBase (if siloNetOk then "PASS" else "FAIL")
    if !siloNetOk then
      Console.println scratchBase ("  SiloNet detail: pkt=" ++ (if SiloNet.Packet.selfTest then "1" else "0") ++
        " bip=" ++ (if SiloNet.Bip340Auth.selfTest then "1" else "0") ++
        " sae=" ++ (if SiloNet.Wpa3Sae.selfTest then "1" else "0") ++
        " ie=" ++ (if SiloNet.WifiIe.selfTest then "1" else "0") ++
        " xb=" ++ (if SiloNet.Crossbar.selfTest then "1" else "0") ++
        " gl=" ++ (if SiloNet.Goldilocks.selfTest then "1" else "0") ++
        " whir=" ++ (if SiloNet.WhirZkp.selfTest then "1" else "0") ++
        " tr=" ++ (if SiloNet.TripleRatchetZkp.selfTest then "1" else "0") ++
        " mv2=" ++ (if SiloNet.ManifestV2.selfTest then "1" else "0") ++
        " sdv2=" ++ (if SiloNet.Sdv2Auth.selfTest then "1" else "0"))
    let appsOk := SiloApps.Runtime.selfTest && SiloApps.RatchetApp.selfTest
    Console.puts scratchBase "BPI-R4 SiloApps   : "
    Console.println scratchBase (if appsOk then "PASS" else "FAIL")

    let mtkEthOk ← MtkEth.selfTestMtkEth scratchBase
    let mtkPpeOk ← MtkPpe.selfTestMtkPpe scratchBase
    let routerOk ← Router.selfTestRouter scratchBase
    let meshOk ← MeshTransit.selfTestMeshTransit scratchBase
    let mtkPcieOk ← MtkPcie.selfTestMtkPcie scratchBase
    let mt7996Ok ← Mt7996.selfTestMt7996 scratchBase
    let mt7996McuOk ← Mt7996Mcu.selfTestMt7996Mcu scratchBase
    let wpa3SaeOk ← Wpa3Sae.selfTestWpa3Sae scratchBase
    let wifiApOk ← WifiAp.selfTestWifiAp scratchBase
    let mtkWdtOk ← MtkWdt.selfTestMtkWdt scratchBase
    let mtkMsdcOk ← MtkMsdc.selfTestMtkMsdc scratchBase
    let ubootEnvOk ← UbootEnv.selfTestUbootEnv scratchBase
    let otaLifeOk ← OtaLifecycle.selfTestOtaLifecycle scratchBase
    let bpiRemoteOk ← BpiRemote.selfTestBpiRemote scratchBase
    Console.puts scratchBase "BPI-R4 BpiRemote  : "
    Console.println scratchBase (if bpiRemoteOk then "PASS" else "FAIL")
    if fdt.qemuBpiR4Sim && fdt.siloNodeId > 1 then
      BpiRemote.configureNodeId fdt.siloNodeId
      let stNode ← BpiRemote.getState
      Console.puts scratchBase "BPI-R4 Node       : id="
      Console.putDec scratchBase stNode.nodeId.toUInt64
      Console.puts scratchBase " ip="
      Console.puts scratchBase (BpiRemote.ipv4Str stNode.localIp)
      Console.puts scratchBase " mac="
      Console.println scratchBase (BpiRemote.macStr stNode.myMac)
      BpiRemote.configureNodeId 1
    let allOk := oledOk && usbOk && siloNetOk && appsOk && mtkEthOk && mtkPpeOk && routerOk && meshOk &&
      mtkPcieOk && mt7996Ok && mt7996McuOk && wpa3SaeOk && wifiApOk &&
      mtkWdtOk && mtkMsdcOk && ubootEnvOk && otaLifeOk && bpiRemoteOk
    Console.puts scratchBase "BPI-R4 QEMU Suite : "
    Console.println scratchBase (if allOk then "PASS" else "FAIL")
    Hal.psciOff
    return ()

  -- Real Banana Pi BPI-R4 (MT7988A + MT7996) hardware bring-up path
  if fdt.isBpiR4 then
    MtkEth.initInternalSwitch false
    MtkEth.setBpiLeds false true true
    if !fdt.isQemuVirt then
      MtkWdt.armWdt false 30
    let _ ← Gicv3.initPrimary false true
    let nodeId ← if fdt.siloNodeId > 1 then pure fdt.siloNodeId else UbootEnv.readNodeId false
    BpiRemote.configureNodeId nodeId
    let nodeSt ← BpiRemote.getState
    let ethWin := Hal.mintMtkEthWin ()
    let dma := Hal.mintBpiDmaArena ()
    let ethOk ← MtkEth.initHardware false ethWin dma scratchBase nodeSt.myMac
    if ethOk then
      MtkEth.initAllSfp10g false ethWin nodeSt.myMac
    if !fdt.isQemuVirt then
      MtkWdt.petWdt false
    let ppeOk ← MtkPpe.initHardware false ethWin dma
    if !fdt.isQemuVirt then
      MtkWdt.petWdt false
    let mut wifiOk := false
    for portIdx in [0, 1, 2, 3] do
      if !wifiOk then
        if let some pcie := Hal.mintMtkPcieBus? portIdx.toUInt8 then
          if let some ep ← MtkPcie.initAndProbePort false pcie then
            if ep.vendorId == MtkPcie.mtkVendorId &&
               (ep.deviceId == MtkPcie.mt7996DevIdMain || ep.deviceId == MtkPcie.mt7992DevIdMain) then
              if let some bar := Hal.mintMt7996BarWin? pcie ep.bar0Pa ep.bar0Sz then
                wifiOk ← Mt7996.initWfdma0 false bar dma
    if !fdt.isQemuVirt then
      MtkWdt.petWdt false
    Console.puts scratchBase "BPI-R4 HW Init    : eth="
    Console.puts scratchBase (if ethOk then "OK" else "FAIL")
    Console.puts scratchBase " ppe="
    Console.puts scratchBase (if ppeOk then "OK" else "FAIL")
    Console.puts scratchBase " mt7996="
    Console.println scratchBase (if wifiOk then "OK" else "NONE")
    BpiRemote.setWifi7Online wifiOk
    OtaLifecycle.bootInit false
    let otaBoot ← OtaLifecycle.getState
    Console.puts scratchBase "BPI-R4 A/B Slot   : slot="
    Console.puts scratchBase otaBoot.runningSlot
    Console.puts scratchBase " state="
    Console.puts scratchBase (OtaLifecycle.upgradeStateLabel otaBoot)
    Console.println scratchBase (if (← MtkWdt.isArmed) then " wdt=ARMED" else " wdt=OFF")
    if wifiOk then
      let autoMsg ← WifiAp.tryAutoStartFromSd false dma nodeSt.nodeId
      if !fdt.isQemuVirt then
        MtkWdt.petWdt false
      if autoMsg.length > 0 then
        Console.puts scratchBase "BPI-R4 Auto-AP    : "
        Console.println scratchBase autoMsg
        if (← WifiAp.isActive) then
          BpiRemote.setWifi7Online true
    let simFb ← Oled.probeSplash true true
    refreshBpiR4Dashboard simFb ethOk ppeOk true
    let uiStartMs ← Hal.timeMs
    let rtInit := SiloApps.Runtime.initProdRuntime "bpi-r4" Router.anycastGwIp
    prodAppsRef.set rtInit
    Console.puts scratchBase "BPI-R4 Apps       : "
    Console.println scratchBase (SiloApps.Runtime.statusSummaryLine rtInit)
    Console.puts scratchBase "BPI-R4 Remote     : tcp://"
    Console.puts scratchBase (BpiRemote.ipv4Str nodeSt.localIp)
    Console.puts scratchBase ":5112 (node="
    Console.putDec scratchBase nodeSt.nodeId.toUInt64
    Console.puts scratchBase " mac="
    Console.puts scratchBase (BpiRemote.macStr nodeSt.myMac)
    Console.println scratchBase ", BIP-340 auth) -> LOOP READY"
    let _ ← MtkEth.autoSelectWifiBridgePort false
    runBpiR4InteractiveLoop scratchBase simFb ethWin dma ethOk ppeOk uiStartMs uiStartMs uiStartMs 0
    return ()

  Console.println scratchBase "SiloBpiR4: unsupported board (expected BPI-R4 or QEMU virt)"
  Hal.psciOff

end Core

end SiloBpiR4
