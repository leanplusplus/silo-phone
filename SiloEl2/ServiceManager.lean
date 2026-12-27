import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled
import SiloEl2.Stage2
import SiloEl2.Gicv3
import SiloEl2.Scheduler
import SiloEl2.VaultStore
import SiloEl2.Ufs
import SiloEl2.WifiS2mpu
import SiloEl2.WifiPcie
import SiloEl2.WifiKexec
import SiloEl2.ModemPcie
import SiloEl2.Modem
import SiloEl2.CameraHw
import SiloEl2.CameraCsis
import SiloEl2.CameraRing
import SiloEl2.CapBroker
import SiloEl2.ServiceHvcs
import SiloEl2.Usb

/-! # SiloEl2.ServiceManager — Thin EL2 Orchestrator for the 5 Isolated EL1 Service Guests

Stages, verifies, isolates, and schedules the 5 evicted protocol/driver service guests embedded in
`silo-lean-el2.Image` without re-importing any evicted protocol stack into EL2:
  - `VMID 2` = `NetTls` (`guest_net_tls.img`, `dev.silo.netguest`)
  - `VMID 3` = `Voice`  (`guest_voice.img`,   `dev.silo.voiceguest`)
  - `VMID 4` = `Wifi`   (`guest_wifi.img`,    `dev.silo.driver.wifi`)
  - `VMID 5` = `Modem`  (`guest_modem.img`,   `dev.silo.driver.modem`)
  - `VMID 6` = `Media`  (`guest_media.img`,   `dev.silo.media`, `enableNeon := true`)

`VMID 0` / `VMID 1` remain exclusively for interactive App Guests (`pixel_el1_fb`, `winnow_el1`).
Each service guest receives:
  1. FNV-1a64 payload integrity verification (`SILOEL1F`) + `SILO_MANIFEST` TLV verification
     installed per-VMID in `CapBroker`.
  2. Strict 4 KiB W^X Stage-2 page tables (`RO+X` `.text`, `RO+XN` `.rodata`, `RW+XN` `.data/.bss/stack/heap`)
     audited with `Stage2.hasAnyRwxPte vmid == false`.
  3. Selective 4 KiB mapping of ONLY its authorized SPSC rings inside `sharedBase`, plus S2MPU-caged
     DMA windows on hardware (`0x84000000` Wi-Fi, `0x84200000`+`0xE8000000` Modem, `0x84600000` Camera
     + `fb[back]` for `MediaGuest`).
-/

namespace SiloEl2

namespace ServiceManager

def vmidNetTls : UInt64 := CapBroker.netTlsVmid
def vmidVoice  : UInt64 := 3
def vmidWifi   : UInt64 := 4
def vmidModem  : UInt64 := 5
def vmidMedia  : UInt64 := 6

/-- Per-service incremental hardware cutover bitmask (`SM` / `SM <hex>`):
    enables each isolated `VMID 2..6` service on real Pixel hardware in soak order
    `NetTls -> Voice -> Wifi -> Media -> Modem` with instant EL2 fallback (`0x00`). -/
def maskBitNetTls : UInt8 := 0x01 -- bit0: VMID 2 (NetTls)
def maskBitVoice  : UInt8 := 0x02 -- bit1: VMID 3 (Voice)
def maskBitWifi   : UInt8 := 0x04 -- bit2: VMID 4 (Wifi)
def maskBitMedia  : UInt8 := 0x08 -- bit3: VMID 6 (Media)
def maskBitModem  : UInt8 := 0x10 -- bit4: VMID 5 (Modem)
def maskAllHw     : UInt8 := 0x1F
def defaultHwServiceMask : UInt8 := 0x00

def wxMetaMagic : UInt32 := 0x58574C53 -- "SLWX" LE

-- Disjoint 4 KiB EL2 -> Service Guest command mailboxes inside `sharedBase`
def ncmdShmOff : UInt64 := 0x00116000 -- "NCMD" (NetTls / Beeper / DHCP)
def vcmdShmOff : UInt64 := 0x00117000 -- "VCMD" (Voice / SIP LAN+WAN)
def wcmdShmOff : UInt64 := 0x00118000 -- "WCMD" (WifiDriverGuest join / escan / boot)
def mcmdShmOff : UInt64 := 0x00119000 -- "MCMD" (ModemDriverGuest bringup / rmnet)
def ccmdShmOff : UInt64 := 0x0011A000 -- "CCMD" (MediaGuest camera capture / preview)

def ncmdMagic : UInt32 := 0x444D434E -- "NCMD"
def vcmdMagic : UInt32 := 0x444D4356 -- "VCMD"
def wcmdMagic : UInt32 := 0x444D4357 -- "WCMD"
def mcmdMagic : UInt32 := 0x444D434D -- "MCMD"
def ccmdMagic : UInt32 := 0x444D4343 -- "CCMD"
def mrspMagic : UInt32 := 0x5053524D -- "MRSP" LE (structured guest response at mbox + 0x200)
def mrspOff   : UInt64 := 0x200

-- S2MPU-caged hardware DMA windows
def wifiDmaBase  : UInt64 := 0x84000000
def wifiDmaSize  : UInt64 := 0x00200000
def modemDmaBase : UInt64 := 0x84200000
def modemDmaSize : UInt64 := 0x00200000
def modemGb3Base : UInt64 := 0xE8000000
def modemGb3Size : UInt64 := 0x00200000
def camDmaBase   : UInt64 := 0x84600000
def camDmaSize   : UInt64 := 0x00800000

-- Disjoint back-buffer physical address for MediaGuest dual-scanout
def qemuFbBackBase : UInt64 := 0x47400000
def hwFbBackBase   : UInt64 := 0xA2000000

inductive ServiceKind where
  | netTls
  | voice
  | wifi
  | modem
  | media
  deriving BEq, Inhabited

def ServiceKind.vmid : ServiceKind → UInt64
  | .netTls => vmidNetTls
  | .voice  => vmidVoice
  | .wifi   => vmidWifi
  | .modem  => vmidModem
  | .media  => vmidMedia

def ServiceKind.name : ServiceKind → String
  | .netTls => "NetTls"
  | .voice  => "Voice"
  | .wifi   => "Wifi"
  | .modem  => "Modem"
  | .media  => "Media"

def ServiceKind.expectedAppId : ServiceKind → String
  | .netTls => "dev.silo.netguest"
  | .voice  => "dev.silo.voiceguest"
  | .wifi   => "dev.silo.driver.wifi"
  | .modem  => "dev.silo.driver.modem"
  | .media  => "dev.silo.media"

def ServiceKind.enableNeon : ServiceKind → Bool
  | .media => true
  | _      => false

def ServiceKind.spanBytes : ServiceKind → UInt64
  | .netTls => 0x00400000 -- 4 MiB
  | .voice  => 0x00200000 -- 2 MiB
  | .wifi   => 0x00600000 -- 6 MiB
  | .modem  => 0x00600000 -- 6 MiB
  | .media  => 0x00600000 -- 6 MiB

def ServiceKind.slotOffsetFromArena : ServiceKind → UInt64
  | .netTls => 0x08000000 -- 0x52000000 (QEMU) / 0xA0000000 (HW)
  | .voice  => 0x08400000 -- 0x52400000 (QEMU) / 0xA0400000 (HW)
  | .wifi   => 0x08600000 -- 0x52600000 (QEMU) / 0xA0600000 (HW)
  | .modem  => 0x08C00000 -- 0x52C00000 (QEMU) / 0xA0C00000 (HW)
  | .media  => 0x09200000 -- 0x53200000 (QEMU) / 0xA1200000 (HW)

def allServices : List ServiceKind := [.netTls, .voice, .wifi, .modem, .media]

/-- Recommended Pixel hardware incremental cutover order (`bit0..bit4`). -/
def cutoverOrder : List ServiceKind := [.netTls, .voice, .wifi, .media, .modem]

def ServiceKind.maskBit : ServiceKind → UInt8
  | .netTls => maskBitNetTls
  | .voice  => maskBitVoice
  | .wifi   => maskBitWifi
  | .media  => maskBitMedia
  | .modem  => maskBitModem

structure StagedService where
  kind       : ServiceKind := .netTls
  vmid       : UInt64 := 0
  basePa     : UInt64 := 0
  spanBytes  : UInt64 := 0
  payloadLen : UInt64 := 0
  rxEnd      : UInt64 := 0
  roEnd      : UInt64 := 0
  rwEnd      : UInt64 := 0
  appId      : String := ""
  staged     : Bool   := false
  started    : Bool   := false
  enableNeon : Bool   := false
  runs       : UInt64 := 0
  lastRc     : UInt64 := 0
  deriving Inhabited

structure ManagerState where
  initialized   : Bool   := false
  isQemuVirt    : Bool   := true
  isStallion    : Bool   := true
  hwServiceMask : UInt8  := defaultHwServiceMask
  scratchBase   : UInt64 := 0
  arenaBase     : UInt64 := 0
  sharedBase    : UInt64 := 0
  fbFrontPa     : UInt64 := 0
  fbBackPa      : UInt64 := 0
  fbWidth       : UInt32 := 1080
  fbHeight      : UInt32 := 2424
  fbStride      : UInt32 := 4320
  cmdSeq        : UInt32 := 1
  vendorALba    : UInt64 := 34
  modemALba     : UInt64 := 2000
  netTls        : StagedService := {}
  voice         : StagedService := {}
  wifi          : StagedService := {}
  modem         : StagedService := {}
  media         : StagedService := {}
  deriving Inhabited

private structure WifiBridgeCtx where
  wRef  : IO.Ref WifiKexec.WdevState
  stRef : IO.Ref Stage2.TrapState

initialize mgrStateRef         : IO.Ref ManagerState ← IO.mkRef {}
initialize httpProxyBusyRef    : IO.Ref Bool ← IO.mkRef false
initialize wifiBridgeRef       : IO.Ref (Option WifiBridgeCtx) ← IO.mkRef none
initialize l2BridgeBusyRef     : IO.Ref Bool ← IO.mkRef false
initialize smpWantedForWakeRef : IO.Ref Bool ← IO.mkRef false

private def getSvcSlot (st : ManagerState) : ServiceKind → StagedService
  | .netTls => st.netTls
  | .voice  => st.voice
  | .wifi   => st.wifi
  | .modem  => st.modem
  | .media  => st.media

private def setSvcSlot (st : ManagerState) (k : ServiceKind) (s : StagedService) : ManagerState :=
  match k with
  | .netTls => { st with netTls := s }
  | .voice  => { st with voice := s }
  | .wifi   => { st with wifi := s }
  | .modem  => { st with modem := s }
  | .media  => { st with media := s }

private def embedBoundsFor : ServiceKind → BaseIO (UInt64 × UInt64)
  | .netTls => return (← Hal.embedNetTlsStart, ← Hal.embedNetTlsEnd)
  | .voice  => return (← Hal.embedVoiceStart,  ← Hal.embedVoiceEnd)
  | .wifi   => return (← Hal.embedWifiStart,   ← Hal.embedWifiEnd)
  | .modem  => return (← Hal.embedModemStart,  ← Hal.embedModemEnd)
  | .media  => return (← Hal.embedMediaStart,  ← Hal.embedMediaEnd)

private def mapAuthorizedRings (k : ServiceKind) (sharedBase : UInt64) : BaseIO Bool := do
  let v := k.vmid
  match k with
  | .netTls =>
    let r0 ← Stage2.mapSharedRing v (sharedBase + 0x000000) (sharedBase + 0x000000) 0x001000 true -- LNUK0001 ctrl
    let r1 ← Stage2.mapSharedRing v (sharedBase + 0x008000) (sharedBase + 0x008000) 0x020000 true -- L2 RX+TX rings
    -- Its own pair of capability rings, never the app's: those carry recovery words and payments.
    let capReq := sharedBase + CapBroker.netReqRingOff
    let capResp := sharedBase + CapBroker.netRespRingOff
    let r2 ← Stage2.mapSharedRing v capReq capReq CapBroker.jsonRingTotalBytes true
    let r3 ← Stage2.mapSharedRing v capResp capResp CapBroker.jsonRingTotalBytes true
    let r4 ← Stage2.mapSharedRing v (sharedBase + 0x0D0000) (sharedBase + 0x0D0000) 0x020000 true -- NPRQ+NPRS proxy rings
    let r5 ← Stage2.mapSharedRing v (sharedBase + 0x0F0000) (sharedBase + 0x0F0000) 0x020000 true -- NSKT+NSKR sock rings
    let r6 ← Stage2.mapSharedRing v (sharedBase + 0x110000) (sharedBase + 0x110000) 0x003000 true -- VSVC + NSTS
    let r7 ← Stage2.mapSharedRing v (sharedBase + ncmdShmOff) (sharedBase + ncmdShmOff) 0x001000 true -- NCMD
    return r0 && r1 && r2 && r3 && r4 && r5 && r6 && r7
  | .voice =>
    let r0 ← Stage2.mapSharedRing v (sharedBase + 0x060000) (sharedBase + 0x060000) 0x005000 true -- Audio UL/DL/ACTL
    let r1 ← Stage2.mapSharedRing v (sharedBase + 0x0F0000) (sharedBase + 0x0F0000) 0x020000 true -- NSKT+NSKR sock rings
    let r2 ← Stage2.mapSharedRing v (sharedBase + 0x113000) (sharedBase + 0x113000) 0x001000 true -- VSTS
    let r3 ← Stage2.mapSharedRing v (sharedBase + vcmdShmOff) (sharedBase + vcmdShmOff) 0x001000 true -- VCMD
    return r0 && r1 && r2 && r3
  | .wifi =>
    let r0 ← Stage2.mapSharedRing v (sharedBase + 0x000000) (sharedBase + 0x000000) 0x001000 true -- LNUK0001 ctrl
    let r1 ← Stage2.mapSharedRing v (sharedBase + 0x008000) (sharedBase + 0x008000) 0x020000 true -- L2 RX+TX rings
    let r2 ← Stage2.mapSharedRing v (sharedBase + 0x114000) (sharedBase + 0x114000) 0x002000 true -- VLTU+VLTR
    let r3 ← Stage2.mapSharedRing v (sharedBase + wcmdShmOff) (sharedBase + wcmdShmOff) 0x001000 true -- WCMD
    return r0 && r1 && r2 && r3
  | .modem =>
    let r0 ← Stage2.mapSharedRing v (sharedBase + 0x000000) (sharedBase + 0x000000) 0x001000 true -- LNUK0001 ctrl
    let r1 ← Stage2.mapSharedRing v (sharedBase + 0x008000) (sharedBase + 0x008000) 0x020000 true -- L2 RX+TX rings
    let r2 ← Stage2.mapSharedRing v (sharedBase + mcmdShmOff) (sharedBase + mcmdShmOff) 0x001000 true -- MCMD
    return r0 && r1 && r2
  | .media =>
    let r0 ← Stage2.mapSharedRing v (sharedBase + 0x000000) (sharedBase + 0x000000) 0x001000 true -- FLIP+FBD2
    let r1 ← Stage2.mapSharedRing v (sharedBase + 0x068000) (sharedBase + 0x068000) 0x001000 true -- CAM1
    let r2 ← Stage2.mapSharedRing v (sharedBase + ccmdShmOff) (sharedBase + ccmdShmOff) 0x001000 true -- CCMD
    return r0 && r1 && r2

private def mapAuthorizedDmaAndFb (k : ServiceKind) (isQemuVirt : Bool)
    (fbFrontPa fbBackPa : UInt64) (fbH fbStride : UInt32) : BaseIO Bool := do
  let v := k.vmid
  match k with
  | .netTls | .voice => return true
  | .wifi =>
    if isQemuVirt then return true
    Stage2.mapRange4K v wifiDmaBase wifiDmaBase wifiDmaSize .rwNoExec true
  | .modem =>
    if isQemuVirt then return true
    let d0 ← Stage2.mapRange4K v modemDmaBase modemDmaBase modemDmaSize .rwNoExec false
    let d1 ← Stage2.mapRange4K v modemGb3Base modemGb3Base modemGb3Size .rwNoExec true
    return d0 && d1
  | .media =>
    let camOk ←
      if isQemuVirt then pure true
      else Stage2.mapRange4K v camDmaBase camDmaBase camDmaSize .rwNoExec false
    let fbOk ←
      if fbFrontPa != 0 && fbBackPa != 0 && fbH > Oled.trustedTopY && fbStride >= 1280 then do
        let alignedFb := Oled.alignUp4K (fbH.toUInt64 * fbStride.toUInt64)
        let topFloor := Oled.topBarFloor4K fbStride
        let f0 ← Stage2.mapRange4K v fbFrontPa fbFrontPa alignedFb .roNoExec false
        let f1 ← if topFloor > 0 then Stage2.mapRange4K v fbBackPa fbBackPa topFloor .roNoExec false else pure true
        let f2 ←
          if alignedFb > topFloor then
            Stage2.mapRange4K v (fbBackPa + topFloor) (fbBackPa + topFloor) (alignedFb - topFloor) .rwNoExec true
          else pure true
        pure (f0 && f1 && f2)
      else pure true
    return camOk && fbOk

/-! ### The vault's screen and Media

Media is the only guest that has the display's two buffers in its table: it draws the camera's picture there. While
the vault's screen is up it has neither, so it can neither read the recovery words nor paint over an amount. -/

/-- Takes both buffers from Media and ends the swapping of buffers. After that no core has an old translation left.
    `false`: a page is still there, so nothing secret may be drawn. -/
def takeDisplayFromMedia : BaseIO Bool := do
  Oled.disableDualScanout
  let st ← mgrStateRef.get
  let bytes := Oled.alignUp4K (st.fbHeight.toUInt64 * st.fbStride.toUInt64)
  let mut gone := true
  for buffer in [st.fbFrontPa, st.fbBackPa] do
    if buffer != 0 then
      let _ ← Stage2.mapRange4K vmidMedia buffer buffer bytes .unmapped false
      for page in [:(bytes >>> 12).toNat] do
        gone := gone && (← Stage2.lookupL3Pte vmidMedia (buffer + page.toUInt64 * 4096)).isNone
  Stage2.tlbiVmid vmidMedia
  return gone

/-- Gives Media the two buffers back as it had them at the start: the one that is shown to read, the other to draw. -/
def giveDisplayToMedia : BaseIO Unit := do
  let st ← mgrStateRef.get
  if st.fbFrontPa != 0 && st.fbBackPa != 0 && st.fbHeight > Oled.trustedTopY && st.fbStride >= 1280 then
    Stage2.flipScanoutPerms vmidMedia st.fbFrontPa st.fbBackPa (Oled.topBarFloor4K st.fbStride)
      (Oled.alignUp4K (st.fbHeight.toUInt64 * st.fbStride.toUInt64))

private def stageOneService (k : ServiceKind) (isQemuVirt : Bool)
    (arenaBase sharedBase fbFrontPa fbBackPa : UInt64) (fbH fbStride : UInt32) : BaseIO StagedService := do
  let (imgStart, imgEnd) ← embedBoundsFor k
  let basePa := arenaBase + k.slotOffsetFromArena
  let span := k.spanBytes
  let vmid := k.vmid
  let empty : StagedService := {
    kind := k, vmid := vmid, basePa := basePa, spanBytes := span, enableNeon := k.enableNeon
  }
  if imgStart == 0 || imgEnd <= imgStart + 64 then return empty
  let imgLen := imgEnd - imgStart
  let magic ← Hal.rd64LeMem imgStart
  if magic != WifiKexec.el1FbMagic then return empty
  let plen ← Hal.rd64LeMem (imgStart + 8)
  let ehash ← Hal.rd64LeMem (imgStart + 16)
  let manOff := (← Hal.rd32LeMem (imgStart + 32)).toUInt64
  let manLen := (← Hal.rd32LeMem (imgStart + 36)).toUInt64
  let wxMag ← Hal.rd32LeMem (imgStart + 40)
  let hdrRxEnd := (← Hal.rd32LeMem (imgStart + 44)).toUInt64
  let hdrRoEnd := (← Hal.rd32LeMem (imgStart + 48)).toUInt64
  let hdrRwEnd := (← Hal.rd32LeMem (imgStart + 52)).toUInt64

  if plen == 0 || plen > 0x00180000 || 64 + plen > imgLen then return empty
  if manLen < 32 || manLen > 16384 || manOff + manLen > plen then return empty
  let gotHash ← Hal.fnv1a64Mem (imgStart + 64) plen.toNat
  if gotHash != ehash then return empty

  Hal.memzero basePa span
  Hal.memmove basePa (imgStart + 64) plen
  Hal.dcacheCvau basePa plen
  Hal.icIallu

  let some decMan ← CapBroker.installManifestForVmid vmid basePa manOff manLen
    | do
      Hal.memzero basePa plen
      Hal.dcacheCivac basePa plen
      return empty
  if decMan.appId != k.expectedAppId then
    Hal.memzero basePa plen
    Hal.dcacheCivac basePa plen
    return empty

  -- Resolve exact 4 KiB W^X segment boundaries from SLWX header metadata
  if wxMag != wxMetaMagic then return empty
  if hdrRxEnd == 0 || (hdrRxEnd &&& 0xFFF) != 0 || (hdrRoEnd &&& 0xFFF) != 0 || (hdrRwEnd &&& 0xFFF) != 0 then
    return empty
  if hdrRxEnd > hdrRoEnd || hdrRoEnd >= span then return empty

  Stage2.resetVmidTable vmid
  let okWx ← Stage2.mapGuestWxSegments vmid basePa 0 hdrRxEnd hdrRxEnd (hdrRoEnd - hdrRxEnd) hdrRoEnd (span - hdrRoEnd)
  let okRings ← mapAuthorizedRings k sharedBase
  let okDma ← mapAuthorizedDmaAndFb k isQemuVirt fbFrontPa fbBackPa fbH fbStride
  let anyRwx ← Stage2.hasAnyRwxPte vmid
  if !okWx || !okRings || !okDma || anyRwx then
    Stage2.resetVmidTable vmid
    return empty

  Stage2.setVmidConsoleBounds vmid basePa (basePa + span)
  let spEl1 := basePa + 0x001F0000
  let vcpuOk ← Scheduler.createVcpu vmid {
    vmid := vmid
    entry := basePa
    spEl1 := spEl1
    a0 := 0
    a1 := sharedBase
    a2 := basePa
    a3 := basePa + span
    enableNeon := k.enableNeon
    unmaskIrq := isQemuVirt
  }
  if !vcpuOk then return empty

  return {
    kind := k
    vmid := vmid
    basePa := basePa
    spanBytes := span
    payloadLen := plen
    rxEnd := hdrRxEnd
    roEnd := hdrRoEnd
    rwEnd := hdrRwEnd
    appId := decMan.appId
    staged := true
    enableNeon := k.enableNeon
  }

private def configureServiceHvcsForLive (isQemuVirt isStallion : Bool)
    (sharedBase : UInt64) (st : ManagerState) : BaseIO Unit := do
  let (sr?, ctr?) ← match ← CapBroker.getStoreAndDrbg with
    | some (sr, ctr) => pure (some sr, some ctr)
    | none => pure (none, none)
  ServiceHvcs.installCallbacks isQemuVirt isStallion sharedBase sr? ctr?
  ServiceHvcs.setVmidMasks
    ((1 : UInt64) <<< vmidWifi)
    ((1 : UInt64) <<< vmidModem)
    ((1 : UInt64) <<< vmidMedia)
  ServiceHvcs.setVmidAccessProfile vmidNetTls sharedBase st.netTls.basePa (st.netTls.basePa + st.netTls.spanBytes)
    ["dev.silo.netguest", "dev.silo.app", "beeper"]
  ServiceHvcs.setVmidAccessProfile vmidVoice sharedBase st.voice.basePa (st.voice.basePa + st.voice.spanBytes)
    ["dev.silo.voiceguest", "sip"]
  ServiceHvcs.setVmidAccessProfile vmidWifi sharedBase st.wifi.basePa (st.wifi.basePa + st.wifi.spanBytes)
    ["dev.silo.driver.wifi", "silo.wifi"]
  ServiceHvcs.setVmidAccessProfile vmidModem sharedBase st.modem.basePa (st.modem.basePa + st.modem.spanBytes)
    ["dev.silo.driver.modem"]
  ServiceHvcs.setVmidAccessProfile vmidMedia sharedBase st.media.basePa (st.media.basePa + st.media.spanBytes)
    ["dev.silo.media"]
  if !isQemuVirt then
    ServiceHvcs.addVmidRamRange vmidWifi wifiDmaBase (wifiDmaBase + wifiDmaSize)
    ServiceHvcs.addVmidRamRange vmidModem modemDmaBase (modemDmaBase + modemDmaSize)
    -- Clear QEMU default UFS slice and populate real Pixel GPT RO allow/deny slices fail-closed
    ServiceHvcs.clearUfsAllowSlices
    let (gptOk, vLba, mLba) ← ServiceHvcs.loadHwUfsSlicesFromGpt
    if gptOk then
      mgrStateRef.modify fun cur => { cur with vendorALba := vLba, modemALba := mLba }
  else
    -- QEMU loopback mirrors for ModemDriverGuest synthetic F2FS (1000..1015) & TOC (2000)
    ServiceHvcs.addUfsAllowSlice 34 4096
    ServiceHvcs.addQemuUfsMirror 1000 16 (st.modem.basePa + 0x002E0000)
    ServiceHvcs.addQemuUfsMirror 2000 1  (st.modem.basePa + 0x002F0000)

private def syncVaultBackendToHvcs : BaseIO Unit := do
  if let some (sr, ctr) ← CapBroker.getStoreAndDrbg then
    ServiceHvcs.setVaultBackend sr ctr

/-- Writes active network config (Wi-Fi if associated, else LTE `rmnet0`) into `ln_uk_ctrl`
    (`sharedBase + 0x0800`) at canonical `ln_unikernel_abi.h` offsets (`mac=32, link=38, ip=40,
    gw=44, mask=48, dns=52`) so `NetTls` (`VMID 2`) sees the live Wi-Fi OR LTE IPv4/DNS/MAC. -/
def syncNetCtrlToGuest (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let c := sharedBase + 0x0800
  Hal.wr64 c 0x4C4E554B30303031
  let w ← wRef.get
  if w.active && w.booted && w.dhcpIp != 0 then
    Hal.wr8 (c + 32) ((w.myMacHi >>> 8) &&& 0xFF).toUInt8
    Hal.wr8 (c + 33) (w.myMacHi &&& 0xFF).toUInt8
    Hal.wr8 (c + 34) ((w.myMacLo >>> 24) &&& 0xFF).toUInt8
    Hal.wr8 (c + 35) ((w.myMacLo >>> 16) &&& 0xFF).toUInt8
    Hal.wr8 (c + 36) ((w.myMacLo >>> 8) &&& 0xFF).toUInt8
    Hal.wr8 (c + 37) (w.myMacLo &&& 0xFF).toUInt8
    Hal.wr8 (c + 38) 1
    Hal.wr8 (c + 39) 0
    Hal.wr32LeMem (c + 40) w.dhcpIp
    Hal.wr32LeMem (c + 44) w.gwIp
    Hal.wr32LeMem (c + 48) w.dhcpMask
    Hal.wr32LeMem (c + 52) w.dnsIp
  else if let some (myIp, myMacHi, myMacLo, mask, dns) ← Modem.netCfg wRef then
    Hal.wr8 (c + 32) ((myMacHi >>> 8) &&& 0xFF).toUInt8
    Hal.wr8 (c + 33) (myMacHi &&& 0xFF).toUInt8
    Hal.wr8 (c + 34) ((myMacLo >>> 24) &&& 0xFF).toUInt8
    Hal.wr8 (c + 35) ((myMacLo >>> 16) &&& 0xFF).toUInt8
    Hal.wr8 (c + 36) ((myMacLo >>> 8) &&& 0xFF).toUInt8
    Hal.wr8 (c + 37) (myMacLo &&& 0xFF).toUInt8
    Hal.wr8 (c + 38) 1
    Hal.wr8 (c + 39) 0
    Hal.wr32LeMem (c + 40) myIp
    Hal.wr32LeMem (c + 44) myIp
    Hal.wr32LeMem (c + 48) mask
    Hal.wr32LeMem (c + 52) dns
  else
    Hal.wr8 (c + 38) 0
  Hal.dcacheCivac c 64

def syncWifiCtrlToNetGuest (sharedBase : UInt64) (w : WifiKexec.WdevState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let c := sharedBase + 0x0800
  Hal.wr64 c 0x4C4E554B30303031
  Hal.wr8 (c + 32) ((w.myMacHi >>> 8) &&& 0xFF).toUInt8
  Hal.wr8 (c + 33) (w.myMacHi &&& 0xFF).toUInt8
  Hal.wr8 (c + 34) ((w.myMacLo >>> 24) &&& 0xFF).toUInt8
  Hal.wr8 (c + 35) ((w.myMacLo >>> 16) &&& 0xFF).toUInt8
  Hal.wr8 (c + 36) ((w.myMacLo >>> 8) &&& 0xFF).toUInt8
  Hal.wr8 (c + 37) (w.myMacLo &&& 0xFF).toUInt8
  Hal.wr8 (c + 38) (if w.booted && w.dhcpIp != 0 then 1 else 0)
  Hal.wr8 (c + 39) 0
  Hal.wr32LeMem (c + 40) w.dhcpIp
  Hal.wr32LeMem (c + 44) w.gwIp
  Hal.wr32LeMem (c + 48) w.dhcpMask
  Hal.wr32LeMem (c + 52) w.dnsIp
  Hal.dcacheCivac c 64

/-- Pushes a received hardware Ethernet L2 frame into the Stage-2 `L2_RX` ring (`sharedBase + 0x08000`)
    when `NetTls` or `Voice` hardware cutover is enabled. -/
def pushHwEthToL2Rx (frame : @& ByteArray) : BaseIO Unit := do
  let st ← mgrStateRef.get
  if st.isQemuVirt || st.sharedBase == 0 then return ()
  if (st.hwServiceMask &&& (maskBitNetTls ||| maskBitVoice)) == 0 then return ()
  if frame.size == 0 || frame.size > 1536 then return ()
  let r := st.sharedBase + 0x00008000
  Hal.dcacheCivac r 192
  let h ← Hal.rd32 r
  Hal.dmb
  let t ← Hal.rd32 (r + 64)
  if h - t >= 31 then return ()
  let sPa := r + 2048 + (h % 31).toUInt64 * 2048
  Hal.wr16 sPa frame.size.toUInt16
  Hal.wr16 (sPa + 2) 0
  Hal.writeBytes (sPa + 64) frame 0 frame.size.toUInt32
  Hal.dcacheCivac sPa (64 + frame.size.toUInt64)
  Hal.dmb
  Hal.wr32 r (h + 1)
  Hal.dmb
  Hal.dcacheCivac r 64
  ServiceHvcs.recordL2BridgeStats 0 1

/-- Bridges Stage-2 L2 SPSC rings (`L2_TX` `0x018000` / `L2_RX` `0x008000`) with active
    Wi-Fi (`WifiKexec`) OR LTE (`Modem.rmnet0`) frames so `NetTls` & `Voice` on Core 1 stay
    live seamlessly across Wi-Fi <-> LTE handoffs! -/
def pumpNetL2BridgeOnce : BaseIO Unit := do
  if ← l2BridgeBusyRef.get then return ()
  let st ← mgrStateRef.get
  if st.isQemuVirt || st.sharedBase == 0 then return ()
  if (st.hwServiceMask &&& (maskBitNetTls ||| maskBitVoice)) == 0 then return ()
  let some ctx ← wifiBridgeRef.get | return ()
  let w ← ctx.wRef.get
  let wifiUp := w.active && w.booted && w.dhcpIp != 0
  let lteUp ← if wifiUp then pure false else Modem.isRmnetReady
  if !wifiUp && !lteUp then return ()
  l2BridgeBusyRef.set true
  syncNetCtrlToGuest st.sharedBase ctx.wRef
  let txRing := st.sharedBase + 0x00018000
  let rxRing := st.sharedBase + 0x00008000
  if wifiUp then
    let txTail0 ← Hal.rd32 (txRing + 64)
    let rxHead0 ← Hal.rd32 rxRing
    WifiKexec.pumpL2Once ctx.wRef ctx.stRef true
    let txTail1 ← Hal.rd32 (txRing + 64)
    let rxHead1 ← Hal.rd32 rxRing
    let txDelta := if txTail1 >= txTail0 then (txTail1 - txTail0).toUInt64 else 0
    let rxDelta := if rxHead1 >= rxHead0 then (rxHead1 - rxHead0).toUInt64 else 0
    ServiceHvcs.recordL2BridgeStats txDelta rxDelta
  else
    -- LTE rmnet0 bridge: drain up to 8 frames from Stage-2 L2_TX -> Modem.netTxEth
    let mut txCnt : UInt64 := 0
    for _ in [:8] do
      Hal.dcacheCivac txRing 192
      let h ← Hal.rd32 txRing
      Hal.dmb
      let t ← Hal.rd32 (txRing + 64)
      if t == h then break
      let sPa := txRing + 2048 + (t % 31).toUInt64 * 2048
      Hal.dcacheCivac sPa 1600
      let flen ← Hal.rd16 sPa
      if flen > 0 && flen <= 1536 then
        let frame ← Hal.readBytes (sPa + 64) flen.toUInt32
        let _ ← Modem.netTxEth ctx.wRef frame
        txCnt := txCnt + 1
      Hal.dmb
      Hal.wr32 (txRing + 64) (t + 1)
      Hal.dmb
      Hal.dcacheCivac (txRing + 64) 64
    ServiceHvcs.recordL2BridgeStats txCnt 0
  l2BridgeBusyRef.set false

def pumpWifiL2BridgeOnce : BaseIO Unit := pumpNetL2BridgeOnce

/-- Attaches live `WifiBoot`/`WifiKexec` state so `NetTls` & `Voice` SPSC rings bridge
    directly over real Pixel BCM4390 L2 frames without moving Wi-Fi into EL1 prematurely. -/
def attachWifiL2Bridge (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState) : BaseIO Unit := do
  wifiBridgeRef.set (some { wRef := wRef, stRef := stRef })
  ServiceHvcs.setL2KickHook (some pumpWifiL2BridgeOnce)

/-- Returns the live per-service hardware cutover bitmask (`bit0=NetTls, bit1=Voice, bit2=Wifi, bit3=Media, bit4=Modem`). -/
def getHwServiceMask : BaseIO UInt8 :=
  return (← mgrStateRef.get).hwServiceMask

/-- True iff `k` is staged and enabled for isolated EL1 execution (`true` in QEMU; gated by `hwServiceMask` on HW). -/
def isServiceHwEnabled (k : ServiceKind) : BaseIO Bool := do
  let st ← mgrStateRef.get
  let s := getSvcSlot st k
  if !st.initialized || !s.staged then return false
  if st.isQemuVirt then return true
  return (st.hwServiceMask &&& k.maskBit) != 0

/-- True iff the raw `hwServiceMask` bit for `k` is set (independent of QEMU override). -/
def isServiceMaskBitSet (k : ServiceKind) : BaseIO Bool := do
  let st ← mgrStateRef.get
  return (st.hwServiceMask &&& k.maskBit) != 0

private def hexByteStr (b : UInt8) : String :=
  let hx (n : UInt8) : Char :=
    let d := (n &&& 0xF).toNat
    Char.ofNat (if d < 10 then 48 + d else 87 + d)
  String.ofList ['0', 'x', hx (b >>> 4), hx b]

def formatHwServiceMask : BaseIO String := do
  let st ← mgrStateRef.get
  let (l2Tx, l2Rx) ← ServiceHvcs.getL2BridgeStats
  let mut body := ""
  for k in cutoverOrder do
    let s := getSvcSlot st k
    let on := (st.hwServiceMask &&& k.maskBit) != 0
    let sep := if body == "" then "" else " "
    body := body ++ sep ++ k.name ++ "=" ++ (if on then "1" else "0") ++
      "[v" ++ Nat.repr s.vmid.toNat ++ ",stg=" ++ (if s.staged then "1" else "0") ++ "]"
  return "SVC_MASK=" ++ hexByteStr st.hwServiceMask ++ " (" ++ body ++ ")" ++
    " l2=" ++ Nat.repr l2Tx.toNat ++ "/" ++ Nat.repr l2Rx.toNat ++
    " order=NetTls>Voice>Wifi>Media>Modem\n"

private def hexDigitVal? (b : UInt8) : Option UInt8 :=
  if b >= 48 && b <= 57 then some (b - 48)
  else if b >= 97 && b <= 102 then some (b - 97 + 10)
  else if b >= 65 && b <= 70 then some (b - 65 + 10)
  else none

/-- Parses a hex service bitmask (`"03"`, `"0x1f"`, `"1F"`, etc.) for the USB `SM <hex>` command. -/
def parseHexMask? (raw : String) : Option UInt8 := Id.run do
  let bs := raw.toUTF8
  let mut lo : Nat := 0
  let mut hi : Nat := bs.size
  while lo < hi && (bs.get! lo == 32 || bs.get! lo == 9 || bs.get! lo == 10 || bs.get! lo == 13) do
    lo := lo + 1
  while hi > lo && (bs.get! (hi - 1) == 32 || bs.get! (hi - 1) == 9 || bs.get! (hi - 1) == 10 || bs.get! (hi - 1) == 13) do
    hi := hi - 1
  if lo >= hi then return none
  if lo + 2 <= hi && bs.get! lo == 48 && (bs.get! (lo + 1) == 120 || bs.get! (lo + 1) == 88) then
    lo := lo + 2
  if lo >= hi || hi - lo > 4 then return none
  let mut acc : UInt32 := 0
  for i in [lo:hi] do
    match hexDigitVal? (bs.get! i) with
    | none => return none
    | some d => acc := (acc <<< 4) ||| d.toUInt32
  if acc > 0xFF then return none
  return some acc.toUInt8

/-- Stages all 5 embedded EL1 service guests into disjoint physical slots + isolated 4 KiB W^X
    Stage-2 VMIDs (`2..6`), verifies `SILOEL1F` FNV-1a64 + `SILO_MANIFEST` TLV, maps ONLY each
    guest's authorized SPSC rings + DMA windows, and creates their vCPUs in `Scheduler`.
    Restores active `VTTBR_EL2` to VMID 0 before returning. -/
def initAndStageAll (isQemuVirt isStallion : Bool)
    (scratchBase arenaBase sharedBase : UInt64) (fb : @& Hal.FbSurface) : BaseIO Bool := do
  Scheduler.resetAllVcpus
  -- Zero command mailboxes cleanly
  Hal.memzero (sharedBase + ncmdShmOff) 0x5000
  Hal.dcacheCivac (sharedBase + ncmdShmOff) 0x5000
  Hal.wr64 (sharedBase + 0x0800) 0x4C4E554B30303031 -- "LNUK0001"
  Hal.dcacheCivac (sharedBase + 0x0800) 64

  let fbBackPa := if isQemuVirt then qemuFbBackBase else hwFbBackBase
  let sNet   ← stageOneService .netTls isQemuVirt arenaBase sharedBase fb.fbBase fbBackPa fb.height fb.stride
  let sVoice ← stageOneService .voice  isQemuVirt arenaBase sharedBase fb.fbBase fbBackPa fb.height fb.stride
  let sWifi  ← stageOneService .wifi   isQemuVirt arenaBase sharedBase fb.fbBase fbBackPa fb.height fb.stride
  let sModem ← stageOneService .modem  isQemuVirt arenaBase sharedBase fb.fbBase fbBackPa fb.height fb.stride
  let sMedia ← stageOneService .media  isQemuVirt arenaBase sharedBase fb.fbBase fbBackPa fb.height fb.stride

  let initMask : UInt8 := if isQemuVirt then maskAllHw else defaultHwServiceMask
  let allStaged := sNet.staged && sVoice.staged && sWifi.staged && sModem.staged && sMedia.staged
  let st : ManagerState := {
    initialized := allStaged
    isQemuVirt := isQemuVirt
    isStallion := isStallion
    hwServiceMask := initMask
    scratchBase := scratchBase
    arenaBase := arenaBase
    sharedBase := sharedBase
    fbFrontPa := fb.fbBase
    fbBackPa := fbBackPa
    fbWidth := fb.width
    fbHeight := fb.height
    fbStride := fb.stride
    cmdSeq := 1
    netTls := sNet
    voice := sVoice
    wifi := sWifi
    modem := sModem
    media := sMedia
  }
  mgrStateRef.set st
  ServiceHvcs.setHwCutoverMask initMask
  configureServiceHvcsForLive isQemuVirt isStallion sharedBase st
  Stage2.installStage2Vmid 0
  return allStaged

private def nextCmdSeq : BaseIO UInt32 := do
  let st ← mgrStateRef.get
  let s := st.cmdSeq
  mgrStateRef.set { st with cmdSeq := s + 1 }
  return s

private def trimCtrl (s : String) : String :=
  let utf := s.toUTF8
  let rec trimIdx : Nat → Nat
    | 0 => 0
    | k' + 1 =>
      let b := if h : k' < utf.size then utf[k'] else 0
      if b == 0x0A || b == 0x0D then trimIdx k' else k' + 1
  let endIdx := trimIdx utf.size
  Id.run do
    let mut chars : List Char := []
    for i in [:endIdx] do
      let b := if hb : i < utf.size then utf[i] else 32
      chars := Char.ofNat b.toNat :: chars
    return String.ofList chars.reverse

/-- Wakes/resumes an isolated EL1 service guest's persistent vCPU under its own strict W^X
    VMID (`2..6`), allowing it to process the posted command mailbox and yield cleanly via
    `HVC_YIELD` (preserving heap + Lean `IO.Ref` state across commands) or exit via `HVC_EXIT`.
    In Live SMP mode, dispatches onto the vCPU's pinned secondary core (`Core 1/2/3`) via SGI 0
    without clobbering `liveSmpTrapHook`. Always leaves Core 0 on VMID 0. -/
def stepServiceVcpu (k : ServiceKind) : BaseIO (Bool × UInt64 × String) := do
  let st ← mgrStateRef.get
  let svc := getSvcSlot st k
  if !svc.staged then
    return (false, 0xFFFFFFFFFFFFFFFF, s!"{k.name} not staged")
  if ← Stage2.hasAnyRwxPte svc.vmid then
    return (false, 0xFFFFFFFFFFFFFFFE, s!"{k.name} W^X violation")

  -- Notify scheduler if SMP batch is active; only create fresh vCPU on first entry or after HVC_EXIT
  let _ ← ServiceHvcs.onIpcNotifyHvc 0 svc.vmid 0 1 0
  if !svc.started then
    let rearmed ← Scheduler.createVcpu svc.vmid {
      vmid := svc.vmid
      entry := svc.basePa
      spEl1 := svc.basePa + 0x001F0000
      a0 := if st.isQemuVirt then 1 else 0
      a1 := st.sharedBase
      a2 := svc.basePa
      a3 := svc.basePa + svc.spanBytes
      enableNeon := svc.enableNeon
      unmaskIrq := false
    }
    if !rearmed then
      return (false, 0xFFFFFFFFFFFFFFFD, s!"{k.name} vCPU create failed")

  if ← Scheduler.isLiveSmpActive then
    Console.clearEl1Capture st.scratchBase
    let _ ← Scheduler.kickServiceVcpu svc.vmid
    let t0 ← Hal.timeMs
    let mut done := false
    let mut lastSt := Scheduler.stateReady
    let mut exitRc : UInt64 := 0
    for _ in [:500] do
      Hal.delayMs 1
      let vs ← Scheduler.getVcpuStats svc.vmid
      lastSt := vs.state
      exitRc := vs.exitCode
      if lastSt == Scheduler.stateBlocked || lastSt == Scheduler.stateExited then
        done := true
        break
      if (← Hal.timeMs) >= t0 + 500 then break
      if lastSt == Scheduler.stateReady then
        let _ ← Scheduler.kickServiceVcpu svc.vmid
    let cap ← Console.readEl1Capture st.scratchBase
    let out := match String.fromUTF8? cap with
      | some s => trimCtrl s
      | none   => ""
    let ok := done && (lastSt == Scheduler.stateBlocked || (lastSt == Scheduler.stateExited && exitRc == 0))
    let rc : UInt64 := if !done then 0xFFFFFFFFFFFFFFFC else if lastSt == Scheduler.stateExited then exitRc else 0
    let keepStarted := done && lastSt == Scheduler.stateBlocked
    let svc' := { svc with started := keepStarted, runs := svc.runs + 1, lastRc := rc }
    mgrStateRef.set (setSvcSlot (← mgrStateRef.get) k svc')
    return (ok, rc, out)

  let exitedRef ← IO.mkRef false
  let yieldedRef ← IO.mkRef false
  Stage2.setSchedTrapHook (some fun tfPa op a0 => do
    if op == Stage2.hvcYield then
      Hal.wr64 tfPa 1
      Scheduler.saveVcpuFromTf svc.vmid tfPa
      yieldedRef.set true
      Hal.returnVcpu 0
      return true
    else if op == Stage2.hvcExit then
      Scheduler.saveVcpuFromTf svc.vmid tfPa
      exitedRef.set true
      Hal.returnVcpu a0
      return true
    else
      return false)

  Console.clearEl1Capture st.scratchBase
  Stage2.installStage2Vmid svc.vmid
  let rc ← Hal.callVcpu svc.vmid
  Stage2.setSchedTrapHook none
  Stage2.installStage2Vmid 0

  let cap ← Console.readEl1Capture st.scratchBase
  let out := match String.fromUTF8? cap with
    | some s => trimCtrl s
    | none   => ""
  let didExit ← exitedRef.get
  let didYield ← yieldedRef.get
  let keepStarted := didYield && !didExit && rc == 0
  let svc' := { svc with started := keepStarted, runs := svc.runs + 1, lastRc := rc }
  mgrStateRef.set (setSvcSlot (← mgrStateRef.get) k svc')
  return (rc == 0, rc, out)

private def writeMailboxHeader (pa : UInt64) (magic cmd seq arg0 arg1 : UInt32) : BaseIO Unit := do
  Hal.memzero pa 1536
  Hal.wr32LeMem (pa + 0) magic
  Hal.wr32LeMem (pa + 4) cmd
  Hal.wr32LeMem (pa + 8) seq
  Hal.wr32LeMem (pa + 12) arg0
  Hal.wr32LeMem (pa + 16) arg1

private def writeMailboxBytes (pa off maxLen : UInt64) (ba : @& ByteArray) : BaseIO UInt32 := do
  let n := if ba.size.toUInt64 > maxLen then maxLen.toUInt32 else ba.size.toUInt32
  if n > 0 then Hal.writeBytes (pa + off) ba 0 n
  return n

/-- Reads the structured `"MRSP"` response written by a service guest at `mboxPa + 0x200`. -/
def readMailboxResp (mboxPa : UInt64) (expectedSeq : UInt32) : BaseIO (Bool × UInt32 × UInt32 × UInt32 × String) := do
  let rp := mboxPa + mrspOff
  Hal.dcacheCivac rp 1024
  let mag ← Hal.rd32LeMem (rp + 0)
  let seq ← Hal.rd32LeMem (rp + 4)
  let status ← Hal.rd32LeMem (rp + 8)
  let val0 ← Hal.rd32LeMem (rp + 16)
  let val1 ← Hal.rd32LeMem (rp + 20)
  let mlen0 ← Hal.rd32LeMem (rp + 24)
  if mag != mrspMagic || (expectedSeq != 0 && seq != expectedSeq) then
    return (false, 0xFFFFFFFF, 0, 0, "")
  let mlen := if mlen0 > 512 then (512 : Nat) else mlen0.toNat
  let mut msg := ""
  if mlen > 0 then
    let mut ba := ByteArray.emptyWithCapacity mlen
    for i in [:mlen] do
      ba := ba.push (← Hal.rd8 (rp + 32 + i.toUInt64))
    msg := match String.fromUTF8? ba with
      | some s => trimCtrl s
      | none => ""
  return (status == 0, status, val0, val1, msg)

/-- Live-SMP-safe command mailbox execution: when Live SMP is active, kicks `k` on its pinned
    secondary core (`Core 1/2/3`) and polls `readMailboxResp mboxPa seq` with `Hal.delayMs 1`
    (never calling `Stage2.setSchedTrapHook` or clobbering `liveSmpTrapHook`). Falls back to
    synchronous `stepServiceVcpu` when Live SMP is inactive. -/
def runServiceMboxCmd (k : ServiceKind) (mboxPa : UInt64) (seq : UInt32) (timeoutMs : UInt64 := 500)
    : BaseIO (Bool × UInt64 × String) := do
  if !(← Scheduler.isLiveSmpActive) then
    return ← stepServiceVcpu k
  let st ← mgrStateRef.get
  let svc := getSvcSlot st k
  if !svc.staged then
    return (false, 0xFFFFFFFFFFFFFFFF, s!"{k.name} not staged")
  if ← Stage2.hasAnyRwxPte svc.vmid then
    return (false, 0xFFFFFFFFFFFFFFFE, s!"{k.name} W^X violation")
  if !svc.started then
    let rearmed ← Scheduler.createVcpu svc.vmid {
      vmid := svc.vmid
      entry := svc.basePa
      spEl1 := svc.basePa + 0x001F0000
      a0 := if st.isQemuVirt then 1 else 0
      a1 := st.sharedBase
      a2 := svc.basePa
      a3 := svc.basePa + svc.spanBytes
      enableNeon := svc.enableNeon
      unmaskIrq := false
    }
    if !rearmed then
      return (false, 0xFFFFFFFFFFFFFFFD, s!"{k.name} vCPU create failed")
  Console.clearEl1Capture st.scratchBase
  let _ ← Scheduler.kickServiceVcpu svc.vmid
  let t0 ← Hal.timeMs
  let mut gotResp := false
  let mut lastSt := Scheduler.stateReady
  let mut exitRc : UInt64 := 0
  let maxIters := if timeoutMs == 0 then 1 else timeoutMs.toNat
  for _ in [:maxIters] do
    Hal.delayMs 1
    let (rOk, rStatus, _, _, _) ← readMailboxResp mboxPa seq
    let vs ← Scheduler.getVcpuStats svc.vmid
    lastSt := vs.state
    exitRc := vs.exitCode
    if rOk || rStatus != 0xFFFFFFFF then
      gotResp := true
      if lastSt == Scheduler.stateBlocked || lastSt == Scheduler.stateExited then break
    if lastSt == Scheduler.stateExited then break
    if (← Hal.timeMs) >= t0 + timeoutMs then break
    if lastSt == Scheduler.stateReady || (!gotResp && lastSt == Scheduler.stateBlocked) then
      let _ ← Scheduler.kickServiceVcpu svc.vmid
  let cap ← Console.readEl1Capture st.scratchBase
  let out := match String.fromUTF8? cap with
    | some s => trimCtrl s
    | none   => ""
  let ok := gotResp && (lastSt != Scheduler.stateExited || exitRc == 0)
  let rc : UInt64 := if !gotResp then 0xFFFFFFFFFFFFFFFC else if lastSt == Scheduler.stateExited then exitRc else 0
  let keepStarted := lastSt != Scheduler.stateExited
  let svc' := { svc with started := keepStarted, runs := svc.runs + 1, lastRc := rc }
  mgrStateRef.set (setSvcSlot (← mgrStateRef.get) k svc')
  return (ok, rc, out)

private def sealInVault (appId ns key : String) (val : @& ByteArray) : BaseIO Bool := do
  syncVaultBackendToHvcs
  if val.size == 0 then return true
  match ← CapBroker.getStoreAndDrbg with
  | none => return false
  | some (sr, _) =>
    match ← VaultStore.putKeychain sr appId ns key val with
    | .ok _ => return true
    | .error _ => return false

/-! ## Hardware Command Dispatchers (Zero Evicted Protocol Code in EL2) -/

/-- Routes `handleWifiJoin` (`GJ`): seals PSK seed in EL2 `VaultStore` (zero plaintext PSK in EL1),
    arms `s2mpu_s0_hsi2` (`enable = 1`), writes `WCMD`, and steps `WifiDriverGuest` (VMID 4) + `NetTls` (VMID 2). -/
def dispatchWifiJoin (devKey : UInt64) (ssid psk : @& ByteArray) : BaseIO String := do
  let st ← mgrStateRef.get
  if !st.isQemuVirt then
    let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
      (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
  let s2p ← WifiS2mpu.probeHsi2S2mpu st.isQemuVirt
  let sealed ← sealInVault "silo.wifi" "wifi" "wifi_slot_0" psk
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + wcmdShmOff
  writeMailboxHeader mbox wcmdMagic 1 seq devKey.toUInt32 (if sealed then 1 else 0)
  let slen ← writeMailboxBytes mbox 32 32 ssid
  Hal.wr32LeMem (mbox + 20) slen
  Hal.wr32LeMem (mbox + 24) st.vendorALba.toUInt32
  Hal.dcacheCivac mbox 1536
  let (wOk, wRc, wOut) ← runServiceMboxCmd .wifi mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  let nmbox := st.sharedBase + ncmdShmOff
  let nseq ← nextCmdSeq
  writeMailboxHeader nmbox ncmdMagic 3 nseq 0 0
  Hal.dcacheCivac nmbox 1536
  let (nOk, nRc, _) ← runServiceMboxCmd .netTls nmbox nseq
  let (_, _, _, _, nMsg) ← readMailboxResp nmbox nseq
  let detail := if rMsg != "" then rMsg else wOut
  return "WIFI_GUEST[vmid=4] join seq=" ++ Nat.repr seq.toNat ++
    " sealed=" ++ (if sealed then "1" else "0") ++
    " s2hsi2=" ++ Console.hex64Str s2p ++
    " wifi_rc=" ++ Nat.repr wRc.toNat ++ (if wOk && rOk then "(OK)" else "(ERR)") ++
    " net_rc=" ++ Nat.repr nRc.toNat ++ (if nOk then "(OK)" else "(ERR)") ++
    (if detail == "" then "" else " | " ++ detail) ++
    (if nMsg == "" then "" else " | net:" ++ nMsg) ++ "\n"

/-- Routes `'W'` (boot) or `'S'` (escan/status) into `WifiDriverGuest` (VMID 4). -/
def dispatchWifiCmd (cmdCode : UInt32) (tag : String) : BaseIO String := do
  let st ← mgrStateRef.get
  if !st.isQemuVirt then
    let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
      (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
  let s2p ← WifiS2mpu.probeHsi2S2mpu st.isQemuVirt
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + wcmdShmOff
  writeMailboxHeader mbox wcmdMagic cmdCode seq st.vendorALba.toUInt32 (if st.isQemuVirt then 1 else 0)
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .wifi mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  let detail := if rMsg != "" then rMsg else out
  return "WIFI_GUEST[vmid=4] " ++ tag ++ " seq=" ++ Nat.repr seq.toNat ++
    " s2hsi2=" ++ Console.hex64Str s2p ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

/-- Routes `handleBeeperCfg` (`GB`) into EL2 `VaultStore` + `CapBroker` origin policy + `NetTls` (VMID 2). -/
def dispatchBeeperCfg (hostIp : UInt32) (port : UInt16) (tok : @& ByteArray) : BaseIO String := do
  let st ← mgrStateRef.get
  let sealed ← sealInVault "beeper" "origin:beeper.local" "bearer" tok
  CapBroker.setAppOriginPolicy "beeper" {
    scheme := "http", host := "beeper.local", port := port, overrideIp := hostIp
  } false
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + ncmdShmOff
  writeMailboxHeader mbox ncmdMagic 1 seq hostIp port.toUInt32
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .netTls mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  let detail := if rMsg != "" then rMsg else out
  return "NET_GUEST[vmid=2] beeper_cfg seq=" ++ Nat.repr seq.toNat ++
    " sealed=" ++ (if sealed then "1" else "0") ++
    " port=" ++ Nat.repr port.toNat ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

/-- Routes `handleBeeperPubCfg` (`GP`) into EL2 `VaultStore` + `CapBroker` SPKI pin policy + `NetTls` (VMID 2). -/
def dispatchBeeperPubCfg (wanIp : UInt32) (port : UInt16)
    (pubHost pin tok : @& ByteArray) : BaseIO String := do
  let st ← mgrStateRef.get
  let hostStr := String.fromUTF8? pubHost |>.getD "beeper.public"
  let sealed ← sealInVault "beeper" ("origin:" ++ hostStr) "bearer" tok
  CapBroker.setAppOriginPolicy "beeper" {
    scheme := "https", host := hostStr, port := port, spkiPinSha256 := pin, overrideIp := wanIp
  } false
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + ncmdShmOff
  writeMailboxHeader mbox ncmdMagic 2 seq wanIp port.toUInt32
  let hlen ← writeMailboxBytes mbox 32 128 pubHost
  Hal.wr32LeMem (mbox + 20) hlen
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .netTls mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  let detail := if rMsg != "" then rMsg else out
  return "NET_GUEST[vmid=2] beeper_pub seq=" ++ Nat.repr seq.toNat ++
    " host=" ++ hostStr ++ " sealed=" ++ (if sealed then "1" else "0") ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

/-- Routes `'D'`/`'B'`/`'b'` into `NetTls` (VMID 2) via `NCMD`. -/
def dispatchNetCmd (cmdCode : UInt32) (tag : String) : BaseIO String := do
  let st ← mgrStateRef.get
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + ncmdShmOff
  writeMailboxHeader mbox ncmdMagic cmdCode seq 0 0
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .netTls mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  Hal.dcacheCivac (st.sharedBase + 0x00112000) 64
  let nstsMag ← Hal.rd32 (st.sharedBase + 0x00112000)
  let unread ← if nstsMag == 0x4E535453 then Hal.rd32 (st.sharedBase + 0x00112030) else pure 0
  let detail := if rMsg != "" then rMsg else out
  return "NET_GUEST[vmid=2] " ++ tag ++ " seq=" ++ Nat.repr seq.toNat ++
    " unread=" ++ Nat.repr unread.toNat ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

/-- Routes `handleSipCfg` (`GS`) into `VoiceGuest` (VMID 3) via `VCMD`. -/
def dispatchSipCfg (gwIp : UInt32) (gwPort : UInt16) : BaseIO String := do
  let st ← mgrStateRef.get
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + vcmdShmOff
  writeMailboxHeader mbox vcmdMagic 1 seq gwIp gwPort.toUInt32
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .voice mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  let detail := if rMsg != "" then rMsg else out
  return "VOICE_GUEST[vmid=3] sip_cfg seq=" ++ Nat.repr seq.toNat ++
    " port=" ++ Nat.repr gwPort.toNat ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

/-- Routes `handleSipWanCfg` (`GV`) into EL2 `VaultStore` (sealing password!) + `VoiceGuest` (VMID 3) via `VCMD`. -/
def dispatchSipWanCfg (cfg : Usb.SipWanCfg) : BaseIO String := do
  let st ← mgrStateRef.get
  let hostStr := String.fromUTF8? cfg.host |>.getD "sip.wan"
  let sealed ← sealInVault "dev.silo.voiceguest" ("origin:" ++ hostStr) "sip_pass" cfg.pass
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + vcmdShmOff
  writeMailboxHeader mbox vcmdMagic 2 seq cfg.gwIp ((cfg.mode.toUInt32 <<< 16) ||| cfg.gwPort.toUInt32)
  let hlen ← writeMailboxBytes mbox 32 96 cfg.host
  let dlen ← writeMailboxBytes mbox 128 96 cfg.dom
  let ulen ← writeMailboxBytes mbox 224 64 cfg.user
  Hal.wr32LeMem (mbox + 20) hlen
  Hal.wr32LeMem (mbox + 24) dlen
  Hal.wr32LeMem (mbox + 28) ulen
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .voice mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  let detail := if rMsg != "" then rMsg else out
  return "VOICE_GUEST[vmid=3] sip_wan seq=" ++ Nat.repr seq.toNat ++
    " host=" ++ hostStr ++ " sealed=" ++ (if sealed then "1" else "0") ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

/-- Routes `'r'`/`'R'`/`'k'` into `VoiceGuest` (VMID 3) via `VCMD`. -/
def dispatchVoiceCmd (cmdCode : UInt32) (tag : String) : BaseIO String := do
  let st ← mgrStateRef.get
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + vcmdShmOff
  writeMailboxHeader mbox vcmdMagic cmdCode seq 0 0
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .voice mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  Hal.dcacheCivac (st.sharedBase + 0x00113000) 64
  let vstsMag ← Hal.rd32 (st.sharedBase + 0x00113000)
  let regSt ← if vstsMag == 0x56535453 then Hal.rd32 (st.sharedBase + 0x00113004) else pure 0
  let detail := if rMsg != "" then rMsg else out
  return "VOICE_GUEST[vmid=3] " ++ tag ++ " seq=" ++ Nat.repr seq.toNat ++
    " reg=" ++ Nat.repr regSt.toNat ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

/-- Routes `'c'` into `ModemDriverGuest` (VMID 5) via `MCMD`. -/
def dispatchModemCmd (cmdCode : UInt32) (tag : String) : BaseIO String := do
  let st ← mgrStateRef.get
  let armed ← ModemPcie.isModemArmedForDoorbell st.isQemuVirt
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + mcmdShmOff
  writeMailboxHeader mbox mcmdMagic cmdCode seq (if armed then 1 else 0) st.modemALba.toUInt32
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .modem mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  let detail := if rMsg != "" then rMsg else out
  return "MODEM_GUEST[vmid=5] " ++ tag ++ " seq=" ++ Nat.repr seq.toNat ++
    " hsi1_armed=" ++ (if armed then "1" else "0") ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

/-- Routes `'C'` and `handleCamCap` into `MediaGuest` (VMID 6, `enableNeon := true`) via `CCMD`. -/
def dispatchMediaCmd (subcmd : UInt8) (tag : String) : BaseIO String := do
  let st ← mgrStateRef.get
  if !st.isQemuVirt then
    -- SError-guarded check of ISPFE power domain; arm S2MPU_ISPFE cage when powered on
    if (← Hal.probeRd32 CameraCsis.pmuIspfeStatus) != 0xDEADFA17 then
      let pwr ← Hal.rd32 CameraCsis.pmuIspfeStatus
      if (pwr &&& 1) != 0 then
        let _ ← CameraCsis.camCsisS2mpuCage camDmaBase camDmaSize 0x84E00000 1
  let wasDual ← Oled.isDualScanoutEnabled
  let mut tempDual := false
  if !wasDual && st.fbFrontPa != 0 && st.fbBackPa != 0 then
    tempDual ← Oled.initDualScanout vmidMedia st.fbFrontPa st.fbBackPa st.fbWidth st.fbHeight st.fbStride st.sharedBase Stage2.flipScanoutPerms
  let seq ← nextCmdSeq
  let mbox := st.sharedBase + ccmdShmOff
  writeMailboxHeader mbox ccmdMagic subcmd.toUInt32 seq (if st.isQemuVirt then 1 else 0) 0
  Hal.dcacheCivac mbox 1536
  let (ok, rc, out) ← runServiceMboxCmd .media mbox seq
  let (rOk, _, _, _, rMsg) ← readMailboxResp mbox seq
  if tempDual then
    Oled.disableDualScanout
    Hal.wr64 (st.sharedBase + 704) 0
    Hal.dcacheCivac (st.sharedBase + 704) 64
  let camSeq ← CameraRing.getFrameSeq
  let detail := if rMsg != "" then rMsg else out
  return "MEDIA_GUEST[vmid=6,neon=1] " ++ tag ++ " sub=" ++ Nat.repr subcmd.toNat ++
    " seq=" ++ Nat.repr seq.toNat ++ " cam_seq=" ++ Nat.repr camSeq.toNat ++
    " rc=" ++ Nat.repr rc.toNat ++ (if ok && rOk then " OK" else " ERR") ++
    (if detail == "" then "" else " | " ++ detail) ++ "\n"

private def ringHasPending (ringPa : UInt64) : BaseIO Bool := do
  Hal.dcacheCivac ringPa 192
  let h ← Hal.rd32 ringPa
  Hal.dmb
  let t ← Hal.rd32 (ringPa + 64)
  return h != t

private def ensureServiceVcpuPrepared (k : ServiceKind) : BaseIO Bool := do
  let st ← mgrStateRef.get
  let svc := getSvcSlot st k
  if !svc.staged then return false
  if ← Stage2.hasAnyRwxPte svc.vmid then return false
  if svc.started then return true
  -- Pre-stamp command mailbox magic (seq=0) so each service guest enters its persistent
  -- HVC_YIELD command loop instead of running one-shot loopback self-tests on hardware SMP!
  match k with
  | .netTls =>
    writeMailboxHeader (st.sharedBase + ncmdShmOff) ncmdMagic 0 0 0 0
    Hal.dcacheCivac (st.sharedBase + ncmdShmOff) 1536
  | .voice =>
    writeMailboxHeader (st.sharedBase + vcmdShmOff) vcmdMagic 6 0 0 0
    Hal.dcacheCivac (st.sharedBase + vcmdShmOff) 1536
  | .wifi =>
    writeMailboxHeader (st.sharedBase + wcmdShmOff) wcmdMagic 4 0 st.vendorALba.toUInt32 0
    Hal.dcacheCivac (st.sharedBase + wcmdShmOff) 1536
  | .modem =>
    writeMailboxHeader (st.sharedBase + mcmdShmOff) mcmdMagic 2 0 0 st.modemALba.toUInt32
    Hal.dcacheCivac (st.sharedBase + mcmdShmOff) 1536
  | .media =>
    writeMailboxHeader (st.sharedBase + ccmdShmOff) ccmdMagic 0 0 (if st.isQemuVirt then 1 else 0) 0
    Hal.dcacheCivac (st.sharedBase + ccmdShmOff) 1536
  let ok ← Scheduler.createVcpu svc.vmid {
    vmid := svc.vmid
    entry := svc.basePa
    spEl1 := svc.basePa + 0x001F0000
    a0 := if st.isQemuVirt then 1 else 0
    a1 := st.sharedBase
    a2 := svc.basePa
    a3 := svc.basePa + svc.spanBytes
    enableNeon := svc.enableNeon
    unmaskIrq := false
  }
  if !ok then return false
  let svc' := { svc with started := true }
  mgrStateRef.set (setSvcSlot (← mgrStateRef.get) k svc')
  return true

/-- Pumps pending `NPRQ` -> `NPRS` HTTP proxy requests through `NetTls` (VMID 2),
    bridging live `WifiBoot`/`WifiKexec` L2 Ethernet frames when `NetTls` cutover (`bit0`) is active.
    In Live SMP mode, kicks `VMID 2` on Core 1 and yields `el2_hyp_lock` briefly while polling `NPRS`. -/
def pumpHttpProxy : BaseIO Unit := do
  if ← httpProxyBusyRef.get then return ()
  if !(← isServiceHwEnabled .netTls) then return ()
  httpProxyBusyRef.set true
  syncVaultBackendToHvcs
  pumpWifiL2BridgeOnce
  if ← Scheduler.isLiveSmpActive then
    let st ← mgrStateRef.get
    let _ ← Scheduler.kickServiceVcpu vmidNetTls
    for _ in [:200] do
      Hal.delayMs 2
      pumpWifiL2BridgeOnce
      if ← ringHasPending (st.sharedBase + 0x000E0000) then break
      let _ ← Scheduler.kickServiceVcpu vmidNetTls
  else
    let _ ← dispatchNetCmd 0 "http_proxy"
    pumpWifiL2BridgeOnce
  httpProxyBusyRef.set false

/-- Pumps all 5 isolated service guests (`NetTls`, `Voice`, `Wifi`, `Modem`, `Media`) SPSC rings
    and pending IPC targets over active Wi-Fi OR LTE `rmnet0` frames. In Live SMP mode, Core 0
    only bridges L2 frames and kicks the owning secondary core (`Core 1/2/3`) via `SGI 0`. -/
def pumpAllServicesSpscOnce : BaseIO Unit := do
  let st ← mgrStateRef.get
  if !st.initialized || st.sharedBase == 0 then return ()
  let netOn   ← isServiceHwEnabled .netTls
  let voiceOn ← isServiceHwEnabled .voice
  let wifiOn  ← isServiceHwEnabled .wifi
  let modemOn ← isServiceHwEnabled .modem
  let mediaOn ← isServiceHwEnabled .media
  if !netOn && !voiceOn && !wifiOn && !modemOn && !mediaOn then return ()
  pumpNetL2BridgeOnce
  let ipcMask ← ServiceHvcs.takePendingIpcMask
  let nprqPend ← ringHasPending (st.sharedBase + 0x000D0000)
  let nsktPend ← ringHasPending (st.sharedBase + 0x000F0000)
  let l2RxPend ← ringHasPending (st.sharedBase + 0x00008000)
  let netWake   := nprqPend || nsktPend || l2RxPend || ((ipcMask &&& (((1 : UInt64) <<< 1) ||| ((1 : UInt64) <<< 2))) != 0)
  let nskrPend  ← ringHasPending (st.sharedBase + 0x00100000)
  let voiceWake := nskrPend || ((ipcMask &&& (((1 : UInt64) <<< 2) ||| ((1 : UInt64) <<< 3))) != 0)
  let wifiWake  := (ipcMask &&& (((1 : UInt64) <<< 3) ||| ((1 : UInt64) <<< 4))) != 0
  let modemWake := (ipcMask &&& (((1 : UInt64) <<< 4) ||| ((1 : UInt64) <<< 5))) != 0
  let mediaWake := (ipcMask &&& (((1 : UInt64) <<< 5) ||| ((1 : UInt64) <<< 6))) != 0
  if ← Scheduler.isLiveSmpActive then
    if netOn && netWake then
      if ← ensureServiceVcpuPrepared .netTls then let _ ← Scheduler.kickServiceVcpu vmidNetTls
    if voiceOn && voiceWake then
      if ← ensureServiceVcpuPrepared .voice then let _ ← Scheduler.kickServiceVcpu vmidVoice
    if wifiOn && wifiWake then
      if ← ensureServiceVcpuPrepared .wifi then let _ ← Scheduler.kickServiceVcpu vmidWifi
    if modemOn && modemWake then
      if ← ensureServiceVcpuPrepared .modem then let _ ← Scheduler.kickServiceVcpu vmidModem
    if mediaOn && mediaWake then
      if ← ensureServiceVcpuPrepared .media then let _ ← Scheduler.kickServiceVcpu vmidMedia
    return ()
  if netOn && (st.netTls.started || netWake) then
    if st.netTls.started then
      let _ ← stepServiceVcpu .netTls
    else
      let _ ← dispatchNetCmd 0 "spsc_wake"
    pumpNetL2BridgeOnce
  if voiceOn && (st.voice.started || voiceWake) then
    if st.voice.started then
      let _ ← stepServiceVcpu .voice
    else
      let _ ← dispatchVoiceCmd 6 "spsc_wake"
    if netOn && (← ringHasPending (st.sharedBase + 0x000F0000)) then
      let _ ← stepServiceVcpu .netTls
      pumpNetL2BridgeOnce

def pumpNetVoiceSpscOnce : BaseIO Unit := pumpAllServicesSpscOnce

/-- Cooperatively ticks already-started / cutover-enabled service VMs from the EL2 interactive loop. -/
def tickStartedServices : BaseIO Unit := do
  let st ← mgrStateRef.get
  if !st.initialized then return ()
  pumpAllServicesSpscOnce

/-- Updates `hwServiceMask` (`bit0=NetTls, bit1=Voice, bit2=Wifi, bit3=Media, bit4=Modem`),
    syncs `ServiceHvcs` and `CapBroker`'s `NPRQ`/`NPRS` HTTP proxy hook for instant fallback,
    kicks newly enabled services on their pinned secondary cores in Live SMP mode (`Core 1`:
    `NetTls`/`Voice`, `Core 2`: `Wifi`/`Modem`, `Core 3`: `Media`), and returns the summary line. -/
def setHwServiceMask (mask : UInt8) : BaseIO String := do
  let m := mask &&& maskAllHw
  mgrStateRef.modify fun st => { st with hwServiceMask := m }
  ServiceHvcs.setHwCutoverMask m
  let st ← mgrStateRef.get
  if st.isQemuVirt || ((m &&& maskBitNetTls) != 0) then
    CapBroker.setHttpProxyPumpHook (some pumpHttpProxy)
    -- Keep real-HW CapBroker HTTPS on verified EL2 TLS 1.3 + SPKI + 256 KiB buffer until NetGuest implements full WAN sockets
    CapBroker.setUseSvcHttpProxy (st.isQemuVirt && ((m &&& maskBitNetTls) != 0))
  else
    CapBroker.setHttpProxyPumpHook none
    CapBroker.setUseSvcHttpProxy false
  if ← Scheduler.isLiveSmpActive then
    for k in cutoverOrder do
      if (m &&& k.maskBit) != 0 then
        if ← ensureServiceVcpuPrepared k then
          let _ ← Scheduler.kickServiceVcpu k.vmid
      else
        if (← Scheduler.getVcpuStats k.vmid).state == Scheduler.stateReady then
          Scheduler.parkVcpu k.vmid
  formatHwServiceMask

/-- Brings all 3 secondary Little cores (`CPU 1..3`) online and activates ALL 5 isolated service
    guests (`SM 0x1F`) across their pinned cores (`Core 1: NetTls+Voice`, `Core 2: Wifi+Modem`,
    `Core 3: Media`, with `arg0=0` on live HW and `seq=0` pre-stamped mailboxes so every guest
    enters its persistent `HVC_YIELD` command loop cleanly). Automatically fails closed back to
    Core 0 (`SM 0x00`) if secondary bring-up fails. -/
def startLiveSmpServices (isQemuVirt : Bool) : BaseIO String := do
  let st ← mgrStateRef.get
  if !st.initialized then
    return "SMP START: ERR mgr_not_init\n"
  for k in cutoverOrder do
    if !(← ensureServiceVcpuPrepared k) then
      return "SMP START: ERR vcpu_prep(" ++ k.name ++ ")\n"
  let secOk ← Scheduler.startLiveCore1 isQemuVirt 5
  if !secOk then
    let _ ← setHwServiceMask 0x00
    smpWantedForWakeRef.set false
    return "SMP START: FALLBACK(SM=0x00) " ++ (← Scheduler.smpStatusString)
  let _ ← setHwServiceMask maskAllHw
  smpWantedForWakeRef.set true
  return "SMP START: OK(SM=0x1F) " ++ (← Scheduler.smpStatusString)

/-- Cleanly powers all online secondary cores (`CPU 1..3`) down via `PSCI_CPU_OFF` (`0x84000002`)
    for 0 mW screen-sleep standby. -/
def stopLiveSmpForSleep (rememberForWake : Bool := true) : BaseIO Unit := do
  if ← Scheduler.isLiveSmpActive then
    if rememberForWake then smpWantedForWakeRef.set true
    else smpWantedForWakeRef.set false
    let _ ← Scheduler.stopLiveSecondaryCores

/-- Restores secondary cores (`CPU 1..3`) via `PSCI_CPU_ON` after screen wake if SMP was active prior to sleep. -/
def resumeLiveSmpAfterWake (isQemuVirt : Bool) : BaseIO Unit := do
  if ← smpWantedForWakeRef.get then
    if !(← Scheduler.isLiveSmpActive) then
      let secOk ← Scheduler.startLiveCore1 isQemuVirt 5
      if !secOk then
        let _ ← setHwServiceMask 0x00
        smpWantedForWakeRef.set false

/-- Fail-closed SMP watchdog: if ANY active secondary core (`CPU 1..3`) faults or goes
    unexpectedly offline, immediately stops all secondary cores and falls back to single-core
    Core 0 (`SM 0x00`). Returns `true` if fallback triggered. -/
def checkSmpHealthOrFallback : BaseIO Bool := do
  if !(← Scheduler.isLiveSmpActive) then return false
  if (← Scheduler.hasCore1Faulted) || !(← Scheduler.allExpectedCoresOnline) then
    let _ ← Scheduler.stopLiveSecondaryCores
    let _ ← setHwServiceMask 0x00
    smpWantedForWakeRef.set false
    return true
  return false

/-- Live audit summary for `'T'` / `'T6'` diagnostic probe: reports `hwServiceMask`, all 5
    service guest VMIDs, manifest `appId`, `enableNeon`, runs/exit codes, and `hasAnyRwxPte == false`. -/
def auditSummary : BaseIO String := do
  let st ← mgrStateRef.get
  let maskLine ← formatHwServiceMask
  let mut lines := ""
  let mut stagedCnt : Nat := 0
  let mut rwxCnt : Nat := 0
  for k in allServices do
    let s := getSvcSlot st k
    let hasRwx ← if s.staged then Stage2.hasAnyRwxPte s.vmid else pure false
    if s.staged then stagedCnt := stagedCnt + 1
    if hasRwx then rwxCnt := rwxCnt + 1
    lines := lines ++
      "  VMID=" ++ Nat.repr s.vmid.toNat ++
      " " ++ k.name ++
      " hw=" ++ (if (st.hwServiceMask &&& k.maskBit) != 0 then "1" else "0") ++
      " staged=" ++ (if s.staged then "1" else "0") ++
      " app=" ++ (if s.appId == "" then "-" else s.appId) ++
      " neon=" ++ (if s.enableNeon then "1" else "0") ++
      " rwx=" ++ (if hasRwx then "FAIL" else "0") ++
      " runs=" ++ Nat.repr s.runs.toNat ++
      " rc=" ++ Nat.repr s.lastRc.toNat ++ "\n"
  let hdr := "SVC_GUESTS staged=" ++ Nat.repr stagedCnt ++ "/5" ++
    " wx_audit=" ++ (if stagedCnt == 5 && rwxCnt == 0 then "PASS(0_RWX)" else "WARN") ++ "\n"
  return maskLine ++ hdr ++ lines

/-- USB console handler for `SM` (inspect mask + audit) and `SM <hex>` (update `hwServiceMask`). -/
def handleSmConsoleCmd (arg : String) : BaseIO String := do
  let trimmed := trimCtrl arg
  let hasNonWs := Id.run do
    let bs := trimmed.toUTF8
    for i in [:bs.size] do
      let b := bs.get! i
      if b != 32 && b != 9 then return true
    return false
  if !hasNonWs then
    auditSummary
  else
    match parseHexMask? trimmed with
    | some m =>
      let line ← setHwServiceMask m
      if (m &&& maskBitNetTls) != 0 || (m &&& maskBitVoice) != 0 then
        pumpWifiL2BridgeOnce
      return line
    | none =>
      return "SVC_MASK ERR usage: SM | SM <hex 00..1f> (bit0=NetTls bit1=Voice bit2=Wifi bit3=Media bit4=Modem)\n"

/-! ## QEMU `-smp 2` Self-Test (Stages & Co-Executes All 5 Embedded Guests, 0 RWX PTEs) -/

private def containsSub (hay needle : String) : Bool :=
  let hb := hay.toUTF8
  let nb := needle.toUTF8
  if nb.size == 0 then true
  else if nb.size > hb.size then false
  else Id.run do
    for i in [:hb.size - nb.size + 1] do
      let mut eq := true
      for j in [:nb.size] do
        if hb.get! (i + j) != nb.get! j then
          eq := false
          break
      if eq then return true
    return false

def selfTestServiceManager (isStallion : Bool)
    (scratchBase arenaBase sharedBase : UInt64) (fb : @& Hal.FbSurface) : BaseIO Bool := do
  -- Save existing VMID 0 & broker/service state so QEMU's subsequent App Guest boot is untouched
  let savedDual ← Oled.getDualScanoutState
  let _ ← Gicv3.initPrimary true
  CapBroker.initControlRings sharedBase
  let stagedAll ← initAndStageAll true isStallion scratchBase arenaBase sharedBase fb

  let st ← mgrStateRef.get
  -- 1. Verify strict W^X (0 RWX PTEs) across all 5 service VMIDs
  let noRwx25 :=
    !(← Stage2.hasAnyRwxPte vmidNetTls) &&
    !(← Stage2.hasAnyRwxPte vmidVoice)  &&
    !(← Stage2.hasAnyRwxPte vmidWifi)   &&
    !(← Stage2.hasAnyRwxPte vmidModem)  &&
    !(← Stage2.hasAnyRwxPte vmidMedia)

  -- 2. Verify strict selective SPSC ring isolation (cross-ring pages MUST be unmapped!)
  -- The app's requests and answers are mapped for no service guest, on any page of the two rings.
  let mut appRingsHidden := true
  for v in [vmidNetTls, vmidVoice, vmidWifi, vmidModem, vmidMedia] do
    for ring in [CapBroker.capReqRingOff, CapBroker.capRespRingOff] do
      for page in [:(CapBroker.jsonRingTotalBytes >>> 12).toNat] do
        appRingsHidden := appRingsHidden &&
          (← Stage2.lookupL3Pte v (sharedBase + ring + page.toUInt64 * 4096)).isNone
  let isoOk := appRingsHidden &&
    (← Stage2.lookupL3Pte vmidVoice  (sharedBase + 0x114000)).isNone && -- Voice cannot see Wifi VLTU
    (← Stage2.lookupL3Pte vmidVoice  (sharedBase + 0x008000)).isNone && -- Voice cannot see L2 rings
    (← Stage2.lookupL3Pte vmidWifi   (sharedBase + 0x060000)).isNone && -- Wifi cannot see Audio rings
    (← Stage2.lookupL3Pte vmidWifi   (sharedBase + 0x110000)).isNone && -- Wifi cannot see VSVC
    (← Stage2.lookupL3Pte vmidMedia  (sharedBase + 0x110000)).isNone && -- Media cannot see VSVC
    (← Stage2.lookupL3Pte vmidMedia  (sharedBase + 0x008000)).isNone && -- Media cannot see L2 rings
    (← Stage2.lookupL3Pte vmidNetTls (sharedBase + 0x114000)).isNone && -- NetTls cannot see Wifi VLTU
    (← Stage2.lookupL3Pte vmidNetTls (sharedBase + 0x060000)).isNone    -- NetTls cannot see Audio rings

  -- 3. Seed VaultStore test entries + dual-scanout FB for MediaGuest (VMID 6) & run all 5 on -smp 2
  if let some (sr, _) ← CapBroker.getStoreAndDrbg then
    let _ ← VaultStore.putKeychain sr "dev.silo.app" "origin:https://api.example.org:443" "bearer" "el2-unsealed-bearer-token".toUTF8
    let _ ← VaultStore.putKeychain sr "silo.wifi" "wifi" "wifi_slot_2" "el2-sealed-wifi-seed".toUTF8

  Oled.drawTrustedTopBar fb "SVC-MGR" true true 0
  let dualOk ← Oled.initDualScanout vmidMedia fb.fbBase qemuFbBackBase fb.width fb.height fb.stride sharedBase Stage2.flipScanoutPerms

  let smpOk ← Scheduler.runSmpBatch true 10 25000
  let v2 ← Scheduler.getVcpuStats vmidNetTls
  let v3 ← Scheduler.getVcpuStats vmidVoice
  let v4 ← Scheduler.getVcpuStats vmidWifi
  let v5 ← Scheduler.getVcpuStats vmidModem
  let v6 ← Scheduler.getVcpuStats vmidMedia
  let dualPost ← Oled.getDualScanoutState

  -- 4. Exercise LIVE persistent mailbox command dispatch across all 5 VMIDs (2+ cmds each -> HVC_YIELD resume!)
  let wBoot  ← dispatchWifiCmd 2 "boot"
  let wJoin  ← dispatchWifiJoin 0x1234 "TEST-WIFI".toUTF8 "test-psk-seed".toUTF8
  let wScan  ← dispatchWifiCmd 3 "escan"
  let nCfg   ← dispatchBeeperCfg 0xC0000201 23373 "tok-demo".toUTF8
  let nSync  ← dispatchNetCmd 4 "beeper_sync"
  let vCfg   ← dispatchSipCfg 0xC0000201 5060
  let vReg   ← dispatchVoiceCmd 3 "sip_reg"
  let vAud   ← dispatchVoiceCmd 6 "audio_status"
  let mBring ← dispatchModemCmd 1 "bringup"
  let mPoll  ← dispatchModemCmd 2 "poll"
  let cPrev  ← dispatchMediaCmd 0 "preview"
  let cCap   ← dispatchMediaCmd 1 "capture"

  let stLive ← mgrStateRef.get
  let wifiLiveOk :=
    containsSub wBoot "wifi_boot" && containsSub wBoot "blk=1" && containsSub wBoot "db=1" &&
    containsSub wJoin "wifi_join" && containsSub wJoin "pmk=1" && containsSub wJoin "cmds=2" &&
    containsSub wScan "wifi_escan" && containsSub wScan "cmds=3" && stLive.wifi.started
  let netLiveOk :=
    containsSub nCfg "beeper_cfg" && containsSub nCfg "unseal=1" &&
    containsSub nSync "beeper_sync" && containsSub nSync "sign=1" && containsSub nSync "unseal=1" &&
    stLive.netTls.started
  let voiceLiveOk :=
    containsSub vCfg "sip_cfg" && containsSub vCfg "cmds=1" &&
    containsSub vReg "sip_reg" && containsSub vReg "tx=1" && containsSub vReg "cmds=2" &&
    containsSub vAud "audio_status" && containsSub vAud "ring=1" && stLive.voice.started
  let modemLiveOk :=
    containsSub mBring "modem_bringup" && containsSub mBring "toc=1" && containsSub mBring "db=1" &&
    containsSub mPoll "modem_poll" && containsSub mPoll "cmds=2" && stLive.modem.started
  let mediaLiveOk :=
    containsSub cPrev "front=0x0858" && containsSub cPrev "rear=0x08ef" &&
    containsSub cPrev "pmic_deny=1" && containsSub cPrev "neon_flip=1" && containsSub cPrev "frames=1" &&
    containsSub cCap "neon_flip=1" && containsSub cCap "frames=2" && stLive.media.started
  let liveMboxOk := wifiLiveOk && netLiveOk && voiceLiveOk && modemLiveOk && mediaLiveOk

  -- 5. Verify incremental hwServiceMask (`SM` / `SM <hex>`) toggle & cutover order
  let smSet01 ← handleSmConsoleCmd " 01"
  let smMask01 ← getHwServiceMask
  let smSet03 ← handleSmConsoleCmd "0x03"
  let smMask03 ← getHwServiceMask
  let smSet1f ← handleSmConsoleCmd "1F"
  let smMask1f ← getHwServiceMask
  let smBad   ← handleSmConsoleCmd "zz"
  let smInsp  ← handleSmConsoleCmd ""
  let smMaskOk :=
    smMask01 == 0x01 && containsSub smSet01 "SVC_MASK=0x01" &&
    smMask03 == 0x03 && containsSub smSet03 "SVC_MASK=0x03" &&
    smMask1f == 0x1F && containsSub smSet1f "SVC_MASK=0x1f" &&
    containsSub smBad "SVC_MASK ERR" &&
    containsSub smInsp "SVC_GUESTS staged=5/5"

  -- 6. Verify SM=0x03 parks VMID 4/5/6 (zero Core 2/3 dispatch), then SM=0x1F kicks Core 1/2/3 + PSCI_CPU_OFF/ON cycle
  Scheduler.parkVcpu vmidWifi
  Scheduler.parkVcpu vmidModem
  Scheduler.parkVcpu vmidMedia
  let d1Pre ← Scheduler.getCoreDispatches 1
  let d2Pre ← Scheduler.getCoreDispatches 2
  let d3Pre ← Scheduler.getCoreDispatches 3
  let liveStartOk ← Scheduler.startLiveCore1 true 5
  let preMask ← Scheduler.onlineCpuMask
  let _ ← setHwServiceMask (maskBitNetTls ||| maskBitVoice)
  Hal.delayMs 15
  let d2Sm03 ← Scheduler.getCoreDispatches 2
  let d3Sm03 ← Scheduler.getCoreDispatches 3
  let sm03ParkOk := d2Sm03 == d2Pre && d3Sm03 == d3Pre
  let _ ← setHwServiceMask maskAllHw
  for _ in [:40] do
    Hal.delayMs 5
    let s2 ← Scheduler.getVcpuStats vmidNetTls
    let s3 ← Scheduler.getVcpuStats vmidVoice
    let s4 ← Scheduler.getVcpuStats vmidWifi
    let s5 ← Scheduler.getVcpuStats vmidModem
    let s6 ← Scheduler.getVcpuStats vmidMedia
    if s2.state == Scheduler.stateBlocked && s3.state == Scheduler.stateBlocked &&
       s4.state == Scheduler.stateBlocked && s5.state == Scheduler.stateBlocked &&
       s6.state == Scheduler.stateBlocked then
      break
  let d1Post ← Scheduler.getCoreDispatches 1
  let d2Post ← Scheduler.getCoreDispatches 2
  let d3Post ← Scheduler.getCoreDispatches 3
  -- Exercise live-SMP-safe `runServiceMboxCmd` across Core 1 (NetTls), Core 2 (Modem), Core 3 (Media)
  let nLiveSmp ← dispatchNetCmd 4 "live_smp_sync"
  let mLiveSmp ← dispatchModemCmd 2 "live_smp_poll"
  let cLiveSmp ← dispatchMediaCmd 0 "live_smp_preview"
  let liveSmpMboxOk :=
    containsSub nLiveSmp "beeper_sync" && containsSub nLiveSmp "OK" &&
    containsSub mLiveSmp "modem_poll" && containsSub mLiveSmp "OK" &&
    containsSub cLiveSmp "neon_flip=1" && containsSub cLiveSmp "OK"
  let smpEs ← Scheduler.smpStatusString
  let affOk :=
    sm03ParkOk && liveSmpMboxOk && (
      if preMask == 0x0F then d1Post > d1Pre && d2Post > d2Pre && d3Post > d3Pre
      else d1Post > d1Pre
    )
  let offOk1 ← Scheduler.stopLiveSecondaryCores
  let allOff1 := (← Hal.cpuOnline 1) == 0 && (← Hal.cpuOnline 2) == 0 && (← Hal.cpuOnline 3) == 0
  let wakeOk ← Scheduler.startLiveCore1 true 5
  let wakeMask ← Scheduler.onlineCpuMask
  let offOk2 ← Scheduler.stopLiveSecondaryCores
  let allOff2 := (← Hal.cpuOnline 1) == 0 && (← Hal.cpuOnline 2) == 0 && (← Hal.cpuOnline 3) == 0
  let liveCycleOk := liveStartOk && affOk && offOk1 && allOff1 && wakeOk && (wakeMask == preMask) && offOk2 && allOff2

  let noRwxPost :=
    !(← Stage2.hasAnyRwxPte vmidNetTls) &&
    !(← Stage2.hasAnyRwxPte vmidVoice)  &&
    !(← Stage2.hasAnyRwxPte vmidWifi)   &&
    !(← Stage2.hasAnyRwxPte vmidModem)  &&
    !(← Stage2.hasAnyRwxPte vmidMedia)

  let ok := stagedAll && noRwx25 && isoOk && dualOk && smpOk &&
            v2.exitCode == 0 && v3.exitCode == 0 && v4.exitCode == 0 &&
            v5.exitCode == 0 && v6.exitCode == 0 &&
            dualPost.flipCount >= 1 && liveMboxOk && smMaskOk && liveCycleOk && noRwxPost

  -- Restore VMID 0 cleanly so subsequent App Guest (`pixel_el1_fb`/`cap_test_el1`) runs unaffected
  let _ ← setHwServiceMask 0x00
  if !savedDual.enabled then Oled.disableDualScanout
  Scheduler.resetAllVcpus
  Stage2.installStage2Vmid 0
  Stage2.resetSharedAndSentinel sharedBase (arenaBase + Stage2.arenaGuestOff)
  CapBroker.initControlRings sharedBase
  let _ := st

  Console.puts scratchBase "QEMU ServiceMgr : "
  if ok then
    Console.println scratchBase "PASS (5-guests W^X/0-RWX + SPSC + SMP)"
    Console.println scratchBase "QEMU LiveMbox   : PASS (WCMD/NCMD/VCMD/MCMD/CCMD + HVC_YIELD resume + 0-RWX)"
    Console.puts scratchBase "QEMU LiveSMP    : PASS "; Console.puts scratchBase smpEs
  else do
    Console.puts scratchBase "FAIL stg="; Console.putDec scratchBase (if stagedAll then 1 else 0)
    Console.puts scratchBase " rwx="; Console.putDec scratchBase (if noRwx25 && noRwxPost then 1 else 0)
    Console.puts scratchBase " iso="; Console.putDec scratchBase (if isoOk then 1 else 0)
    Console.puts scratchBase " dual="; Console.putDec scratchBase (if dualOk then 1 else 0)
    Console.puts scratchBase " smp="; Console.putDec scratchBase (if smpOk then 1 else 0)
    Console.puts scratchBase " live="; Console.putDec scratchBase (if liveCycleOk then 1 else 0)
    Console.puts scratchBase " aff="; Console.putDec scratchBase (if affOk then 1 else 0)
    Console.puts scratchBase " off="; Console.putDec scratchBase (if offOk1 && allOff1 && offOk2 && allOff2 then 1 else 0)
    Console.puts scratchBase " wk="; Console.putDec scratchBase (if wakeOk && wakeMask == preMask then 1 else 0)
    Console.puts scratchBase " mbox="
    Console.putDec scratchBase (if wifiLiveOk then 1 else 0)
    Console.putDec scratchBase (if netLiveOk then 1 else 0)
    Console.putDec scratchBase (if voiceLiveOk then 1 else 0)
    Console.putDec scratchBase (if modemLiveOk then 1 else 0)
    Console.putDec scratchBase (if mediaLiveOk then 1 else 0)
    Console.puts scratchBase " rc="; Console.putDec scratchBase v2.exitCode
    Console.puts scratchBase ","; Console.putDec scratchBase v3.exitCode
    Console.puts scratchBase ","; Console.putDec scratchBase v4.exitCode
    Console.puts scratchBase ","; Console.putDec scratchBase v5.exitCode
    Console.puts scratchBase ","; Console.putDec scratchBase v6.exitCode
    Console.puts scratchBase " flip="; Console.putDec scratchBase dualPost.flipCount
    Console.println scratchBase ""
    if !wifiLiveOk then Console.puts scratchBase ("  W: " ++ wBoot ++ wJoin ++ wScan)
    if !netLiveOk then Console.puts scratchBase ("  N: " ++ nCfg ++ nSync)
    if !voiceLiveOk then Console.puts scratchBase ("  V: " ++ vCfg ++ vReg ++ vAud)
    if !modemLiveOk then Console.puts scratchBase ("  M: " ++ mBring ++ mPoll)
    if !mediaLiveOk then Console.puts scratchBase ("  C: " ++ cPrev ++ cCap)
  return ok

end ServiceManager

end SiloEl2
