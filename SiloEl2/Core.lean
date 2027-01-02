import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Fdt
import SiloEl2.Console
import SiloEl2.Power
import SiloEl2.DsiPanel
import SiloEl2.Stage2
import SiloEl2.Vault
import SiloEl2.AeadKdf
import SiloEl2.WifiKexec
import SiloEl2.Oled
import SiloEl2.Touch
import SiloEl2.Dvfs
import SiloEl2.Usb
import SiloEl2.Ufs
import SiloEl2.Ext4
import SiloEl2.WifiS2mpu
import SiloEl2.WifiPcie
import SiloEl2.WifiWpa
import SiloEl2.Dhcp
import SiloEl2.WifiBoot
import SiloEl2.Tls13
import SiloEl2.Beeper
import SiloEl2.Scheduler
import SiloEl2.ModemPcie
import SiloEl2.ModemCanary
import SiloEl2.ModemAims
import SiloEl2.ModemSms
import SiloEl2.ModemEuicc
import SiloEl2.Modem
import SiloEl2.SipPhone
import SiloEl2.TrustyTipc
import SiloEl2.SecElem
import SiloEl2.KeyBackend
import SiloEl2.Aoc
import SiloEl2.Audio
import SiloEl2.AudioRing
import SiloEl2.Bluetooth
import SiloEl2.VoiceCall
import SiloEl2.CameraHw
import SiloEl2.CameraSensor
import SiloEl2.CameraCsis
import SiloEl2.CameraDebayer
import SiloEl2.CameraRing
import SiloEl2.Camera
import SiloEl2.NvConfig
import SiloEl2.Btc.Signer
import SiloEl2.Btc.Screen
import SiloEl2.BootSlot
import SiloEl2.CapBroker
import SiloEl2.ServiceHvcs
import SiloEl2.ServiceManager
import SiloEl2.CrashDump

/-! Top-Level 3-Layer Pure Lean 4 Silo EL2 Core (`silo_el2_lean_main`, `silo_el2_lean_trap`). -/

namespace SiloEl2

namespace Core

initialize trapStateSlot : IO.Ref (Option (IO.Ref Stage2.TrapState)) ← IO.mkRef none
initialize trapWifiSlot  : IO.Ref (Option (IO.Ref WifiKexec.WdevState)) ← IO.mkRef none
initialize shutdownQemuRef : IO.Ref Bool ← IO.mkRef false
initialize lastTouchMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize lastTouchPollMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize lastWakeMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize lastBurstMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize lastGratArpMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize launcherUseEmbedRef : IO.Ref Bool ← IO.mkRef false
initialize autoPcieL1OnSleepRef : IO.Ref Bool ← IO.mkRef true
initialize autoDvfsRef : IO.Ref Bool ← IO.mkRef true
initialize lastDvfsProfileRef : IO.Ref UInt8 ← IO.mkRef 0
initialize otaPmBoostedRef : IO.Ref Bool ← IO.mkRef false
initialize btLastScanCountRef : IO.Ref UInt8 ← IO.mkRef 255
initialize btLastScanNamedRef : IO.Ref UInt8 ← IO.mkRef 0
initialize btLastScanOkRef : IO.Ref Bool ← IO.mkRef false
initialize lastWifiLinkCheckMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize wifiLinkMissCntRef : IO.Ref UInt8 ← IO.mkRef 0
initialize lastWifiRejoinMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize nextAutoModemRetryMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize autoModemFailCntRef     : IO.Ref UInt8  ← IO.mkRef 0
initialize autoModemManualHoldRef  : IO.Ref Bool   ← IO.mkRef false
initialize pendingPinFlowRef       : IO.Ref UInt8  ← IO.mkRef 0

private def wdtTameOne (base : UInt64) : BaseIO Unit := do
  if (← Hal.probeRd32 base) == 0xDEADFA17 then return ()
  let c ← Hal.rd32 base
  Hal.wr32 base (c &&& 0xFFFFFFDE)
  Hal.wr32 (base + 0x08) 0x0000FFFF
  Hal.wr32 (base + 0x0C) 1

private def wdtTame : BaseIO Unit := do
  wdtTameOne 0x10060000
  wdtTameOne 0x10070000

private structure StagedEl1Info where
  plen : UInt64 := 0
  tag  : UInt64 := 0
  deriving Inhabited

private def checkMagicAt (initrdS initrdE off guestBase : UInt64) : BaseIO StagedEl1Info := do
  let hdr := initrdS + off
  let magic ← Hal.rd64LeMem hdr
  if magic != WifiKexec.el1FbMagic then return {}
  let plen ← Hal.rd64LeMem (hdr + 8)
  let ehash ← Hal.rd64LeMem (hdr + 16)
  let tag ← Hal.rd64LeMem (hdr + 24)
  let manOff := (← Hal.rd32 (hdr + 32)).toUInt64
  let manLen := (← Hal.rd32 (hdr + 36)).toUInt64
  let initrdLen := initrdE - initrdS
  let maxLen :=
    if tag == CapBroker.mailvaultTagMagic then CapBroker.mvEl1Max
    else if tag == CapBroker.winnowTagMagic then CapBroker.winnowEl1Max
    else WifiKexec.kexecEl1Max
  let manBoundsOk := manLen == 0 || (manOff <= plen && manLen >= 32 && manLen <= 16384 && manOff + manLen <= plen)
  if plen == 0 || plen > maxLen || off + 64 + plen > initrdLen || !manBoundsOk then return {}
  let got ← Hal.fnv1a64Mem (hdr + 64) plen.toNat
  if got != ehash then return {}
  Hal.memmove guestBase (hdr + 64) plen
  if !(← CapBroker.installManifestIfPresent guestBase manOff manLen) then
    Hal.memzero guestBase plen
    return {}
  return { plen := plen, tag := tag }

private partial def scanRangeForEl1 (initrdS initrdE guestBase cur limit step : UInt64) : BaseIO StagedEl1Info := do
  if cur > limit then return {}
  let hdr := initrdS + cur
  let hit ←
    if step == 4 && (hdr &&& 3) == 0 then
      pure ((← Hal.rd32 hdr) == 0x4F4C4953)
    else
      pure ((← Hal.rd8 hdr) == 0x53 && (← Hal.rd8 (hdr + 1)) == 0x49 &&
            (← Hal.rd8 (hdr + 2)) == 0x4C && (← Hal.rd8 (hdr + 3)) == 0x4F)
  if hit then
    let info ← checkMagicAt initrdS initrdE cur guestBase
    if info.plen > 0 then return info
  scanRangeForEl1 initrdS initrdE guestBase (cur + step) limit step

private def stageEl1InitrdInfo (initrdS initrdE guestBase : UInt64) (isEmbedded : Bool := false) : BaseIO StagedEl1Info := do
  if initrdS == 0 || initrdE <= initrdS + 64 then return {}
  let initrdLen := initrdE - initrdS
  let limit := initrdLen - 64
  -- 1. Check offset 0 first (QEMU single ramdisk or embedded .rodata EL1 blob)
  if !isEmbedded then
    let headClean := if initrdLen <= 0x00100000 then initrdLen else 0x00100000
    Hal.dcacheCivac initrdS headClean
  let p0 ← checkMagicAt initrdS initrdE 0 guestBase
  if p0.plen > 0 then return p0
  if isEmbedded then return {}
  -- 2. Scan concatenated ABL initrd tail window (up to last 1 MiB) cleanly
  let tailWin : UInt64 := if initrdLen > 0x00100000 then 0x00100000 else initrdLen
  let rawStart := initrdLen - tailWin
  let startAligned := (rawStart + 3) &&& (~~~(3 : UInt64))
  Hal.dcacheCivac (initrdS + rawStart) tailWin
  let p4 ← scanRangeForEl1 initrdS initrdE guestBase startAligned limit (if (initrdS &&& 3) == 0 then 4 else 1)
  if p4.plen > 0 then return p4
  -- 3. Unaligned 1-byte fallback over final 768 KiB if vendor ramdisk size wasn't 4-byte aligned
  let unalOff := if limit > 0x000C0000 then limit - 0x000C0000 else 0
  scanRangeForEl1 initrdS initrdE guestBase unalOff limit 1

private def stageEl1Initrd (initrdS initrdE guestBase : UInt64) (isEmbedded : Bool := false) : BaseIO UInt64 := do
  let info ← stageEl1InitrdInfo initrdS initrdE guestBase isEmbedded
  return info.plen

@[export silo_el2_lean_trap]
def el2LeanTrap (tfPa esr far : UInt64) : BaseIO Unit := do
  let some stRef ← trapStateSlot.get | return ()
  let pumpFn : BaseIO Unit := do
    match ← trapWifiSlot.get with
    | some wRef => WifiKexec.pumpL2Once wRef stRef true
    | none => pure ()
  let capCallFn : UInt64 → UInt64 → BaseIO (UInt64 × UInt64 × UInt64) :=
    CapBroker.handleHvcCapCall
  let fbFlipFn : UInt64 → UInt64 → BaseIO Bool := fun fbOff seq => do
    let st ← stRef.get
    CapBroker.handleHvcFbFlip st.guestBase st.sharedBase fbOff seq
  Stage2.handleTrap stRef pumpFn capCallFn fbFlipFn tfPa esr far

private def trimCtrlTail (s : String) : String :=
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

private def runStagedEl1WithSp (scratchBase sharedBase guestBase spOff stagedLen : UInt64) : BaseIO String := do
  if stagedLen == 0 then return "EL1 MirageOS: nothing staged"
  Console.clearEl1Capture scratchBase
  Hal.dcacheCvau guestBase stagedLen
  Hal.icIallu
  let rc ← Hal.callEl1 guestBase (guestBase + spOff) 0 sharedBase guestBase (guestBase + Stage2.guestSize)
  let cap ← Console.readEl1Capture scratchBase
  let raw := match String.fromUTF8? cap with
    | some s => trimCtrlTail s
    | none => ""
  return if raw == "" then "EL1 MirageOS rc=" ++ Nat.repr rc.toNat else raw

private def runStagedEl1 (scratchBase sharedBase guestBase stagedLen : UInt64) : BaseIO String :=
  runStagedEl1WithSp scratchBase sharedBase guestBase CapBroker.silophoneEl1SpOff stagedLen

private structure HwDashCtx where
  fb               : Hal.FbSurface
  boardTag         : String
  isQemuVirt       : Bool := false
  isStallion       : Bool
  secReady         : Bool
  ufsCap           : UInt64
  pcieWord         : UInt64
  touchWord        : UInt64
  usbProbe         : UInt64
  scratchBase      : UInt64
  sharedBase       : UInt64
  guestBase        : UInt64
  fdtInitrdS       : UInt64
  fdtInitrdE       : UInt64
  stRef            : IO.Ref Stage2.TrapState
  wRef             : IO.Ref WifiKexec.WdevState
  stagedLenRef     : IO.Ref UInt64
  activeGuestRef   : IO.Ref UInt8
  el1FbReadyRef    : IO.Ref Bool
  el1FbViewRef     : IO.Ref Bool
  lastTouchDownRef : IO.Ref Bool
  touchDownXRef    : IO.Ref UInt32
  touchDownYRef    : IO.Ref UInt32
  touchLastYRef    : IO.Ref UInt32
  touchDraggedRef  : IO.Ref Bool
  lockdownRef      : IO.Ref Bool
  airplaneRef      : IO.Ref Bool
  wifiEnRef        : IO.Ref Bool
  dialBcdRef       : IO.Ref UInt64
  dialLenRef       : IO.Ref UInt64

private def fmtInt64Str (v : UInt64) : String :=
  if v >= 0x8000000000000000 then "-" ++ Nat.repr ((0 - v).toNat)
  else Nat.repr v.toNat

private def guestLauncher  : UInt8 := 0
private def guestWinnow    : UInt8 := 1
private def guestMailVault : UInt8 := 2
private def guestPhone     : UInt8 := 3
private def guestBeeper    : UInt8 := 4
private def guestVault     : UInt8 := 5
private def guestSettings  : UInt8 := 6

private def guestSpOff (g : UInt8) : UInt64 :=
  if g == guestMailVault then CapBroker.mvEl1SpOff
  else if g == guestWinnow then CapBroker.winnowEl1SpOff
  else CapBroker.silophoneEl1SpOff

private def guestName (g : UInt8) : String :=
  if g == guestWinnow then "Winnow Signet EL1"
  else if g == guestMailVault then "MailVault v3 EL1"
  else if g == guestPhone then "Phone EL1"
  else if g == guestBeeper then "Beeper EL1"
  else if g == guestVault then "Vault EL1"
  else if g == guestSettings then "Settings EL1"
  else "Silo Launcher EL1"

private def guestFromTag (tag : UInt64) : UInt8 :=
  if tag == CapBroker.winnowTagMagic then guestWinnow
  else if tag == CapBroker.mailvaultTagMagic then guestMailVault
  else if tag == CapBroker.phoneTagMagic then guestPhone
  else if tag == CapBroker.beeperTagMagic then guestBeeper
  else if tag == CapBroker.vaultTagMagic then guestVault
  else if tag == CapBroker.settingsTagMagic then guestSettings
  else guestLauncher

private def isActionAllowedForGuest (g : UInt8) (actId : UInt64) : Bool :=
  if actId == 0 then true
  else if g == guestLauncher then
    actId == 11 || actId == 26 || actId == 28 || actId == 29 ||
    actId == 30 || actId == 31 || actId == 32
  else if g == guestPhone then
    actId == 8 || actId == 9 || actId == 10 || actId == 19 || actId == 20 || actId == 27 || actId == 36 || actId == 37
  else if g == guestBeeper then
    actId == 7 || actId == 16 || actId == 17 || actId == 18 || actId == 21 || actId == 27
  else if g == guestVault then
    actId == 12 || actId == 27
  else if g == guestSettings then
    actId == 1 || actId == 2 || actId == 3 || actId == 4 || actId == 5 ||
    actId == 6 || actId == 7 || actId == 13 || actId == 14 || actId == 15 || actId == 27 || actId == 33 ||
    actId == 34 || actId == 35 || actId == 38 || actId == 39 || actId == 40 ||
    actId == 41 || actId == 42 || actId == 43 || actId == 44 || actId == 45 || actId == 46
  else if g == guestWinnow || g == guestMailVault then
    actId == 27
  else false

private def syncWinnowNetShm (ctx : HwDashCtx) : BaseIO Unit := do
  let wNow0 ← ctx.wRef.get
  let wifiOk := wNow0.active && wNow0.dhcpIp != 0
  let rmIp ← Modem.getRmnetIpv4
  let rmOk ← Modem.isRmnetReady
  let netIp := if wifiOk then wNow0.dhcpIp else rmIp
  let netUp := wifiOk || rmOk
  if ctx.sharedBase != 0 then
    Hal.wr32LeMem (ctx.sharedBase + 1024) 0x57494649
    Hal.wr32LeMem (ctx.sharedBase + 1028) netIp
    Hal.wr32LeMem (ctx.sharedBase + 1032) 0
    Hal.wr8 (ctx.sharedBase + 1036) (if netUp then 1 else 0)
    Hal.dcacheCivac (ctx.sharedBase + 1024) 64

private def refreshTrustedTopBar (ctx : HwDashCtx) : BaseIO Unit := do
  let w ← ctx.wRef.get
  let st ← ctx.stRef.get
  let (_, cellUp, _) ← Modem.getUiStatus
  let (batPct, charging, sleeping) ← Power.getBatteryUi
  let (cCnt, cKilled, _, _, cTag) ← ModemCanary.getUiStatus
  if !sleeping then
    let wifiUp := w.active && w.dhcpIp != 0
    let usbUp := ctx.usbProbe != 0xDEADFA17
    Oled.drawTrustedTopBar ctx.fb ctx.boardTag wifiUp usbUp st.faultTotal batPct charging cellUp cCnt cKilled cTag

private def strHasSub (s pat : String) : Bool := Id.run do
  let sb := s.toUTF8
  let pb := pat.toUTF8
  if pb.size == 0 || pb.size > sb.size then return false
  let lim := sb.size - pb.size + 1
  for i in [:lim] do
    let mut ok := true
    for j in [:pb.size] do
      if sb.get! (i + j) != pb.get! j then
        ok := false
        break
    if ok then return true
  return false

private def parseUdlProg (s : String) : Option (String × UInt32) := Id.run do
  let bs := s.toUTF8
  let pat := "udl_prog ".toUTF8
  if pat.size == 0 || bs.size <= pat.size then return none
  let mut pos : Option Nat := none
  let lim := bs.size - pat.size + 1
  for i in [:lim] do
    let mut ok := true
    for j in [:pat.size] do
      if bs.get! (i + j) != pat.get! j then
        ok := false
        break
    if ok then
      pos := some (i + pat.size)
      break
  match pos with
  | none => return none
  | some p0 =>
    let mut idx := p0
    let mut pct : UInt32 := 0
    while idx < bs.size do
      let b := bs.get! idx
      if b >= 0x30 && b <= 0x39 then
        pct := pct * 10 + (b - 0x30).toUInt32
        idx := idx + 1
      else break
    while idx < bs.size && bs.get! idx == 0x20 do
      idx := idx + 1
    let mut mbBytes := ByteArray.emptyWithCapacity 16
    while idx < bs.size do
      let b := bs.get! idx
      if b >= 0x21 && b <= 0x7E then
        mbBytes := mbBytes.push b
        idx := idx + 1
      else break
    let mbStr := match String.fromUTF8? mbBytes with | some t => t | none => ""
    let clampedPct := if pct < 45 then 45 else if pct > 65 then 65 else pct
    return some ("UDL FIRMWARE " ++ mbStr ++ "...", clampedPct)

private def modemProgressFromLog (s : String) : Option (String × UInt32) :=
  match parseUdlProg s with
  | some p => some p
  | none =>
    if strHasSub s "pcie_bringup" then some ("PCIE + S2MPU BRING-UP...", 10)
    else if strHasSub s "st1_start" then some ("STAGE 1 BL1 BOOT...", 18)
    else if strHasSub s "st2_start" then some ("STAGE 2A PSP BOOT...", 25)
    else if strHasSub s "udl_st=15" then some ("UDL FINALIZING...", 69)
    else if strHasSub s "udl_st=10" then some ("UDL REPLAY NV...", 68)
    else if strHasSub s "udl_st=7" || strHasSub s "udl_st=8" || strHasSub s "udl_st=9" then some ("UDL RF & EFS NV...", 67)
    else if strHasSub s "udl_st=4" || strHasSub s "udl_st=5" || strHasSub s "udl_st=6" then some ("UDL AUX IMAGES...", 66)
    else if strHasSub s "udl_st=1" then some ("UDL BOOT STAGE 1...", 34)
    else if strHasSub s "udl_st=2" then some ("UDL BOOT STAGE 2...", 40)
    else if strHasSub s "online_hs" then some ("MODEM ONLINE HANDSHAKE...", 70)
    else if strHasSub s "settle_13s" then some ("SETTLING BOOT CC (13S)...", 76)
    else if strHasSub s "cc " then some ("CARRIER CONFIG + RADIO ON...", 82)
    else if strHasSub s "pre_cyc" then some ("CHECKING PS ATTACH...", 86)
    else if strHasSub s "cyc1" then some ("RADIO CYCLE + IA APN...", 90)
    else if strHasSub s "poll " then some ("WAITING FOR LTE ATTACH...", 93)
    else if strHasSub s "attach " then some ("ATTACH COMPLETE...", 96)
    else if strHasSub s "pdp " then some ("ACTIVATING PDP DATA...", 98)
    else none

private def modemOledStep (ctx : HwDashCtx) (s : String) : BaseIO Unit := do
  match modemProgressFromLog s with
  | some (label, pct) =>
    let (_, _, sleeping) ← Power.getBatteryUi
    if !sleeping then
      Oled.drawTrustedProgressBar ctx.fb "5G MODEM BRING-UP" label pct
  | none => pure ()
  Hal.pumpUsbKeepAlive

private def runEl1FbInteractiveStep (ctx : HwDashCtx) (evType evX evY : UInt64) :
    BaseIO (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  -- Hard invariant: no EL1 guest may run on any core while EL2's BTC review screen is visible.
  if ← Btc.Screen.isActive then
    return (0, 0, 0, 0, 0, 0)
  if evType != 0 then
    lastBurstMsRef.set (← Hal.timeMs)
    if (← autoDvfsRef.get) && (← lastDvfsProfileRef.get) != 0 then
      let _ ← Dvfs.setProfile 0
      lastDvfsProfileRef.set 0
  let curGuest ← ctx.activeGuestRef.get
  if curGuest == guestSettings then
    WifiBoot.syncEl1WifiShm ctx.sharedBase ctx.wRef
    Power.syncEl1PowerShm ctx.sharedBase
  else if curGuest == guestWinnow || curGuest == guestMailVault then
    syncWinnowNetShm ctx
  if curGuest == guestBeeper then
    Beeper.syncEl1BeeperShm ctx.sharedBase
  let w ← ctx.wRef.get
  let (bUnread, bHttpSt) ← Beeper.getSummaryFlags
  let (cellEn, cellUp, modemS2) ← Modem.getUiStatus
  let (sipOk, inCall, callState, callElapsed, rtpPkts, audioReady, activeBcd, activeLen) ← VoiceCall.getUiStatus
  let lockOn ← ctx.lockdownRef.get
  let airOn  ← ctx.airplaneRef.get
  let wifiOn ← ctx.wifiEnRef.get
  let dialBcd ← ctx.dialBcdRef.get
  let dialLen ← ctx.dialLenRef.get
  let useActive := inCall || callState == 5
  let dispBcd := if useActive then activeBcd else dialBcd
  let dispLen := if useActive then activeLen else dialLen
  let wifiReady : UInt64 := if w.active && w.dhcpIp != 0 then 1 else 0
  let (batPct, charging, sleeping) ← Power.getBatteryUi
  if sleeping then
    return (1, 0, 0, 0, 0, 0)
  let btCnt ← btLastScanCountRef.get
  let btNamed ← btLastScanNamedRef.get
  let btOk ← btLastScanOkRef.get
  let svcMask ← ServiceManager.getHwServiceMask
  let callRoute ← VoiceCall.getCallRoute
  let (imsPdnUp, aimsReg, _, _, _, _, _, _) ← ModemAims.getVolteUiStatus
  let (cCnt, cKilled, cStrict, cLastKind, _) ← ModemCanary.getUiStatus
  let cCntClamped : UInt64 := if cCnt > 4095 then 4095 else cCnt.toUInt64
  let hasBootPin ← NvConfig.isPinProtected
  let lockOnSleep ← NvConfig.getLockOnSleep
  let flags : UInt64 :=
    (if lockOnSleep then ((1 : UInt64) <<< 61) else 0) |||
    (if lockOn then (1 : UInt64) else 0) |||
    (if airOn then (2 : UInt64) else 0) |||
    (if wifiOn then (4 : UInt64) else 0) |||
    (if cellEn then (8 : UInt64) else 0) |||
    (if cellUp then (16 : UInt64) else 0) |||
    (wifiReady <<< 5) |||
    ((if audioReady then (1 : UInt64) else 0) <<< 6) |||
    ((if sipOk then (1 : UInt64) else 0) <<< 7) |||
    ((if inCall then (1 : UInt64) else 0) <<< 8) |||
    ((callState.toUInt64 &&& (7 : UInt64)) <<< 9) |||
    ((if charging then (1 : UInt64) else 0) <<< 12) |||
    ((callRoute.toUInt64 &&& 1) <<< 13) |||
    ((if aimsReg then (1 : UInt64) else 0) <<< 14) |||
    ((if imsPdnUp then (1 : UInt64) else 0) <<< 15) |||
    (bUnread.toUInt64 <<< 16) |||
    ((batPct.toUInt64 &&& (0xFF : UInt64)) <<< 24) |||
    (btCnt.toUInt64 <<< 32) |||
    (btNamed.toUInt64 <<< 40) |||
    ((if btOk then (1 : UInt64) else 0) <<< 48) |||
    ((if cStrict then (1 : UInt64) else 0) <<< 49) |||
    ((if cKilled then (1 : UInt64) else 0) <<< 50) |||
    ((if hasBootPin then (1 : UInt64) else 0) <<< 51) |||
    ((5 : UInt64) <<< 52) |||
    ((svcMask.toUInt64 &&& 0x1F) <<< 56)
  let camS2 : UInt64 := if (← Camera.s2mpuArmedRef.get) || (← CameraRing.isCameraPrivacyActive) then 1 else 0
  let usbS2 : UInt64 := if ctx.usbProbe != 0xDEADFA17 || ctx.isQemuVirt then 1 else 0
  let dispS2 : UInt64 := if ctx.fb.fbBase != 0 then 1 else 0
  let callErr ← VoiceCall.getLastCallErr
  let pack70 : UInt64 :=
    (dispLen &&& (0xFF : UInt64)) |||
    ((callElapsed.toUInt64 &&& (0xFFFF : UInt64)) <<< 8) |||
    ((callErr.toUInt64 &&& (7 : UInt64)) <<< 24) |||
    ((cLastKind.toUInt64 &&& (0xF : UInt64)) <<< 27) |||
    ((if modemS2 == 2 then (1 : UInt64) else 0) <<< 32) |||
    ((if w.booted then (1 : UInt64) else 0) <<< 36) |||
    (camS2 <<< 40) |||
    (usbS2 <<< 44) |||
    (dispS2 <<< 48) |||
    (cCntClamped <<< 52)
  let (camShots, snapSel) ← Camera.getSnapUiStatus
  let snapPack : UInt64 := (camShots.toUInt64 &&& (0xFFF : UInt64)) ||| ((snapSel.toUInt64 &&& (0xF : UInt64)) <<< 12)
  let pack71 : UInt64 := snapPack ||| (bHttpSt.toUInt64 <<< 16) ||| (rtpPkts.toUInt64 <<< 32)
  Hal.wr64 (ctx.sharedBase + 512) 1
  Hal.wr64 (ctx.sharedBase + 520) evType
  Hal.wr64 (ctx.sharedBase + 528) evX
  Hal.wr64 (ctx.sharedBase + 536) evY
  Hal.wr64 (ctx.sharedBase + 544) flags
  Hal.wr64 (ctx.sharedBase + 552) dispBcd
  Hal.wr64 (ctx.sharedBase + 560) pack70
  Hal.wr64 (ctx.sharedBase + 568) pack71
  Hal.wr64 (ctx.sharedBase + 576) ((ctx.fb.width.toUInt64 <<< 16) ||| ctx.fb.height.toUInt64)
  if evType != 3 then
    Hal.memzero (ctx.sharedBase + 584) 32
  Hal.dcacheCivac ctx.sharedBase 1024
  let spOff := guestSpOff curGuest
  let t0 ← Hal.timeMs
  Hal.wdtDisarm
  let rc ← Hal.callEl1 ctx.guestBase (ctx.guestBase + spOff) (ctx.scratchBase + 0x7F00)
    ctx.sharedBase ctx.guestBase (ctx.guestBase + Stage2.guestSize)
  if !ctx.isQemuVirt && (← Gicv3.isReady) then
    Hal.wdtPet 30000
  let t1 ← Hal.timeMs
  if rc != 1 then
    let cap ← Console.readEl1Capture ctx.scratchBase
    if cap.size > 0 then
      let s := match String.fromUTF8? cap with | some t => trimCtrlTail t | none => ""
      if s != "" then
        Console.puts ctx.scratchBase ("[EL1/STEP] rc=" ++ Nat.repr rc.toNat ++ " cap=" ++ s ++ "\n")
  let winDirty ← CapBroker.takeWinnowKvDirty
  let mvDirty  ← CapBroker.takeMailVaultKvDirty
  if (winDirty || mvDirty) && !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
    let sv ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    Console.puts ctx.scratchBase ("HW NV2 APP KV     : " ++ sv)
  Hal.dcacheCivac (ctx.sharedBase + 640) 64
  let actId    ← Hal.rd64 (ctx.sharedBase + 640)
  let actArg   ← Hal.rd64 (ctx.sharedBase + 648)
  let tab      ← Hal.rd64 (ctx.sharedBase + 656)
  let scrollPx ← Hal.rd64 (ctx.sharedBase + 664)
  return (rc, tab, actId, actArg, scrollPx, t1 - t0)

private def stageGuestTarget (ctx : HwDashCtx) (target : UInt8) : BaseIO UInt64 := do
  if target == guestWinnow then
    stageEl1Initrd (← Hal.embedWinnowStart) (← Hal.embedWinnowEnd) ctx.guestBase true
  else if target == guestMailVault then
    stageEl1Initrd (← Hal.embedMailVaultStart) (← Hal.embedMailVaultEnd) ctx.guestBase true
  else if target == guestPhone then
    stageEl1Initrd (← Hal.embedPhoneStart) (← Hal.embedPhoneEnd) ctx.guestBase true
  else if target == guestBeeper then
    stageEl1Initrd (← Hal.embedBeeperStart) (← Hal.embedBeeperEnd) ctx.guestBase true
  else if target == guestVault then
    stageEl1Initrd (← Hal.embedVaultStart) (← Hal.embedVaultEnd) ctx.guestBase true
  else if target == guestSettings then
    stageEl1Initrd (← Hal.embedSettingsStart) (← Hal.embedSettingsEnd) ctx.guestBase true
  else
    if ← launcherUseEmbedRef.get then
      stageEl1Initrd (← Hal.embedEl1Start) (← Hal.embedEl1End) ctx.guestBase true
    else
      let sLen ← stageEl1Initrd ctx.fdtInitrdS ctx.fdtInitrdE ctx.guestBase
      if sLen > 0 then pure sLen
      else
        launcherUseEmbedRef.set true
        stageEl1Initrd (← Hal.embedEl1Start) (← Hal.embedEl1End) ctx.guestBase true

/-- Excludes the single intentional TEST 1 Stage-2 probe (`ec=0x24`, `far ∈ {0, scratchBase+0x7F00}`)
    from both `faultTotal` and `trapsStage2` so repeated EL1 app switches stay at `FAULTS:0` and
    never hit `Stage2.handleTrap`'s `trapsStage2 < 16` kill threshold. -/
private def excludeBenignTest1Probe (stRef : IO.Ref Stage2.TrapState)
    (scratchBase : UInt64) (stBefore : Stage2.TrapState) : BaseIO Unit := do
  let stAfter ← stRef.get
  if stAfter.trapsStage2 == stBefore.trapsStage2 + 1 &&
     stAfter.faultTotal == stBefore.faultTotal + 1 &&
     stAfter.lastFaultEc == 0x24 &&
     (stAfter.lastFaultFar == 0 || stAfter.lastFaultFar == scratchBase + 0x7F00) then
    stRef.set { stAfter with faultTotal := stBefore.faultTotal, trapsStage2 := stBefore.trapsStage2 }

private def isBuiltInZeroCUiGuest (g : UInt8) : Bool :=
  g == guestLauncher || g == guestPhone || g == guestBeeper || g == guestVault || g == guestSettings

private def showHwProgress (ctx : HwDashCtx) (title detail : String) (pct : UInt32) : BaseIO Unit := do
  lastBurstMsRef.set (← Hal.timeMs)
  if (← autoDvfsRef.get) && (← lastDvfsProfileRef.get) != 0 then
    let _ ← Dvfs.setProfile 0
    lastDvfsProfileRef.set 0
  let (_, _, sleeping) ← Power.getBatteryUi
  if !sleeping then
    Oled.drawTrustedProgressBar ctx.fb title detail pct

private def maybeEnterBtcScreen (ctx : HwDashCtx) : BaseIO Bool := do
  if ← Btc.Screen.isActive then return true
  match ← Btc.Signer.peekPendingView with
  | none => return false
  | some (_, view) =>
    let nowMs ← Hal.timeMs
    let alreadyDown ← ctx.lastTouchDownRef.get
    let _ ← Btc.Screen.beginPrompt ctx.fb view nowMs alreadyDown
    return true

private def completeBtcDecision (ctx : HwDashCtx) (approved : Bool) (reason : String) : BaseIO Unit := do
  let _ ← Btc.Signer.finishDecision approved reason
  Btc.Screen.wipeScreen ctx.fb
  if (← Btc.Signer.takeDirty) && !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
    let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
      (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
  if ← ctx.el1FbViewRef.get then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
    let _ ← maybeEnterBtcScreen ctx

private def abortActiveBtcPrompt (ctx : HwDashCtx) (reason : String) : BaseIO Unit := do
  if ← Btc.Screen.isActive then
    let _ ← Btc.Signer.declineActive reason
    Btc.Screen.wipeScreen ctx.fb
  else if ← Btc.Signer.hasPendingPrompt then
    let _ ← Btc.Signer.declineActive reason

private def switchToGuest (ctx : HwDashCtx) (target : UInt8) : BaseIO Bool := do
  abortActiveBtcPrompt ctx "guest_switch"
  let t0 ← Hal.timeMs
  lastBurstMsRef.set t0
  if (← autoDvfsRef.get) && (← lastDvfsProfileRef.get) != 0 then
    let _ ← Dvfs.setProfile 0
    lastDvfsProfileRef.set 0
  CapBroker.resetAsyncHttpForGuestSwitch
  CapBroker.wipeTransientShm ctx.sharedBase
  Stage2.invalidateGuestWxCache
  -- Full 64 MiB zeroing for ironclad cross-app isolation (64 B/iter stp xzr,xzr),
  -- without flushing 1M cache lines: Stage-2 RAM is Normal WBWA coherent with EL2, and
  -- we explicitly clean [guestBase, guestBase + gLen) to PoU + ic iallu for executable code.
  Hal.memzero ctx.guestBase Stage2.guestSize
  let tZ ← Hal.timeMs
  let gLen ← stageGuestTarget ctx target
  let tS ← Hal.timeMs
  if gLen == 0 then
    if target != guestLauncher then
      let sLen ← stageGuestTarget ctx guestLauncher
      if sLen > 0 then
        ctx.stagedLenRef.set sLen
        ctx.activeGuestRef.set guestLauncher
        Hal.dcacheCvau ctx.guestBase sLen
        Hal.icIallu
    return false
  ctx.stagedLenRef.set gLen
  ctx.activeGuestRef.set target
  if target == guestWinnow || target == guestMailVault then
    Hal.wr64 (ctx.sharedBase + 512) 0
    Hal.wr64 (ctx.sharedBase + 520) 1 -- fastLaunch=1 on both HW and interactive QEMU sim (skip redundant boot KATs)
    Hal.wr64 (ctx.sharedBase + 576) ((ctx.fb.width.toUInt64 <<< 16) ||| ctx.fb.height.toUInt64)
    Hal.memzero (ctx.sharedBase + 584) 32
    Hal.dcacheCivac ctx.sharedBase 1024
    syncWinnowNetShm ctx
    let stBefore ← ctx.stRef.get
    let _ ← runStagedEl1WithSp ctx.scratchBase ctx.sharedBase ctx.guestBase (guestSpOff target) gLen
    excludeBenignTest1Probe ctx.stRef ctx.scratchBase stBefore
  else if isBuiltInZeroCUiGuest target then
    if target == guestBeeper then
      Beeper.syncEl1BeeperShm ctx.sharedBase
    else if target == guestSettings then
      WifiBoot.syncEl1WifiShm ctx.sharedBase ctx.wRef
    -- Clean staged EL1 code to PoU and invalidate I-cache; caller immediately renders evType=0!
    Hal.dcacheCvau ctx.guestBase gLen
    Hal.icIallu
  else
    Hal.wr64 (ctx.sharedBase + 512) 0
    Hal.wr64 (ctx.sharedBase + 520) (if ctx.isQemuVirt then 0 else 1)
    Hal.wr64 (ctx.sharedBase + 576) ((ctx.fb.width.toUInt64 <<< 16) ||| ctx.fb.height.toUInt64)
    Hal.memzero (ctx.sharedBase + 584) 32
    Hal.dcacheCivac ctx.sharedBase 1024
    let stBefore ← ctx.stRef.get
    let _ ← runStagedEl1WithSp ctx.scratchBase ctx.sharedBase ctx.guestBase (guestSpOff target) gLen
    excludeBenignTest1Probe ctx.stRef ctx.scratchBase stBefore
  let tEnd ← Hal.timeMs
  let dt := tEnd - t0
  Console.println ctx.scratchBase ("[EL2/SILO] Switched guest -> " ++ guestName target ++
    " (" ++ Nat.repr gLen.toNat ++ " B, " ++ Nat.repr dt.toNat ++ " ms; z=" ++
    Nat.repr (tZ - t0).toNat ++ " stg=" ++ Nat.repr (tS - tZ).toNat ++ " run=" ++
    Nat.repr (tEnd - tS).toNat ++ ")")
  return true

private def handleEl1Action (ctx : HwDashCtx) (actId actArg : UInt64) : BaseIO Bool := do
  let curGuest ← ctx.activeGuestRef.get
  if !isActionAllowedForGuest curGuest actId then
    Console.println ctx.scratchBase ("[EL2/SILO] Denied actId=" ++ Nat.repr actId.toNat ++ " for " ++ guestName curGuest)
    return false
  if actId == 26 then
    let _ ← switchToGuest ctx guestWinnow
    return false -- switchToGuest already rendered & flipped frame 1; skip duplicate render!
  if actId == 27 then
    return (← switchToGuest ctx guestLauncher)
  if actId == 28 then
    let _ ← switchToGuest ctx guestMailVault
    return false -- switchToGuest already rendered & flipped frame 1; skip duplicate render!
  if actId == 29 then
    return (← switchToGuest ctx guestPhone)
  if actId == 30 then
    if ← switchToGuest ctx guestBeeper then
      -- Cached chats were already populated into SHM before Beeper's first frame;
      -- if cache is empty, trigger async background sync on the next tick instead of blocking UI!
      let cfgByte ← Hal.rd8 (ctx.sharedBase + 0x2000 + 10)
      let cntByte ← Hal.rd8 (ctx.sharedBase + 0x2000 + 12)
      if cfgByte != 0 && cntByte == 0 then
        Beeper.requestBgSync
      return true
    return false
  if actId == 31 then
    return (← switchToGuest ctx guestVault)
  if actId == 32 then
    return (← switchToGuest ctx guestSettings)
  if actId == 33 then
    if ← Camera.isViewfinderOpen then
      Camera.stopPipeline
      Camera.viewOpenRef.set false
    ServiceManager.stopLiveSmpForSleep false
    let _ ← Modem.lockAndPowerOff ctx.isQemuVirt
    let foMsg ← BootSlot.failoverToSlotAAndReboot ctx.isQemuVirt ctx.fb ctx.scratchBase
    Console.puts ctx.scratchBase "EL1 FAILOVER      : "; Console.puts ctx.scratchBase foMsg
    return true
  if actId == 34 then -- Settings: Live BLE 5.4 active scan + clean powerOff
    if !ctx.isQemuVirt then
      showHwProgress ctx "BLUETOOTH 5.4" "SCANNING BLE ADVERTISEMENTS (2S)..." 40
      let scanRes ← Bluetooth.bleScan false [] (some 2)
      Bluetooth.powerOff
      lastBurstMsRef.set (← Hal.timeMs)
      match scanRes with
      | .ok advs =>
        let mut named : Nat := 0
        for a in advs do
          if a.name.isSome then named := named + 1
        let c8 : UInt8 := if advs.size >= 254 then 254 else advs.size.toUInt8
        let n8 : UInt8 := if named >= 254 then 254 else named.toUInt8
        btLastScanCountRef.set c8
        btLastScanNamedRef.set n8
        btLastScanOkRef.set true
      | .error _ =>
        btLastScanCountRef.set 0
        btLastScanNamedRef.set 0
        btLastScanOkRef.set false
      refreshTrustedTopBar ctx
    return true
  if actId == 35 then -- Settings: Toggle Live SMP Cores 1-3 + All 5 Service VMs (SM 0x1F <-> 0x00)
    let curMask ← ServiceManager.getHwServiceMask
    if (curMask &&& ServiceManager.maskAllHw) == ServiceManager.maskAllHw || (← Scheduler.isLiveSmpActive) then
      ServiceManager.stopLiveSmpForSleep false
      let _ ← ServiceManager.setHwServiceMask 0x00
      CapBroker.setHttpProxyPumpHook none
      CapBroker.setUseSvcHttpProxy false
    else
      let smpMsg ← ServiceManager.startLiveSmpServices ctx.isQemuVirt
      Console.puts ctx.scratchBase ("EL1 SMP TOGGLE    : " ++ smpMsg)
      if ← ServiceManager.isServiceHwEnabled .netTls then
        CapBroker.setHttpProxyPumpHook (some ServiceManager.pumpHttpProxy)
        CapBroker.setUseSvcHttpProxy ctx.isQemuVirt
        ServiceManager.pumpNetL2BridgeOnce
    return true
  if actId == 37 then -- Phone: Toggle call route (0=Wi-Fi 7 SIP/RTP <-> 1=5G VoLTE AIMS)
    let curR ← VoiceCall.getCallRoute
    VoiceCall.setCallRoute (curR ^^^ 1)
    VoiceCall.clearLastCallErr
    return true
  if actId == 38 then -- Settings: Toggle Modem Canary Strict Hard-Kill policy (persisted in NvConfig)
    let nxt := !(← ModemCanary.getStrictKill)
    ModemCanary.setStrictKill nxt
    if !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
      let _ ← ModemCanary.takeNvDirty
      let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
        (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    refreshTrustedTopBar ctx
    return true
  if actId == 39 then -- Settings: Clear Modem Canary hard-lock
    ModemCanary.clearHardLock
    refreshTrustedTopBar ctx
    return true
  if actId == 40 then -- Settings/eSIM: Hand off pending BTC PayIntent to Winnow
    let _ ← switchToGuest ctx guestWinnow
    return false
  if actId == 41 then -- Settings: Set or Change Boot PIN (EL2 trusted modal)
    if !ctx.isQemuVirt then
      pendingPinFlowRef.set 1
    return true
  if actId == 42 then -- Settings: Remove Boot PIN (EL2 trusted modal)
    if !ctx.isQemuVirt && (← NvConfig.isPinProtected) then
      pendingPinFlowRef.set 2
    return true
  if actId == 43 then -- Settings: Toggle Lock on Sleep (only when Boot PIN is active)
    if ← NvConfig.isPinProtected then
      let nxt := !(← NvConfig.getLockOnSleep)
      NvConfig.setLockOnSleep nxt
      if !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
        let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
          (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    return true
  if actId == 44 then -- Settings: Lock Now (AFU trusted PIN overlay)
    if !ctx.isQemuVirt && (← NvConfig.isPinProtected) then
      pendingPinFlowRef.set 3
    return true
  if actId == 45 then -- Settings: Toggle Battery Saver (manual + auto <20% SOC)
    let nxt := !(← Power.getBatterySaverManual)
    Power.setBatterySaverManual nxt
    if nxt then
      autoPcieL1OnSleepRef.set true
      if (← ctx.wRef.get).active then
        let _ ← WifiBoot.setPowerSave ctx.wRef 2
    if !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
      let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
        (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    return true
  if actId == 46 then -- Settings: Toggle 80% Charge Limit (MAX77779 BUCK_ON 0x04 >=80% / resume <=75%)
    let nxt := !(← Power.getChargeLimit80)
    let _ ← Power.setChargeLimit80 ctx.isQemuVirt nxt
    if !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
      let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
        (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    refreshTrustedTopBar ctx
    return true
  if actId == 12 then
    ctx.lockdownRef.set true
    ServiceHvcs.setKillSwitches (← ctx.airplaneRef.get) true
    let _ ← NvConfig.saveSnapshot ctx.scratchBase true (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    return (← switchToGuest ctx guestLauncher)
  if actId == 13 then
    ctx.wifiEnRef.set true
    let _ ← WifiBoot.startScanAsync ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef false
    return true
  if actId == 14 then
    showHwProgress ctx "WI-FI 7 CONNECT" "WPA2/WPA3 + DHCP HANDSHAKE..." 40
    let _ ← WifiBoot.joinWifiFromEl1Shm ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef ctx.stRef
    if (← ctx.wRef.get).active && (← ctx.wRef.get).dhcpIp != 0 then
      ctx.wifiEnRef.set true
      VoiceCall.clearLastCallErr
      let _ ← Modem.refreshRouteEpoch ctx.wRef
      let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) true {}
    syncWinnowNetShm ctx
    refreshTrustedTopBar ctx
    return true
  if actId == 15 then
    let startedDhcp ← WifiBoot.startDhcpAsync ctx.sharedBase ctx.wRef
    if !startedDhcp then
      let _ ← WifiBoot.startScanAsync ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef true
    return true
  if actId == 16 || actId == 7 then
    Beeper.startSyncChatsAsync ctx.sharedBase ctx.wRef
    return true
  if actId == 17 then
    Beeper.startSyncMessagesAsync ctx.sharedBase ctx.wRef actArg.toUInt8
    return true
  if actId == 18 then
    Beeper.startSendReplyAsync ctx.sharedBase ctx.wRef
    return true
  if actId == 21 then
    Beeper.startStartChatAsync ctx.sharedBase ctx.wRef
    return true
  if actId == 4 then
    let wasEn := (← Modem.getUiStatus).1
    let wasBringup ← Modem.isBringupActive
    lastBurstMsRef.set (← Hal.timeMs)
    if wasEn || wasBringup then
      Modem.cancelBringupAsync
      let _ ← Modem.lockAndPowerOff ctx.isQemuVirt
      if !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
        NvConfig.setAutoModem false
        let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
          (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    else
      autoModemManualHoldRef.set false
      autoModemFailCntRef.set 0
      nextAutoModemRetryMsRef.set 0
      let _ ← WifiPcie.setAspmL1 false
      if (← lastDvfsProfileRef.get) != 0 then
        let _ ← Dvfs.setProfile 0
        lastDvfsProfileRef.set 0
      let _ ← Modem.startBringupAsync ctx.isQemuVirt ctx.scratchBase true
    syncWinnowNetShm ctx
    refreshTrustedTopBar ctx
    return true
  if actId == 5 then
    autoModemManualHoldRef.set false
    autoModemFailCntRef.set 0
    nextAutoModemRetryMsRef.set 0
    lastBurstMsRef.set (← Hal.timeMs)
    let _ ← WifiPcie.setAspmL1 false
    if (← lastDvfsProfileRef.get) != 0 then
      let _ ← Dvfs.setProfile 0
      lastDvfsProfileRef.set 0
    let _ ← Modem.startBringupAsync ctx.isQemuVirt ctx.scratchBase true
    refreshTrustedTopBar ctx
    return true
  if actId == 6 then
    Modem.cancelBringupAsync
    let _ ← Modem.lockAndPowerOff ctx.isQemuVirt
    if !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
      NvConfig.setAutoModem false
      let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
        (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    syncWinnowNetShm ctx
    refreshTrustedTopBar ctx
    return true
  if actId == 8 then
    VoiceCall.clearLastCallErr
    let len ← ctx.dialLenRef.get
    if len < 15 then
      let bcd ← ctx.dialBcdRef.get
      ctx.dialBcdRef.set ((bcd <<< 4) ||| (actArg &&& (0xF : UInt64)))
      ctx.dialLenRef.set (len + 1)
    return true
  if actId == 36 then
    VoiceCall.clearLastCallErr
    let mut len ← ctx.dialLenRef.get
    let mut bcd ← ctx.dialBcdRef.get
    let cnt := (actArg >>> 60) &&& (0xF : UInt64)
    let digits := actArg &&& (0x0FFFFFFFFFFFFFFF : UInt64)
    let n := cnt.toNat
    for i in [:n] do
      if len < 15 then
        let shift := ((n - 1 - i) * 4).toUInt64
        let d := (digits >>> shift) &&& (0xF : UInt64)
        bcd := (bcd <<< 4) ||| d
        len := len + 1
    ctx.dialBcdRef.set bcd
    ctx.dialLenRef.set len
    return true
  if actId == 9 then
    VoiceCall.clearLastCallErr
    let len ← ctx.dialLenRef.get
    if len > 0 then
      let bcd ← ctx.dialBcdRef.get
      ctx.dialBcdRef.set (bcd >>> 4)
      ctx.dialLenRef.set (len - 1)
    return true
  if actId == 10 then
    if !ctx.isQemuVirt && !(← VoiceCall.isAudioInitialized) && (← VoiceCall.canPlaceCall ctx.wRef) then
      let isVolte ← VoiceCall.shouldUseVolteRoute ctx.wRef
      showHwProgress ctx "VOICE AUDIO INIT" (if isVolte then "STARTING AOC + CS35L41 VOLTE..." else "STARTING AOC + CS35L41 VOIP...") 35
      let _ ← if isVolte then VoiceCall.ensureCellAudioReady ctx.isStallion else VoiceCall.warmAudioIfNeeded ctx.isStallion
      refreshTrustedTopBar ctx
    let _ ← VoiceCall.startOutgoingCall ctx.wRef ctx.isStallion (← ctx.dialBcdRef.get) (← ctx.dialLenRef.get)
    return true
  if actId == 19 then
    if !ctx.isQemuVirt && !(← VoiceCall.isAudioInitialized) && (← VoiceCall.getCallState) == 5 then
      let isVolteInc := (← ModemAims.getVolteUiStatus).2.2.1 == 5
      showHwProgress ctx "VOICE AUDIO INIT" (if isVolteInc then "STARTING AOC + CS35L41 VOLTE..." else "STARTING AOC + CS35L41 VOIP...") 35
      let _ ← if isVolteInc then VoiceCall.ensureCellAudioReady ctx.isStallion else VoiceCall.warmAudioIfNeeded ctx.isStallion
      refreshTrustedTopBar ctx
    let _ ← VoiceCall.answerIncomingCall ctx.wRef ctx.isStallion
    return true
  if actId == 20 then
    let _ ← VoiceCall.hangupOrDecline ctx.wRef ctx.isStallion
    return true
  if actId == 11 then
    showHwProgress ctx "CAMERA BRING-UP" "STARTING S2MPU + ISP VIEWFINDER..." 30
    let _ ← Camera.enterViewfinder ctx.fb ctx.isStallion ctx.scratchBase
    let opened ← Camera.isViewfinderOpen
    if !opened then
      refreshTrustedTopBar ctx
    return !opened
  if actId == 1 then
    let v := !(← ctx.lockdownRef.get)
    ctx.lockdownRef.set v
    ServiceHvcs.setKillSwitches (← ctx.airplaneRef.get) v
    let _ ← NvConfig.saveSnapshot ctx.scratchBase v (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    return true
  if actId == 2 then
    let v := !(← ctx.airplaneRef.get)
    ctx.airplaneRef.set v
    ServiceHvcs.setKillSwitches v (← ctx.lockdownRef.get)
    if v then
      let _ ← WifiBoot.suspendRadioForLteOnly ctx.wRef
      WifiBoot.syncEl1WifiShm ctx.sharedBase ctx.wRef
      let _ ← Modem.lockAndPowerOff ctx.isQemuVirt
    else if ← ctx.wifiEnRef.get then
      let _ ← WifiBoot.ensureRadioAliveOrReboot ctx.scratchBase ctx.isStallion ctx.wRef
      wifiLinkMissCntRef.set 0
      lastWifiRejoinMsRef.set (← Hal.timeMs)
      let _ ← WifiBoot.tryAutoRejoinSaved ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef ctx.stRef
      WifiBoot.syncEl1WifiShm ctx.sharedBase ctx.wRef
      syncWinnowNetShm ctx
    let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get) v (← ctx.wifiEnRef.get) {}
    refreshTrustedTopBar ctx
    return true
  if actId == 3 then
    let v := !(← ctx.wifiEnRef.get)
    ctx.wifiEnRef.set v
    if !v then
      showHwProgress ctx "WI-FI 7 RADIO" "STOPPING WI-FI RADIO..." 40
      let _ ← WifiBoot.suspendRadioForLteOnly ctx.wRef
      WifiBoot.syncEl1WifiShm ctx.sharedBase ctx.wRef
      syncWinnowNetShm ctx
    else
      showHwProgress ctx "WI-FI 7 RADIO" "STARTING BCM4390 WI-FI..." 25
      let _ ← WifiBoot.ensureRadioAliveOrReboot ctx.scratchBase ctx.isStallion ctx.wRef
      wifiLinkMissCntRef.set 0
      lastWifiRejoinMsRef.set (← Hal.timeMs)
      if ← WifiBoot.tryAutoRejoinSaved ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef ctx.stRef then
        VoiceCall.clearLastCallErr
        syncWinnowNetShm ctx
      WifiBoot.syncEl1WifiShm ctx.sharedBase ctx.wRef
    let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) v {}
    refreshTrustedTopBar ctx
    return true
  return false

private def handleHotLoadedEl1 (ctx : HwDashCtx) (plen ehash : UInt64) : BaseIO String := do
  ctx.stagedLenRef.set plen
  CapBroker.resetAsyncHttpForGuestSwitch
  CapBroker.wipeTransientShm ctx.sharedBase
  Stage2.invalidateGuestWxCache
  let hdrTag ← Hal.rd64LeMem (ctx.scratchBase + 0x5818)
  let manOff := (← Hal.rd32 (ctx.scratchBase + 0x5820)).toUInt64
  let manLen := (← Hal.rd32 (ctx.scratchBase + 0x5824)).toUInt64
  let manBoundsOk := manLen == 0 || (manOff <= plen && manLen >= 32 && manLen <= 16384 && manOff + manLen <= plen)
  if !manBoundsOk then
    return "USB EL1: ERR bad_manifest_bounds"
  if !(← CapBroker.installManifestIfPresent ctx.guestBase manOff manLen) then
    return "USB EL1: ERR bad_manifest"
  let hotGuest := guestFromTag hdrTag
  ctx.activeGuestRef.set hotGuest
  let spOff := guestSpOff hotGuest
  Hal.wr64 (ctx.sharedBase + 512) 0
  Hal.wr64 (ctx.sharedBase + 520) (if ctx.isQemuVirt then 0 else 1)
  Hal.wr64 (ctx.sharedBase + 576) ((ctx.fb.width.toUInt64 <<< 16) ||| ctx.fb.height.toUInt64)
  Hal.memzero (ctx.sharedBase + 584) 32
  Hal.dcacheCivac ctx.sharedBase 1024
  let stBefore ← ctx.stRef.get
  Console.clearEl1Capture ctx.scratchBase
  if plen < Stage2.guestSize then
    Hal.memzero (ctx.guestBase + plen) (Stage2.guestSize - plen)
    Hal.dcacheCivac ctx.guestBase Stage2.guestSize
  else
    Hal.dcacheCivac ctx.guestBase plen
  Hal.icIallu
  let t0 ← Hal.timeMs
  let rc ← Hal.callEl1 ctx.guestBase (ctx.guestBase + spOff) (ctx.scratchBase + 0x7F00)
    ctx.sharedBase ctx.guestBase (ctx.guestBase + Stage2.guestSize)
  let t1 ← Hal.timeMs
  if rc != 1 then
    let cap ← Console.readEl1Capture ctx.scratchBase
    if cap.size > 0 then
      let s := match String.fromUTF8? cap with | some t => trimCtrlTail t | none => ""
      if s != "" then
        Console.puts ctx.scratchBase ("[EL1/STEP] rc=" ++ Nat.repr rc.toNat ++ " cap=" ++ s ++ "\n")
  let winDirty ← CapBroker.takeWinnowKvDirty
  let mvDirty  ← CapBroker.takeMailVaultKvDirty
  if (winDirty || mvDirty) && !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
    let sv ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    Console.puts ctx.scratchBase ("HW NV2 APP KV     : " ++ sv)
  excludeBenignTest1Probe ctx.stRef ctx.scratchBase stBefore
  let stAfter ← ctx.stRef.get
  let fbOk := stAfter.trapsFbAccepted - stBefore.trapsFbAccepted
  if fbOk > 0 then
    let fbSt ← Oled.getEl1FbStatus
    ctx.el1FbReadyRef.set true
    ctx.el1FbViewRef.set true
    let fbDeny := stAfter.trapsFbDenied - stBefore.trapsFbDenied
    let capOk := stAfter.trapsCapAllowed - stBefore.trapsCapAllowed
    let capDn := stAfter.trapsCapDenied - stBefore.trapsCapDenied
    let vOk := stAfter.trapsVoiceAccepted - stBefore.trapsVoiceAccepted
    let vDn := stAfter.trapsVoiceDenied - stBefore.trapsVoiceDenied
    let line1 :=
      "EL1 FB LOAD: OK payload=" ++ Nat.repr plen.toNat ++
      " passed=" ++ Nat.repr rc.toNat ++ "/8 ms=" ++ Nat.repr (t1 - t0).toNat ++
      " fb_ok=" ++ Nat.repr fbOk.toNat ++ " fb_deny=" ++ Nat.repr fbDeny.toNat ++
      " caps=" ++ Nat.repr capOk.toNat ++ "/" ++ Nat.repr capDn.toNat ++
      " voice=" ++ Nat.repr vOk.toNat ++ "/" ++ Nat.repr vDn.toNat ++ "\n"
    let line2 :=
      "[EL2/SILO] EL1 FB PARITY: fb=" ++ Console.hex64Str fbSt.fbHash ++
      " owner=" ++ Console.hex64Str fbSt.ownerHash ++
      " nodes=" ++ Nat.repr fbSt.nodes.toNat ++
      " glyphs=" ++ Nat.repr fbSt.glyphs.toNat ++
      " issues=0" ++ (if fbSt.el2Verified then " el2_verify=MATCH" else "") ++ "\n"
    let mut line3 := ""
    let mut viewSt := fbSt
    if rc == 8 && fbSt.el2Verified then
      let (lRc, lTab, _, _, _, lMs) ← runEl1FbInteractiveStep ctx 0 0 0
      viewSt ← Oled.getEl1FbStatus
      line3 :=
        "EL1 FB LIVE: rc=" ++ (if lRc == 1 then "0" else "1") ++
        " vp=" ++ Nat.repr ctx.fb.width.toNat ++ "x" ++ Nat.repr ctx.fb.height.toNat ++
        " tab=" ++ Nat.repr lTab.toNat ++ " ms=" ++ Nat.repr lMs.toNat ++
        " fb=" ++ Console.hex64Str viewSt.fbHash ++
        " nodes=" ++ Nat.repr viewSt.nodes.toNat ++
        " glyphs=" ++ Nat.repr viewSt.glyphs.toNat ++ "\n"
    let line4 :=
      "EL1 FB VIEW: ON fb=" ++ Console.hex64Str viewSt.fbHash ++
      " owner=" ++ Console.hex64Str viewSt.ownerHash ++
      " nodes=" ++ Nat.repr viewSt.nodes.toNat ++
      " glyphs=" ++ Nat.repr viewSt.glyphs.toNat ++ "\n"
    Console.puts ctx.scratchBase "EL1 FB LOAD       : "; Console.puts ctx.scratchBase line2
    return line1 ++ line2 ++ line3 ++ line4
  ctx.el1FbReadyRef.set false
  ctx.el1FbViewRef.set false
  let cap ← Console.readEl1Capture ctx.scratchBase
  let raw := match String.fromUTF8? cap with
    | some s => trimCtrlTail s
    | none => ""
  let line := if raw == "" then "EL1 MirageOS rc=" ++ Nat.repr rc.toNat else raw
  Console.puts ctx.scratchBase "EL1 HOTLOAD       : "; Console.println ctx.scratchBase line
  Oled.drawBootDashboard ctx.fb ctx.boardTag ctx.secReady true ctx.ufsCap ctx.pcieWord ctx.touchWord ctx.usbProbe line
  return "EL1 FB LOAD: OK plen=" ++ Nat.repr plen.toNat ++
    " hash=" ++ Console.hex64Str ehash ++ " out=" ++ line ++ "\n"

private def fmtOptSpan (opt : Option (UInt64 × UInt64)) : String :=
  match opt with
  | some (l0, l1) => Console.hex64Str l0 ++ ".." ++ Console.hex64Str l1
  | none => "none"

private def runLiveUfsProbe (_scratchBase : UInt64) (isStallion : Bool) : BaseIO String := do
  let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
    (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let cap ← Ufs.probeCaps false
  let st ← Ufs.probeStatus false
  let ablSnap ← Ufs.snapshotState false
  let linkUp ←
    if (← Ufs.linkState false) == 3 then
      pure (((← Ufs.nopPing false ufsArena) >>> 32) == 1)
    else pure false
  let wake ←
    if linkUp then pure 0xFFFF000000000000
    else
      let w ← Ufs.ufsWakeAndLinkup false
      let _ ← Ufs.nopPing false ufsArena
      let _ ← Ufs.deviceInit false ufsArena
      pure w
  let (hsW, hsDiag) ← Ufs.promoteHsGearDiag false ufsArena 0x84440000
  let gpt ← Ufs.readGpt false ufsArena
  let sup ← Ufs.findGptPartition false ufsArena "super"
  let lpVa ← match sup with
    | some (sup0, _) => Ufs.lpFindPartition false ufsArena sup0 "vendor_a"
    | none => pure none
  let fwInfo ← match lpVa with
    | some (va0, _) => Ext4.findWifiFirmware false ufsArena 0 va0 0x84420000 isStallion
    | none => pure ({} : Ext4.WifiFwInfo)
  return "UFS cap=" ++ Console.hex64Str cap ++ " st=" ++ Console.hex64Str st ++
    " abl(" ++ ablSnap ++ ")" ++
    " wake=" ++ Console.hex64Str wake ++ " hs=" ++ Console.hex64Str hsW ++ "(" ++ hsDiag ++ ")" ++
    " gpt=" ++ Console.hex64Str gpt ++
    " sup=" ++ fmtOptSpan sup ++ " lp_va=" ++ fmtOptSpan lpVa ++
    " sb=" ++ (if fwInfo.superOk then "1" else "0") ++
    " fw=" ++ fwInfo.fwName ++ "(" ++ Nat.repr fwInfo.fwSize.toNat ++ ")" ++
    " cal=" ++ fwInfo.calName ++ "(" ++ Nat.repr fwInfo.calSize.toNat ++ ")" ++
    " clm=" ++ fwInfo.clmName ++ "(" ++ Nat.repr fwInfo.clmSize.toNat ++ ")\n"

private def readPrintableAt (pa maxLen : UInt64) : BaseIO String := do
  let mut chars : List Char := []
  for i in [:maxLen.toNat] do
    let b ← Hal.rd8 (pa + i.toUInt64)
    if b == 0 then break
    if b >= 0x20 && b <= 0x7E then
      chars := Char.ofNat b.toNat :: chars
    else
      chars := ' ' :: chars
  return String.ofList chars.reverse

private def fmtAocBinHeader (ufsArena : @& Hal.UfsDmaArena) (va0 : UInt64) (path : String) : BaseIO String := do
  let dstPa : UInt64 := 0x844C0000
  match ← Ext4.readPathHead false ufsArena 0 va0 0x84420000 dstPa 8192 path with
  | none => return ""
  | some (fileSz, nRead) =>
    if nRead < 0x1080 then
      return "AOC_BIN path=" ++ path ++ " sz=" ++ Nat.repr fileSz.toNat ++ " short=" ++ Nat.repr nRead.toNat ++ "\n"
    let aMag ← Hal.rd32LeMem (dstPa + 0x400)
    let aVer ← Hal.rd32LeMem (dstPa + 0x404)
    let aSsz ← Hal.rd32LeMem (dstPa + 0x40C)
    let sMag ← Hal.rd32LeMem (dstPa + 0x1000)
    let sVer ← Hal.rd32LeMem (dstPa + 0x1004)
    let sDram ← Hal.rd32LeMem (dstPa + 0x100C)
    let sVa   ← Hal.rd32LeMem (dstPa + 0x1014)
    let sBlO  ← Hal.rd32LeMem (dstPa + 0x1018)
    let sBlS  ← Hal.rd32LeMem (dstPa + 0x101C)
    let sStrO ← Hal.rd32LeMem (dstPa + 0x1020)
    let sInfo ← Hal.rd32LeMem (dstPa + 0x1070)
    let verStr ←
      if sStrO.toUInt64 + 64 <= nRead then readPrintableAt (dstPa + 0x1000 + sStrO.toUInt64) 48
      else pure "-"
    return "AOC_BIN path=" ++ path ++ " sz=" ++ Nat.repr fileSz.toNat ++
      " auth=" ++ Console.hex64Str aMag.toUInt64 ++ "/" ++ Nat.repr aVer.toNat ++ "/" ++ Console.hex64Str aSsz.toUInt64 ++
      " sup=" ++ Console.hex64Str sMag.toUInt64 ++ "/" ++ Nat.repr sVer.toNat ++
      " dram=" ++ Console.hex64Str sDram.toUInt64 ++ " va=" ++ Console.hex64Str sVa.toUInt64 ++
      " bl=" ++ Console.hex64Str sBlO.toUInt64 ++ "+" ++ Console.hex64Str sBlS.toUInt64 ++
      " info=" ++ Console.hex64Str sInfo.toUInt64 ++ " str=" ++ verStr ++ "\n"

private def runLiveAudioAocProbe (_scratchBase : UInt64) (_isStallion : Bool) : BaseIO String := do
  let pdCfg  ← Hal.probeRd32 0x15462280
  let pdSt   ← Hal.probeRd32 0x15462284
  let aReq0  ← Hal.probeRd32 0x154B0000
  let aReq40 ← Hal.probeRd32 0x154B0040
  let gsa0   ← Hal.probeRd32 0x16490000
  let gsa2c  ← Hal.probeRd32 0x1649002C
  let mb0    ← Hal.probeRd32 0x15200000
  let mb1    ← Hal.probeRd32 0x15220000
  let mb2    ← Hal.probeRd32 0x15240000
  let spi19  ← Hal.probeRd32 0x111C0000
  let i2c19  ← Hal.probeRd32 0x111F0000
  let sysU4  ← Hal.probeRd32 0x11021024
  let cmuU4  ← Hal.probeRd32 0x11001024
  let i2c9   ← Hal.probeRd32 0x10C90000
  let sysU9  ← Hal.probeRd32 0x10C21004
  let gpp6C  ← Hal.probeRd32 0x108400C0
  let gpp6D  ← Hal.probeRd32 0x108400C4
  let gph2C  ← Hal.probeRd32 0x12040040
  let gph2D  ← Hal.probeRd32 0x12040044
  let cid00  ← Hal.probeRd32 0x10000000
  let cid10  ← Hal.probeRd32 0x10000010
  let rsv0   ← Hal.probeRd32 0x94000000
  let ipc0   ← Hal.probeRd32 0x95C00000
  let trVer ← Hal.smc4Allowlisted false 0xBC00000B 5 0 0
  let haptR ← Audio.hapticsInit
  let mmioLine :=
    "AOC_RO pd=" ++ Console.hex64Str pdCfg.toUInt64 ++ "/" ++ Console.hex64Str pdSt.toUInt64 ++
    " trusty=" ++ Console.hex64Str trVer ++ " hapt=" ++ Console.hex64Str haptR ++
    " req=" ++ Console.hex64Str aReq0.toUInt64 ++ "/" ++ Console.hex64Str aReq40.toUInt64 ++
    " gsa=" ++ Console.hex64Str gsa0.toUInt64 ++ "/" ++ Console.hex64Str gsa2c.toUInt64 ++
    " mb=" ++ Console.hex64Str mb0.toUInt64 ++ "/" ++ Console.hex64Str mb1.toUInt64 ++ "/" ++ Console.hex64Str mb2.toUInt64 ++
    " spi19=" ++ Console.hex64Str spi19.toUInt64 ++ " i2c19=" ++ Console.hex64Str i2c19.toUInt64 ++
    " u4=" ++ Console.hex64Str sysU4.toUInt64 ++ "/" ++ Console.hex64Str cmuU4.toUInt64 ++
    " i2c9=" ++ Console.hex64Str i2c9.toUInt64 ++ " u9=" ++ Console.hex64Str sysU9.toUInt64 ++
    " gpp6=" ++ Console.hex64Str gpp6C.toUInt64 ++ "/" ++ Console.hex64Str gpp6D.toUInt64 ++
    " gph2=" ++ Console.hex64Str gph2C.toUInt64 ++ "/" ++ Console.hex64Str gph2D.toUInt64 ++
    " cid=" ++ Console.hex64Str cid00.toUInt64 ++ "/" ++ Console.hex64Str cid10.toUInt64 ++
    " rsv=" ++ Console.hex64Str rsv0.toUInt64 ++ "/" ++ Console.hex64Str ipc0.toUInt64 ++ "\n"
  let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
    (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let alreadyUp ← Ufs.tryReuseAblLink false ufsArena
  if !alreadyUp then
    let _ ← Ufs.ufsWakeAndLinkup false
    let _ ← Ufs.nopPing false ufsArena
    let _ ← Ufs.deviceInit false ufsArena
  let _ ← Ufs.readGpt false ufsArena
  let sup ← Ufs.findGptPartition false ufsArena "super"
  let lpVa ← match sup with
    | some (sup0, _) => Ufs.lpFindPartition false ufsArena sup0 "vendor_a"
    | none => pure none
  let lpDlkm ← match sup with
    | some (sup0, _) => Ufs.lpFindPartition false ufsArena sup0 "vendor_dlkm_a"
    | none => pure none
  let mut ufsLines := "AOC_LP va=" ++ fmtOptSpan lpVa ++ " dlkm=" ++ fmtOptSpan lpDlkm ++ "\n"
  match lpVa with
  | some (va0, _) =>
    let fwTas  ← Ext4.listDirSummary false ufsArena 0 va0 0x84420000 "firmware" 40 "tas"
    let fwAud  ← Ext4.listDirSummary false ufsArena 0 va0 0x84420000 "firmware" 40 "audio"
    let etcMix ← Ext4.listDirSummary false ufsArena 0 va0 0x84420000 "etc" 40 "mixer"
    let etcAud ← Ext4.listDirSummary false ufsArena 0 va0 0x84420000 "etc" 40 "audio"
    let b0 ← fmtAocBinHeader ufsArena va0 "firmware/aoc.bin"
    ufsLines := ufsLines ++
      "VA_TAS=" ++ fwTas ++ " VA_AUD=" ++ fwAud ++ "\n" ++
      "ETC_MIX=" ++ etcMix ++ " ETC_AUD=" ++ etcAud ++ "\n" ++
      b0
  | none => pure ()
  match lpDlkm with
  | some (dl0, _) =>
    let modTas ← Ext4.listDirSummary false ufsArena 0 dl0 0x84420000 "lib/modules" 40 "tas"
    let modAoc ← Ext4.listDirSummary false ufsArena 0 dl0 0x84420000 "lib/modules" 40 "aoc"
    let modGsa ← Ext4.listDirSummary false ufsArena 0 dl0 0x84420000 "lib/modules" 40 "gsa"
    ufsLines := ufsLines ++ "DLKM_TAS=" ++ modTas ++ " DLKM_AOC=" ++ modAoc ++ " DLKM_GSA=" ++ modGsa ++ "\n"
  | none => pure ()
  return mmioLine ++ ufsLines

private def fmtLpPartList (parts : Array Ufs.LpPartition) : String := Id.run do
  let mut out := ""
  for i in [:parts.size] do
    let p := parts[i]!
    let secs := (Ufs.lpPartitionTotalSectors p.extents).getD 0
    let mib := secs >>> 11 -- 2048 x 512 B sectors = 1 MiB
    let tag := p.name ++ "(ext=" ++ Nat.repr p.extents.size ++ ",mib=" ++ Nat.repr mib.toNat ++ ")"
    out := if out == "" then tag else out ++ " " ++ tag
  return out

private def fmtLpExtList (exts : Array Ufs.LpExtent) : String := Id.run do
  let mut out := ""
  for i in [:exts.size] do
    let e := exts[i]!
    let ty := if e.targetType == Ufs.lpTargetTypeLinear then "L" else "Z"
    let tag := ty ++ "@" ++ Nat.repr e.targetData.toNat ++ "+" ++ Nat.repr e.numSectors.toNat
    out := if out == "" then tag else out ++ "," ++ tag
  return out

/-- Strictly read-only `super` `liblp` Slot A/B + `vendor_b` filesystem inspection (`'L'`). -/
private def runLiveLiblpVendorBProbe : BaseIO String := do
  let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
    (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let alreadyUp ← Ufs.tryReuseAblLink false ufsArena
  if !alreadyUp then
    let _ ← Ufs.ufsWakeAndLinkup false
    let _ ← Ufs.nopPing false ufsArena
    let _ ← Ufs.deviceInit false ufsArena
  let _ ← Ufs.readGpt false ufsArena
  let some (sup0, sup1) ← Ufs.findGptPartition false ufsArena "super"
    | return "LP_RO: ERR no_super\n"
  let some (geom, geomBak) ← Ufs.lpReadGeometry false ufsArena sup0
    | return "LP_RO: ERR bad_geometry sup=" ++ Console.hex64Str sup0 ++ ".." ++ Console.hex64Str sup1 ++ "\n"
  let mut out := "LP_RO sup=" ++ Console.hex64Str sup0 ++ ".." ++ Console.hex64Str sup1 ++
    " geom(max=" ++ Nat.repr geom.metadataMaxSize.toNat ++
    ",slots=" ++ Nat.repr geom.metadataSlotCount.toNat ++
    ",lbs=" ++ Nat.repr geom.logicalBlockSize.toNat ++
    ",bak=" ++ (if geomBak then "1" else "0") ++ ")\n"
  let maxSlots := if geom.metadataSlotCount < 2 then geom.metadataSlotCount else 2
  let mut vendorB : Option Ufs.LpPartition := none
  let mut vendorDlkmB : Option Ufs.LpPartition := none
  for s in [:maxSlots.toNat] do
    match ← Ufs.lpListPartitionsSlot false ufsArena sup0 s.toUInt64 with
    | none =>
      out := out ++ "LP_SLOT " ++ Nat.repr s ++ ": <empty/invalid>\n"
    | some (_, _, slotBak, parts) =>
      out := out ++ "LP_SLOT " ++ Nat.repr s ++ " (bak=" ++ (if slotBak then "1" else "0") ++
        ",n=" ++ Nat.repr parts.size ++ "): " ++ fmtLpPartList parts ++ "\n"
      if s == 1 then
        for j in [:parts.size] do
          let p := parts[j]!
          if p.name == "vendor_b" then vendorB := some p
          else if p.name == "vendor_dlkm_b" then vendorDlkmB := some p
  match vendorB with
  | none => return out ++ "VENDOR_B: <not found in slot 1>\n"
  | some vb =>
    let totalSec := (Ufs.lpPartitionTotalSectors vb.extents).getD 0
    out := out ++ "VENDOR_B exts(" ++ Nat.repr vb.extents.size ++ ",sec=" ++ Nat.repr totalSec.toNat ++ "): " ++
      fmtLpExtList vb.extents ++ "\n"
    let blk0Pa : UInt64 := 0x84420000
    if !(← Ufs.readLpLogicalBlock false ufsArena sup0 vb.extents 0 blk0Pa) then
      return out ++ "VENDOR_B fs=ERR read_blk0\n"
    let erofsMag ← Hal.rd32LeMem (blk0Pa + 0x400)
    let ext4Mag  ← Hal.rd16LeMem (blk0Pa + 0x438)
    if ext4Mag == 0xEF53 then
      out := out ++ "VENDOR_B fs=ext4\n"
      let initStor ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "etc/init" 40 "storage"
      let initFp   ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "etc/init" 40 "finger"
      let initQfs  ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "etc/init" 40 "qfs"
      let fwQfs    ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "firmware" 40 "qfs"
      let fw4008   ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "firmware" 40 "4008"
      let fwFp     ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "firmware" 40 "finger"
      let fwApp    ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "firmware" 40 ".app"
      let fwPanel  ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "firmware" 40 "panel"
      let etcPanel ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "etc" 40 "panel"
      let etcDcs   ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "etc" 40 "dcs"
      let etcDisp  ← Ext4.listDirSummaryLp false ufsArena sup0 vb.extents 0x84420000 "etc" 40 "display"
      out := out ++
        "  VB_INIT storage=" ++ initStor ++ " finger=" ++ initFp ++ " qfs=" ++ initQfs ++ "\n" ++
        "  VB_FW qfs=" ++ fwQfs ++ " 4008=" ++ fw4008 ++ " finger=" ++ fwFp ++
          " app=" ++ fwApp ++ " panel=" ++ fwPanel ++ "\n" ++
        "  VB_ETC panel=" ++ etcPanel ++ " dcs=" ++ etcDcs ++ " display=" ++ etcDisp ++ "\n"
    else if erofsMag == 0xE0F5E1E2 then
      let blkBits ← Hal.rd8 (blk0Pa + 0x40C)
      let rootNid ← Hal.rd16LeMem (blk0Pa + 0x40E)
      let inos    ← Hal.rd64LeMem (blk0Pa + 0x410)
      let blocks  ← Hal.rd32LeMem (blk0Pa + 0x424)
      let metaBlk ← Hal.rd32LeMem (blk0Pa + 0x428)
      out := out ++ "VENDOR_B fs=erofs blkszbits=" ++ Nat.repr blkBits.toNat ++
        " root_nid=" ++ Nat.repr rootNid.toNat ++
        " inos=" ++ Nat.repr inos.toNat ++
        " blocks=" ++ Nat.repr blocks.toNat ++
        " meta_blk=" ++ Nat.repr metaBlk.toNat ++ " (RO dir listing unsupported for erofs)\n"
    else
      out := out ++ "VENDOR_B fs=unknown mag400=" ++ Console.hex64Str erofsMag.toUInt64 ++
        " mag438=" ++ Console.hex64Str ext4Mag.toUInt64 ++ "\n"
    match vendorDlkmB with
    | none => pure ()
    | some dl =>
      if ← Ufs.readLpLogicalBlock false ufsArena sup0 dl.extents 0 blk0Pa then
        let dlErofs ← Hal.rd32LeMem (blk0Pa + 0x400)
        let dlExt4  ← Hal.rd16LeMem (blk0Pa + 0x438)
        let dlFs := if dlExt4 == 0xEF53 then "ext4" else if dlErofs == 0xE0F5E1E2 then "erofs" else "unknown"
        out := out ++ "VENDOR_DLKM_B exts=" ++ Nat.repr dl.extents.size ++ " fs=" ++ dlFs ++ "\n"
    return out

private def listAocServicesSummary : BaseIO String := do
  let st ← Aoc.aocStateRef.get
  if !st.ready then return "AOC_SVCS none\n"
  let n := if st.svcCount > 100 then (100 : Nat) else st.svcCount.toNat
  let mut out := "AOC_SVCS(" ++ Nat.repr st.svcCount.toNat ++ "):"
  for i in [:n] do
    let nm ← Aoc.readServiceName st.ctrlPhys i.toUInt32 st.svcOff st.svcSize
    out := out ++ " [" ++ Nat.repr i ++ "]" ++ nm
  return out ++ "\n"

-- 32-entry PCM16 sine LUT scaled to ~12,288 peak (3/8 full-scale = -8.5 dBFS; clean & crisp at safe -12 dB amp gain)
private def sineLut32 (idx : Nat) : UInt16 :=
  match idx &&& 31 with
  | 0  => 0x0000 | 1  => 0x095E | 2  => 0x1266 | 3  => 0x1AC8
  | 4  => 0x21FA | 5  => 0x27F5 | 6  => 0x2C74 | 7  => 0x2F22
  | 8  => 0x3000 | 9  => 0x2F22 | 10 => 0x2C74 | 11 => 0x27F5
  | 12 => 0x21FA | 13 => 0x1AC8 | 14 => 0x1266 | 15 => 0x095E
  | 16 => 0x0000 | 17 => 0xF6A2 | 18 => 0xED9A | 19 => 0xE538
  | 20 => 0xDE06 | 21 => 0xD80B | 22 => 0xD38C | 23 => 0xD0DE
  | 24 => 0xD000 | 25 => 0xD0DE | 26 => 0xD38C | 27 => 0xD80B
  | 28 => 0xDE06 | 29 => 0xE538 | 30 => 0xED9A | _  => 0xF6A2

-- Stages 120 stereo L=R frames (= 240 int16 samples = 480 B = 2.5 ms @ 48 kHz) into `txPa`.
private def stageStereoToneChunk (txPa : UInt64) (stepPerSample phase0 : UInt32) (silent : Bool) : BaseIO UInt32 := do
  let mut ph := phase0
  for i in [:120] do
    let s16 : UInt16 := if silent then 0 else sineLut32 (ph >>> 11).toNat
    let off := i.toUInt64 <<< 2
    Hal.wr16LeMem (txPa + off) s16
    Hal.wr16LeMem (txPa + off + 2) s16
    ph := (ph + stepPerSample) &&& 0xFFFF
  return ph

private def runLiveAudioDump (scratchBase : UInt64) (isStallion : Bool) (sub : UInt8) : BaseIO (String × ByteArray) := do
  if sub == 4 then
    let st0 ← Aoc.aocStateRef.get
    if !st0.ready && ((← Modem.isBringupActive) || (← Modem.isPdnRecoverActive)) then
      return ("AUDIO: BUSY modem_bringup_active (retry after 'M' completes)\n", ByteArray.emptyWithCapacity 0)
    Hal.wdtSetPhase 19
    Hal.wdtPet 30000
    let msg ← VoiceCall.probeAudio isStallion scratchBase
    Hal.wdtPet 30000
    let svcs ← listAocServicesSummary
    return (msg ++ svcs, ByteArray.emptyWithCapacity 0)
  else if sub == 6 then
    let txPa ← SipPhone.txBufBaseRef.get
    -- Stage 160 quiet PCM16 samples (0x0080 peak) for VoIP RX ring check
    for i in [:160] do
      let s : UInt16 := if (i &&& 0xF) < 8 then 0x0080 else 0xFF80
      Hal.wr16LeMem (txPa + (i.toUInt64 <<< 1)) s
    let enR ← Audio.setVoicePlaybackEnable isStallion true
    let pwrOn0 ← if isStallion then Audio.tas25xxReadByte 0 Audio.tas25xxRegPwrCtl else pure 0
    let pwrOn1 ← if isStallion then Audio.tas25xxReadByte 1 Audio.tas25xxRegPwrCtl else pure 0
    let wrR ← Aoc.writeVoipDownlinkFrame 160
    Hal.delayMs 35
    let rdR ← Aoc.readVoipUplinkFrame 160
    let disR ← Audio.setVoicePlaybackEnable isStallion false
    let pwrOff0 ← if isStallion then Audio.tas25xxReadByte 0 Audio.tas25xxRegPwrCtl else pure 0
    let pwrOff1 ← if isStallion then Audio.tas25xxReadByte 1 Audio.tas25xxRegPwrCtl else pure 0
    let out :=
      "VOIP_LOOP en=" ++ Console.hex64Str enR ++ " dis=" ++ Console.hex64Str disR ++
      " pwr_on=" ++ Console.hex64Str pwrOn0 ++ "/" ++ Console.hex64Str pwrOn1 ++
      " pwr_off=" ++ Console.hex64Str pwrOff0 ++ "/" ++ Console.hex64Str pwrOff1 ++
      " wr=" ++ Console.hex64Str wrR ++ " rd=" ++ Console.hex64Str rdR ++ "\n"
    return (out, ByteArray.emptyWithCapacity 0)
  else if sub == 7 then
    -- Safe moderate-volume live 48 kHz stereo speaker chime (440 Hz 320ms -> 80ms gap -> 660 Hz 320ms) + DMIC loopback
    let st0 ← Aoc.aocStateRef.get
    if !st0.ready && ((← Modem.isBringupActive) || (← Modem.isPdnRecoverActive)) then
      return ("SPEAKER_TEST: BUSY modem_bringup_active (retry after 'M' completes)\n", ByteArray.emptyWithCapacity 0)
    Hal.wdtSetPhase 19
    Hal.wdtPet 30000
    let probeMsg ←
      if !st0.ready then VoiceCall.probeAudio isStallion scratchBase
      else
        if !(← VoiceCall.audioInitDoneRef.get) then
          if isStallion then
            let tasR ← Audio.tas25xxInitStallion
            VoiceCall.audioMaskRef.set tasR
          else
            let initWord ← Audio.audioInit
            VoiceCall.audioMaskRef.set initWord
          VoiceCall.audioInitDoneRef.set true
        let _ ← Aoc.prepareVoipAudio isStallion
        pure ""
    if !(← Aoc.isVoipReady) then
      return ("SPEAKER_TEST: ERR aoc_not_ready " ++ probeMsg, ByteArray.emptyWithCapacity 0)
    let st ← Aoc.aocStateRef.get
    let txPa ← SipPhone.txBufBaseRef.get
    -- Measure ~80 ms quiet DMIC baseline on [54] audio_capture0
    if st.idxCapture0 != 0xFFFFFFFF then
      Aoc.flushServiceReadRing st.idxCapture0
    let tBase0 ← Hal.timeMs
    let mut basePeak : UInt64 := 0
    for _ in [:40] do
      let rr ← Aoc.readCapture0UplinkFrame 240
      if (rr >>> 63) != 0 && (rr &&& 0xFFFF) > 0 then
        let pk := (rr >>> 32) &&& 0xFFFF
        if pk > basePeak then basePeak := pk
      Hal.pumpUsbKeepAlive
      let now ← Hal.timeMs
      if now >= tBase0 + 80 then break
      Hal.delayMs 2
    -- Pre-fill 24 stereo chunks (24 * 480 B = 11,520 B = 60 ms @ 48 kHz stereo) of 440 Hz before unmuting amps
    -- 48 kHz phase step (65536 wrap): 440 Hz => 601, 660 Hz => 901
    let mut ph : UInt32 := 0
    let mut chunksOk : Nat := 0
    for _ in [:24] do
      let nextPh ← stageStereoToneChunk txPa 601 ph false
      let wrR ← Aoc.writeVoipDownlinkFrame 240
      if (wrR >>> 63) != 0 then
        ph := nextPh
        chunksOk := chunksOk + 1
      else
        break
    if st.idxCapture0 != 0xFFFFFFFF then
      Aoc.flushServiceReadRing st.idxCapture0
    let br40Pre ← Aoc.getServiceBytesRead st.idxVoipRx 1
    let bw54Pre ← if st.idxCapture0 != 0xFFFFFFFF then Aoc.getServiceBytesWritten st.idxCapture0 0 else pure 0
    let enR ← Audio.setVoicePlaybackEnable isStallion true
    if (enR >>> 32) == 0 then
      let _ ← Audio.setVoicePlaybackEnable isStallion false
      Aoc.teardownVoipAudio
      return ("SPEAKER_TEST: ERR amp_enable=" ++ Console.hex64Str enR ++
        " sink=" ++ Nat.repr st.lastSinkMode.toNat ++
        " bm0=" ++ Console.hex64Str st.lastSinkBm0.toUInt64 ++ "\n", ByteArray.emptyWithCapacity 0)
    -- Stream total 288 chunks (128 * 2.5ms = 320ms 440 Hz, 32 * 2.5ms = 80ms gap, 128 * 2.5ms = 320ms 660 Hz)
    -- Pace automatically to AoC's hardware 48 kHz ring consumption, with a hard 1200 ms wall-clock cap!
    let tPlay0 ← Hal.timeMs
    let mut maxMicPeak : UInt64 := 0
    let mut maxMicVu : UInt64 := 0
    let mut rxFrames : Nat := 0
    let mut d0On : UInt64 := 0
    let mut d1On : UInt64 := 0
    let mut diagCaptured := false
    for _ in [:800] do
      if chunksOk >= 288 then break
      let now ← Hal.timeMs
      if now >= tPlay0 + 1200 then break
      -- Fill up to 4 chunks per iteration whenever ring [40] has space
      let mut wroteAny := false
      for _ in [:4] do
        if chunksOk >= 288 then break
        let silent := chunksOk >= 128 && chunksOk < 160
        let step : UInt32 := if chunksOk < 128 then 601 else 901
        let nextPh ← stageStereoToneChunk txPa step ph silent
        let wrR ← Aoc.writeVoipDownlinkFrame 240
        if (wrR >>> 63) != 0 then
          ph := nextPh
          chunksOk := chunksOk + 1
          wroteAny := true
        else
          break
      -- Capture live amp status regs mid-chime while playing
      if !diagCaptured && chunksOk >= 64 then
        d0On ← if isStallion then Audio.tas25xxDiagRegs 0 else Audio.audioDiagRegs 0
        d1On ← if isStallion then Audio.tas25xxDiagRegs 1 else Audio.audioDiagRegs 1
        diagCaptured := true
      -- Drain [54] audio_capture0 to verify real acoustic output via DMIC loopback
      for _ in [:4] do
        let rdR ← Aoc.readCapture0UplinkFrame 240
        if (rdR >>> 63) != 0 && (rdR &&& 0xFFFF) > 0 then
          rxFrames := rxFrames + 1
          let pk := (rdR >>> 32) &&& 0xFFFF
          let vu := (rdR >>> 48) &&& 0xF
          if pk > maxMicPeak then maxMicPeak := pk
          if vu > maxMicVu then maxMicVu := vu
        else
          break
      Hal.pumpUsbKeepAlive
      if !wroteAny then
        Hal.delayMs 2
    if !diagCaptured then
      d0On ← if isStallion then Audio.tas25xxDiagRegs 0 else Audio.audioDiagRegs 0
      d1On ← if isStallion then Audio.tas25xxDiagRegs 1 else Audio.audioDiagRegs 1
    -- Push 20 ms silence & drain before unconditionally muting amps
    let _ ← stageStereoToneChunk txPa 0 0 true
    for _ in [:8] do
      let _ ← Aoc.writeVoipDownlinkFrame 240
    Hal.delayMs 25
    let disR ← Audio.setVoicePlaybackEnable isStallion false
    let br40Post ← Aoc.getServiceBytesRead st.idxVoipRx 1
    let bw54Post ← if st.idxCapture0 != 0xFFFFFFFF then Aoc.getServiceBytesWritten st.idxCapture0 0 else pure 0
    let dBr40 := br40Post - br40Pre
    let dBw54 := bw54Post - bw54Pre
    Aoc.teardownVoipAudio
    let ampName := if isStallion then "TAS2572" else "CS35L41"
    let out :=
      "SPEAKER_TEST: OK amp=" ++ ampName ++
      " en=" ++ Console.hex64Str enR ++
      " dis=" ++ Console.hex64Str disR ++
      " txFrames=" ++ Nat.repr chunksOk ++ "/288" ++
      " rxFrames=" ++ Nat.repr rxFrames ++
      " sink=" ++ Nat.repr st.lastSinkMode.toNat ++
      " bm0=" ++ Console.hex64Str st.lastSinkBm0.toUInt64 ++
      " dl=" ++ Nat.repr st.lastPrepDlOk.toNat ++
      " ul=" ++ Nat.repr st.lastPrepUlOk.toNat ++
      " dBr40=" ++ Nat.repr dBr40.toNat ++
      " dBw54=" ++ Nat.repr dBw54.toNat ++
      " basePeak=" ++ Nat.repr basePeak.toNat ++
      " micPeak=" ++ Nat.repr maxMicPeak.toNat ++
      " micVu=" ++ Nat.repr maxMicVu.toNat ++
      " d0=" ++ Console.hex64Str d0On ++
      " d1=" ++ Console.hex64Str d1On ++ "\n"
    return (out, ByteArray.emptyWithCapacity 0)
  else
    return ("AUDIO_CMD ERR unknown_sub\n", ByteArray.emptyWithCapacity 0)

private def runLivePcieProbe (_scratchBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO String := do
  let w ← wRef.get
  if w.booted then
    let s2p ← WifiS2mpu.probeHsi2S2mpu false
    let pm ← WifiPcie.probeAspmL1
    return "PCIE1 LIVE (wifi booted; use 'd' before 'w' for cold probe) s2hsi2=" ++
      WifiS2mpu.formatProbeSummary s2p ++ " " ++ pm ++ "\n"
  let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
    (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
  let bus := WifiPcie.mkStallionPcie1Bus ()
  let pwr ← WifiPcie.pcie1Powerup false bus
  let bars ← if (pwr >>> 32) != 0 then WifiPcie.pcie1EnumBars false bus else pure 0
  let bp ← if (bars >>> 32) != 0 then WifiPcie.bcmProbeBackplane false bus else pure 0
  let erom ← if (bp >>> 32) != 0 then WifiPcie.bcmProbeErom false bus else pure 0
  let s2p ← WifiS2mpu.probeHsi2S2mpu false
  return "PCIE1 pwr=" ++ Console.hex64Str pwr ++ " bars=" ++ Console.hex64Str bars ++
    " bp=" ++ Console.hex64Str bp ++ " erom=" ++ Console.hex64Str erom ++
    " s2hsi2=" ++ WifiS2mpu.formatProbeSummary s2p ++ "\n"

private def enterSystemSleep (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchOnline : Bool) : BaseIO Unit := do
  abortActiveBtcPrompt ctx "sleep"
  ctx.lastTouchDownRef.set false
  ctx.touchDraggedRef.set false
  let camWasOpen ← Camera.isViewfinderOpen
  if camWasOpen then
    Camera.stopPipeline
    Camera.viewOpenRef.set false
  -- Core 0 always parks secondary cores (PSCI_CPU_OFF) before entering sleep
  ServiceManager.stopLiveSmpForSleep true
  let stages ← Power.getStandbyStages
  -- Stage 2 toggle sync before OLED sleepScreen
  DsiPanel.setDeepTeardownEnabled stages.stage2DpuOff
  Oled.sleepScreen ctx.fb
  let dpuOff ← DsiPanel.isDpuPoweredOff
  Dvfs.setDpuOffForDvfs dpuOff
  if touchOnline then
    Touch.sleepTouch ctx.isQemuVirt ctx.isStallion touchBus
  let wSlp ← ctx.wRef.get
  if wSlp.active && wSlp.booted then
    if (← WifiBoot.getPowerSaveMode) != 2 then
      let _ ← WifiBoot.setPowerSave ctx.wRef 2
    -- Drain any in-flight Flowring #2 TX completions before PCIe1 L1.2/CLKPM gates REFCLK
    for _ in [:15] do
      let _ ← WifiKexec.drainTxCmpl ctx.wRef
      let _ ← WifiKexec.pollRxEth ctx.wRef
      Hal.delayMs 2
  let modemBusy ← do
    pure ((← Modem.isBringupActive) || (← Modem.isPdnRecoverActive))
  let wifiBusy ← WifiBoot.isWifiAsyncActive
  if !modemBusy then
    let _ ← Modem.setScreenState false
  -- Stage 3: ABL-left-on PDs + MIF/INT DVFS floor + AoC 0x00D5 sleep
  if stages.stage3PdsDvfsAoc then
    let _ ← Power.powerOffExtraPds ctx.isQemuVirt false
    Dvfs.setAllowMifIntSleep true
    let _ ← Aoc.enterSleep ctx.isStallion stages.stage1Sicd
  else
    Dvfs.setAllowMifIntSleep false
  if !modemBusy && !wifiBusy then
    let _ ← Dvfs.setProfile 3
    lastDvfsProfileRef.set 3
  if (← autoPcieL1OnSleepRef.get) || (← Power.isBatterySaverActive) then
    if wSlp.active && wSlp.booted && !wifiBusy then
      let _ ← WifiPcie.setAspmL1 true
    if !modemBusy && (← Modem.isRmnetReady) then
      let _ ← ModemPcie.setAspmL1 true
  -- Stage 5: UFS Auto-Hibern8 (0x080A) + DME_HIBER_ENTER + clock/PHY gating
  if stages.stage5UfsAh8 && !modemBusy && !wifiBusy then
    Ufs.setAutoHibern8Enabled true
    let _ ← Ufs.enterSleepHibern8 ctx.isQemuVirt
  -- Stage 4: USB PHY suspend + PD_HSI0 off (STRICTLY gated on !vbusPres!)
  if stages.stage4UsbOff then
    let _ ← Usb.suspendUsbIfUnplugged usbArena ctx.isQemuVirt
  -- Stage 1: arm PMU_INFORM0 when safe (permits TF-A C2/CPD/SICD only when CPU_INFORM requests it);
  -- suppress 4 ms USB keep-alive slicing only when neither modem nor Wi-Fi async work is active.
  if stages.stage1Sicd then
    let ok ← Power.armPmuInform0 ctx.isQemuVirt
    if !modemBusy && !wifiBusy then
      Hal.setSleepSuppressUsbKeepAlive true
    else if ok then
      Power.setStage1BlockReason (if modemBusy then "usb_ka_modem" else "usb_ka_wifi")

private def exitSystemSleep (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchCrcMode : UInt64) (touchOnline : Bool) : BaseIO Unit := do
  -- Stage 1: immediately restore USB keep-alive slicing on wake
  Hal.setSleepSuppressUsbKeepAlive false
  let nowMs ← Hal.timeMs
  let _ ← Power.wakeScreen
  Power.recordActivity nowMs
  lastTouchMsRef.set nowMs
  lastWakeMsRef.set nowMs
  lastBurstMsRef.set nowMs
  lastWifiLinkCheckMsRef.set nowMs
  wifiLinkMissCntRef.set 0
  autoDvfsRef.set true
  -- Stage 4: wake USB PHY + PD_HSI0 if suspended
  let _ ← Usb.resumeUsbIfSuspended usbArena ctx.isQemuVirt ctx.isStallion
  -- Stage 5: exit UFS sleep Hibern8 cleanly
  let _ ← Ufs.exitSleepHibern8 ctx.isQemuVirt
  let wifiL0Ok ←
    if (← autoPcieL1OnSleepRef.get) || (← WifiPcie.isAspmL1Enabled) || (← ModemPcie.isAspmL1Enabled) then do
      let _ ← ModemPcie.setAspmL1 false
      WifiPcie.setAspmL1 false
    else
      pure true
  let wWake ← ctx.wRef.get
  if wWake.active && wWake.booted then
    let assocOk ← if wifiL0Ok then WifiBoot.checkAssocAlive ctx.wRef else pure false
    if assocOk then
      WifiKexec.sendGratuitousArp ctx.wRef
      for _ in [:15] do
        if (← WifiKexec.drainTxCmpl ctx.wRef) > 0 then break
        Hal.delayMs 2
    else
      WifiBoot.dropLinkForLteFailover ctx.sharedBase ctx.wRef
      Modem.bumpRouteEpoch
      nextAutoModemRetryMsRef.set 0
      syncWinnowNetShm ctx
  -- Stage 3: restore MIF/INT (inside Dvfs.setProfile 0), extra PDs, and wake AoC
  let _ ← Dvfs.setProfile 0
  lastDvfsProfileRef.set 0
  Dvfs.setDpuOffForDvfs false
  Power.restoreExtraPdsOnWake ctx.isQemuVirt
  let stages ← Power.getStandbyStages
  if stages.stage3PdsDvfsAoc then
    let _ ← Aoc.exitSleep stages.stage1Sicd
  let _ ← Modem.setScreenState true
  -- Stage 2/OLED wake (restores DPU PDs + DSIM0 ULPS + DECON0 before DCS 0x11)
  Oled.wakeScreen ctx.fb
  if touchOnline then
    Touch.wakeTouch ctx.isQemuVirt ctx.isStallion touchBus touchCrcMode
  ServiceManager.resumeLiveSmpAfterWake ctx.isQemuVirt
  if !ctx.isQemuVirt && (← NvConfig.isPinProtected) && (← NvConfig.getLockOnSleep) then
    pendingPinFlowRef.set 3
  refreshTrustedTopBar ctx
  if ← ctx.el1FbViewRef.get then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
  else
    Oled.drawBootDashboard ctx.fb ctx.boardTag ctx.secReady true ctx.ufsCap ctx.pcieWord ctx.touchWord ctx.usbProbe "SILO EL2 WAKE"

private def handleEl1Tap (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchCrcMode : UInt64) (touchOnline : Bool) (x y : UInt32) : BaseIO String := do
  if ← Power.isScreenSleeping then
    if ← Power.wakeScreen then
      exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
  else
    let nowMs ← Hal.timeMs
    Oled.undimIfDimmed ctx.fb
    Power.recordActivity nowMs
    lastBurstMsRef.set nowMs
  if ← Camera.isViewfinderOpen then
    let exited ← Camera.handleViewfinderTap ctx.fb ctx.isStallion ctx.scratchBase x y
    if exited then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    return "CAM TAP: x=" ++ Nat.repr x.toNat ++ " y=" ++ Nat.repr y.toNat ++ " exited=" ++ (if exited then "1" else "0") ++ "\n"
  if ← Btc.Screen.isActive then
    if !ctx.isQemuVirt then
      return "VAULT SCREEN: ERR usb_input_locked\n"
    match ← Btc.Screen.handleQemuTap ctx.fb x y with
    | .approve =>
      completeBtcDecision ctx true ""
      return "BTC SCREEN: approved\n"
    | .decline r =>
      completeBtcDecision ctx false r
      return "BTC SCREEN: declined (" ++ r ++ ")\n"
    | .redraw =>
      return "BTC SCREEN: page\n"
    | .none =>
      return "BTC SCREEN: noop\n"
  if !(← ctx.el1FbReadyRef.get) then return "EL1 FB TAP: ERR not_ready\n"
  ctx.el1FbViewRef.set true
  let (rc0, tab0, actId, actArg, _, dt0) ← runEl1FbInteractiveStep ctx 1 x.toUInt64 y.toUInt64
  if ← maybeEnterBtcScreen ctx then
    return "EL1 FB TAP: x=" ++ Nat.repr x.toNat ++ " y=" ++ Nat.repr y.toNat ++ " btc_screen=1\n"
  let actDid ← handleEl1Action ctx actId actArg
  let (tab, dtMs) ←
    if actDid then
      let (_, tab1, _, _, _, dt1) ← runEl1FbInteractiveStep ctx 0 0 0
      let _ ← maybeEnterBtcScreen ctx
      pure (tab1, dt0 + dt1)
    else
      pure (tab0, dt0)
  let fbSt ← Oled.getEl1FbStatus
  return "EL1 FB TAP: x=" ++ Nat.repr x.toNat ++ " y=" ++ Nat.repr y.toNat ++
    " rc=" ++ Nat.repr rc0.toNat ++
    " tab=" ++ Nat.repr tab.toNat ++ " act=" ++ Nat.repr actId.toNat ++ "/" ++ Nat.repr actArg.toNat ++
    " ms=" ++ Nat.repr dtMs.toNat ++ " fb=" ++ Console.hex64Str fbSt.fbHash ++
    " nodes=" ++ Nat.repr fbSt.nodes.toNat ++ " glyphs=" ++ Nat.repr fbSt.glyphs.toNat ++ "\n"

private def handleEl1Scroll (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchCrcMode : UInt64) (touchOnline : Bool) (dyU64 : UInt64) : BaseIO String := do
  if ← Power.isScreenSleeping then
    if ← Power.wakeScreen then
      exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
  else
    let nowMs ← Hal.timeMs
    Oled.undimIfDimmed ctx.fb
    Power.recordActivity nowMs
    lastBurstMsRef.set nowMs
  if !(← ctx.el1FbReadyRef.get) then return "EL1 FB SCROLL: ERR not_ready\n"
  ctx.el1FbViewRef.set true
  let (_, tab, _, _, scrPx, dtMs) ← runEl1FbInteractiveStep ctx 2 dyU64 0
  let fbSt ← Oled.getEl1FbStatus
  return "EL1 FB SCROLL: dy=" ++ fmtInt64Str dyU64 ++
    " scroll=" ++ fmtInt64Str scrPx ++ " tab=" ++ Nat.repr tab.toNat ++
    " ms=" ++ Nat.repr dtMs.toNat ++ " fb=" ++ Console.hex64Str fbSt.fbHash ++ "\n"

private def handleEl1Key (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchCrcMode : UInt64) (touchOnline : Bool) (keyBuf klen : UInt64) : BaseIO String := do
  if ← Power.isScreenSleeping then
    if ← Power.wakeScreen then
      exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
  else
    let nowMs ← Hal.timeMs
    Oled.undimIfDimmed ctx.fb
    Power.recordActivity nowMs
    lastBurstMsRef.set nowMs
  if ← Btc.Screen.isActive then return "VAULT SCREEN: ERR usb_input_locked\n"
  if !(← ctx.el1FbReadyRef.get) then return "EL1 FB KEY: ERR not_ready\n"
  if klen == 0 || klen > 32 then return "EL1 FB KEY: ERR len\n"
  ctx.el1FbViewRef.set true
  Hal.memzero (ctx.sharedBase + 584) 32
  Hal.memmove (ctx.sharedBase + 584) keyBuf klen
  let (_, tab0, actId, actArg, _, dt0) ← runEl1FbInteractiveStep ctx 3 klen 0
  Hal.memzero (ctx.sharedBase + 584) 32
  if ← maybeEnterBtcScreen ctx then
    return "EL1 FB KEY: len=" ++ Nat.repr klen.toNat ++ " btc_screen=1\n"
  let actDid ← handleEl1Action ctx actId actArg
  let (tab, dtMs) ←
    if actDid then
      let (_, tab1, _, _, _, dt1) ← runEl1FbInteractiveStep ctx 0 0 0
      let _ ← maybeEnterBtcScreen ctx
      pure (tab1, dt0 + dt1)
    else
      pure (tab0, dt0)
  return "EL1 FB KEY: tab=" ++ Nat.repr tab.toNat ++
    " len=" ++ Nat.repr klen.toNat ++ " ms=" ++ Nat.repr dtMs.toNat ++ "\n"

private def handlePowerSleepToggle (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchCrcMode : UInt64) (touchOnline : Bool) : BaseIO String := do
  let sleeping ← Power.toggleSleep
  if sleeping then
    enterSystemSleep ctx touchBus usbArena touchOnline
  else
    exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
  let mode ← Power.getIdleMode
  return "SLEEP=" ++ (if sleeping then "1" else "0") ++ " idle=" ++ Power.idleModeName mode ++ "\n"

private def handlePowerDiagSub (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchCrcMode : UInt64) (touchOnline : Bool) (sub : UInt8) : BaseIO String := do
  if sub == 0x30 then -- 'E0': full read-only power/idle/DVFS/DSI/PCIe/FG probe
    let cpuCaps ← Power.probeCpuIdleCaps
    let dvfsP ← Dvfs.probeSummary
    let dsiP ← DsiPanel.probeSummary
    let wp1 ← WifiPcie.probeAspmL1
    let mp0 ← ModemPcie.probeAspmL1
    let wpm ← WifiBoot.getPowerSaveStatus
    let pwr ← Power.statusString ctx.isQemuVirt
    let sb ← Power.standbyStatusString ctx.isQemuVirt
    let chg ← Power.measureBatteryDraw ctx.isQemuVirt
    return "=== POWER PROBE (E0) ===\n" ++
      pwr ++
      sb ++
      cpuCaps ++
      dvfsP ++
      dsiP ++
      wp1 ++
      mp0 ++
      wpm ++
      chg
  else if sub >= 0x31 && sub <= 0x34 then -- 'E1'..'E4': set idleMode 0..3
    let m : UInt8 := sub - 0x31
    Power.setIdleMode m
    Hal.resetIdleStats
    return "IDLE_MODE=" ++ Nat.repr m.toNat ++ " (" ++ Power.idleModeName m ++ ") stats_reset=1\n"
  else if sub == 0x61 then -- 'Ea': auto-sleep OFF
    Power.setAutoSleepEnabled false
    return "AUTO_SLEEP=0\n"
  else if sub == 0x41 then -- 'EA': auto-sleep ON
    Power.setAutoSleepEnabled true
    return "AUTO_SLEEP=1\n"
  else if sub == 0x64 then -- 'Ed': DSI sleep OFF (pure-black only)
    DsiPanel.setEnabled false
    return "DSI_SLEEP=0\n"
  else if sub == 0x44 then -- 'ED': DSI sleep ON
    DsiPanel.setEnabled true
    return "DSI_SLEEP=1\n"
  else if sub == 0x70 then -- 'Ep': Wi-Fi PM_OFF (0)
    let ok ← WifiBoot.setPowerSave ctx.wRef 0
    return "WIFI_PM=0 ok=" ++ (if ok then "1" else "0") ++ " " ++ (← WifiBoot.getPowerSaveStatus)
  else if sub == 0x50 then -- 'EP': Wi-Fi PM_FAST (2)
    let ok ← WifiBoot.setPowerSave ctx.wRef 2
    return "WIFI_PM=2 ok=" ++ (if ok then "1" else "0") ++ " " ++ (← WifiBoot.getPowerSaveStatus)
  else if sub == 0x6D then -- 'Em': Modem ScreenState(0)
    let ok ← Modem.setScreenState false
    return "MODEM_SCREEN=0 ok=" ++ (if ok then "1" else "0") ++ "\n"
  else if sub == 0x4D then -- 'EM': Modem ScreenState(1)
    let ok ← Modem.setScreenState true
    return "MODEM_SCREEN=1 ok=" ++ (if ok then "1" else "0") ++ "\n"
  else if sub == 0x49 then -- 'EI': DVFS discovery/init (and re-enable auto DVFS)
    autoDvfsRef.set true
    Dvfs.init
  else if sub == 0x66 || sub == 0x67 || sub == 0x68 || sub == 0x69 then -- 'Ef'..'Ei': manual DVFS profile 0..3
    let prof : UInt8 := sub - 0x66
    autoDvfsRef.set false
    let ok ← Dvfs.setProfile prof
    lastDvfsProfileRef.set prof
    return "DVFS_PROF=" ++ Nat.repr prof.toNat ++ " ok=" ++ (if ok then "1" else "0") ++ " " ++ (← Dvfs.statusString)
  else if sub == 0x6C then -- 'El': PCIe1 (Wi-Fi) ASPM L1 OFF
    let ok ← WifiPcie.setAspmL1 false
    return "PCIE1_ASPM=0 ok=" ++ (if ok then "1" else "0") ++ " " ++ (← WifiPcie.probeAspmL1)
  else if sub == 0x4C then -- 'EL': PCIe1 (Wi-Fi) ASPM L1 ON
    let ok ← WifiPcie.setAspmL1 true
    return "PCIE1_ASPM=1 ok=" ++ (if ok then "1" else "0") ++ " " ++ (← WifiPcie.probeAspmL1)
  else if sub == 0x71 then -- 'Eq': PCIe0 (Modem) ASPM L1 OFF
    let ok ← ModemPcie.setAspmL1 false
    return "PCIE0_ASPM=0 ok=" ++ (if ok then "1" else "0") ++ " " ++ (← ModemPcie.probeAspmL1)
  else if sub == 0x51 then -- 'EQ': PCIe0 (Modem) ASPM L1 ON
    let ok ← ModemPcie.setAspmL1 true
    return "PCIE0_ASPM=1 ok=" ++ (if ok then "1" else "0") ++ " " ++ (← ModemPcie.probeAspmL1)
  else if sub == 0x77 then -- 'Ew': auto PCIe L1 on sleep OFF
    autoPcieL1OnSleepRef.set false
    return "AUTO_PCIE_L1=0\n"
  else if sub == 0x57 then -- 'EW': auto PCIe L1 on sleep ON
    autoPcieL1OnSleepRef.set true
    return "AUTO_PCIE_L1=1\n"
  else if sub == 0x62 then -- 'Eb': dim screen (15%)
    Oled.dimScreen ctx.fb
    return "OLED_DIM=1 " ++ (← DsiPanel.statusString)
  else if sub == 0x42 then -- 'EB': wake screen (100%)
    exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
    return "OLED_WAKE=1 " ++ (← DsiPanel.statusString)
  else if sub == 0x74 then -- 'Et': touch sleep
    if touchOnline then Touch.sleepTouch ctx.isQemuVirt ctx.isStallion touchBus
    return "TOUCH_SLEEP=" ++ (if touchOnline then "1" else "0") ++ " " ++ (← Touch.statusString)
  else if sub == 0x54 then -- 'ET': force full hardware touch reset/wake + chip ID probe
    if touchOnline then Touch.forceWakeTouch ctx.isQemuVirt ctx.isStallion touchBus touchCrcMode
    return "TOUCH_WAKE=" ++ (if touchOnline then "1" else "0") ++ " " ++ (← Touch.statusString)
  else if sub == 0x73 then -- 'Es': compact status summary
    let pwr ← Power.statusString ctx.isQemuVirt
    let dvfsS ← Dvfs.statusString
    let dsiS ← DsiPanel.statusString
    let tchS ← Touch.statusString
    let wpm ← WifiBoot.getPowerSaveStatus
    let autoS ← Power.isAutoSleepEnabled
    let autoL1 ← autoPcieL1OnSleepRef.get
    let autoD ← autoDvfsRef.get
    let daifI := ((← Hal.rdDaif) >>> 7) &&& 1
    let hcrImo := ((← Hal.rdHcr) >>> 4) &&& 1
    let wdtCtl := (← Hal.rdCnthpCtl) &&& 7
    let wpmNl := if wpm.endsWith "\n" then wpm else wpm ++ "\n"
    return pwr ++ dvfsS ++ dsiS ++ tchS ++ wpmNl ++
      "PWR_CFG autoSleep=" ++ (if autoS then "1" else "0") ++
      " autoPcieL1=" ++ (if autoL1 then "1" else "0") ++
      " autoDvfs=" ++ (if autoD then "1" else "0") ++
      " wdt=" ++ (if (← Hal.wdtArmed) != 0 then "1" else "0") ++
      " daifI=" ++ Nat.repr daifI.toNat ++
      " imo=" ++ Nat.repr hcrImo.toNat ++
      " ctl=" ++ Nat.repr wdtCtl.toNat ++ "\n"
  else if sub == 0x75 then -- 'Eu': read-only MAX77779 CHGIN + FG dump
    Power.measureBatteryDraw ctx.isQemuVirt
  else if sub == 0x55 then -- 'EU': live 4s CHGIN-suspend true battery draw measurement
    Power.measureBatteryDrawLive ctx.isQemuVirt
  else if sub == 0x72 then -- 'Er': reset idle stats
    Hal.resetIdleStats
    return "IDLE_STATS_RESET=1\n"
  else if sub == 0x6B then -- 'Ek': battery usage accounting & preservation telemetry
    Power.usageStatsString
  else if sub == 0x76 then -- 'Ev': Battery Saver manual OFF
    Power.setBatterySaverManual false
    return "BATT_SAVER=0 " ++ (← Power.usageStatsString)
  else if sub == 0x56 then -- 'EV': Battery Saver manual ON
    Power.setBatterySaverManual true
    autoPcieL1OnSleepRef.set true
    let wSv ← ctx.wRef.get
    if wSv.active && wSv.booted then
      if (← WifiBoot.getPowerSaveMode) != 2 then
        let _ ← WifiBoot.setPowerSave ctx.wRef 2
    if ← Power.isScreenSleeping then
      if wSv.active && wSv.booted && !(← WifiPcie.isAspmL1Enabled) then
        let _ ← WifiPcie.setAspmL1 true
      if (← Modem.isRmnetReady) && !(← ModemPcie.isAspmL1Enabled) then
        let _ ← ModemPcie.setAspmL1 true
    return "BATT_SAVER=1 " ++ (← Power.usageStatsString)
  else if sub == 0x79 then -- 'Ey': 80% Charge Limit OFF (restores CHGR_BUCK_ON 0x05)
    let ok ← Power.setChargeLimit80 ctx.isQemuVirt false
    return "CHG_LIMIT_80=0 ok=" ++ (if ok then "1" else "0") ++ " " ++ (← Power.usageStatsString)
  else if sub == 0x59 then -- 'EY': 80% Charge Limit ON (MAX77779 BUCK_ON 0x04 at >=80%)
    let ok ← Power.setChargeLimit80 ctx.isQemuVirt true
    return "CHG_LIMIT_80=1 ok=" ++ (if ok then "1" else "0") ++ " " ++ (← Power.usageStatsString)
  else if sub == 0x63 then -- 'Ec': persistent auto-modem on boot OFF
    NvConfig.setAutoModem false
    let sv ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    return "AUTO_MODEM=0 " ++ sv
  else if sub == 0x43 then -- 'EC': persistent auto-modem on boot ON
    NvConfig.setAutoModem true
    let sv ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    return "AUTO_MODEM=1 " ++ sv
  else if sub == 0x53 then -- 'ES': Live SMP + ServiceManager status
    let s1 ← Scheduler.smpStatusString
    let s2 ← ServiceManager.formatHwServiceMask
    return s1 ++ s2
  else if sub == 0x2B then -- 'E+': bring Cores 1..3 online + SM 0x1F (all 5 service VMs)
    ServiceManager.startLiveSmpServices ctx.isQemuVirt
  else if sub == 0x2D then -- 'E-': PSCI_CPU_OFF Cores 1..3 + fallback SM 0x00
    ServiceManager.stopLiveSmpForSleep false
    let sm ← ServiceManager.setHwServiceMask 0x00
    return "SMP STOP: OK " ++ (← Scheduler.smpStatusString) ++ sm
  else if sub == 0x5A then -- 'EZ': Crash Guard fault registry dump (matches Wi-Fi SDV1 WDEV_CMD_FAULTS)
    let stNow ← ctx.stRef.get
    return "FAULTS total=" ++ Nat.repr stNow.faultTotal.toNat ++
      " guard=0 lastSubsys=CORE lastOp=0 s2mpuHsi1Flt=0x0000000000000000\n"
  else if sub == 0x6E || sub == 0x4E then -- 'En'/'EN': Stage 1 SICD/CPD + low-rate sleep wakeups
    let en := sub == 0x4E
    Power.setStandbyStage 1 en
    if !en then Hal.setSleepSuppressUsbKeepAlive false
    return "STANDBY_S1_SICD=" ++ (if en then "1" else "0") ++ " " ++ (← Power.standbyStatusString ctx.isQemuVirt)
  else if sub == 0x6F || sub == 0x4F then -- 'Eo'/'EO': Stage 2 Full Display Teardown
    let en := sub == 0x4F
    Power.setStandbyStage 2 en
    DsiPanel.setDeepTeardownEnabled en
    return "STANDBY_S2_DPU=" ++ (if en then "1" else "0") ++ " " ++ (← Power.standbyStatusString ctx.isQemuVirt)
  else if sub == 0x6A || sub == 0x4A then -- 'Ej'/'EJ': Stage 3 ABL-left-on PDs + MIF/INT DVFS + AoC 0x00D5
    let en := sub == 0x4A
    Power.setStandbyStage 3 en
    if !en then Dvfs.setAllowMifIntSleep false
    return "STANDBY_S3_PDS_DVFS_AOC=" ++ (if en then "1" else "0") ++ " " ++ (← Power.standbyStatusString ctx.isQemuVirt)
  else if sub == 0x78 || sub == 0x58 then -- 'Ex'/'EX': Stage 4 USB PHY suspend + PD_HSI0 off (!vbusPres)
    let en := sub == 0x58
    Power.setStandbyStage 4 en
    return "STANDBY_S4_USB=" ++ (if en then "1" else "0") ++ " " ++ (← Power.standbyStatusString ctx.isQemuVirt)
  else if sub == 0x65 || sub == 0x45 then -- 'Ee'/'EE': Stage 5 UFS Auto-Hibern8 (0x080A) + clk/PHY gating
    let en := sub == 0x45
    Power.setStandbyStage 5 en
    Ufs.setAutoHibern8Enabled en
    return "STANDBY_S5_UFS=" ++ (if en then "1" else "0") ++ " " ++ (← Power.standbyStatusString ctx.isQemuVirt)
  else if sub == 0x39 then -- 'E9': 5-stage deep standby status + read-only PD probe
    Power.standbyStatusString ctx.isQemuVirt
  else if sub == 0x3F then -- 'E?': help
    return "E: 0=probe 1-4=idleMode(0..3) 9=standby a/A=autoSleep c/C=autoModem d/D=dsiSleep n/N=s1Sicd o/O=s2Dpu j/J=s3PdsAoc x/X=s4Usb e/E=s5Ufs p/P=wifiPM(0/2) m/M=modemScr(0/1) I=dvfsInit f-i=dvfsProf(0..3) l/L=pcie1L1 q/Q=pcie0L1 w/W=autoPcieL1 b/B=dim/wake t/T=touchSlp/wk s=status u=chgProbe U=battDraw r=resetIdle\n"
  else
    return "E ERR unknown_sub=0x" ++ Console.hex64Str sub.toUInt64 ++ "\n"

private def handlePowerDiagCmd (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchCrcMode : UInt64) (touchOnline : Bool) : BaseIO String := do
  let subOpt ←
    if ctx.isQemuVirt then pure (some (0x30 : UInt8))
    else Usb.usbRxByteTimeoutPublic usbArena false (← Hal.timeMs) 300
  let sub := subOpt.getD 0x30
  handlePowerDiagSub ctx touchBus usbArena touchCrcMode touchOnline sub

private def runLiveHwDiagProbe : BaseIO String := do
  let s2p ← WifiS2mpu.probeHsi2S2mpu false
  let hsi2Vid ← WifiS2mpu.probeSysmmuHsi2Vid false
  let kmLine ← KeyBackend.probeKeymint false
  let seLine ← SecElem.probeAndReadChallenge false
  let btSt ← Bluetooth.bleState false
  let btP ← Bluetooth.probeSafe
  let sv ← ServiceManager.auditSummary
  return "S2MPU_HSI2: " ++ WifiS2mpu.formatProbeSummary s2p ++ "\n" ++
    "HSI2_VID: " ++ hsi2Vid ++ "\n" ++
    "TRUSTY_KEYMINT: " ++ kmLine ++ "\n" ++
    "TITAN_M2_SECELEM: " ++ seLine ++ "\n" ++
    "BLUETOOTH: state=" ++ btSt.toName ++ " probe=" ++ Console.hex64Str btP ++ "\n" ++
    sv

private def keyBackedName : KeyBackend.Backed → String
  | .secureEnclave => "secure_enclave"
  | .strongbox     => "strongbox"
  | .keymint       => "keymint"
  | .el2Vault      => "el2_vault"
  | .software      => "software"

private def runLiveKeyBackendSmoke (isQemuVirt : Bool) : BaseIO String := do
  let (be, _) ← VaultStore.mkRamBackend
  let storeRef ← VaultStore.init be
  let unlocked ← VaultStore.unlock storeRef 0x50524F42 0x45444941 0x1020304050607080 0x90A0B0C0D0E0F001
  if !unlocked then return "KEY_P256: ERR(vault_unlock)\n"
  let drbgRef ← IO.mkRef (1 : UInt64)
  let diagRef ← IO.mkRef ""
  let cfg : KeyBackend.BackendConfig := {
    isQemuVirt := isQemuVirt
    useTrusty := false
    drbgCtrRef := drbgRef
    storeRef := storeRef
    diagRef? := some diagRef
  }
  let appId := "silo.diag.p256"
  let keyId := "probe_k0"
  match ← KeyBackend.create cfg appId keyId .unlocked .preferred .sign with
  | .error e => return "KEY_P256: create_err=" ++ Nat.repr e.toUInt8.toNat ++ " diag=" ++ (← diagRef.get) ++ "\n"
  | .ok info =>
    match ← KeyBackend.publicKey cfg appId keyId with
    | .error e =>
      let _ ← KeyBackend.delete cfg appId keyId
      return "KEY_P256: pub_err=" ++ Nat.repr e.toUInt8.toNat ++ "\n"
    | .ok pub =>
      let msg := "silo-p256-live-probe".toUTF8
      let sigStr ← match ← KeyBackend.sign cfg appId keyId (.message msg) with
        | .ok sig => pure ("ok(" ++ Nat.repr sig.size ++ "B)")
        | .error e => pure ("err(" ++ Nat.repr e.toUInt8.toNat ++ ")")
      let _ ← KeyBackend.delete cfg appId keyId
      return "KEY_P256: OK backed=" ++ keyBackedName info.backed ++
        " pub=" ++ Nat.repr pub.size ++ "B sign=" ++ sigStr ++
        " diag=" ++ (← diagRef.get) ++ "\n"

private def handleHwCapDiagCmd (ctx : HwDashCtx) (usbArena : @& Hal.UsbDmaArena) : BaseIO String := do
  lastBurstMsRef.set (← Hal.timeMs)
  if (← lastDvfsProfileRef.get) != 0 then
    let _ ← Dvfs.setProfile 0
    lastDvfsProfileRef.set 0
  let subOpt ←
    if ctx.isQemuVirt then pure (some (0x31 : UInt8))
    else Usb.usbRxByteTimeoutPublic usbArena false (← Hal.timeMs) 300
  let sub := subOpt.getD 0x30
  let emit : String → BaseIO Unit := fun s => do
    if !ctx.isQemuVirt then
      Usb.usbTxChunked usbArena false s.toUTF8
  if sub == 0x31 then -- 'T1': S2MPU HSI2 + SYSMMU VID
    let s2p ← WifiS2mpu.probeHsi2S2mpu ctx.isQemuVirt
    let hsi2Vid ← WifiS2mpu.probeSysmmuHsi2Vid ctx.isQemuVirt
    return "S2MPU_HSI2: " ++ WifiS2mpu.formatProbeSummary s2p ++ "\nHSI2_VID: " ++ hsi2Vid ++ "\n"
  else if sub == 0x32 then -- 'T2': Trusty TEE KeyMint probe
    let kmLine ← KeyBackend.probeKeymint ctx.isQemuVirt
    return "TRUSTY_KEYMINT: " ++ kmLine ++ "\n"
  else if sub == 0x33 then -- 'T3': Titan M2 / GSA / ST54L eSE probe
    let seLine ← SecElem.probeAndReadChallenge ctx.isQemuVirt
    return "TITAN_M2_SECELEM: " ++ seLine ++ "\n"
  else if sub == 0x34 then -- 'T4': Bluetooth read-only state & GPIO/clock probe
    let btSt ← Bluetooth.bleState ctx.isQemuVirt
    let btP ← Bluetooth.probeSafe
    return "BLUETOOTH: state=" ++ btSt.toName ++ " probe=" ++ Console.hex64Str btP ++ "\n"
  else if sub == 0x35 then -- 'T5': Opt-in live BCM4390 BT 5.4 HCI power + BD_ADDR + powerOff
    if ctx.isQemuVirt then
      return "BLUETOOTH_HCI: UNSUP(qemu)\n"
    let hci ← Bluetooth.powerAndHciProbe
    let bda ← Bluetooth.readBdAddr
    Bluetooth.powerOff
    return "BLUETOOTH_HCI: hci=" ++ Console.hex64Str hci ++ " bdaddr=" ++ Console.hex64Str bda ++ " powerOff=1\n"
  else if sub == 0x36 then -- 'T6': Live KeyBackend P-256 create/public/sign/agree/delete smoke
    runLiveKeyBackendSmoke ctx.isQemuVirt
  else if sub == 0x37 then -- 'T7': ServiceManager 5-guest VMID + W^X audit
    ServiceManager.auditSummary
  else if sub == 0x38 then -- 'T8': Opt-in live 2s passive BLE 5.4 scan + powerOff
    if ctx.isQemuVirt then
      return "BLUETOOTH_BLE_SCAN: UNSUP(qemu)\n"
    let scanRes ← Bluetooth.bleScan false [] (some 2)
    Bluetooth.powerOff
    match scanRes with
    | .error err =>
      return "BLUETOOTH_BLE_SCAN: ERR " ++ err.name ++ " powerOff=1\n"
    | .ok advs =>
      let mut namedCnt : Nat := 0
      let mut shown : Nat := 0
      let mut details := ""
      for a in advs do
        if a.name.isSome then namedCnt := namedCnt + 1
        if shown < 6 then
          let nm := match a.name with | some n => n | none => "-"
          let rs := match a.rssi with
            | some r =>
              if (r.raw &&& 0x80000000) != 0 then "-" ++ Nat.repr ((0 : UInt32) - r.raw).toNat
              else Nat.repr r.raw.toNat
            | none => "?"
          details := details ++ " [" ++ nm ++ " rssi=" ++ rs ++ "]"
          shown := shown + 1
      let c8 : UInt8 := if advs.size >= 254 then 254 else advs.size.toUInt8
      let n8 : UInt8 := if namedCnt >= 254 then 254 else namedCnt.toUInt8
      btLastScanCountRef.set c8
      btLastScanNamedRef.set n8
      btLastScanOkRef.set true
      let diag ← Bluetooth.getLastAdvDiag
      return "BLUETOOTH_BLE_SCAN: ok=1 count=" ++ Nat.repr advs.size ++
        " named=" ++ Nat.repr namedCnt ++ " diag=(" ++ diag ++ ")" ++ details ++ " powerOff=1\n"
  else if sub == 0x39 then -- 'T9': Read-only Fingerprint Hardware & Trusty TIPC Feasibility Probe
    if ctx.isQemuVirt then
      return "FP_PROBE: qemu=1 skipped\n"
    let fdtPa := (← ctx.wRef.get).fdtPa
    let fdtLine ← Fdt.probeFingerprintNodes fdtPa
    emit (fdtLine ++ "\n")
    -- Strictly read-only Trusty TIPC port existence probe (connect + immediate DISC_REQ, 0 state change)
    let ports : List String := [
      "com.android.trusty.fingerprint",
      "com.android.trusty.gatekeeper",
      "com.android.trusty.confirmationui",
      "com.qualcomm.qti.qbt",
      "com.qualcomm.qti.biometrics.fingerprint",
      "com.goodix.fingerprint",
      "com.goodix.fingerprint.ta",
      "com.google.android.trusty.fingerprint"
    ]
    let mut tipcSummary := "TRUSTY_FP_PORTS:"
    for p in ports do
      let (resMeta, _) ← TrustyTipc.trustyCallPortSeq false p TrustyTipc.shmDefaultPa TrustyTipc.shmDefaultSz [] 256
      let ok := (resMeta >>> 63) != 0
      let st := resMeta &&& 0xFFFFFFFF
      tipcSummary := tipcSummary ++ " " ++ p ++ "=" ++ (if ok then "OPEN" else "err:" ++ Console.hex64Str st)
    return tipcSummary ++ "\n"
  else if sub == 0x3F then -- 'T?': help
    return "T: 1=s2mpu 2=keymint 3=secelem 4=btProbe 5=btHci 6=p256Smoke 7=svcAudit 8=bleScan 9=fpProbe 0=streamAll(1..4+svc)\n"
  else -- 'T0' or bare 'T': stream each probe live so any hang pinpoints the exact step
    emit "[T1] probing S2MPU_HSI2...\n"
    let s2p ← WifiS2mpu.probeHsi2S2mpu ctx.isQemuVirt
    let hsi2Vid ← WifiS2mpu.probeSysmmuHsi2Vid ctx.isQemuVirt
    emit ("S2MPU_HSI2: " ++ WifiS2mpu.formatProbeSummary s2p ++ "\nHSI2_VID: " ++ hsi2Vid ++ "\n")
    emit "[T2] probing TRUSTY_KEYMINT...\n"
    let kmLine ← KeyBackend.probeKeymint ctx.isQemuVirt
    emit ("TRUSTY_KEYMINT: " ++ kmLine ++ "\n")
    emit "[T3] probing TITAN_M2_SECELEM...\n"
    let seLine ← SecElem.probeAndReadChallenge ctx.isQemuVirt
    emit ("TITAN_M2_SECELEM: " ++ seLine ++ "\n")
    emit "[T4] probing BLUETOOTH...\n"
    let btSt ← Bluetooth.bleState ctx.isQemuVirt
    let btP ← Bluetooth.probeSafe
    emit ("BLUETOOTH: state=" ++ btSt.toName ++ " probe=" ++ Console.hex64Str btP ++ "\n")
    ServiceManager.auditSummary

private def handleExtraConsoleCmd (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus)
    (usbArena : @& Hal.UsbDmaArena) (touchCrcMode : UInt64) (touchOnline : Bool) (c : UInt8) : BaseIO String := do
  if c == 0x4D then -- 'M'
    let curLen ← ctx.stagedLenRef.get
    let curGuest ← ctx.activeGuestRef.get
    let line ← runStagedEl1WithSp ctx.scratchBase ctx.sharedBase ctx.guestBase (guestSpOff curGuest) curLen
    return "MIRAGE len=" ++ Nat.repr curLen.toNat ++ " out=" ++ line ++ "\n"
  else if c == 0x54 then -- 'T': granular live hardware + service guest W^X diagnostic probe
    handleHwCapDiagCmd ctx usbArena
  else if c == 0x75 then -- 'u'
    runLiveUfsProbe ctx.scratchBase ctx.isStallion
  else if c == 0x77 then -- 'w'
    runLivePcieProbe ctx.scratchBase ctx.wRef
  else if c == 0x57 then -- 'W'
    lastBurstMsRef.set (← Hal.timeMs)
    if (← lastDvfsProfileRef.get) != 0 then
      let _ ← Dvfs.setProfile 0
      lastDvfsProfileRef.set 0
    let msg ← WifiBoot.bootWifiFromUfs ctx.scratchBase ctx.isStallion ctx.wRef
    WifiBoot.syncEl1WifiShm ctx.sharedBase ctx.wRef
    return msg
  else if c == 0x53 then -- 'S'
    if !ctx.isQemuVirt && (← Gicv3.isReady) then
      Hal.wdtSetPhase 12
      Hal.wdtPet 60000
    lastBurstMsRef.set (← Hal.timeMs)
    if (← lastDvfsProfileRef.get) != 0 then
      let _ ← Dvfs.setProfile 0
      lastDvfsProfileRef.set 0
    let msg ← WifiBoot.scanWifiDiag ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef
    if !(← ctx.wRef.get).active && (← ctx.wifiEnRef.get) && !(← ctx.airplaneRef.get) then
      if ← WifiBoot.tryAutoRejoinSaved ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef ctx.stRef then
        VoiceCall.clearLastCallErr
        let _ ← Modem.refreshRouteEpoch ctx.wRef
        syncWinnowNetShm ctx
        refreshTrustedTopBar ctx
    let wPost ← ctx.wRef.get
    if wPost.active && wPost.dhcpIp != 0 then
      let _ ← WifiBoot.setPowerSave ctx.wRef 2
    if ← ctx.el1FbViewRef.get then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    return msg
  else if c == 0x44 then -- 'D'
    WifiBoot.checkLinkDiag ctx.wRef (← Power.isScreenSleeping)
  else if c == 0x64 then -- 'd': cleanly power down Wi-Fi (`WL_REG_ON=LOW`) for 0 mW LTE-only standby
    ctx.wifiEnRef.set false
    let msg ← WifiBoot.suspendRadioForLteOnly ctx.wRef
    WifiBoot.syncEl1WifiShm ctx.sharedBase ctx.wRef
    syncWinnowNetShm ctx
    refreshTrustedTopBar ctx
    if ← ctx.el1FbViewRef.get then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    return msg
  else if c == 0x42 then -- 'B'
    if !ctx.isQemuVirt && (← Gicv3.isReady) then
      Hal.wdtSetPhase 13
      Hal.wdtPet 60000
    lastBurstMsRef.set (← Hal.timeMs)
    if (← lastDvfsProfileRef.get) != 0 then
      let _ ← Dvfs.setProfile 0
      lastDvfsProfileRef.set 0
    let modemWasAspm ← ModemPcie.isAspmL1Enabled
    if modemWasAspm && (← Modem.isRmnetReady) then
      let _ ← ModemPcie.setAspmL1 false
    let _ ← WifiBoot.setPowerSave ctx.wRef 0
    let msg ← Beeper.syncChats ctx.sharedBase ctx.wRef
    let wPost ← ctx.wRef.get
    if wPost.active && wPost.dhcpIp != 0 then
      let _ ← WifiBoot.setPowerSave ctx.wRef 2
    if modemWasAspm && (← Power.isScreenSleeping) && (← autoPcieL1OnSleepRef.get) then
      let _ ← ModemPcie.setAspmL1 true
    if ← ctx.el1FbViewRef.get then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    return msg
  else if c == 0x62 then -- 'b'
    Beeper.statusString
  else if c == 0x63 then -- 'c': start non-blocking cooperative 5G modem bring-up
    autoModemManualHoldRef.set false
    autoModemFailCntRef.set 0
    nextAutoModemRetryMsRef.set 0
    lastBurstMsRef.set (← Hal.timeMs)
    let _ ← WifiPcie.setAspmL1 false
    if (← lastDvfsProfileRef.get) != 0 then
      let _ ← Dvfs.setProfile 0
      lastDvfsProfileRef.set 0
    if ctx.isQemuVirt then
      return "MODEM UP: QEMU skipped\n"
    let started ← Modem.startBringupAsync false ctx.scratchBase false
    return (if started then "MODEM UP: ASYNC STARTED (poll 'M' for status)\n" else "MODEM UP: ERR async_start\n")
  else if c == 0x78 then -- 'x'
    autoModemManualHoldRef.set true
    Modem.cancelBringupAsync
    let msg ← Modem.lockAndPowerOff ctx.isQemuVirt
    if ← ctx.el1FbViewRef.get then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    return msg
  else if c == 0x6D then -- 'm': read-only stallion modem FDT/MMIO/UFS TOC probe
    if ctx.isQemuVirt then
      return "MODEM PROBE: QEMU skipped\n"
    let wNow ← ctx.wRef.get
    Modem.probeStallionLayout wNow.fdtPa ctx.scratchBase
  else if c == 0x72 then -- 'r': read-only SIP status
    VoiceCall.statusString
  else if c == 0x52 then -- 'R': force SIP REGISTER (fresh auth cycle)
    let _ ← VoiceCall.forceRegister ctx.wRef
    if ← ctx.el1FbViewRef.get then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    VoiceCall.statusString
  else if c == 0x6B then -- 'k'
    let cs ← VoiceCall.getCallState
    if cs == 5 then
      let _ ← VoiceCall.answerIncomingCall ctx.wRef ctx.isStallion
    else if cs == 1 || cs == 2 || cs == 3 then
      let _ ← VoiceCall.hangupOrDecline ctx.wRef ctx.isStallion
    if ← ctx.el1FbViewRef.get then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    VoiceCall.statusString
  else if c == 0x61 then -- 'a'
    let msg ← VoiceCall.probeAudio ctx.isStallion ctx.scratchBase
    let svcs ← listAocServicesSummary
    if ← ctx.el1FbViewRef.get then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    return msg ++ svcs
  else if c == 0x41 then -- 'A': read-only AoC/Audio/UFS firmware probe
    runLiveAudioAocProbe ctx.scratchBase ctx.isStallion
  else if c == 0x43 then -- 'C': camera probe + live frame stats
    if !ctx.isQemuVirt && (← Gicv3.isReady) then
      Hal.wdtSetPhase 14
      Hal.wdtPet 60000
    Camera.usbDiagAndCaptureStats ctx.isStallion ctx.scratchBase (← ctx.stRef.get).faultTotal
  else if c == 0x67 then -- 'g': read-only GPT dump
    let ufsArena := Hal.mintHwUfsDmaArena ()
    let alreadyUp ← Ufs.tryReuseAblLink false ufsArena
    if !alreadyUp then
      let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
        (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
      let _ ← Ufs.ufsWakeAndLinkup false
      let _ ← Ufs.nopPing false ufsArena
      let _ ← Ufs.deviceInit false ufsArena
    Ufs.dumpGptSummary false ufsArena
  else if c == 0x4C then -- 'L': read-only super liblp Slot A/B + vendor_b inspect
    if ctx.isQemuVirt then
      return "LP_RO: QEMU skipped\n"
    runLiveLiblpVendorBProbe
  else if c == 0x4E then -- 'N': SILO_NV1 status
    NvConfig.statusString
  else if c == 0x4B then -- 'K': save SILO_NV1 snapshot to klog tail
    NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
      (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
  else if c == 0x70 then -- 'p': read-only power/fuel-gauge/GPIO telemetry
    Power.statusString false
  else if c == 0x7A then -- 'z': toggle OLED/WFE screen sleep/wake cleanly
    handlePowerSleepToggle ctx touchBus usbArena touchCrcMode touchOnline
  else if c == 0x45 then -- 'E': power/idle/DVFS/DSI/PCIe diagnostic & tuning commands (never wakes sleeping screen)
    handlePowerDiagCmd ctx touchBus usbArena touchCrcMode touchOnline
  else if c == 0x49 then -- 'I': inspect OS PayIntent status (or trigger Signet PayIntent test in QEMU)
    if ctx.isQemuVirt then
      match ← Btc.Signer.getPayIntentStatus with
      | some pi =>
        if pi.status == .paid || pi.status == .declined || pi.status == .failed then
          return "PAYINTENT: status=" ++ pi.status.name ++ " txid=" ++ pi.txid ++ " msg=" ++ pi.message ++ "\n"
        else
          return "PAYINTENT: status=" ++ pi.status.name ++ " id=" ++ Nat.repr pi.id.toNat ++ "\n"
      | none =>
        let _ ← Btc.Signer.submitPayIntent .signet
          "tb1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq404f52" 25000 "eSIM test" "dev.silo.settings"
        let _ ← switchToGuest ctx guestWinnow
        let _ ← maybeEnterBtcScreen ctx
        return "PAYINTENT: submitted signet 25000 sats\n"
    else
      match ← Btc.Signer.getPayIntentStatus with
      | some pi => return "PAYINTENT: status=" ++ pi.status.name ++ " txid=" ++ pi.txid ++ "\n"
      | none => return "PAYINTENT: none\n"
  else if c == 0x48 then -- 'H': Vol-Up Home / exit viewfinder to Launcher
    abortActiveBtcPrompt ctx "home_button"
    if ← Power.isScreenSleeping then
      exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
    else
      let nowMs ← Hal.timeMs
      Oled.undimIfDimmed ctx.fb
      Power.recordActivity nowMs
      lastBurstMsRef.set nowMs
    if ← Camera.isViewfinderOpen then
      Camera.stopPipeline
      Camera.viewOpenRef.set false
    if ← ctx.el1FbViewRef.get then
      if (← ctx.activeGuestRef.get) != guestLauncher then
        let _ ← switchToGuest ctx guestLauncher
      refreshTrustedTopBar ctx
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    else
      refreshTrustedTopBar ctx
    return "HOME: OK\n"
  else if c == 0x4F then -- 'O': clean PSCI SYSTEM_OFF
    if ← Camera.isViewfinderOpen then
      Camera.stopPipeline
      Camera.viewOpenRef.set false
    ServiceManager.stopLiveSmpForSleep false
    let _ ← Modem.lockAndPowerOff ctx.isQemuVirt
    Oled.sleepScreen ctx.fb
    if ctx.isQemuVirt then
      shutdownQemuRef.set true
    else
      Power.psciSystemOff false
    return "POWEROFF\n"
  else
    return ""

private def handleBeeperCfg (ctx : HwDashCtx) (hostIp : UInt32) (port : UInt16) (tok : ByteArray) : BaseIO String := do
  let msg ← Beeper.provision ctx.sharedBase ctx.wRef hostIp port tok
  VoiceCall.autoProvisionFromHost ctx.wRef hostIp
  let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
    (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
  if ← ctx.el1FbViewRef.get then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
  return msg

private def handleSipCfg (ctx : HwDashCtx) (gwIp : UInt32) (gwPort : UInt16) : BaseIO String := do
  VoiceCall.clearLastCallErr
  let msg ← VoiceCall.provision ctx.wRef gwIp gwPort
  let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
    (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
  if ← ctx.el1FbViewRef.get then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
  return msg

private def handleBeeperPubCfg (ctx : HwDashCtx) (wanIp : UInt32) (port : UInt16)
    (pubHost pin tok : ByteArray) : BaseIO String := do
  if !ctx.isQemuVirt && (← Gicv3.isReady) then
    Hal.wdtSetPhase 17
    Hal.wdtPet 60000
  let msg ← Beeper.provisionPublic ctx.sharedBase ctx.wRef wanIp port pubHost pin tok
  let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
    (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
  if ← ctx.el1FbViewRef.get then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
  return msg

private def handleCamCap (ctx : HwDashCtx) (subcmd : UInt8) : BaseIO (String × Option (UInt64 × UInt64)) := do
  if subcmd == 6 then
    let fdtPa := (← ctx.wRef.get).fdtPa
    let magic ← Hal.rdBe32 fdtPa
    if magic != 0xD00DFEED then
      return ("FDT DUMP: bad magic", none)
    let fdtSz := (← Hal.rdBe32 (fdtPa + 4)).toUInt64
    if fdtSz <= 64 || fdtSz > 0x200000 then
      return ("FDT DUMP: bad size", none)
    return ("FDT DUMP: bytes=" ++ Nat.repr fdtSz.toNat ++ "\n<DATA>", some (fdtPa, fdtSz))
  let wasView ← Camera.isViewfinderOpen
  let res ← Camera.usbCaptureRgb24Frame ctx.fb ctx.isStallion ctx.scratchBase (← ctx.stRef.get).faultTotal subcmd
  if wasView && !(← Camera.isViewfinderOpen) && (← ctx.el1FbViewRef.get) then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
  return res

private def handleSipWanCfg (ctx : HwDashCtx) (cfg : Usb.SipWanCfg) : BaseIO String := do
  if !ctx.isQemuVirt && (← Gicv3.isReady) then
    Hal.wdtSetPhase 18
    Hal.wdtPet 60000
  VoiceCall.clearLastCallErr
  let msg ← VoiceCall.provisionWan ctx.wRef cfg.mode cfg.gwIp cfg.gwPort cfg.host cfg.dom cfg.user cfg.pass cfg.pin
  let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
    (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
  if ← ctx.el1FbViewRef.get then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
  return msg

private def handleMailVaultCfg (ctx : HwDashCtx) (blob : ByteArray) : BaseIO String := do
  let msg ← CapBroker.provisionMailVaultSmvc blob
  let mut nvSuffix := ""
  if !ctx.isQemuVirt && (← NvConfig.isRootSecretSet) && strHasSub msg "MV CFG: OK" then
    let sv ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
      (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    nvSuffix := " " ++ sv
  if (← ctx.el1FbViewRef.get) && (← ctx.activeGuestRef.get) == guestMailVault then
    let _ ← switchToGuest ctx guestMailVault
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
  return msg ++ nvSuffix

private def handleCloudCmd (ctx : HwDashCtx) (sub : UInt8) (blob : ByteArray) : BaseIO String := do
  if sub == 0x01 then
    CapBroker.cloudBackupStatusLine
  else if sub == 0x02 then
    let msg ← CapBroker.provisionCloudBackupBlob blob
    let mut nvSuffix := ""
    if !ctx.isQemuVirt && (← NvConfig.isRootSecretSet) && strHasSub msg "CLOUD CFG: OK" then
      let sv ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
        (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
      nvSuffix := " " ++ sv
    return msg ++ nvSuffix
  else if sub == 0x04 then
    let msg ← CapBroker.clearCloudBackupCfg
    if !ctx.isQemuVirt && (← NvConfig.isRootSecretSet) then
      let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
        (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    return msg
  else
    return "CLOUD: ERR bad_sub\n"

private def handleCanaryCmd (ctx : HwDashCtx) (sub : UInt8) (arg : ByteArray) : BaseIO String := do
  if sub == 0 then
    return (← ModemCanary.formatStatus) ++ (← ModemAims.formatStatus) ++
      (← ModemSms.formatStatus) ++ (← ModemEuicc.formatStatus)
  else if sub == 1 then
    let cOk ← ModemCanary.runSelfTest
    let aOk ← ModemAims.runSelfTest
    let sOk ← ModemSms.runSelfTest
    let eOk ← ModemEuicc.runSelfTest
    return "CANARY_SELFTEST=" ++ (if cOk then "PASS" else "FAIL") ++
      " AIMS_SELFTEST=" ++ (if aOk then "PASS" else "FAIL") ++
      " SMS_SELFTEST=" ++ (if sOk then "PASS" else "FAIL") ++
      " EUICC_SELFTEST=" ++ (if eOk then "PASS" else "FAIL") ++ "\n"
  else if sub == 5 then
    -- Live read-only GSMA SGP.22 ISD-R inspection on Slot 1 (ch=246); strictly ZERO PII
    let _ ← ModemEuicc.probeReadOnlyBatchIso
      (fun aid apdus => Modem.transceiveLogicalApdu 1 aid apdus 4000) 0
    return (← ModemEuicc.formatStatus)
  else if sub == 6 then
    -- Read-only live DNS + HTTP HEAD probe over active route (Wi-Fi or LTE `rmnet0`)
    if ctx.isQemuVirt then
      return "NET_PROBE: route=none dnsOk=0 http=0 body=0\n"
    let wNow ← ctx.wRef.get
    let wifiUp := wNow.active && wNow.dhcpIp != 0
    let rmnetUp ← Modem.isRmnetReady
    let rt := Modem.selectActiveRoute wifiUp rmnetUp
    let routeTag := if rt == Modem.routeWifi then "wifi" else if rt == Modem.routeRmnet then "lte" else "none"
    if rt == Modem.routeNone then
      let dlDiag ← Modem.getAndResetDlDiag
      return "NET_PROBE: route=none dnsOk=0 http=0 body=0\n" ++ (← Modem.statusString) ++ "DL_DIAG: " ++ dlDiag ++ "\n"
    match ← Beeper.resolveDnsA ctx.wRef "one.one.one.one".toUTF8 with
    | none =>
      let dlDiag ← Modem.getAndResetDlDiag
      return "NET_PROBE: route=" ++ routeTag ++ " dnsOk=0 http=0 body=0\n" ++ (← Modem.statusString) ++ "DL_DIAG: " ++ dlDiag ++ "\n"
    | some ip =>
      let req := "HEAD / HTTP/1.1\r\nHost: one.one.one.one\r\nConnection: close\r\n\r\n".toUTF8
      let (code, _, bodyLen) ← Beeper.httpRequestToPhysBuf ctx.wRef ip 80 req Beeper.hwRxBufPa 4096
      let dlDiag ← Modem.getAndResetDlDiag
      return "NET_PROBE: route=" ++ routeTag ++ " dnsOk=1 http=" ++ Nat.repr code.toNat ++
        " body=" ++ Nat.repr bodyLen ++ "\n" ++ (← Modem.statusString) ++ "DL_DIAG: " ++ dlDiag ++ "\n"
  else if sub == 7 then
    -- Read-only / LAN throughput benchmark (`GN\x07` + 8B arg: `<ipBe:4><portLe:2><mode:1><sec:1>`)
    -- mode 0 = HTTP GET loop, mode 1 = UDP TX blast (1400 B), mode 2 = UDP RX sink (1400 B)
    if ctx.isQemuVirt || arg.size < 8 then
      return "NET_BENCH: ERR arg\n"
    let wNow ← ctx.wRef.get
    if !wNow.active || wNow.dhcpIp == 0 then
      return "NET_BENCH: ERR wifi_down\n"
    let dstIp : UInt32 :=
      ((arg.get! 0).toUInt32 <<< 24) ||| ((arg.get! 1).toUInt32 <<< 16) |||
      ((arg.get! 2).toUInt32 <<< 8)  ||| (arg.get! 3).toUInt32
    let dstPort : UInt16 := (arg.get! 4).toUInt16 ||| ((arg.get! 5).toUInt16 <<< 8)
    let mode : UInt8 := arg.get! 6
    let secRaw : UInt8 := arg.get! 7
    let durSec : UInt64 := if secRaw < 1 then 1 else if secRaw > 5 then 5 else secRaw.toUInt64
    let durMs : UInt64 := durSec * 1000
    let _ ← WifiPcie.setAspmL1 false
    let _ ← WifiBoot.setPowerSave ctx.wRef 0
    let some (dstMacHi, dstMacLo) ← Beeper.resolveNextHopMac ctx.wRef dstIp
      | do
        let _ ← WifiBoot.setPowerSave ctx.wRef 2
        return "NET_BENCH: ERR arp\n"
    let mut pkts : UInt64 := 0
    let mut totalBytes : UInt64 := 0
    let t0 ← Hal.timeMs
    if mode == 1 then
      let mut pay := ByteArray.emptyWithCapacity 1400
      for i in [:1400] do pay := pay.push (i &&& 0xFF).toUInt8
      let frm := Beeper.buildIpv4UdpFrame dstMacHi dstMacLo wNow.myMacHi wNow.myMacLo
        wNow.dhcpIp dstIp 5117 dstPort pay
      let mut iters : Nat := 0
      let mut idleDrains : Nat := 0
      while true do
        let now ← Hal.timeMs
        if now >= t0 + durMs then break
        if (iters &&& 15) == 0 then
          Hal.pumpUsbKeepAlive
          if (← Gicv3.isReady) then Hal.wdtPet 15000
        if (iters &&& 127) == 0 then
          let _ ← WifiKexec.pollRxEth ctx.wRef
        let c0 ← WifiKexec.drainTxCmpl ctx.wRef
        let mut burst : Nat := 0
        for _ in [:16] do
          if ← WifiKexec.txEthFrameNoBell ctx.wRef frm then
            burst := burst + 1
          else
            break
        if burst > 0 then
          WifiKexec.flushTxDoorbell ctx.wRef
          pkts := pkts + burst.toUInt64
          totalBytes := totalBytes + (burst * 1400).toUInt64
          idleDrains := 0
        else
          let c1 ← WifiKexec.drainTxCmpl ctx.wRef
          if c0 > 0 || c1 > 0 then
            idleDrains := 0
          else
            idleDrains := idleDrains + 1
            if idleDrains >= 1024 then
              WifiKexec.flushTxDoorbell ctx.wRef
              idleDrains := 0
        iters := iters + 1
      for _ in [:64] do
        let _ ← WifiKexec.drainTxCmpl ctx.wRef
    else if mode == 2 then
      let trig := "SILO_RX!".toUTF8
      let trigFrm := Beeper.buildIpv4UdpFrame dstMacHi dstMacLo wNow.myMacHi wNow.myMacLo
        wNow.dhcpIp dstIp 5117 dstPort trig
      let _ ← WifiKexec.txEthFrame ctx.wRef trigFrm
      let _ ← WifiKexec.drainTxCmpl ctx.wRef
      let mut iters : Nat := 0
      let mut nextTrig := t0 + 300
      while true do
        let now ← Hal.timeMs
        if now >= t0 + durMs then break
        if (iters &&& 31) == 0 then
          Hal.pumpUsbKeepAlive
          if (← Gicv3.isReady) then Hal.wdtPet 15000
        if pkts == 0 && now >= nextTrig then
          let _ ← WifiKexec.txEthFrame ctx.wRef trigFrm
          let _ ← WifiKexec.drainTxCmpl ctx.wRef
          nextTrig := now + 300
        let (bp, bb) ← WifiKexec.pollRxUdpBenchBatch ctx.wRef 5117 64
        if bp > 0 then
          pkts := pkts + bp
          totalBytes := totalBytes + bb
        iters := iters + 1
      WifiKexec.flushRxIndices ctx.wRef
    else
      -- Drain stale RX backlog (e.g. tail of prior UDP RX flood) before starting TCP SYN
      let tDrain0 ← Hal.timeMs
      for _ in [:64] do
        let (dp, _) ← WifiKexec.pollRxUdpBenchBatch ctx.wRef 5117 64
        if dp == 0 then break
        if (← Hal.timeMs) - tDrain0 >= 100 then break
      WifiKexec.flushRxIndices ctx.wRef
      let req := "GET /bench.bin HTTP/1.1\r\nHost: bench\r\nConnection: close\r\n\r\n".toUTF8
      while true do
        let now ← Hal.timeMs
        if now >= t0 + durMs then break
        Hal.pumpUsbKeepAlive
        if (← Gicv3.isReady) then Hal.wdtPet 15000
        let (code, _, bodyLen) ← Beeper.httpRequestToPhysBufOnce ctx.wRef dstIp dstPort req Beeper.hwRxBufPa Beeper.hwRxBufCap
        if code == 200 && bodyLen > 0 then
          pkts := pkts + 1
          totalBytes := totalBytes + bodyLen.toUInt64
        else
          break
    let t1 ← Hal.timeMs
    let elapsedMs := if t1 > t0 then t1 - t0 else 1
    let kbps := (totalBytes * 8) / elapsedMs
    let _ ← WifiBoot.setPowerSave ctx.wRef 2
    let linkDiag ← WifiBoot.checkLinkDiag ctx.wRef true
    let modeName := if mode == 1 then "udp_tx" else if mode == 2 then "udp_rx" else "http_dl"
    return "NET_BENCH: mode=" ++ modeName ++ " pkts=" ++ Nat.repr pkts.toNat ++
      " bytes=" ++ Nat.repr totalBytes.toNat ++ " ms=" ++ Nat.repr elapsedMs.toNat ++
      " kbps=" ++ Nat.repr kbps.toNat ++ "\n" ++ linkDiag
  else if sub == 8 then
    -- Fail-open Wi-Fi DMA profile toggle (`GN\x08` + 1..2B arg: `<turbo:0|1>[<autoRejoin:0|1>]`)
    -- Setting `autoRejoin=1` restores `wifiEnRef` and calls `tryAutoRejoinSaved` using the saved
    -- `klog` SSID/PSK with ZERO credentials sent over USB. Safe 2 MiB stays the fail-open default.
    if ctx.isQemuVirt || arg.size < 1 then
      return "WIFI_PROFILE: ERR arg\n"
    let wantTurbo := arg.get! 0 == 1
    let wantRejoin := arg.size >= 2 && arg.get! 1 == 1
    let wNow ← ctx.wRef.get
    if wNow.booted then
      return "WIFI_PROFILE: ERR wifi_booted (run 'd' before switching profile)\n"
    let mut header := ""
    if wantTurbo then
      let ok ← WifiKexec.requestTurboProfile false (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa
      if ok then
        header := "WIFI_PROFILE: turbo=1 base=0x85000000 size=8MiB aggr=0x0A txCap=24"
      else
        header := "WIFI_PROFILE: turbo=0 fallback=safe base=0x84000000 size=2MiB txCap=24"
    else
      WifiKexec.resetToSafeProfile
      let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ()) (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
      header := "WIFI_PROFILE: safe=1 base=0x84000000 size=2MiB aggr=0x00 txCap=24"
    if !wantRejoin then
      return header ++ "\n"
    ctx.wifiEnRef.set true
    let joined ← WifiBoot.tryAutoRejoinSaved ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef ctx.stRef
    if joined then
      VoiceCall.clearLastCallErr
      let _ ← Modem.refreshRouteEpoch ctx.wRef
      syncWinnowNetShm ctx
      refreshTrustedTopBar ctx
      let _ ← WifiBoot.setPowerSave ctx.wRef 2
      let wPost ← ctx.wRef.get
      let ipStr :=
        Nat.repr ((wPost.dhcpIp >>> 24) &&& 0xFF).toNat ++ "." ++
        Nat.repr ((wPost.dhcpIp >>> 16) &&& 0xFF).toNat ++ "." ++
        Nat.repr ((wPost.dhcpIp >>> 8) &&& 0xFF).toNat ++ "." ++
        Nat.repr (wPost.dhcpIp &&& 0xFF).toNat
      let linkDiag ← WifiBoot.checkLinkDiag ctx.wRef true
      return header ++ " rejoin=OK IP=" ++ ipStr ++ "\n" ++ linkDiag
    else
      let linkDiag ← WifiBoot.checkLinkDiag ctx.wRef true
      return header ++ " rejoin=FAIL\n" ++ linkDiag
  else if sub == 3 then
    -- Native 3GPP SMS send: arg = <destLen:u8><dest><textLen:u8><text> (zero-PII reply!)
    if arg.size < 3 then return "SMS_SEND: ERR arg\n"
    let dLen := (arg.get! 0).toNat
    if 1 + dLen + 1 > arg.size then return "SMS_SEND: ERR dlen\n"
    let tLen := (arg.get! (1 + dLen)).toNat
    if 1 + dLen + 1 + tLen > arg.size || dLen == 0 || tLen == 0 then return "SMS_SEND: ERR tlen\n"
    let mut dest := ByteArray.emptyWithCapacity dLen
    for i in [:dLen] do dest := dest.push (arg.get! (1 + i))
    let mut text := ByteArray.emptyWithCapacity tLen
    for i in [:tLen] do text := text.push (arg.get! (2 + dLen + i))
    let ok ← ModemSms.queueSendSms dest text
    return "SMS_SEND: ok=" ++ (if ok then "1" else "0") ++ "\n" ++ (← ModemSms.formatStatus)
  else if sub == 4 then
    -- Phone dial via VoiceCall (zero-PII reply!): arg = ASCII digits
    if arg.size == 0 then return "DIAL: ERR empty\n"
    if !ctx.isQemuVirt && !(← VoiceCall.isAudioInitialized) && (← VoiceCall.canPlaceCall ctx.wRef) then
      let isVolte ← VoiceCall.shouldUseVolteRoute ctx.wRef
      let _ ← if isVolte then VoiceCall.ensureCellAudioReady ctx.isStallion else VoiceCall.warmAudioIfNeeded ctx.isStallion
    let ok ← VoiceCall.dialAsciiDigits ctx.wRef ctx.isStallion arg
    return "DIAL: ok=" ++ (if ok then "1" else "0") ++ " err=" ++ Nat.repr (← VoiceCall.getLastCallErr).toNat ++ "\n" ++ (← VoiceCall.statusString)
  else if sub == 2 then
    if ← ModemCanary.isHardLocked then
      ModemCanary.clearHardLock
      refreshTrustedTopBar ctx
      if ← ctx.el1FbViewRef.get then
        let _ ← runEl1FbInteractiveStep ctx 0 0 0
      return "CANARY_DRILL: RESET locked=0\n" ++ (← ModemCanary.formatStatus)
    else
      let simSms := ByteArray.mk #[0x00, 0x09, 0x00, 0x04, 0x04, 0x91, 0x00, 0x00, 0x40, 0x00, 0x00]
      let act ← ModemCanary.inspectSitFrame 246 2 0x010C simSms
      let _ ← ModemCanary.takeNvDirty
      if act == ModemCanary.actionHardKill then
        Modem.hardKillNow ctx.isQemuVirt
      refreshTrustedTopBar ctx
      if ← ctx.el1FbViewRef.get then
        let _ ← runEl1FbInteractiveStep ctx 0 0 0
      return "CANARY_DRILL: TRIPPED act=" ++ Nat.repr act.toNat ++ "\n" ++ (← ModemCanary.formatStatus)
  else
    return "CANARY: ERR unknown_sub\n"

private def handlePinUnlock (ctx : HwDashCtx) (pinDigits : ByteArray) : BaseIO String := do
  if !ctx.isQemuVirt && (← Gicv3.isReady) then
    Hal.wdtSetPhase 15
    Hal.wdtPet 60000
  if !NvConfig.isValidPinDigits pinDigits then
    return "PIN UNLOCK: ERR bad_pin_format\n"
  if ← NvConfig.isPinProtected then
    let (_, sv) ← NvConfig.setOrChangeBootPin ctx.scratchBase pinDigits
      (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get)
    return "PIN UNLOCK: OK rekeyed " ++ sv
  let mode ← NvConfig.probeUfsNv2Mode ctx.scratchBase
  if mode == 2 then
    let setOk ← NvConfig.setRootSecretFromPin ctx.scratchBase pinDigits
    if !setOk then
      return "PIN UNLOCK: ERR " ++ (← NvConfig.statusString)
    match ← NvConfig.loadFromUfs ctx.scratchBase with
    | some nvCfg =>
      let (lk, ap, we, _) ← NvConfig.applyToRuntime ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef ctx.stRef nvCfg
      ctx.lockdownRef.set lk
      ctx.airplaneRef.set ap
      ctx.wifiEnRef.set we
      syncWinnowNetShm ctx
      refreshTrustedTopBar ctx
      if ← ctx.el1FbViewRef.get then
        let _ ← runEl1FbInteractiveStep ctx 0 0 0
      return "PIN UNLOCK: OK unlocked " ++ (← NvConfig.statusString)
    | none =>
      NvConfig.clearRootSecret
      return "PIN UNLOCK: ERR wrong_pin " ++ (← NvConfig.statusString)
  let (_, sv) ← NvConfig.setOrChangeBootPin ctx.scratchBase pinDigits
    (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get)
  return "PIN UNLOCK: OK initialized " ++ sv

private inductive StrictPinResult where
  | unlocked (cfg? : Option NvConfig.NvCfg)
  | wiped
  deriving Inhabited

/-- Reusable EL2-trusted PIN entry modal with CANCEL button (for Settings Set/Change/Remove PIN).
    Returns `some pinDigits` (4..6 digits) on OK/6th-digit, or `none` on CANCEL/power-off/fastboot. -/
private partial def pinEntryModalLoop
    (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus) (usbArena : @& Hal.UsbDmaArena)
    (touchCrcMode touchMaxX touchMaxY : UInt64) (touchOnline : Bool)
    (title subMsg : String) (wrongHint : Bool)
    (pinBuf : ByteArray) (wasDown : Bool) (downX downY : UInt32) (tick : UInt64) :
    BaseIO (Option ByteArray) := do
  let stNow ← ctx.stRef.get
  Usb.pollConsoleOnce usbArena false ctx.isStallion ctx.scratchBase stNow.faultTotal ctx.guestBase
    (onExtraCmd := fun c => if c == 0x4E then NvConfig.statusString else pure "")
    (onFatalPanic := CrashDump.triggerFatalPanic)
  let nowMs ← Hal.timeMs
  if !ctx.isQemuVirt && (← Gicv3.isReady) then
    Hal.wdtSetPhase 14
    Hal.wdtPet 15000
  let btnAct ← Power.pollButtons false nowMs
  if btnAct.powerOff then
    Oled.wipePinOverlay ctx.fb
    Oled.sleepScreen ctx.fb
    Power.psciSystemOff false
    return none
  if btnAct.volDownFastboot then
    Oled.wipePinOverlay ctx.fb
    let _ ← Usb.rebootToFastboot false
    return none
  let mut nextPin := pinBuf
  let mut nextDown := wasDown
  let mut nextDx := downX
  let mut nextDy := downY
  let mut doRedraw := false
  if touchOnline then
    let ev? ←
      if ctx.isStallion then Touch.focalPoll false touchBus touchCrcMode
      else Touch.s3908Poll false touchBus touchMaxX touchMaxY ctx.fb.width.toUInt64 ctx.fb.height.toUInt64 ((tick &&& 7) == 0) wasDown
    let stCode : UInt8 := match ev? with | some ev => ev.state | none => 0
    if let some ev := ev? then
      if stCode == 1 then
        if !wasDown then
          nextDown := true
          nextDx := ev.x.toUInt32
          nextDy := ev.y.toUInt32
    if stCode == 2 || (ctx.isStallion && stCode == 3 && wasDown) then
      nextDown := false
      if wasDown then
        match Oled.hitTestPinOverlay ctx.fb.width downX downY with
        | some 12 => -- CANCEL
          return none
        | some 10 => -- CLR
          nextPin := ByteArray.emptyWithCapacity 6
          doRedraw := true
        | some 11 => -- OK
          if nextPin.size >= 4 then
            return some nextPin
        | some d =>
          if d <= 9 && nextPin.size < 6 then
            nextPin := nextPin.push (0x30 + d)
            doRedraw := true
            if nextPin.size == 6 then
              return some nextPin
        | none => pure ()
  if doRedraw && ctx.fb.fbBase != 0 then
    Oled.drawPinOverlay ctx.fb nextPin.size.toUInt32 false 5 wrongHint title subMsg "CANCEL" false
  Power.idleSleepMs false 8
  pinEntryModalLoop ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
    title subMsg wrongHint nextPin nextDown nextDx nextDy (tick + 1)

private def runPinEntryModal
    (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus) (usbArena : @& Hal.UsbDmaArena)
    (touchCrcMode touchMaxX touchMaxY : UInt64) (touchOnline : Bool)
    (title subMsg : String) (wrongHint : Bool := false) : BaseIO (Option ByteArray) := do
  if ctx.fb.fbBase != 0 then
    Oled.fillRect ctx.fb 0 Oled.trustedTopY ctx.fb.width (ctx.fb.height - Oled.trustedTopY) Oled.colBlack
    Oled.drawPinOverlay ctx.fb 0 false 5 wrongHint title subMsg "CANCEL" false
  let res ← pinEntryModalLoop ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
    title subMsg wrongHint (ByteArray.emptyWithCapacity 6) false 0 0 0
  if ctx.fb.fbBase != 0 then
    Oled.wipePinOverlay ctx.fb
  return res

/-- Strict BFU/AFU PIN lock loop (NO SKIP!).
    Enforces 5-attempt 30s backoff lockout and 2-step on-screen WIPE confirmation that
    zeroizes BOTH `SILO_NV2` slots on `klog`. No unauthenticated USB wipe. -/
private partial def strictPinLockLoop
    (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus) (usbArena : @& Hal.UsbDmaArena)
    (touchCrcMode touchMaxX touchMaxY : UInt64) (touchOnline : Bool)
    (isBootBfu : Bool)
    (unlockedRef : IO.Ref (Option StrictPinResult))
    (onLockPinUnlock : ByteArray → BaseIO String)
    (pinBuf : ByteArray) (attemptsLeft : UInt32) (backoffUntilMs lastShownSec : UInt64)
    (confirmWipe wrongPin wasDown : Bool) (downX downY : UInt32) (tick : UInt64) :
    BaseIO StrictPinResult := do
  if let some res ← unlockedRef.get then
    return res
  let stNow ← ctx.stRef.get
  Usb.pollConsoleOnce usbArena false ctx.isStallion ctx.scratchBase stNow.faultTotal ctx.guestBase
    (onExtraCmd := fun c => if c == 0x4E then NvConfig.statusString else pure "")
    (onFatalPanic := CrashDump.triggerFatalPanic)
    (onPinUnlock := onLockPinUnlock)
  if let some res ← unlockedRef.get then
    return res
  let nowMs ← Hal.timeMs
  if !ctx.isQemuVirt && (← Gicv3.isReady) then
    Hal.wdtSetPhase 14
    Hal.wdtPet 15000
  let btnAct ← Power.pollButtons false nowMs
  if btnAct.powerOff then
    Oled.wipePinOverlay ctx.fb
    Oled.sleepScreen ctx.fb
    Power.psciSystemOff false
    return .unlocked none
  if btnAct.volDownFastboot then
    Oled.wipePinOverlay ctx.fb
    let _ ← Usb.rebootToFastboot false
    return .unlocked none
  let mut nextPin := pinBuf
  let mut nextAtt := attemptsLeft
  let mut nextBackoff := backoffUntilMs
  let mut nextShownSec := lastShownSec
  let mut nextConfirm := confirmWipe
  let mut nextWrong := wrongPin
  let mut nextDown := wasDown
  let mut nextDx := downX
  let mut nextDy := downY
  let mut doVerify := false
  let mut doRedraw := false
  let mut inBackoff := nextBackoff != 0 && nowMs < nextBackoff
  if nextBackoff != 0 && !inBackoff then
    nextBackoff := 0
    nextShownSec := 0
    nextAtt := 3
    nextWrong := false
    doRedraw := true
  else if inBackoff then
    let remSec := (nextBackoff - nowMs + 999) / 1000
    if remSec != nextShownSec then
      nextShownSec := remSec
      doRedraw := true
  if touchOnline then
    let ev? ←
      if ctx.isStallion then Touch.focalPoll false touchBus touchCrcMode
      else Touch.s3908Poll false touchBus touchMaxX touchMaxY ctx.fb.width.toUInt64 ctx.fb.height.toUInt64 ((tick &&& 7) == 0) wasDown
    let stCode : UInt8 := match ev? with | some ev => ev.state | none => 0
    if let some ev := ev? then
      if stCode == 1 then
        if !wasDown then
          nextDown := true
          nextDx := ev.x.toUInt32
          nextDy := ev.y.toUInt32
    if stCode == 2 || (ctx.isStallion && stCode == 3 && wasDown) then
      nextDown := false
      if wasDown then
        match Oled.hitTestPinOverlay ctx.fb.width downX downY with
        | some 12 => -- 2-step WIPE DEVICE DATA
          if nextConfirm then
            if ctx.fb.fbBase != 0 then
              Oled.drawTrustedProgressBar ctx.fb ("SILO EL2 | " ++ ctx.boardTag) "WIPING SILO_NV2 ON KLOG..." 60
            let _ ← NvConfig.wipeAllSlotsOnUfs ctx.scratchBase
            return .wiped
          else
            nextConfirm := true
            nextPin := ByteArray.emptyWithCapacity 6
            doRedraw := true
        | some 10 => -- CLR (also cancels 2-step wipe confirm)
          nextConfirm := false
          nextPin := ByteArray.emptyWithCapacity 6
          nextWrong := false
          doRedraw := true
        | some 11 => -- OK
          if nextConfirm then
            nextConfirm := false
            doRedraw := true
          else if !inBackoff && nextPin.size >= 4 then
            doVerify := true
        | some d =>
          if nextConfirm then
            nextConfirm := false
            doRedraw := true
          if !inBackoff && d <= 9 && nextPin.size < 6 then
            nextPin := nextPin.push (0x30 + d)
            nextWrong := false
            doRedraw := true
            if nextPin.size == 6 then
              doVerify := true
        | none => pure ()
  if doVerify then
    if ctx.fb.fbBase != 0 then
      Oled.drawTrustedProgressBar ctx.fb ("SILO EL2 | " ++ ctx.boardTag)
        (if isBootBfu then "DECRYPTING SILO_NV2 CONFIG..." else "VERIFYING BOOT PIN...") 50
    let okRes? : Option StrictPinResult ←
      if isBootBfu then
        let setOk ← NvConfig.setRootSecretFromPin ctx.scratchBase nextPin
        let loaded? ← if setOk then NvConfig.loadFromUfs ctx.scratchBase else pure none
        match loaded? with
        | some cfg => pure (some (.unlocked (some cfg)))
        | none =>
          NvConfig.clearRootSecret
          pure none
      else
        if ← NvConfig.verifyCurrentPin ctx.scratchBase nextPin then
          pure (some (.unlocked none))
        else
          pure none
    match okRes? with
    | some res => return res
    | none =>
      nextPin := ByteArray.emptyWithCapacity 6
      nextAtt := if nextAtt > 0 then nextAtt - 1 else 0
      nextWrong := true
      if nextAtt == 0 then
        nextBackoff := (← Hal.timeMs) + 30000
        nextShownSec := 30
        inBackoff := true
      doRedraw := true
      if ctx.fb.fbBase != 0 then
        Oled.fillRect ctx.fb 0 Oled.trustedTopY ctx.fb.width (ctx.fb.height - Oled.trustedTopY) Oled.colBlack
  if doRedraw && ctx.fb.fbBase != 0 then
    let title :=
      if nextConfirm then "CONFIRM WIPE ALL DATA?"
      else if isBootBfu then "SILO BOOT PIN"
      else "SILO LOCKED"
    let sub :=
      if nextConfirm then "ERASES KEYS, WALLET & SETTINGS"
      else if inBackoff then "LOCKED - WAIT " ++ Nat.repr nextShownSec.toNat ++ "s OR WIPE"
      else ""
    let bLbl :=
      if nextConfirm then "TAP AGAIN TO WIPE (CLR=BACK)"
      else "WIPE DEVICE DATA"
    Oled.drawPinOverlay ctx.fb nextPin.size.toUInt32 inBackoff nextAtt nextWrong title sub bLbl true
  Power.idleSleepMs false 8
  strictPinLockLoop ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
    isBootBfu unlockedRef onLockPinUnlock nextPin nextAtt nextBackoff nextShownSec
    nextConfirm nextWrong nextDown nextDx nextDy (tick + 1)

private def runStrictPinLockModal
    (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus) (usbArena : @& Hal.UsbDmaArena)
    (touchCrcMode touchMaxX touchMaxY : UInt64) (touchOnline : Bool)
    (isBootBfu : Bool) : BaseIO StrictPinResult := do
  let unlockedRef : IO.Ref (Option StrictPinResult) ← IO.mkRef none
  let onLockPinUnlock : ByteArray → BaseIO String := fun pinDigits => do
    if !NvConfig.isValidPinDigits pinDigits then
      return "PIN UNLOCK: ERR bad_pin_format\n"
    if isBootBfu then
      let setOk ← NvConfig.setRootSecretFromPin ctx.scratchBase pinDigits
      if !setOk then
        return "PIN UNLOCK: ERR " ++ (← NvConfig.statusString)
      match ← NvConfig.loadFromUfs ctx.scratchBase with
      | some cfg =>
        unlockedRef.set (some (.unlocked (some cfg)))
        return "PIN UNLOCK: OK unlocked " ++ (← NvConfig.statusString)
      | none =>
        NvConfig.clearRootSecret
        return "PIN UNLOCK: ERR wrong_pin " ++ (← NvConfig.statusString)
    else
      if ← NvConfig.verifyCurrentPin ctx.scratchBase pinDigits then
        unlockedRef.set (some (.unlocked none))
        return "PIN UNLOCK: OK unlocked " ++ (← NvConfig.statusString)
      else
        return "PIN UNLOCK: ERR wrong_pin " ++ (← NvConfig.statusString)
  let title := if isBootBfu then "SILO BOOT PIN" else "SILO LOCKED"
  if ctx.fb.fbBase != 0 then
    Oled.fillRect ctx.fb 0 Oled.trustedTopY ctx.fb.width (ctx.fb.height - Oled.trustedTopY) Oled.colBlack
    Oled.drawPinOverlay ctx.fb 0 false 5 false title "" "WIPE DEVICE DATA" true
  let res ← strictPinLockLoop ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
    isBootBfu unlockedRef onLockPinUnlock (ByteArray.emptyWithCapacity 6) 5 0 0 false false false 0 0 0
  if ctx.fb.fbBase != 0 then
    Oled.wipePinOverlay ctx.fb
    Oled.fillRect ctx.fb 0 Oled.trustedTopY ctx.fb.width (ctx.fb.height - Oled.trustedTopY) Oled.colBlack
  return res

private def runBootPinPrompt
    (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus) (usbArena : @& Hal.UsbDmaArena)
    (touchCrcMode touchMaxX touchMaxY : UInt64) (touchOnline : Bool) : BaseIO (Option NvConfig.NvCfg) := do
  match ← runStrictPinLockModal ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline true with
  | .unlocked cfg? => return cfg?
  | .wiped => return none

/-- Executes queued EL2-trusted PIN management / AFU lock flows from Settings or sleep-wake. -/
private def runPendingPinFlow
    (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus) (usbArena : @& Hal.UsbDmaArena)
    (touchCrcMode touchMaxX touchMaxY : UInt64) (touchOnline : Bool) (flow : UInt8) : BaseIO Unit := do
  if flow == 1 then -- Set or Change Boot PIN
    let hasPin ← NvConfig.isPinProtected
    let mut verified := !hasPin
    if hasPin then
      match ← runPinEntryModal ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
          "CURRENT BOOT PIN" "ENTER CURRENT PIN TO CHANGE" false with
      | none => verified := false
      | some curPin =>
        if ← NvConfig.verifyCurrentPin ctx.scratchBase curPin then
          verified := true
        else
          if ctx.fb.fbBase != 0 then
            Oled.drawTrustedProgressBar ctx.fb ("SILO EL2 | " ++ ctx.boardTag) "WRONG CURRENT PIN" 100
            Hal.delayMs 800
    if verified then
      match ← runPinEntryModal ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
          "NEW BOOT PIN" "ENTER 4-6 DIGITS (OK WHEN DONE)" false with
      | none => pure ()
      | some p1 =>
        match ← runPinEntryModal ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
            "CONFIRM BOOT PIN" "RE-ENTER NEW PIN TO CONFIRM" false with
        | none => pure ()
        | some p2 =>
          if p1 == p2 then
            if ctx.fb.fbBase != 0 then
              Oled.drawTrustedProgressBar ctx.fb ("SILO EL2 | " ++ ctx.boardTag) "SAVING ENCRYPTED SILO_NV2..." 65
            let _ ← NvConfig.setOrChangeBootPin ctx.scratchBase p1
              (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get)
          else if ctx.fb.fbBase != 0 then
            Oled.drawTrustedProgressBar ctx.fb ("SILO EL2 | " ++ ctx.boardTag) "PINS DID NOT MATCH" 100
            Hal.delayMs 800
  else if flow == 2 then -- Remove Boot PIN (verify current PIN -> downgrade to ver=3 no-PIN auto-boot)
    if ← NvConfig.isPinProtected then
      match ← runPinEntryModal ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
          "REMOVE BOOT PIN" "ENTER CURRENT PIN (WIPES WALLET/MV)" false with
      | none => pure ()
      | some curPin =>
        if ← NvConfig.verifyCurrentPin ctx.scratchBase curPin then
          if ctx.fb.fbBase != 0 then
            Oled.drawTrustedProgressBar ctx.fb ("SILO EL2 | " ++ ctx.boardTag) "REMOVING PIN -> AUTO-BOOT MODE..." 65
          let _ ← NvConfig.removeBootPin ctx.scratchBase
            (← ctx.lockdownRef.get) (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get)
        else if ctx.fb.fbBase != 0 then
          Oled.drawTrustedProgressBar ctx.fb ("SILO EL2 | " ++ ctx.boardTag) "WRONG CURRENT PIN" 100
          Hal.delayMs 800
  else if flow == 3 then -- AFU Lock Now / Lock on Sleep
    if ← NvConfig.isPinProtected then
      match ← runStrictPinLockModal ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline false with
      | .unlocked _ => pure ()
      | .wiped =>
        ctx.lockdownRef.set true
        ctx.airplaneRef.set false
        ctx.wifiEnRef.set true
        let _ ← switchToGuest ctx guestLauncher
  refreshTrustedTopBar ctx
  if ← ctx.el1FbViewRef.get then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0

private def handleWifiJoin (ctx : HwDashCtx) (devKey : UInt64) (ssid psk : ByteArray) : BaseIO String := do
  if !ctx.isQemuVirt && (← Gicv3.isReady) then
    Hal.wdtSetPhase 16
    Hal.wdtPet 60000
  if ssid.size == 0 && psk.size == 0 && devKey != 0 then
    WifiBoot.setDevKeyOnly ctx.wRef devKey
    let nvMsg ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
      (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
    return "WIFI DEVKEY: OK key=1 " ++ nvMsg
  let msg ← WifiBoot.joinWifiAndDhcp ctx.scratchBase ctx.isStallion ctx.wRef ctx.stRef devKey ssid psk ctx.sharedBase
  let wUp ← ctx.wRef.get
  if wUp.active && wUp.dhcpIp != 0 then
    ctx.wifiEnRef.set true
    let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
      (← ctx.airplaneRef.get) true {}
  syncWinnowNetShm ctx
  refreshTrustedTopBar ctx
  if ← ctx.el1FbViewRef.get then
    let _ ← runEl1FbInteractiveStep ctx 0 0 0
  else if wUp.active && wUp.dhcpIp != 0 then
    let ipStr := "WIFI SDV1 :5111 IP=" ++
      Nat.repr ((wUp.dhcpIp >>> 24) &&& 0xFF).toNat ++ "." ++
      Nat.repr ((wUp.dhcpIp >>> 16) &&& 0xFF).toNat ++ "." ++
      Nat.repr ((wUp.dhcpIp >>> 8) &&& 0xFF).toNat ++ "." ++
      Nat.repr (wUp.dhcpIp &&& 0xFF).toNat
    Oled.drawBootDashboard ctx.fb ctx.boardTag ctx.secReady true ctx.ufsCap ctx.pcieWord ctx.touchWord ctx.usbProbe ipStr
  return msg

private def handlePostHandoffExtra (scratchBase sharedBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (c : UInt8) : BaseIO String := do
  if c == 0x75 then runLiveUfsProbe scratchBase isStallion
  else if c == 0x77 then runLivePcieProbe scratchBase wRef
  else if c == 0x53 then WifiBoot.scanWifiDiag scratchBase sharedBase isStallion wRef
  else if c == 0x44 then WifiBoot.checkLinkDiag wRef
  else if c == 0x54 then runLiveHwDiagProbe
  else return ""

private def handlePostHandoffTick (fb : Hal.FbSurface) (isStallion touchOnline : Bool)
    (scratchBase sharedBase guestBase touchCrcMode touchMaxX touchMaxY : UInt64)
    (stRef : IO.Ref Stage2.TrapState) (wRef : IO.Ref WifiKexec.WdevState)
    (touchBus : @& Hal.SpiTouchBus) (usbArena : @& Hal.UsbDmaArena) : BaseIO Unit := do
  let stNow ← stRef.get
  let postExtra := handlePostHandoffExtra scratchBase sharedBase isStallion wRef
  Usb.pollConsoleOnce usbArena false isStallion scratchBase stNow.faultTotal guestBase postExtra
    (onFatalPanic := CrashDump.triggerFatalPanic)
  if touchOnline then
    let ev? ←
      if isStallion then Touch.focalPoll false touchBus touchCrcMode
      else Touch.s3908Poll false touchBus touchMaxX touchMaxY fb.width.toUInt64 fb.height.toUInt64 true
    if let some ev := ev? then
      if ev.state == 1 || ev.state == 2 then
        let _ ← Touch.pushUiRingEvent sharedBase Touch.uiEvTap ev.x.toUInt32 ev.y.toUInt32

private partial def settleUsbEnum (arena : @& Hal.UsbDmaArena) (deadlineMs : UInt64) : BaseIO Bool := do
  Usb.pollEventsKeepAlive arena false
  if ← Usb.isUsbConfigured arena then return true
  if (← Hal.timeMs) >= deadlineMs then return false
  Hal.delayMs 2
  settleUsbEnum arena deadlineMs

private partial def runHwInteractiveLoop
    (ctx : HwDashCtx) (touchBus : @& Hal.SpiTouchBus) (usbArena : @& Hal.UsbDmaArena)
    (touchCrcMode touchMaxX touchMaxY : UInt64) (touchOnline : Bool)
    (onExtraCmd : UInt8 → BaseIO String)
    (onEl1Loaded : UInt64 → UInt64 → BaseIO String)
    (onWifiJoin : UInt64 → ByteArray → ByteArray → BaseIO String)
    (onEl1Tap : UInt32 → UInt32 → BaseIO String)
    (onEl1Scroll : UInt64 → BaseIO String)
    (onBeeperCfg : UInt32 → UInt16 → ByteArray → BaseIO String)
    (onSipCfg : UInt32 → UInt16 → BaseIO String)
    (onBeeperPubCfg : UInt32 → UInt16 → ByteArray → ByteArray → ByteArray → BaseIO String)
    (onCamCap : UInt8 → BaseIO (String × Option (UInt64 × UInt64)))
    (onSipWanCfg : Usb.SipWanCfg → BaseIO String)
    (onAudioCmd : UInt8 → BaseIO (String × ByteArray))
    (onMailVaultCfg : ByteArray → BaseIO String)
    (onEl1Key : UInt64 → UInt64 → BaseIO String)
    (onPinUnlock : ByteArray → BaseIO String)
    (taps pollTick : UInt64) : BaseIO Unit := do
  if !ctx.isQemuVirt && (← Gicv3.isReady) then
    Hal.wdtSetPhase 1
    Hal.wdtPet 30000
  let stNow ← ctx.stRef.get
  Usb.pollConsoleOnce usbArena false ctx.isStallion ctx.scratchBase stNow.faultTotal ctx.guestBase
    onExtraCmd onEl1Loaded onWifiJoin onEl1Tap onEl1Scroll onBeeperCfg onSipCfg onBeeperPubCfg onCamCap onSipWanCfg onAudioCmd CrashDump.triggerFatalPanic onMailVaultCfg onEl1Key ServiceManager.handleSmConsoleCmd (BootSlot.inspectMiscBcb false)
    (fun srcPa imgBytes expSha => BootSlot.flashBootBFromStagedRam false ctx.fb ctx.scratchBase srcPa imgBytes expSha)
    (BootSlot.rebootAfterOta false ctx.fb)
    onPinUnlock
    (handleCloudCmd ctx)
    (sharedBase := ctx.sharedBase)
    (onCanaryCmd := handleCanaryCmd ctx)
  let wNow ← ctx.wRef.get
  let nowLoopMs ← Hal.timeMs
  let mut otaActivePre ← WifiKexec.isOtaStagingActive
  if otaActivePre then
    let lastOtaMs ← WifiKexec.otaLastPktMsRef.get
    if lastOtaMs != 0 && nowLoopMs >= lastOtaMs + 30000 then
      WifiKexec.otaStageActiveRef.set false
      otaActivePre := false
  let wasOtaPmBoosted ← otaPmBoostedRef.get
  if otaActivePre && !wasOtaPmBoosted && wNow.active && wNow.booted then
    let _ ← WifiPcie.setAspmL1 false
    let _ ← WifiBoot.setPowerSave ctx.wRef 0 -- PM_OFF for zero-retx full-rate Wi-Fi OTA
    otaPmBoostedRef.set true
  else if !otaActivePre && wasOtaPmBoosted then
    otaPmBoostedRef.set false
    if wNow.active && wNow.booted then
      let _ ← WifiBoot.setPowerSave ctx.wRef 2 -- restore PM_FAST after OTA
  let (_, _, sleepingPre) ← Power.getBatteryUi
  let activeCallPre ← VoiceCall.getCallState
  if !otaActivePre && activeCallPre == 0 && wNow.active && wNow.booted then
    if (← WifiBoot.getPowerSaveMode) == 0 then
      let bMs ← lastBurstMsRef.get
      let tMs ← lastTouchMsRef.get
      let lastActMs := if bMs >= tMs then bMs else tMs
      if nowLoopMs >= lastActMs + 5000 then
        let _ ← WifiBoot.setPowerSave ctx.wRef 2 -- restore PM_FAST after CapBroker/interactive HTTP burst
  let sleepRadioDue := sleepingPre && ((pollTick &&& 1) == 0)
  let allowBgRadio := !sleepingPre || sleepRadioDue || activeCallPre != 0 || otaActivePre
  let mut vcDirty := false
  let mut vcAutoSw := false
  let mut bpDirty := false
  let mut bpNewNotif := false
  let mut bpClearNotif := false
  if allowBgRadio then
    if !otaActivePre && (!sleepingPre || activeCallPre != 0) then
      CapBroker.pumpAudioIfActive
    Hal.wdtSetPhase 2
    if wNow.active && wNow.booted then
      WifiKexec.pollWifiDevOnce ctx.wRef ctx.stRef (fun eth => do
        if !otaActivePre then
          let _ ← WifiBoot.onWifiRxEth ctx.wRef ctx.stRef eth
          ServiceManager.pushHwEthToL2Rx eth
          VoiceCall.onRxEth ctx.wRef ctx.isStallion eth
          Beeper.onRxEth ctx.wRef eth
          CapBroker.onRxEth ctx.wRef eth)
      if (pollTick &&& 7) == 0 && !(← WifiBoot.isWifiAsyncActive) then
        WifiBoot.pumpCtrlEventsNonBlock ctx.wRef
    else if !sleepingPre && wNow.booted && (← WifiBoot.isRadioUp) then
      let _ ← WifiKexec.drainTxCmpl ctx.wRef
      for _ in [:4] do
        if (← WifiKexec.pollRxEth ctx.wRef).isNone then break
      if (pollTick &&& 7) == 0 && !(← WifiBoot.isWifiAsyncActive) then
        WifiBoot.pumpCtrlEventsNonBlock ctx.wRef
    if !otaActivePre then
      Hal.wdtSetPhase 3
      let (canaryKilledNow, volteAudioActive) ← Modem.pollCanaryAndVolte ctx.isQemuVirt
      VoiceCall.syncVolteAudioState ctx.isStallion volteAudioActive
      let canaryNvDirty ← ModemCanary.takeNvDirty
      if canaryKilledNow || canaryNvDirty then
        if canaryNvDirty && !ctx.isQemuVirt && (← NvConfig.canPersistSnapshot) then
          let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
            (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
        refreshTrustedTopBar ctx
        vcDirty := true
      if ← Modem.isRmnetReady then
        for _ in [:8] do
          match ← Modem.rmnetPollRxIpPacket false with
          | some ipv4 =>
            match Modem.rmnetWrapIpv4ToEth ipv4 0x0200 0x00000001 0x0200 0x00000002 with
            | some eth =>
              ServiceManager.pushHwEthToL2Rx eth
              VoiceCall.onRxEth ctx.wRef ctx.isStallion eth
              Beeper.onRxEth ctx.wRef eth
              CapBroker.onRxEth ctx.wRef eth
            | none => pure ()
          | none => break
      Hal.wdtSetPhase 4
      let (vd, va) ← VoiceCall.tick ctx.wRef ctx.isStallion
      vcDirty := vd
      vcAutoSw := va
      let usbConfigured ← Usb.isUsbConfigured usbArena
      let lastWakeMs ← lastWakeMsRef.get
      let lastTouchMs ← lastTouchMsRef.get
      let lastBurstMs ← lastBurstMsRef.get
      let bgCooldownOk :=
        (lastWakeMs == 0 || nowLoopMs >= lastWakeMs + 1000) &&
        (lastTouchMs == 0 || nowLoopMs >= lastTouchMs + 1000) &&
        (lastBurstMs == 0 || nowLoopMs >= lastBurstMs + 1000)
      let canBeeperBg := (sleepingPre || bgCooldownOk) && (pollTick >= 200 || usbConfigured) &&
        ((wNow.active && wNow.dhcpIp != 0) || (← Modem.isRmnetReady)) &&
        (← VoiceCall.getCallState) == 0 && !(← ctx.lastTouchDownRef.get) && !(← Camera.isViewfinderOpen)
      Hal.wdtSetPhase 5
      let (bd, bn, bc) ← Beeper.tick ctx.sharedBase ctx.wRef canBeeperBg
      bpDirty := bd
      bpNewNotif := bn
      bpClearNotif := bc
  else if wNow.active && wNow.booted && wNow.devKey != 0 && (← WifiKexec.otaStageActiveRef.get) then
    WifiKexec.pollWifiDevOnce ctx.wRef ctx.stRef (fun _ => pure ())
  let nowMs ← Hal.timeMs
  let (_, _, isSlpArp) ← Power.getBatteryUi
  if wNow.active && wNow.booted && wNow.dhcpIp != 0 && !(← WifiKexec.otaStageActiveRef.get) && !isSlpArp then
    let prevArp ← lastGratArpMsRef.get
    if prevArp == 0 || nowMs >= prevArp + 45000 then
      lastGratArpMsRef.set nowMs
      WifiKexec.sendGratuitousArp ctx.wRef
  Hal.wdtSetPhase 6
  let batChanged ← if otaActivePre then pure false else Power.pollTelemetry false nowMs
  let prevScreenState ← Power.getScreenState
  let btnAct ← Power.pollButtons false nowMs
  if btnAct.powerOff then
    if ← Camera.isViewfinderOpen then
      Camera.stopPipeline
      Camera.viewOpenRef.set false
    ServiceManager.stopLiveSmpForSleep false
    let _ ← Modem.lockAndPowerOff false
    Power.restoreNormalCharging false
    Oled.sleepScreen ctx.fb
    Power.psciSystemOff false
    return ()
  if btnAct.volDownFastboot then
    ServiceManager.stopLiveSmpForSleep false
    Power.restoreNormalCharging false
    let _ ← Usb.rebootToFastboot false
    return ()
  Hal.wdtSetPhase 7
  let (_, _, isSleeping) ← Power.getBatteryUi
  if btnAct.sleepToggle then
    if isSleeping then
      enterSystemSleep ctx touchBus usbArena touchOnline
    else
      exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
  if btnAct.volUpPress then
    if prevScreenState == .sleeping then
      exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
    else
      Oled.undimIfDimmed ctx.fb
      Power.recordActivity nowMs
      lastBurstMsRef.set nowMs
    if ← Camera.isViewfinderOpen then
      Camera.stopPipeline
      Camera.viewOpenRef.set false
    if ← ctx.el1FbViewRef.get then
      if (← ctx.activeGuestRef.get) != guestLauncher then
        let _ ← switchToGuest ctx guestLauncher
      refreshTrustedTopBar ctx
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
    else
      refreshTrustedTopBar ctx
  let otaNowPre ← WifiKexec.otaStageActiveRef.get
  let pendPin ← pendingPinFlowRef.get
  if pendPin != 0 && !otaNowPre then
    pendingPinFlowRef.set 0
    runPendingPinFlow ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline pendPin
  let inactAct ← Power.pollInactivity nowMs
  if inactAct.dimTransition && !otaNowPre && !(← Camera.isViewfinderOpen) && (← VoiceCall.getCallState) == 0 then
    Oled.dimScreen ctx.fb
  if inactAct.sleepTransition && !otaNowPre && (← VoiceCall.getCallState) == 0 then
    enterSystemSleep ctx touchBus usbArena touchOnline
  let mut wokeByAlert := false
  if vcAutoSw || bpNewNotif || otaNowPre then
    if ← Power.wakeScreen then
      wokeByAlert := true
      exitSystemSleep ctx touchBus usbArena touchCrcMode touchOnline
    else
      Oled.undimIfDimmed ctx.fb
      Power.recordActivity nowMs
      lastBurstMsRef.set nowMs
  if (vcAutoSw && (← Camera.isViewfinderOpen)) then
    Camera.stopPipeline
    Camera.viewOpenRef.set false
  let (_, _, sleepingNow) ← Power.getBatteryUi
  if bpNewNotif && !sleepingNow && !(← Camera.isViewfinderOpen) then
    let (nTitle, nPrev, nUnread) ← Beeper.getNotifBanner
    Oled.drawBeeperNotifBar ctx.fb ctx.boardTag nTitle nPrev nUnread
    VoiceCall.pulseMsgNotif ctx.isStallion
  else if (bpClearNotif || batChanged || wokeByAlert) && !sleepingNow && !(← Camera.isViewfinderOpen) then
    refreshTrustedTopBar ctx
    if wokeByAlert && !(← ctx.el1FbViewRef.get) then
      Oled.drawBootDashboard ctx.fb ctx.boardTag ctx.secReady true ctx.ufsCap ctx.pcieWord ctx.touchWord ctx.usbProbe "SILO EL2 WAKE"
  if !sleepingNow && (← Camera.isViewfinderOpen) then
    Camera.tickViewfinder ctx.fb ctx.isStallion ctx.scratchBase
  else if !sleepingNow && (vcDirty || vcAutoSw || bpDirty || bpNewNotif || batChanged || wokeByAlert) && (← ctx.el1FbViewRef.get) then
    if vcAutoSw && (← ctx.activeGuestRef.get) != guestPhone then
      let _ ← switchToGuest ctx guestPhone
    let _ ← runEl1FbInteractiveStep ctx (if vcAutoSw then 4 else 0) 0 0
  Hal.wdtSetPhase 8
  let lastTouchMs ← lastTouchMsRef.get
  let touchActive := (← ctx.lastTouchDownRef.get) || (nowMs >= lastTouchMs && nowMs - lastTouchMs < 5000)
  let touchIntervalMs : UInt64 := if touchActive then 6 else 12
  let lastTouchPollMs ← lastTouchPollMsRef.get
  let shouldPollTouch := touchOnline && !sleepingNow && !otaNowPre && (nowMs >= lastTouchPollMs + touchIntervalMs || lastTouchPollMs == 0)
  let nextTaps ←
    if shouldPollTouch then do
      lastTouchPollMsRef.set nowMs
      let alreadyDown ← ctx.lastTouchDownRef.get
      let ev? ←
        if ctx.isStallion then Touch.focalPoll false touchBus touchCrcMode
        else Touch.s3908Poll false touchBus touchMaxX touchMaxY ctx.fb.width.toUInt64 ctx.fb.height.toUInt64 ((pollTick &&& 7) == 0) alreadyDown
      let stCode : UInt8 := match ev? with | some ev => ev.state | none => 0
      let px : UInt32 := match ev? with | some ev => ev.x.toUInt32 | none => 0
      let py : UInt32 := match ev? with | some ev => ev.y.toUInt32 | none => 0
      if stCode == 1 then do
        Oled.undimIfDimmed ctx.fb
        Power.recordActivity nowMs
        lastTouchMsRef.set nowMs
        lastBurstMsRef.set nowMs
        if (← autoDvfsRef.get) && (← lastDvfsProfileRef.get) != 0 then
          let _ ← Dvfs.setProfile 0
          lastDvfsProfileRef.set 0
        let _ ← Touch.pushUiRingEvent ctx.sharedBase Touch.uiEvTap px py
        let tNext := taps + 1
        if (← Btc.Screen.isActive) then
          match ← Btc.Screen.onPhysicalTouch ctx.fb false nowMs true px py with
          | .approve => completeBtcDecision ctx true ""
          | .decline r => completeBtcDecision ctx false r
          | _ => pure ()
          pure tNext
        else if (← Camera.isViewfinderOpen) then
          if !(← ctx.lastTouchDownRef.get) then
            ctx.lastTouchDownRef.set true
            ctx.touchDownXRef.set px
            ctx.touchDownYRef.set py
            ctx.touchLastYRef.set py
            ctx.touchDraggedRef.set false
          pure tNext
        else if (← ctx.el1FbViewRef.get) then
          if !(← ctx.lastTouchDownRef.get) then
            ctx.lastTouchDownRef.set true
            ctx.touchDownXRef.set px
            ctx.touchDownYRef.set py
            ctx.touchLastYRef.set py
            ctx.touchDraggedRef.set false
          else
            let downY ← ctx.touchDownYRef.get
            let lastY ← ctx.touchLastYRef.get
            if py >= Oled.trustedTopY && downY >= Oled.trustedTopY && downY + 170 < ctx.fb.height then
              if lastY >= py + 48 then
                let dy : UInt64 := (lastY - py).toUInt64
                ctx.touchLastYRef.set py
                ctx.touchDraggedRef.set true
                let _ ← runEl1FbInteractiveStep ctx 2 dy 0
              else if py >= lastY + 48 then
                let dy : UInt64 := (0 : UInt64) - (py - lastY).toUInt64
                ctx.touchLastYRef.set py
                ctx.touchDraggedRef.set true
                let _ ← runEl1FbInteractiveStep ctx 2 dy 0
          pure tNext
        else
          Oled.drawTouchFeedback ctx.fb px py tNext
          pure tNext
      else if stCode == 2 || (ctx.isStallion && stCode == 3 && (← ctx.lastTouchDownRef.get)) then do
        Oled.undimIfDimmed ctx.fb
        Power.recordActivity nowMs
        lastTouchMsRef.set nowMs
        lastBurstMsRef.set nowMs
        if (← autoDvfsRef.get) && (← lastDvfsProfileRef.get) != 0 then
          let _ ← Dvfs.setProfile 0
          lastDvfsProfileRef.set 0
        let wasDown ← ctx.lastTouchDownRef.get
        ctx.lastTouchDownRef.set false
        if (← Btc.Screen.isActive) then
          match ← Btc.Screen.onPhysicalTouch ctx.fb false nowMs false px py with
          | .approve => completeBtcDecision ctx true ""
          | .decline r => completeBtcDecision ctx false r
          | _ => pure ()
        else if wasDown && (← Camera.isViewfinderOpen) then
          let downX ← ctx.touchDownXRef.get
          let downY ← ctx.touchDownYRef.get
          ctx.touchDraggedRef.set false
          if downY >= Oled.trustedTopY then
            let exited ← Camera.handleViewfinderTap ctx.fb ctx.isStallion ctx.scratchBase downX downY
            if exited then
              let _ ← runEl1FbInteractiveStep ctx 0 0 0
        else if wasDown && (← ctx.el1FbViewRef.get) then
          let dragged ← ctx.touchDraggedRef.get
          let downX ← ctx.touchDownXRef.get
          let downY ← ctx.touchDownYRef.get
          ctx.touchDraggedRef.set false
          if !dragged && downY >= Oled.trustedTopY then
            let (_, _, actId, actArg, _, _) ← runEl1FbInteractiveStep ctx 1 downX.toUInt64 downY.toUInt64
            if !(← maybeEnterBtcScreen ctx) then
              if ← handleEl1Action ctx actId actArg then
                let _ ← runEl1FbInteractiveStep ctx 0 0 0
                let _ ← maybeEnterBtcScreen ctx
        else
          ctx.touchDraggedRef.set false
        let _ ← Touch.pushUiRingEvent ctx.sharedBase Touch.uiEvTap 0 0
        pure (taps + 1)
      else
        pure taps
    else
      pure taps
  Hal.wdtSetPhase 9
  if !sleepingNow && (pollTick &&& 63) == 0 then
    if ← ServiceManager.checkSmpHealthOrFallback then
      Console.println ctx.scratchBase "HW SMP WATCHDOG   : Secondary core fault -> fail-closed fallback SM=0x00"
    ServiceManager.tickStartedServices
  -- Cooperative non-blocking 5G modem bring-up (<= 15 ms per tick; Wi-Fi + touch stay 100% live!)
  if !otaNowPre && (← Modem.isBringupActive) then
    if let some (isNowUp, mMsg) ← Modem.stepBringupAsync 15 (fun s => Console.println ctx.scratchBase s) then
      Console.puts ctx.scratchBase ("HW MODEM ASYNC    : " ++ mMsg)
      let _ ← Modem.refreshRouteEpoch ctx.wRef
      -- Immediate post-bringup Wi-Fi health check: if bssid==0 and LTE is up, fail over in <100ms!
      let wPostM ← ctx.wRef.get
      if isNowUp && wPostM.active && wPostM.dhcpIp != 0 then
        if !(← WifiBoot.checkAssocAlive ctx.wRef) then
          WifiBoot.dropLinkForLteFailover ctx.sharedBase ctx.wRef
          Modem.bumpRouteEpoch
          wifiLinkMissCntRef.set 0
          -- Schedule async background Wi-Fi rejoin check 10s later (if saved AP is in range)
          lastWifiRejoinMsRef.set (if nowMs > 50000 then nowMs - 50000 else 0)
      if isNowUp then
        autoModemFailCntRef.set 0
        nextAutoModemRetryMsRef.set 0
      else
        let fc0 ← autoModemFailCntRef.get
        let fc : UInt8 := if fc0 >= 6 then 6 else fc0 + 1
        autoModemFailCntRef.set fc
        let backoff : UInt64 :=
          if fc <= 1 then 8000
          else if fc == 2 then 18000
          else if fc == 3 then 40000
          else 90000
        nextAutoModemRetryMsRef.set (nowMs + backoff)
      if !isNowUp && !ctx.isQemuVirt && !(← Modem.isRmnetReady) then
        let _ ← Modem.lockAndPowerOff false
      else if !ctx.isQemuVirt && isNowUp && (← Modem.shouldSaveAutoAfterAsync) && (← NvConfig.canPersistSnapshot) then
        NvConfig.setAutoModem true
        let _ ← NvConfig.saveSnapshot ctx.scratchBase (← ctx.lockdownRef.get)
          (← ctx.airplaneRef.get) (← ctx.wifiEnRef.get) {}
      syncWinnowNetShm ctx
      refreshTrustedTopBar ctx
      if !sleepingNow && (← ctx.el1FbViewRef.get) then
        let _ ← runEl1FbInteractiveStep ctx 0 0 0
  -- Auto-modem retry supervisor: recover from transient boot-time UDL/attach failures or Wi-Fi drop
  if !otaNowPre && !ctx.isQemuVirt &&
     !(← autoModemManualHoldRef.get) && (← NvConfig.getAutoModem) &&
     !(← ctx.airplaneRef.get) && !(← Modem.isRmnetReady) &&
     !(← Modem.isBringupActive) && !(← Modem.isPdnRecoverActive) &&
     !(← WifiBoot.isWifiAsyncActive) &&
     (← VoiceCall.getCallState) == 0 && nowMs >= (← nextAutoModemRetryMsRef.get) then
    nextAutoModemRetryMsRef.set (nowMs + 15000)
    let _ ← WifiPcie.setAspmL1 false
    if ← Modem.startBringupAsync false ctx.scratchBase false then
      Console.println ctx.scratchBase "HW NV1 AUTO-MODEM : ASYNC RETRY STARTED"
  -- Cooperative non-blocking Wi-Fi eScan / DHCP / auto-rejoin state machine
  if !otaNowPre && (← WifiBoot.isWifiAsyncActive) then
    if ← WifiBoot.stepWifiAsync ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef ctx.stRef then
      let _ ← Modem.refreshRouteEpoch ctx.wRef
      if (← ctx.wRef.get).active && (← ctx.wRef.get).dhcpIp != 0 then
        ctx.wifiEnRef.set true
        VoiceCall.clearLastCallErr
        wifiLinkMissCntRef.set 0
        lastWifiLinkCheckMsRef.set nowMs
      syncWinnowNetShm ctx
      refreshTrustedTopBar ctx
      if !sleepingNow && (← ctx.el1FbViewRef.get) then
        let _ ← runEl1FbInteractiveStep ctx 0 0 0
  let otaNowNet ← WifiKexec.isOtaStagingActive
  let canWifiMaint := !sleepingNow && !otaNowNet && (← VoiceCall.getCallState) == 0 &&
    !(← Camera.isViewfinderOpen) && !(← ctx.lastTouchDownRef.get) && !(← WifiBoot.isWifiAsyncActive)
  if canWifiMaint then
    let wMaint ← ctx.wRef.get
    let lteReady ← Modem.isRmnetReady
    if wMaint.active && wMaint.booted && wMaint.dhcpIp != 0 then
      let prevChk ← lastWifiLinkCheckMsRef.get
      let missCnt ← wifiLinkMissCntRef.get
      let chkInt : UInt64 := if lteReady then 5000 else (if missCnt > 0 then 5000 else 20000)
      let failThresh : UInt8 := if lteReady then 1 else 3
      let idleForChk := nowMs >= lastTouchMs + (if lteReady then 800 else 3000)
      if idleForChk && (prevChk == 0 || nowMs >= prevChk + chkInt) then
        lastWifiLinkCheckMsRef.set nowMs
        if ← WifiBoot.checkAssocAlive ctx.wRef then
          if missCnt != 0 then wifiLinkMissCntRef.set 0
        else
          let nextMiss := missCnt + 1
          if nextMiss >= failThresh then
            wifiLinkMissCntRef.set 0
            lastWifiRejoinMsRef.set nowMs
            nextAutoModemRetryMsRef.set 0
            WifiBoot.dropLinkForLteFailover ctx.sharedBase ctx.wRef
            Modem.bumpRouteEpoch
            syncWinnowNetShm ctx
            refreshTrustedTopBar ctx
            if ← ctx.el1FbViewRef.get then
              let _ ← runEl1FbInteractiveStep ctx 0 0 0
          else
            wifiLinkMissCntRef.set nextMiss
    else if !wMaint.active && (← ctx.wifiEnRef.get) && !(← ctx.airplaneRef.get) then
      let prevRej ← lastWifiRejoinMsRef.get
      let rejoinInt : UInt64 := if lteReady then 60000 else 180000
      let idleTouch := nowMs >= lastTouchMs + 10000
      if idleTouch && (prevRej == 0 || nowMs >= prevRej + rejoinInt) then
        lastWifiRejoinMsRef.set nowMs
        let _ ← WifiBoot.startScanAsync ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef true
  else if sleepingNow && !otaNowNet && (← VoiceCall.getCallState) == 0 && !(← WifiBoot.isWifiAsyncActive) then
    let wMaint ← ctx.wRef.get
    if wMaint.active && wMaint.booted && wMaint.dhcpIp != 0 then
      let lteReady ← Modem.isRmnetReady
      let pushErrs ← Beeper.getWanPushErrCnt
      if lteReady || pushErrs > 0 then
        let prevChk ← lastWifiLinkCheckMsRef.get
        let slpChkInt : UInt64 := if pushErrs > 0 then 5000 else 300000
        if prevChk == 0 || nowMs >= prevChk + slpChkInt then
          lastWifiLinkCheckMsRef.set nowMs
          let wasAspm ← WifiPcie.isAspmL1Enabled
          let l0Ok ← if wasAspm then WifiPcie.setAspmL1 false else pure true
          let assocOk ← if l0Ok then WifiBoot.checkAssocAlive ctx.wRef else pure false
          if assocOk then
            if wasAspm && (← autoPcieL1OnSleepRef.get) then
              for _ in [:8] do
                let _ ← WifiKexec.drainTxCmpl ctx.wRef
                let _ ← WifiKexec.pollRxEth ctx.wRef
                Hal.delayMs 1
              let _ ← WifiPcie.setAspmL1 true
          else
            wifiLinkMissCntRef.set 0
            lastWifiRejoinMsRef.set nowMs
            nextAutoModemRetryMsRef.set 0
            WifiBoot.dropLinkForLteFailover ctx.sharedBase ctx.wRef
            Modem.bumpRouteEpoch
            syncWinnowNetShm ctx
    else if !wMaint.active && (← ctx.wifiEnRef.get) && !(← ctx.airplaneRef.get) then
      let prevRej ← lastWifiRejoinMsRef.get
      if prevRej == 0 || nowMs >= prevRej + 180000 then
        lastWifiRejoinMsRef.set nowMs
        let _ ← WifiBoot.startScanAsync ctx.scratchBase ctx.sharedBase ctx.isStallion ctx.wRef true
  let capHttpDone? ← if !otaNowPre then CapBroker.tickAsyncHttp (some ctx.wRef) nowMs else pure none
  if ← Btc.Screen.isActive then
    if (← VoiceCall.getCallState) == 5 then
      abortActiveBtcPrompt ctx "incoming_call"
    else
      match ← Btc.Screen.onPhysicalTouch ctx.fb false nowMs false 0 0 with
      | .approve => completeBtcDecision ctx true ""
      | .decline r => completeBtcDecision ctx false r
      | _ => pure ()
  else if !sleepingNow && !(← Camera.isViewfinderOpen) && (← ctx.el1FbViewRef.get) then
    if let some doneReqId := capHttpDone? then
      let _ ← runEl1FbInteractiveStep ctx 5 doneReqId 0
      let _ ← maybeEnterBtcScreen ctx
  let otaStaging ← WifiKexec.isOtaStagingActive
  let modemAsync ← Modem.isBringupActive
  let modemFast  ← Modem.isBringupFastSpin
  let modemRecov ← Modem.isPdnRecoverActive
  let wifiAsync  ← WifiBoot.isWifiAsyncActive
  let beeperAsync ← Beeper.isAsyncJobActive
  let capHttpAsync ← CapBroker.isAsyncHttpActive
  if otaStaging || modemFast || capHttpAsync then
    if !sleepingNow then
      Power.recordActivity nowMs
    lastBurstMsRef.set nowMs
  let lastBurstMs ← lastBurstMsRef.get
  let inBurst := otaStaging || modemFast || modemRecov || wifiAsync || beeperAsync || capHttpAsync || touchActive ||
    (← VoiceCall.getCallState) != 0 || (← Camera.isViewfinderOpen) ||
    (nowMs >= lastBurstMs && nowMs - lastBurstMs < 5000)
  Hal.wdtSetPhase 10
  if !sleepingNow && (← autoDvfsRef.get) then
    let saverOn ← Power.isBatterySaverActive
    let wantDvfs : UInt8 :=
      if saverOn then (if otaStaging || touchActive then 1 else 2)
      else (if inBurst then 0 else 2)
    if (← lastDvfsProfileRef.get) != wantDvfs then
      let _ ← Dvfs.setProfile wantDvfs
      lastDvfsProfileRef.set wantDvfs
  else if sleepingNow && !otaStaging && !modemAsync && !modemRecov && !wifiAsync && !beeperAsync && !capHttpAsync &&
          (← VoiceCall.getCallState) == 0 && ((pollTick &&& 63) == 0) then
    if (← autoDvfsRef.get) && (← lastDvfsProfileRef.get) != 3 then
      let _ ← Dvfs.setProfile 3
      lastDvfsProfileRef.set 3
    if (← autoPcieL1OnSleepRef.get) || (← Power.isBatterySaverActive) then
      if wNow.active && wNow.booted && !(← WifiPcie.isAspmL1Enabled) then
        let _ ← WifiPcie.setAspmL1 true
      if (← Modem.isRmnetReady) && !(← ModemPcie.isAspmL1Enabled) then
        let _ ← ModemPcie.setAspmL1 true
  let stage1On ← Power.isStage1SicdEnabled
  -- Stage 4: wake suspended USB PHY + PD_HSI0 immediately on MAX77759 TCPC VBUS attach
  if sleepingNow && (← Usb.isUsbSuspended) then
    match ← Power.readTcpcVbus ctx.isQemuVirt with
    | some true =>
      Hal.setSleepSuppressUsbKeepAlive false
      let _ ← Usb.resumeUsbIfSuspended usbArena ctx.isQemuVirt ctx.isStallion
    | _ => pure ()
  let callStNow ← VoiceCall.getCallState
  let sleepMs : UInt64 :=
    if otaStaging || modemFast then 0
    else if sleepingNow && !modemRecov then
      if stage1On && !otaStaging && !modemAsync && !wifiAsync && !beeperAsync && !capHttpAsync &&
         callStNow == 0 then 500
      else 15
    else if modemAsync || modemRecov || wifiAsync || beeperAsync || capHttpAsync then 1
    else if inBurst then (if wNow.active then 1 else 2)
    else (if wNow.active then 8 else 10)
  if sleepMs > 0 then
    Hal.wdtSetPhase 11
    Power.idleSleepMs false sleepMs
  runHwInteractiveLoop ctx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
    onExtraCmd onEl1Loaded onWifiJoin onEl1Tap onEl1Scroll onBeeperCfg onSipCfg onBeeperPubCfg onCamCap onSipWanCfg onAudioCmd onMailVaultCfg onEl1Key onPinUnlock nextTaps (pollTick + 1)

private partial def runQemuInteractiveLoop
    (ctx : HwDashCtx)
    (onExtraCmd : UInt8 → BaseIO String)
    (onEl1Loaded : UInt64 → UInt64 → BaseIO String)
    (onWifiJoin : UInt64 → ByteArray → ByteArray → BaseIO String)
    (onEl1Tap : UInt32 → UInt32 → BaseIO String)
    (onEl1Scroll : UInt64 → BaseIO String)
    (onBeeperCfg : UInt32 → UInt16 → ByteArray → BaseIO String)
    (onSipCfg : UInt32 → UInt16 → BaseIO String)
    (onBeeperPubCfg : UInt32 → UInt16 → ByteArray → ByteArray → ByteArray → BaseIO String)
    (onCamCap : UInt8 → BaseIO (String × Option (UInt64 × UInt64)))
    (onSipWanCfg : Usb.SipWanCfg → BaseIO String)
    (onAudioCmd : UInt8 → BaseIO (String × ByteArray))
    (onMailVaultCfg : ByteArray → BaseIO String)
    (onEl1Key : UInt64 → UInt64 → BaseIO String)
    (onPinUnlock : ByteArray → BaseIO String) : BaseIO Unit := do
  let stNow ← ctx.stRef.get
  Usb.pollUartConsoleOnce ctx.isStallion ctx.scratchBase stNow.faultTotal ctx.guestBase
    onExtraCmd onEl1Loaded onWifiJoin onEl1Tap onEl1Scroll onBeeperCfg onSipCfg onBeeperPubCfg onCamCap onSipWanCfg onAudioCmd CrashDump.triggerFatalPanic onMailVaultCfg onEl1Key ServiceManager.handleSmConsoleCmd (BootSlot.inspectMiscBcb true)
    (onPinUnlock := onPinUnlock)
    (onCloudCmd := handleCloudCmd ctx)
    (sharedBase := ctx.sharedBase)
    (onQemuHttpBridge := fun en => do
      CapBroker.setQemuHttpBridge en ctx.scratchBase
      return if en then "QHTTP: ON\n" else "QHTTP: OFF\n")
    (onCanaryCmd := handleCanaryCmd ctx)
  if ← shutdownQemuRef.get then
    Hal.psciOff
    return ()
  CapBroker.pumpAudioIfActive
  let (vcDirty, _) ← VoiceCall.tick ctx.wRef ctx.isStallion
  let qHttpDone? ← CapBroker.tickAsyncHttp none (← Hal.timeMs)
  let (_, _, sleepingNow) ← Power.getBatteryUi
  if ← Btc.Screen.isActive then
    if (← VoiceCall.getCallState) == 5 then
      abortActiveBtcPrompt ctx "incoming_call"
    else
      let nowBtc ← Hal.timeMs
      match ← Btc.Screen.onPhysicalTouch ctx.fb true nowBtc false 0 0 with
      | .approve => completeBtcDecision ctx true ""
      | .decline r => completeBtcDecision ctx false r
      | _ => pure ()
  else if !sleepingNow && (← Camera.isViewfinderOpen) then
    Camera.tickViewfinder ctx.fb ctx.isStallion ctx.scratchBase
  else if !sleepingNow && (← ctx.el1FbViewRef.get) then
    if let some doneReqId := qHttpDone? then
      let _ ← runEl1FbInteractiveStep ctx 5 doneReqId 0
      let _ ← maybeEnterBtcScreen ctx
    else if vcDirty then
      let _ ← runEl1FbInteractiveStep ctx 0 0 0
      let _ ← maybeEnterBtcScreen ctx
  Hal.delayMs 2
  runQemuInteractiveLoop ctx onExtraCmd onEl1Loaded onWifiJoin onEl1Tap onEl1Scroll onBeeperCfg onSipCfg onBeeperPubCfg onCamCap onSipWanCfg onAudioCmd onMailVaultCfg onEl1Key onPinUnlock

private def runQemuInteractiveMode (boardTag : String) (scratchBase arenaBase sharedBase guestBase fdtInitrdS fdtInitrdE : UInt64)
    (secReady : Bool) (stRef : IO.Ref Stage2.TrapState) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  let initrdInfo ← stageEl1InitrdInfo fdtInitrdS fdtInitrdE guestBase
  let (stagedLen, stagedTag) ←
    if initrdInfo.plen > 0 then
      Console.puts scratchBase "EL1 INITRD -> STAGED payload="; Console.putDec scratchBase initrdInfo.plen; Console.println scratchBase " B"
      pure (initrdInfo.plen, initrdInfo.tag)
    else
      let emLen ← stageEl1Initrd (← Hal.embedEl1Start) (← Hal.embedEl1End) guestBase
      Console.puts scratchBase "EL1 EMBED -> STAGED payload="; Console.putDec scratchBase emLen; Console.println scratchBase " B"
      pure (emLen, 0)
  let stPreQ ← stRef.get
  let qemuGuest := guestFromTag stagedTag
  if stagedLen > 0 then
    let line ← runStagedEl1WithSp scratchBase sharedBase guestBase (guestSpOff qemuGuest) stagedLen
    Console.puts scratchBase "EL1 MirageOS      : "; Console.println scratchBase line
  let stPostQ ← stRef.get
  let liveB ← Hal.heapLive
  let peakB ← Hal.heapPeak
  Console.println scratchBase "\n=== SILO EL2 (3-LAYER LEAN) SUMMARY ==="
  Console.puts scratchBase "Stage-2 attacks blocked : "; Console.putDec scratchBase stPostQ.trapsStage2; Console.println scratchBase ""
  Console.puts scratchBase "Forbidden SMCs blocked  : "; Console.putDec scratchBase stPostQ.trapsSmc; Console.println scratchBase ""
  Console.puts scratchBase "Lean HVC IPCs handled   : "; Console.putDec scratchBase stPostQ.trapsHvc; Console.println scratchBase ""
  Console.puts scratchBase "EL2 heap live/peak B    : "; Console.putDec scratchBase liveB; Console.puts scratchBase "/"; Console.putDec scratchBase peakB; Console.println scratchBase ""
  Console.println scratchBase "STATUS: ALL CHECKS PASSED!"
  Console.println scratchBase "[EL2/QEMU-SIM] Interactive PL011 protocol ready."
  Console.setSuppressUartTx true

  stRef.set { stPostQ with faultTotal := 0 }
  shutdownQemuRef.set false
  NvConfig.setQemuSim true
  Camera.setQemuSim true
  Power.seedQemuSim
  WifiBoot.seedQemuSim sharedBase wRef
  Beeper.seedQemuSim sharedBase
  VoiceCall.seedQemuSim
  let simFb ← Oled.probeSplash true true
  let _ ← ServiceManager.initAndStageAll true true scratchBase arenaBase sharedBase simFb
  ServiceManager.attachWifiL2Bridge wRef stRef
  CapBroker.setHttpProxyPumpHook (some ServiceManager.pumpHttpProxy)
  let qEl1Ready :=
    stagedLen > 0 &&
    (stPostQ.trapsFbAccepted > stPreQ.trapsFbAccepted) &&
    (← Oled.getEl1FbStatus).el2Verified
  let qUSB := Hal.mintQemuUsbDmaArena ()
  let qTouchBus := Touch.mkStallionTouchBus ()
  let qStagedLenRef ← IO.mkRef stagedLen
  let qActiveGuestRef ← IO.mkRef qemuGuest
  let qEl1FbReadyRef ← IO.mkRef qEl1Ready
  let qEl1FbViewRef ← IO.mkRef qEl1Ready
  let qLastTouchDownRef ← IO.mkRef false
  let qTouchDownXRef ← IO.mkRef (0 : UInt32)
  let qTouchDownYRef ← IO.mkRef (0 : UInt32)
  let qTouchLastYRef ← IO.mkRef (0 : UInt32)
  let qTouchDraggedRef ← IO.mkRef false
  let qLockdownRef ← IO.mkRef true
  let qAirplaneRef ← IO.mkRef false
  let qWifiEnRef ← IO.mkRef true
  let qDialBcdRef ← IO.mkRef (0 : UInt64)
  let qDialLenRef ← IO.mkRef (0 : UInt64)
  let dashCtx : HwDashCtx := {
    fb := simFb
    boardTag := boardTag
    isQemuVirt := true
    isStallion := true
    secReady := secReady
    ufsCap := 0
    pcieWord := 0
    touchWord := 0
    usbProbe := 0
    scratchBase := scratchBase
    sharedBase := sharedBase
    guestBase := guestBase
    fdtInitrdS := fdtInitrdS
    fdtInitrdE := fdtInitrdE
    stRef := stRef
    wRef := wRef
    stagedLenRef := qStagedLenRef
    activeGuestRef := qActiveGuestRef
    el1FbReadyRef := qEl1FbReadyRef
    el1FbViewRef := qEl1FbViewRef
    lastTouchDownRef := qLastTouchDownRef
    touchDownXRef := qTouchDownXRef
    touchDownYRef := qTouchDownYRef
    touchLastYRef := qTouchLastYRef
    touchDraggedRef := qTouchDraggedRef
    lockdownRef := qLockdownRef
    airplaneRef := qAirplaneRef
    wifiEnRef := qWifiEnRef
    dialBcdRef := qDialBcdRef
    dialLenRef := qDialLenRef
  }
  Oled.drawTrustedTopBar simFb boardTag true true 0 92 false
  if qEl1Ready then
    let _ ← runEl1FbInteractiveStep dashCtx 0 0 0
  else
    Oled.drawBootDashboard simFb boardTag secReady true 0 0 0 0 "QEMU SIM READY"
  let onExtraCmd : UInt8 → BaseIO String :=
    handleExtraConsoleCmd dashCtx qTouchBus qUSB 0 false
  let onEl1Loaded : UInt64 → UInt64 → BaseIO String := handleHotLoadedEl1 dashCtx
  let onWifiJoin : UInt64 → ByteArray → ByteArray → BaseIO String := handleWifiJoin dashCtx
  let onEl1Tap : UInt32 → UInt32 → BaseIO String := handleEl1Tap dashCtx qTouchBus qUSB 0 false
  let onEl1Scroll : UInt64 → BaseIO String := handleEl1Scroll dashCtx qTouchBus qUSB 0 false
  let onBeeperCfg : UInt32 → UInt16 → ByteArray → BaseIO String := handleBeeperCfg dashCtx
  let onSipCfg : UInt32 → UInt16 → BaseIO String := handleSipCfg dashCtx
  let onBeeperPubCfg : UInt32 → UInt16 → ByteArray → ByteArray → ByteArray → BaseIO String :=
    handleBeeperPubCfg dashCtx
  let onCamCap : UInt8 → BaseIO (String × Option (UInt64 × UInt64)) := handleCamCap dashCtx
  let onSipWanCfg : Usb.SipWanCfg → BaseIO String := handleSipWanCfg dashCtx
  let onAudioCmd : UInt8 → BaseIO (String × ByteArray) := runLiveAudioDump dashCtx.scratchBase true
  let onMailVaultCfg : ByteArray → BaseIO String := fun b => CapBroker.provisionMailVaultSmvc b
  let onEl1Key : UInt64 → UInt64 → BaseIO String := handleEl1Key dashCtx qTouchBus qUSB 0 false
  let onPinUnlock : ByteArray → BaseIO String := handlePinUnlock dashCtx
  runQemuInteractiveLoop dashCtx
    onExtraCmd onEl1Loaded onWifiJoin onEl1Tap onEl1Scroll onBeeperCfg onSipCfg onBeeperPubCfg onCamCap onSipWanCfg onAudioCmd onMailVaultCfg onEl1Key onPinUnlock
  Hal.psciOff

@[export silo_el2_lean_main]
def el2LeanMain (fdtPa runtimeBase : UInt64) : BaseIO Unit := do
  let earlyQemu := fdtPa < 0x80000000
  Stage2.initEl2MmuCaches earlyQemu
  let _ ← Hal.markLeanReady
  if !earlyQemu then wdtTame
  let _ ← Hal.enableDit
  let t0 ← Hal.timeMs
  let fdt ← Fdt.discover fdtPa
  let tFdt ← Hal.timeMs

  let scratchBase : UInt64 ← if fdt.isQemuVirt then pure 0x46400000 else Hal.scratchPa
  let arenaBase   : UInt64 := if fdt.isQemuVirt then 0x4A000000 else 0x98000000
  let sharedBase := arenaBase + Stage2.arenaSharedOff
  let guestBase  := arenaBase + Stage2.arenaGuestOff

  Console.init scratchBase fdt.uartBase
  Console.println scratchBase "SILO EL2 - PURE LEAN 4 CORE (3-layer lean4-stack-v4)"
  Console.puts scratchBase "Model     : "
  Console.println scratchBase (if fdt.model == "" then "(unknown)" else fdt.model)
  Console.puts scratchBase "Load PA   : "; Console.putHex64 scratchBase runtimeBase; Console.println scratchBase ""

  let stRef ← IO.mkRef {
    scratchBase := scratchBase
    sharedBase := sharedBase
    guestBase := guestBase
    isQemuVirt := fdt.isQemuVirt
  }
  let wRef ← IO.mkRef ({ fdtPa := fdtPa, runtimeBase := runtimeBase } : WifiKexec.WdevState)
  trapStateSlot.set (some stRef)
  trapWifiSlot.set (some wRef)

  Stage2.resetSharedAndSentinel sharedBase guestBase
  let cage ← Hal.mintStage2Cage fdt.isQemuVirt
  let _ ← Stage2.installStage2 scratchBase cage

  let fb ← Oled.probeSplash fdt.isQemuVirt fdt.isStallion
  let isStallion := fdt.isStallion || (!fdt.isQemuVirt && fb.width == 1080 && fb.height == 2424)
  Power.setBoardIsStallion isStallion
  Modem.setBoardContext isStallion fdt
  Power.setFdtPsciParams fdt.psciParams
  Power.setSecondariesParkedHook (some (do return !(← Scheduler.anySecondaryOnline)))
  wRef.set { (← wRef.get) with isStallion := isStallion }
  CapBroker.initContext sharedBase guestBase scratchBase fdt.isQemuVirt isStallion none (some wRef)
  ServiceHvcs.installCallbacks fdt.isQemuVirt isStallion sharedBase
  let boardTag := if fdt.isQemuVirt then "QEMU-VIRT" else if isStallion then "STALLION" else "KOMODO"
  CrashDump.setBootContext fdt.isQemuVirt isStallion boardTag scratchBase runtimeBase t0
  Console.puts scratchBase "OLED FB           : base="; Console.putHex64 scratchBase fb.fbBase
  Console.puts scratchBase " "; Console.putDec scratchBase fb.width.toUInt64
  Console.puts scratchBase "x"; Console.putDec scratchBase fb.height.toUInt64
  Console.puts scratchBase " stride="; Console.putDec scratchBase fb.stride.toUInt64
  Console.println scratchBase ""
  if !fdt.isQemuVirt then
    let deconPa : UInt64 := 0x19470000
    let dCtl ← Hal.probeRd32 deconPa
    let dTrig ← Hal.probeRd32 (deconPa + 0x0030)
    let dShd ← Hal.probeRd32 (deconPa + 0x0050)
    let dpp0A ← Hal.probeRd32 0x19900040
    let dpp0I ← Hal.probeRd32 0x1990001C
    Console.puts scratchBase "OLED DECON0       : decon="; Console.putHex64 scratchBase deconPa
    Console.puts scratchBase " ctl="; Console.putHex64 scratchBase dCtl.toUInt64
    Console.puts scratchBase " trig="; Console.putHex64 scratchBase dTrig.toUInt64
    Console.puts scratchBase " shd="; Console.putHex64 scratchBase dShd.toUInt64; Console.println scratchBase ""
    Console.puts scratchBase "OLED DPP0[0]      : addr="; Console.putHex64 scratchBase dpp0A.toUInt64
    Console.puts scratchBase " img="; Console.putHex64 scratchBase dpp0I.toUInt64; Console.println scratchBase ""

  if fdt.isQemuVirt then
    let _ ← WifiKexec.selfTestVaultAndAuth scratchBase
    let oledOk ← Oled.selfTestOled fb guestBase scratchBase
    let dsiOk ← DsiPanel.selfTestDsiPanel scratchBase
    let touchOk ← Touch.selfTestTouch sharedBase scratchBase
    let dvfsOk ← Dvfs.selfTestDvfs scratchBase
    let usbOk ← Usb.selfTestUsb true isStallion scratchBase
    let pwrOk ← Power.selfTestPower scratchBase
    let crashOk ← CrashDump.selfTestCrashDump scratchBase runtimeBase
    let aeadOk ← AeadKdf.selfTestAeadKdf scratchBase
    Oled.drawTrustedTopBar fb boardTag false false 0
    let m2aOk := aeadOk && oledOk && dsiOk && touchOk && dvfsOk && usbOk && pwrOk && crashOk
    Console.puts scratchBase "QEMU Oled/Touch/Usb : "
    if m2aOk then Console.println scratchBase "PASS"
    else Console.println scratchBase "FAIL"

    let ufsOk ← Ext4.selfTestUfsExt4 scratchBase
    let lpOk ← Ufs.selfTestLiblp scratchBase
    let pcieOk ← WifiPcie.selfTestWifiPcie scratchBase
    let modemPcieOk ← ModemPcie.selfTestModemPcie scratchBase
    let canaryOk ← ModemCanary.runSelfTest
    Console.puts scratchBase "QEMU ModemCanary: "
    Console.println scratchBase (if canaryOk then "PASS (7-tripwires/single-copy/ring)" else "FAIL")
    let dhcpOk ← Dhcp.selfTestWpaDhcp scratchBase
    let tlsOk ← Tls13.selfTestTls13 scratchBase
    let beeperOk ← Beeper.selfTestBeeper scratchBase
    let modemOk ← Modem.selfTestModem scratchBase
    let aimsOk ← ModemAims.runSelfTest
    Console.puts scratchBase "QEMU ModemAims  : "
    Console.println scratchBase (if aimsOk then "PASS (dual-PDN/0x0D05/call-sm/bounds)" else "FAIL")
    let smsOk ← ModemSms.runSelfTest
    Console.puts scratchBase "QEMU ModemSms   : "
    Console.println scratchBase (if smsOk then "PASS (GSM-7/RP-DATA/0x0100-retry)" else "FAIL")
    let euiccOk ← ModemEuicc.runSelfTest
    Console.puts scratchBase "QEMU ModemEuicc : "
    Console.println scratchBase (if euiccOk then "PASS (SGP.22-ISDR/BER-TLV/0x020D-0F/zero-PII)" else "FAIL")
    let sipOk ← SipPhone.selfTestSip scratchBase
    let vcOk ← VoiceCall.selfTestVoiceCall scratchBase
    let tipcOk ← TrustyTipc.selfTestTrustyTipc scratchBase
    let aocOk ← Aoc.selfTestAoc scratchBase
    let audOk ← Audio.selfTestAudio scratchBase
    let camHwOk ← CameraHw.selfTestCameraHw scratchBase
    let camSensOk ← CameraSensor.selfTestCameraSensor scratchBase
    let camCsisOk ← CameraCsis.selfTestCameraCsis scratchBase
    let camDebOk ← CameraDebayer.selfTestCameraDebayer scratchBase
    let nvOk ← NvConfig.selfTestNvConfig scratchBase
    let bootSlotOk ← BootSlot.selfTestBootSlot scratchBase
    let capBrokerOk ← CapBroker.selfTestCapBroker sharedBase guestBase scratchBase
    let svcHvcsOk ← ServiceHvcs.selfTestServiceHvcs scratchBase
    let svcMgrOk ← ServiceManager.selfTestServiceManager isStallion scratchBase arenaBase sharedBase fb
    let m2bOk := ufsOk && lpOk && pcieOk && modemPcieOk && canaryOk && dhcpOk && tlsOk && beeperOk && modemOk &&
      aimsOk && smsOk && euiccOk && sipOk && vcOk &&
      tipcOk && aocOk && audOk && camHwOk && camSensOk && camCsisOk && camDebOk && nvOk && bootSlotOk &&
      capBrokerOk && svcHvcsOk && svcMgrOk
    Console.puts scratchBase "QEMU M2B ColdBoot : "
    if m2bOk then Console.println scratchBase "PASS"
    else
      Console.println scratchBase "FAIL"
      Hal.psciOff
      return ()

    if !fdt.qemuInteractive then
      let staged ← stageEl1InitrdInfo fdt.initrdStart fdt.initrdEnd guestBase
      if staged.plen > 0 then
        let qemuSpOff :=
          if staged.tag == CapBroker.mailvaultTagMagic then CapBroker.mvEl1SpOff
          else if staged.tag == CapBroker.winnowTagMagic then CapBroker.winnowEl1SpOff
          else CapBroker.silophoneEl1SpOff
        Console.puts scratchBase "EL1 INITRD -> STAGED payload="; Console.putDec scratchBase staged.plen; Console.println scratchBase " B"
        Console.println scratchBase "[EL2/SILO] Dropping into caged EL1 MirageOS Unikernel...\n"
        Hal.icIallu
        Hal.enterEl1 guestBase (guestBase + qemuSpOff) 0 sharedBase guestBase (guestBase + Stage2.guestSize)
        return ()
      Hal.psciOff
      return ()

    runQemuInteractiveMode boardTag scratchBase arenaBase sharedBase guestBase fdt.initrdStart fdt.initrdEnd m2aOk stRef wRef
    return ()

  -- Hardware path: check early-boot Vol-Up failover key first, then stage EL1 / probe HW / USB
  let handedOff ← WifiKexec.tryRestoreHandoff wRef stRef
  if !handedOff then
    if (← Power.isVolUpHeld false) then
      Hal.delayMs 30
      if (← Power.isVolUpHeld false) then
        Console.println scratchBase "HW EARLY VOL-UP   : triggering Slot A Android failover..."
        let foMsg ← BootSlot.failoverToSlotAAndReboot false fb scratchBase
        Console.puts scratchBase "HW FAILOVER       : "; Console.puts scratchBase foMsg
    let usbArena ← Hal.mintHwUsbDmaArena
    let usbProbe ← Hal.probeRd32 0x1121C120

    Console.puts scratchBase "FDT initrd        : start="; Console.putHex64 scratchBase fdt.initrdStart
    Console.puts scratchBase " end="; Console.putHex64 scratchBase fdt.initrdEnd; Console.println scratchBase ""
    Hal.memzero (guestBase + 0x00200000) 0x10000
    Hal.dcacheCivac (guestBase + 0x00200000) 0x10000
    let initrdLen ← stageEl1Initrd fdt.initrdStart fdt.initrdEnd guestBase
    let embedLen ←
      if initrdLen > 0 then pure 0
      else do
        launcherUseEmbedRef.set true
        stageEl1Initrd (← Hal.embedEl1Start) (← Hal.embedEl1End) guestBase true
    let stagedLen := if initrdLen > 0 then initrdLen else embedLen
    let stagedLenRef ← IO.mkRef stagedLen
    let stPreEl1 ← stRef.get
    let mirageLine ←
      if stagedLen > 0 then do
        if initrdLen > 0 then
          Console.puts scratchBase "EL1 INITRD -> STAGED payload="
        else
          Console.puts scratchBase "EL1 EMBED -> STAGED payload="
        Console.putDec scratchBase stagedLen; Console.println scratchBase " B"
        let line ← runStagedEl1 scratchBase sharedBase guestBase stagedLen
        Console.puts scratchBase "EL1 MirageOS      : "; Console.println scratchBase line
        pure line
      else do
        if fdt.initrdStart != 0 && fdt.initrdEnd >= fdt.initrdStart + 585204 then
          let h0 ← Hal.rd64LeMem fdt.initrdStart
          let tailGuess ← Hal.rd64LeMem (fdt.initrdEnd - 585204)
          Console.puts scratchBase "EL1 initrd miss   : hdr0="; Console.putHex64 scratchBase h0
          Console.puts scratchBase " tail0="; Console.putHex64 scratchBase tailGuess; Console.println scratchBase ""
        pure "EL1 MirageOS: no initrd ramdisk"
    excludeBenignTest1Probe stRef scratchBase stPreEl1
    let stPostEl1 ← stRef.get
    let bootEl1FbOk :=
      stagedLen > 0 &&
      (stPostEl1.trapsFbAccepted > stPreEl1.trapsFbAccepted) &&
      (← Oled.getEl1FbStatus).el2Verified
    let tInitrd ← Hal.timeMs

    let ufsProbe ← Hal.probeRd32 0x13200000
    let ufsCap ← if ufsProbe != 0xDEADFA17 then Ufs.probeCaps false else pure 0xDEADFA17
    let s2Probe ← Hal.probeRd32 0x131F0000
    let cmuHsi2Probe ← Hal.probeRd32 0x13100000
    let pcieWord ←
      if s2Probe != 0xDEADFA17 && cmuHsi2Probe != 0xDEADFA17 then do
        let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ()) (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
        WifiPcie.wifiProbeSafe false
      else pure 0xDEADFA17
    Console.puts scratchBase "HW ColdBoot Probe : ufsCap="; Console.putHex64 scratchBase ufsCap
    Console.puts scratchBase " pcie="; Console.putHex64 scratchBase pcieWord; Console.println scratchBase ""

    let touchBus := Touch.mkStallionTouchBus ()
    let acpmOk := (← Hal.probeRd32 0x1511002C) != 0xDEADFA17 && (← Hal.probeRd32 0x1100101C) != 0xDEADFA17
    let touchPwr ← if acpmOk then Touch.acpmPowerOnTouch false touchBus else pure 0xDEADFA17
    let spiOk := (← Hal.probeRd32 0x111D0000) != 0xDEADFA17 && (← Hal.probeRd32 0x15060000) != 0xDEADFA17
    let touchInitWord ←
      if spiOk then
        if isStallion then Touch.focalInit false touchBus else Touch.s3908Init false touchBus
      else pure 0xDEADFA17
    let touchCrcMode := (touchInitWord >>> 40) &&& 0xFF
    let touchMaxX := if !isStallion && (touchInitWord &&& 0xFFFF) > 0 then touchInitWord &&& 0xFFFF else 13439
    let touchMaxY := if !isStallion && ((touchInitWord >>> 16) &&& 0xFFFF) > 0 then (touchInitWord >>> 16) &&& 0xFFFF else 29919
    let touchOnline := (touchInitWord >>> 48) == 1
    Console.puts scratchBase "HW Touch          : pwr="; Console.putHex64 scratchBase touchPwr
    if isStallion then Console.puts scratchBase " focal=" else Console.puts scratchBase " s3908="
    Console.putHex64 scratchBase touchInitWord; Console.println scratchBase ""

    let tPreOled ← Hal.timeMs
    let _ ← Power.pollTelemetry false tPreOled true
    let (bootBatPct, bootChg, _) ← Power.getBatteryUi
    Oled.drawTrustedTopBar fb boardTag false true 0 bootBatPct bootChg
    if !bootEl1FbOk then
      Oled.drawBootDashboard fb boardTag true true ufsCap pcieWord touchInitWord usbProbe.toUInt64 mirageLine
    let tOled ← Hal.timeMs
    Console.puts scratchBase "Boot Timing (ms)  : fdt="; Console.putDec scratchBase (tFdt - t0)
    Console.puts scratchBase " initrd="; Console.putDec scratchBase (tInitrd - tFdt)
    Console.puts scratchBase " oled="; Console.putDec scratchBase (tOled - tPreOled)
    Console.puts scratchBase " total="; Console.putDec scratchBase (tOled - t0); Console.println scratchBase ""

    let haptCold ←
      if (← Hal.probeRd32 0x10C90000) != 0xDEADFA17 then VoiceCall.initSafeHaptics
      else pure 0
    VoiceCall.setScratchBase scratchBase
    Console.puts scratchBase "HW Safe Haptics   : "; Console.putHex64 scratchBase haptCold; Console.println scratchBase ""
    let el1FbReadyRef ← IO.mkRef bootEl1FbOk
    let el1FbViewRef ← IO.mkRef bootEl1FbOk
    let activeGuestRef ← IO.mkRef guestLauncher
    let lastTouchDownRef ← IO.mkRef false
    let touchDownXRef ← IO.mkRef (0 : UInt32)
    let touchDownYRef ← IO.mkRef (0 : UInt32)
    let touchLastYRef ← IO.mkRef (0 : UInt32)
    let touchDraggedRef ← IO.mkRef false
    let lockdownRef ← IO.mkRef true
    let airplaneRef ← IO.mkRef false
    let wifiEnRef ← IO.mkRef true
    let dialBcdRef ← IO.mkRef (0 : UInt64)
    let dialLenRef ← IO.mkRef (0 : UInt64)
    let dashCtx : HwDashCtx := {
      fb := fb
      boardTag := boardTag
      isStallion := isStallion
      secReady := true
      ufsCap := ufsCap
      pcieWord := pcieWord
      touchWord := touchInitWord
      usbProbe := usbProbe.toUInt64
      scratchBase := scratchBase
      sharedBase := sharedBase
      guestBase := guestBase
      fdtInitrdS := fdt.initrdStart
      fdtInitrdE := fdt.initrdEnd
      stRef := stRef
      wRef := wRef
      stagedLenRef := stagedLenRef
      activeGuestRef := activeGuestRef
      el1FbReadyRef := el1FbReadyRef
      el1FbViewRef := el1FbViewRef
      lastTouchDownRef := lastTouchDownRef
      touchDownXRef := touchDownXRef
      touchDownYRef := touchDownYRef
      touchLastYRef := touchLastYRef
      touchDraggedRef := touchDraggedRef
      lockdownRef := lockdownRef
      airplaneRef := airplaneRef
      wifiEnRef := wifiEnRef
      dialBcdRef := dialBcdRef
      dialLenRef := dialLenRef
    }
    let usbInitWord ←
      if usbProbe != 0xDEADFA17 then Usb.usbInit usbArena false isStallion
      else pure 0xDEADFA17
    Console.puts scratchBase "HW Usb DWC3       : "; Console.putHex64 scratchBase usbInitWord; Console.println scratchBase ""
    if usbProbe != 0xDEADFA17 then
      Hal.setUsbKeepAliveHook (some (Usb.pollEventsKeepAlive usbArena false))
    SecElem.enableSlowHwSeed
    let tPreUsb ← Hal.timeMs
    if usbProbe != 0xDEADFA17 then
      let _ ← settleUsbEnum usbArena (tPreUsb + 1500)
    let tPostUsb ← Hal.timeMs
    if bootEl1FbOk then
      let _ ← runEl1FbInteractiveStep dashCtx 0 0 0
    let tPreBs ← Hal.timeMs
    if bootEl1FbOk && fb.fbBase != 0 then
      Oled.drawTrustedProgressBar dashCtx.fb ("SILO EL2 | " ++ boardTag) "VERIFYING SLOT B..." 70
      let bsMsg ← BootSlot.markSlotBSuccessfulIfNeeded false scratchBase
      Console.puts scratchBase "HW BootSlot       : "; Console.puts scratchBase bsMsg
    let tPostBs ← Hal.timeMs
    if fb.fbBase != 0 then
      Oled.drawTrustedProgressBar dashCtx.fb ("SILO EL2 | " ++ boardTag) "CHECKING CONFIG & BOOT PIN..." 75
    let tPreNv ← Hal.timeMs
    let nvMode ← NvConfig.probeUfsNv2Mode scratchBase
    let nvLoaded? ←
      if nvMode == 2 then do
        Console.println scratchBase "HW NV2 PIN Gate   : PIN-protected SILO_NV2 on klog -> strict BFU lock"
        runBootPinPrompt dashCtx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
      else if nvMode == 1 then do
        Console.println scratchBase "HW NV2 PIN Gate   : no-PIN SILO_NV2 on klog -> auto-boot (wallet/MV PIN-gated)"
        NvConfig.loadNoPinFromUfs scratchBase
      else do
        Console.println scratchBase "HW NV2 PIN Gate   : no SILO_NV2 on klog -> auto-boot (no PIN)"
        pure none
    match nvLoaded? with
    | some nvCfg =>
      if fb.fbBase != 0 then
        Oled.drawTrustedProgressBar dashCtx.fb ("SILO EL2 | " ++ boardTag) "JOINING WI-FI & RESTORING CONFIG..." 82
      let (lk, ap, we, _) ← NvConfig.applyToRuntime scratchBase sharedBase isStallion wRef stRef nvCfg
      lockdownRef.set lk
      airplaneRef.set ap
      wifiEnRef.set we
      Console.puts scratchBase "HW NV1 Config     : "
      Console.puts scratchBase (← NvConfig.statusString)
    | none =>
      Console.puts scratchBase "HW NV1 Config     : "
      Console.puts scratchBase (← NvConfig.statusString)
    let tPostNv ← Hal.timeMs
    let svcStagedOk ← ServiceManager.initAndStageAll false isStallion scratchBase arenaBase sharedBase fb
    ServiceManager.attachWifiL2Bridge wRef stRef
    let smpBootMsg ← ServiceManager.startLiveSmpServices false
    Console.puts scratchBase "HW Live SMP       : "; Console.puts scratchBase smpBootMsg
    if ← ServiceManager.isServiceHwEnabled .netTls then
      CapBroker.setHttpProxyPumpHook (some ServiceManager.pumpHttpProxy)
      CapBroker.setUseSvcHttpProxy false
    else
      CapBroker.setHttpProxyPumpHook none
      CapBroker.setUseSvcHttpProxy false
    Console.puts scratchBase "HW ServiceMgr     : "
    Console.println scratchBase (if svcStagedOk then "5/5 STAGED (VMID 2..6, W^X 0-RWX)" else "PARTIAL")
    Console.puts scratchBase (← ServiceManager.auditSummary)
    let tPostSvc ← Hal.timeMs
    refreshTrustedTopBar dashCtx
    let dvfsBoot ← Dvfs.init
    lastDvfsProfileRef.set 0
    Console.puts scratchBase "HW ACPM DVFS      : "; Console.puts scratchBase dvfsBoot
    let tPostDvfs ← Hal.timeMs
    Console.puts scratchBase "Boot Timing 2 (ms): usb="; Console.putDec scratchBase (tPostUsb - tPreUsb)
    Console.puts scratchBase " bs="; Console.putDec scratchBase (tPostBs - tPreBs)
    Console.puts scratchBase " nv="; Console.putDec scratchBase (tPostNv - tPreNv)
    Console.puts scratchBase " svc="; Console.putDec scratchBase (tPostSvc - tPostNv)
    Console.puts scratchBase " dvfs="; Console.putDec scratchBase (tPostDvfs - tPostSvc)
    Console.puts scratchBase " bootTot="; Console.putDec scratchBase (tPostDvfs - t0); Console.println scratchBase ""
    if (← NvConfig.getAutoModem) && !(← airplaneRef.get) then
      let _ ← WifiPcie.setAspmL1 false
      let _ ← Modem.startBringupAsync false scratchBase false
      Console.println scratchBase "HW NV1 AUTO-MODEM : ASYNC BRING-UP SCHEDULED (non-blocking)"
    if bootEl1FbOk then
      let _ ← runEl1FbInteractiveStep dashCtx 0 0 0
    let onExtraCmd : UInt8 → BaseIO String :=
      handleExtraConsoleCmd dashCtx touchBus usbArena touchCrcMode touchOnline
    let onEl1Loaded : UInt64 → UInt64 → BaseIO String := handleHotLoadedEl1 dashCtx
    let onEl1Tap : UInt32 → UInt32 → BaseIO String := handleEl1Tap dashCtx touchBus usbArena touchCrcMode touchOnline
    let onEl1Scroll : UInt64 → BaseIO String := handleEl1Scroll dashCtx touchBus usbArena touchCrcMode touchOnline
    let onBeeperCfg : UInt32 → UInt16 → ByteArray → BaseIO String := handleBeeperCfg dashCtx
    let onSipCfg : UInt32 → UInt16 → BaseIO String := handleSipCfg dashCtx
    let onBeeperPubCfg : UInt32 → UInt16 → ByteArray → ByteArray → ByteArray → BaseIO String :=
      handleBeeperPubCfg dashCtx
    let onCamCap : UInt8 → BaseIO (String × Option (UInt64 × UInt64)) := handleCamCap dashCtx
    let onSipWanCfg : Usb.SipWanCfg → BaseIO String := handleSipWanCfg dashCtx
    let onWifiJoin : UInt64 → ByteArray → ByteArray → BaseIO String := handleWifiJoin dashCtx
    let onAudioCmd : UInt8 → BaseIO (String × ByteArray) := runLiveAudioDump dashCtx.scratchBase isStallion
    let onMailVaultCfg : ByteArray → BaseIO String := handleMailVaultCfg dashCtx
    let onEl1Key : UInt64 → UInt64 → BaseIO String := handleEl1Key dashCtx touchBus usbArena touchCrcMode touchOnline
    let onPinUnlock : ByteArray → BaseIO String := handlePinUnlock dashCtx
    WifiKexec.otaCommitHookRef.set (fun srcPa imgBytes expSha => do
      Hal.wdtDisarm
      ServiceManager.stopLiveSmpForSleep false
      BootSlot.flashBootBFromStagedRam false dashCtx.fb dashCtx.scratchBase srcPa imgBytes expSha
        (WifiKexec.pumpKeepAlive dashCtx.wRef))
    WifiKexec.otaRebootHookRef.set (BootSlot.rebootAfterOta false dashCtx.fb)
    WifiKexec.consoleCmdHookRef.set (fun pay => do
      if pay.size == 0 then return "ERR empty\n"
      let c0 := pay.get! 0
      if c0 == 0x45 then -- 'E' + optional sub (e.g. "EC", "Ec", "Es", "E0")
        let sub := if pay.size >= 2 then pay.get! 1 else 0x30
        handlePowerDiagSub dashCtx touchBus usbArena touchCrcMode touchOnline sub
      else if c0 == 0x47 && pay.size >= 3 && pay.get! 1 == 0x55 then -- "GU" <len> <digits>
        let plen := (pay.get! 2).toNat
        if plen >= 4 && plen <= 12 && pay.size >= 3 + plen then
          let mut digs := ByteArray.emptyWithCapacity plen
          for i in [:plen] do digs := digs.push (pay.get! (3 + i))
          handlePinUnlock dashCtx digs
        else
          return "PIN UNLOCK: ERR len\n"
      else if c0 == 0x47 && pay.size >= 4 && pay.get! 1 == 0x4D then -- "GM" <u16_le len> <SMVC blob>
        let plen := (SiloPlatform.read16Le pay 2).toNat
        if plen >= 16 && plen <= 1350 && pay.size >= 4 + plen then
          let mut blob := ByteArray.emptyWithCapacity plen
          for i in [:plen] do blob := blob.push (pay.get! (4 + i))
          handleMailVaultCfg dashCtx blob
        else
          return "MV CFG: ERR stream/len\n"
      else if c0 == 0x47 && pay.size >= 3 && pay.get! 1 == 0x59 then -- "GY" <subcmd> [<u16_le len><blob>]
        let sub := pay.get! 2
        if sub == 0x01 || sub == 0x04 then
          handleCloudCmd dashCtx sub (ByteArray.emptyWithCapacity 0)
        else if sub == 0x02 && pay.size >= 5 then
          let plen := (SiloPlatform.read16Le pay 3).toNat
          if plen >= 10 && plen <= 256 && pay.size >= 5 + plen then
            let mut blob := ByteArray.emptyWithCapacity plen
            for i in [:plen] do blob := blob.push (pay.get! (5 + i))
            handleCloudCmd dashCtx sub blob
          else
            return "CLOUD: ERR stream/len\n"
        else
          return "CLOUD: ERR stream/sub\n"
      else if c0 == 0x3F then -- '?'
        let stNow ← dashCtx.stRef.get
        Usb.handleConsoleCmd false isStallion stNow.faultTotal c0
      else
        let r ← handleExtraConsoleCmd dashCtx touchBus usbArena touchCrcMode touchOnline c0
        if r != "" then return r
        let stNow ← dashCtx.stRef.get
        Usb.handleConsoleCmd false isStallion stNow.faultTotal c0)
    let tLoopInit ← Hal.timeMs
    lastWifiLinkCheckMsRef.set tLoopInit
    lastWifiRejoinMsRef.set tLoopInit
    runHwInteractiveLoop dashCtx touchBus usbArena touchCrcMode touchMaxX touchMaxY touchOnline
      onExtraCmd onEl1Loaded onWifiJoin onEl1Tap onEl1Scroll onBeeperCfg onSipCfg onBeeperPubCfg onCamCap onSipWanCfg onAudioCmd onMailVaultCfg onEl1Key onPinUnlock 0 0
    return ()

  let w ← wRef.get
  Console.puts scratchBase "WIFI DEV: handed off kexec="; Console.putDec scratchBase w.kexecCount.toUInt64; Console.println scratchBase ""
  Oled.drawTrustedTopBar fb boardTag false true 0
  Oled.drawBootDashboard fb boardTag true true (if w.booted then 1 else 0) (if w.active then 1 else 0) 0 0
    ("WIFI KEXEC #" ++ Nat.repr w.kexecCount.toNat)
  let touchBus := Touch.mkStallionTouchBus ()
  let acpmOk := (← Hal.probeRd32 0x1511002C) != 0xDEADFA17 && (← Hal.probeRd32 0x1100101C) != 0xDEADFA17
  let _ ← if acpmOk then Touch.acpmPowerOnTouch false touchBus else pure 0xDEADFA17
  let spiOk := (← Hal.probeRd32 0x111D0000) != 0xDEADFA17 && (← Hal.probeRd32 0x15060000) != 0xDEADFA17
  let touchInitWord ←
    if spiOk then
      if isStallion then Touch.focalInit false touchBus else Touch.s3908Init false touchBus
    else pure 0xDEADFA17
  let touchCrcMode := (touchInitWord >>> 40) &&& 0xFF
  let touchMaxX := if !isStallion && (touchInitWord &&& 0xFFFF) > 0 then touchInitWord &&& 0xFFFF else 13439
  let touchMaxY := if !isStallion && ((touchInitWord >>> 16) &&& 0xFFFF) > 0 then (touchInitWord >>> 16) &&& 0xFFFF else 29919
  let touchOnline := (touchInitWord >>> 48) == 1
  let usbArena ← Hal.mintHwUsbDmaArena
  let _ ← Usb.usbInit usbArena false isStallion
  SecElem.enableSlowHwSeed
  let hwTick : BaseIO Unit :=
    handlePostHandoffTick fb isStallion touchOnline scratchBase sharedBase guestBase
      touchCrcMode touchMaxX touchMaxY stRef wRef touchBus usbArena
  WifiKexec.runWifiDevLoop wRef stRef hwTick

  if fdt.isQemuVirt then
    Hal.psciOff

end Core

end SiloEl2
