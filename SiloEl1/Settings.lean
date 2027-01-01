import SiloEl1.Hal
import SiloEl1.Fb
import SiloEl1.SelfTest

/-! Pure Lean 4 Zero-C Silo Settings App (`dev.silo.settings` -> `settings_el1.img`, tag `SSETT001`).
    Supports View 0 (Settings Home + S2MPU + Modem), View 1 (Wi-Fi AP Picker), and View 2 (Wi-Fi Password Keyboard). -/

namespace SiloEl1
namespace Settings

private def stateMagic     : UInt64 := 0x5345545430303031 -- "SETT0001"
private def wifiShmOff     : UInt64 := 1024
private def wifiShmMagic   : UInt32 := 0x57494649 -- "WIFI"
private def wifiJoinOff    : UInt64 := 1536
private def powerShmOff    : UInt64 := 0x0700
private def powerShmMagic  : UInt32 := 0x50575231 -- "PWR1"

-- Local UI actions
private def actOpenWifi    : UInt64 := 1201
private def actPickAp      : UInt64 := 1202 -- arg = ap index 0..7
private def actToggleShow  : UInt64 := 1203

-- Persistent state byte offsets relative to `appStatePa`
private def offView       : UInt64 := 8
private def offKbdMode    : UInt64 := 9
private def offShowPw     : UInt64 := 10
private def offSelRsn     : UInt64 := 11
private def offSelSsidLen : UInt64 := 12
private def offPwLen      : UInt64 := 13
private def offSelSsid    : UInt64 := 16
private def offPw         : UInt64 := 64

private def ensureInit (stPa : UInt64) : BaseIO Unit := do
  if (← Hal.rd64 stPa) != stateMagic then
    Hal.zeroize stPa 160
    Hal.wr64 stPa stateMagic

private def submitWifiJoin (sharedBase stPa : UInt64) : BaseIO Bool := do
  let pwLen ← Hal.rd8 (stPa + offPwLen)
  let rsn ← Hal.rd8 (stPa + offSelRsn)
  if pwLen == 0 && rsn != 0 then return false
  let sl0 ← Hal.rd8 (stPa + offSelSsidLen)
  let sl : UInt64 := if sl0 > 32 then 32 else sl0.toUInt64
  let pl : UInt64 := if pwLen > 64 then 64 else pwLen.toUInt64
  let jr := sharedBase + wifiJoinOff
  Hal.wr8 jr sl.toUInt8
  Hal.wr8 (jr + 1) pl.toUInt8
  Hal.wr8 (jr + 2) 0
  Hal.wr8 (jr + 3) 0
  Hal.zeroize (jr + 4) 96
  Hal.copyMem (jr + 4) (stPa + offSelSsid) sl
  Hal.copyMem (jr + 36) (stPa + offPw) pl
  Hal.dmb
  Hal.clearByteBuf (stPa + offPw) (stPa + offPwLen) 65
  Hal.wr8 (stPa + offView) 1
  return true

private def fmtApLabel (idx : Nat) (apPa : UInt64) : BaseIO String := do
  let slen0 ← Hal.rd8 (apPa + 33)
  let slen : UInt64 := if slen0 > 18 then 18 else slen0.toUInt64
  let ssid0 ← Hal.readLenAscii apPa slen 18
  let ssid := if slen0 > 18 then ssid0 ++ ".." else ssid0
  let rssiRaw ← Hal.rd8 (apPa + 34)
  let rssiStr :=
    if rssiRaw >= 128 then
      let mag := 256 - rssiRaw.toNat
      "-" ++ Nat.repr (if mag > 99 then 99 else mag)
    else
      Nat.repr (if rssiRaw.toNat > 99 then 99 else rssiRaw.toNat)
  let ch ← Hal.rd8 (apPa + 35)
  let rsn ← Hal.rd8 (apPa + 36)
  let sec :=
    if (rsn &&& 0x03) == 0x03 then "WPA2/3)"
    else if (rsn &&& 0x02) != 0 then "WPA3)"
    else if rsn != 0 then "WPA2)"
    else "OPEN)"
  return Nat.repr (idx + 1) ++ ". " ++ ssid ++ " (" ++ Nat.repr ch.toNat ++ "/" ++ rssiStr ++ " " ++ sec

private def renderWifiPicker (s : Fb.Surface) (sharedBase : UInt64) : BaseIO Unit := do
  let wshm := sharedBase + wifiShmOff
  let hasWshm := (← Hal.rd32 wshm) == wifiShmMagic
  let dhcpIp ← if hasWshm then Hal.rd32 (wshm + 4) else pure 0
  let booted ← if hasWshm then Hal.rd8 (wshm + 12) else pure 0
  let apCnt0 ← if hasWshm then Hal.rd8 (wshm + 13) else pure 0
  let apCnt : Nat := if apCnt0 > 8 then 8 else apCnt0.toNat
  let curSsidLen ← if hasWshm then Hal.rd8 (wshm + 15) else pure 0
  let curSsid ← if hasWshm then Hal.readFixedAscii (wshm + 16) 35 else pure ""
  let status0 ← if hasWshm then Hal.readFixedAscii (wshm + 52) 47 else pure ""
  let status := if status0.toUTF8.size > 0 then status0 else "Tap Scan Wi-Fi"

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let btnPad : UInt64 := 24
  let innerW : UInt64 := cardW - btnPad * 2
  let rowH : UInt64 := if s.height >= 2600 then 84 else 72
  let btnH : UInt64 := if s.height >= 2600 then 112 else 96
  let gap : UInt64 := 18
  let rowScale : UInt64 := if s.width >= 1200 then 3 else 2
  let lblScale : UInt64 := if s.width >= 1200 then 3 else 2

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s
  let mut y ← Fb.drawHeaderBar s padX "Wi-Fi" true "ZERO-C EL1"

  -- Section 1: Wi-Fi Networks controls + status
  Fb.drawText s (padX + 8) y 3 "Wi-Fi Networks" Fb.colMuted
  y := y + 42
  let extraRows : UInt64 := if dhcpIp != 0 then 2 else 0
  let sec1H := btnPad * 2 + btnH + 16 + rowH * (1 + extraRows)
  Fb.drawCard s padX y cardW sec1H 28 Fb.colCardBg Fb.colCardBorder
  let mut ry := y + btnPad
  if booted != 0 && curSsidLen > 0 then
    let halfW := (innerW - gap) / 2
    Fb.drawButton s (padX + btnPad) ry halfW btnH "Scan Wi-Fi" 1 13 0 3
    Fb.drawButton s (padX + btnPad + halfW + gap) ry halfW btnH "DHCP" 0 15 0 3
  else
    Fb.drawButton s (padX + btnPad) ry innerW btnH "Scan Wi-Fi" 1 13 0 3
  ry := ry + btnH + 16
  Fb.drawLabeledRow s padX ry cardW rowH "Status" status Fb.colCyan rowScale
  if dhcpIp != 0 then
    ry := ry + rowH
    Fb.drawDivider s (padX + 20) ry (cardW - 40)
    Fb.drawLabeledRow s padX ry cardW rowH "Network" curSsid Fb.colWhite rowScale
    ry := ry + rowH
    Fb.drawDivider s (padX + 20) ry (cardW - 40)
    Fb.drawLabeledRow s padX ry cardW rowH "IP" (Hal.fmtIpv4 dhcpIp) Fb.colGreen rowScale
  y := y + sec1H + 14
  Fb.drawText s (padX + 8) y 2 "Auto-boots Wi-Fi on first scan" Fb.colSubtle
  y := y + 48

  -- Section 2: Available Networks
  Fb.drawText s (padX + 8) y 3 "Available Networks" Fb.colMuted
  y := y + 42
  if apCnt == 0 then
    let sec2H := rowH + 32
    Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
    Fb.drawLabeledRow s padX (y + 16) cardW rowH "Networks" "Tap Scan Wi-Fi to search" Fb.colMuted rowScale
    y := y + sec2H + 14
  else
    let sec2H := btnPad * 2 + apCnt.toUInt64 * btnH + (apCnt - 1).toUInt64 * gap
    Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
    let mut ay := y + btnPad
    for i in [:apCnt] do
      let apPa := wshm + 100 + i.toUInt64 * 40
      let lbl ← fmtApLabel i apPa
      Fb.drawButton s (padX + btnPad) ay innerW btnH lbl 0 actPickAp i.toUInt64 lblScale
      ay := ay + btnH + gap
    y := y + sec2H + 14
  Fb.drawText s (padX + 8) y 2 "Tap a network to enter password or join" Fb.colSubtle
  Fb.setContentBottom s (y + 40)

private def renderWifiKbd (s : Fb.Surface) : BaseIO Unit := do
  let stPa := s.appStatePa
  let kbdMode ← Hal.rd8 (stPa + offKbdMode)
  let showPw ← Hal.rd8 (stPa + offShowPw)
  let rsn ← Hal.rd8 (stPa + offSelRsn)
  let ssidLen ← Hal.rd8 (stPa + offSelSsidLen)
  let pwLen ← Hal.rd8 (stPa + offPwLen)
  let ssid ← Hal.readLenAscii (stPa + offSelSsid) ssidLen.toUInt64 32
  let pwDisp ←
    if pwLen == 0 then pure ""
    else if showPw != 0 then
      let raw ← Hal.readLenAscii (stPa + offPw) pwLen.toUInt64 64
      pure (raw ++ "_")
    else
      pure (Hal.repeatChar '*' pwLen.toNat ++ "_")
  let ph := if showPw != 0 then "Tap keys below (Visible)" else "Tap keys below (Hidden)"
  let canConnect := pwLen > 0 || rsn == 0

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let btnPad : UInt64 := 24
  let innerW : UInt64 := cardW - btnPad * 2
  let rowH : UInt64 := if s.height >= 2600 then 76 else 68
  let btnH : UInt64 := if s.height >= 2600 then 96 else 84
  let gap : UInt64 := 18
  let rowScale : UInt64 := if s.width >= 1200 then 3 else 2

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s
  let mut y ← Fb.drawHeaderBar s padX "Join Wi-Fi" true "ZERO-C EL1"

  Fb.drawText s (padX + 8) y 3 "Credentials" Fb.colMuted
  y := y + 42
  let sec1H := btnPad * 2 + rowH + 16 + 100 + 20 + btnH
  Fb.drawCard s padX y cardW sec1H 28 Fb.colCardBg Fb.colCardBorder
  let mut ry := y + btnPad
  Fb.drawLabeledRow s padX ry cardW rowH "Network" ssid Fb.colWhite rowScale
  ry := ry + rowH + 16
  Fb.drawInputBox s (padX + btnPad) ry innerW 100 "Password" ph pwDisp true 0 0
  ry := ry + 120
  let halfW := (innerW - gap) / 2
  Fb.drawButton s (padX + btnPad) ry halfW btnH (if showPw != 0 then "Hide" else "Show") 0 actToggleShow 0 3
  Fb.drawButton s (padX + btnPad + halfW + gap) ry halfW btnH "Connect" (if canConnect then 1 else 3) Fb.actKbdSubmit 0 3
  y := y + sec1H + 14
  Fb.drawText s (padX + 8) y 2 "Password is zeroized immediately after join" Fb.colSubtle
  y := y + 40

  let kbdEnd ← Fb.drawKeyboard s padX y cardW kbdMode "JOIN"
  Fb.setContentBottom s (kbdEnd + 40)

private def fmtCanaryKind (k : UInt64) : String :=
  if k == 1 then "S2MPU_DMA"
  else if k == 2 then "SHMEM_CLOBBER"
  else if k == 3 then "ROGUE_IPC_CH"
  else if k == 4 then "SILENT_SMS"
  else if k == 5 then "SIM_OTA"
  else if k == 6 then "SIM_STK"
  else if k == 7 then "OEM_PROBE"
  else "UNKNOWN"

private def fmtSignedMa (s16 : UInt32) : String :=
  let v := s16 &&& 0xFFFF
  if (v &&& 0x8000) != 0 then "-" ++ Nat.repr (0x10000 - v.toNat) ++ "mA"
  else "+" ++ Nat.repr v.toNat ++ "mA"

private def fmtDeci (v : UInt32) (unit : String) : String :=
  Nat.repr (v.toNat / 10) ++ "." ++ Nat.repr (v.toNat % 10) ++ unit

private def fmtDurSec (sec : UInt32) : String :=
  let s := sec.toNat
  if s >= 3600 then Nat.repr (s / 3600) ++ "h " ++ Nat.repr ((s % 3600) / 60) ++ "m"
  else if s >= 60 then Nat.repr (s / 60) ++ "m " ++ Nat.repr (s % 60) ++ "s"
  else Nat.repr s ++ "s"

private def renderSettingsHome (s : Fb.Surface) (sharedBase flags pack70 pack71 : UInt64) : BaseIO Unit := do
  let lockdown  := (flags &&& 1) != 0
  let airplane  := ((flags >>> 1) &&& 1) != 0
  let wifiEn    := ((flags >>> 2) &&& 1) != 0
  let cellEn    := ((flags >>> 3) &&& 1) != 0
  let cellUp    := ((flags >>> 4) &&& 1) != 0
  let wifiRdy   := ((flags >>> 5) &&& 1) != 0
  let aocRdy    := ((flags >>> 6) &&& 1) != 0
  let sipOk     := ((flags >>> 7) &&& 1) != 0
  let batChg    := ((flags >>> 12) &&& 1) != 0
  let batPct    := (flags >>> 24) &&& 0xFF
  let btCnt     := (flags >>> 32) &&& 0xFF
  let btNamed   := (flags >>> 40) &&& 0xFF
  let btOk      := ((flags >>> 48) &&& 1) != 0
  let canaryStrict := ((flags >>> 49) &&& 1) != 0
  let canaryKilled := ((flags >>> 50) &&& 1) != 0
  let hasBootPin   := ((flags >>> 51) &&& 1) != 0
  let svcStaged := (flags >>> 52) &&& 0xF
  let svcMask   := (flags >>> 56) &&& 0x1F
  let lockOnSleep  := ((flags >>> 61) &&& 1) != 0
  let svcVmOn   := (svcMask &&& 3) == 3

  let canaryKind := (pack70 >>> 27) &&& 0xF
  let s2Modem := (pack70 >>> 32) &&& 0xF
  let s2Wifi  := (pack70 >>> 36) &&& 0xF
  let s2Cam   := (pack70 >>> 40) &&& 0xF
  let s2Usb   := (pack70 >>> 44) &&& 0xF
  let s2Disp  := (pack70 >>> 48) &&& 0xF
  let canaryCnt := (pack70 >>> 52) &&& 0xFFF

  let pingRtt := pack71 &&& 0xFFFF
  let httpSt  := (pack71 >>> 16) &&& 0xFFFF

  let wshm := sharedBase + wifiShmOff
  let hasWshm := (← Hal.rd32 wshm) == wifiShmMagic
  let dhcpIp ← if hasWshm then Hal.rd32 (wshm + 4) else pure 0
  let curSsid ← if hasWshm then Hal.readFixedAscii (wshm + 16) 32 else pure ""

  let pshm := sharedBase + powerShmOff
  let hasPshm := (← Hal.rd32 pshm) == powerShmMagic
  let pFlags   ← if hasPshm then Hal.rd32 (pshm + 4)  else pure 0
  let pVcell   ← if hasPshm then Hal.rd32 (pshm + 8)  else pure 0
  let pCurr    ← if hasPshm then Hal.rd32 (pshm + 12) else pure 0
  let pTemp    ← if hasPshm then Hal.rd32 (pshm + 20) else pure 0
  let pOnSec   ← if hasPshm then Hal.rd32 (pshm + 24) else pure 0
  let pSlpSec  ← if hasPshm then Hal.rd32 (pshm + 28) else pure 0
  let pAwkMah10 ← if hasPshm then Hal.rd32 (pshm + 32) else pure 0
  let pSlpMah10 ← if hasPshm then Hal.rd32 (pshm + 36) else pure 0
  let pEstH10  ← if hasPshm then Hal.rd32 (pshm + 40) else pure 0
  let pLastMw  ← if hasPshm then Hal.rd32 (pshm + 48) else pure 0
  let saverMan := (pFlags &&& 8) != 0
  let saverAuto := (pFlags &&& 16) != 0
  let lim80On  := (pFlags &&& 32) != 0
  let lim80Held := (pFlags &&& 64) != 0

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let btnPad : UInt64 := 24
  let innerW : UInt64 := cardW - btnPad * 2
  let rowH : UInt64 := if s.height >= 2600 then 78 else 68
  let btnH : UInt64 := if s.height >= 2600 then 104 else 88
  let gap : UInt64 := 18
  let rowScale : UInt64 := if s.width >= 1200 then 3 else 2

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s
  let mut y ← Fb.drawHeaderBar s padX "Settings" true "ZERO-C EL1"

  -- Section 1: Security, Boot PIN & Modem Canary
  Fb.drawText s (padX + 8) y 3 "Security" Fb.colMuted
  y := y + 42
  let pinBtnRows : UInt64 := if hasBootPin then 3 else 1
  let sec1H := btnPad * 2 + rowH * 4 + btnH * (3 + pinBtnRows) + gap * (3 + pinBtnRows) + 12
  Fb.drawCard s padX y cardW sec1H 28 Fb.colCardBg Fb.colCardBorder
  let mut sy := y + btnPad
  let shieldLbl := if lockdown then "Shield: Lockdown OK" else "Shield: Standard"
  Fb.drawText s (padX + btnPad) (sy + 16) 3 shieldLbl (if lockdown then Fb.colGreen else Fb.colWhite)
  sy := sy + rowH + 12
  Fb.drawToggleRow s (padX + btnPad) sy innerW btnH "Lockdown (Shield)" lockdown 1 0 rowScale
  sy := sy + btnH + gap
  Fb.drawDivider s (padX + 20) sy (cardW - 40)
  let pinStatusStr := if hasBootPin then "Active (BFU Lock)" else "None (Auto-Boot)"
  Fb.drawLabeledRow s padX sy cardW rowH "Boot PIN" pinStatusStr (if hasBootPin then Fb.colGreen else Fb.colAmber) rowScale
  sy := sy + rowH + gap
  if hasBootPin then
    let halfW := (innerW - gap) / 2
    Fb.drawButton s (padX + btnPad) sy halfW btnH "Change PIN" 1 41 0 3
    Fb.drawButton s (padX + btnPad + halfW + gap) sy halfW btnH "Remove PIN" 2 42 0 3
    sy := sy + btnH + gap
    Fb.drawToggleRow s (padX + btnPad) sy innerW btnH "Lock on Sleep" lockOnSleep 43 0 rowScale
    sy := sy + btnH + gap
    Fb.drawButton s (padX + btnPad) sy innerW btnH "Lock Now" 0 44 0 3
    sy := sy + btnH + gap
  else
    Fb.drawButton s (padX + btnPad) sy innerW btnH "Set Boot PIN" 1 41 0 3
    sy := sy + btnH + gap
  Fb.drawDivider s (padX + 20) sy (cardW - 40)
  let canaryStatusStr :=
    if canaryKilled then
      "KILLED: " ++ fmtCanaryKind canaryKind ++ " (#" ++ Nat.repr canaryCnt.toNat ++ ")"
    else if canaryCnt > 0 then
      "ALERT: " ++ fmtCanaryKind canaryKind ++ " (#" ++ Nat.repr canaryCnt.toNat ++ ")"
    else
      "ARMED (0 alerts)"
  let canaryStatusCol :=
    if canaryKilled then Fb.colBtnDestBdr
    else if canaryCnt > 0 then Fb.colAmber
    else Fb.colGreen
  Fb.drawLabeledRow s padX sy cardW rowH "Modem Canary" canaryStatusStr canaryStatusCol rowScale
  sy := sy + rowH
  let policyStr := if canaryStrict then "Strict Hard-Kill" else "Alert+Drop"
  Fb.drawLabeledRow s padX sy cardW rowH "Canary Mode" policyStr (if canaryStrict then Fb.colCyan else Fb.colAmber) rowScale
  sy := sy + rowH
  Fb.drawToggleRow s (padX + btnPad) sy innerW btnH "Canary Strict Kill" canaryStrict 38 0 rowScale
  sy := sy + btnH + gap
  Fb.drawButton s (padX + btnPad) sy innerW btnH "Clear Canary Lock" (if canaryKilled then 2 else 0) 39 0 3
  y := y + sec1H + 14
  Fb.drawText s (padX + 8) y 2 "Hardware-enforced Silo Shield + Baseband Canary" Fb.colSubtle
  y := y + 44

  -- Section 2: Radios
  Fb.drawText s (padX + 8) y 3 "Radios" Fb.colMuted
  y := y + 42
  if airplane then
    let sec2H := btnPad * 2 + btnH + gap + rowH * 3 + gap + btnH
    Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
    let mut ry := y + btnPad
    Fb.drawToggleRow s (padX + btnPad) ry innerW btnH "Airplane Mode" true 2 0 rowScale
    ry := ry + btnH + gap
    Fb.drawLabeledRow s padX ry cardW rowH "Wi-Fi" "Off (Airplane Mode)" Fb.colMuted rowScale
    ry := ry + rowH
    Fb.drawLabeledRow s padX ry cardW rowH "Wi-Fi Status" "Disabled (Airplane)" Fb.colMuted rowScale
    ry := ry + rowH
    Fb.drawButton s (padX + btnPad) ry innerW btnH "Wi-Fi Networks >" 3 0 0 3
    ry := ry + btnH + gap
    Fb.drawLabeledRow s padX ry cardW rowH "Cellular" "Off (Airplane Mode)" Fb.colMuted rowScale
    y := y + sec2H + 14
  else
    let ipRows : UInt64 := if dhcpIp != 0 then 2 else 0
    let sec2H := btnPad * 2 + btnH * 5 + gap * 5 + rowH * (2 + ipRows)
    Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
    let mut ry := y + btnPad
    Fb.drawToggleRow s (padX + btnPad) ry innerW btnH "Airplane Mode" false 2 0 rowScale
    ry := ry + btnH + gap
    Fb.drawToggleRow s (padX + btnPad) ry innerW btnH "Wi-Fi" wifiEn 3 0 rowScale
    ry := ry + btnH + gap
    let wStat := if wifiRdy then "Connected" else if wifiEn then "Searching" else "Off"
    Fb.drawLabeledRow s padX ry cardW rowH "Wi-Fi Status" wStat (if wifiRdy then Fb.colGreen else Fb.colMuted) rowScale
    ry := ry + rowH
    if dhcpIp != 0 then
      Fb.drawLabeledRow s padX ry cardW rowH "Wi-Fi Network" curSsid Fb.colWhite rowScale
      ry := ry + rowH
      Fb.drawLabeledRow s padX ry cardW rowH "Wi-Fi IP" (Hal.fmtIpv4 dhcpIp) Fb.colCyan rowScale
      ry := ry + rowH
    Fb.drawButton s (padX + btnPad) ry innerW btnH "Wi-Fi Networks >" 1 actOpenWifi 0 3
    ry := ry + btnH + gap
    let btStat :=
      if btOk then
        Nat.repr btCnt.toNat ++ " BLE" ++ (if btNamed > 0 then " (" ++ Nat.repr btNamed.toNat ++ " named)" else " (HCI OK)")
      else "Ready (Tap Scan)"
    Fb.drawLabeledRow s padX ry cardW rowH "Bluetooth 5.4" btStat (if btOk then Fb.colGreen else Fb.colMuted) rowScale
    ry := ry + rowH
    Fb.drawButton s (padX + btnPad) ry innerW btnH "Scan BLE 5.4" 0 34 0 3
    ry := ry + btnH + gap
    Fb.drawToggleRow s (padX + btnPad) ry innerW btnH "Cellular" cellEn 4 0 rowScale
    y := y + sec2H + 14
  Fb.drawText s (padX + 8) y 2 "Airplane Mode disables radio toggles while preserving preferences" Fb.colSubtle
  y := y + 44

  -- Section 3: Radio & S2MPU
  Fb.drawText s (padX + 8) y 3 "Radio & S2MPU" Fb.colMuted
  y := y + 42
  let sec3H := btnPad * 2 + rowH * 10 + gap * 4 + btnH * 3
  Fb.drawCard s padX y cardW sec3H 28 Fb.colCardBg Fb.colCardBorder
  let mut ry := y + btnPad
  Fb.drawLabeledRow s padX ry cardW rowH "MODEM" (Hal.fmtS2mpu s2Modem) Fb.colCyan rowScale; ry := ry + rowH
  Fb.drawLabeledRow s padX ry cardW rowH "WIFI"  (Hal.fmtS2mpu s2Wifi)  Fb.colCyan rowScale; ry := ry + rowH
  Fb.drawLabeledRow s padX ry cardW rowH "CAM"   (Hal.fmtS2mpu s2Cam)   Fb.colCyan rowScale; ry := ry + rowH
  Fb.drawLabeledRow s padX ry cardW rowH "USB"   (Hal.fmtS2mpu s2Usb)   Fb.colCyan rowScale; ry := ry + rowH
  Fb.drawLabeledRow s padX ry cardW rowH "DISP"  (Hal.fmtS2mpu s2Disp)  Fb.colCyan rowScale; ry := ry + rowH
  let svcLbl :=
    if svcStaged >= 5 then
      if svcVmOn then "5/5 0-RWX (Net+Voice)" else "5/5 0-RWX (Standby)"
    else "0/5"
  Fb.drawLabeledRow s padX ry cardW rowH "Service VMs" svcLbl (if svcVmOn then Fb.colGreen else Fb.colCyan) rowScale; ry := ry + rowH
  let sipLbl := if sipOk then "SIP REG OK" else if wifiRdy || cellUp then "Standby" else "Offline"
  Fb.drawLabeledRow s padX ry cardW rowH "SIP Trunk" sipLbl (if sipOk then Fb.colGreen else Fb.colMuted) rowScale; ry := ry + rowH
  Fb.drawLabeledRow s padX ry cardW rowH "AoC Audio" (if aocRdy then "Ready" else "Muted / Init") Fb.colWhite rowScale; ry := ry + rowH
  let batLbl :=
    if batPct <= 100 then
      Nat.repr batPct.toNat ++ "%" ++ (if batChg then " (CHG)" else "")
    else "--"
  Fb.drawLabeledRow s padX ry cardW rowH "Battery" batLbl Fb.colGreen rowScale; ry := ry + rowH
  Fb.drawDivider s (padX + 20) ry (cardW - 40); ry := ry + gap
  Fb.drawToggleRow s (padX + btnPad) ry innerW btnH "Isolated Net+Voice VMs" svcVmOn 35 0 rowScale
  ry := ry + btnH + gap
  let halfW := (innerW - gap) / 2
  Fb.drawButton s (padX + btnPad) ry halfW btnH "Boot 5G Modem" (if !airplane then 1 else 3) 5 0 3
  Fb.drawButton s (padX + btnPad + halfW + gap) ry halfW btnH "Lock Modem" 0 6 0 3
  ry := ry + btnH + gap
  Fb.drawLabeledRow s padX ry cardW rowH "Network" (Hal.fmtNetSummary cellUp wifiRdy pingRtt httpSt) Fb.colWhite rowScale
  ry := ry + rowH + gap
  Fb.drawButton s (padX + btnPad) ry innerW btnH "Fetch Web" 0 7 0 3
  y := y + sec3H + 14
  Fb.drawText s (padX + 8) y 2 "Live Stage-2 peripheral isolation status" Fb.colSubtle
  y := y + 48

  -- Section 3b: Battery & Power Preservation
  Fb.drawText s (padX + 8) y 3 "Battery & Power" Fb.colMuted
  y := y + 42
  let secBatH := btnPad * 2 + rowH * 5 + gap * 3 + btnH * 2
  Fb.drawCard s padX y cardW secBatH 28 Fb.colCardBg Fb.colCardBorder
  let mut by_ := y + btnPad
  let batSummary :=
    if batPct <= 100 then
      Nat.repr batPct.toNat ++ "%" ++
      (if lim80Held then " (Held 80%)" else if batChg then " (CHG)" else "") ++
      (if pVcell > 0 then " " ++ Nat.repr pVcell.toNat ++ "mV" else "")
    else "--"
  Fb.drawLabeledRow s padX by_ cardW rowH "Charge" batSummary (if lim80Held then Fb.colCyan else Fb.colGreen) rowScale
  by_ := by_ + rowH
  let liveDraw :=
    if hasPshm && pVcell > 0 then
      let cAbs := if (pCurr &&& 0x8000) != 0 then 0x10000 - (pCurr &&& 0xFFFF).toNat else (pCurr &&& 0xFFFF).toNat
      let mw := (pVcell.toNat * cAbs) / 1000
      fmtSignedMa pCurr ++ " (" ++ Nat.repr mw ++ "mW) " ++ fmtDeci pTemp "C"
    else "--"
  Fb.drawLabeledRow s padX by_ cardW rowH "Live Draw" liveDraw Fb.colWhite rowScale
  by_ := by_ + rowH
  let usageStr :=
    if hasPshm then
      "On " ++ fmtDurSec pOnSec ++ " (" ++ fmtDeci pAwkMah10 "mAh) / Slp " ++ fmtDurSec pSlpSec
    else "--"
  Fb.drawLabeledRow s padX by_ cardW rowH "Usage" usageStr Fb.colCyan rowScale
  by_ := by_ + rowH
  let estStr :=
    if pEstH10 > 0 then "~" ++ fmtDeci pEstH10 "h remaining"
    else if pLastMw > 0 then "Last bench: " ++ Nat.repr pLastMw.toNat ++ "mW"
    else if pSlpMah10 > 0 then "Sleep: " ++ fmtDeci pSlpMah10 "mAh"
    else "Collecting..."
  Fb.drawLabeledRow s padX by_ cardW rowH "Estimate" estStr Fb.colMuted rowScale
  by_ := by_ + rowH
  let saverStatus := if saverMan then "ON (Manual)" else if saverAuto then "ON (Auto <20%)" else "OFF"
  Fb.drawLabeledRow s padX by_ cardW rowH "Saver Mode" saverStatus (if saverMan || saverAuto then Fb.colAmber else Fb.colMuted) rowScale
  by_ := by_ + rowH + gap
  Fb.drawToggleRow s (padX + btnPad) by_ innerW btnH "Battery Saver" (saverMan || saverAuto) 45 0 rowScale
  by_ := by_ + btnH + gap
  Fb.drawToggleRow s (padX + btnPad) by_ innerW btnH "80% Charge Limit" lim80On 46 0 rowScale
  y := y + secBatH + 14
  Fb.drawText s (padX + 8) y 2 "80% limit holds MAX77779 buck-only; Battery Saver auto-enables <20%" Fb.colSubtle
  y := y + 48

  -- Section 4: System / Dual-Boot
  Fb.drawText s (padX + 8) y 3 "System / Dual-Boot" Fb.colMuted
  y := y + 42
  let sec4H := btnPad * 2 + btnH
  Fb.drawCard s padX y cardW sec4H 28 Fb.colCardBg Fb.colCardBorder
  Fb.drawButton s (padX + btnPad) (y + btnPad) innerW btnH "Reboot to Android (Slot A)" 2 33 0 3
  y := y + sec4H + 14
  Fb.drawText s (padX + 8) y 2 "Fail-closed A/B switch to Stock Android (Slot A)" Fb.colSubtle
  Fb.setContentBottom s (y + 40)

private def runInteractive (sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  let evType ← Hal.shmRd64 sharedBase 65
  let evX    ← Hal.shmRd64 sharedBase 66
  let evY    ← Hal.shmRd64 sharedBase 67
  let flags  ← Hal.shmRd64 sharedBase 68
  let pack70 ← Hal.shmRd64 sharedBase 70
  let pack71 ← Hal.shmRd64 sharedBase 71
  let (w, h) ← Fb.readViewport sharedBase

  let stPa := guestBase + Fb.appStateOffset
  ensureInit stPa

  let mut scrollY ← Fb.getScroll guestBase
  if evType == 2 then
    scrollY ← Fb.applyScrollDelta guestBase h evX
  else if evType == 4 then
    Hal.wr8 (stPa + offView) 0
    Hal.clearByteBuf (stPa + offPw) (stPa + offPwLen) 65
    scrollY := 0
    Fb.setScroll guestBase 0

  let s0 := Fb.mkSurface guestBase w h scrollY
  if s0.fbPa + s0.fbBytes > guestLimit then
    let _ ← Hal.callHvc 4 0 0 0
    return ()

  let mut actId : UInt64 := 0
  let mut actArg : UInt64 := 0
  let view ← Hal.rd8 (stPa + offView)

  if evType == 1 then
    let (a, b) ← Fb.hitTest s0 evX evY
    if view == 1 then
      if a == Fb.actBackLocal then
        Hal.wr8 (stPa + offView) 0
        scrollY := 0; Fb.setScroll guestBase 0
      else if a == actPickAp then
        let wshm := sharedBase + wifiShmOff
        if (← Hal.rd32 wshm) == wifiShmMagic then
          let apCnt ← Hal.rd8 (wshm + 13)
          if b < apCnt.toUInt64 && b < 8 then
            let apPa := wshm + 100 + b * 40
            let sl0 ← Hal.rd8 (apPa + 33)
            let sl : UInt64 := if sl0 > 32 then 32 else sl0.toUInt64
            let rsn ← Hal.rd8 (apPa + 36)
            Hal.zeroize (stPa + offSelSsid) 33
            Hal.copyMem (stPa + offSelSsid) apPa sl
            Hal.wr8 (stPa + offSelSsidLen) sl.toUInt8
            Hal.wr8 (stPa + offSelRsn) rsn
            Hal.clearByteBuf (stPa + offPw) (stPa + offPwLen) 65
            if rsn == 0 then
              if ← submitWifiJoin sharedBase stPa then
                actId := 14
            else
              Hal.wr8 (stPa + offView) 2
              Hal.wr8 (stPa + offKbdMode) 0
              Hal.wr8 (stPa + offShowPw) 0
              scrollY := 0; Fb.setScroll guestBase 0
      else
        actId := a; actArg := b
    else if view == 2 then
      if a == Fb.actBackLocal then
        Hal.clearByteBuf (stPa + offPw) (stPa + offPwLen) 65
        Hal.wr8 (stPa + offView) 1
        scrollY := 0; Fb.setScroll guestBase 0
      else if a == actToggleShow then
        let cur ← Hal.rd8 (stPa + offShowPw)
        Hal.wr8 (stPa + offShowPw) (cur ^^^ 1)
      else if a == Fb.actKbdShift then
        Hal.wr8 (stPa + offKbdMode) b.toUInt8
      else if a == Fb.actKbdSym then
        Hal.wr8 (stPa + offKbdMode) 2
      else if a == Fb.actKbdSpc then
        Hal.pushByteBuf (stPa + offPw) (stPa + offPwLen) 64 0x20
      else if a == Fb.actKbdBksp then
        Hal.popByteBuf (stPa + offPw) (stPa + offPwLen)
      else if a == Fb.actKbdClr then
        Hal.clearByteBuf (stPa + offPw) (stPa + offPwLen) 65
      else if a == Fb.actKbdChar then
        Hal.pushByteBuf (stPa + offPw) (stPa + offPwLen) 64 b.toUInt8
      else if a == Fb.actKbdSubmit then
        if ← submitWifiJoin sharedBase stPa then
          scrollY := 0; Fb.setScroll guestBase 0
          actId := 14
    else
      if a == Fb.actBackLocal then
        actId := 27
      else if a == actOpenWifi then
        Hal.wr8 (stPa + offView) 1
        scrollY := 0; Fb.setScroll guestBase 0
        let wshm := sharedBase + wifiShmOff
        if (← Hal.rd32 wshm) != wifiShmMagic || (← Hal.rd8 (wshm + 13)) == 0 then
          actId := 13
      else
        actId := a; actArg := b
  else if evType == 3 && evX > 0 then
    let klen := if evX > 32 then 32 else evX.toNat
    if view == 2 then
      for i in [:klen] do
        let b ← Hal.rd8 (sharedBase + 73 * 8 + i.toUInt64)
        if b == 0x08 || b == 0x7F then
          Hal.popByteBuf (stPa + offPw) (stPa + offPwLen)
        else if b == 0x15 then
          Hal.clearByteBuf (stPa + offPw) (stPa + offPwLen) 65
        else if b == 0x1B then
          Hal.clearByteBuf (stPa + offPw) (stPa + offPwLen) 65
          Hal.wr8 (stPa + offView) 1
          scrollY := 0; Fb.setScroll guestBase 0
          break
        else if b == 0x0D || b == 0x0A then
          if ← submitWifiJoin sharedBase stPa then
            scrollY := 0; Fb.setScroll guestBase 0
            actId := 14
          break
        else if b >= 0x20 && b <= 0x7E then
          Hal.pushByteBuf (stPa + offPw) (stPa + offPwLen) 64 b
    else
      let k0 ← Hal.rd8 (sharedBase + 73 * 8)
      if k0 == 0x1B then
        if view == 1 then
          Hal.wr8 (stPa + offView) 0
          scrollY := 0; Fb.setScroll guestBase 0
        else
          actId := 27

  let s := Fb.mkSurface guestBase w h scrollY
  if (evType == 1 || evType == 3) && actId != 0 then
    Fb.submitActionOnly sharedBase s 4 actId actArg
    return ()
  let viewNow ← Hal.rd8 (stPa + offView)
  if viewNow == 1 then
    renderWifiPicker s sharedBase
  else if viewNow == 2 then
    renderWifiKbd s
  else
    renderSettingsHome s sharedBase flags pack70 pack71
  Fb.submitInteractiveFrame sharedBase s 4 actId actArg

private def testCaps (sharedBase : UInt64) : BaseIO Bool := do
  let mut ok ← Hal.capExpectContains sharedBase 101 "clock.now" "{}" "\"monoMs\":"
  ok := ok && (← Hal.capExpectContains sharedBase 102 "ble.state" "{}" "\"state\":\"")
  ok := ok && (← Hal.capExpectContains sharedBase 103 "http.get" "{\"url\":\"https://example.org/\"}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 104 "keychain.get" "{\"key\":\"fb_test\"}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 105 "key.create" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 106 "audio.open" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 107 "camera.list" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 108 "cloudkit.save" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 109 "push.register" "{}" "\"kind\":\"denied\"")
  return ok

@[export silo_el1_app_main]
def appMain (secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  if (← Hal.shmRd64 sharedBase 64) == 1 then
    runInteractive sharedBase guestBase guestLimit
  else
    SelfTest.runAll secretAddr sharedBase guestBase guestLimit testCaps (fun s => renderSettingsHome s sharedBase 0 0 0)

end Settings
end SiloEl1
