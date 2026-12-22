import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloEl2.Bluetooth — Pure-Lean 4 Broadcom `BCM4390` Bluetooth 5.4 HCI UART Driver & BLE Broker

Target: Google Pixel 9 Pro XL (`komodo`, Tensor G4 / `zumapro`) & Pixel 10a (`stallion`, zero Linux).
Radio:  Broadcom `BCM4390` Combo Wi-Fi 7 + Bluetooth 5.4 (Bluetooth HCI UART side).
Bus:    `serial_18: serial@155D0000` (`BLK_ALIVE APM_USI1_INT_UART`, 256 B FIFO, always-on domain).

Ported from `stallion-bringup:drivers/bt/SiloBluetooth.lean` onto `SiloEl2.Hal` / `SiloEl2.Console`.
Exposes:
  - Low-level SError-safe `probeSafe`, `powerAndHciProbe`, `readBdAddr`, `powerOff`,
    `leScanStart`, `leScanStop`, `lePollAdv`, `lePollAdvParsed`
  - Structured broker entrypoints (`bleState`, `bleScan`, plus `bleConnect`/`bleSubscribe`/
    `bleWrite`/`bleRead`/`bleClose` returning clean `.unsupported` errors until ATT/GATT/L2CAP lands)

Freestanding EL2 invariants:
  - 0 new C externs (uses `SiloEl2.Hal.rd32` / `wr32` / `probeRd32` / `delayMs` / `timeMs`)
  - 0 edits to `MUX_CLKCMU_APM_FUNC` (preserves live `APM_NOC` & `APM_I3C_PMIC` clocks!)
  - Strictly RMWs ONLY `gpa5-6` read / `gpn8-0` / `gpn9-0` / `gpp24-3` (never disturbs `gpa3` modem SPMI!)
-/

namespace SiloEl2

namespace Bluetooth

/-! ## 1. Hardware MMIO & Timing Primitives (`SiloEl2.Hal`) -/

@[inline] private def hwRead32 (addr : UInt64) : BaseIO UInt32 := Hal.rd32 addr
@[inline] private def hwWrite32 (addr : UInt64) (val : UInt32) : BaseIO Unit := Hal.wr32 addr val
@[inline] private def delayMs (ms : UInt64) : BaseIO Unit := Hal.delayMs ms

/-! ## 2. Verified `BLK_ALIVE` Bluetooth Hardware Map (`komodo` / `stallion` / `zumapro`) -/

-- `CMU_APM` (`0x15400000`, `BLK_ALIVE` always-on)
def cmuApmBase          : UInt64 := 0x15400000
def cmuApmMuxFunc       : UInt64 := 0x15401000 -- CLK_CON_MUX_MUX_CLKCMU_APM_FUNC (READ-ONLY!)
def cmuApmMuxFuncSrc    : UInt64 := 0x15401004 -- CLK_CON_MUX_MUX_CLKCMU_APM_FUNCSRC (READ-ONLY!)
def cmuApmDivUsi1Uart   : UInt64 := 0x15401818 -- CLK_CON_DIV_DIV_CLK_APM_USI1_UART (DIVRATIO[6:0], BUSY[16], AUTO[28])
def cmuApmGatFunc       : UInt64 := 0x154020D4 -- CLK_CON_GAT_GATE_CLKCMU_APM_FUNC
def cmuApmGatUsi1Ipclk  : UInt64 := 0x154020F4 -- CLK_CON_GAT_GOUT_BLK_APM_UID_APM_USI1_UART_INT_IPCLKPORT_IPCLK
def cmuApmGatUsi1Pclk   : UInt64 := 0x154020F8 -- CLK_CON_GAT_GOUT_BLK_APM_UID_APM_USI1_UART_INT_IPCLKPORT_PCLK
def cmuApmGatUsi1Rst    : UInt64 := 0x15402148 -- CLK_CON_GAT_GOUT_BLK_APM_UID_RSTNSYNC_SR_CLK_APM_USI1_UART_INT_IPCLKPORT_CLK
def cmuApmQchUsi1       : UInt64 := 0x1540306C -- QCH_CON_APM_USI1_UART_INT_QCH (ENABLE[0], CLOCK_REQ[1])

-- `SYSREG_APM` (`0x154204E0` + `samsung,usi-offset = <0x04>`)
def sysregApmUsi1Uart   : UInt64 := 0x154204E4 -- USI_SW_CONF[2:0] = 0x1 (USI_UART_SW_CONF)

-- `serial_18: serial@155D0000` (`BLK_ALIVE APM_USI1_INT_UART`, 256 B FIFO, dedicated BT pads)
def uart18Base          : UInt64 := 0x155D0000

-- Exynos USI v2 UART Register Offsets
def regUlcon            : UInt64 := 0x00 -- Line Control (8N1 = 0x3)
def regUcon             : UInt64 := 0x04 -- Control (S5PV210_UCON_DEFAULT = 0x385)
def regUfcon            : UInt64 := 0x08 -- FIFO Control (FIFOMODE[0], RESETRX[1], RESETTX[2])
def regUmcon            : UInt64 := 0x0C -- Modem Control (AFC[4], RTS[0])
def regUtrstat          : UInt64 := 0x10 -- TX/RX Status (TXE[2], TXFE[1], RXDR[0])
def regUerstat          : UInt64 := 0x14 -- RX Error Status (W/R clear)
def regUfstat           : UInt64 := 0x18 -- FIFO Status (TXFULL[24], TXCNT[23:16], RXFULL[8], RXCNT[7:0])
def regUmstat           : UInt64 := 0x1C -- Modem Status (CTS[0])
def regUtxh             : UInt64 := 0x20 -- TX Holding Register
def regUrxh             : UInt64 := 0x24 -- RX Holding Register
def regUbrdiv           : UInt64 := 0x28 -- Baud Rate Divisor (integer part)
def regUfracval         : UInt64 := 0x2C -- Fractional Baud Divisor (`has_fracval = 1`, 4-bit `0..15`)
def regUintp            : UInt64 := 0x30 -- Interrupt Pending (W1C)
def regUintsp           : UInt64 := 0x34 -- Interrupt Source Pending (W1C)
def regUintm            : UInt64 := 0x38 -- Interrupt Mask (`0xF` = all masked)
def regUsiCon           : UInt64 := 0xC4 -- USI_CON: active-high USI_RESET[0] (write 1 then 0)
def regUsiOption        : UInt64 := 0xC8 -- USI_OPTION: HWACG CLKREQ_ON[1]=1, CLKSTOP_ON[2]=0

-- `GPIO_CUSTOM_ALIVE` (`pinctrl_1@15060000`, always-on)
def gpioGpn8Con         : UInt64 := 0x15060100 -- gpn8-0 = BT_REG_ON (`shutdown-gpios`, ACTIVE_HIGH)
def gpioGpn8Dat         : UInt64 := 0x15060104
def gpioGpn8Pud         : UInt64 := 0x15060108
def gpioGpn9Con         : UInt64 := 0x15060120 -- gpn9-0 = BT_DEV_WAKE (`device-wakeup-gpios`, ACTIVE_HIGH)
def gpioGpn9Dat         : UInt64 := 0x15060124
def gpioGpn9Pud         : UInt64 := 0x15060128

-- `GPIO_FAR_ALIVE` (`pinctrl_2@154E0000`, always-on)
def gpioGpa5Con         : UInt64 := 0x154E0000 -- gpa5-6 = BT_HOST_WAKE (`host-wakeup-gpios`, ACTIVE_HIGH)
def gpioGpa5Dat         : UInt64 := 0x154E0004 -- bit 6 (strictly read-only; bits 0..3 belong to Modem/WLAN!)

-- `GPIO_PERIC1` (`pinctrl_12@10C40000`, always-on): `gpp24-3` = `bt-ble-dbo-le` D-Flip-Flop latch enable
def gpioGpp24Con        : UInt64 := 0x10C40060 -- bits [15:12] = pin 3 (1 = OUTPUT)
def gpioGpp24Dat        : UInt64 := 0x10C40064 -- bit 3 (0x08) = bt-ble-dbo-le
def gpioGpp24Pud        : UInt64 := 0x10C40068 -- bits [15:12] = pin 3 (0 = PULL_NONE)

-- Clock & UART Baud Constants (`ext_24_5m = 24,576,000 Hz`, `115200 8N1`)
def oscClkHz            : UInt64 := 24576000
def hciInitBaud         : UInt64 := 115200
def uart115200Ubrdiv    : UInt64 := 12
def uart115200Ufracval  : UInt64 := 5
def uart115200Ufrac25m  : UInt64 := 9

-- UART Configuration Values
def ulcon8n1            : UInt32 := 0x00000003
def uconDefault         : UInt32 := 0x00000385
def ufconReset          : UInt32 := 0x00000007
def ufconEnable         : UInt32 := 0x00000001
def umconAfcOn          : UInt32 := 0x00000011
def umconNoAfcRts       : UInt32 := 0x00000001
def usiSwConfUart       : UInt32 := 0x00000001
def usiOptionClkReqOn   : UInt32 := 0x00000002

-- Bluetooth HCI H4 Packet Types & Standard Commands (Core Spec v5.4 Vol 4 Part E)
def hciPktCmd           : UInt32 := 0x01
def hciPktEvt           : UInt32 := 0x04
def hciEvtCmdComplete   : UInt32 := 0x0E
def hciEvtLeMeta        : UInt64 := 0x3E
def hciLeSubAdvReport   : UInt64 := 0x02

def hciOpSetEventMask    : UInt64 := 0x0C01
def hciOpReset           : UInt64 := 0x0C03
def hciOpReadLocalVer    : UInt64 := 0x1001
def hciOpReadBdAddr      : UInt64 := 0x1009
def hciOpLeSetEventMask  : UInt64 := 0x2001
def hciOpLeSetScanParams : UInt64 := 0x200B
def hciOpLeSetScanEnable : UInt64 := 0x200C

-- BLE scan parameters (active scan = 0x01 for SCAN_RSP names, 60 ms interval / 30 ms window)
def bleScanPassive      : UInt32 := 0x00
def bleScanActive       : UInt32 := 0x01
def bleScanIntervalLo   : UInt32 := 0x60
def bleScanIntervalHi   : UInt32 := 0x00
def bleScanWindowLo     : UInt32 := 0x30
def bleScanWindowHi     : UInt32 := 0x00
def bleOwnAddrPublic    : UInt32 := 0x00
def bleFilterAcceptAll  : UInt32 := 0x00

def btMfgBroadcom       : UInt64 := 0x000F

/-! ## 3. Pure Baud Math, HCI Validation, AD Parsing & Kernel-Checked `decide` Proofs -/

def calcUartUbrdiv (clkHz baud : UInt64) : UInt64 :=
  if baud == 0 then 0
  else
    let q := clkHz / (16 * baud)
    if q > 0 then q - 1 else 0

def calcUartUfracval (clkHz baud : UInt64) : UInt64 :=
  if baud == 0 then 0
  else (clkHz / baud) &&& 15

def achievedBaud (clkHz ubrdiv ufracval : UInt64) : UInt64 :=
  let denom := 16 * (ubrdiv + 1) + (ufracval &&& 15)
  if denom == 0 then 0 else clkHz / denom

def selectApmUartDivRatio (funcSel srcSel : UInt64) : UInt64 :=
  if (funcSel &&& 3) == 1 then
    match srcSel &&& 3 with
    | 0 => 15
    | 1 => 7
    | 2 => 1
    | _ => 3
  else 0

def hciOpcode (ogf ocf : UInt64) : UInt64 :=
  ((ogf &&& 0x3F) <<< 10) ||| (ocf &&& 0x3FF)

def isValidHciCmdComplete (pktType evtCode paramLen opLo opHi status expectedOp minParamLen : UInt64) : Bool :=
  pktType == 0x04 &&
  evtCode == 0x0E &&
  paramLen >= minParamLen &&
  (((opHi &&& 0xFF) <<< 8) ||| (opLo &&& 0xFF)) == expectedOp &&
  status == 0x00

def le16 (lo hi : UInt64) : UInt64 :=
  ((hi &&& 0xFF) <<< 8) ||| (lo &&& 0xFF)

def packBdAddr48 (bd0 bd1 bd2 bd3 bd4 bd5 : UInt64) : UInt64 :=
  ((bd5 &&& 0xFF) <<< 40) |||
  ((bd4 &&& 0xFF) <<< 32) |||
  ((bd3 &&& 0xFF) <<< 24) |||
  ((bd2 &&& 0xFF) <<< 16) |||
  ((bd1 &&& 0xFF) <<< 8)  |||
  (bd0 &&& 0xFF)

def packBtProbeResult (resetOk verOk bdOk mfgId16 lmpSub16 hciVer8 rxCount16 : UInt64) : UInt64 :=
  ((resetOk &&& 1) <<< 63)       |||
  ((verOk &&& 1) <<< 62)         |||
  ((bdOk &&& 1) <<< 61)          |||
  ((mfgId16 &&& 0xFFFF) <<< 40)  |||
  ((lmpSub16 &&& 0xFFFF) <<< 24) |||
  ((hciVer8 &&& 0xFF) <<< 16)    |||
  (rxCount16 &&& 0xFFFF)

def packLeAdvReport (ok rssi addr48 : UInt64) : UInt64 :=
  ((ok &&& 1) <<< 63)      |||
  ((rssi &&& 0xFF) <<< 56) |||
  (addr48 &&& 0x0000FFFFFFFFFFFF)

/-- Two's-complement signed 8-bit RSSI stored in `UInt32` (`-127..127`, zero `Int` runtime symbols). -/
structure RssiDbm where
  raw : UInt32
  deriving Repr, Inhabited

instance : BEq RssiDbm where
  beq a b := a.raw == b.raw

@[inline] def RssiDbm.ofNeg (mag : UInt32) : RssiDbm := ⟨(0 : UInt32) - mag⟩
@[inline] def RssiDbm.ofPos (v : UInt32) : RssiDbm := ⟨v⟩

def decodeSignedRssi (rssiByte : UInt64) : RssiDbm :=
  let b := (rssiByte &&& 0xFF).toUInt32
  if b >= 128 then ⟨0xFFFFFF00 ||| b⟩ else ⟨b⟩

private def hexCharUpper (nib : Nat) : Char :=
  let n := nib &&& 0xF
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (65 + (n - 10))

private def hexCharLower (nib : Nat) : Char :=
  let n := nib &&& 0xF
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (97 + (n - 10))

def formatBdAddrStr (addr48 : UInt64) : String := Id.run do
  let mut chars : List Char := []
  for idx in [:6] do
    let shift := ((5 - idx) * 8).toUInt64
    let byte := ((addr48 >>> shift) &&& 0xFF).toNat
    chars := hexCharUpper (byte / 16) :: chars
    chars := hexCharUpper (byte % 16) :: chars
    if idx < 5 then
      chars := ':' :: chars
  return String.ofList chars.reverse

private def formatHexBytesLowerRev (ba : @& ByteArray) (start len : Nat) : String := Id.run do
  let mut chars : List Char := []
  for i in [:len] do
    let b := (ba.get! (start + len - 1 - i)).toNat
    chars := hexCharLower (b / 16) :: chars
    chars := hexCharLower (b % 16) :: chars
  return String.ofList chars.reverse

private def formatUuid128Le (ba : @& ByteArray) (off : Nat) : String :=
  if off + 16 > ba.size then ""
  else
    formatHexBytesLowerRev ba (off + 12) 4 ++ "-" ++
    formatHexBytesLowerRev ba (off + 10) 2 ++ "-" ++
    formatHexBytesLowerRev ba (off + 8) 2 ++ "-" ++
    formatHexBytesLowerRev ba (off + 6) 2 ++ "-" ++
    formatHexBytesLowerRev ba off 6

/-- Parses BLE Advertising Data (`AD` structures `[len, type, payload...]`) returning
    `(localName, advertisedServiceUuids)`. -/
def parseBleAdFields (adData : @& ByteArray) : (Option String × List String) := Id.run do
  let mut pos : Nat := 0
  let mut nameOpt : Option String := none
  let mut hasCompleteName := false
  let mut uuids : List String := []
  while pos < adData.size do
    let flen := (adData.get! pos).toNat
    if flen == 0 then break
    if pos + 1 + flen > adData.size then break
    let adType := adData.get! (pos + 1)
    let pStart := pos + 2
    let pLen := flen - 1
    if adType == 0x09 || (adType == 0x08 && !hasCompleteName) then
      let mut sub := ByteArray.emptyWithCapacity pLen
      for i in [:pLen] do
        sub := sub.push (adData.get! (pStart + i))
      match String.fromUTF8? sub with
      | some s =>
        if s != "" then
          nameOpt := some s
          if adType == 0x09 then hasCompleteName := true
      | none => pure ()
    else if adType == 0x02 || adType == 0x03 then
      let mut off := 0
      while off + 2 <= pLen do
        let u := formatHexBytesLowerRev adData (pStart + off) 2
        if !uuids.contains u then uuids := uuids ++ [u]
        off := off + 2
    else if adType == 0x06 || adType == 0x07 then
      let mut off := 0
      while off + 16 <= pLen do
        let u := formatUuid128Le adData (pStart + off)
        if u != "" && !uuids.contains u then uuids := uuids ++ [u]
        off := off + 16
    pos := pos + 1 + flen
  return (nameOpt, uuids)

private def asciiLowerStr (s : String) : String := Id.run do
  let utf := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity utf.size
  for i in [:utf.size] do
    let b := utf.get! i
    let b' := if b >= 65 && b <= 90 then b + 32 else b
    out := out.push b'
  match String.fromUTF8? out with
  | some low => return low
  | none => return s

private def hasPrefixUtf8 (b pfx : @& ByteArray) : Bool :=
  if b.size < pfx.size then false
  else Id.run do
    for i in [:pfx.size] do
      if b.get! i != pfx.get! i then return false
    return true

private def hasSuffixUtf8 (b sfx : @& ByteArray) : Bool :=
  if b.size < sfx.size then false
  else Id.run do
    let base := b.size - sfx.size
    for i in [:sfx.size] do
      if b.get! (base + i) != sfx.get! i then return false
    return true

private def sliceStrUtf8 (b : @& ByteArray) (s e : Nat) : String := Id.run do
  let stop := if e < b.size then e else b.size
  if s >= stop then return ""
  let mut out := ByteArray.emptyWithCapacity (stop - s)
  for i in [s:stop] do
    out := out.push (b.get! i)
  return String.fromUTF8? out |>.getD ""

private def normalizeUuid16Or128 (u : String) : String :=
  let low := asciiLowerStr u
  let lowB := low.toUTF8
  let stripped := if hasPrefixUtf8 lowB "0x".toUTF8 then sliceStrUtf8 lowB 2 lowB.size else low
  let sb := stripped.toUTF8
  -- Match canonical Bluetooth Base UUID 0000xxxx-0000-1000-8000-00805f9b34fb -> xxxx
  if sb.size == 36 &&
     hasPrefixUtf8 sb "0000".toUTF8 &&
     hasSuffixUtf8 sb "-0000-1000-8000-00805f9b34fb".toUTF8 then
    sliceStrUtf8 sb 4 8
  else
    stripped

def matchesServiceFilter (wantServices advServices : List String) : Bool :=
  if wantServices.isEmpty then true
  else
    let advNorm := advServices.map normalizeUuid16Or128
    wantServices.any fun w => advNorm.contains (normalizeUuid16Or128 w)

theorem exynos_115200_baud_and_apm_div_verified :
    calcUartUbrdiv oscClkHz hciInitBaud = 12 ∧
    calcUartUfracval oscClkHz hciInitBaud = 5 ∧
    achievedBaud oscClkHz 12 5 = 115380 ∧
    (achievedBaud oscClkHz 12 5 - hciInitBaud) * 1000 < hciInitBaud * 2 ∧
    selectApmUartDivRatio 0 0 = 0 ∧
    selectApmUartDivRatio 1 0 = 15 ∧
    selectApmUartDivRatio 1 1 = 7 ∧
    selectApmUartDivRatio 1 2 = 1 ∧
    selectApmUartDivRatio 1 3 = 3 := by
  decide

theorem hci_opcodes_broadcom_and_packing_verified :
    hciOpcode 0x03 0x0003 = hciOpReset ∧
    hciOpcode 0x04 0x0001 = hciOpReadLocalVer ∧
    hciOpcode 0x04 0x0009 = hciOpReadBdAddr ∧
    le16 0x0F 0x00 = btMfgBroadcom ∧
    isValidHciCmdComplete 0x04 0x0E 4 0x03 0x0C 0x00 hciOpReset 4 = true ∧
    isValidHciCmdComplete 0x04 0x0E 4 0x03 0x0C 0x01 hciOpReset 4 = false ∧
    isValidHciCmdComplete 0x04 0x0E 12 0x01 0x10 0x00 hciOpReadLocalVer 12 = true ∧
    isValidHciCmdComplete 0x04 0x0E 10 0x09 0x10 0x00 hciOpReadBdAddr 10 = true ∧
    packBdAddr48 0x66 0x55 0x44 0x33 0x22 0x11 = 0x0000112233445566 ∧
    packBtProbeResult 1 1 1 btMfgBroadcom 0x220E 0x0D 35 = 0xE0000F220E0D0023 := by
  decide

theorem bt_mmio_alignment_and_windows_verified :
    (cmuApmMuxFunc &&& 3) = 0 ∧
    (cmuApmDivUsi1Uart &&& 3) = 0 ∧
    (cmuApmGatUsi1Ipclk &&& 3) = 0 ∧
    (cmuApmGatUsi1Pclk &&& 3) = 0 ∧
    (cmuApmGatUsi1Rst &&& 3) = 0 ∧
    (cmuApmQchUsi1 &&& 3) = 0 ∧
    (sysregApmUsi1Uart &&& 3) = 0 ∧
    (uart18Base &&& 0xFFF) = 0 ∧
    (gpioGpn8Con &&& 3) = 0 ∧
    (gpioGpn9Con &&& 3) = 0 ∧
    (gpioGpa5Dat &&& 3) = 0 ∧
    (gpioGpp24Con &&& 3) = 0 ∧
    gpioGpp24Dat = 0x10C40064 ∧
    gpioGpn8Con != gpioGpn9Con ∧
    uart18Base + regUsiCon = 0x155D00C4 ∧
    uart18Base + regUsiOption = 0x155D00C8 := by
  decide

theorem ble_scan_opcodes_and_adv_report_verified :
    hciOpcode 0x08 0x000B = hciOpLeSetScanParams ∧
    hciOpcode 0x08 0x000C = hciOpLeSetScanEnable ∧
    (hciOpLeSetScanParams &&& 0xFF) = 0x0B ∧
    ((hciOpLeSetScanParams >>> 8) &&& 0xFF) = 0x20 ∧
    (hciOpLeSetScanEnable &&& 0xFF) = 0x0C ∧
    ((hciOpLeSetScanEnable >>> 8) &&& 0xFF) = 0x20 ∧
    le16 0x0B 0x20 = 0x200B ∧
    le16 0x0C 0x20 = 0x200C ∧
    hciPktEvt = 0x04 ∧
    hciEvtLeMeta = 0x3E ∧
    hciLeSubAdvReport = 0x02 ∧
    isValidHciCmdComplete 0x04 0x0E 4 0x0B 0x20 0x00 hciOpLeSetScanParams 4 = true ∧
    isValidHciCmdComplete 0x04 0x0E 4 0x0C 0x20 0x00 hciOpLeSetScanEnable 4 = true ∧
    isValidHciCmdComplete 0x04 0x0E 4 0x0C 0x20 0x01 hciOpLeSetScanEnable 4 = false ∧
    packLeAdvReport 1 0xC9 (packBdAddr48 0x66 0x55 0x44 0x33 0x22 0x11) = 0xC900112233445566 ∧
    packLeAdvReport 0 0 0 = 0 := by
  decide

/-! ## 4. Broker Types (`LeanNative.Native.Client.Bluetooth` compatible) -/

inductive BleState where
  | poweredOn | poweredOff | unauthorized | unsupported | resetting | unknown
  deriving Repr, Inhabited

def BleState.toUInt32 : BleState → UInt32
  | .poweredOn    => 0
  | .poweredOff   => 1
  | .unauthorized => 2
  | .unsupported  => 3
  | .resetting    => 4
  | .unknown      => 5

instance : BEq BleState where
  beq a b := a.toUInt32 == b.toUInt32

def BleState.toName : BleState → String
  | .poweredOn    => "poweredOn"
  | .poweredOff   => "poweredOff"
  | .unauthorized => "unauthorized"
  | .unsupported  => "unsupported"
  | .resetting    => "resetting"
  | .unknown      => "unknown"

inductive BleErrorKind where
  | denied | unsupported | failed
  deriving Repr, Inhabited

def BleErrorKind.toUInt32 : BleErrorKind → UInt32
  | .denied      => 0
  | .unsupported => 1
  | .failed      => 2

instance : BEq BleErrorKind where
  beq a b := a.toUInt32 == b.toUInt32

structure BleError where
  kind : BleErrorKind
  name : String
  deriving Repr, BEq, Inhabited

structure Advertisement where
  id   : String
  name : Option String := none
  rssi : Option RssiDbm := none
  deriving Repr, BEq, Inhabited

structure Connection where
  id              : String
  name            : Option String := none
  service         : String
  characteristics : Array String
  deriving Repr, BEq, Inhabited

initialize btPoweredRef : IO.Ref Bool ← IO.mkRef false
initialize btLastAdvDiagRef : IO.Ref String ← IO.mkRef ""

def getLastAdvDiag : BaseIO String := btLastAdvDiagRef.get

/-! ## 5. Low-Level `CMU_APM`, `BLK_ALIVE` GPIO & Exynos USI v2 UART Helpers -/

private partial def waitCmuNotBusy (addr : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let v ← hwRead32 addr
  if (v &&& 0x00010000) == 0 then return ()
  else waitCmuNotBusy addr (fuel - 1)

private def cmuUngate (addr : UInt64) : BaseIO Unit := do
  let v ← hwRead32 addr
  hwWrite32 addr ((v &&& 0xEFFFFFFF) ||| 0x00300000)

private def setApmUart18Div (divRatio : UInt32) : BaseIO Unit := do
  let div0 ← hwRead32 cmuApmDivUsi1Uart
  hwWrite32 cmuApmDivUsi1Uart ((div0 &&& 0xEFFFFF80) ||| (divRatio &&& 0x7F))
  waitCmuNotBusy cmuApmDivUsi1Uart 10000

private def enableApmUart18Clks : BaseIO Unit := do
  let funcMux ← hwRead32 cmuApmMuxFunc
  let funcSrc ← hwRead32 cmuApmMuxFuncSrc
  let divRatio := (selectApmUartDivRatio funcMux.toUInt64 funcSrc.toUInt64).toUInt32
  setApmUart18Div divRatio
  cmuUngate cmuApmGatFunc
  cmuUngate cmuApmGatUsi1Ipclk
  cmuUngate cmuApmGatUsi1Pclk
  cmuUngate cmuApmGatUsi1Rst
  let qch0 ← hwRead32 cmuApmQchUsi1
  hwWrite32 cmuApmQchUsi1 ((qch0 &&& 0xFFFFFFFC) ||| 0x00000002)

private def setSinglePinOutput (conAddr datAddr pudAddr : UInt64) (high : Bool) : BaseIO Unit := do
  let pud0 ← hwRead32 pudAddr
  hwWrite32 pudAddr (pud0 &&& 0xFFFFFFF0)
  let dat0 ← hwRead32 datAddr
  if high then
    hwWrite32 datAddr (dat0 ||| 0x1)
  else
    hwWrite32 datAddr (dat0 &&& 0xFFFFFFFE)
  let con0 ← hwRead32 conAddr
  hwWrite32 conAddr ((con0 &&& 0xFFFFFFF0) ||| 0x1)

private def toggleDboFlipFlop : BaseIO Unit := do
  let pud0 ← hwRead32 gpioGpp24Pud
  hwWrite32 gpioGpp24Pud (pud0 &&& 0xFFFF0FFF)
  let con0 ← hwRead32 gpioGpp24Con
  hwWrite32 gpioGpp24Con ((con0 &&& 0xFFFF0FFF) ||| 0x00001000)
  let d0 ← hwRead32 gpioGpp24Dat
  hwWrite32 gpioGpp24Dat (d0 &&& 0xFFFFFFF7)
  delayMs 1
  let d1 ← hwRead32 gpioGpp24Dat
  hwWrite32 gpioGpp24Dat (d1 ||| 0x00000008)
  delayMs 1
  let d2 ← hwRead32 gpioGpp24Dat
  hwWrite32 gpioGpp24Dat (d2 &&& 0xFFFFFFF7)

private def initUart18 (ubrdiv ufracval : UInt32) : BaseIO Unit := do
  enableApmUart18Clks
  let sys0 ← hwRead32 sysregApmUsi1Uart
  hwWrite32 sysregApmUsi1Uart ((sys0 &&& 0xFFFFFFF8) ||| usiSwConfUart)
  hwWrite32 (uart18Base + regUsiCon) 1
  delayMs 1
  hwWrite32 (uart18Base + regUsiCon) 0
  delayMs 1
  hwWrite32 (uart18Base + regUsiOption) usiOptionClkReqOn
  hwWrite32 (uart18Base + regUintm) 0xF
  hwWrite32 (uart18Base + regUintp) 0xF
  hwWrite32 (uart18Base + regUintsp) 0xF
  hwWrite32 (uart18Base + regUlcon) ulcon8n1
  hwWrite32 (uart18Base + regUbrdiv) ubrdiv
  hwWrite32 (uart18Base + regUfracval) (ufracval &&& 0xF)
  hwWrite32 (uart18Base + regUfcon) ufconReset
  delayMs 1
  hwWrite32 (uart18Base + regUfcon) ufconEnable
  hwWrite32 (uart18Base + regUcon) uconDefault
  hwWrite32 (uart18Base + regUmcon) umconAfcOn
  let _ ← hwRead32 (uart18Base + regUerstat)
  return ()

private def uartRxReady : BaseIO Bool := do
  let uf ← hwRead32 (uart18Base + regUfstat)
  if (uf &&& 0x1FF) != 0 then return true
  let utr ← hwRead32 (uart18Base + regUtrstat)
  return (utr &&& 0x1) != 0

private partial def uartDrainRx (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let ready ← uartRxReady
  if !ready then return ()
  let _ ← hwRead32 (uart18Base + regUrxh)
  uartDrainRx (fuel - 1)

private partial def uartWaitTxSpace (fuel : UInt32) : BaseIO Bool := do
  if fuel == 0 then return false
  let uf ← hwRead32 (uart18Base + regUfstat)
  if (uf &&& 0x01000000) == 0 then return true
  uartWaitTxSpace (fuel - 1)

private def uartPutByte (b : UInt32) : BaseIO Unit := do
  let ok ← uartWaitTxSpace 50000
  if ok then
    hwWrite32 (uart18Base + regUtxh) (b &&& 0xFF)

private partial def uartGetBytePoll (polls : UInt32) : BaseIO UInt64 := do
  if polls == 0 then return 0
  let ready ← uartRxReady
  if ready then
    let b ← hwRead32 (uart18Base + regUrxh)
    return 0x100 ||| (b.toUInt64 &&& 0xFF)
  if (polls &&& 0xFF) == 0 then
    delayMs 1
  uartGetBytePoll (polls - 1)

private def hciSendNoParamCmd (opcode : UInt64) : BaseIO Unit := do
  uartPutByte hciPktCmd
  uartPutByte (opcode &&& 0xFF).toUInt32
  uartPutByte ((opcode >>> 8) &&& 0xFF).toUInt32
  uartPutByte 0x00

private partial def hciWaitCmdCompleteHdr (maxSkip : UInt32) (rxSoFar : UInt64) : BaseIO UInt64 := do
  if maxSkip == 0 then return rxSoFar
  let r0 ← uartGetBytePoll 7680
  if (r0 &&& 0x100) == 0 then return rxSoFar
  let b0 := r0 &&& 0xFF
  let rx1 := rxSoFar + 1
  if b0 != 0x04 then
    hciWaitCmdCompleteHdr (maxSkip - 1) rx1
  else
    let r1 ← uartGetBytePoll 2048
    if (r1 &&& 0x100) == 0 then return rx1
    let b1 := r1 &&& 0xFF
    let rx2 := rx1 + 1
    if b1 != 0x0E then
      hciWaitCmdCompleteHdr (maxSkip - 1) rx2
    else
      let r2 ← uartGetBytePoll 2048
      if (r2 &&& 0x100) == 0 then return rx2
      let paramLen := r2 &&& 0xFF
      let rx3 := rx2 + 1
      return ((1 : UInt64) <<< 32) ||| (paramLen <<< 16) ||| (rx3 &&& 0xFFFF)

private partial def hciDiscardBytes (n : UInt32) (acc : UInt64) : BaseIO UInt64 := do
  if n == 0 then return acc
  let r ← uartGetBytePoll 1024
  if (r &&& 0x100) == 0 then return acc
  hciDiscardBytes (n - 1) (acc + 1)

private partial def hciReadBytes (n : Nat) (acc : @* ByteArray) : BaseIO (Option ByteArray) := do
  if n == 0 then return some acc
  let r ← uartGetBytePoll 1024
  if (r &&& 0x100) == 0 then return none
  hciReadBytes (n - 1) (acc.push (r &&& 0xFF).toUInt8)

private def hciDoReset : BaseIO UInt64 := do
  uartDrainRx 256
  hciSendNoParamCmd hciOpReset
  let hdr ← hciWaitCmdCompleteHdr 32 0
  let rx0 := hdr &&& 0xFFFF
  if (hdr >>> 32) == 0 then return rx0
  let plen := (hdr >>> 16) &&& 0xFF
  if plen < 4 then
    let extra ← hciDiscardBytes plen.toUInt32 0
    return rx0 + extra
  let b3 ← uartGetBytePoll 1024
  let b4 ← uartGetBytePoll 1024
  let b5 ← uartGetBytePoll 1024
  let b6 ← uartGetBytePoll 1024
  let got := (b3 >>> 8) + (b4 >>> 8) + (b5 >>> 8) + (b6 >>> 8)
  let extra ← if plen > 4 then hciDiscardBytes (plen - 4).toUInt32 0 else pure 0
  let rxTot := rx0 + got + extra
  if got == 4 && isValidHciCmdComplete 0x04 0x0E plen (b4 &&& 0xFF) (b5 &&& 0xFF) (b6 &&& 0xFF) hciOpReset 4 then
    return ((1 : UInt64) <<< 32) ||| (rxTot &&& 0xFFFF)
  else
    return rxTot &&& 0xFFFF

private def hciTryDivBaudReset (divRatio ubrdiv ufrac : UInt32) : BaseIO UInt64 := do
  setApmUart18Div divRatio
  hwWrite32 (uart18Base + regUbrdiv) ubrdiv
  hwWrite32 (uart18Base + regUfracval) ufrac
  hwWrite32 (uart18Base + regUmcon) umconNoAfcRts
  delayMs 2
  hciDoReset

private def hciTryDivReset (divRatio : UInt32) : BaseIO UInt64 :=
  hciTryDivBaudReset divRatio uart115200Ubrdiv.toUInt32 uart115200Ufracval.toUInt32

private def hciDoResetDivSweep : BaseIO UInt64 := do
  -- 1. Try 25 MHz (400MHz/16) & 50 MHz (400MHz/8) exact divisors first (BCM4383/BCM4390 on Tensor G4)
  let r15b ← hciTryDivBaudReset 15 uart115200Ubrdiv.toUInt32 uart115200Ufrac25m.toUInt32
  let mut rxTot := r15b &&& 0xFFFF
  if (r15b >>> 32) != 0 then return ((1 : UInt64) <<< 32) ||| rxTot
  let r7b ← hciTryDivBaudReset 7 26 2
  rxTot := rxTot + (r7b &&& 0xFFFF)
  if (r7b >>> 32) != 0 then return ((1 : UInt64) <<< 32) ||| (rxTot &&& 0xFFFF)
  let r7c ← hciTryDivBaudReset 7 uart115200Ubrdiv.toUInt32 uart115200Ufrac25m.toUInt32
  rxTot := rxTot + (r7c &&& 0xFFFF)
  if (r7c >>> 32) != 0 then return ((1 : UInt64) <<< 32) ||| (rxTot &&& 0xFFFF)
  -- 2. Standard 24.576 MHz sweep (div = 0, 1, 3, 7, 15)
  for d in ([0, 1, 3, 7, 15] : List UInt32) do
    let r ← hciTryDivReset d
    rxTot := rxTot + (r &&& 0xFFFF)
    if (r >>> 32) != 0 then return ((1 : UInt64) <<< 32) ||| (rxTot &&& 0xFFFF)
  return rxTot &&& 0xFFFF

private def hciDoReadLocalVersion : BaseIO UInt64 := do
  hciSendNoParamCmd hciOpReadLocalVer
  let hdr ← hciWaitCmdCompleteHdr 32 0
  let rx0 := hdr &&& 0xFFFF
  if (hdr >>> 32) == 0 then return rx0
  let plen := (hdr >>> 16) &&& 0xFF
  if plen < 12 then
    let extra ← hciDiscardBytes plen.toUInt32 0
    return rx0 + extra
  let p0  ← uartGetBytePoll 1024
  let p1  ← uartGetBytePoll 1024
  let p2  ← uartGetBytePoll 1024
  let p3  ← uartGetBytePoll 1024
  let p4  ← uartGetBytePoll 1024
  let p5  ← uartGetBytePoll 1024
  let p6  ← uartGetBytePoll 1024
  let p7  ← uartGetBytePoll 1024
  let p8  ← uartGetBytePoll 1024
  let p9  ← uartGetBytePoll 1024
  let p10 ← uartGetBytePoll 1024
  let p11 ← uartGetBytePoll 1024
  let got := (p0 >>> 8) + (p1 >>> 8) + (p2 >>> 8) + (p3 >>> 8) +
             (p4 >>> 8) + (p5 >>> 8) + (p6 >>> 8) + (p7 >>> 8) +
             (p8 >>> 8) + (p9 >>> 8) + (p10 >>> 8) + (p11 >>> 8)
  let extra ← if plen > 12 then hciDiscardBytes (plen - 12).toUInt32 0 else pure 0
  let rxTot := rx0 + got + extra
  if got == 12 && isValidHciCmdComplete 0x04 0x0E plen (p1 &&& 0xFF) (p2 &&& 0xFF) (p3 &&& 0xFF) hciOpReadLocalVer 12 then
    let hciVer8  := p4 &&& 0xFF
    let mfgId16  := le16 (p8 &&& 0xFF) (p9 &&& 0xFF)
    let lmpSub16 := le16 (p10 &&& 0xFF) (p11 &&& 0xFF)
    return ((1 : UInt64) <<< 63) ||| (mfgId16 <<< 40) ||| (lmpSub16 <<< 24) ||| (hciVer8 <<< 16) ||| (rxTot &&& 0xFFFF)
  else
    return rxTot &&& 0xFFFF

private def hciDoReadBdAddrInternal : BaseIO UInt64 := do
  hciSendNoParamCmd hciOpReadBdAddr
  let hdr ← hciWaitCmdCompleteHdr 32 0
  let rx0 := hdr &&& 0xFFFF
  if (hdr >>> 32) == 0 then return (rx0 &&& 0xFF) <<< 48
  let plen := (hdr >>> 16) &&& 0xFF
  if plen < 10 then
    let extra ← hciDiscardBytes plen.toUInt32 0
    return ((rx0 + extra) &&& 0xFF) <<< 48
  let p0 ← uartGetBytePoll 1024
  let p1 ← uartGetBytePoll 1024
  let p2 ← uartGetBytePoll 1024
  let p3 ← uartGetBytePoll 1024
  let b0 ← uartGetBytePoll 1024
  let b1 ← uartGetBytePoll 1024
  let b2 ← uartGetBytePoll 1024
  let b3 ← uartGetBytePoll 1024
  let b4 ← uartGetBytePoll 1024
  let b5 ← uartGetBytePoll 1024
  let got := (p0 >>> 8) + (p1 >>> 8) + (p2 >>> 8) + (p3 >>> 8) +
             (b0 >>> 8) + (b1 >>> 8) + (b2 >>> 8) + (b3 >>> 8) + (b4 >>> 8) + (b5 >>> 8)
  let extra ← if plen > 10 then hciDiscardBytes (plen - 10).toUInt32 0 else pure 0
  let rxTot := (rx0 + got + extra) &&& 0xFF
  if got == 10 && isValidHciCmdComplete 0x04 0x0E plen (p1 &&& 0xFF) (p2 &&& 0xFF) (p3 &&& 0xFF) hciOpReadBdAddr 10 then
    let bd48 := packBdAddr48 (b0 &&& 0xFF) (b1 &&& 0xFF) (b2 &&& 0xFF) (b3 &&& 0xFF) (b4 &&& 0xFF) (b5 &&& 0xFF)
    return ((1 : UInt64) <<< 63) ||| (rxTot <<< 48) ||| bd48
  else
    return rxTot <<< 48

/-! ## 6. Low-Level `BCM4390` Bring-Up, BD_ADDR & Passive BLE Scan Primitives -/

/-- SError-safe read-only probe of always-on `BLK_ALIVE` Bluetooth GPIOs, `CMU_APM` UART18 clocks,
    and `SYSREG_APM` USI1 mux. Returns `0` if MMIO is absent (e.g. QEMU). -/
def probeSafe : BaseIO UInt64 := do
  let gpn8Con ← Hal.probeRd32 gpioGpn8Con
  if gpn8Con == 0xDEADFA17 then return 0
  let gpn8Dat ← Hal.probeRd32 gpioGpn8Dat
  let gpn9Con ← Hal.probeRd32 gpioGpn9Con
  let gpn9Dat ← Hal.probeRd32 gpioGpn9Dat
  let gpa5Con ← Hal.probeRd32 gpioGpa5Con
  let gpa5Dat ← Hal.probeRd32 gpioGpa5Dat
  let funcMux ← Hal.probeRd32 cmuApmMuxFunc
  let divReg  ← Hal.probeRd32 cmuApmDivUsi1Uart
  let ipGate  ← Hal.probeRd32 cmuApmGatUsi1Ipclk
  let pGate   ← Hal.probeRd32 cmuApmGatUsi1Pclk
  let qchReg  ← Hal.probeRd32 cmuApmQchUsi1
  let sysReg  ← Hal.probeRd32 sysregApmUsi1Uart
  let regOn    : UInt64 := gpn8Dat.toUInt64 &&& 1
  let devWake  : UInt64 := gpn9Dat.toUInt64 &&& 1
  let hostWake : UInt64 := (gpa5Dat.toUInt64 >>> 6) &&& 1
  let gpioBits : UInt64 := (hostWake <<< 2) ||| (devWake <<< 1) ||| regOn
  let muxSys   : UInt64 := ((funcMux.toUInt64 &&& 3) <<< 4) ||| (sysReg.toUInt64 &&& 7)
  let divBits  : UInt64 := divReg.toUInt64 &&& 0x7F
  let ipCg     : UInt64 := (ipGate.toUInt64 >>> 21) &&& 1
  let pCg      : UInt64 := (pGate.toUInt64 >>> 21) &&& 1
  let qReq     : UInt64 := (qchReg.toUInt64 >>> 1) &&& 1
  let clkBits  : UInt64 := (ipCg <<< 2) ||| (pCg <<< 1) ||| qReq
  let conBits  : UInt64 :=
    (((gpa5Con.toUInt64 >>> 24) &&& 0xF) <<< 8) |||
    ((gpn9Con.toUInt64 &&& 0xF) <<< 4)          |||
    (gpn8Con.toUInt64 &&& 0xF)
  return ((0x42 : UInt64) <<< 56) |||
         (gpioBits <<< 48)        |||
         (muxSys <<< 40)          |||
         (divBits <<< 32)         |||
         (clkBits <<< 16)         |||
         conBits

/-- Opt-in on-demand `BCM4390` Bluetooth 5.4 bring-up + live HCI UART probe on `serial_18@0x155D0000`.
    Returns `(resetOk <<< 63) | (verOk <<< 62) | (bdOk <<< 61) | (mfgId16 <<< 40) | (lmpSub16 <<< 24) | (hciVer8 <<< 16) | rxCount16`. -/
def powerAndHciProbe (isQemuVirt : Bool := false) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  initUart18 uart115200Ubrdiv.toUInt32 uart115200Ufracval.toUInt32
  setSinglePinOutput gpioGpn8Con gpioGpn8Dat gpioGpn8Pud false
  toggleDboFlipFlop
  delayMs 30
  setSinglePinOutput gpioGpn8Con gpioGpn8Dat gpioGpn8Pud true
  toggleDboFlipFlop
  setSinglePinOutput gpioGpn9Con gpioGpn9Dat gpioGpn9Pud true
  delayMs 120
  uartDrainRx 256
  let rstRes ← hciDoResetDivSweep
  let resetOk : UInt64 := if (rstRes >>> 32) != 0 then 1 else 0
  let rx1 : UInt64 := rstRes &&& 0xFFFF
  if resetOk == 0 then
    btPoweredRef.set false
    let umstat   ← hwRead32 (uart18Base + regUmstat)
    let ufstat   ← hwRead32 (uart18Base + regUfstat)
    let funcMux  ← hwRead32 cmuApmMuxFunc
    let funcSrc  ← hwRead32 cmuApmMuxFuncSrc
    let divReg   ← hwRead32 cmuApmDivUsi1Uart
    let sysReg   ← hwRead32 sysregApmUsi1Uart
    let gpp24Dat ← hwRead32 gpioGpp24Dat
    let gpn8Dat  ← hwRead32 gpioGpn8Dat
    let gpn9Dat  ← hwRead32 gpioGpn9Dat
    let gpa5Dat  ← hwRead32 gpioGpa5Dat
    let muxByte : UInt64 := ((funcSrc.toUInt64 &&& 0xF) <<< 4) ||| (funcMux.toUInt64 &&& 0xF)
    let gpioUfByte : UInt64 :=
      (((gpp24Dat.toUInt64 >>> 3) &&& 1) <<< 7) |||
      ((gpn9Dat.toUInt64 &&& 1) <<< 6)          |||
      ((gpn8Dat.toUInt64 &&& 1) <<< 5)          |||
      (((gpa5Dat.toUInt64 >>> 6) &&& 1) <<< 4)  |||
      (ufstat.toUInt64 &&& 0xF)
    return ((sysReg.toUInt64 &&& 0xFF) <<< 48) |||
           (muxByte <<< 40)                    |||
           ((divReg.toUInt64 &&& 0xFF) <<< 32) |||
           ((umstat.toUInt64 &&& 0xFF) <<< 24) |||
           (gpioUfByte <<< 16)                 |||
           (rx1 &&& 0xFFFF)
  btPoweredRef.set true
  let verRes ← hciDoReadLocalVersion
  let verOk    : UInt64 := (verRes >>> 63) &&& 1
  let mfgId16  : UInt64 := (verRes >>> 40) &&& 0xFFFF
  let lmpSub16 : UInt64 := (verRes >>> 24) &&& 0xFFFF
  let hciVer8  : UInt64 := (verRes >>> 16) &&& 0xFF
  let rx2      : UInt64 := rx1 + (verRes &&& 0xFFFF)
  let bdRes ← hciDoReadBdAddrInternal
  let bdOk : UInt64 := (bdRes >>> 63) &&& 1
  let rx3  : UInt64 := rx2 + ((bdRes >>> 48) &&& 0xFF)
  return packBtProbeResult resetOk verOk bdOk mfgId16 lmpSub16 hciVer8 rx3

/-- Queries the live 48-bit Bluetooth MAC (`BD_ADDR`) via `HCI_READ_BD_ADDR` (`01 09 10 00`). -/
def readBdAddr (isQemuVirt : Bool := false) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let regOn ← hwRead32 gpioGpn8Dat
  if (regOn &&& 1) == 0 then return 0
  let bdRes ← hciDoReadBdAddrInternal
  if ((bdRes >>> 63) &&& 1) == 0 then return 0
  return bdRes &&& 0x0000FFFFFFFFFFFF

/-- Cleanly powers down the `BCM4390` Bluetooth core (`BT_DEV_WAKE` LOW, `BT_REG_ON` LOW). -/
def powerOff (isQemuVirt : Bool := false) : BaseIO Unit := do
  btPoweredRef.set false
  if isQemuVirt then return ()
  setSinglePinOutput gpioGpn9Con gpioGpn9Dat gpioGpn9Pud false
  setSinglePinOutput gpioGpn8Con gpioGpn8Dat gpioGpn8Pud false
  toggleDboFlipFlop
  delayMs 20

private def hciSendSetEventMask : BaseIO Unit := do
  -- Core Spec Vol 4 Part E 7.3.1: enable bit 61 (LE Meta Event = 0x20 in MSB byte) + standard events
  uartPutByte hciPktCmd
  uartPutByte (hciOpSetEventMask &&& 0xFF).toUInt32
  uartPutByte ((hciOpSetEventMask >>> 8) &&& 0xFF).toUInt32
  uartPutByte 0x08
  uartPutByte 0xFF; uartPutByte 0xFF; uartPutByte 0xFF; uartPutByte 0xFF
  uartPutByte 0xFF; uartPutByte 0xFF; uartPutByte 0xFF; uartPutByte 0x3F

private def hciSendLeSetEventMask : BaseIO Unit := do
  -- Core Spec Vol 4 Part E 7.8.1: enable LE Advertising Report (bit 1) + standard LE meta subevents
  uartPutByte hciPktCmd
  uartPutByte (hciOpLeSetEventMask &&& 0xFF).toUInt32
  uartPutByte ((hciOpLeSetEventMask >>> 8) &&& 0xFF).toUInt32
  uartPutByte 0x08
  uartPutByte 0x1F; uartPutByte 0x00; uartPutByte 0x00; uartPutByte 0x00
  uartPutByte 0x00; uartPutByte 0x00; uartPutByte 0x00; uartPutByte 0x00

private def hciSendLeSetScanParams : BaseIO Unit := do
  uartPutByte hciPktCmd
  uartPutByte (hciOpLeSetScanParams &&& 0xFF).toUInt32
  uartPutByte ((hciOpLeSetScanParams >>> 8) &&& 0xFF).toUInt32
  uartPutByte 0x07
  uartPutByte bleScanActive
  uartPutByte bleScanIntervalLo
  uartPutByte bleScanIntervalHi
  uartPutByte bleScanWindowLo
  uartPutByte bleScanWindowHi
  uartPutByte bleOwnAddrPublic
  uartPutByte bleFilterAcceptAll

private def hciSendLeSetScanEnable (enable filterDup : UInt32) : BaseIO Unit := do
  uartPutByte hciPktCmd
  uartPutByte (hciOpLeSetScanEnable &&& 0xFF).toUInt32
  uartPutByte ((hciOpLeSetScanEnable >>> 8) &&& 0xFF).toUInt32
  uartPutByte 0x02
  uartPutByte (enable &&& 0x01)
  uartPutByte (filterDup &&& 0x01)

private def hciWaitCmdCompleteForOp (expectedOp : UInt64) (maxSkip : UInt32) : BaseIO UInt64 := do
  let hdr ← hciWaitCmdCompleteHdr maxSkip 0
  let rx0 := hdr &&& 0xFFFF
  if (hdr >>> 32) == 0 then return rx0
  let plen := (hdr >>> 16) &&& 0xFF
  if plen < 4 then
    let extra ← hciDiscardBytes plen.toUInt32 0
    return (rx0 + extra) &&& 0xFFFF
  let b3 ← uartGetBytePoll 1024
  let b4 ← uartGetBytePoll 1024
  let b5 ← uartGetBytePoll 1024
  let b6 ← uartGetBytePoll 1024
  let got := (b3 >>> 8) + (b4 >>> 8) + (b5 >>> 8) + (b6 >>> 8)
  let extra ← if plen > 4 then hciDiscardBytes (plen - 4).toUInt32 0 else pure 0
  let rxTot := (rx0 + got + extra) &&& 0xFFFF
  if got == 4 && isValidHciCmdComplete 0x04 0x0E plen (b4 &&& 0xFF) (b5 &&& 0xFF) (b6 &&& 0xFF) expectedOp 4 then
    return ((1 : UInt64) <<< 32) ||| rxTot
  else
    return rxTot

private partial def hciWaitLeAdvReportParsed (maxSkip : UInt32) :
    BaseIO (Option (UInt64 × UInt64 × ByteArray)) := do
  if maxSkip == 0 then return none
  let r0 ← uartGetBytePoll 7680
  if (r0 &&& 0x100) == 0 then return none
  if (r0 &&& 0xFF) != hciPktEvt.toUInt64 then
    hciWaitLeAdvReportParsed (maxSkip - 1)
  else
    let r1 ← uartGetBytePoll 2048
    if (r1 &&& 0x100) == 0 then return none
    if (r1 &&& 0xFF) != hciEvtLeMeta then
      hciWaitLeAdvReportParsed (maxSkip - 1)
    else
      let r2 ← uartGetBytePoll 2048
      if (r2 &&& 0x100) == 0 then return none
      let plen := r2 &&& 0xFF
      if plen == 0 then
        hciWaitLeAdvReportParsed (maxSkip - 1)
      else
        let r3 ← uartGetBytePoll 2048
        if (r3 &&& 0x100) == 0 then return none
        let subEvt := r3 &&& 0xFF
        if subEvt != hciLeSubAdvReport || plen < 12 then
          let _ ← hciDiscardBytes (plen - 1).toUInt32 0
          hciWaitLeAdvReportParsed (maxSkip - 1)
        else
          let pNum   ← uartGetBytePoll 1024
          let pType  ← uartGetBytePoll 1024
          let pAddrT ← uartGetBytePoll 1024
          let a0     ← uartGetBytePoll 1024
          let a1     ← uartGetBytePoll 1024
          let a2     ← uartGetBytePoll 1024
          let a3     ← uartGetBytePoll 1024
          let a4     ← uartGetBytePoll 1024
          let a5     ← uartGetBytePoll 1024
          let pDLen  ← uartGetBytePoll 1024
          let got := (pNum >>> 8) + (pType >>> 8) + (pAddrT >>> 8) +
                     (a0 >>> 8) + (a1 >>> 8) + (a2 >>> 8) +
                     (a3 >>> 8) + (a4 >>> 8) + (a5 >>> 8) + (pDLen >>> 8)
          if got != 10 then return none
          let dataLen := pDLen &&& 0xFF
          if dataLen > 31 || 12 + dataLen > plen then
            let _ ← hciDiscardBytes (plen - 11).toUInt32 0
            hciWaitLeAdvReportParsed (maxSkip - 1)
          else
            let some adBytes ← hciReadBytes dataLen.toNat (ByteArray.emptyWithCapacity dataLen.toNat)
              | return none
            let pRssi ← uartGetBytePoll 1024
            if (pRssi >>> 8) == 0 then return none
            let trail := plen - (12 + dataLen)
            if trail > 0 then
              let _ ← hciDiscardBytes trail.toUInt32 0
            if (pNum &&& 0xFF) == 0 then
              hciWaitLeAdvReportParsed (maxSkip - 1)
            else
              if (← btLastAdvDiagRef.get) == "" then
                btLastAdvDiagRef.set ("n=" ++ Nat.repr (pNum &&& 0xFF).toNat ++
                  " ev=" ++ Nat.repr (pType &&& 0xFF).toNat ++
                  " dl=" ++ Nat.repr dataLen.toNat ++
                  " pl=" ++ Nat.repr plen.toNat ++
                  " rb=" ++ Nat.repr (pRssi &&& 0xFF).toNat)
              let addr48 := packBdAddr48 (a0 &&& 0xFF) (a1 &&& 0xFF) (a2 &&& 0xFF)
                                         (a3 &&& 0xFF) (a4 &&& 0xFF) (a5 &&& 0xFF)
              return some (addr48, pRssi &&& 0xFF, adBytes)

/-- Starts BLE passive scanning on an already-powered `BCM4390`. -/
def leScanStart (isQemuVirt : Bool := false) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let regOn ← hwRead32 gpioGpn8Dat
  if (regOn &&& 1) == 0 then return 0
  uartDrainRx 256
  hciSendSetEventMask
  let _ ← hciWaitCmdCompleteForOp hciOpSetEventMask 32
  hciSendLeSetEventMask
  let _ ← hciWaitCmdCompleteForOp hciOpLeSetEventMask 32
  hciSendLeSetScanParams
  let pRes ← hciWaitCmdCompleteForOp hciOpLeSetScanParams 32
  let pOk : UInt64 := if (pRes >>> 32) != 0 then 1 else 0
  let rx1 : UInt64 := pRes &&& 0xFFFF
  if pOk == 0 then return rx1
  hciSendLeSetScanEnable 1 0
  let eRes ← hciWaitCmdCompleteForOp hciOpLeSetScanEnable 32
  let eOk : UInt64 := if (eRes >>> 32) != 0 then 1 else 0
  let rx2 : UInt64 := (rx1 + (eRes &&& 0xFFFF)) &&& 0xFFFF
  return (eOk <<< 63) ||| (pOk <<< 62) ||| (eOk <<< 61) ||| rx2

/-- Stops BLE passive scanning on an already-powered `BCM4390`. -/
def leScanStop (isQemuVirt : Bool := false) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let regOn ← hwRead32 gpioGpn8Dat
  if (regOn &&& 1) == 0 then return 0
  uartDrainRx 256
  hciSendLeSetScanEnable 0 0
  let eRes ← hciWaitCmdCompleteForOp hciOpLeSetScanEnable 64
  let eOk : UInt64 := if (eRes >>> 32) != 0 then 1 else 0
  let rx : UInt64 := eRes &&& 0xFFFF
  return (eOk <<< 63) ||| rx

/-- Polls `serial_18` for an HCI `0x3E` subevent `0x02` (`LE_Advertising_Report`).
    Returns `(ok <<< 63) | ((rssi & 0xFF) <<< 56) | addr48`, or `0` if powered off / timed out. -/
def lePollAdv (isQemuVirt : Bool := false) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let regOn ← hwRead32 gpioGpn8Dat
  if (regOn &&& 1) == 0 then return 0
  match ← hciWaitLeAdvReportParsed 64 with
  | none => return 0
  | some (addr48, rssiByte, _) => return packLeAdvReport 1 rssiByte addr48

/-- Polls `serial_18` for a parsed BLE advertisement `{id, name, rssi}` plus advertised service UUIDs. -/
def lePollAdvParsed (isQemuVirt : Bool := false) : BaseIO (Option (Advertisement × List String)) := do
  if isQemuVirt then return none
  let regOn ← hwRead32 gpioGpn8Dat
  if (regOn &&& 1) == 0 then return none
  match ← hciWaitLeAdvReportParsed 64 with
  | none => return none
  | some (addr48, rssiByte, adBytes) =>
    let (nameOpt, uuids) := parseBleAdFields adBytes
    let adv : Advertisement := {
      id := formatBdAddrStr addr48
      name := nameOpt
      rssi := some (decodeSignedRssi rssiByte)
    }
    return some (adv, uuids)

/-! ## 7. Structured Broker Entrypoints (`bleState`, `bleScan`, GATT `.unsupported` Stubs) -/

/-- Queries current BLE controller power state (`poweredOn` / `poweredOff` / `unsupported`). -/
def bleState (isQemuVirt : Bool) : BaseIO BleState := do
  if isQemuVirt then
    return .unsupported
  let probe ← probeSafe
  if probe == 0 then
    return .unsupported
  let regOn := (probe >>> 48) &&& 1
  if regOn == 1 && (← btPoweredRef.get) then
    return .poweredOn
  return .poweredOff

private def insertOrUpdateList (xs : List Advertisement) (adv : Advertisement) : List Advertisement :=
  match xs with
  | [] => [adv]
  | prev :: rest =>
    if prev.id == adv.id then
      let merged : Advertisement := {
        id := prev.id
        name := match adv.name with | some n => some n | none => prev.name
        rssi := match adv.rssi with | some r => some r | none => prev.rssi
      }
      merged :: rest
    else
      prev :: insertOrUpdateList rest adv

private partial def bleScanLoop (rem : Nat) (deadlineMs : UInt64) (services : List String)
    (acc : List Advertisement) : BaseIO (List Advertisement) := do
  if rem == 0 then return acc
  let now ← Hal.timeMs
  if now >= deadlineMs then return acc
  match ← lePollAdvParsed false with
  | some (adv, advUuids) =>
    let acc' := if matchesServiceFilter services advUuids then insertOrUpdateList acc adv else acc
    bleScanLoop (rem - 1) deadlineMs services acc'
  | none =>
    delayMs 10
    bleScanLoop (rem - 1) deadlineMs services acc

/-- Performs a bounded passive LE scan on `BCM4390` (`serial_18@0x155D0000`), returning
    deduplicated advertisements `{id, name, rssi}` filtered by `services` (if non-empty). -/
def bleScan (isQemuVirt : Bool) (services : List String) (seconds : Option Nat := none) :
    BaseIO (Except BleError (Array Advertisement)) := do
  if isQemuVirt then
    return .error { kind := .unsupported, name := "unsupported" }
  let probe ← probeSafe
  if probe == 0 then
    return .error { kind := .unsupported, name := "unsupported" }
  if !(← btPoweredRef.get) then
    let pRes ← powerAndHciProbe false
    if (pRes >>> 63) == 0 then
      return .error { kind := .failed, name := "poweredOff" }
  let startRes ← leScanStart false
  if (startRes >>> 63) == 0 then
    return .error { kind := .failed, name := "unknown" }
  let durSec :=
    let raw := seconds.getD 4
    if raw == 0 then 1 else if raw > 30 then 30 else raw
  let t0 ← Hal.timeMs
  btLastAdvDiagRef.set ""
  let deadlineMs := t0 + (durSec * 1000).toUInt64
  let foundList ← bleScanLoop 256 deadlineMs services []
  let _ ← leScanStop false
  let mut out := Array.emptyWithCapacity foundList.length
  for a in foundList do
    out := out.push a
  return .ok out

/-- Broker entrypoint for `ble.connect` — returns `.unsupported` until ATT/GATT/L2CAP lands. -/
def bleConnect (_services : List String) (_timeout : Option Nat := none) :
    BaseIO (Except BleError Connection) :=
  return .error { kind := .unsupported, name := "unsupported" }

/-- Broker entrypoint for `ble.subscribe` — returns `.unsupported` until ATT/GATT/L2CAP lands. -/
def bleSubscribe (_id _characteristic : String) (_timeout : Option Nat := none) :
    BaseIO (Except BleError Unit) :=
  return .error { kind := .unsupported, name := "unsupported" }

/-- Broker entrypoint for `ble.write` — returns `.unsupported` until ATT/GATT/L2CAP lands. -/
def bleWrite (_id _characteristic : String) (_bytes : ByteArray) (_response : Bool := true)
    (_timeout : Option Nat := none) : BaseIO (Except BleError Unit) :=
  return .error { kind := .unsupported, name := "unsupported" }

/-- Broker entrypoint for `ble.read` — returns `.unsupported` until ATT/GATT/L2CAP lands. -/
def bleRead (_id _characteristic : String) (_timeout : Option Nat := none) :
    BaseIO (Except BleError ByteArray) :=
  return .error { kind := .unsupported, name := "unsupported" }

/-- Broker entrypoint for `ble.close` — returns `.unsupported` until ATT/GATT/L2CAP lands. -/
def bleClose (_id : String) : BaseIO (Except BleError Unit) :=
  return .error { kind := .unsupported, name := "unsupported" }

/-! ## 8. Self-Test (QEMU & Host) -/

def selfTestBluetooth (scratchBase : UInt64) : BaseIO Bool := do
  let baudOk :=
    calcUartUbrdiv oscClkHz hciInitBaud == 12 &&
    calcUartUfracval oscClkHz hciInitBaud == 5 &&
    achievedBaud oscClkHz 12 5 == 115380 &&
    selectApmUartDivRatio 1 0 == 15
  let addrStrOk := formatBdAddrStr 0x0000A1B2C3D4E5F6 == "A1:B2:C3:D4:E5:F6"
  let rssiOk :=
    decodeSignedRssi 0xC9 == RssiDbm.ofNeg 55 &&
    decodeSignedRssi 0x00 == RssiDbm.ofPos 0 &&
    decodeSignedRssi 0xB5 == RssiDbm.ofNeg 75
  -- Sample BLE AD payload: [2, 0x01, 0x06, 3, 0x03, 0x0D, 0x18, 5, 0x09, 'S','I','L','O']
  let adSample := ByteArray.mk #[
    0x02, 0x01, 0x06,
    0x03, 0x03, 0x0D, 0x18,
    0x05, 0x09, 0x53, 0x49, 0x4C, 0x4F
  ]
  let (nameOpt, uuids) := parseBleAdFields adSample
  let adOk :=
    nameOpt == some "SILO" &&
    uuids == ["180d"] &&
    matchesServiceFilter ["180D"] uuids &&
    matchesServiceFilter ["0000180d-0000-1000-8000-00805f9b34fb"] uuids &&
    !matchesServiceFilter ["180f"] uuids
  let stQemu ← bleState true
  let scanQemu ← bleScan true [] none
  let connR ← bleConnect [] none
  let subR ← bleSubscribe "A1:B2:C3:D4:E5:F6" "2a37" none
  let wrR ← bleWrite "A1:B2:C3:D4:E5:F6" "2a37" (ByteArray.mk #[1]) true none
  let rdR ← bleRead "A1:B2:C3:D4:E5:F6" "2a37" none
  let clsR ← bleClose "A1:B2:C3:D4:E5:F6"
  let isUnsup {α : Type} : Except BleError α → Bool
    | .error e => e.kind == .unsupported && e.name == "unsupported"
    | .ok _ => false
  let brokerOk :=
    stQemu == .unsupported &&
    isUnsup scanQemu && isUnsup connR && isUnsup subR && isUnsup wrR && isUnsup rdR && isUnsup clsR
  let ok := baudOk && addrStrOk && rssiOk && adOk && brokerOk
  Console.puts scratchBase "QEMU Bluetooth  : "
  if ok then Console.println scratchBase "PASS (BCM4390-HCI/AD-parse/GATT-unsup)"
  else Console.println scratchBase "FAIL"
  return ok

end Bluetooth

end SiloEl2
