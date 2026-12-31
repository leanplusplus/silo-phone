import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Vault
import SiloEl2.TrustyTipc

/-! # SiloEl2.SecElem — Pure-Lean 4 `GSA` / `Titan M2` Mailbox & `ST54L` eSE ISO 7816-4 T=1' Driver

Target: Google Pixel 9 Pro XL (`komodo`) & Pixel 10a (`stallion`), Tensor G4 (`zumapro`).
Ported from `stallion-bringup:drivers/security/SiloSecElem.lean` onto `SiloEl2.Hal` / `SiloEl2.Vault`.

Strict Non-Destructive Safety Guarantees:
  1. `GSA` (`0x16490000`) mailbox command dispatcher `gsaCmd0` ONLY accepts read-only
     commands `GET_CHIP_ID (3)`, `DBG_GET_BOOT_CRUMBS (5)`, and `SJTAG_GET_STATUS (100)`.
  2. `ST54L` eSE driver NEVER toggles `gpa0-1` (`ese_chip_enable`) or `gph1-5` (`esereset`),
     preserving active eSIM profiles unconditionally.
  3. `ST54L` T=1' APDUs are strictly read-only: `S-Block RESYNC`, `GET CHALLENGE (Le=6)` TRNG,
     and `GET DATA CPLC (80 CA 9F 7F 00)`. Never sends PIN-verify, reset, delete, or key writes.
  4. Exposes `seedBlake3Drbg` to mix hardware ST54L TRNG entropy into BLAKE3-DRBG seeds
     and reserves the StrongBox KeyMint APDU slot for `KeyBackend` Tier 3.
-/

namespace SiloEl2

namespace SecElem

@[inline] private def hwRead32 (addr : UInt64) : BaseIO UInt32 := Hal.rd32 addr
@[inline] private def hwWrite32 (addr : UInt64) (val : UInt32) : BaseIO Unit := Hal.wr32 addr val
@[inline] private def delayMs (ms : UInt64) : BaseIO Unit := Hal.delayMs ms

/-! ## 1. Verified Tensor G4 (`zumapro` / `komodo`) Addresses & Constants -/

-- `gsa: gsa-ns` (`0x16490000`, `zuma-gsa.dtsi` + `gsa_mbox.c`)
abbrev gsaMboxBase          : UInt64 := 0x16490000
abbrev gsaRegIntcr0         : UInt64 := 0x0024
abbrev gsaRegIntmr0         : UInt64 := 0x0028
abbrev gsaRegIntsr0         : UInt64 := 0x002C
abbrev gsaRegIntgr1         : UInt64 := 0x0040
abbrev gsaRegSrBase         : UInt64 := 0x0080

-- Read-only GSA mailbox command allowlist (`gsa_mbox.h`)
abbrev gsaCmdGetChipId      : UInt64 := 3
abbrev gsaCmdBootCrumbs     : UInt64 := 5
abbrev gsaCmdSjtagStatus    : UInt64 := 100
abbrev gsaRspBit            : UInt64 := 0x80000000

-- `gsc,ctdl_ap_irq = gpa6-1` (`GPIO_ALIVE`, `zuma-ripcurrent-gsa-gsc.dtsi`)
abbrev gpioGpa6Con          : UInt64 := 0x154D00A0
abbrev gpioGpa6Dat          : UInt64 := 0x154D00A4
abbrev pinCtdlApIrq         : UInt64 := 1

-- `ST54L` eSE GPIOs (READ-ONLY — never written!)
abbrev gpioGpa0Dat          : UInt64 := 0x154D0004 -- gpa0-1 = ese_chip_enable
abbrev gpioGph1Dat          : UInt64 := 0x12040024 -- gph1-5 = esereset
abbrev pinEseChipEn         : UInt64 := 1
abbrev pinEseReset          : UInt64 := 5

-- `CMU_PERIC1` `USI15_USI` clock gates & `GPIO_PERIC1` `gpp22` (`zuma-caimito-ese.dtsi`)
abbrev cmuPeric1GatUsi15Ip  : UInt64 := 0x10C02060
abbrev cmuPeric1GatUsi15Pclk: UInt64 := 0x10C02064
abbrev gpioGpp22Con         : UInt64 := 0x10C40080 -- gpp22-0..3 = spi15_bus/cs

-- `spi_15@0x10CE0000` (Exynos S3C64xx / USI-SPI register offsets)
abbrev spi15Base            : UInt64 := 0x10CE0000
abbrev regSpiChCfg          : UInt64 := 0x00
abbrev regSpiModeCfg        : UInt64 := 0x08
abbrev regSpiSlaveSel       : UInt64 := 0x0C
abbrev regSpiStatus         : UInt64 := 0x14
abbrev regSpiTxData         : UInt64 := 0x18
abbrev regSpiRxData         : UInt64 := 0x1C
abbrev regSpiPacketCnt      : UInt64 := 0x20
abbrev regSpiPendingClr     : UInt64 := 0x24
abbrev regSpiFbClk          : UInt64 := 0x2C

-- ST54L T=1' framing constants (`SpiLayerComm.h`, `T1protocol.h`)
abbrev t1NadH2S             : UInt64 := 0x21
abbrev t1NadS2H             : UInt64 := 0x12
abbrev t1NadStH2S           : UInt64 := 0x12
abbrev t1NadStS2H           : UInt64 := 0x21
abbrev t1PcbResyncReq       : UInt64 := 0xC0
abbrev t1PcbResyncRsp       : UInt64 := 0xE0
abbrev t1PcbWtxReq          : UInt64 := 0xC3
abbrev t1PcbWtxRsp          : UInt64 := 0xE3
abbrev t1PcbIblockNs0       : UInt64 := 0x00
abbrev t1PcbIblockNs1       : UInt64 := 0x40
abbrev crcPreset            : UInt64 := 0xFFFF
abbrev crcPolyReflected     : UInt64 := 0x8408

abbrev okBit63              : UInt64 := (1 : UInt64) <<< 63

/-! ## 2. Pure ISO/IEC 13239 CRC-16 (`Iso13239CRC.cc`) & Helpers -/

@[inline]
def crcBitStep (crc : UInt64) : UInt64 :=
  if (crc &&& 1) != 0 then (crc >>> 1) ^^^ crcPolyReflected else crc >>> 1

def crc13239Byte (crc b : UInt64) : UInt64 :=
  let c0 := (crc ^^^ (b &&& 0xFF)) &&& 0xFFFF
  let c1 := crcBitStep c0
  let c2 := crcBitStep c1
  let c3 := crcBitStep c2
  let c4 := crcBitStep c3
  let c5 := crcBitStep c4
  let c6 := crcBitStep c5
  let c7 := crcBitStep c6
  crcBitStep c7

@[inline]
def crc13239Finish (crc : UInt64) : UInt64 :=
  (crc ^^^ 0xFFFF) &&& 0xFFFF

@[inline]
def crcLo (crc : UInt64) : UInt64 := crc &&& 0xFF

@[inline]
def crcHi (crc : UInt64) : UInt64 := (crc >>> 8) &&& 0xFF

def crcResyncReq : UInt64 :=
  crc13239Finish (crc13239Byte (crc13239Byte (crc13239Byte crcPreset t1NadH2S) t1PcbResyncReq) 0x00)

def crcWtxRsp (wtx : UInt64) : UInt64 :=
  let c := crc13239Byte (crc13239Byte (crc13239Byte crcPreset t1NadH2S) t1PcbWtxRsp) 0x01
  crc13239Finish (crc13239Byte c (wtx &&& 0xFF))

def crcGetChallengeLe6 : UInt64 :=
  let c0 := crc13239Byte (crc13239Byte (crc13239Byte crcPreset t1NadH2S) t1PcbIblockNs0) 0x05
  let c1 := crc13239Byte (crc13239Byte (crc13239Byte c0 0x00) 0x84) 0x00
  crc13239Finish (crc13239Byte (crc13239Byte c1 0x00) 0x06)

def crcGetCplcNs1 : UInt64 :=
  let c0 := crc13239Byte (crc13239Byte (crc13239Byte crcPreset t1NadH2S) t1PcbIblockNs1) 0x05
  let c1 := crc13239Byte (crc13239Byte (crc13239Byte c0 0x80) 0xCA) 0x9F
  crc13239Finish (crc13239Byte (crc13239Byte c1 0x7F) 0x00)

@[inline]
def lrc3 (b0 b1 b2 : UInt64) : UInt64 :=
  (b0 ^^^ b1 ^^^ b2) &&& 0xFF

@[inline]
def lrc4 (b0 b1 b2 b3 : UInt64) : UInt64 :=
  (b0 ^^^ b1 ^^^ b2 ^^^ b3) &&& 0xFF

@[inline]
def lrc8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt64) : UInt64 :=
  (b0 ^^^ b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ b5 ^^^ b6 ^^^ b7) &&& 0xFF

def lrcResyncReq12 : UInt64 := lrc3 t1NadStH2S t1PcbResyncReq 0x00
def lrcResyncReq21 : UInt64 := lrc3 t1NadStS2H t1PcbResyncReq 0x00

def lrcGetChallenge (nad : UInt64) : UInt64 :=
  lrc8 nad t1PcbIblockNs0 0x05 0x00 0x84 0x00 0x00 0x06

def lrcGetCplc (nad : UInt64) : UInt64 :=
  lrc8 nad t1PcbIblockNs1 0x05 0x80 0xCA 0x9F 0x7F 0x00

def lrcGetCplcNs (nad ns : UInt64) : UInt64 :=
  let pcb : UInt64 := if (ns &&& 1) != 0 then t1PcbIblockNs1 else t1PcbIblockNs0
  lrc8 nad pcb 0x05 0x80 0xCA 0x9F 0x7F 0x00

def lrcSelectIsd (nad ns : UInt64) : UInt64 :=
  let pcb : UInt64 := if (ns &&& 1) != 0 then t1PcbIblockNs1 else t1PcbIblockNs0
  lrc8 nad pcb 0x05 0x00 0xA4 0x04 0x00 0x00

-- Strictly read-only ISO 7816-4 / GlobalPlatform APDUs for ST54L eSE
def apduGetChallengeLe6 : ByteArray := ByteArray.mk #[0x00, 0x84, 0x00, 0x00, 0x06]
def apduGetCplc         : ByteArray := ByteArray.mk #[0x80, 0xCA, 0x9F, 0x7F, 0x00]
def apduSelectIsd       : ByteArray := ByteArray.mk #[0x00, 0xA4, 0x04, 0x00, 0x00]

/-- Builds a complete ISO 7816-4 T=1' I-block with LRC checksum:
    `[NAD, PCB(ns), LEN, APDU..., LRC]`. Pure helper for unit testing and framing verification. -/
def buildT1IblockLrc (txNad ns : UInt64) (apdu : @& ByteArray) : ByteArray := Id.run do
  let nadB : UInt8 := (txNad &&& 0xFF).toUInt8
  let pcbB : UInt8 := (if (ns &&& 1) != 0 then t1PcbIblockNs1 else t1PcbIblockNs0).toUInt8
  let lenB : UInt8 := (apdu.size &&& 0xFF).toUInt8
  let mut out := ByteArray.emptyWithCapacity (apdu.size + 4)
  out := ((out.push nadB).push pcbB).push lenB
  let mut lrc : UInt8 := nadB ^^^ pcbB ^^^ lenB
  for i in [:apdu.size] do
    let b := apdu.get! i
    out := out.push b
    lrc := lrc ^^^ b
  return out.push lrc

def isAllowedReadOnlyGsaCmd (cmd : UInt64) : Bool :=
  cmd == gsaCmdGetChipId || cmd == gsaCmdBootCrumbs || cmd == gsaCmdSjtagStatus

/-! ## 3. `GSA` (`0x16490000`) + `Titan M2` (`GSC`, `gpa6-1`) Mailbox Driver -/

@[export silo_gsa_probe_safe]
def gsaProbeSafe : BaseIO UInt64 := do
  let con ← Hal.probeRd32 gpioGpa6Con
  if con == 0xDEADFA17 then return 0xDEADFA17
  let dat ← Hal.probeRd32 gpioGpa6Dat
  let intmr0 ← Hal.probeRd32 (gsaMboxBase + gsaRegIntmr0)
  if intmr0 == 0xDEADFA17 then return 0xDEADFA17
  let intsr0 ← Hal.probeRd32 (gsaMboxBase + gsaRegIntsr0)
  let sr0 ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase)
  if dat == 0xDEADFA17 || intsr0 == 0xDEADFA17 || sr0 == 0xDEADFA17 then
    return 0xDEADFA17
  let ctdlLvl  : UInt64 := (dat.toUInt64 >>> pinCtdlApIrq) &&& 1
  let ctdlFunc : UInt64 := (con.toUInt64 >>> (pinCtdlApIrq <<< 2)) &&& 0xF
  return okBit63 |||
         (ctdlLvl <<< 62) |||
         (ctdlFunc <<< 56) |||
         ((intsr0.toUInt64 &&& 0xFF) <<< 48) |||
         ((intmr0.toUInt64 &&& 0xFF) <<< 40) |||
         (sr0.toUInt64 &&& 0xFFFFFFFF)

private partial def gsaPollRsp (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let sr ← Hal.probeRd32 (gsaMboxBase + gsaRegIntsr0)
  if sr == 0xDEADFA17 then return 0
  if (sr.toUInt64 &&& 1) != 0 then return 1
  gsaPollRsp (fuel - 1)

@[export silo_gsa_cmd0]
def gsaCmd0 (cmd : UInt64) : BaseIO UInt64 := do
  if !isAllowedReadOnlyGsaCmd cmd then
    return 0xE0000000
  let mr0 ← Hal.probeRd32 (gsaMboxBase + gsaRegIntmr0)
  if mr0 == 0xDEADFA17 then return 0xE3000000
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntmr0) (mr0.toUInt64 ||| 1).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntcr0) 1
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase) cmd.toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 4) 0
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntgr1) 1
  let got ← gsaPollRsp 200000
  if got == 0 then
    return 0xE1000000
  let rspCmd  ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase)
  let rspErr  ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase + 4)
  let rspArgc ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase + 8)
  let sr3     ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase + 12)
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntcr0) 1
  if rspCmd.toUInt64 == (cmd ||| gsaRspBit) && rspErr.toUInt64 == 0 then
    return okBit63 |||
           ((rspArgc.toUInt64 &&& 0xFF) <<< 40) |||
           (sr3.toUInt64 &&& 0xFFFFFFFF)
  else
    return ((rspErr.toUInt64 &&& 0xFF) <<< 48) |||
           ((rspArgc.toUInt64 &&& 0xFF) <<< 40) |||
           (sr3.toUInt64 &&& 0xFFFFFFFF)

@[export silo_gsa_sr_read]
def gsaSrRead (idx : UInt64) : BaseIO UInt64 := do
  if idx >= 16 then return 0
  let v ← hwRead32 (gsaMboxBase + gsaRegSrBase + (idx <<< 2))
  return v.toUInt64 &&& 0xFFFFFFFF

/-! ## 4. Non-Destructive `ST54L` eSE ISO 7816-4 T=1' over `spi_15@0x10CE0000` -/

private def checkEseReadyReadOnly : BaseIO UInt64 := do
  let a0 ← Hal.probeRd32 gpioGpa0Dat
  if a0 == 0xDEADFA17 then return 0xE2DEAD01
  let h1 ← Hal.probeRd32 gpioGph1Dat
  if h1 == 0xDEADFA17 then return 0xE2DEAD02
  let gIp ← Hal.probeRd32 cmuPeric1GatUsi15Ip
  if gIp == 0xDEADFA17 then return 0xE2DEAD03
  let gPk ← Hal.probeRd32 cmuPeric1GatUsi15Pclk
  if gPk == 0xDEADFA17 then return 0xE2DEAD04
  let eseEn  : UInt64 := (a0.toUInt64 >>> pinEseChipEn) &&& 1
  let eseRst : UInt64 := (h1.toUInt64 >>> pinEseReset) &&& 1
  let clkBit : UInt64 := (1 : UInt64) <<< 21
  let clkOn  : UInt64 :=
    if (gIp.toUInt64 &&& clkBit) != 0 && (gPk.toUInt64 &&& clkBit) != 0 then 1 else 0
  if eseEn != 0 && eseRst != 0 && clkOn != 0 then
    return 0
  else
    return (0xE2000000 : UInt64) ||| (clkOn <<< 2) ||| (eseEn <<< 1) ||| eseRst

private partial def drainSpi15Rx (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let st ← hwRead32 (spi15Base + regSpiStatus)
  if ((st.toUInt64 >>> 15) &&& 0x7F) != 0 then
    let _ ← hwRead32 (spi15Base + regSpiRxData)
    drainSpi15Rx (fuel - 1)

private partial def waitSpi15Rx (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let st ← hwRead32 (spi15Base + regSpiStatus)
  if ((st.toUInt64 >>> 15) &&& 0x7F) != 0 then
    let b ← hwRead32 (spi15Base + regSpiRxData)
    return 0x100 ||| (b.toUInt64 &&& 0xFF)
  waitSpi15Rx (fuel - 1)

private def spi15PrepMode0 : BaseIO Unit := do
  let con ← hwRead32 gpioGpp22Con
  hwWrite32 gpioGpp22Con ((con.toUInt64 &&& 0xFFFFFF0F) ||| 0x00000020).toUInt32
  hwWrite32 (spi15Base + regSpiSlaveSel) 1
  hwWrite32 (spi15Base + regSpiChCfg) 0x20
  hwWrite32 (spi15Base + regSpiChCfg) 0x00
  hwWrite32 (spi15Base + regSpiModeCfg) 0x00000000
  hwWrite32 (spi15Base + regSpiFbClk) 0x00000000
  hwWrite32 (spi15Base + regSpiPacketCnt) 0x00000000
  hwWrite32 (spi15Base + regSpiPendingClr) 0x1F
  hwWrite32 (spi15Base + regSpiChCfg) 0x00000003
  drainSpi15Rx 64

private def spi15EnsureMode0 : BaseIO Unit := do
  let con ← hwRead32 gpioGpp22Con
  let chCfg ← hwRead32 (spi15Base + regSpiChCfg)
  let modeCfg ← hwRead32 (spi15Base + regSpiModeCfg)
  if ((con.toUInt64 &&& 0xF0) == 0x20) &&
     ((chCfg.toUInt64 &&& 0x3F) == 0x03) &&
     (modeCfg.toUInt64 == 0) then
    hwWrite32 (spi15Base + regSpiSlaveSel) 1
    hwWrite32 (spi15Base + regSpiPendingClr) 0x1F
    drainSpi15Rx 64
  else
    spi15PrepMode0

private def spi15XferByte (txb : UInt64) : BaseIO UInt64 := do
  hwWrite32 (spi15Base + regSpiTxData) (txb &&& 0xFF).toUInt32
  let r ← waitSpi15Rx 20000
  if (r >>> 8) != 0 then return (r &&& 0xFF) else return 0xFF

private def spi15SendWtxRspLrc (txNad wtx : UInt64) : BaseIO Unit := do
  let lrc := lrc4 txNad t1PcbWtxRsp 0x01 (wtx &&& 0xFF)
  hwWrite32 (spi15Base + regSpiSlaveSel) 0
  let _ ← spi15XferByte txNad
  let _ ← spi15XferByte t1PcbWtxRsp
  let _ ← spi15XferByte 0x01
  let _ ← spi15XferByte (wtx &&& 0xFF)
  let _ ← spi15XferByte lrc
  hwWrite32 (spi15Base + regSpiSlaveSel) 1

private partial def scanNad4 (rem : UInt32) (firstB : UInt64) (firstRecorded : UInt32) : BaseIO UInt64 := do
  if rem == 0 then
    return (firstB &&& 0xFF)
  let b ← spi15XferByte 0x00
  let firstB' := if firstRecorded == 0 then b else firstB
  if b == t1NadStS2H || b == t1NadStH2S then
    return ((1 : UInt64) <<< 16) ||| ((b &&& 0xFF) <<< 8) ||| (firstB' &&& 0xFF)
  scanNad4 (rem - 1) firstB' 1

private partial def pollNadCsLoop (attempts : UInt32) (firstB : UInt64) (firstRecorded : UInt32) :
    BaseIO UInt64 := do
  if attempts == 0 then
    return (firstB &&& 0xFF)
  hwWrite32 (spi15Base + regSpiSlaveSel) 0
  let r ← scanNad4 4 firstB firstRecorded
  let firstB' := if firstRecorded == 0 then (r &&& 0xFF) else firstB
  if ((r >>> 16) &&& 1) != 0 then
    return ((1 : UInt64) <<< 16) ||| (r &&& 0xFF00) ||| (firstB' &&& 0xFF)
  hwWrite32 (spi15Base + regSpiSlaveSel) 1
  delayMs 1
  pollNadCsLoop (attempts - 1) firstB' 1

@[export silo_ese_spi_poll_raw8]
def eseSpiPollRaw8 : BaseIO UInt64 := do
  let err ← checkEseReadyReadOnly
  if err != 0 then return 0
  spi15PrepMode0
  hwWrite32 (spi15Base + regSpiSlaveSel) 0
  let b0 ← spi15XferByte 0x00
  let b1 ← spi15XferByte 0x00
  let b2 ← spi15XferByte 0x00
  let b3 ← spi15XferByte 0x00
  let b4 ← spi15XferByte 0x00
  let b5 ← spi15XferByte 0x00
  let b6 ← spi15XferByte 0x00
  let b7 ← spi15XferByte 0x00
  hwWrite32 (spi15Base + regSpiSlaveSel) 1
  return b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
         (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

private partial def lrcXorLoop (i len lrcAcc : UInt64) : BaseIO UInt64 := do
  if i >= len then return (lrcAcc &&& 0xFF)
  let d ← spi15XferByte 0x00
  lrcXorLoop (i + 1) len (lrcAcc ^^^ d)

private def tryResyncLrcNoPrep (txNad : UInt64) : BaseIO UInt64 := do
  let lrc := lrc3 txNad t1PcbResyncReq 0x00
  hwWrite32 (spi15Base + regSpiSlaveSel) 0
  let _ ← spi15XferByte txNad
  let _ ← spi15XferByte t1PcbResyncReq
  let _ ← spi15XferByte 0x00
  let _ ← spi15XferByte lrc
  hwWrite32 (spi15Base + regSpiSlaveSel) 1
  delayMs 3
  let nadR ← pollNadCsLoop 64 0 0
  if ((nadR >>> 16) &&& 1) == 0 then
    return nadR &&& 0xFF
  let rxNad := (nadR >>> 8) &&& 0xFF
  let pcb ← spi15XferByte 0x00
  let len ← spi15XferByte 0x00
  let l0 := lrc3 rxNad pcb len
  let lFin ← if len <= 8 then lrcXorLoop 0 len l0 else pure l0
  let rxLrc ← spi15XferByte 0x00
  hwWrite32 (spi15Base + regSpiSlaveSel) 1
  let expectRxNad : UInt64 := if txNad == t1NadStH2S then t1NadStS2H else t1NadStH2S
  let lrcOk : UInt64 := if len <= 8 && (rxLrc &&& 0xFF) == (lFin &&& 0xFF) then 1 else 0
  let ok    : UInt64 := if rxNad == expectRxNad && pcb == t1PcbResyncRsp && len == 0 && lrcOk == 1 then 1 else 0
  return (ok <<< 63) ||| (lrcOk <<< 62) |||
         ((txNad &&& 0xFF) <<< 32) ||| (rxNad <<< 24) |||
         ((pcb &&& 0xFF) <<< 16) ||| ((len &&& 0xFF) <<< 8) ||| (nadR &&& 0xFF)

@[export silo_ese_t1_resync]
def eseT1Resync : BaseIO UInt64 := do
  let err ← checkEseReadyReadOnly
  if err != 0 then return err
  spi15PrepMode0
  let r1 ← tryResyncLrcNoPrep t1NadStH2S
  if (r1 >>> 63) != 0 then return r1
  if ((r1 >>> 24) &&& 0xFF) == t1NadStS2H then return r1
  delayMs 5
  let r2 ← tryResyncLrcNoPrep t1NadStS2H
  if (r2 >>> 63) != 0 then return r2
  if ((r2 >>> 24) &&& 0xFF) != 0 then return r2
  if ((r1 >>> 24) &&& 0xFF) != 0 then return r1
  return r2

private def sendApdu5Lrc (txNad ns cla ins p1 p2 le : UInt64) : BaseIO Unit := do
  let pcb : UInt64 := if (ns &&& 1) != 0 then t1PcbIblockNs1 else t1PcbIblockNs0
  let lrc := lrc8 (txNad &&& 0xFF) pcb 0x05
                  (cla &&& 0xFF) (ins &&& 0xFF) (p1 &&& 0xFF) (p2 &&& 0xFF) (le &&& 0xFF)
  hwWrite32 (spi15Base + regSpiSlaveSel) 0
  let _ ← spi15XferByte (txNad &&& 0xFF)
  let _ ← spi15XferByte pcb
  let _ ← spi15XferByte 0x05
  let _ ← spi15XferByte (cla &&& 0xFF)
  let _ ← spi15XferByte (ins &&& 0xFF)
  let _ ← spi15XferByte (p1 &&& 0xFF)
  let _ ← spi15XferByte (p2 &&& 0xFF)
  let _ ← spi15XferByte (le &&& 0xFF)
  let _ ← spi15XferByte lrc
  hwWrite32 (spi15Base + regSpiSlaveSel) 1

/-- Unboxed pure-scalar `ST54L` T=1' APDU response (`<= 16` scalar leaves, 0 heap allocs). -/
structure ApduLrcRsp where
  ok        : Bool   := false
  lrcOk     : Bool   := false
  sw16      : UInt16 := 0
  payload48 : UInt64 := 0
  rxNad     : UInt8  := 0
  pcb       : UInt8  := 0
  len       : UInt8  := 0
  deriving DecidableEq, Inhabited

@[inline] private def mkApduLrcFail (lrcOk : Bool) (sw16 rxNad pcb len : UInt64) : ApduLrcRsp :=
  { ok        := false
    lrcOk     := lrcOk
    sw16      := (sw16 &&& 0xFFFF).toUInt16
    payload48 := 0
    rxNad     := (rxNad &&& 0xFF).toUInt8
    pcb       := (pcb &&& 0xFF).toUInt8
    len       := (len &&& 0xFF).toUInt8 }

@[inline] private def ApduLrcRsp.toAbiWord (r : ApduLrcRsp) : UInt64 :=
  if r.ok then
    (r.sw16.toUInt64 <<< 48) ||| (r.payload48 &&& 0xFFFFFFFFFFFF)
  else
    (((r.sw16.toUInt64) &&& 0x7FFF) <<< 48) |||
    ((if r.lrcOk then (1 : UInt64) else 0) <<< 32) |||
    (r.rxNad.toUInt64 <<< 24) |||
    (r.pcb.toUInt64 <<< 16) |||
    r.len.toUInt64

private def readIblockPayloadLrc (rxNad pcb len lrcInit : UInt64) : BaseIO ApduLrcRsp := do
  let mut idx : UInt64 := 0
  let mut lrcAcc : UInt64 := lrcInit
  let mut r0 : UInt64 := 0
  let mut r1 : UInt64 := 0
  let mut r2 : UInt64 := 0
  let mut r3 : UInt64 := 0
  let mut r4 : UInt64 := 0
  let mut r5 : UInt64 := 0
  let mut prev2 : UInt64 := 0
  let mut prev1 : UInt64 := 0
  while idx < len do
    let d ← spi15XferByte 0x00
    lrcAcc := (lrcAcc ^^^ d) &&& 0xFF
    if idx == 0 then r0 := d
    else if idx == 1 then r1 := d
    else if idx == 2 then r2 := d
    else if idx == 3 then r3 := d
    else if idx == 4 then r4 := d
    else if idx == 5 then r5 := d
    prev2 := prev1
    prev1 := d
    idx := idx + 1
  let rxLrc ← spi15XferByte 0x00
  let lrcOk := (rxLrc &&& 0xFF) == (lrcAcc &&& 0xFF)
  let trng48 := (r0 <<< 40) ||| (r1 <<< 32) ||| (r2 <<< 24) ||| (r3 <<< 16) ||| (r4 <<< 8) ||| r5
  let sw16 := ((prev2 &&& 0xFF) <<< 8) ||| (prev1 &&& 0xFF)
  if lrcOk && sw16 == 0x9000 && len >= 8 then
    return {
      ok        := true
      lrcOk     := true
      sw16      := 0x9000
      payload48 := trng48 &&& 0xFFFFFFFFFFFF
      rxNad     := (rxNad &&& 0xFF).toUInt8
      pcb       := (pcb &&& 0xFF).toUInt8
      len       := (len &&& 0xFF).toUInt8
    }
  return mkApduLrcFail lrcOk sw16 rxNad pcb len

private def readCplcPayloadLrc (rxNad pcb len lrcInit : UInt64) : BaseIO ApduLrcRsp := do
  let mut idx : UInt64 := 0
  let mut lrcAcc : UInt64 := lrcInit
  let mut d0 : UInt64 := 0
  let mut d1 : UInt64 := 0
  let mut d2 : UInt64 := 0
  let mut d3 : UInt64 := 0
  let mut d4 : UInt64 := 0
  let mut d5 : UInt64 := 0
  let mut d6 : UInt64 := 0
  let mut d7 : UInt64 := 0
  let mut d8 : UInt64 := 0
  let mut prev2 : UInt64 := 0
  let mut prev1 : UInt64 := 0
  while idx < len do
    let d ← spi15XferByte 0x00
    lrcAcc := (lrcAcc ^^^ d) &&& 0xFF
    if idx == 0 then d0 := d
    else if idx == 1 then d1 := d
    else if idx == 2 then d2 := d
    else if idx == 3 then d3 := d
    else if idx == 4 then d4 := d
    else if idx == 5 then d5 := d
    else if idx == 6 then d6 := d
    else if idx == 7 then d7 := d
    else if idx == 8 then d8 := d
    prev2 := prev1
    prev1 := d
    idx := idx + 1
  let rxLrc ← spi15XferByte 0x00
  let lrcOk := (rxLrc &&& 0xFF) == (lrcAcc &&& 0xFF)
  let hasTag := d0 == 0x9F && d1 == 0x7F && len >= 11
  let icFab16  := if hasTag then (d3 <<< 8) ||| d4 else (d0 <<< 8) ||| d1
  let icType16 := if hasTag then (d5 <<< 8) ||| d6 else (d2 <<< 8) ||| d3
  let osId16   := if hasTag then (d7 <<< 8) ||| d8 else (d4 <<< 8) ||| d5
  let packed48 := ((icFab16 &&& 0xFFFF) <<< 32) ||| ((icType16 &&& 0xFFFF) <<< 16) ||| (osId16 &&& 0xFFFF)
  let sw16 := ((prev2 &&& 0xFF) <<< 8) ||| (prev1 &&& 0xFF)
  if lrcOk && sw16 == 0x9000 && len >= 8 then
    return {
      ok        := true
      lrcOk     := true
      sw16      := 0x9000
      payload48 := packed48 &&& 0xFFFFFFFFFFFF
      rxNad     := (rxNad &&& 0xFF).toUInt8
      pcb       := (pcb &&& 0xFF).toUInt8
      len       := (len &&& 0xFF).toUInt8
    }
  return mkApduLrcFail lrcOk sw16 rxNad pcb len

private def readSelectPayloadLrc (rxNad pcb len lrcInit : UInt64) : BaseIO ApduLrcRsp := do
  let mut idx : UInt64 := 0
  let mut lrcAcc : UInt64 := lrcInit
  let mut d0 : UInt64 := 0
  let mut d1 : UInt64 := 0
  let mut d2 : UInt64 := 0
  let mut d3 : UInt64 := 0
  let mut d4 : UInt64 := 0
  let mut prev2 : UInt64 := 0
  let mut prev1 : UInt64 := 0
  while idx < len do
    let d ← spi15XferByte 0x00
    lrcAcc := (lrcAcc ^^^ d) &&& 0xFF
    if idx == 0 then d0 := d
    else if idx == 1 then d1 := d
    else if idx == 2 then d2 := d
    else if idx == 3 then d3 := d
    else if idx == 4 then d4 := d
    prev2 := prev1
    prev1 := d
    idx := idx + 1
  let rxLrc ← spi15XferByte 0x00
  let lrcOk := (rxLrc &&& 0xFF) == (lrcAcc &&& 0xFF)
  let sw16 := ((prev2 &&& 0xFF) <<< 8) ||| (prev1 &&& 0xFF)
  if lrcOk && sw16 == 0x9000 && len >= 2 then
    let fci48 := ((len &&& 0xFF) <<< 40) ||| ((d0 &&& 0xFF) <<< 32) |||
                 ((d1 &&& 0xFF) <<< 24) ||| ((d2 &&& 0xFF) <<< 16) |||
                 ((d3 &&& 0xFF) <<< 8)  ||| (d4 &&& 0xFF)
    return {
      ok        := true
      lrcOk     := true
      sw16      := 0x9000
      payload48 := fci48 &&& 0xFFFFFFFFFFFF
      rxNad     := (rxNad &&& 0xFF).toUInt8
      pcb       := (pcb &&& 0xFF).toUInt8
      len       := (len &&& 0xFF).toUInt8
    }
  return mkApduLrcFail lrcOk sw16 rxNad pcb len

/-- `rspMode`: `0` = GET CHALLENGE (6B TRNG), `1` = GET CPLC, `2` = SELECT ISD (FCI).
    Returns `(ApduLrcRsp, nextNs)` (8 scalar leaves, auto-unboxed) so consecutive I-blocks stay synchronized across 6C/61 retries. -/
private partial def waitApduRspLrcWithNs
    (txNad curNs cla ins p1 p2 le rspMode : UInt64)
    (wtxLeft rblkLeft swLeft : UInt32) : BaseIO (ApduLrcRsp × UInt64) := do
  let nextNs := (curNs ^^^ 1) &&& 1
  let nadR ← pollNadCsLoop 64 0 0
  if ((nadR >>> 16) &&& 1) == 0 then
    return ({ len := (nadR &&& 0xFF).toUInt8 }, curNs)
  let rxNad := (nadR >>> 8) &&& 0xFF
  let pcb ← spi15XferByte 0x00
  let len ← spi15XferByte 0x00
  if pcb == t1PcbWtxReq && len == 1 then
    let wtx ← spi15XferByte 0x00
    let rxLrc ← spi15XferByte 0x00
    hwWrite32 (spi15Base + regSpiSlaveSel) 1
    let lrcOk := (rxLrc &&& 0xFF) == lrc4 rxNad pcb len wtx
    if lrcOk && wtxLeft != 0 then
      delayMs 1
      spi15SendWtxRspLrc txNad wtx
      delayMs 3
      waitApduRspLrcWithNs txNad curNs cla ins p1 p2 le rspMode (wtxLeft - 1) rblkLeft swLeft
    else
      return (mkApduLrcFail lrcOk 0 rxNad pcb len, curNs)
  else if (pcb &&& 0xC0) == 0x80 then
    let l0 := lrc3 rxNad pcb len
    let lFin ← if len <= 64 then lrcXorLoop 0 len l0 else pure l0
    let rxLrc ← spi15XferByte 0x00
    hwWrite32 (spi15Base + regSpiSlaveSel) 1
    let lrcOk := len == 0 && (rxLrc &&& 0xFF) == (lFin &&& 0xFF)
    if lrcOk && rblkLeft != 0 then
      let reqNs := (pcb >>> 4) &&& 1
      delayMs 2
      sendApdu5Lrc txNad reqNs cla ins p1 p2 le
      delayMs 3
      waitApduRspLrcWithNs txNad reqNs cla ins p1 p2 le rspMode wtxLeft (rblkLeft - 1) swLeft
    else
      return (mkApduLrcFail lrcOk 0 rxNad pcb len, curNs)
  else if (pcb &&& 0x80) == 0 then
    let maxLen : UInt64 := if rspMode != 0 then 255 else 64
    if len >= 2 && len <= maxLen then
      let l0 := lrc3 rxNad pcb len
      let res ←
        if rspMode == 1 then
          readCplcPayloadLrc rxNad pcb len l0
        else if rspMode == 2 then
          readSelectPayloadLrc rxNad pcb len l0
        else
          readIblockPayloadLrc rxNad pcb len l0
      hwWrite32 (spi15Base + regSpiSlaveSel) 1
      if res.ok then
        return (res, nextNs)
      let sw1 := (res.sw16.toUInt64 >>> 8) &&& 0xFF
      let sw2 := res.sw16.toUInt64 &&& 0xFF
      if !res.lrcOk || swLeft == 0 then
        return (res, nextNs)
      else if sw1 == 0x6C then
        delayMs 2
        sendApdu5Lrc txNad nextNs cla ins p1 p2 sw2
        delayMs 3
        waitApduRspLrcWithNs txNad nextNs cla ins p1 p2 sw2 rspMode wtxLeft rblkLeft (swLeft - 1)
      else if sw1 == 0x61 then
        delayMs 2
        sendApdu5Lrc txNad nextNs 0x00 0xC0 0x00 0x00 sw2
        delayMs 3
        waitApduRspLrcWithNs txNad nextNs 0x00 0xC0 0x00 0x00 sw2 rspMode wtxLeft rblkLeft (swLeft - 1)
      else
        return (res, nextNs)
    else
      let l0 := lrc3 rxNad pcb len
      let lFin ← if len <= 255 then lrcXorLoop 0 len l0 else pure l0
      let rxLrc ← spi15XferByte 0x00
      hwWrite32 (spi15Base + regSpiSlaveSel) 1
      let lrcOk := len <= 255 && (rxLrc &&& 0xFF) == (lFin &&& 0xFF)
      return (mkApduLrcFail lrcOk 0 rxNad pcb len, nextNs)
  else
    let l0 := lrc3 rxNad pcb len
    let lFin ← if len <= 64 then lrcXorLoop 0 len l0 else pure l0
    let rxLrc ← spi15XferByte 0x00
    hwWrite32 (spi15Base + regSpiSlaveSel) 1
    let lrcOk := len <= 64 && (rxLrc &&& 0xFF) == (lFin &&& 0xFF)
    return (mkApduLrcFail lrcOk 0 rxNad pcb len, curNs)

private def apduExchangeLrcWithNs (txNad ns cla ins p1 p2 le rspMode : UInt64) :
    BaseIO (ApduLrcRsp × UInt64) := do
  let ns0 := ns &&& 1
  sendApdu5Lrc txNad ns0 cla ins p1 p2 le
  delayMs 3
  waitApduRspLrcWithNs txNad ns0 cla ins p1 p2 le rspMode 4 3 2

private def apduExchangeLrcRsp (txNad ns cla ins p1 p2 le rspMode : UInt64) : BaseIO ApduLrcRsp := do
  let (res, _) ← apduExchangeLrcWithNs txNad ns cla ins p1 p2 le rspMode
  return res

private def apduExchangeLrc (txNad ns cla ins p1 p2 le rspMode : UInt64) : BaseIO UInt64 := do
  let res ← apduExchangeLrcRsp txNad ns cla ins p1 p2 le rspMode
  return res.toAbiWord

@[export silo_ese_t1_get_challenge]
def eseT1GetChallenge : BaseIO UInt64 := do
  let err ← checkEseReadyReadOnly
  if err != 0 then return err
  spi15EnsureMode0
  let r1 ← apduExchangeLrc t1NadStH2S 0 0x00 0x84 0x00 0x00 0x06 0
  if (r1 >>> 48) == 0x9000 then return r1
  if ((r1 >>> 24) &&& 0xFF) == t1NadStS2H then return r1
  delayMs 5
  let r2 ← apduExchangeLrc t1NadStS2H 0 0x00 0x84 0x00 0x00 0x06 0
  if (r2 >>> 48) == 0x9000 then return r2
  return if r2 != 0 then r2 else r1

@[export silo_ese_t1_get_cplc_ns]
def eseT1GetCplcNs (ns : UInt64) : BaseIO UInt64 := do
  let err ← checkEseReadyReadOnly
  if err != 0 then return err
  spi15EnsureMode0
  let ns0 := ns &&& 1
  let r1 ← apduExchangeLrc t1NadStH2S ns0 0x80 0xCA 0x9F 0x7F 0x00 1
  if (r1 >>> 48) == 0x9000 then return r1
  if ((r1 >>> 24) &&& 0xFF) == t1NadStS2H then return r1
  delayMs 5
  let r2 ← apduExchangeLrc t1NadStS2H ns0 0x80 0xCA 0x9F 0x7F 0x00 1
  if (r2 >>> 48) == 0x9000 then return r2
  return if r2 != 0 then r2 else r1

@[export silo_ese_t1_select_isd_ns]
def eseT1SelectIsdNs (ns : UInt64) : BaseIO UInt64 := do
  let err ← checkEseReadyReadOnly
  if err != 0 then return err
  spi15EnsureMode0
  let ns0 := ns &&& 1
  let r1 ← apduExchangeLrc t1NadStH2S ns0 0x00 0xA4 0x04 0x00 0x00 2
  if (r1 >>> 48) == 0x9000 then return r1
  if ((r1 >>> 24) &&& 0xFF) == t1NadStS2H then return r1
  delayMs 5
  let r2 ← apduExchangeLrc t1NadStS2H ns0 0x00 0xA4 0x04 0x00 0x00 2
  if (r2 >>> 48) == 0x9000 then return r2
  return if r2 != 0 then r2 else r1

@[export silo_ese_t1_get_cplc]
def eseT1GetCplc : BaseIO UInt64 :=
  eseT1GetCplcNs 1

@[export silo_ese_t1_session_probe]
def eseT1SessionProbe : BaseIO UInt64 := do
  let err ← checkEseReadyReadOnly
  if err != 0 then return err
  spi15PrepMode0
  let rs ← tryResyncLrcNoPrep t1NadStH2S
  if (rs >>> 63) == 0 then return rs
  delayMs 2
  apduExchangeLrc t1NadStH2S 0 0x00 0x84 0x00 0x00 0x06 0

/-! ## 5. Bijective TRNG Mixer & BLAKE3-DRBG Seed Hook -/

@[inline]
private def mulBit (acc a b bit : UInt64) : UInt64 :=
  acc + ((a <<< bit) &&& ((0 : UInt64) - ((b >>> bit) &&& 1)))

@[inline]
private def mul8Bits (acc a b base : UInt64) : UInt64 :=
  let s0 := mulBit acc a b base
  let s1 := mulBit s0  a b (base + 1)
  let s2 := mulBit s1  a b (base + 2)
  let s3 := mulBit s2  a b (base + 3)
  let s4 := mulBit s3  a b (base + 4)
  let s5 := mulBit s4  a b (base + 5)
  let s6 := mulBit s5  a b (base + 6)
  mulBit s6 a b (base + 7)

def mul64 (a b : UInt64) : UInt64 :=
  let r0 := mul8Bits 0  a b 0
  let r1 := mul8Bits r0 a b 8
  let r2 := mul8Bits r1 a b 16
  let r3 := mul8Bits r2 a b 24
  let r4 := mul8Bits r3 a b 32
  let r5 := mul8Bits r4 a b 40
  let r6 := mul8Bits r5 a b 48
  mul8Bits r6 a b 56

@[inline]
def splitmix64 (x : UInt64) : UInt64 :=
  let z0 := x + 0x9E3779B97F4A7C15
  let z1 := mul64 (z0 ^^^ (z0 >>> 30)) 0xBF58476D1CE4E5B9
  let z2 := mul64 (z1 ^^^ (z1 >>> 27)) 0x94D049BB133111EB
  z2 ^^^ (z2 >>> 31)

@[export silo_ese_mix_entropy]
def eseMixEntropy (trng48 salt64 : UInt64) : UInt64 :=
  splitmix64 (trng48 ^^^ mul64 salt64 0xD6E8FEB86659FD93)

private def hexFixedStr (v : UInt64) (nibbles : Nat) : String := Id.run do
  let digits := "0123456789abcdef".toUTF8
  let mut chars : List Char := []
  for i in [:nibbles] do
    let nib := ((v >>> ((nibbles - 1 - i).toUInt64 * 4)) &&& 0xF).toNat
    chars := Char.ofNat (digits.get! nib).toNat :: chars
  return "0x" ++ String.ofList chars.reverse

private def fmtSw16 (res : ApduLrcRsp) : String :=
  hexFixedStr res.sw16.toUInt64 4

-- One-shot cached hardware identifiers for BLAKE3-DRBG seeding (avoids repeated SPI/TIPC overhead)
initialize eseCplcCacheRef  : IO.Ref (Bool × UInt64) ← IO.mkRef (false, 0)
initialize kmSeedCacheRef   : IO.Ref (Bool × UInt64) ← IO.mkRef (false, 0)
initialize allowSlowHwSeedRef : IO.Ref Bool ← IO.mkRef false

/-- Enable synchronous `ST54L` SPI15 + Trusty KeyMint TIPC entropy mixing in `seedBlake3Drbg`
    once early cold-boot hardware (`Usb.usbInit`) has finished enumerating. -/
def enableSlowHwSeed : BaseIO Unit :=
  allowSlowHwSeedRef.set true

/-- Non-destructive hardware probe + 48-bit `ST54L` `GET CHALLENGE` TRNG read.
    Returns `none` on QEMU or if `spi_15` / `ST54L` is unavailable. -/
def readTrng48Safe (isQemuVirt : Bool) : BaseIO (Option UInt64) := do
  if isQemuVirt then return none
  if (← checkEseReadyReadOnly) != 0 then return none
  if (← Hal.probeRd32 spi15Base) == 0xDEADFA17 then return none
  if (← Hal.probeRd32 gpioGpp22Con) == 0xDEADFA17 then return none
  let r ← eseT1GetChallenge
  if (r >>> 48) == 0x9000 then
    return some (r &&& 0xFFFFFFFFFFFF)
  let rSess ← eseT1SessionProbe
  if (rSess >>> 48) == 0x9000 then
    return some (rSess &&& 0xFFFFFFFFFFFF)
  return none

/-- Non-destructive read of 48-bit `ST54L` CPLC (`icFab16 || icType16 || osId16`, cached once per boot). -/
def readCplc48Safe (isQemuVirt : Bool) : BaseIO (Option UInt64) := do
  if isQemuVirt then return none
  let (probed, cached) ← eseCplcCacheRef.get
  if probed then
    return if cached != 0 then some cached else none
  if (← checkEseReadyReadOnly) != 0 then
    eseCplcCacheRef.set (true, 0)
    return none
  if (← Hal.probeRd32 spi15Base) == 0xDEADFA17 || (← Hal.probeRd32 gpioGpp22Con) == 0xDEADFA17 then
    eseCplcCacheRef.set (true, 0)
    return none
  spi15PrepMode0
  let rs ← tryResyncLrcNoPrep t1NadStH2S
  let txNad := if (rs >>> 63) != 0 then t1NadStH2S else t1NadStS2H
  let (c0, _) ← apduExchangeLrcWithNs txNad 0 0x80 0xCA 0x9F 0x7F 0x00 1
  if c0.ok then
    let v := c0.payload48
    eseCplcCacheRef.set (true, v)
    return some v
  else
    eseCplcCacheRef.set (true, 0)
    return none

/-- SError-safe read-only live probe of GSA/Titan M2 (`0x16490000`) and `ST54L` eSE over `spi_15@0x10CE0000`:
    issues strictly non-destructive `RESYNC` -> `GET DATA CPLC (80 CA 9F 7F 00)` -> `SELECT ISD (00 A4 04 00 00)`
    (with post-SELECT `GET CPLC` retry if needed) -> `GET CHALLENGE (00 84 00 00 06)`, printing exact `SW` and
    hex payload summaries. Never toggles `ese_chip_enable` or `esereset`. -/
def probeAndReadChallenge (isQemuVirt : Bool) : BaseIO String := do
  if isQemuVirt then
    return "UNSUP(qemu)"
  let gsaP ← gsaProbeSafe
  let gsaStr ←
    if (gsaP >>> 63) == 1 then
      let chip ← gsaCmd0 gsaCmdGetChipId
      if (chip >>> 63) == 1 then
        pure ("OK(probe=" ++ Console.hex64Str gsaP ++ ",chip=" ++ Console.hex64Str (chip &&& 0xFFFFFFFF) ++ ")")
      else
        pure ("OK(probe=" ++ Console.hex64Str gsaP ++ ",chipErr=" ++ Console.hex64Str chip ++ ")")
    else
      pure ("ERR(mmio=" ++ Console.hex64Str gsaP ++ ")")
  let readyErr ← checkEseReadyReadOnly
  let eseStr ←
    if readyErr != 0 then
      pure ("UNSUP(ready=" ++ Console.hex64Str readyErr ++ ")")
    else if (← Hal.probeRd32 spi15Base) == 0xDEADFA17 || (← Hal.probeRd32 gpioGpp22Con) == 0xDEADFA17 then
      pure "ERR(spi15_fault)"
    else do
      spi15PrepMode0
      let rs1 ← tryResyncLrcNoPrep t1NadStH2S
      let (rs, txNad) ←
        if (rs1 >>> 63) != 0 then pure (rs1, t1NadStH2S)
        else do
          delayMs 3
          let rs2 ← tryResyncLrcNoPrep t1NadStS2H
          if (rs2 >>> 63) != 0 then pure (rs2, t1NadStS2H)
          else pure (rs1, t1NadStH2S)
      if (rs >>> 63) == 0 then
        pure ("ERR(resync=" ++ Console.hex64Str rs ++ ")")
      else do
        delayMs 2
        let (cplc0, ns1) ← apduExchangeLrcWithNs txNad 0 0x80 0xCA 0x9F 0x7F 0x00 1
        delayMs 2
        let (selR, ns2) ← apduExchangeLrcWithNs txNad ns1 0x00 0xA4 0x04 0x00 0x00 2
        let (cplcR, ns3) ←
          if !cplc0.ok && selR.ok then do
            delayMs 2
            apduExchangeLrcWithNs txNad ns2 0x80 0xCA 0x9F 0x7F 0x00 1
          else
            pure (cplc0, ns2)
        delayMs 2
        let (chalR, _) ← apduExchangeLrcWithNs txNad ns3 0x00 0x84 0x00 0x00 0x06 0
        if cplcR.ok then
          eseCplcCacheRef.set (true, cplcR.payload48)
        let cplcOk := cplcR.ok
        let selOk  := selR.ok
        let chalOk := chalR.ok
        let cplcPart :=
          "cplc_sw=" ++ fmtSw16 cplcR ++
          (if cplcOk then ",cplc=" ++ hexFixedStr cplcR.payload48 12 else "")
        let selPart :=
          ",sel_sw=" ++ fmtSw16 selR ++
          (if selOk then ",fci=" ++ hexFixedStr selR.payload48 12 else "")
        let chalPart :=
          ",chal_sw=" ++ fmtSw16 chalR ++
          (if chalOk then ",trng48=" ++ hexFixedStr chalR.payload48 12 else "")
        if chalOk || cplcOk || selOk then
          pure ("OK(" ++ cplcPart ++ selPart ++ chalPart ++ ")")
        else
          pure ("ERR(" ++ cplcPart ++ selPart ++ chalPart ++ ",rsp=" ++ Console.hex64Str chalR.toAbiWord ++ ")")
  return "gsa=" ++ gsaStr ++ " ese=" ++ eseStr

private def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32Le (pushU32Le b v.toUInt32) (v >>> 32).toUInt32

/-- One-shot Trusty KeyMint `KM_GET_VERSION_2` + `KM_ADD_RNG_ENTROPY` DRBG mixer on hardware.
    Returns `(kmMixed, kmEntropyWord)` (returns `(false, 0)` immediately on QEMU). -/
private def mixTrustyKeymintEntropyOnce (isQemuVirt : Bool) (preSeed32 : @& ByteArray) :
    BaseIO (Bool × UInt64) := do
  if isQemuVirt then return (false, 0)
  let (probed, cached) ← kmSeedCacheRef.get
  if probed then
    return (cached != 0, cached)
  -- KM_GET_VERSION_2 = (28 << 2) with max_message_version = 4
  let reqV2 := pushU32Le (pushU32Le (ByteArray.emptyWithCapacity 8) ((28 : UInt32) <<< 2)) 4
  -- KM_ADD_RNG_ENTROPY = (8 << 2) with u32 len + preSeed32
  let mut reqRng := pushU32Le (pushU32Le (ByteArray.emptyWithCapacity (8 + preSeed32.size)) ((8 : UInt32) <<< 2)) preSeed32.size.toUInt32
  for i in [:preSeed32.size] do reqRng := reqRng.push (preSeed32.get! i)
  let (metaR, rsps) ← TrustyTipc.trustyCallPortSeq false "com.android.trusty.keymaster"
    TrustyTipc.shmDefaultPa TrustyTipc.shmDefaultSz [reqV2, reqRng] 256
  if (metaR >>> 63) == 1 then
    match rsps with
    | rspV2 :: _ =>
      if rspV2.size >= 20 && SiloPlatform.read32Le rspV2 4 == 0 then
        let w0 := SiloPlatform.read32Le rspV2 8
        let w1 := SiloPlatform.read32Le rspV2 12
        let w2 := SiloPlatform.read32Le rspV2 16
        let kmWord := eseMixEntropy ((w0.toUInt64 <<< 32) ||| w1.toUInt64) (w2.toUInt64 ^^^ metaR)
        kmSeedCacheRef.set (true, if kmWord == 0 then 1 else kmWord)
        return (true, if kmWord == 0 then 1 else kmWord)
    | _ => pure ()
  kmSeedCacheRef.set (true, 0)
  return (false, 0)

/-- Seed hook for BLAKE3-DRBG: mixes `ST54L` 48-bit TRNG + `ST54L` CPLC + Trusty KeyMint
    `KM_GET_VERSION_2`/`KM_ADD_RNG_ENTROPY` (when available on hardware) with `Hal.cntpct` and
    caller `salt64` via `eseMixEntropy` + `Vault.b3HashPublicBytes` to produce a 32-byte seed.
    Returns `(hwEntropyUsed, seed32)`. -/
def seedBlake3Drbg (isQemuVirt : Bool) (salt64 : UInt64) : BaseIO (Bool × ByteArray) := do
  let ticks ← if isQemuVirt then pure (salt64 ^^^ 0x51454D5554524E47) else Hal.cntpct
  let slowOk := !isQemuVirt && (← allowSlowHwSeedRef.get)
  let trngOpt ← if slowOk then readTrng48Safe false else pure none
  let cplcOpt ← if slowOk then readCplc48Safe false else pure none
  let trngWord := trngOpt.getD 0
  let cplcWord := cplcOpt.getD 0
  let m0 := eseMixEntropy trngWord (salt64 ^^^ ticks ^^^ cplcWord)
  let m1 := eseMixEntropy (trngWord ^^^ ticks) (m0 ^^^ 0x5345435F454C454D)
  let preInp := pushU64Le (pushU64Le (pushU64Le (pushU64Le "SILO_ESE_B3SEED1".toUTF8 m0) m1) cplcWord) ticks
  let preDig := Vault.b3HashPublicBytes preInp preInp.size
  let mut preSeed := ByteArray.emptyWithCapacity 32
  preSeed := pushU64Le preSeed preDig.w0
  preSeed := pushU64Le preSeed preDig.w1
  preSeed := pushU64Le preSeed preDig.w2
  preSeed := pushU64Le preSeed preDig.w3
  -- Avoid calling Trusty KeyMint TIPC (FF-A) inside automatic DRBG seeding: on Exynos 5400
  -- (komodo), any Trusty TIPC call before cold modem bring-up triggers a deterministic CP drop
  -- (`cp2ap=0x83`). Hardware ST54L 48-bit TRNG + CPLC + CNTPCT already feed BLAKE3-DRBG directly.
  let (kmOk, kmWord) : Bool × UInt64 := (false, 0)
  let hwUsed := trngOpt.isSome || cplcOpt.isSome || kmOk
  if !kmOk then
    return (hwUsed, preSeed)
  let finInp := pushU64Le (pushU64Le preInp kmWord) (m0 ^^^ kmWord)
  let dig := Vault.b3HashPublicBytes finInp finInp.size
  let mut seed := ByteArray.emptyWithCapacity 32
  seed := pushU64Le seed dig.w0
  seed := pushU64Le seed dig.w1
  seed := pushU64Le seed dig.w2
  seed := pushU64Le seed dig.w3
  return (hwUsed, seed)

/-! ## 6. Kernel-Checked `decide` Proof Bundles -/

theorem gsa_allowlist_and_alignment_proofs :
    isAllowedReadOnlyGsaCmd gsaCmdGetChipId = true ∧
    isAllowedReadOnlyGsaCmd gsaCmdBootCrumbs = true ∧
    isAllowedReadOnlyGsaCmd gsaCmdSjtagStatus = true ∧
    isAllowedReadOnlyGsaCmd 60 = false ∧
    isAllowedReadOnlyGsaCmd 61 = false ∧
    isAllowedReadOnlyGsaCmd 70 = false ∧
    (gsaMboxBase &&& 0xFFF) = 0 ∧
    (spi15Base &&& 0xFFF) = 0 ∧
    (gsaRegSrBase &&& 3) = 0 ∧
    (gpioGpa6Con &&& 3) = 0 := by
  decide

set_option maxRecDepth 16384 in
theorem iso13239_t1_crc_resync_proof :
    let cR := crcResyncReq
    let rR := crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte crcPreset t1NadH2S) t1PcbResyncReq) 0x00) (crcLo cR)) (crcHi cR)
    cR = 0x5581 ∧ rR = 0xF0B8 := by
  decide

set_option maxRecDepth 16384 in
theorem iso13239_t1_crc_challenge_proof :
    let cC := crcGetChallengeLe6
    let rC := crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte crcPreset t1NadH2S) t1PcbIblockNs0) 0x05) 0x00) 0x84) 0x00) 0x00) 0x06) (crcLo cC)) (crcHi cC)
    cC = 0x9A0F ∧ rC = 0xF0B8 := by
  decide

set_option maxRecDepth 16384 in
theorem iso13239_t1_crc_cplc_proof :
    let cP := crcGetCplcNs1
    let rP := crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte (crc13239Byte crcPreset t1NadH2S) t1PcbIblockNs1) 0x05) 0x80) 0xCA) 0x9F) 0x7F) 0x00) (crcLo cP)) (crcHi cP)
    cP = 0xBA2D ∧ rP = 0xF0B8 := by
  decide

theorem st54l_lrc_vectors_exact :
    lrc3 0x21 0x81 0x00 = 0xA0 ∧
    lrc3 0x21 0xE0 0x00 = 0xC1 ∧
    lrc3 0x12 0xC0 0x00 = 0xD2 ∧
    lrc3 0x21 0xC0 0x00 = 0xE1 ∧
    lrcGetChallenge 0x12 = 0x95 ∧
    lrcGetCplc 0x12 = 0xFD ∧
    lrcGetCplcNs 0x12 0 = 0xBD ∧
    lrcGetCplcNs 0x12 1 = 0xFD ∧
    lrcSelectIsd 0x12 0 = 0xB7 ∧
    lrcSelectIsd 0x12 1 = 0xF7 := by
  decide

set_option maxRecDepth 16384 in
theorem mix_entropy_bijective_proofs :
    mul64 0xBF58476D1CE4E5B9 0x96DE1B173F119089 = 1 ∧
    mul64 0x94D049BB133111EB 0x319642B2D24D8EC3 = 1 ∧
    mul64 0xBF58476D1CE4E5B9 0x123456789ABCDEF1 =
      (0xBF58476D1CE4E5B9 : UInt64) * 0x123456789ABCDEF1 ∧
    (0xD6E8FEB86659FD93 : UInt64) &&& 1 = 1 ∧
    eseMixEntropy 0 0 ≠ 0 ∧
    eseMixEntropy 0 0 ≠ eseMixEntropy 1 0 ∧
    eseMixEntropy 0 0 ≠ eseMixEntropy 0 1 ∧
    eseMixEntropy 1 0 ≠ eseMixEntropy 0 1 ∧
    eseMixEntropy 0x123456789ABC 0xDEADBEEFCAFEBABE ≠
      eseMixEntropy 0x123456789ABD 0xDEADBEEFCAFEBABE ∧
    eseMixEntropy 0x123456789ABC 0xDEADBEEFCAFEBABE ≠
      eseMixEntropy 0x123456789ABC 0xDEADBEEFCAFEBABF := by
  decide

def selfTestSecElem (scratchBase : UInt64) : BaseIO Bool := do
  let (hw1, s1) ← seedBlake3Drbg true 0x1122334455667788
  let (_, s2) ← seedBlake3Drbg true 0x1122334455667789
  let pQemu ← probeAndReadChallenge true
  let fChal := buildT1IblockLrc t1NadStH2S 0 apduGetChallengeLe6
  let fCplc := buildT1IblockLrc t1NadStH2S 0 apduGetCplc
  let fCplc1 := buildT1IblockLrc t1NadStH2S 1 apduGetCplc
  let fSel0 := buildT1IblockLrc t1NadStH2S 0 apduSelectIsd
  let fSel1 := buildT1IblockLrc t1NadStH2S 1 apduSelectIsd
  let apduOk :=
    fChal == ByteArray.mk #[0x12, 0x00, 0x05, 0x00, 0x84, 0x00, 0x00, 0x06, 0x95] &&
    fCplc == ByteArray.mk #[0x12, 0x00, 0x05, 0x80, 0xCA, 0x9F, 0x7F, 0x00, 0xBD] &&
    fCplc1 == ByteArray.mk #[0x12, 0x40, 0x05, 0x80, 0xCA, 0x9F, 0x7F, 0x00, 0xFD] &&
    fSel0 == ByteArray.mk #[0x12, 0x00, 0x05, 0x00, 0xA4, 0x04, 0x00, 0x00, 0xB7] &&
    fSel1 == ByteArray.mk #[0x12, 0x40, 0x05, 0x00, 0xA4, 0x04, 0x00, 0x00, 0xF7]
  let ok :=
    !hw1 && s1.size == 32 && s2.size == 32 && s1 != s2 &&
    pQemu == "UNSUP(qemu)" &&
    isAllowedReadOnlyGsaCmd gsaCmdGetChipId &&
    !isAllowedReadOnlyGsaCmd 60 &&
    crcGetChallengeLe6 == 0x9A0F &&
    lrcGetChallenge 0x12 == 0x95 &&
    apduOk
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU SecElem    : "
    Console.println scratchBase (if ok then "PASS (GSA allowlist + ST54L T=1' CPLC/SELECT/CRC/LRC + B3-seed)" else "FAIL")
  return ok

end SecElem

end SiloEl2
