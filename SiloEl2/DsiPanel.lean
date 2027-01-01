import SiloEl2.Hal
import SiloEl2.Console

/-! Pure Lean 4 Exynos DSIM0 (`0x19440000` / `zumapro` `cal_9865`) MIPI-DSI Panel Driver.

- Strictly SError-safe MMIO via `Hal.probeRd32` / `Hal.probeWr32`.
- Read-only probe checks `0x19440000` (live-verified `zumapro` `19440000.drmdsim.0`) first
  with fallback to `0x19400000`, plus `DECON0` (`0x19470000`).
- Guarded MIPI-DSI DCS packet TX with bounded `cntpct` timeout (80ms, pumping USB keepalive
  every 4ms) and safe abort:
  * DCS `0x51` (`WRDISBV`) 12-bit big-endian long write (`0x39`) for brightness dimming
  * DCS `0x28` (`DISPOFF`) + 20ms + `0x10` (`SLPIN`) short writes (`0x05`) for panel sleep
  * DCS `0x11` (`SLPOUT`) + 120ms + `0x51` (restore) + `0x29` (`DISPON`) for clean wake
- Runtime `setEnabled` toggle lets live benchmarks compare pure-black vs DSI-sleep.
- Zero `ByteArray.extract` or `ByteArray ++` (bare-metal runtime safe).
-/

namespace SiloEl2

namespace DsiPanel

/-! ## 1. Hardware Register Map (`cal_9845` / `cal_9865` `regs-dsim.h`) -/

def dsim0Base    : UInt64 := 0x19440000
def dsim0AltBase : UInt64 := 0x19400000
def decon0Base   : UInt64 := 0x19470000

def regVersion    : UInt64 := 0x0000  -- DSIM_VERSION
def regSwrst      : UInt64 := 0x0004  -- DSIM_SWRST
def regLinkStatus0 : UInt64 := 0x0008 -- DSIM_LINK_STATUS0
def regLinkStatus1 : UInt64 := 0x000C -- DSIM_LINK_STATUS1
def regProbe14    : UInt64 := 0x0014  -- read-only probe (ESCMODE / config)
def regProbe18    : UInt64 := 0x0018  -- read-only probe
def regDphyStatus : UInt64 := 0x001C  -- DSIM_DPHY_STATUS (`cal_9865/regs-dsim.h`)
def regClkCtrl    : UInt64 := 0x0020  -- DSIM_CLK_CTRL
def regEscMode    : UInt64 := 0x002C  -- DSIM_ESCMODE
def regConfig     : UInt64 := 0x004C  -- DSIM_CONFIG
def regIntSrc     : UInt64 := 0x0050  -- DSIM_INTSRC (W1C)
def regIntMsk     : UInt64 := 0x0054  -- DSIM_INTMSK
def regPktHdr     : UInt64 := 0x0058  -- DSIM_PKTHDR
def regPayload    : UInt64 := 0x005C  -- DSIM_PAYLOAD
def regFifoCtrl   : UInt64 := 0x0068  -- DSIM_FIFOCTRL
def regFifoStatus : UInt64 := 0x011C  -- DSIM_FIFO_STATUS

def deconRegCtl   : UInt64 := 0x0000
def deconRegTrig  : UInt64 := 0x0030
def deconRegShd   : UInt64 := 0x0050

-- DSIM_CLK_CTRL / DSIM_ESCMODE / DSIM_DPHY_STATUS bits (`cal_9865/regs-dsim.h`)
def dsimClkCtrlClockSel     : UInt32 := 0x04000000 -- 1 << 26
def dsimClkCtrlTxReqHsClk   : UInt32 := 0x00100000 -- 1 << 20
def dsimEscUlpsData         : UInt32 := 0x00000008 -- 1 << 3
def dsimEscUlpsDataExit     : UInt32 := 0x00000004 -- 1 << 2
def dsimEscUlpsClk          : UInt32 := 0x00000002 -- 1 << 1
def dsimEscUlpsClkExit      : UInt32 := 0x00000001 -- 1 << 0
def dsimDphyUlpsClk         : UInt32 := 0x00000200 -- 1 << 9
def dsimDphyStopStateClk    : UInt32 := 0x00000100 -- 1 << 8
def dsimDphyUlpsDataMask    : UInt32 := 0x000000F0 -- [7:4]
def dsimSwrstReset          : UInt32 := 0x00000001 -- 1 << 0

-- DECON0 GLOBAL_CON bits (`cal_9865/regs-decon.h`)
def deconGlobalRunStatus    : UInt32 := 0x00000010 -- 1 << 4
def deconTrigSwEn           : UInt32 := 0x00000100 -- 1 << 8

-- Verified Tensor G4 (`zuma`) DPU power domains & CMU controller option regs (`flexpmu_cal_local_zuma.h`)
def pmuPdDpubCfg    : UInt64 := 0x15461D00
def pmuPdDpubStatus : UInt64 := 0x15461D04
def pmuPdDpuf0Cfg   : UInt64 := 0x15461D80
def pmuPdDpuf0Status : UInt64 := 0x15461D84
def pmuPdDpuf1Cfg   : UInt64 := 0x15461E00
def pmuPdDpuf1Status : UInt64 := 0x15461E04
def cmuDpubOptAddr  : UInt64 := 0x19400800 -- bit 24 cleared on PD off
def cmuDpuf0OptAddr : UInt64 := 0x19800800 -- bit 24 cleared on PD off
def cmuDpuf1OptAddr : UInt64 := 0x19C00800 -- bit 24 cleared on PD off
def cmuOptBit24     : UInt32 := 0x01000000
def smcCmdPrivReg   : UInt64 := 0x82000504

-- `SYSREG_DPUB` (`0x19420000`, `flexpmu_cal_local_zuma.h:222`) + `DISP_DPU_MIPI_PHY_CON (0x0008)`
def sysregDpubMipiPhyCon : UInt64 := 0x19420008
def mipiPhyResetnM0Mask  : UInt32 := 0x00000001
-- PMU MIPI DPHY ISO offset (optional, configurable via `setMipiDphyIsoOffset`, 0 = skip unverified write)
def pmuMipiDphyIsoDefault : UInt64 := 0

/-- Optional ACPM MFD panel power rail descriptor (`VDDR`/`VDDD`/`VDDI`/`VCI`).
    Only toggled when explicitly populated with verified PMIC register addresses. -/
structure PanelRailDesc where
  speedyCh : UInt64
  pmicType : UInt64
  reg      : UInt64
  onVal    : UInt64
  offVal   : UInt64
  mask     : UInt64
  deriving BEq, Inhabited

def probeFailVal  : UInt32 := 0xDEADFA17

-- DSIM_INTSRC bits (`cal_9845`/`cal_9865`)
def intSrcPhFifoEmpty  : UInt32 := 0x10000000  -- 1 << 28
def intSrcPlFifoEmpty  : UInt32 := 0x20000000  -- 1 << 29
def intSrcFifoEmptyAll : UInt32 := 0x30000000

-- MIPI-DSI Data Types & DCS Commands
def diDcsShortWrite0 : UInt8 := 0x05
def diDcsShortWrite1 : UInt8 := 0x15
def diDcsLongWrite   : UInt8 := 0x39

def dcsSlpIn   : UInt8 := 0x10
def dcsSlpOut  : UInt8 := 0x11
def dcsDispOff : UInt8 := 0x28
def dcsDispOn  : UInt8 := 0x29
def dcsWrDisbv : UInt8 := 0x51
def dcsWrCtrld : UInt8 := 0x53

def defaultMaxDbv : UInt32 := 0x0FFF -- 12-bit OLED DBV (0..4095)

/-! ## 2. Pure Packet Encoding, Scaling & Version Validation -/

/-- Packs a `DSIM_PKTHDR` word (`cal_9845`/`cal_9865` bit layout:
    `[25:24]=BTA_TYPE, [23:16]=DATA1, [15:8]=DATA0, [7:0]=DI`). -/
@[inline] def packPktHdr (dataId d0 d1 : UInt8) (bta : UInt8 := 0) : UInt32 :=
  ((bta.toUInt32 &&& 0x03) <<< 24) |||
  (d1.toUInt32 <<< 16) |||
  (d0.toUInt32 <<< 8) |||
  dataId.toUInt32

/-- Packs a 3-byte little-endian word for `DSIM_PAYLOAD`. -/
@[inline] def packPayload3 (b0 b1 b2 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16)

@[inline] def encodeDcsShort0 (cmd : UInt8) : UInt32 :=
  packPktHdr diDcsShortWrite0 cmd 0 0

@[inline] def encodeDcsShort1 (cmd param : UInt8) : UInt32 :=
  packPktHdr diDcsShortWrite1 cmd param 0

/-- Scales percentage (`0..100`, clamped) to a raw panel DBV value (`0..maxDbv`). -/
def scalePctToDbv (pct : UInt8) (maxDbv : UInt32 := defaultMaxDbv) : UInt16 :=
  let clamped : UInt32 := if pct > 100 then 100 else pct.toUInt32
  if clamped == 0 || maxDbv == 0 then 0
  else if clamped == 100 then maxDbv.toUInt16
  else ((clamped * maxDbv) / 100).toUInt16

/-- Encodes DCS `0x51` (`WRDISBV`) as a 3-byte MIPI-DSI long write (`0x39`),
    returning `(pktHdr, payload)` with big-endian 2-byte brightness `[0x51, hi, lo]`. -/
def encodeWrDisbvLongPkt (pct : UInt8) (maxDbv : UInt32 := defaultMaxDbv) : UInt32 × UInt32 :=
  let dbv := scalePctToDbv pct maxDbv
  let hi : UInt8 := ((dbv >>> 8) &&& 0xFF).toUInt8
  let lo : UInt8 := (dbv &&& 0xFF).toUInt8
  let hdr := packPktHdr diDcsLongWrite 0x03 0x00 0
  let pl := packPayload3 dcsWrDisbv hi lo
  (hdr, pl)

/-- Accepts plausible Samsung Exynos DSIM IP version registers (e.g. `0x02050000`). -/
def isValidDsimVersion (v : UInt32) : Bool :=
  if v == 0 || v == 0xFFFFFFFF || v == probeFailVal then false
  else
    let major := v >>> 24
    major >= 0x01 && major <= 0x0F

/-! ## 3. Driver State & Formatting Helpers -/

structure DsiState where
  probed        : Bool   := false
  ready         : Bool   := false
  enabled       : Bool   := true
  sleeping      : Bool   := false
  deepTeardown  : Bool   := false -- Stage 2 toggle ('Eo'/'EO'): wake-safe ULPS + DECON0 stop
  dpuPdOffEnabled : Bool := false -- Destructive PD/SWRST/PHY-reset off (needs full cold re-init)
  dpuPoweredOff : Bool   := false
  dsimUlps      : Bool   := false
  deconStopped  : Bool   := false
  railsOff      : Bool   := false
  savedDeconCtl : UInt32 := 0
  savedCmuDpub  : UInt32 := 0
  savedCmuDpuf0 : UInt32 := 0
  savedCmuDpuf1 : UInt32 := 0
  base          : UInt64 := 0
  version       : UInt32 := 0
  maxDbv        : UInt32 := defaultMaxDbv
  brightnessPct : UInt8  := 100
  savedPct      : UInt8  := 100
  txCount       : UInt32 := 0
  failCount     : UInt32 := 0
  lastErr       : String := "none"
  lastHdr       : UInt32 := 0
  lastPayload   : UInt32 := 0
  deriving Inhabited

initialize dsiStateRef        : IO.Ref DsiState              ← IO.mkRef {}
initialize mipiDphyIsoRef     : IO.Ref UInt64                ← IO.mkRef pmuMipiDphyIsoDefault
initialize panelRailsRef      : IO.Ref (Array PanelRailDesc) ← IO.mkRef #[]
initialize panelRailWriteHook : IO.Ref (Option (PanelRailDesc → Bool → BaseIO Unit)) ← IO.mkRef none

/-- Enables/disables Stage 2 wake-safe display standby (DSIM0 ULPS + DECON0 stop). -/
def setDeepTeardownEnabled (en : Bool) : BaseIO Unit := do
  dsiStateRef.modify fun st => { st with deepTeardown := en }

/-- Enables/disables destructive DPU power-domain power-off (`PD_DPUF1`/`DPUF0`/`DPUB`,
    DSIM0 SWRST, D-PHY reset). Defaults to `false` because ABL-initialized PLL/PHY/DECON0
    state is not cold-reinitialized on wake. -/
def setDpuPdOffEnabled (en : Bool) : BaseIO Unit := do
  dsiStateRef.modify fun st => { st with dpuPdOffEnabled := en }

def isDeepTeardownEnabled : BaseIO Bool :=
  return (← dsiStateRef.get).deepTeardown

def isDpuPoweredOff : BaseIO Bool :=
  return (← dsiStateRef.get).dpuPoweredOff

def setMipiDphyIsoOffset (pmuAddr : UInt64) : BaseIO Unit :=
  mipiDphyIsoRef.set pmuAddr

def setPanelRailsConfig (rails : Array PanelRailDesc) (writeHook : Option (PanelRailDesc → Bool → BaseIO Unit)) : BaseIO Unit := do
  panelRailsRef.set rails
  panelRailWriteHook.set writeHook

private def hex32Str (v : UInt32) : String := Id.run do
  let digits := "0123456789abcdef".toUTF8
  let mut chars : List Char := []
  for i in [:8] do
    let nib := ((v >>> ((7 - i).toUInt32 * 4)) &&& 0xF).toNat
    chars := Char.ofNat (digits.get! nib).toNat :: chars
  return "0x" ++ String.ofList chars.reverse

private def hex64ShortStr (v : UInt64) : String :=
  hex32Str v.toUInt32

private def boolTag (b : Bool) : String :=
  if b then "1" else "0"

/-- Enables or disables hardware MIPI-DSI brightness dimming and panel sleep commands.
    When disabled, `Oled.sleepScreen` still paints pure black as a rock-solid fallback. -/
def setEnabled (en : Bool) : BaseIO Unit := do
  let st ← dsiStateRef.get
  dsiStateRef.set { st with enabled := en }

/-- Returns whether hardware DSI panel control is currently enabled. -/
def isEnabled : BaseIO Bool :=
  return (← dsiStateRef.get).enabled

/-- Returns whether the panel is currently tracked as sleeping. -/
def isSleeping : BaseIO Bool :=
  return (← dsiStateRef.get).sleeping

/-- Returns current tracked panel brightness percentage (`0..100`). -/
def getBrightnessPct : BaseIO UInt8 :=
  return (← dsiStateRef.get).brightnessPct

/-- Returns whether the panel is awake and dimmed below 100%. -/
def isDimmed : BaseIO Bool := do
  let st ← dsiStateRef.get
  return !st.sleeping && st.brightnessPct < 100

/-! ## 4. SError-Safe Probing & Guarded Packet TX -/

private def recordErr (err : String) : BaseIO Unit := do
  let st ← dsiStateRef.get
  dsiStateRef.set { st with failCount := st.failCount + 1, lastErr := err }

private def ensureProbed (isQemuVirt : Bool) : BaseIO DsiState := do
  let st ← dsiStateRef.get
  if isQemuVirt || st.probed then
    return st
  let v0 ← Hal.probeRd32 (dsim0Base + regVersion)
  if isValidDsimVersion v0 then
    let st' := { st with probed := true, ready := true, base := dsim0Base, version := v0, lastErr := "none" }
    dsiStateRef.set st'
    return st'
  let v1 ← Hal.probeRd32 (dsim0AltBase + regVersion)
  if isValidDsimVersion v1 then
    let st' := { st with probed := true, ready := true, base := dsim0AltBase, version := v1, lastErr := "none" }
    dsiStateRef.set st'
    return st'
  let st' := { st with probed := true, ready := false, base := 0, version := 0, lastErr := "no_dsim" }
  dsiStateRef.set st'
  return st'

private def pmuSetPd (cfgAddr statusAddr : UInt64) (on : Bool) : BaseIO Bool := do
  let want : UInt64 := if on then 1 else 0
  let cur ← Hal.probeRd32 cfgAddr
  if cur == probeFailVal then return false
  let _ ← Hal.smc4Allowlisted false smcCmdPrivReg cfgAddr 1 want
  for _ in [:5000] do
    let st ← Hal.probeRd32 statusAddr
    if st == probeFailVal then return false
    if (st.toUInt64 &&& 1) == want then return true
  return false

private def setPanelRails (on : Bool) : BaseIO Bool := do
  let rails ← panelRailsRef.get
  if rails.isEmpty then return false
  match ← panelRailWriteHook.get with
  | none => return false
  | some fn =>
    for r in rails do
      fn r on
    return true

/-- Stage 2 wake-safe DPU standby (called AFTER DCS `0x28`/`0x10` in `enterSleep`).
    By default (`dpuPdOffEnabled = false`), preserves ABL-initialized DSIM0 PLL/PHY/DECON0/DPP0
    state by only stopping `DSIM0` HS clock, entering ULPS, and stopping `DECON0`.
    Destructive `dsimSwrstReset`, MIPI D-PHY reset, PMU ISO, CMU bit 24 clear,
    `PD_DPUF1`/`PD_DPUF0`/`PD_DPUB` power-off, and rail disable are strictly gated behind
    `dpuPdOffEnabled = true`. -/
def teardownDpuForSleep (isQemuVirt : Bool) : BaseIO Bool := do
  let st ← dsiStateRef.get
  if !st.deepTeardown || st.dpuPoweredOff || (st.dsimUlps && st.deconStopped) then return false
  let doPdOff := st.dpuPdOffEnabled
  if isQemuVirt then
    let rOff ← if doPdOff then setPanelRails false else pure false
    dsiStateRef.modify fun s =>
      { s with dsimUlps := true, deconStopped := true, dpuPoweredOff := doPdOff, railsOff := rOff }
    return true
  if !st.ready || st.base == 0 then return false
  -- 1. Stop DSIM0 HS clock & enter ULPS (`cal_9865/dsim_reg.c:2249`)
  let _ ← Hal.probeWr32 (st.base + regIntSrc) 0xFFFFFFFF
  let _ ← Hal.probeWr32 (st.base + regIntMsk) 0xFFFFFFFF
  let clk0 ← Hal.probeRd32 (st.base + regClkCtrl)
  if clk0 != probeFailVal then
    let _ ← Hal.probeWr32 (st.base + regClkCtrl) (clk0 &&& (~~~dsimClkCtrlTxReqHsClk))
    for _ in [:2000] do
      let ds ← Hal.probeRd32 (st.base + regDphyStatus)
      if ds == probeFailVal || (ds &&& dsimDphyStopStateClk) != 0 then break
  let esc0 ← Hal.probeRd32 (st.base + regEscMode)
  if esc0 != probeFailVal then
    let _ ← Hal.probeWr32 (st.base + regEscMode) (esc0 ||| dsimEscUlpsClk ||| dsimEscUlpsData)
    for _ in [:2000] do
      let ds ← Hal.probeRd32 (st.base + regDphyStatus)
      if ds == probeFailVal then break
      if (ds &&& dsimDphyUlpsClk) != 0 && (ds &&& dsimDphyUlpsDataMask) != 0 then break
  -- 2. Stop DECON0 (`cal_9865/decon_reg.c`) while preserving register/PLL/PHY config
  let savedDc ← Hal.probeRd32 (decon0Base + deconRegCtl)
  if savedDc != probeFailVal then
    let _ ← Hal.probeWr32 (decon0Base + deconRegTrig) 0
    let _ ← Hal.probeWr32 (decon0Base + deconRegCtl) (savedDc &&& (~~~(0x00000001 : UInt32)))
    for _ in [:4000] do
      let c ← Hal.probeRd32 (decon0Base + deconRegCtl)
      if c == probeFailVal || (c &&& deconGlobalRunStatus) == 0 then break
  if !doPdOff then
    dsiStateRef.modify fun s => {
      s with
      dsimUlps := true
      deconStopped := savedDc != probeFailVal
      dpuPoweredOff := false
      railsOff := false
      savedDeconCtl := if savedDc != probeFailVal then savedDc else 0
    }
    return true
  -- Destructive opt-in path only (`dpuPdOffEnabled = true`)
  let clk1 ← Hal.probeRd32 (st.base + regClkCtrl)
  if clk1 != probeFailVal then
    let _ ← Hal.probeWr32 (st.base + regClkCtrl) (clk1 &&& (~~~dsimClkCtrlClockSel))
  let _ ← Hal.probeWr32 (st.base + regSwrst) dsimSwrstReset
  let phyCon ← Hal.probeRd32 sysregDpubMipiPhyCon
  if phyCon != probeFailVal then
    let _ ← Hal.probeWr32 sysregDpubMipiPhyCon (phyCon &&& (~~~mipiPhyResetnM0Mask))
  let isoAddr ← mipiDphyIsoRef.get
  if isoAddr >= 0x15460000 && isoAddr < 0x15470000 then
    let _ ← Hal.smc4Allowlisted false smcCmdPrivReg isoAddr 1 0
  let cmuF1 ← Hal.probeRd32 cmuDpuf1OptAddr
  if cmuF1 != probeFailVal then
    let _ ← Hal.probeWr32 cmuDpuf1OptAddr (cmuF1 &&& (~~~cmuOptBit24))
  let cmuF0 ← Hal.probeRd32 cmuDpuf0OptAddr
  if cmuF0 != probeFailVal then
    let _ ← Hal.probeWr32 cmuDpuf0OptAddr (cmuF0 &&& (~~~cmuOptBit24))
  let cmuB ← Hal.probeRd32 cmuDpubOptAddr
  if cmuB != probeFailVal then
    let _ ← Hal.probeWr32 cmuDpubOptAddr (cmuB &&& (~~~cmuOptBit24))
  let okF1 ← pmuSetPd pmuPdDpuf1Cfg pmuPdDpuf1Status false
  let okF0 ← pmuSetPd pmuPdDpuf0Cfg pmuPdDpuf0Status false
  let okB  ← pmuSetPd pmuPdDpubCfg  pmuPdDpubStatus  false
  let rOff ← setPanelRails false
  dsiStateRef.modify fun s => {
    s with
    dsimUlps := true
    deconStopped := savedDc != probeFailVal
    dpuPoweredOff := okF1 && okF0 && okB
    railsOff := rOff
    savedDeconCtl := if savedDc != probeFailVal then savedDc else 0
    savedCmuDpub := if cmuB != probeFailVal then cmuB else 0
    savedCmuDpuf0 := if cmuF0 != probeFailVal then cmuF0 else 0
    savedCmuDpuf1 := if cmuF1 != probeFailVal then cmuF1 else 0
  }
  return okF1 && okF0 && okB

/-- Stage 2 clean wake re-init (called BEFORE DCS `0x11` in `exitSleep`). -/
def restoreDpuOnWake (isQemuVirt : Bool) : BaseIO Bool := do
  let st ← dsiStateRef.get
  if !st.dpuPoweredOff && !st.dsimUlps && !st.deconStopped then return false
  if isQemuVirt then
    if st.railsOff then
      let _ ← setPanelRails true
    dsiStateRef.modify fun s =>
      { s with dsimUlps := false, deconStopped := false, dpuPoweredOff := false, railsOff := false }
    return true
  -- 1. Re-enable panel rails if turned off
  if st.railsOff then
    let _ ← setPanelRails true
    Hal.delayMs 5
  -- 2. Power on PD_DPUB -> PD_DPUF0 -> PD_DPUF1 and verify every PD reports ON before MMIO!
  if st.dpuPoweredOff then
    let okB  ← pmuSetPd pmuPdDpubCfg  pmuPdDpubStatus  true
    let okF0 ← if okB then pmuSetPd pmuPdDpuf0Cfg pmuPdDpuf0Status true else pure false
    let okF1 ← if okF0 then pmuSetPd pmuPdDpuf1Cfg pmuPdDpuf1Status true else pure false
    if !(okB && okF0 && okF1) then
      recordErr "dpu_pd_on"
      return false
    if st.savedCmuDpub != 0 then let _ ← Hal.probeWr32 cmuDpubOptAddr st.savedCmuDpub
    if st.savedCmuDpuf0 != 0 then let _ ← Hal.probeWr32 cmuDpuf0OptAddr st.savedCmuDpuf0
    if st.savedCmuDpuf1 != 0 then let _ ← Hal.probeWr32 cmuDpuf1OptAddr st.savedCmuDpuf1
    -- Release PMU ISO & MIPI D-PHY reset only after PD_DPUB is verified ON
    let isoAddr ← mipiDphyIsoRef.get
    if isoAddr >= 0x15460000 && isoAddr < 0x15470000 then
      let _ ← Hal.smc4Allowlisted false smcCmdPrivReg isoAddr 1 1
    let phyCon ← Hal.probeRd32 sysregDpubMipiPhyCon
    if phyCon != probeFailVal then
      let _ ← Hal.probeWr32 sysregDpubMipiPhyCon (phyCon ||| mipiPhyResetnM0Mask)
  -- 3. Exit DSIM0 ULPS & restore HS clock
  if st.base != 0 then
    let esc0 ← Hal.probeRd32 (st.base + regEscMode)
    if esc0 != probeFailVal then
      let _ ← Hal.probeWr32 (st.base + regEscMode) (esc0 ||| dsimEscUlpsClkExit ||| dsimEscUlpsDataExit)
      for _ in [:2000] do
        let ds ← Hal.probeRd32 (st.base + regDphyStatus)
        if ds == probeFailVal then break
        if (ds &&& (dsimDphyUlpsClk ||| dsimDphyUlpsDataMask)) == 0 then break
      Hal.delayMs 1 -- MIPI D-PHY Twakeup
      let esc1 ← Hal.probeRd32 (st.base + regEscMode)
      if esc1 != probeFailVal then
        let clr := dsimEscUlpsClk ||| dsimEscUlpsClkExit ||| dsimEscUlpsData ||| dsimEscUlpsDataExit
        let _ ← Hal.probeWr32 (st.base + regEscMode) (esc1 &&& (~~~clr))
    let clk0 ← Hal.probeRd32 (st.base + regClkCtrl)
    if clk0 != probeFailVal then
      let _ ← Hal.probeWr32 (st.base + regClkCtrl) (clk0 ||| dsimClkCtrlClockSel ||| dsimClkCtrlTxReqHsClk)
  -- 4. Restore DECON0 global control
  if st.deconStopped && st.savedDeconCtl != 0 then
    let _ ← Hal.probeWr32 (decon0Base + deconRegCtl) st.savedDeconCtl
    let _ ← Hal.probeWr32 (decon0Base + deconRegShd) 0x80003FFF
  dsiStateRef.modify fun s =>
    { s with dsimUlps := false, deconStopped := false, dpuPoweredOff := false, railsOff := false }
  return true

private partial def pollIntSrcMask
    (addr : UInt64) (wantMask : UInt32) (t0 limit sliceTicks : UInt64) (fuel : UInt32) : BaseIO UInt8 := do
  let v ← Hal.probeRd32 addr
  if v == probeFailVal then return 2
  if (v &&& wantMask) == wantMask then return 1
  if fuel == 0 then return 0
  let now ← Hal.cntpct
  if now - t0 >= limit then return 0
  if (fuel &&& 0x3FF) == 0 && sliceTicks > 0 then
    Hal.pumpUsbKeepAliveIfDue sliceTicks
  pollIntSrcMask addr wantMask t0 limit sliceTicks (fuel - 1)

private partial def waitFifoSpace
    (base : UInt64) (t0 limit sliceTicks : UInt64) (fuel : UInt32) : BaseIO UInt8 := do
  let fifo ← Hal.probeRd32 (base + regFifoStatus)
  if fifo == probeFailVal then return 2
  let phRem := (fifo >>> 16) &&& 0x3F
  let plRem := fifo &&& 0xFFFF
  if phRem >= 4 && plRem >= 16 then return 1
  if fuel == 0 then return 0
  let now ← Hal.cntpct
  if now - t0 >= limit then return 0
  if (fuel &&& 0x3FF) == 0 && sliceTicks > 0 then
    Hal.pumpUsbKeepAliveIfDue sliceTicks
  waitFifoSpace base t0 limit sliceTicks (fuel - 1)

private def txPacketGuarded (base : UInt64) (hdr : UInt32) (payload? : Option UInt32) (wantMask : UInt32) : BaseIO Bool := do
  let ver ← Hal.probeRd32 (base + regVersion)
  if !isValidDsimVersion ver then
    recordErr "bad_ver"
    return false
  let frq ← Hal.cntfrq
  let sliceTicks : UInt64 := if frq > 0 then (frq * 4) / 1000 else 100000
  let fifoLimit : UInt64 := if frq > 0 then (frq * 40) / 1000 else 1000000 -- 40 ms pre-TX FIFO space guard
  let spRc ← waitFifoSpace base (← Hal.cntpct) fifoLimit sliceTicks 4000000
  if spRc == 2 then
    recordErr "fifo_se"
    return false
  if spRc == 0 then
    recordErr "fifo_full"
    return false
  let int0 ← Hal.probeRd32 (base + regIntSrc)
  if int0 == probeFailVal then
    recordErr "intsrc_se"
    return false
  -- Clear stale PH/PL FIFO-empty W1C status bits before queueing the packet
  if (← Hal.probeWr32 (base + regIntSrc) intSrcFifoEmptyAll) != 0 then
    recordErr "w1c_se"
    return false
  match payload? with
  | some pl =>
    if (← Hal.probeWr32 (base + regPayload) pl) != 0 then
      recordErr "pl_se"
      return false
    Hal.dmb
  | none => pure ()
  if (← Hal.probeWr32 (base + regPktHdr) hdr) != 0 then
    recordErr "ph_se"
    return false
  Hal.dmb
  let t0 ← Hal.cntpct
  -- 80 ms timeout covers in-flight DECON0 TE-synced 1344x2992 RAMWR frame (~16-33ms) cleanly
  let limit : UInt64 := if frq > 0 then (frq * 80) / 1000 else 2000000
  let rc ← pollIntSrcMask (base + regIntSrc) wantMask t0 limit sliceTicks 8000000
  if rc == 2 then
    recordErr "poll_se"
    return false
  if rc == 0 then
    recordErr "tx_to"
    return false
  let _ ← Hal.probeWr32 (base + regIntSrc) wantMask
  let st ← dsiStateRef.get
  dsiStateRef.set {
    st with
    txCount := st.txCount + 1
    lastErr := "none"
    lastHdr := hdr
    lastPayload := payload?.getD 0
  }
  return true

private def sendShortCmd (base : UInt64) (hdr : UInt32) : BaseIO Bool :=
  txPacketGuarded base hdr none intSrcPhFifoEmpty

private def sendLong3Cmd (base : UInt64) (hdr pl : UInt32) : BaseIO Bool :=
  txPacketGuarded base hdr (some pl) intSrcFifoEmptyAll

/-! ## 5. Public Panel Control API -/

/-- Read-only SError-safe probe of Exynos DSIM0 (`0x19440000`, fallback `0x19400000`) and
    DECON0 (`0x19470000`) registers. Safe to invoke on any hardware state. -/
def probeSummary : BaseIO String := do
  let a0 := dsim0Base
  let d0Ver  ← Hal.probeRd32 (a0 + regVersion)
  let d0Rst  ← Hal.probeRd32 (a0 + regSwrst)
  let d0Ls0  ← Hal.probeRd32 (a0 + regLinkStatus0)
  let d0Ls1  ← Hal.probeRd32 (a0 + regLinkStatus1)
  let d0R14  ← Hal.probeRd32 (a0 + regProbe14)
  let d0R18  ← Hal.probeRd32 (a0 + regProbe18)
  let d0Int  ← Hal.probeRd32 (a0 + regIntSrc)
  let d0Msk  ← Hal.probeRd32 (a0 + regIntMsk)
  let d0Ph   ← Hal.probeRd32 (a0 + regPktHdr)
  let d0Fc   ← Hal.probeRd32 (a0 + regFifoCtrl)
  let d0Fifo ← Hal.probeRd32 (a0 + regFifoStatus)

  let altSeg ←
    if isValidDsimVersion d0Ver then
      pure ""
    else do
      let a1 := dsim0AltBase
      let d1Ver  ← Hal.probeRd32 (a1 + regVersion)
      let d1Ls0  ← Hal.probeRd32 (a1 + regLinkStatus0)
      let d1Int  ← Hal.probeRd32 (a1 + regIntSrc)
      let d1Ph   ← Hal.probeRd32 (a1 + regPktHdr)
      let d1Fifo ← Hal.probeRd32 (a1 + regFifoStatus)
      pure (" | dsimAlt@" ++ hex64ShortStr a1 ++
        " ver=" ++ hex32Str d1Ver ++
        " ls0=" ++ hex32Str d1Ls0 ++
        " int=" ++ hex32Str d1Int ++
        " ph=" ++ hex32Str d1Ph ++
        " fifo=" ++ hex32Str d1Fifo)

  let dcCtl  ← Hal.probeRd32 (decon0Base + deconRegCtl)
  let dcTrig ← Hal.probeRd32 (decon0Base + deconRegTrig)
  let dcShd  ← Hal.probeRd32 (decon0Base + deconRegShd)

  let st ← ensureProbed false
  return "dsim0@" ++ hex64ShortStr a0 ++
    " ver=" ++ hex32Str d0Ver ++
    " rst=" ++ hex32Str d0Rst ++
    " ls0=" ++ hex32Str d0Ls0 ++
    " ls1=" ++ hex32Str d0Ls1 ++
    " r14=" ++ hex32Str d0R14 ++
    " r18=" ++ hex32Str d0R18 ++
    " int=" ++ hex32Str d0Int ++
    " msk=" ++ hex32Str d0Msk ++
    " ph=" ++ hex32Str d0Ph ++
    " fc=" ++ hex32Str d0Fc ++
    " fifo=" ++ hex32Str d0Fifo ++
    altSeg ++
    " | decon0@" ++ hex64ShortStr decon0Base ++
    " ctl=" ++ hex32Str dcCtl ++
    " trig=" ++ hex32Str dcTrig ++
    " shd=" ++ hex32Str dcShd ++
    " | sel=" ++ hex64ShortStr st.base ++
    " rdy=" ++ boolTag st.ready ++
    " en=" ++ boolTag st.enabled ++
    " slp=" ++ boolTag st.sleeping ++
    " br=" ++ Nat.repr st.brightnessPct.toNat ++
    " tx=" ++ Nat.repr st.txCount.toNat ++
    " fail=" ++ Nat.repr st.failCount.toNat ++
    " err=" ++ st.lastErr ++ "\n"

/-- Sets panel OLED brightness (`0..100%`) via MIPI-DSI DCS `0x51` (`WRDISBV`).
    Safe no-op returning `false` when disabled, sleeping, or DSIM0 is unavailable. -/
def setBrightness (isQemuVirt : Bool) (pct : UInt8) : BaseIO Bool := do
  let clamped : UInt8 := if pct > 100 then 100 else pct
  let st ← ensureProbed isQemuVirt
  if !st.enabled then return false
  let (hdr, pl) := encodeWrDisbvLongPkt clamped st.maxDbv
  if isQemuVirt then
    if st.sleeping then return false
    dsiStateRef.set {
      st with
      brightnessPct := clamped
      savedPct := if clamped > 0 then clamped else st.savedPct
      lastHdr := hdr
      lastPayload := pl
      txCount := st.txCount + 1
      lastErr := "none"
    }
    return true
  if !st.ready || st.base == 0 || st.sleeping then return false
  let ok ← sendLong3Cmd st.base hdr pl
  if ok then
    let st' ← dsiStateRef.get
    dsiStateRef.set {
      st' with
      brightnessPct := clamped
      savedPct := if clamped > 0 then clamped else st'.savedPct
    }
  return ok

/-- Enters MIPI-DSI panel sleep via DCS `0x28` (`DISPOFF`) + `0x10` (`SLPIN`).
    Command-mode lanes naturally park at LP11 Stop State after TX completes.
    Returns `false` cleanly on abort so pure-black fallback remains rock-solid. -/
def enterSleep (isQemuVirt : Bool) : BaseIO Bool := do
  let st ← ensureProbed isQemuVirt
  if !st.enabled || st.sleeping then return false
  let offHdr := encodeDcsShort0 dcsDispOff
  let slpHdr := encodeDcsShort0 dcsSlpIn
  if isQemuVirt then
    dsiStateRef.set {
      st with
      sleeping := true
      savedPct := if st.brightnessPct > 0 then st.brightnessPct else st.savedPct
      brightnessPct := 0
      lastHdr := slpHdr
      lastPayload := 0
      txCount := st.txCount + 2
      lastErr := "none"
    }
    return true
  if !st.ready || st.base == 0 then return false
  let okOff ← sendShortCmd st.base offHdr
  if !okOff then
    -- Safe abort: ensure DISPON is restored in case DISPOFF drained late
    Hal.delayMs 20
    let _ ← sendShortCmd st.base (encodeDcsShort0 dcsDispOn)
    return false
  -- Wait 1 frame (~20ms) so panel completes active scanout before DDIC booster sleep
  Hal.delayMs 20
  let okSlp ← sendShortCmd st.base slpHdr
  if !okSlp then
    -- Safe abort: try restoring DISPON so the panel is never left stuck off
    let _ ← sendShortCmd st.base (encodeDcsShort0 dcsDispOn)
    return false
  Hal.delayMs 10
  let st' ← dsiStateRef.get
  dsiStateRef.set {
    st' with
    sleeping := true
    savedPct := if st'.brightnessPct > 0 then st'.brightnessPct else st'.savedPct
    brightnessPct := 0
  }
  return true

/-- Exits MIPI-DSI panel sleep via DCS `0x11` (`SLPOUT`) + 120ms DDIC booster settle +
    brightness restore (`0x51` 100%) + `0x29` (`DISPON`). Clears `sleeping` even if DSI
    was disabled so wake never wedges. -/
def exitSleep (isQemuVirt : Bool) : BaseIO Bool := do
  let st ← ensureProbed isQemuVirt
  if !st.enabled then
    if st.sleeping then
      dsiStateRef.set { st with sleeping := false, brightnessPct := 100 }
    return false
  if !st.sleeping then return false
  let outHdr := encodeDcsShort0 dcsSlpOut
  let (brHdr, brPl) := encodeWrDisbvLongPkt 100 st.maxDbv
  let onHdr := encodeDcsShort0 dcsDispOn
  if isQemuVirt then
    dsiStateRef.set {
      st with
      sleeping := false
      brightnessPct := 100
      savedPct := 100
      lastHdr := onHdr
      lastPayload := 0
      txCount := st.txCount + 3
      lastErr := "none"
    }
    return true
  if !st.ready || st.base == 0 then
    dsiStateRef.set { st with sleeping := false, brightnessPct := 100 }
    return false
  let okOut ← sendShortCmd st.base outHdr
  if !okOut then
    -- Retry SLPOUT once after brief settle so wake never leaves panel asleep
    Hal.delayMs 20
    let okOut2 ← sendShortCmd st.base outHdr
    if !okOut2 then
      dsiStateRef.set { (← dsiStateRef.get) with sleeping := false }
      return false
  -- MIPI DCS spec minimum tSLPOUT (120ms) for AMOLED DDIC charge pumps & oscillator
  -- (Hal.delayMs pumps USB keepalive every 4ms so USB console stays alive)
  Hal.delayMs 120
  let _ ← sendLong3Cmd st.base brHdr brPl
  Hal.delayMs 2
  let okOn ← sendShortCmd st.base onHdr
  let st' ← dsiStateRef.get
  dsiStateRef.set {
    st' with
    sleeping := false
    brightnessPct := 100
    savedPct := 100
  }
  return okOn

/-- Ensures panel is visibly lit at 100% brightness when awake (handles dim-to-awake
    and recovers `DISPON` if a prior sleep attempt recorded an error). -/
def ensureDisplayOn (isQemuVirt : Bool) : BaseIO Bool := do
  let st ← ensureProbed isQemuVirt
  if !st.enabled then return false
  if st.sleeping then
    return ← exitSleep isQemuVirt
  if isQemuVirt then
    return ← setBrightness true 100
  if !st.ready || st.base == 0 then return false
  let okBr ← setBrightness false 100
  if st.lastErr != "none" then
    let _ ← sendShortCmd st.base (encodeDcsShort0 dcsDispOn)
  return okBr

/-- Concise privacy-safe runtime status string for USB telemetry (`'E'` / `'?'`). -/
def statusString : BaseIO String := do
  let st ← dsiStateRef.get
  return "dsi base=" ++ hex64ShortStr st.base ++
    " probed=" ++ boolTag st.probed ++
    " rdy=" ++ boolTag st.ready ++
    " en=" ++ boolTag st.enabled ++
    " slp=" ++ boolTag st.sleeping ++
    " br=" ++ Nat.repr st.brightnessPct.toNat ++ "%" ++
    " tx=" ++ Nat.repr st.txCount.toNat ++
    " fail=" ++ Nat.repr st.failCount.toNat ++
    " ver=" ++ hex32Str st.version ++
    " err=" ++ st.lastErr ++ "\n"

/-! ## 6. QEMU Self-Test -/

def selfTestDsiPanel (scratchBase : UInt64) : BaseIO Bool := do
  let saved ← dsiStateRef.get
  -- 1. Verify DCS short packet encoding (`cal_9845` PKTHDR layout)
  let offHdr := encodeDcsShort0 dcsDispOff
  let slpHdr := encodeDcsShort0 dcsSlpIn
  let outHdr := encodeDcsShort0 dcsSlpOut
  let onHdr  := encodeDcsShort0 dcsDispOn
  let ctlHdr := encodeDcsShort1 dcsWrCtrld 0x20
  let shortOk :=
    offHdr == 0x00002805 &&
    slpHdr == 0x00001005 &&
    outHdr == 0x00001105 &&
    onHdr  == 0x00002905 &&
    ctlHdr == 0x00205315

  -- 2. Verify brightness scaling & clamping (12-bit 0x0FFF and 8-bit 0xFF)
  let scaleOk :=
    scalePctToDbv 0 0x0FFF == 0 &&
    scalePctToDbv 15 0x0FFF == 614 &&
    scalePctToDbv 50 0x0FFF == 2047 &&
    scalePctToDbv 100 0x0FFF == 0x0FFF &&
    scalePctToDbv 200 0x0FFF == 0x0FFF &&
    scalePctToDbv 50 0x00FF == 127 &&
    scalePctToDbv 100 0x00FF == 0x00FF

  -- 3. Verify DCS 0x51 long packet encoding (`0x39`, WC=3, [0x51, hi, lo])
  let (h100, p100) := encodeWrDisbvLongPkt 100 0x0FFF
  let (h15, p15)   := encodeWrDisbvLongPkt 15 0x0FFF
  let longOk :=
    h100 == 0x00000339 && p100 == 0x00FF0F51 &&
    h15  == 0x00000339 && p15  == 0x00660251

  -- 4. Verify DSIM version sanity guard
  let verOk :=
    !isValidDsimVersion 0x00000000 &&
    !isValidDsimVersion 0xFFFFFFFF &&
    !isValidDsimVersion probeFailVal &&
    !isValidDsimVersion 0x00010000 &&
    !isValidDsimVersion 0xFF000000 &&
    isValidDsimVersion 0x02050000 &&
    isValidDsimVersion 0x03010000

  -- 5. Verify QEMU state-machine transitions & runtime toggle
  dsiStateRef.set {}
  let brDim ← setBrightness true 15
  let isDim1 ← isDimmed
  let s1 ← dsiStateRef.get
  let dimOk := brDim && isDim1 && s1.brightnessPct == 15 && !s1.sleeping && s1.lastPayload == 0x00660251

  let ensOk ← ensureDisplayOn true
  let isDimAfter ← isDimmed
  let undimOk := ensOk && !isDimAfter && (← getBrightnessPct) == 100

  let _ ← setBrightness true 15
  let slpOk1 ← enterSleep true
  let slpDup ← enterSleep true
  let brWhileSlp ← setBrightness true 50
  let s2 ← dsiStateRef.get
  let sleepOk := slpOk1 && !slpDup && !brWhileSlp && s2.sleeping && s2.brightnessPct == 0

  let wakeOk1 ← exitSleep true
  let wakeDup ← exitSleep true
  let s3 ← dsiStateRef.get
  let wakeOk := wakeOk1 && !wakeDup && !s3.sleeping && s3.brightnessPct == 100

  setEnabled false
  let disBr ← setBrightness true 15
  let disSlp ← enterSleep true
  let toggleOk := (!disBr) && (!disSlp) && !(← isEnabled)

  -- Verify disabling mid-sleep never wedges exitSleep
  setEnabled true
  let _ ← enterSleep true
  setEnabled false
  let _ ← exitSleep true
  let safeDisableOk := !(← isSleeping)

  -- 6. Verify Stage 2 wake-safe display standby (default: ULPS/DECON0 stop, no PD power-off)
  --    plus explicit opt-in destructive PD-off gate.
  dsiStateRef.set {}
  setDeepTeardownEnabled true
  let tdOk ← teardownDpuForSleep true
  let tdFlag ← isDpuPoweredOff
  let tdUlps := (← dsiStateRef.get).dsimUlps
  let rsOk ← restoreDpuOnWake true
  let rsUlps := (← dsiStateRef.get).dsimUlps
  setDpuPdOffEnabled true
  let tdPdOk ← teardownDpuForSleep true
  let tdPdFlag ← isDpuPoweredOff
  let rsPdOk ← restoreDpuOnWake true
  let rsPdFlag ← isDpuPoweredOff
  setDpuPdOffEnabled false
  setDeepTeardownEnabled false
  let tdDis ← teardownDpuForSleep true
  let stage2Ok := tdOk && !tdFlag && tdUlps && rsOk && !rsUlps &&
    tdPdOk && tdPdFlag && rsPdOk && !rsPdFlag && !tdDis &&
    cmuDpubOptAddr == 0x19400800 && cmuDpuf0OptAddr == 0x19800800 && cmuDpuf1OptAddr == 0x19C00800 &&
    pmuPdDpubCfg == 0x15461D00 && pmuPdDpuf0Cfg == 0x15461D80 && pmuPdDpuf1Cfg == 0x15461E00

  -- Restore clean state
  dsiStateRef.set { saved with enabled := true, sleeping := false, brightnessPct := 100 }

  let ok := shortOk && scaleOk && longOk && verOk && dimOk && undimOk && sleepOk && wakeOk && toggleOk && safeDisableOk && stage2Ok
  Console.puts scratchBase "QEMU DsiPanel   : "
  if ok then Console.println scratchBase "PASS (dcs/dbv12/ver-guard/fsm)"
  else Console.println scratchBase "FAIL"
  return ok

end DsiPanel

end SiloEl2
