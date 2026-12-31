import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloEl2.MtkPcie — Pure Lean 4 MediaTek MT7988A Gen3 PCIe Root Complex Driver

Targets all 4 MT7988A `mtk-pcie-gen3` controllers on Banana Pi BPI-R4:
- `pcie0` (`0x11300000`, outbound MEM `0x30000000..0x37FFFFFF`, 2-lane Gen3 -> BE14 `14c3:7990`)
- `pcie1` (`0x11310000`, outbound MEM `0x38000000..0x3FFFFFFF`, 2-lane Gen3 -> BE14 HIF2 `14c3:7991`)
- `pcie2` (`0x11280000`, outbound MEM `0x20000000..0x27FFFFFF`, 1-lane Gen3)
- `pcie3` (`0x11290000`, outbound MEM `0x28000000..0x2FFFFFFF`, 1-lane Gen3)

Uses strictly sealed `@* Hal.MtkPcieBus` capability handles and verified register offsets from
upstream Linux `drivers/pci/controller/pcie-mediatek-gen3.c`, `clk-mt7988-infracfg.c`, and
`pinctrl-mt7988.c`. -/

namespace SiloEl2

namespace MtkPcie

/-! ## 1. Verified MT7988A Clock, Pinmux & Gen3 PCIe Register Offsets -/

-- MT7988A `infracfg` (`0x10001000`, `clk-mt7988-infracfg.c`, set/clr gate ops: CLR enables clock)
def infracfgBasePa   : UInt64 := 0x10001000
def infra0CgClrOff   : UInt64 := 0x0014 -- bits 7..10: PCIE_PERI_26M_CK_P0..P3
def infra3CgClrOff   : UInt64 := 0x0064 -- bits 20..23: GFMUX_TL, 24..27: PIPE, 28..31: 133M_PCIE

-- MT7988A `pinctrl` (`0x1001F000`, `pinctrl-mt7988.c`: MODE at 0x300, stride 0x10, 4b/pin, SET=+4, CLR=+8)
def pinctrlBasePa    : UInt64 := 0x1001F000
def gpioModeBaseOff  : UInt64 := 0x0300

-- MediaTek Gen3 PCIe MAC registers (`pcie-mediatek-gen3.c`)
def regSetting       : UInt64 := 0x0080 -- BIT(0) = PCIE_RC_MODE
def regPciIds1       : UInt64 := 0x009C -- [31:8] = PCI class code (0x060400 = PCI-to-PCI bridge)
def regCfgNum        : UInt64 := 0x0140 -- [7:0] devfn, [15:8] bus, [19:16] byte_en, [20] force_be
def regRstCtrl       : UInt64 := 0x0148 -- MAC_RSTB|PHY_RSTB|BRG_RSTB|PE_RSTB
def regLtssmStatus   : UInt64 := 0x0150 -- [28:24] = LTSSM state (0x10 = L0)
def regLinkStatus    : UInt64 := 0x0154 -- BIT(8) = PCIE_PORT_LINKUP
def regIntEnable     : UInt64 := 0x0180 -- [27:24] = INTx enable
def regMiscCtrl      : UInt64 := 0x0348 -- BIT(1) = PCIE_DISABLE_DVFSRC_VLT_REQ
def regTransTabBase  : UInt64 := 0x0800 -- ATR outbound translation tables
def regCfgOffsetAddr : UInt64 := 0x1000 -- PCIe Type0/Type1 configuration space window

def rstMacB          : UInt32 := (1 : UInt32) <<< 0
def rstPhyB          : UInt32 := (1 : UInt32) <<< 1
def rstBrgB          : UInt32 := (1 : UInt32) <<< 2
def rstPeB           : UInt32 := (1 : UInt32) <<< 3
def linkUpBit        : UInt32 := (1 : UInt32) <<< 8
def intxEnableMask   : UInt32 := (0xF : UInt32) <<< 24
def miscDisDvfsrcBit : UInt32 := (1 : UInt32) <<< 1
def pciClassBridge   : UInt32 := 0x06040000 -- PCI_CLASS_BRIDGE_PCI_NORMAL << 8

def atrStride        : UInt64 := 0x20
def atrSrcMsbOff     : UInt64 := 0x04
def atrTrslAddrOff   : UInt64 := 0x08
def atrTrslMsbOff    : UInt64 := 0x0C
def atrTrslParamOff  : UInt64 := 0x10

-- MediaTek MT7996 / MT7992 PCIe Vendor & Device IDs
def mtkVendorId      : UInt16 := 0x14C3
def mt7996DevIdMain  : UInt16 := 0x7990
def mt7996DevIdHif2  : UInt16 := 0x7991
def mt7992DevIdMain  : UInt16 := 0x7992

structure PciEndpoint where
  portIdx    : UInt8
  vendorId   : UInt16
  deviceId   : UInt16
  bar0Pa     : UInt64
  bar0Sz     : UInt64
  linkUp     : Bool
  ltssmState : UInt8 := 0x10
  linkSpeed  : UInt8 := 0
  linkWidth  : UInt8 := 0
  deriving BEq, Repr, Inhabited

structure PortDiag where
  portIdx    : UInt8 := 0
  linkUp     : Bool := false
  ltssmState : UInt8 := 0
  vendorId   : UInt16 := 0
  deviceId   : UInt16 := 0
  vidDid     : UInt32 := 0
  bar0Pa     : UInt64 := 0
  linkSpeed  : UInt8 := 0
  linkWidth  : UInt8 := 0
  deriving BEq, Repr, Inhabited

initialize pcieDiagRef : IO.Ref (Array PortDiag) ← IO.mkRef #[
  { portIdx := 0 }, { portIdx := 1 }, { portIdx := 2 }, { portIdx := 3 }
]

def getPortDiags : BaseIO (Array PortDiag) := pcieDiagRef.get

private def recordPortDiag (d : PortDiag) : BaseIO Unit := do
  let idx := d.portIdx.toNat
  if idx < 4 then
    let arr ← pcieDiagRef.get
    pcieDiagRef.set (arr.set! idx d)

/-! ## 2. Pure Bit-Encoding Helpers -/

/-- `infracfg` INFRA0 clock-gate CLR mask for PCIe port `0..3` (`PCIE_PERI_26M_CK_P*`). -/
@[inline] def infra0ClkMask (portIdx : UInt8) : UInt32 :=
  match portIdx with
  | 0 => (1 : UInt32) <<< 7
  | 1 => (1 : UInt32) <<< 8
  | 2 => ((1 : UInt32) <<< 9) ||| ((1 : UInt32) <<< 10) -- P2 parent is P3
  | 3 => (1 : UInt32) <<< 10
  | _ => 0

/-- `infracfg` INFRA3 clock-gate CLR mask for PCIe port `0..3` (`GFMUX_TL | PIPE | 133M_PCIE`). -/
@[inline] def infra3ClkMask (portIdx : UInt8) : UInt32 :=
  if portIdx > 3 then 0
  else
    let p := portIdx.toUInt32
    ((1 : UInt32) <<< (20 + p)) ||| ((1 : UInt32) <<< (24 + p)) ||| ((1 : UInt32) <<< (28 + p))

/-- Computes `(regOff, shift)` inside MT7988A `pinctrl` (`0x1001F000`) for GPIO pin `pin` mode mux. -/
@[inline] def gpioModeRegShift (pin : UInt32) : UInt64 × UInt32 :=
  let regOff := gpioModeBaseOff + (pin / 8).toUInt64 * 0x10
  let shift  := (pin % 8) * 4
  (regOff, shift)

/-- Returns the `(PERST#, CLKREQ#, WAKE#)` GPIO pins (all mux func 1) for MT7988A PCIe port `0..3`. -/
def portMuxPins (portIdx : UInt8) : Array UInt32 :=
  match portIdx with
  | 0 => #[19, 8, 7]   -- pcie_2l_0_pereset, pcie_clk_req_n0_0, pcie_wake_n0_0
  | 1 => #[73, 76, 75] -- pcie_2l_1_pereset, pcie_clk_req_n1,   pcie_wake_n1_0
  | 2 => #[74, 78, 77] -- pcie_1l_0_pereset, pcie_clk_req_n2_0, pcie_wake_n2_0
  | 3 => #[20, 10, 9]  -- pcie_1l_1_pereset, pcie_clk_req_n3,   pcie_wake_n3_0
  | _ => #[]

/-- Encodes `PCIE_CFGNUM_REG` (`+0x140`) for `(bus, devfn)` with all 4 byte-enables forced. -/
@[inline] def encodeCfgNum (bus devfn : UInt8) : UInt32 :=
  (devfn.toUInt32 &&& (0xFF : UInt32)) |||
  ((bus.toUInt32 &&& (0xFF : UInt32)) <<< 8) |||
  ((0xF : UInt32) <<< 16) |||
  ((1 : UInt32) <<< 20)

/-- Encodes an ATR table size/enable header word (`srcBase | ((log2Size - 1) << 1) | 1`). -/
@[inline] def encodeAtrSrcLsb (srcPa : UInt64) (log2Size : UInt32) : UInt32 :=
  (srcPa.toUInt32 &&& (0xFFFFF000 : UInt32)) ||| (((log2Size - 1) &&& (0x3F : UInt32)) <<< 1) ||| 1

/-- Extracts the 5-bit LTSSM state field `[28:24]` from `PCIE_LTSSM_STATUS_REG` (`+0x150`). -/
@[inline] def decodeLtssmState (regVal : UInt32) : UInt8 :=
  ((regVal >>> 24) &&& 0x1F).toUInt8

/-! ## 3. Clock Ungating, Pinmux & Config Space Accessors -/

/-- Ungates all 4 MT7988A `infracfg` PCIe clocks (`pl_250m`, `tl_26m`, `peri_26m`, `top_133m`) for `portIdx`. -/
def enablePortClocks (isQemuVirt : Bool) (portIdx : UInt8) : BaseIO Unit := do
  if isQemuVirt then return ()
  let m0 := infra0ClkMask portIdx
  let m3 := infra3ClkMask portIdx
  if m0 != 0 then
    Hal.wr32 (infracfgBasePa + infra0CgClrOff) m0
  if m3 != 0 then
    Hal.wr32 (infracfgBasePa + infra3CgClrOff) m3
  Hal.dmb

/-- Routes PERST#, CLKREQ#, and WAKE# GPIO pins to PCIe function 1 via MT7988A `pinctrl` (`0x1001F000`). -/
def configurePortPinmux (isQemuVirt : Bool) (portIdx : UInt8) : BaseIO Unit := do
  if isQemuVirt then return ()
  for pin in portMuxPins portIdx do
    let (regOff, shift) := gpioModeRegShift pin
    Hal.wr32 (pinctrlBasePa + regOff + 0x08) ((0xF : UInt32) <<< shift) -- CLR 4-bit field
    Hal.wr32 (pinctrlBasePa + regOff + 0x04) ((0x1 : UInt32) <<< shift) -- SET func 1 (PCIe)
  Hal.dmb

/-- Reads a 32-bit PCI config register on `(bus, devfn, regOff)` with out-of-band fault detection (`none` on SError/abort). -/
def cfgRead32? (isQemuVirt : Bool) (pcie : @& Hal.MtkPcieBus) (bus devfn : UInt8) (regOff : UInt64) : BaseIO (Option UInt32) := do
  if isQemuVirt then
    -- Simulated MT7996 BE14000 dual-HIF endpoints: 14c3:7990 on pcie0, 14c3:7991 on pcie1
    if bus == 1 && devfn == 0 then
      if pcie.portIdx == 0 then
        if regOff == 0x00 then return some ((mt7996DevIdMain.toUInt32 <<< 16) ||| mtkVendorId.toUInt32)
        if regOff == 0x10 then return some pcie.memBase.toUInt32
        return some 0
      if pcie.portIdx == 1 then
        if regOff == 0x00 then return some ((mt7996DevIdHif2.toUInt32 <<< 16) ||| mtkVendorId.toUInt32)
        if regOff == 0x10 then return some pcie.memBase.toUInt32
        return some 0
    return some 0xFFFFFFFF
  Hal.wr32 (pcie.macBase + regCfgNum) (encodeCfgNum bus devfn)
  Hal.dmb
  Hal.probeRd32? (pcie.macBase + regCfgOffsetAddr + (regOff &&& 0xFFC))

/-- Reads a 32-bit PCI config register on `(bus, devfn, regOff)` through `PCIE_CFGNUM_REG` + `+0x1000`. -/
def cfgRead32 (isQemuVirt : Bool) (pcie : @& Hal.MtkPcieBus) (bus devfn : UInt8) (regOff : UInt64) : BaseIO UInt32 := do
  return (← cfgRead32? isQemuVirt pcie bus devfn regOff).getD 0xFFFFFFFF

/-- Writes a 32-bit PCI config register on `(bus, devfn, regOff)`. -/
def cfgWrite32 (isQemuVirt : Bool) (pcie : @& Hal.MtkPcieBus) (bus devfn : UInt8) (regOff : UInt64) (v : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  Hal.wr32 (pcie.macBase + regCfgNum) (encodeCfgNum bus devfn)
  Hal.dmb
  Hal.wr32 (pcie.macBase + regCfgOffsetAddr + (regOff &&& 0xFFC)) v
  Hal.dmb

/-- Disables PCIe ASPM (L0s/L1) in the PCIe Capability Link Control register (`mt76_pci_disable_aspm`)
    and returns `(linkSpeed, linkWidth)` decoded from `LNKSTA` (`ptr + 0x12`, upper 16 bits of `ptr + 0x10`). -/
private def disableAspm (isQemuVirt : Bool) (pcie : @& Hal.MtkPcieBus) (bus devfn : UInt8) : BaseIO (UInt8 × UInt8) := do
  if isQemuVirt then return (3, 2)
  let capPtr0 ← cfgRead32 false pcie bus devfn 0x34
  let mut ptr : UInt64 := (capPtr0 &&& 0xFC).toUInt64
  for _ in [:16] do
    if ptr == 0 || ptr < 0x40 || ptr >= 0xFC then break
    let some hdr ← cfgRead32? false pcie bus devfn ptr | break
    if hdr == 0xFFFFFFFF then break
    let capId := hdr &&& 0xFF
    if capId == 0x10 then -- PCI_CAP_ID_EXP
      let lnkCtlSta ← cfgRead32 false pcie bus devfn (ptr + 0x10)
      cfgWrite32 false pcie bus devfn (ptr + 0x10) (lnkCtlSta &&& (~~~(0x3 : UInt32)))
      let lnkSta := (lnkCtlSta >>> 16) &&& 0xFFFF
      let spd := (lnkSta &&& 0xF).toUInt8
      let wid := ((lnkSta >>> 4) &&& 0x3F).toUInt8
      return (spd, wid)
    ptr := ((hdr >>> 8) &&& 0xFC).toUInt64
  return (0, 0)

/-! ## 4. Root Complex Startup, CEM PERST# Deassert & Link Training -/

/-- Brings up one MT7988A Gen3 PCIe root complex (clocks + pinmux + RC mode + ATR window +
    CEM 6.0 PERST# sequence + link training to L0), and probes Bus 1 Dev 0 for an endpoint. -/
def initAndProbePort (isQemuVirt : Bool) (pcie : @& Hal.MtkPcieBus) : BaseIO (Option PciEndpoint) := do
  let mut ltssm : UInt8 := 0x10
  if !isQemuVirt then
    -- 1. Ungate infracfg clocks and configure PERST#/CLKREQ#/WAKE# pinmux
    enablePortClocks false pcie.portIdx
    configurePortPinmux false pcie.portIdx
    Hal.delayMs 1

    if (← Hal.probeRd32? (pcie.macBase + regSetting)).isNone then
      recordPortDiag { portIdx := pcie.portIdx }
      return none

    -- 2. Put controller in Root Complex mode, set PCI-to-PCI bridge class, mask INTx, disable DVFSRC req
    let s0 ← Hal.rd32 (pcie.macBase + regSetting)
    Hal.wr32 (pcie.macBase + regSetting) (s0 ||| 1)
    let id1 ← Hal.rd32 (pcie.macBase + regPciIds1)
    Hal.wr32 (pcie.macBase + regPciIds1) ((id1 &&& 0xFF) ||| pciClassBridge)
    let ie0 ← Hal.rd32 (pcie.macBase + regIntEnable)
    Hal.wr32 (pcie.macBase + regIntEnable) (ie0 &&& (~~~intxEnableMask))
    let mc0 ← Hal.rd32 (pcie.macBase + regMiscCtrl)
    Hal.wr32 (pcie.macBase + regMiscCtrl) (mc0 ||| miscDisDvfsrcBit)
    Hal.dmb

    -- 3. Program outbound ATR window 0: 128 MiB (2^27) identity CPU -> PCIe MEM at `pcie.memBase`
    let atr0 := pcie.macBase + regTransTabBase
    Hal.wr32 (atr0 + 0)               (encodeAtrSrcLsb pcie.memBase 27)
    Hal.wr32 (atr0 + atrSrcMsbOff)    0
    Hal.wr32 (atr0 + atrTrslAddrOff)  pcie.memBase.toUInt32
    Hal.wr32 (atr0 + atrTrslMsbOff)   0
    Hal.wr32 (atr0 + atrTrslParamOff) 0 -- Memory transaction
    Hal.dmb

    -- 4. PCIe CEM 6.0 / `mtk_pcie_devices_power_up` reset sequence:
    --    Assert MAC+PHY+BRG+PE resets -> wait 10 ms (`PCIE_BRG_RST_RDY_MS`) ->
    --    deassert MAC+PHY+BRG (leaving PE_RSTB asserted so REFCLK stabilizes) ->
    --    wait 100 ms (`PCIE_T_PVPERL_MS`) -> deassert PERST# (`PE_RSTB`).
    let r0 ← Hal.rd32 (pcie.macBase + regRstCtrl)
    let rAssert := r0 ||| rstMacB ||| rstPhyB ||| rstBrgB ||| rstPeB
    Hal.wr32 (pcie.macBase + regRstCtrl) rAssert
    Hal.dmb
    Hal.delayMs 50

    let rRefclk := rAssert &&& (~~~(rstMacB ||| rstPhyB ||| rstBrgB))
    Hal.wr32 (pcie.macBase + regRstCtrl) rRefclk
    Hal.dmb
    Hal.delayMs 100

    let rRelease := rRefclk &&& (~~~rstPeB)
    Hal.wr32 (pcie.macBase + regRstCtrl) rRelease
    Hal.dmb

    -- 5. Poll `PCIE_LINK_STATUS_REG` BIT(8) (`PCIE_PORT_LINKUP`) for up to 200 ms
    let mut up := false
    for _ in [:200] do
      let ls ← Hal.rd32 (pcie.macBase + regLinkStatus)
      if (ls &&& linkUpBit) != 0 then
        up := true
        break
      Hal.delayMs 1

    let ltReg ← Hal.rd32 (pcie.macBase + regLtssmStatus)
    ltssm := decodeLtssmState ltReg
    if !up then
      recordPortDiag { portIdx := pcie.portIdx, linkUp := false, ltssmState := ltssm }
      return none

    -- Gen3 link-train settle delay (`pci_host_common_link_train_delay`)
    Hal.delayMs 100

    -- 6. Configure Root Complex Type 1 bridge (bus 0, dev 0) matching Linux 6.18:
    --    - 64-bit prefetchable window (`0x24`) covers BAR0 `[memBase, memBase+2MiB)`
    --    - non-prefetchable window (`0x20`) covers BAR2 `[memBase+2MiB, memBase+4MiB)`
    --    - `0x04 = 0x0406` (`INTx_DISABLE | BUS_MASTER | MEM`)
    let prefBaseHi : UInt32 := ((pcie.memBase >>> 16) &&& 0xFFF0).toUInt32 ||| 1
    let prefLimHi  : UInt32 := (((pcie.memBase + 0x001FFFFF) >>> 16) &&& 0xFFF0).toUInt32 ||| 1
    let memBaseHi  : UInt32 := (((pcie.memBase + 0x00200000) >>> 16) &&& 0xFFF0).toUInt32
    let memLimHi   : UInt32 := (((pcie.memBase + 0x003FFFFF) >>> 16) &&& 0xFFF0).toUInt32
    cfgWrite32 false pcie 0 0 0x18 0x00010100 -- primary=0, secondary=1, subordinate=1
    cfgWrite32 false pcie 0 0 0x20 ((memLimHi <<< 16) ||| memBaseHi)
    cfgWrite32 false pcie 0 0 0x24 ((prefLimHi <<< 16) ||| prefBaseHi)
    cfgWrite32 false pcie 0 0 0x28 0
    cfgWrite32 false pcie 0 0 0x2C 0
    cfgWrite32 false pcie 0 0 0x04 0x00000406 -- INTX_DISABLE | MASTER | MEMORY
    let _ ← disableAspm false pcie 0 0

  -- Poll Type 1 Config Read (up to 200 ms) so warm-reboot PERST# CRS settles cleanly
  let mut idWord : UInt32 := (← cfgRead32? isQemuVirt pcie 1 0 0x00).getD 0xFFFFFFFF
  if !isQemuVirt then
    for _ in [:40] do
      if idWord != 0xFFFFFFFF && idWord != 0 then break
      Hal.delayMs 5
      idWord := (← cfgRead32? false pcie 1 0 0x00).getD 0xFFFFFFFF
  if idWord == 0xFFFFFFFF || idWord == 0 then
    recordPortDiag { portIdx := pcie.portIdx, linkUp := !isQemuVirt, ltssmState := ltssm, vidDid := idWord }
    return none
  let vid := (idWord &&& 0xFFFF).toUInt16
  let did := ((idWord >>> 16) &&& 0xFFFF).toUInt16

  -- Assign BAR0 (64-bit prefetchable, 2 MiB) & BAR2 (`+2 MiB`), disable ASPM, enable MEM + Bus Master + INTx_DIS
  let bar0Sz : UInt64 := 0x00200000
  cfgWrite32 isQemuVirt pcie 1 0 0x10 pcie.memBase.toUInt32
  cfgWrite32 isQemuVirt pcie 1 0 0x14 0
  cfgWrite32 isQemuVirt pcie 1 0 0x18 (pcie.memBase + 0x00200000).toUInt32
  cfgWrite32 isQemuVirt pcie 1 0 0x1C 0
  cfgWrite32 isQemuVirt pcie 1 0 0x04 0x00000406 -- INTX_DISABLE | MASTER | MEMORY
  let (lnkSpd, lnkWid) ← disableAspm isQemuVirt pcie 1 0
  recordPortDiag {
    portIdx := pcie.portIdx, linkUp := true, ltssmState := ltssm,
    vendorId := vid, deviceId := did, vidDid := idWord, bar0Pa := pcie.memBase,
    linkSpeed := lnkSpd, linkWidth := lnkWid
  }
  return some {
    portIdx := pcie.portIdx, vendorId := vid, deviceId := did,
    bar0Pa := pcie.memBase, bar0Sz := bar0Sz, linkUp := true, ltssmState := ltssm,
    linkSpeed := lnkSpd, linkWidth := lnkWid
  }

def selfTestMtkPcie (scratchBase : UInt64) : BaseIO Bool := do
  let cfgOk := encodeCfgNum 1 0 == 0x001F0100
  let atrOk := encodeAtrSrcLsb 0x30000000 27 == 0x30000035
  let clkOk :=
    infra0ClkMask 0 == (0x00000080 : UInt32) &&
    infra0ClkMask 1 == (0x00000100 : UInt32) &&
    infra3ClkMask 0 == (0x11100000 : UInt32) &&
    infra3ClkMask 1 == (0x22200000 : UInt32)
  let muxOk :=
    gpioModeRegShift 19 == (0x320, 12) &&
    gpioModeRegShift 73 == (0x390, 4) &&
    decodeLtssmState 0x10000000 == 0x10

  let mut foundMain := false
  if let some pcie0 := Hal.mintMtkPcieBus? 0 then
    if let some ep ← initAndProbePort true pcie0 then
      if ep.vendorId == mtkVendorId && ep.deviceId == mt7996DevIdMain then
        if let some barWin := Hal.mintMt7996BarWin? pcie0 ep.bar0Pa ep.bar0Sz then
          foundMain := barWin.bar0Pa == 0x30000000 && barWin.bar0Sz == 0x00200000

  let mut foundHif2 := false
  if let some pcie1 := Hal.mintMtkPcieBus? 1 then
    if let some ep1 ← initAndProbePort true pcie1 then
      if ep1.vendorId == mtkVendorId && ep1.deviceId == mt7996DevIdHif2 then
        if let some barWin1 := Hal.mintMt7996BarWin? pcie1 ep1.bar0Pa ep1.bar0Sz then
          foundHif2 := barWin1.bar0Pa == 0x38000000 && barWin1.bar0Sz == 0x00200000

  let ok := cfgOk && atrOk && clkOk && muxOk && foundMain && foundHif2
  Console.puts scratchBase "BPI-R4 MtkPcie    : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end MtkPcie

end SiloEl2
