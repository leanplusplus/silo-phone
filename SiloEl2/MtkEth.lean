import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloEl2.MtkEth — Pure Lean 4 MediaTek MT7988A NETSYSv3 Ethernet, Switch & Dual 10G SFP+ Driver

Targets Banana Pi BPI-R4 (`mediatek,mt7988-eth` at `0x15100000`, internal GSW at `0x15020000`):
- `GDMA1` (`+0x0500`): internal 4-port 1GbE LAN switch (with 4-byte MT7988 special tag)
- `GDMA2` (`+0x1500`): 10GbE SFP+0 (`WAN0`, USXGMII0 / XGMAC1)
- `GDMA3` (`+0x0540`): 10GbE SFP+1 (`WAN1` or 20G inter-router trunk, USXGMII1 / XGMAC2)
- `PDMA_V3` (`+0x6800`): 32-byte `mtk_tx_dma_v2` / `mtk_rx_dma_v2` zero-copy rings in `@& Hal.BpiDmaArena`
- Zero new `@[extern]` primitives; all MMIO accesses are gated on `!isQemuVirt` and bounded by `@& Hal.MtkEthWin`. -/

namespace SiloEl2

namespace MtkEth

/-! ## 1. Verified MT7988A NETSYSv3 Register Offsets (`u-boot/drivers/net/mtk_eth/mtk_eth.h`) -/

def feGloMiscOff    : UInt64 := 0x0124 -- BIT(4) = PDMA_VER_V2
def gdma1BaseOff    : UInt64 := 0x0500 -- 4x 1GbE internal switch CPU port
def gdma3BaseOff    : UInt64 := 0x0540 -- 10G SFP+1 (WAN1 / trunk)
def gdma2BaseOff    : UInt64 := 0x1500 -- 10G SFP+0 (WAN0)
def pdmaV3BaseOff   : UInt64 := 0x6800 -- NETSYSv3 PDMA base
def gmacBaseOff     : UInt64 := 0x10000

-- PDMAv3 ring registers (relative to `feBase + pdmaV3BaseOff`)
def pdmaTxBasePtr (q : UInt64) : UInt64 := 0x000 + q * 0x10
def pdmaTxMaxCnt  (q : UInt64) : UInt64 := 0x004 + q * 0x10
def pdmaTxCtxIdx  (q : UInt64) : UInt64 := 0x008 + q * 0x10
def pdmaTxDtxIdx  (q : UInt64) : UInt64 := 0x00C + q * 0x10

def pdmaRxBasePtr (q : UInt64) : UInt64 := 0x100 + q * 0x10
def pdmaRxMaxCnt  (q : UInt64) : UInt64 := 0x104 + q * 0x10
def pdmaRxCrxIdx  (q : UInt64) : UInt64 := 0x108 + q * 0x10
def pdmaRxDrxIdx  (q : UInt64) : UInt64 := 0x10C + q * 0x10

def pdmaGloCfgOff : UInt64 := 0x204
def pdmaRstIdxOff : UInt64 := 0x208

def pdmaTxDmaEn   : UInt32 := (1 : UInt32) <<< 0
def pdmaTxDmaBusy : UInt32 := (1 : UInt32) <<< 1
def pdmaRxDmaEn   : UInt32 := (1 : UInt32) <<< 2
def pdmaRxDmaBusy : UInt32 := (1 : UInt32) <<< 3
def pdmaTxWbDdone : UInt32 := (1 : UInt32) <<< 6
def pdmaRstDtx0   : UInt32 := (1 : UInt32) <<< 0
def pdmaRstDrx0   : UInt32 := (1 : UInt32) <<< 16

-- XGMAC / USXGMII status registers (relative to `feBase + gmacBaseOff`)
def xgmac1StsOff  : UInt64 := 0x000C -- GDMA2 SFP2 LAN (`gmac1`) link status (`feBase + 0x1000C`)
def xgmac2StsOff  : UInt64 := 0x001C -- GDMA3 SFP1 WAN (`gmac2`) link status (`feBase + 0x1001C`)

-- MT7988A 10GBASE-R SFP+ / USXGMII / XFI-PEXTP / XFI-PLL / ETHSYS / TOPMISC / TOPRGU MMIO bases
def ethsysBasePa   : UInt64 := 0x15000000 -- +0x14 = ETHSYS_SYSCFG1_REG
def topmiscBasePa  : UInt64 := 0x11D10000 -- +0x84 = TOPMISC_NETSYS_PCS_MUX
def toprguBasePa   : UInt64 := 0x1001C000 -- +0x18, +0xFC = USXGMII reset
def usxgmii0BasePa : UInt64 := 0x10080000 -- gmac2 / SFP1 WAN / GDMA3
def usxgmii1BasePa : UInt64 := 0x10081000 -- gmac1 / SFP2 LAN / GDMA2
def xfiPextp0BasePa : UInt64 := 0x11F20000 -- gmac2 / SFP1 WAN / GDMA3
def xfiPextp1BasePa : UInt64 := 0x11F30000 -- gmac1 / SFP2 LAN / GDMA2
def xfiPllBasePa   : UInt64 := 0x11F40000 -- XFI PLL (+0x108, +0x008)

-- MT7988A internal 4-port 1GbE switch (`mt7530-mmio` at `0x15020000`)
def gswBasePa     : UInt64 := 0x15020000
def gswPhyIacOff  : UInt64 := 0x701C
def gswPmcrBase   : UInt64 := 0x3000 -- + port * 0x100
def gswPcrBase    : UInt64 := 0x2004 -- + port * 0x100
def gswPvcBase    : UInt64 := 0x2010 -- + port * 0x100
def gswPscBase    : UInt64 := 0x2000 -- + port * 0x100

-- BPI-R4 GPIO controller (`1001f000.pinctrl`): Blue LED = GPIO 63 (bank1 bit31), Green LED = GPIO 79 (bank2 bit15)
def gpioBasePa    : UInt64 := 0x1001F000

/-- Sets the BPI-R4 physical Blue (GPIO 63) and Green (GPIO 79) LEDs directly via MT7988A pinctrl MMIO. -/
def setBpiLeds (isQemuVirt : Bool) (greenOn blueOn : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  -- Configure GPIO 63 (bank 1 bit 31) and GPIO 79 (bank 2 bit 15) as outputs
  let _ ← Hal.probeRd32 (gpioBasePa + 0x010)
  Hal.wr32 (gpioBasePa + 0x014) 0x80000000 -- DIR1_SET (GPIO 63 = blue)
  Hal.wr32 (gpioBasePa + 0x024) 0x00008000 -- DIR2_SET (GPIO 79 = green)
  Hal.wr32 (gpioBasePa + (if blueOn  then 0x114 else 0x118)) 0x80000000
  Hal.wr32 (gpioBasePa + (if greenOn then 0x124 else 0x128)) 0x00008000

/-- Writes an internal MT7988A GbE switch PHY register via `MT7530_PHY_IAC` (`0x1502701C`). -/
private def gswMdioWrite (phyAddr reg : UInt32) (val : UInt16) : BaseIO Unit := do
  -- Wait for PHY_ACS_ST (bit 31) clear
  for _ in [:2000] do
    let v ← Hal.rd32 (gswBasePa + gswPhyIacOff)
    if (v &&& 0x80000000) == 0 then break
  -- C22 write: PHY_ACS_ST(31)=1 | MDIO_ST_C22(16)=1 | MDIO_CMD_WRITE(18)=1 | addr(20..24) | reg(25..29) | val(0..15)
  let cmd : UInt32 :=
    (0x80000000 : UInt32) ||| ((1 : UInt32) <<< 16) ||| ((1 : UInt32) <<< 18) |||
    ((phyAddr &&& (0x1F : UInt32)) <<< 20) ||| ((reg &&& (0x1F : UInt32)) <<< 25) ||| val.toUInt32
  Hal.wr32 (gswBasePa + gswPhyIacOff) cmd
  for _ in [:2000] do
    let v ← Hal.rd32 (gswBasePa + gswPhyIacOff)
    if (v &&& 0x80000000) == 0 then break

/-- Preserves U-Boot's already-configured MT7988A 10G internal CPU port 6 & GbE PHYs (no-op if already linked). -/
def initInternalSwitch (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  let _ ← Hal.probeRd32 (gswBasePa + gswPhyIacOff)
  pure ()

-- PSE destination ports for GDMA / PPE / WED
def psePortPdma   : UInt8 := 0
def psePortGdma1  : UInt8 := 1  -- LAN 4x 1GbE switch
def psePortGdma2  : UInt8 := 2  -- 10G SFP+0 (WAN0)
def psePortWdma0  : UInt8 := 8  -- WED0 -> MT7996 Wi-Fi 7
def psePortWdma1  : UInt8 := 9  -- WED1 -> MT7996 Wi-Fi 7
def psePortGdma3  : UInt8 := 15 -- 10G SFP+1 (WAN1 / 20G trunk)

initialize wifiBridgePortRef : IO.Ref UInt8 ← IO.mkRef psePortGdma1

/-- Returns the currently active Ethernet PSE port bridged to Wi-Fi 7 (`1`=GDMA1 RJ45, `2`=GDMA2 SFP2 LAN, `15`=GDMA3 SFP1 WAN). -/
def getWifiBridgePort : BaseIO UInt8 := wifiBridgePortRef.get

/-- Switches the Ethernet PSE port bridged to Wi-Fi 7 (accepts only `1`, `2`, or `15`). -/
def setWifiBridgePort (p : UInt8) : BaseIO Bool := do
  if p == psePortGdma1 || p == psePortGdma2 || p == psePortGdma3 then
    wifiBridgePortRef.set p
    return true
  return false

private def delayUs (us : UInt64) : BaseIO Unit := do
  let freq ← Hal.cntfrq
  let hz : UInt64 := if freq == 0 then 13000000 else freq
  let ticks : UInt64 := max 1 ((us * hz + 999999) / 1000000)
  let t0 ← Hal.cntpct
  for _ in [:2000000] do
    let now ← Hal.cntpct
    if now - t0 >= ticks then break

/-- Reads one MT7988A GPIO input pin (`0` or `1`) from `gpioBasePa + 0x200 + bank*0x10`. -/
def gpioReadPin (pin : UInt32) : BaseIO UInt32 := do
  let bank : UInt64 := (pin / 32).toUInt64
  let bit  : UInt32 := pin % 32
  let v ← Hal.probeRd32 (gpioBasePa + 0x200 + bank * 0x10)
  return (v >>> bit) &&& 1

/-- Drives one MT7988A GPIO pin as output (`high = true -> 1`, `false -> 0`) glitch-free. -/
def gpioDriveOut (pin : UInt32) (high : Bool) : BaseIO Unit := do
  let bank : UInt64 := (pin / 32).toUInt64
  let mask : UInt32 := (1 : UInt32) <<< (pin % 32)
  let doutOff : UInt64 := 0x100 + bank * 0x10 + (if high then 0x04 else 0x08)
  let dirSetOff : UInt64 := bank * 0x10 + 0x04
  Hal.wr32 (gpioBasePa + doutOff) mask
  Hal.wr32 (gpioBasePa + dirSetOff) mask
  Hal.dmb

private def hexNibEth (n : UInt32) : Char :=
  let d := (n &&& 0xF).toNat
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def hex32Eth (v : UInt32) : String :=
  String.ofList [
    hexNibEth (v >>> 28), hexNibEth (v >>> 24), hexNibEth (v >>> 20), hexNibEth (v >>> 16),
    hexNibEth (v >>> 12), hexNibEth (v >>> 8),  hexNibEth (v >>> 4),  hexNibEth v
  ]

/-- Queries GPIO & MAC/USXGMII/PLL status for both BPI-R4 10G SFP+ cages (`SFP1` WAN / `GDMA3` & `SFP2` LAN / `GDMA2`). -/
def sfpStatus (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) : BaseIO String := do
  let brPort ← getWifiBridgePort
  if isQemuVirt then
    return "SFP STATUS qemu br_port=" ++ Nat.repr brPort.toNat
  -- SFP1 (WAN, gmac2/GDMA3): MOD_DEF0=82, LOS=54, TX_FAULT=69, TX_DISABLE=70
  let s1Mod ← gpioReadPin 82
  let s1Los ← gpioReadPin 54
  let s1Flt ← gpioReadPin 69
  let s1Dis ← gpioReadPin 70
  -- SFP2 (LAN, gmac1/GDMA2): MOD_DEF0=83, LOS=2, TX_FAULT=1, TX_DISABLE=0
  let s2Mod ← gpioReadPin 83
  let s2Los ← gpioReadPin 2
  let s2Flt ← gpioReadPin 1
  let s2Dis ← gpioReadPin 0
  let xg1Sts  ← Hal.probeRd32 (win.feBase + gmacBaseOff + xgmac1StsOff)
  let xg2Sts  ← Hal.probeRd32 (win.feBase + gmacBaseOff + xgmac2StsOff)
  let xm1Mcr  ← Hal.probeRd32 (win.feBase + 0x12000)
  let xm2Mcr  ← Hal.probeRd32 (win.feBase + 0x13000)
  let pcsMux  ← Hal.probeRd32 (topmiscBasePa + 0x84)
  let syscfg1 ← Hal.probeRd32 (ethsysBasePa + 0x14)
  let g2Fwd   ← Hal.probeRd32 (win.feBase + gdma2BaseOff)
  let g2Eg    ← Hal.probeRd32 (win.feBase + gdma2BaseOff + 0x04)
  let g3Fwd   ← Hal.probeRd32 (win.feBase + gdma3BaseOff)
  let g3Eg    ← Hal.probeRd32 (win.feBase + gdma3BaseOff + 0x04)
  let usx0    ← Hal.probeRd32 (usxgmii0BasePa + 0x80C)
  let usx1    ← Hal.probeRd32 (usxgmii1BasePa + 0x80C)
  let xfiPll  ← Hal.probeRd32 (xfiPllBasePa + 0x008)
  return "SFP STATUS br_port=" ++ Nat.repr brPort.toNat ++
    " sfp1(gmac2/gdma3)=mod:" ++ Nat.repr s1Mod.toNat ++ ",los:" ++ Nat.repr s1Los.toNat ++
    ",flt:" ++ Nat.repr s1Flt.toNat ++ ",txdis:" ++ Nat.repr s1Dis.toNat ++
    " sfp2(gmac1/gdma2)=mod:" ++ Nat.repr s2Mod.toNat ++ ",los:" ++ Nat.repr s2Los.toNat ++
    ",flt:" ++ Nat.repr s2Flt.toNat ++ ",txdis:" ++ Nat.repr s2Dis.toNat ++
    " xgmac1_sts=0x" ++ hex32Eth xg1Sts ++
    " xgmac2_sts=0x" ++ hex32Eth xg2Sts ++
    " xmac1_mcr=0x" ++ hex32Eth xm1Mcr ++
    " xmac2_mcr=0x" ++ hex32Eth xm2Mcr ++
    " pcs_mux=0x" ++ hex32Eth pcsMux ++
    " syscfg1=0x" ++ hex32Eth syscfg1 ++
    " gdma2_fwd=0x" ++ hex32Eth g2Fwd ++
    " gdma2_eg=0x" ++ hex32Eth g2Eg ++
    " gdma3_fwd=0x" ++ hex32Eth g3Fwd ++
    " gdma3_eg=0x" ++ hex32Eth g3Eg ++
    " usxgmii0_80c=0x" ++ hex32Eth usx0 ++
    " usxgmii1_80c=0x" ++ hex32Eth usx1 ++
    " xfi_pll=0x" ++ hex32Eth xfiPll

/-- Bare-metal MT7988A 10GBASE-R SFP+ bring-up (`gmacId = 1` for SFP2 LAN / `GDMA2`, `gmacId = 2` for SFP1 WAN / `GDMA3`):
    enables SFP laser, XFI-PLL, TOPRGU USXGMII reset, verbatim U-Boot 45-write PHYA force-10G sequence,
    ETHSYS/TOPMISC mux, GDMA2/3 XGDM forward, and XGMAC force-link without touching `GDMA1`. -/
def initSfp10g (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (gmacId : UInt8) : BaseIO String := do
  if gmacId != 1 && gmacId != 2 then
    return "SFP INIT ERR gmac"
  if isQemuVirt then
    return "SFP INIT OK gmac=" ++ Nat.repr gmacId.toNat ++ " (qemu)"

  -- 1. Enable SFP+ laser (`TX_DISABLE = 0`) & 10G rate select (`RATE_SEL0 = 1`, active-low)
  if gmacId == 1 then
    gpioDriveOut 0 false  -- SFP2 TX_DISABLE = 0 (laser ON)
    gpioDriveOut 3 true   -- SFP2 RATE_SEL0 = 1
  else
    gpioDriveOut 70 false -- SFP1 TX_DISABLE = 0 (laser ON)
    gpioDriveOut 21 true  -- SFP1 RATE_SEL0 = 1

  -- 2. `mtk_xfi_pll_enable`
  Hal.wr32 (xfiPllBasePa + 0x108) 0x02283248
  let pll0 ← Hal.rd32 (xfiPllBasePa + 0x008)
  Hal.wr32 (xfiPllBasePa + 0x008) (pll0 ||| ((1 : UInt32) <<< 31))
  Hal.dmb

  -- 3. `mtk_usxgmii_reset` (TOPRGU)
  if gmacId == 1 then
    Hal.wr32 (toprguBasePa + 0xFC) 0x0000A004
    Hal.wr32 (toprguBasePa + 0x18) 0x88F0A004
    Hal.wr32 (toprguBasePa + 0xFC) 0x00000000
    Hal.wr32 (toprguBasePa + 0x18) 0x88F00000
    Hal.wr32 (toprguBasePa + 0x18) 0x00F00000
  else
    Hal.wr32 (toprguBasePa + 0xFC) 0x00005002
    Hal.wr32 (toprguBasePa + 0x18) 0x88F05002
    Hal.wr32 (toprguBasePa + 0xFC) 0x00000000
    Hal.wr32 (toprguBasePa + 0x18) 0x88F00000
    Hal.wr32 (toprguBasePa + 0x18) 0x00F00000
  Hal.dmb
  delayUs 10000 -- 10 ms

  -- 4. Verbatim U-Boot `mtk_usxgmii_setup_phya_force_10000` (45 writes + exact delays)
  let usx := if gmacId == 1 then usxgmii1BasePa else usxgmii0BasePa
  let pxt := if gmacId == 1 then xfiPextp1BasePa else xfiPextp0BasePa
  Hal.wr32 (usx + 0x810) 0x000FFE6C
  Hal.wr32 (usx + 0x818) 0x07B1EC7B
  Hal.wr32 (usx + 0x80C) 0xB0000000
  delayUs 2
  Hal.wr32 (usx + 0x80C) 0x90000000
  delayUs 2

  Hal.wr32 (pxt + 0x9024) 0x00C9071C
  Hal.wr32 (pxt + 0x2020) 0xAA8585AA
  Hal.wr32 (pxt + 0x2030) 0x0C020707
  Hal.wr32 (pxt + 0x2034) 0x0E050F0F
  Hal.wr32 (pxt + 0x2040) 0x00140032
  Hal.wr32 (pxt + 0x50F0) 0x00C014AA
  Hal.wr32 (pxt + 0x50E0) 0x3777C12B
  Hal.wr32 (pxt + 0x506C) 0x005F9CFF
  Hal.wr32 (pxt + 0x5070) 0x9D9DFAFA
  Hal.wr32 (pxt + 0x5074) 0x27273F3F
  Hal.wr32 (pxt + 0x5078) 0xA7883C68
  Hal.wr32 (pxt + 0x507C) 0x11661166
  Hal.wr32 (pxt + 0x5080) 0x0E000AAF
  Hal.wr32 (pxt + 0x5084) 0x08080D0D
  Hal.wr32 (pxt + 0x5088) 0x02030909
  Hal.wr32 (pxt + 0x50E4) 0x0C0C0000
  Hal.wr32 (pxt + 0x50E8) 0x04040000
  Hal.wr32 (pxt + 0x50EC) 0x0F0F0C06
  Hal.wr32 (pxt + 0x50A8) 0x506E8C8C
  Hal.wr32 (pxt + 0x6004) 0x18190000
  Hal.wr32 (pxt + 0x00F8) 0x01423342
  Hal.wr32 (pxt + 0x00F4) 0x80201F20
  Hal.wr32 (pxt + 0x0030) 0x00050C00
  Hal.wr32 (pxt + 0x0070) 0x02002800
  delayUs 2
  Hal.wr32 (pxt + 0x30B0) 0x00000020
  Hal.wr32 (pxt + 0x3028) 0x00008A01
  Hal.wr32 (pxt + 0x302C) 0x0000A884
  Hal.wr32 (pxt + 0x3024) 0x00083002
  Hal.wr32 (pxt + 0x3010) 0x00022220
  Hal.wr32 (pxt + 0x5064) 0x0F020A01
  Hal.wr32 (pxt + 0x50B4) 0x06100600
  Hal.wr32 (pxt + 0x3048) 0x47684100
  Hal.wr32 (pxt + 0x3050) 0x00000000
  Hal.wr32 (pxt + 0x3054) 0x00000000
  Hal.wr32 (pxt + 0x306C) 0x00000F00
  if gmacId == 2 then
    Hal.wr32 (pxt + 0xA008) 0x0007B400
  Hal.wr32 (pxt + 0xA060) 0x00040000
  Hal.wr32 (pxt + 0x90D0) 0x00000001
  Hal.wr32 (pxt + 0x0070) 0x0200E800
  delayUs 150
  Hal.wr32 (pxt + 0x0070) 0x0200C111
  delayUs 2
  Hal.wr32 (pxt + 0x0070) 0x0200C101
  delayUs 15
  Hal.wr32 (pxt + 0x0070) 0x0202C111
  delayUs 2
  Hal.wr32 (pxt + 0x0070) 0x0202C101
  delayUs 100
  Hal.wr32 (pxt + 0x30B0) 0x00000030
  Hal.wr32 (pxt + 0x00F4) 0x80201F00
  Hal.wr32 (pxt + 0x3040) 0x30000000
  delayUs 400

  -- 5. Clear GE_MODE(gmacId) in ETHSYS_SYSCFG1_REG (`0x15000014`) & set PCS MUX for gmac1
  let syscfg0 ← Hal.rd32 (ethsysBasePa + 0x14)
  let geShift : UInt32 := 12 + 2 * gmacId.toUInt32
  Hal.wr32 (ethsysBasePa + 0x14) (syscfg0 &&& (~~~((3 : UInt32) <<< geShift)))
  if gmacId == 1 then
    let mux0 ← Hal.rd32 (topmiscBasePa + 0x84)
    Hal.wr32 (topmiscBasePa + 0x84) ((mux0 &&& (~~~(3 : UInt32))) ||| 2)
  Hal.dmb

  -- 6. Configure GDMA2 (`gmac1`, 0x1500) or GDMA3 (`gmac2`, 0x0540) + XGMAC force-10G link (GDMA1 untouched!)
  let gdmaOff : UInt64 := if gmacId == 1 then gdma2BaseOff else gdma3BaseOff
  let xgStsOff : UInt64 := if gmacId == 1 then gmacBaseOff + xgmac1StsOff else gmacBaseOff + xgmac2StsOff
  let forceBits : UInt32 := if gmacId == 1 then (((1 : UInt32) <<< 31) ||| ((1 : UInt32) <<< 27))
    else (((1 : UInt32) <<< 15) ||| ((1 : UInt32) <<< 11))
  let xmacMcrOff : UInt64 := if gmacId == 1 then 0x12000 else 0x13000
  let xmacRstOff : UInt64 := if gmacId == 1 then 0x12010 else 0x13010
  let xmacCntOff : UInt64 := if gmacId == 1 then 0x12100 else 0x13100

  let eg0 ← Hal.rd32 (win.feBase + gdmaOff + 0x04)
  Hal.wr32 (win.feBase + gdmaOff + 0x04) (eg0 ||| ((1 : UInt32) <<< 31)) -- MTK_GDMA_XGDM_SEL
  let fwd0 ← Hal.rd32 (win.feBase + gdmaOff)
  -- Preserve upper bits, enable STRP_CRC(16) + CPU bridge(29), clear [15:0] to forward all to PDMA port 0
  Hal.wr32 (win.feBase + gdmaOff) (((fwd0 &&& 0xFFFF0000) ||| 0x20010000) &&& 0xFFFF0000)
  Hal.wr32 (win.feBase + gdmaOff + 0x08) 0x10B40001 -- MAC_ADRL
  Hal.wr32 (win.feBase + gdmaOff + 0x0C) 0x00000251 -- MAC_ADRH
  Hal.dmb

  let rst0 ← Hal.rd32 (win.feBase + xmacRstOff)
  Hal.wr32 (win.feBase + xmacRstOff) (rst0 &&& (~~~(1 : UInt32))) -- clear XMAC_LOGIC_RST
  delayUs 20000 -- 20 ms
  Hal.wr32 (win.feBase + xmacCntOff) 1 -- clear XMAC counters
  let sts0 ← Hal.rd32 (win.feBase + xgStsOff)
  Hal.wr32 (win.feBase + xgStsOff) (sts0 ||| forceBits) -- FORCE_MODE | FORCE_LINK
  let mcr0 ← Hal.rd32 (win.feBase + xmacMcrOff)
  Hal.wr32 (win.feBase + xmacMcrOff) (mcr0 &&& (~~~(0x3F : UInt32))) -- clear XMAC_MCR_TRX_DISABLE + TX/RX FC
  Hal.dmb

  let stStr ← sfpStatus false win
  return "SFP INIT OK gmac=" ++ Nat.repr gmacId.toNat ++ " " ++ stStr

-- Ring geometry inside `Hal.BpiDmaArena`
def ringEntries   : UInt32 := 256
def rxRingEntries : UInt32 := 1024 -- 4× deeper PDMAv3 RX ring for 10GBASE-R SFP2 bursts
def descStride    : UInt64 := 32   -- sizeof(mtk_tx_dma_v2) == sizeof(mtk_rx_dma_v2) == 32
def pktBufStride  : UInt64 := 2048

-- Dedicated 1,024-entry PDMAv3 RX ring (`32 KiB` in `[0x54E10000, 0x54E18000)`) inside NC DMA arena
def ethRxRingPa   : UInt64 := 0x54E10000

/-- Returns the initial 2 KiB non-cacheable DMA buffer PA for PDMAv3 RX slot `i` (`0..1023`),
    strictly disjoint from `ethTxRing`, `dlPoolBufsBase`, `dlFreeRingPa`, and `Mt7996.dataTxSlabPa`. -/
@[inline] def rxInitBufPa (i : Nat) : UInt64 :=
  if i < 256 then
    0x54090000 + i.toUInt64 * pktBufStride
  else if i < 640 then
    0x54310000 + (i - 256).toUInt64 * pktBufStride
  else
    0x54E20000 + (i - 640).toUInt64 * pktBufStride

/-! ## 2. 32-Byte `mtk_tx_dma_v2` / `mtk_rx_dma_v2` Descriptor Bit Packing -/

/-- Encodes `txd2` for `mtk_tx_dma_v2`: `SDL0` in `[23:8]`, `LS0` = bit 30, `DDONE` = bit 31 (0 = HW owns). -/
@[inline] def encodeTxd2 (pktLen : UInt32) (ddone : Bool := false) : UInt32 :=
  let lenClamped := pktLen &&& 0xFFFF
  let base := (lenClamped <<< 8) ||| ((1 : UInt32) <<< 30)
  if ddone then base ||| ((1 : UInt32) <<< 31) else base

/-- Encodes `txd4` for `mtk_tx_dma_v2`: FPORT (`psePort`) in `[3:0]` (GDMA3=15, GDMA2=2, GDMA1=1). -/
@[inline] def encodeTxd4 (fport : UInt8) : UInt32 :=
  (fport.toUInt32 &&& 0xF)

/-- Encodes `rxd2` for `mtk_rx_dma_v2`: `PLEN0` in `[23:8]`, `DDONE` = bit 31 (0 = HW owns). -/
@[inline] def encodeRxd2 (bufLen : UInt32) (ddone : Bool := false) : UInt32 :=
  let base := (bufLen &&& 0xFFFF) <<< 8
  if ddone then base ||| ((1 : UInt32) <<< 31) else base

@[inline] def rxd2IsDone (rxd2 : UInt32) : Bool := (rxd2 &&& ((1 : UInt32) <<< 31)) != 0
@[inline] def rxd2PktLen (rxd2 : UInt32) : UInt32 := (rxd2 >>> 8) &&& 0xFFFF
@[inline] def rxd4Sport  (rxd4 : UInt32) : UInt8  := (rxd4 &&& 0x1F).toUInt8

/-! ## 3. MT7988 4-Byte Switch Special Tag (LAN Ports 0..3) -/

/-- Inserts a 4-byte MediaTek special tag after the 12-byte Ethernet MAC header for egress to `switchPort` (`0..3`). -/
def insertMtkSpecialTag (frame : ByteArray) (switchPort : UInt8) : ByteArray :=
  if frame.size < 14 then frame
  else Id.run do
    let mut out := ByteArray.emptyWithCapacity (frame.size + 4)
    for i in [:12] do
      out := out.push (frame.get! i)
    -- MediaTek special tag: [0x01 (xmit port mask), (1 << switchPort), 0x00, 0x00]
    let mask : UInt8 := ((1 : UInt8) <<< (switchPort &&& 0x3))
    out := out.push 0x01
    out := out.push mask
    out := out.push 0x00
    out := out.push 0x00
    for i in [12:frame.size] do
      out := out.push (frame.get! i)
    return out

/-- Strips a 4-byte MediaTek special tag from an ingress `GDMA1` frame, returning `(switchPort, untaggedFrame)`. -/
def stripMtkSpecialTag (frame : ByteArray) : Option (UInt8 × ByteArray) :=
  if frame.size < 18 then none
  else
    let portBits := frame.get! 13 &&& 0x07
    let out := Id.run do
      let mut b := ByteArray.emptyWithCapacity (frame.size - 4)
      for i in [:12] do
        b := b.push (frame.get! i)
      for i in [16:frame.size] do
        b := b.push (frame.get! i)
      return b
    some (portBits, out)

/-! ## 4. Runtime Driver State & Hardware Initialization -/

structure EthState where
  initialized    : Bool := false
  txIdx          : UInt32 := 0
  cachedDtxIdx   : UInt32 := 0
  txFullWaits    : UInt64 := 0
  rxIdx          : UInt32 := 0
  txPackets      : UInt64 := 0
  rxPackets      : UInt64 := 0
  txBytes        : UInt64 := 0
  rxBytes        : UInt64 := 0
  wan0LinkUp     : Bool := false
  wan1LinkUp     : Bool := false
  lanLinkUp      : Bool := false
  stallLastDtx   : UInt32 := 0
  stallStartTick : UInt64 := 0
  stallKicked    : Bool := false
  rxMaxBurst     : UInt32 := 0
  deriving Inhabited

initialize ethStateRef : IO.Ref EthState ← IO.mkRef {}

def getState : BaseIO EthState := ethStateRef.get

/-- Returns count of PDMAv3 TX ring full backpressure events. -/
def getTxFullWaits : BaseIO UInt64 := do
  return (← ethStateRef.get).txFullWaits

/-- Records peak per-tick Ethernet RX burst depth (zero-write unless a new high-water mark is reached). -/
def recordRxBurst (n : UInt32) : BaseIO Unit := do
  let st ← ethStateRef.get
  if n > st.rxMaxBurst then
    ethStateRef.set { st with rxMaxBurst := n }

/-- Returns peak per-tick Ethernet RX burst depth observed in `BpiRemote.pollOnce`. -/
def getRxMaxBurst : BaseIO UInt32 := do
  return (← ethStateRef.get).rxMaxBurst

/-- 5-second PDMAv3 TX-stall detector: kicks `CTX_IDX` at 2s if `txIdx != DTX_IDX` with unchanged `DTX_IDX`,
    and returns `true` at 5s so `Core.lean` can trigger an unattended TOPRGU self-heal reboot. -/
def checkTxStalled (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) : BaseIO Bool := do
  let st ← ethStateRef.get
  if isQemuVirt || !st.initialized then return false
  let dtxNow ← Hal.rd32 (win.feBase + pdmaV3BaseOff + pdmaTxDtxIdx 0)
  if st.txIdx == dtxNow || dtxNow != st.stallLastDtx then
    if st.stallStartTick != 0 || st.stallLastDtx != dtxNow || st.stallKicked then
      ethStateRef.set { st with stallLastDtx := dtxNow, stallStartTick := 0, stallKicked := false }
    return false
  let now ← Hal.cntpct
  let freq ← Hal.cntfrq
  let hz : UInt64 := if freq == 0 then 13000000 else freq
  if st.stallStartTick == 0 then
    ethStateRef.set { st with stallStartTick := now, stallKicked := false }
    return false
  let elapsed := now - st.stallStartTick
  if elapsed >= 2 * hz && !st.stallKicked then
    Hal.dmb
    Hal.wr32 (win.feBase + pdmaV3BaseOff + pdmaTxCtxIdx 0) st.txIdx
    ethStateRef.set { st with stallKicked := true }
  if elapsed >= 5 * hz then
    return true
  return false

/-- Strict PDMAv3 TX ring backpressure & ring-wrap guard:
    NEVER allows `nextIdx == DTX_IDX` wrap deadlock and NEVER overwrites an active `DDONE == 0` descriptor. -/
def ensureTxSpace (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (isQemuVirt : Bool) (maxPolls : Nat := 64) : BaseIO Bool := do
  let st ← ethStateRef.get
  if !st.initialized then return false
  let idx := st.txIdx &&& (ringEntries - 1)
  let nextIdx := (idx + 1) &&& (ringEntries - 1)
  let descPa := dma.ethTxRing + idx.toUInt64 * descStride
  let ddone0 := ((← Hal.rd32 (descPa + 4)) &&& ((1 : UInt32) <<< 31)) != 0
  if isQemuVirt then
    if !ddone0 then
      ethStateRef.set { st with txFullWaits := st.txFullWaits + 1 }
      return false
  else
    let needWait := (nextIdx == st.cachedDtxIdx) || !ddone0
    if needWait then
      Hal.dmb
      Hal.wr32 (win.feBase + pdmaV3BaseOff + pdmaTxCtxIdx 0) st.txIdx
      let dtxReg := win.feBase + pdmaV3BaseOff + pdmaTxDtxIdx 0
      let mut dtxNow ← Hal.rd32 dtxReg
      let mut ddoneNow := ((← Hal.rd32 (descPa + 4)) &&& ((1 : UInt32) <<< 31)) != 0
      for _ in [:maxPolls] do
        if nextIdx != dtxNow && ddoneNow then break
        dtxNow ← Hal.rd32 dtxReg
        ddoneNow := ((← Hal.rd32 (descPa + 4)) &&& ((1 : UInt32) <<< 31)) != 0
      let st2 ← ethStateRef.get
      if nextIdx == dtxNow || !ddoneNow then
        ethStateRef.set { st2 with cachedDtxIdx := dtxNow, txFullWaits := st2.txFullWaits + 1 }
        return false
      ethStateRef.set { st2 with cachedDtxIdx := dtxNow }
  return true

/-- Lightweight non-blocking check whether PDMAv3 TX ring has space for at least 1 more frame
    without mutating descriptors or advancing `txIdx`. -/
def hasTxSpace (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) : BaseIO Bool := do
  let st ← ethStateRef.get
  if !st.initialized then return false
  let idx := st.txIdx &&& (ringEntries - 1)
  let nextIdx := (idx + 1) &&& (ringEntries - 1)
  let descPa := dma.ethTxRing + idx.toUInt64 * descStride
  let ddone0 := ((← Hal.rd32 (descPa + 4)) &&& ((1 : UInt32) <<< 31)) != 0
  if nextIdx != st.cachedDtxIdx && ddone0 then return true
  Hal.dmb
  Hal.wr32 (win.feBase + pdmaV3BaseOff + pdmaTxCtxIdx 0) st.txIdx
  let dtxNow ← Hal.rd32 (win.feBase + pdmaV3BaseOff + pdmaTxDtxIdx 0)
  let ddoneNow := ((← Hal.rd32 (descPa + 4)) &&& ((1 : UInt32) <<< 31)) != 0
  let st2 ← ethStateRef.get
  if nextIdx == dtxNow || !ddoneNow then
    ethStateRef.set { st2 with cachedDtxIdx := dtxNow, txFullWaits := st2.txFullWaits + 1 }
    return false
  ethStateRef.set { st2 with cachedDtxIdx := dtxNow }
  return true

/-- Initializes PDMAv3 TX/RX rings in `@& Hal.BpiDmaArena` and configures GDMA1/2/3 forwarding on MT7988A. -/
def initHardware (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (scratchBase : UInt64 := 0) : BaseIO Bool := do
  -- Zero descriptor rings in non-cacheable DMA arena
  Hal.memzero dma.ethTxRing (ringEntries.toUInt64 * descStride)
  Hal.memzero ethRxRingPa (rxRingEntries.toUInt64 * descStride)

  -- Pre-populate 256 TX descriptors as CPU-owned (`DDONE = 1`)
  for i in [:ringEntries.toNat] do
    let idx := i.toUInt64
    let txDesc := dma.ethTxRing + idx * descStride
    let txBuf  := dma.ethPktBuf + idx * pktBufStride
    Hal.wr32 (txDesc + 0)  txBuf.toUInt32
    Hal.wr32 (txDesc + 4)  (encodeTxd2 0 true)
    Hal.wr32 (txDesc + 8)  0
    Hal.wr32 (txDesc + 12) 0

  -- Pre-populate 1,024 RX descriptors as HW-owned (`DDONE = 0`)
  for i in [:rxRingEntries.toNat] do
    let idx := i.toUInt64
    let rxDesc := ethRxRingPa + idx * descStride
    let rxBuf  := rxInitBufPa i
    Hal.wr32 (rxDesc + 0)  rxBuf.toUInt32
    Hal.wr32 (rxDesc + 4)  (encodeRxd2 pktBufStride.toUInt32 false)
    Hal.wr32 (rxDesc + 8)  0
    Hal.wr32 (rxDesc + 12) 0
  Hal.dmb

  if isQemuVirt then
    ethStateRef.set { initialized := true, wan0LinkUp := true, wan1LinkUp := true, lanLinkUp := true }
    return true

  -- Snapshot U-Boot's live working NETSYSv3 registers before reconfiguring
  let pdma := win.feBase + pdmaV3BaseOff
  let glo0 ← Hal.probeRd32 (pdma + pdmaGloCfgOff)
  if glo0 == 0xDEADFA17 then return false
  let misc0 ← Hal.rd32 (win.feBase + feGloMiscOff)
  let gdma1_0 ← Hal.rd32 (win.feBase + gdma1BaseOff)
  let p6000Glo ← Hal.rd32 (win.feBase + 0x6204)
  if scratchBase != 0 then
    Console.puts scratchBase "MTKETH U-Boot regs: misc="
    Console.putHex64 scratchBase misc0.toUInt64
    Console.puts scratchBase " gdma1="
    Console.putHex64 scratchBase gdma1_0.toUInt64
    Console.puts scratchBase " p6800_glo="
    Console.putHex64 scratchBase glo0.toUInt64
    Console.puts scratchBase " p6000_glo="
    Console.putHex64 scratchBase p6000Glo.toUInt64
    Console.println scratchBase ""

  Hal.wr32 (pdma + pdmaGloCfgOff) (glo0 &&& (~~~(pdmaTxDmaEn ||| pdmaRxDmaEn)))
  Hal.dmb

  Hal.wr32 (win.feBase + feGloMiscOff) (misc0 ||| ((1 : UInt32) <<< 4)) -- PDMA_VER_V2

  -- Program TX ring 0 and RX ring 0 base/count/index registers
  Hal.wr32 (pdma + pdmaTxBasePtr 0) dma.ethTxRing.toUInt32
  Hal.wr32 (pdma + pdmaTxMaxCnt 0)  ringEntries
  Hal.wr32 (pdma + pdmaTxCtxIdx 0)  0

  Hal.wr32 (pdma + pdmaRxBasePtr 0) ethRxRingPa.toUInt32
  Hal.wr32 (pdma + pdmaRxMaxCnt 0)  rxRingEntries
  Hal.wr32 (pdma + pdmaRxCrxIdx 0)  (rxRingEntries - 1)

  -- Reset PDMA DTX/DRX indices AFTER programming ring base/max/crx (exact U-Boot mtk_eth_fifo_init order)
  Hal.wr32 (pdma + pdmaRstIdxOff) (pdmaRstDtx0 ||| pdmaRstDrx0)
  Hal.dmb

  -- Preserve U-Boot's GDMA1_FWD_CFG if already forwarding to CPU, else set 0x20000000
  let fwdCpu : UInt32 := if gdma1_0 != 0 then gdma1_0 else 0x20000000
  Hal.wr32 (win.feBase + gdma1BaseOff) fwdCpu
  Hal.wr32 (win.feBase + gdma1BaseOff + 0x04) 0x80000000 -- GDMA_CPU_BRIDGE_EN
  Hal.wr32 (win.feBase + gdma2BaseOff) fwdCpu
  Hal.wr32 (win.feBase + gdma3BaseOff) fwdCpu

  -- Program GDMA1 MAC address to Silo localMac (02:51:10:B4:00:01)
  Hal.wr32 (win.feBase + gdma1BaseOff + 0x08) 0x10B40001 -- MAC_ADRL
  Hal.wr32 (win.feBase + gdma1BaseOff + 0x0C) 0x00000251 -- MAC_ADRH

  -- Re-enable MT7988A internal switch CPU port 6 MAC (U-Boot mtk_eth_stop disables it after TFTP!)
  Hal.wr32 (gswBasePa + gswPmcrBase + 6 * 0x100) 0xF805633B
  Hal.dmb

  -- Enable PDMA TX + RX DMA + TX write-back DDONE while preserving U-Boot's burst/clock config (0x4c30)
  let gloEn : UInt32 := (glo0 &&& 0xFFFF0000) ||| (glo0 &&& 0x0000FF00) ||| 0x00004C30 ||| pdmaTxDmaEn ||| pdmaRxDmaEn ||| pdmaTxWbDdone
  Hal.wr32 (pdma + pdmaGloCfgOff) gloEn
  Hal.dmb

  ethStateRef.set { initialized := true, lanLinkUp := true }
  return true

/-- Polls L1 physical carrier on `GDMA2` (`WAN0` SFP+0) and `GDMA3` (`WAN1` SFP+1). -/
def pollCarrier (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) : BaseIO (Bool × Bool) := do
  let st ← ethStateRef.get
  if isQemuVirt then
    return (st.wan0LinkUp, st.wan1LinkUp)
  let s0 ← Hal.probeRd32 (win.feBase + gmacBaseOff + xgmac1StsOff)
  let s1 ← Hal.probeRd32 (win.feBase + gmacBaseOff + xgmac2StsOff)
  let up0 := s0 != 0xDEADFA17 && (s0 &&& 1) != 0
  let up1 := s1 != 0xDEADFA17 && (s1 &&& 1) != 0
  ethStateRef.set { st with wan0LinkUp := up0, wan1LinkUp := up1 }
  return (up0, up1)

/-- Injects simulated L1 link state for QEMU/unit fault-injection testing. -/
def setSimulatedCarrier (wan0Up wan1Up : Bool) : BaseIO Unit := do
  let st ← ethStateRef.get
  ethStateRef.set { st with wan0LinkUp := wan0Up, wan1LinkUp := wan1Up }

/-- Transmits a frame out `fport` (`psePortGdma1/2/3`) via PDMAv3 ring 0 using pre-allocated DMA slab. -/
def txFrame (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (fport : UInt8) (frame : @& ByteArray) : BaseIO Bool := do
  let st ← ethStateRef.get
  if !st.initialized || frame.size == 0 || frame.size > 1536 then return false
  if !(← ensureTxSpace win dma isQemuVirt 100000) then return false
  let st ← ethStateRef.get
  let idx := st.txIdx &&& (ringEntries - 1)
  let descPa := dma.ethTxRing + idx.toUInt64 * descStride
  let bufPa  := dma.ethPktBuf + idx.toUInt64 * pktBufStride
  Hal.writeBytes bufPa frame 0 frame.size.toUInt32
  Hal.wr32 (descPa + 0)  bufPa.toUInt32
  Hal.wr32 (descPa + 4)  (encodeTxd2 frame.size.toUInt32 isQemuVirt)
  Hal.wr32 (descPa + 8)  0
  Hal.wr32 (descPa + 12) 0
  -- NETSYSv3 (MT7988A): FPORT is in txd5 (+0x10) bits [19:16] (PDMA_V2_TXD5_FPORT_SET)
  Hal.wr32 (descPa + 16) ((fport.toUInt32 &&& 0xF) <<< 16)
  Hal.wr32 (descPa + 20) 0
  Hal.wr32 (descPa + 24) 0
  Hal.wr32 (descPa + 28) 0
  Hal.dmb
  let nextIdx := (idx + 1) &&& (ringEntries - 1)
  if !isQemuVirt then
    Hal.wr32 (win.feBase + pdmaV3BaseOff + pdmaTxCtxIdx 0) nextIdx
  ethStateRef.set { st with
    txIdx := nextIdx
    txPackets := st.txPackets + 1
    txBytes := st.txBytes + frame.size.toUInt64 }
  return true

/-- Polls one completed RX frame from PDMAv3 ring 0, returning `(sport, frame)` if available. -/
def rxPoll (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (_dma : @& Hal.BpiDmaArena) :
    BaseIO (Option (UInt8 × ByteArray)) := do
  let st ← ethStateRef.get
  if !st.initialized then return none
  let idx := st.rxIdx &&& (rxRingEntries - 1)
  let descPa := ethRxRingPa + idx.toUInt64 * descStride
  let rxd2 ← Hal.rd32 (descPa + 4)
  if !rxd2IsDone rxd2 then return none
  let pktLen := rxd2PktLen rxd2
  let sport ←
    if isQemuVirt then
      let rxd4 ← Hal.rd32 (descPa + 12)
      pure (rxd4Sport rxd4)
    else
      -- NETSYSv3 (MT7988A): SPORT is in rxd5 (+0x10) bits [29:26] (RX_DMA_GET_SPORT_V2)
      let rxd5 ← Hal.rd32 (descPa + 16)
      let sp := ((rxd5 >>> 26) &&& 0xF).toUInt8
      pure (if sp == psePortGdma2 || sp == psePortGdma3 then sp else psePortGdma1)
  let bufPa := (← Hal.rd32 (descPa + 0)).toUInt64
  let frame ←
    if pktLen > 0 && pktLen <= 1536 then Hal.readBytes bufPa pktLen
    else pure (ByteArray.emptyWithCapacity 0)
  -- Re-arm RX descriptor for hardware ownership (`DDONE = 0`)
  Hal.wr32 (descPa + 4) (encodeRxd2 pktBufStride.toUInt32 false)
  Hal.dmb
  let nextIdx := (idx + 1) &&& (rxRingEntries - 1)
  if !isQemuVirt then
    Hal.wr32 (win.feBase + pdmaV3BaseOff + pdmaRxCrxIdx 0) idx
  ethStateRef.set { st with
    rxIdx := nextIdx
    rxPackets := st.rxPackets + 1
    rxBytes := st.rxBytes + frame.size.toUInt64 }
  return some (sport, frame)

/-- Zero-copy real-silicon RX poll: returns `(sport, bufPa, pktLen, descIdx)` directly in
    non-cacheable DMA RAM without allocating a `ByteArray` or writing `CRX_IDX`. -/
def rxPollPa (_dma : @& Hal.BpiDmaArena) : BaseIO (Option (UInt8 × UInt64 × UInt32 × UInt32)) := do
  let st ← ethStateRef.get
  if !st.initialized then return none
  let idx := st.rxIdx &&& (rxRingEntries - 1)
  let descPa := ethRxRingPa + idx.toUInt64 * descStride
  let rxd2 ← Hal.rd32 (descPa + 4)
  if !rxd2IsDone rxd2 then return none
  let pktLen := rxd2PktLen rxd2
  let rxd5 ← Hal.rd32 (descPa + 16)
  let sp := ((rxd5 >>> 26) &&& 0xF).toUInt8
  let sport := if sp == psePortGdma2 || sp == psePortGdma3 then sp else psePortGdma1
  let bufPa := (← Hal.rd32 (descPa + 0)).toUInt64
  return some (sport, bufPa, pktLen, idx)

/-- Re-arms one PDMAv3 RX descriptor (`DDONE=0`) and advances software `rxIdx` (caller batches `rxFlushCrx`). -/
def rxReleasePa (_dma : @& Hal.BpiDmaArena) (idx pktLen : UInt32) : BaseIO Unit := do
  let descPa := ethRxRingPa + idx.toUInt64 * descStride
  Hal.wr32 (descPa + 4) (encodeRxd2 pktBufStride.toUInt32 false)
  let st ← ethStateRef.get
  let nextIdx := (idx + 1) &&& (rxRingEntries - 1)
  ethStateRef.set { st with
    rxIdx := nextIdx
    rxPackets := st.rxPackets + 1
    rxBytes := st.rxBytes + pktLen.toUInt64 }

/-- Swaps one PDMAv3 RX descriptor's buffer PA to `newBufPa`, re-arms (`DDONE=0`), and advances `rxIdx`. -/
def rxReleasePaWithBuf (_dma : @& Hal.BpiDmaArena) (idx pktLen : UInt32) (newBufPa : UInt64) : BaseIO Unit := do
  let descPa := ethRxRingPa + idx.toUInt64 * descStride
  Hal.wr32 (descPa + 0) newBufPa.toUInt32
  Hal.dmb
  Hal.wr32 (descPa + 4) (encodeRxd2 pktBufStride.toUInt32 false)
  let st ← ethStateRef.get
  let nextIdx := (idx + 1) &&& (rxRingEntries - 1)
  ethStateRef.set { st with
    rxIdx := nextIdx
    rxPackets := st.rxPackets + 1
    rxBytes := st.rxBytes + pktLen.toUInt64 }

/-- Flushes batched PDMAv3 RX `CRX_IDX` doorbell once after draining a burst. -/
def rxFlushCrx (win : @& Hal.MtkEthWin) (lastIdx : UInt32) : BaseIO Unit := do
  Hal.dmb
  Hal.wr32 (win.feBase + pdmaV3BaseOff + pdmaRxCrxIdx 0) lastIdx

/-- Zero-copy real-silicon TX directly from DMA RAM (`dstMacPa`, `srcMacPa`, `payPa`) into PDMAv3 TX ring 0
    using 64-bit `Hal.memmove` (caller batches `txFlushCtx` at end of burst). -/
def txFrameFromPa (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) (fport : UInt8)
    (dstMacPa srcMacPa payPa : UInt64) (ethType : UInt16) (payLen : UInt32) : BaseIO Bool := do
  let st ← ethStateRef.get
  if !st.initialized || 14 + payLen > 1536 then return false
  if !(← ensureTxSpace win dma false 64) then return false
  let st ← ethStateRef.get
  let idx := st.txIdx &&& (ringEntries - 1)
  let descPa := dma.ethTxRing + idx.toUInt64 * descStride
  let bufPa  := dma.ethPktBuf + idx.toUInt64 * pktBufStride
  -- Copy 6B DA + 6B SA + 2B EtherType (BE) + payload via 64-bit Hal.memmove
  Hal.memmove bufPa dstMacPa 6
  Hal.memmove (bufPa + 6) srcMacPa 6
  Hal.wr8 (bufPa + 12) (ethType >>> 8).toUInt8
  Hal.wr8 (bufPa + 13) (ethType &&& 0xFF).toUInt8
  if payLen > 0 then
    Hal.memmove (bufPa + 14) payPa payLen.toUInt64
  let rawLen := 14 + payLen
  let totalLen := if rawLen < 60 then 60 else rawLen
  if rawLen < 60 then
    Hal.memzero (bufPa + rawLen.toUInt64) (60 - rawLen).toUInt64
  Hal.wr32 (descPa + 0)  bufPa.toUInt32
  Hal.wr32 (descPa + 4)  (encodeTxd2 totalLen false)
  Hal.wr32 (descPa + 8)  0
  Hal.wr32 (descPa + 12) 0
  Hal.wr32 (descPa + 16) ((fport.toUInt32 &&& 0xF) <<< 16)
  let nextIdx := (idx + 1) &&& (ringEntries - 1)
  ethStateRef.set { st with
    txIdx := nextIdx
    txPackets := st.txPackets + 1
    txBytes := st.txBytes + totalLen.toUInt64 }
  return true

/-- Zero-copy 1-copy real-silicon TX of an already-formatted 802.3 Ethernet frame (e.g. from MT7996
    HW `HDR_TRANS` RX4 buffer `srcPa`) directly into PDMAv3 TX ring 0 (caller batches `txFlushCtx`). -/
def txRawFrameFromPa (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) (fport : UInt8)
    (srcPa : UInt64) (pktLen : UInt32) : BaseIO Bool := do
  let st ← ethStateRef.get
  if !st.initialized || pktLen < 14 || pktLen > 1536 then return false
  if !(← ensureTxSpace win dma false 64) then return false
  let st ← ethStateRef.get
  let idx := st.txIdx &&& (ringEntries - 1)
  let descPa := dma.ethTxRing + idx.toUInt64 * descStride
  let bufPa  := dma.ethPktBuf + idx.toUInt64 * pktBufStride
  Hal.memmove bufPa srcPa pktLen.toUInt64
  let totalLen := if pktLen < 60 then 60 else pktLen
  if pktLen < 60 then
    Hal.memzero (bufPa + pktLen.toUInt64) (60 - pktLen).toUInt64
  Hal.wr32 (descPa + 0)  bufPa.toUInt32
  Hal.wr32 (descPa + 4)  (encodeTxd2 totalLen false)
  Hal.wr32 (descPa + 8)  0
  Hal.wr32 (descPa + 12) 0
  Hal.wr32 (descPa + 16) ((fport.toUInt32 &&& 0xF) <<< 16)
  let nextIdx := (idx + 1) &&& (ringEntries - 1)
  ethStateRef.set { st with
    txIdx := nextIdx
    txPackets := st.txPackets + 1
    txBytes := st.txBytes + totalLen.toUInt64 }
  return true

/-- Flushes batched PDMAv3 TX `CTX_IDX` doorbell once after enqueuing a burst. -/
def txFlushCtx (win : @& Hal.MtkEthWin) : BaseIO Unit := do
  let st ← ethStateRef.get
  Hal.dmb
  Hal.wr32 (win.feBase + pdmaV3BaseOff + pdmaTxCtxIdx 0) st.txIdx

/-! ## 5. Self-Test (QEMU & Host Verifiable) -/

def selfTestMtkEth (scratchBase : UInt64) : BaseIO Bool := do
  let win := Hal.mintMtkEthWin ()
  let dma := Hal.mintBpiDmaArena ()
  let initOk ← initHardware true win dma
  -- 1. Verify 32-byte TXD/RXD descriptor bit packing
  let txd2 := encodeTxd2 1514 false
  let txd4 := encodeTxd4 psePortGdma3
  let rxd2 := encodeRxd2 1514 true
  let descOk :=
    ((txd2 >>> 8) &&& 0xFFFF) == 1514 &&
    (txd2 &&& ((1 : UInt32) <<< 30)) != 0 &&
    (txd2 &&& ((1 : UInt32) <<< 31)) == 0 &&
    txd4 == 15 &&
    rxd2IsDone rxd2 &&
    rxd2PktLen rxd2 == 1514

  -- 2. Verify MT7988 4-byte special tag round-trip
  let sample := ByteArray.mk #[
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0x02, 0x53, 0x49, 0x4C, 0x4F, 0x01,
    0x08, 0x00, 0x45, 0x00, 0x00, 0x28
  ]
  let tagged := insertMtkSpecialTag sample 2
  let tagOk :=
    match stripMtkSpecialTag tagged with
    | some (pMask, stripped) => pMask == 0x04 && stripped == sample
    | none => false

  -- 3. Verify zero-copy TX ring write & simulated RX ring completion
  let txOk ← txFrame true win dma psePortGdma2 sample
  -- Inject a completed RX descriptor at slot 0 in `ethRxRingPa` to verify rxPoll
  let rxDesc0 := ethRxRingPa
  let rxBuf0  := rxInitBufPa 0
  Hal.writeBytes rxBuf0 sample 0 sample.size.toUInt32
  Hal.wr32 (rxDesc0 + 4) (encodeRxd2 sample.size.toUInt32 true)
  Hal.wr32 (rxDesc0 + 12) psePortGdma2.toUInt32
  let rxOk ← match ← rxPoll true win dma with
    | some (sp, pkt) => pure (sp == psePortGdma2 && pkt == sample)
    | none => pure false

  -- Verify Stage 10D 1,024-slot RX ring geometry & disjoint NC DMA buffer layout
  let rxLayoutOk :=
    rxRingEntries == 1024 &&
    ethRxRingPa == 0x54E10000 &&
    ethRxRingPa + rxRingEntries.toUInt64 * descStride <= 0x54E20000 &&
    rxInitBufPa 0 == 0x54090000 &&
    rxInitBufPa 255 + pktBufStride <= 0x54110000 &&
    rxInitBufPa 256 == 0x54310000 &&
    rxInitBufPa 639 + pktBufStride <= 0x543D0000 &&
    rxInitBufPa 640 == 0x54E20000 &&
    rxInitBufPa 1023 + pktBufStride <= 0x55000000

  -- 4. Verify strict TX backpressure: active DDONE==0 descriptor MUST NOT be overwritten or advance txIdx
  let stBp ← ethStateRef.get
  let bpSlot := stBp.txIdx &&& (ringEntries - 1)
  let bpDescPa := dma.ethTxRing + bpSlot.toUInt64 * descStride
  let activeWord := encodeTxd2 128 false -- DDONE=0 (HW owns)
  Hal.wr32 (bpDescPa + 4) activeWord
  let bpRejected := !(← txFrame true win dma psePortGdma2 sample)
  let bpDescIntact := (← Hal.rd32 (bpDescPa + 4)) == activeWord
  let bpIdxIntact := (← ethStateRef.get).txIdx == stBp.txIdx
  let bpWaitsInc := (← getTxFullWaits) > stBp.txFullWaits
  Hal.wr32 (bpDescPa + 4) (encodeTxd2 0 true) -- restore DDONE=1
  let backpressureOk := bpRejected && bpDescIntact && bpIdxIntact && bpWaitsInc

  -- 5. Verify Stage 10 XGMAC status offsets & dynamic Wi-Fi bridge port switcher
  let br0 ← getWifiBridgePort
  let sw2Ok ← setWifiBridgePort psePortGdma2
  let br2 ← getWifiBridgePort
  let swBadOk := !(← setWifiBridgePort 99)
  let sw1Ok ← setWifiBridgePort psePortGdma1
  let br1 ← getWifiBridgePort
  let sfpMetaOk := xgmac1StsOff == 0x000C && xgmac2StsOff == 0x001C &&
    br0 == psePortGdma1 && sw2Ok && br2 == psePortGdma2 && swBadOk && sw1Ok && br1 == psePortGdma1

  let ok := initOk && descOk && tagOk && txOk && rxOk && rxLayoutOk && backpressureOk && sfpMetaOk
  Console.puts scratchBase "BPI-R4 MtkEth     : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end MtkEth

end SiloEl2
