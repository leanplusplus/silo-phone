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
def gpioBasePa      : UInt64 := 0x1001F000
def gpioModeBaseOff : UInt64 := 0x300
def gpioTpbank0Off  : UInt64 := 0x6F0 -- RG_GPIO_MISC_TPBANK0, bits [11:8] = LED_A..LED_D bootstrap

-- MT7988A built-in GbE PHY Clause 45 LED registers (`MDIO_MMD_VEND2`)
def phyMmdVend2         : UInt32 := 0x1F
def phyLed0OnCtrlReg    : UInt16 := 0x0024
def phyLed0BlinkCtrlReg : UInt16 := 0x0025
def phyLed1OnCtrlReg    : UInt16 := 0x0026
def phyLed1BlinkCtrlReg : UInt16 := 0x0027
def phyLed0BlinkAll     : UInt16 := 0x003F -- 1000TX|1000RX|100TX|100RX|10TX|10RX

/-- Computes `(regOff, shift)` inside MT7988A `pinctrl` (`0x1001F000`) for GPIO pin `pin` mode mux. -/
@[inline] def gpioModeRegShift (pin : UInt32) : UInt64 × UInt32 :=
  (gpioModeBaseOff + (pin / 8).toUInt64 * 0x10, (pin % 8) * 4)

/-- Atomically sets the 4-bit pinmux function (`0` = GPIO) for MT7988A GPIO `pin`. -/
def gpioSetMode (pin func : UInt32) : BaseIO Unit := do
  let (regOff, shift) := gpioModeRegShift pin
  Hal.wr32 (gpioBasePa + regOff + 0x08) ((0xF : UInt32) <<< shift) -- CLR
  let f := func &&& 0xF
  if f != 0 then
    Hal.wr32 (gpioBasePa + regOff + 0x04) (f <<< shift) -- SET
  Hal.dmb

/-- Reads the 4-bit pinmux function for MT7988A GPIO `pin`. -/
def gpioGetMode (pin : UInt32) : BaseIO UInt32 := do
  let (regOff, shift) := gpioModeRegShift pin
  let v ← Hal.probeRd32 (gpioBasePa + regOff)
  return (v >>> shift) &&& 0xF

/-- Reads the direction bit (`0` = input, `1` = output) for MT7988A GPIO `pin`. -/
def gpioReadDir (pin : UInt32) : BaseIO UInt32 := do
  let bank : UInt64 := (pin / 32).toUInt64
  let bit  : UInt32 := pin % 32
  let v ← Hal.probeRd32 (gpioBasePa + bank * 0x10)
  return (v >>> bit) &&& 1

/-- Reads the latched output bit (`DOUT`) for MT7988A GPIO `pin`. -/
def gpioReadOut (pin : UInt32) : BaseIO UInt32 := do
  let bank : UInt64 := (pin / 32).toUInt64
  let bit  : UInt32 := pin % 32
  let v ← Hal.probeRd32 (gpioBasePa + 0x100 + bank * 0x10)
  return (v >>> bit) &&& 1

/-- Encodes a `MT7531_PHY_IAC` (`0x1502701C`) MDIO transaction command word.
    `isC22`: `true` = Clause 22 (`ST=1`), `false` = Clause 45 (`ST=0`).
    `cmd`: `0` = C45 ADDR, `1` = WRITE, `2` = READ. -/
@[inline] def encodeGswMdioCmd (isC22 : Bool) (cmd : UInt32) (phyAddr regOrDev : UInt32) (data : UInt16) : UInt32 :=
  (0x80000000 : UInt32) |||
  ((if isC22 then (1 : UInt32) else 0) <<< 16) |||
  ((cmd &&& 0x3) <<< 18) |||
  ((phyAddr &&& 0x1F) <<< 20) |||
  ((regOrDev &&& 0x1F) <<< 25) |||
  data.toUInt32

/-- Returns `MTK_PHY_LED_ON_POLARITY` (`BIT(14)`) for MT7988A GbE PHY `port` (`0..3`)
    matching Linux `mt7988_phy_led_get_polarity`: `polarities = ~boottrap` (`BIT(14)=1` is active-HIGH). -/
@[inline] def mt7988PhyLed0PolarityBit (boottrap port : UInt32) : UInt16 :=
  if (((~~~boottrap) >>> (port &&& 3)) &&& 1) != 0 then 0x4000 else 0

/-- Computes updated `MTK_PHY_LED0_ON_CTRL` (`MMD 0x1F reg 0x24`): preserves reserved upper bits,
    clears polarity/on-mask (`0x407F`), enables LED0 (`BIT(15)`), sets bootstrap polarity, and turns ON
    for 10/100/1000 Mbps link (`0x0007`). -/
@[inline] def mt7988PhyLed0OnCtrl (oldVal : UInt16) (boottrap port : UInt32) : UInt16 :=
  (oldVal &&& (~~~(0x407F : UInt16))) ||| 0x8000 ||| mt7988PhyLed0PolarityBit boottrap port ||| 0x0007

/-- Sets the BPI-R4 physical Blue (GPIO 63) and Green (GPIO 79) LEDs directly via MT7988A pinctrl MMIO. -/
def setBpiLeds (isQemuVirt : Bool) (greenOn blueOn : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  -- Configure GPIO 63 (bank 1 bit 31) and GPIO 79 (bank 2 bit 15) as outputs
  let _ ← Hal.probeRd32 (gpioBasePa + 0x010)
  Hal.wr32 (gpioBasePa + 0x014) 0x80000000 -- DIR1_SET (GPIO 63 = blue)
  Hal.wr32 (gpioBasePa + 0x024) 0x00008000 -- DIR2_SET (GPIO 79 = green)
  Hal.wr32 (gpioBasePa + (if blueOn  then 0x114 else 0x118)) 0x80000000
  Hal.wr32 (gpioBasePa + (if greenOn then 0x124 else 0x128)) 0x00008000

/-- Polls `MT7531_PHY_IAC` until `PHY_ACS_ST` (bit 31) clears (bounded to 4000 iterations). -/
private def gswMdioWaitReady : BaseIO UInt32 := do
  let mut v : UInt32 := 0x80000000
  for _ in [:4000] do
    v ← Hal.rd32 (gswBasePa + gswPhyIacOff)
    if (v &&& 0x80000000) == 0 then break
  return v

/-- Reads an internal MT7988A GbE switch PHY Clause 22 register via `MT7531_PHY_IAC` (`0x1502701C`). -/
private def gswMdioC22Read (phyAddr reg : UInt32) : BaseIO UInt16 := do
  let _ ← gswMdioWaitReady
  Hal.wr32 (gswBasePa + gswPhyIacOff) (encodeGswMdioCmd true 2 phyAddr reg 0)
  let v ← gswMdioWaitReady
  return (v &&& 0xFFFF).toUInt16

/-- Writes an internal MT7988A GbE switch PHY Clause 22 register via `MT7531_PHY_IAC` (`0x1502701C`). -/
private def gswMdioWrite (phyAddr reg : UInt32) (val : UInt16) : BaseIO Unit := do
  let _ ← gswMdioWaitReady
  Hal.wr32 (gswBasePa + gswPhyIacOff) (encodeGswMdioCmd true 1 phyAddr reg val)
  let _ ← gswMdioWaitReady

/-- Reads an internal MT7988A GbE switch PHY Clause 45 MMD register via `MT7531_PHY_IAC` (`0x1502701C`). -/
private def gswMdioC45Read (phyAddr devad : UInt32) (regnum : UInt16) : BaseIO UInt16 := do
  let _ ← gswMdioWaitReady
  Hal.wr32 (gswBasePa + gswPhyIacOff) (encodeGswMdioCmd false 0 phyAddr devad regnum)
  let _ ← gswMdioWaitReady
  Hal.wr32 (gswBasePa + gswPhyIacOff) (encodeGswMdioCmd false 2 phyAddr devad 0)
  let v ← gswMdioWaitReady
  return (v &&& 0xFFFF).toUInt16

/-- Writes an internal MT7988A GbE switch PHY Clause 45 MMD register via `MT7531_PHY_IAC` (`0x1502701C`). -/
private def gswMdioC45Write (phyAddr devad : UInt32) (regnum data : UInt16) : BaseIO Unit := do
  let _ ← gswMdioWaitReady
  Hal.wr32 (gswBasePa + gswPhyIacOff) (encodeGswMdioCmd false 0 phyAddr devad regnum)
  let _ ← gswMdioWaitReady
  Hal.wr32 (gswBasePa + gswPhyIacOff) (encodeGswMdioCmd false 1 phyAddr devad data)
  let _ ← gswMdioWaitReady

/-- Initializes BPI-R4 board LED pinmux (`GPIO 63, 79 -> mode 0`), programs all 4 internal MT7988A
    GbE PHYs (`MMD 0x1F` `LED0_ON_CTRL`/`LED0_BLINK_CTRL`) using `TPBANK0` bootstrap polarity,
    and only then switches `GPIO 64..67` (`gbe0_led0..gbe3_led0`) to mux `func = 1` (`led`).
    Preserves U-Boot's already-configured 10G internal CPU port 6 & switch forwarding state. -/
def initInternalSwitch (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  let probe ← Hal.probeRd32 (gswBasePa + gswPhyIacOff)
  if probe == 0xDEADFA17 then return ()
  -- Ensure board status LEDs (Blue=63, Green=79) are muxed to GPIO mode 0
  gpioSetMode 63 0
  gpioSetMode 79 0
  -- Read bootstrap pin polarity from RG_GPIO_MISC_TPBANK0 (bits [11:8])
  let tpbank0 ← Hal.probeRd32 (gpioBasePa + gpioTpbank0Off)
  let boottrap := (tpbank0 >>> 8) &&& 0xF
  -- Program LED0 ON (10/100/1000M link + bootstrap polarity) & BLINK (10/100/1000M TX/RX) on PHYs 0..3
  for p in [:4] do
    let oldOn ← gswMdioC45Read p.toUInt32 phyMmdVend2 phyLed0OnCtrlReg
    let newOn := mt7988PhyLed0OnCtrl oldOn boottrap p.toUInt32
    gswMdioC45Write p.toUInt32 phyMmdVend2 phyLed0OnCtrlReg newOn
    gswMdioC45Write p.toUInt32 phyMmdVend2 phyLed0BlinkCtrlReg phyLed0BlinkAll
  -- Switch gbe0_led0..gbe3_led0 (GPIO 64..67) to hardware LED mux func 1 ONLY after polarity setup
  for pin in #[64, 65, 66, 67] do
    gpioSetMode pin 1

/-! ## 1b. BPI-R4 / MT7531 Port-Split Layout (2 WAN / 4 LAN) -/

/-- Logical forwarding role for a physical BPI-R4 Ethernet port. -/
inductive PortRole where
  | wan
  | lan
  deriving BEq, DecidableEq, Inhabited, Repr

/-- Locked BPI-R4 Ethernet port-role and VLAN partition:
    - 2 WAN (`wanVid = 2`): `SFP1` (`gmac2`/`GDMA3`, 10G) + MT7531 RJ45 `port 0` (1G)
    - 4 LAN (`lanVid = 1`): `SFP2` (`gmac1`/`GDMA2`, 10G) + MT7531 RJ45 `ports 1..3` (1G) -/
structure BpiPortMap where
  sfp1   : PortRole := .wan -- gmac2 / GDMA3 (`psePortGdma3 = 15`)
  sfp2   : PortRole := .lan -- gmac1 / GDMA2 (`psePortGdma2 = 2`)
  rj45_0 : PortRole := .wan -- MT7531 port 0
  rj45_1 : PortRole := .lan -- MT7531 port 1
  rj45_2 : PortRole := .lan -- MT7531 port 2
  rj45_3 : PortRole := .lan -- MT7531 port 3
  wanVid : UInt16   := 2
  lanVid : UInt16   := 1
  deriving BEq, Inhabited, Repr

def defaultBpiPortMap : BpiPortMap := {}

/-- Returns `true` iff WAN and LAN VLAN IDs are valid IEEE 802.1Q IDs (`1..4094`) and disjoint. -/
@[inline] def validPortSplitVlans (pm : BpiPortMap) : Bool :=
  pm.wanVid >= 1 && pm.wanVid <= 4094 &&
  pm.lanVid >= 1 && pm.lanVid <= 4094 &&
  pm.wanVid != pm.lanVid

/-- Classifies a frame arriving from `(psePort, switchPort)` as `.wan` or `.lan`.
    `psePortGdma3` (15) = `SFP1`, `psePortGdma2` (2) = `SFP2`, `psePortGdma1` (1) = MT7531 RJ45 `0..3`. -/
@[inline] def classifyPort (pm : BpiPortMap) (psePort : UInt8) (switchPort : UInt8 := 0) : PortRole :=
  if psePort == 15 then pm.sfp1
  else if psePort == 2 then pm.sfp2
  else match switchPort &&& 0x3 with
    | 0 => pm.rj45_0
    | 1 => pm.rj45_1
    | 2 => pm.rj45_2
    | _ => pm.rj45_3

/-- Returns the IEEE 802.1Q PVID assigned to MT7531 RJ45 `port` (`0..3`). -/
@[inline] def mt7531PortPvid (pm : BpiPortMap) (port : UInt8) : UInt16 :=
  match classifyPort pm 1 port with
  | .wan => pm.wanVid
  | .lan => pm.lanVid

/-- Computes the MT7531 `PCR_P(port)` `PORT_MATRIX` bitmask (bits `[7:0]`): CPU port 6 (`0x40`) plus
    every peer RJ45 port (`0..3`) sharing the same `PortRole`, excluding `port` itself. -/
def mt7531PortMatrix (pm : BpiPortMap) (port : UInt8) : UInt32 :=
  let p := port &&& 0x3
  let role := classifyPort pm 1 p
  let m0 : UInt32 := if pm.rj45_0 == role then (1 : UInt32) <<< 0 else 0
  let m1 : UInt32 := if pm.rj45_1 == role then (1 : UInt32) <<< 1 else 0
  let m2 : UInt32 := if pm.rj45_2 == role then (1 : UInt32) <<< 2 else 0
  let m3 : UInt32 := if pm.rj45_3 == role then (1 : UInt32) <<< 3 else 0
  ((m0 ||| m1 ||| m2 ||| m3 ||| ((1 : UInt32) <<< 6)) &&& (~~~((1 : UInt32) <<< p.toUInt32)))

/-- Safely programs MT7531 `PCR_P(0..3)` port-isolation matrices (`gswPcrBase + p * 0x100`, bits `[23:16]`)
    without touching `GDMA1`/`GDMA2`/`GDMA3`, CPU port 6 MAC (`gswPmcrBase`), QDMA, or `eth_sram`. -/
def initPortSplitConfig (isQemuVirt : Bool) (pm : BpiPortMap := defaultBpiPortMap) : BaseIO Bool := do
  if !validPortSplitVlans pm then return false
  if isQemuVirt then return true
  let probe ← Hal.probeRd32 (gswBasePa + gswPcrBase)
  if probe == 0xDEADFA17 then return false
  for p in [:4] do
    let reg := gswBasePa + gswPcrBase + p.toUInt64 * 0x100
    let cur ← Hal.rd32 reg
    let mat := mt7531PortMatrix pm p.toUInt8
    let next : UInt32 := (cur &&& (0xFF00FFFF : UInt32)) ||| ((mat &&& (0xFF : UInt32)) <<< 16)
    Hal.wr32 reg next
  Hal.dmb
  return true

-- PSE destination ports for GDMA / PPE / WED
def psePortPdma   : UInt8 := 0
def psePortGdma1  : UInt8 := 1  -- LAN 4x 1GbE switch
def psePortGdma2  : UInt8 := 2  -- 10G SFP+0 (WAN0)
def psePortWdma0  : UInt8 := 8  -- WED0 -> MT7996 Wi-Fi 7
def psePortWdma1  : UInt8 := 9  -- WED1 -> MT7996 Wi-Fi 7
def psePortGdma3  : UInt8 := 15 -- 10G SFP+1 (WAN1 / 20G trunk)

initialize wifiBridgePortRef : IO.Ref UInt8 ← IO.mkRef psePortGdma1
initialize wifiBridgePinnedRef : IO.Ref Bool ← IO.mkRef false

/-- Returns the currently active Ethernet PSE port bridged to Wi-Fi 7 (`1`=GDMA1 RJ45, `2`=GDMA2 SFP2 LAN, `15`=GDMA3 SFP1 WAN). -/
def getWifiBridgePort : BaseIO UInt8 := wifiBridgePortRef.get

/-- Switches the Ethernet PSE port bridged to Wi-Fi 7 (accepts only `1`, `2`, or `15`).
    When `manual = true`, pins the port so periodic auto-selection will not override it. -/
def setWifiBridgePort (p : UInt8) (manual : Bool := false) : BaseIO Bool := do
  if p == psePortGdma1 || p == psePortGdma2 || p == psePortGdma3 then
    wifiBridgePortRef.set p
    if manual then wifiBridgePinnedRef.set true
    return true
  return false

/-- Re-enables automatic SFP+/RJ45 bridge port selection. -/
def setWifiBridgeAuto : BaseIO Unit :=
  wifiBridgePinnedRef.set false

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

/-- Pure uplink priority selector: prefers live 10G `SFP1` (`15`), then `SFP2` (`2`), else `GDMA1` RJ45 (`1`). -/
@[inline] def selectBridgePort (sfp1Up sfp2Up : Bool) : UInt8 :=
  if sfp1Up then psePortGdma3
  else if sfp2Up then psePortGdma2
  else psePortGdma1

/-- Auto-selects the active Wi-Fi 7 bridge Ethernet port from live SFP+ `MOD_DEF0`/`LOS` GPIOs
    (unless manually pinned via `setWifiBridgePort _ true`). -/
def autoSelectWifiBridgePort (isQemuVirt : Bool) : BaseIO UInt8 := do
  if isQemuVirt then return psePortGdma1
  if ← wifiBridgePinnedRef.get then
    return (← wifiBridgePortRef.get)
  let s1Mod ← gpioReadPin 82
  let s1Los ← gpioReadPin 54
  let s2Mod ← gpioReadPin 83
  let s2Los ← gpioReadPin 2
  let chosen := selectBridgePort (s1Mod == 0 && s1Los == 0) (s2Mod == 0 && s2Los == 0)
  let _ ← setWifiBridgePort chosen false
  return chosen

/-- Drives one MT7988A GPIO pin as output (`high = true -> 1`, `false -> 0`) glitch-free. -/
def gpioDriveOut (pin : UInt32) (high : Bool) : BaseIO Unit := do
  gpioSetMode pin 0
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

private def hex16Eth (v : UInt16) : String :=
  let u := v.toUInt32
  String.ofList [
    hexNibEth (u >>> 12), hexNibEth (u >>> 8), hexNibEth (u >>> 4), hexNibEth u
  ]

private def hex32Eth (v : UInt32) : String :=
  String.ofList [
    hexNibEth (v >>> 28), hexNibEth (v >>> 24), hexNibEth (v >>> 20), hexNibEth (v >>> 16),
    hexNibEth (v >>> 12), hexNibEth (v >>> 8),  hexNibEth (v >>> 4),  hexNibEth v
  ]

/-- Queries board GPIO status LEDs, `gbe0..3_led0` pinmux, `TPBANK0` bootstrap, and MT7988A PHY LED regs. -/
def ledStatus (isQemuVirt : Bool) : BaseIO String := do
  if isQemuVirt then
    return "LED STATUS qemu"
  let bM ← gpioGetMode 63
  let bD ← gpioReadDir 63
  let bO ← gpioReadOut 63
  let gM ← gpioGetMode 79
  let gD ← gpioReadDir 79
  let gO ← gpioReadOut 79
  let tpbank0 ← Hal.probeRd32 (gpioBasePa + gpioTpbank0Off)
  let boottrap := (tpbank0 >>> 8) &&& 0xF
  let m64 ← gpioGetMode 64
  let m65 ← gpioGetMode 65
  let m66 ← gpioGetMode 66
  let m67 ← gpioGetMode 67
  let mut phys := ""
  for p in [:4] do
    let bmsr ← gswMdioC22Read p.toUInt32 1
    let on ← gswMdioC45Read p.toUInt32 phyMmdVend2 phyLed0OnCtrlReg
    let blk ← gswMdioC45Read p.toUInt32 phyMmdVend2 phyLed0BlinkCtrlReg
    phys := phys ++ " p" ++ Nat.repr p ++ "=b:0x" ++ hex16Eth bmsr ++
      ",on:0x" ++ hex16Eth on ++ ",blk:0x" ++ hex16Eth blk
  return "LED STATUS blu63=m:" ++ Nat.repr bM.toNat ++ ",d:" ++ Nat.repr bD.toNat ++ ",o:" ++ Nat.repr bO.toNat ++
    " grn79=m:" ++ Nat.repr gM.toNat ++ ",d:" ++ Nat.repr gD.toNat ++ ",o:" ++ Nat.repr gO.toNat ++
    " tpbank0=0x" ++ hex32Eth tpbank0 ++
    " boottrap=0x" ++ String.ofList [hexNibEth boottrap] ++
    " gbe_mux=" ++ Nat.repr m64.toNat ++ "," ++ Nat.repr m65.toNat ++ "," ++
      Nat.repr m66.toNat ++ "," ++ Nat.repr m67.toNat ++ phys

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
def initSfp10g (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (gmacId : UInt8)
    (macBytes : @& ByteArray := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x01])
    (enablePll : Bool := true) : BaseIO String := do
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

  -- 2. `mtk_xfi_pll_enable` (skip when bringing up the second port immediately after the first)
  if enablePll then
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
  let macLo : UInt32 :=
    if macBytes.size >= 6 then
      ((macBytes.get! 2).toUInt32 <<< 24) ||| ((macBytes.get! 3).toUInt32 <<< 16) |||
      ((macBytes.get! 4).toUInt32 <<< 8) ||| (macBytes.get! 5).toUInt32
    else 0x10B40001
  let macHi : UInt32 :=
    if macBytes.size >= 6 then
      ((macBytes.get! 0).toUInt32 <<< 8) ||| (macBytes.get! 1).toUInt32
    else 0x00000251
  Hal.wr32 (win.feBase + gdmaOff + 0x08) macLo -- MAC_ADRL
  Hal.wr32 (win.feBase + gdmaOff + 0x0C) macHi -- MAC_ADRH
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

/-- Brings up both 10GBASE-R SFP+ cages at boot (`gmac1`/SFP2 enabling shared XFI PLL once, then `gmac2`/SFP1). -/
def initAllSfp10g (isQemuVirt : Bool) (win : @& Hal.MtkEthWin)
    (macBytes : @& ByteArray := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x01]) : BaseIO Unit := do
  if isQemuVirt then return ()
  let _ ← initSfp10g false win 1 macBytes true  -- SFP2 LAN (gmac1 / GDMA2) + XFI PLL once
  let _ ← initSfp10g false win 2 macBytes false -- SFP1 WAN (gmac2 / GDMA3)
  pure ()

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

/-- 5-second PDMAv3 TX-stall detector: kicks `CTX_IDX` at 2s if `txIdx != DTX_IDX` or active slot
    has `DDONE == 0` with unchanged `DTX_IDX`, and returns `true` at 5s so `Core.lean` can trigger
    an unattended TOPRGU self-heal reboot. -/
def checkTxStalled (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) : BaseIO Bool := do
  let st ← ethStateRef.get
  if isQemuVirt || !st.initialized then return false
  let dtxNow ← Hal.rd32 (win.feBase + pdmaV3BaseOff + pdmaTxDtxIdx 0)
  let slotIdx := st.txIdx &&& (ringEntries - 1)
  let slotDone := ((← Hal.rd32 (dma.ethTxRing + slotIdx.toUInt64 * descStride + 4)) &&& ((1 : UInt32) <<< 31)) != 0
  if (st.txIdx == dtxNow && slotDone) || dtxNow != st.stallLastDtx then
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
    (scratchBase : UInt64 := 0)
    (macBytes : @& ByteArray := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x01]) : BaseIO Bool := do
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

  -- Program GDMA1 MAC address to configured node MAC (default Silo localMac 02:51:10:B4:00:01)
  let macLo : UInt32 :=
    if macBytes.size >= 6 then
      ((macBytes.get! 2).toUInt32 <<< 24) ||| ((macBytes.get! 3).toUInt32 <<< 16) |||
      ((macBytes.get! 4).toUInt32 <<< 8) ||| (macBytes.get! 5).toUInt32
    else 0x10B40001
  let macHi : UInt32 :=
    if macBytes.size >= 6 then
      ((macBytes.get! 0).toUInt32 <<< 8) ||| (macBytes.get! 1).toUInt32
    else 0x00000251
  Hal.wr32 (win.feBase + gdma1BaseOff + 0x08) macLo -- MAC_ADRL
  Hal.wr32 (win.feBase + gdma1BaseOff + 0x0C) macHi -- MAC_ADRH

  -- Re-enable MT7988A internal switch CPU port 6 MAC (U-Boot mtk_eth_stop disables it after TFTP!)
  Hal.wr32 (gswBasePa + gswPmcrBase + 6 * 0x100) 0xF805633B
  Hal.dmb

  -- Enable PDMA TX + RX DMA + TX write-back DDONE + MTK_RX_BT_32DWORDS(0x1800) | MTK_MULTI_EN(0x0400)
  let gloEn : UInt32 := (glo0 &&& 0xFFFF0000) ||| (glo0 &&& 0x0000FF00) ||| 0x00005C30 ||| pdmaTxDmaEn ||| pdmaRxDmaEn ||| pdmaTxWbDdone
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

/-- Fetches `(initialized, rxIdx)` once at the start of an Ethernet RX burst. -/
@[inline] def getRxBurstState : BaseIO (Bool × UInt32) := do
  let st ← ethStateRef.get
  return (st.initialized, st.rxIdx)

/-- Zero-copy real-silicon RX poll at caller-tracked `idx` (zero `ethStateRef` read/write per packet!). -/
def rxPollPaAt (idxRaw : UInt32) : BaseIO (Option (UInt8 × UInt64 × UInt32 × UInt32)) := do
  let idx := idxRaw &&& (rxRingEntries - 1)
  let descPa := ethRxRingPa + idx.toUInt64 * descStride
  let rxd2 ← Hal.rd32 (descPa + 4)
  if !rxd2IsDone rxd2 then return none
  let pktLen := rxd2PktLen rxd2
  let rxd5 ← Hal.rd32 (descPa + 16)
  let sp := ((rxd5 >>> 26) &&& 0xF).toUInt8
  let sport := if sp == psePortGdma2 || sp == psePortGdma3 then sp else psePortGdma1
  let bufPa := (← Hal.rd32 (descPa + 0)).toUInt64
  return some (sport, bufPa, pktLen, idx)

/-- Re-arms one PDMAv3 RX descriptor (`DDONE=0`) without touching `ethStateRef` (caller calls `commitRxBurst`). -/
@[inline] def rxReleasePaAt (idx : UInt32) : BaseIO Unit := do
  let descPa := ethRxRingPa + idx.toUInt64 * descStride
  Hal.wr32 (descPa + 4) (encodeRxd2 pktBufStride.toUInt32 false)

/-- Atomically swaps a PDMAv3 RX descriptor's buffer PA + `rxd2` (`DDONE=0`) in a single 64-bit NC store
    (no per-packet `dmb ish`, no `ethStateRef` read/write; `rxFlushCrx` orders all stores before `CRX_IDX`). -/
@[inline] def rxReleasePaWithBufAt (idx : UInt32) (newBufPa : UInt64) : BaseIO Unit := do
  let descPa := ethRxRingPa + idx.toUInt64 * descStride
  let rxd2 := (encodeRxd2 pktBufStride.toUInt32 false).toUInt64
  Hal.wr64 (descPa + 0) ((newBufPa &&& (0xFFFFFFFF : UInt64)) ||| (rxd2 <<< 32))

/-- Commits batched PDMAv3 RX ring progress once at the end of a burst. -/
def commitRxBurst (nextIdx : UInt32) (pkts bytes : UInt64) : BaseIO Unit := do
  if pkts == 0 then return ()
  let st ← ethStateRef.get
  ethStateRef.set { st with
    rxIdx := nextIdx &&& (rxRingEntries - 1)
    rxPackets := st.rxPackets + pkts
    rxBytes := st.rxBytes + bytes }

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

/-- Zero-copy bare-metal 10G TX benchmark on `fport`: blasts pre-built `frame` from a single static
    DMA buffer for `durationMs` ms with batched `CTX_IDX` doorbells. Returns `(elapsedMs, pkts, wireBytes)`. -/
def txBenchZeroCopy (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (fport : UInt8) (frame : @& ByteArray) (durationMs : UInt64) : BaseIO (UInt64 × UInt64 × UInt64) := do
  let st ← ethStateRef.get
  if !st.initialized || frame.size < 60 || frame.size > 1536 then return (0, 0, 0)
  if isQemuVirt then
    return (durationMs, 1000, 1000 * frame.size.toUInt64)
  let mask := ringEntries - 1
  let pdma := win.feBase + pdmaV3BaseOff
  -- Wait for any in-flight TX descriptors to complete before reusing slot 0 buffer
  let drainDeadline := (← Hal.timeMs) + 50
  let mut allDone := false
  while !allDone && (← Hal.timeMs) < drainDeadline do
    allDone := true
    for i in [:ringEntries.toNat] do
      let d2 ← Hal.rd32 (dma.ethTxRing + i.toUInt64 * descStride + 4)
      if (d2 &&& ((1 : UInt32) <<< 31)) == 0 then
        allDone := false
        break
  -- Copy the frame ONCE into slot 0 of non-cacheable TX DMA slab
  let bufPa := dma.ethPktBuf
  let pktLen := frame.size.toUInt32
  Hal.writeBytes bufPa frame 0 pktLen
  let txd2Arm := encodeTxd2 pktLen false
  let txd5Val : UInt32 := ((fport.toUInt32 &&& 0xF) <<< 16)
  for i in [:ringEntries.toNat] do
    let descPa := dma.ethTxRing + i.toUInt64 * descStride
    Hal.wr32 (descPa + 0)  bufPa.toUInt32
    Hal.wr32 (descPa + 8)  0
    Hal.wr32 (descPa + 12) 0
    Hal.wr32 (descPa + 16) txd5Val
    Hal.wr32 (descPa + 20) 0
    Hal.wr32 (descPa + 24) 0
    Hal.wr32 (descPa + 28) 0
  Hal.dmb

  let startMs ← Hal.timeMs
  let endMs := startMs + durationMs
  let mut curIdx := st.txIdx &&& mask
  let mut sentPkts : UInt64 := 0
  let mut outerIter : UInt32 := 0
  let mut running := true
  while running do
    let dtx := (← Hal.rd32 (pdma + pdmaTxDtxIdx 0)) &&& mask
    let mut batch : UInt32 := 0
    while batch < 32 do
      let nextIdx := (curIdx + 1) &&& mask
      if nextIdx == dtx then break
      let descPa := dma.ethTxRing + curIdx.toUInt64 * descStride
      let d2 ← Hal.rd32 (descPa + 4)
      if (d2 &&& ((1 : UInt32) <<< 31)) == 0 then break
      Hal.wr32 (descPa + 4) txd2Arm
      curIdx := nextIdx
      batch := batch + 1
    if batch > 0 then
      Hal.dmb
      Hal.wr32 (pdma + pdmaTxCtxIdx 0) curIdx
      sentPkts := sentPkts + batch.toUInt64
    outerIter := outerIter + 1
    if (outerIter &&& 0xFF) == 0 then
      if (← Hal.timeMs) >= endMs then
        running := false
  let elapsedMs := (← Hal.timeMs) - startMs
  -- Wait for final in-flight TX descriptors to finish so normal txFrame resumes cleanly
  let endDrain := (← Hal.timeMs) + 50
  let mut done2 := false
  while !done2 && (← Hal.timeMs) < endDrain do
    done2 := true
    for i in [:ringEntries.toNat] do
      let d2 ← Hal.rd32 (dma.ethTxRing + i.toUInt64 * descStride + 4)
      if (d2 &&& ((1 : UInt32) <<< 31)) == 0 then
        done2 := false
        break
  let wireBytes := sentPkts * pktLen.toUInt64
  ethStateRef.set { st with
    txIdx := curIdx
    txPackets := st.txPackets + sentPkts
    txBytes := st.txBytes + wireBytes }
  return (elapsedMs, sentPkts, wireBytes)

/-! ## 4b. MT7988A NETSYSv3 QDMA High-Speed 10G TX Engine & Zero-Alloc RX Bench -/

-- Verified MT7988A QDMA register offsets (Linux `mt7988_reg_map`, relative to `feBase = 0x15100000`)
def qdmaQtxCfgOff  : UInt64 := 0x4400 -- + q * 0x10 (q = 0..15)
def qdmaQtxSchOff  : UInt64 := 0x4404 -- + q * 0x10 (q = 0..15)
def qdmaRxPtrOff   : UInt64 := 0x4500
def qdmaRxCntOff   : UInt64 := 0x4504
def qdmaQcrxPtrOff : UInt64 := 0x4508
def qdmaGloCfgOff  : UInt64 := 0x4604
def qdmaRstIdxOff  : UInt64 := 0x4608
def qdmaFcThOff    : UInt64 := 0x4610
def qdmaHredOff    : UInt64 := 0x4644
def qdmaCtxPtrOff  : UInt64 := 0x4700
def qdmaDtxPtrOff  : UInt64 := 0x4704
def qdmaCrxPtrOff  : UInt64 := 0x4710
def qdmaDrxPtrOff  : UInt64 := 0x4714
def qdmaFqHeadOff  : UInt64 := 0x4720
def qdmaFqTailOff  : UInt64 := 0x4724
def qdmaFqCountOff : UInt64 := 0x4728
def qdmaFqBlenOff  : UInt64 := 0x472C
def qdmaTxSchRate0 : UInt64 := 0x4798
def qdmaTxSchRate1 : UInt64 := 0x479C

-- Disjoint non-cacheable DMA layout inside unused `[0x54EE0000, 0x55000000)`
def qdmaTxEntries  : UInt32 := 2048
def qdmaFqEntries  : UInt32 := 256
def qdmaTxRingPa   : UInt64 := 0x54EE0000 -- 64 KiB (2,048 × 32 B) -> ends 0x54EF0000
def qdmaFqRingPa   : UInt64 := 0x54EF0000 --  8 KiB (256 × 32 B) -> ends 0x54EF2000
def qdmaFqBufPa    : UInt64 := 0x54EF4000 -- 512 KiB (256 × 2,048 B) -> ends 0x54F74000
def qdmaTxBufPa    : UInt64 := 0x54F74000 --  8 KiB (4 × 2,048 B) -> ends 0x54F76000
def qdmaRxDummyPa  : UInt64 := 0x54F76000 -- 512 B (16 × 32 B)
def qdmaRxBufPa    : UInt64 := 0x54F77000 -- 32 KiB (16 × 2,048 B) -> ends 0x54F7F000

-- MT7988A topckgen clock controller & 2 MiB on-chip zero-wait-state eth_sram (`mt7988a.dtsi`)
def topckgenBasePa   : UInt64 := 0x1001B000
def ethSramBasePa    : UInt64 := 0x15400000
def qdmaSramTxRingPa : UInt64 := 0x15400000 -- 64 KiB (2,048 × 32 B)
def qdmaSramFqRingPa : UInt64 := 0x15410000 --  8 KiB (256 × 32 B)
def qdmaSramTxBufPa  : UInt64 := 0x15420000 --  8 KiB (4 × 2,048 B)

-- Zero-copy Wi-Fi 7 UL -> QDMA TX buffer pool (`MT7996 RX4/RX5 -> MtkEth QDMA`, disjoint inside [0x55900000, 0x56000000) NC DMA)
def ulPoolBufsBase   : UInt64 := 0x55900000 -- 1.0 MiB (512 × 2,048 B) [0x55900000, 0x55A00000)
def ulPoolCount      : UInt32 := 512
def ulFreeRingPa     : UInt64 := 0x55A00000 --   2 KiB (512 × 4 B, mask 511) [0x55A00000, 0x55A00800)
def ulSlotBasePa     : UInt64 := 0x543D5000 --   8 KiB (2,048 × 4 B, 2 KiB-aligned base PA per QDMA slot)

-- QDMA descriptor / global config encodings (Linux `mtk_eth_soc.h`)
@[inline] def encodeQdmaTxd3 (pktLen : UInt32) (ownerCpu : Bool) : UInt32 :=
  let base := ((pktLen &&& 0xFFFF) <<< 8) ||| ((1 : UInt32) <<< 30) -- TX_DMA_LS0
  if ownerCpu then base ||| ((1 : UInt32) <<< 31) else base

@[inline] def encodeQdmaTxd4 (fport : UInt8) (qid : UInt8 := 0) : UInt32 :=
  ((1 : UInt32) <<< 30) ||| ((qid.toUInt32 &&& 0x3F) <<< 16) ||| ((fport.toUInt32 &&& 0xF) <<< 8)

def qdmaGloEnableVal : UInt32 :=
  0x15404475 -- TX_DMA_EN|RX_DMA_EN|TX_BT_32DWORDS|TX_WB_DDONE|NDP_CO_PRO|MUTLI_CNT(4)|RESV_BUF(0x40)|WCOMP_EN|DMAD_WR_WDONE|CHK_DDONE_EN

structure QdmaState where
  initialized : Bool   := false
  curIdx      : UInt32 := 0
  lastFreeIdx : UInt32 := qdmaTxEntries - 1
  freeCount   : UInt32 := qdmaTxEntries - 2
  ringBasePa  : UInt64 := qdmaTxRingPa
  txBufBasePa : UInt64 := qdmaTxBufPa
  ulPoolInit  : Bool   := false
  ulFreeHead  : UInt32 := 0
  ulFreeTail  : UInt32 := 0
  ulFreeCount : UInt32 := 0
  ulZcCount   : UInt64 := 0
  ulMinFree   : UInt32 := ulPoolCount
  deriving Inhabited

initialize qdmaStateRef : IO.Ref QdmaState ← IO.mkRef {}

/-- Initializes the 256-entry spare UL zero-copy buffer pool (`[0x54F80000, 0x55000000)`). -/
private def initUlPoolHw : BaseIO Unit := do
  for i in [:ulPoolCount.toNat] do
    let bufPa := ulPoolBufsBase + i.toUInt64 * pktBufStride
    Hal.wr32 (ulFreeRingPa + i.toUInt64 * 4) bufPa.toUInt32
  Hal.memzero ulSlotBasePa (qdmaTxEntries.toUInt64 * 4)
  Hal.dmb

/-- Initializes MT7988A NETSYSv3 QDMA exclusively for high-speed 10G TX (idempotent).
    Defaults to on-chip zero-wait-state `eth_sram` (`0x15400000`) on real silicon (with safe DDR4 fallback),
    leaving PDMAv3 untouched for low-rate `:5112` management and 10G RX. -/
def initQdmaTx (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) : BaseIO Bool := do
  let st ← qdmaStateRef.get
  if st.initialized then return true
  let mut useSram := false
  if !isQemuVirt then
    let testAddr := ethSramBasePa + 0x1F000
    let orig ← Hal.probeRd32 testAddr
    if orig != 0xDEADFA17 then
      Hal.wr32 testAddr 0x5110CAFE
      Hal.dmb
      let rd ← Hal.probeRd32 testAddr
      Hal.wr32 testAddr orig
      Hal.dmb
      if rd == 0x5110CAFE then useSram := true

  let ringBase   := if useSram then qdmaSramTxRingPa else qdmaTxRingPa
  let fqRingBase := if useSram then qdmaSramFqRingPa else qdmaFqRingPa
  let bufBase    := if useSram then qdmaSramTxBufPa  else qdmaTxBufPa

  Hal.memzero ringBase   (qdmaTxEntries.toUInt64 * descStride)
  Hal.memzero fqRingBase (qdmaFqEntries.toUInt64 * descStride)
  Hal.memzero qdmaRxDummyPa (16 * descStride)
  initUlPoolHw

  -- Populate 256 Free Queue (FQ) descriptors
  for i in [:qdmaFqEntries.toNat] do
    let descPa := fqRingBase + i.toUInt64 * descStride
    let bufPa  := qdmaFqBufPa + i.toUInt64 * pktBufStride
    let nextPa : UInt32 :=
      if i + 1 < qdmaFqEntries.toNat then (fqRingBase + (i + 1).toUInt64 * descStride).toUInt32
      else 0
    Hal.wr32 (descPa + 0)  bufPa.toUInt32
    Hal.wr32 (descPa + 4)  nextPa
    Hal.wr32 (descPa + 8)  (pktBufStride.toUInt32 <<< 8)
    Hal.wr32 (descPa + 12) 0
    Hal.wr32 (descPa + 16) 0
    Hal.wr32 (descPa + 20) 0
    Hal.wr32 (descPa + 24) 0
    Hal.wr32 (descPa + 28) 0

  -- Populate 2,048 QDMA TX circular linked-list descriptors (CPU-owned)
  for i in [:qdmaTxEntries.toNat] do
    let nextIdx := (i + 1) % qdmaTxEntries.toNat
    let descPa := ringBase + i.toUInt64 * descStride
    let nextPa := (ringBase + nextIdx.toUInt64 * descStride).toUInt32
    Hal.wr32 (descPa + 0)  0
    Hal.wr32 (descPa + 4)  nextPa
    Hal.wr32 (descPa + 8)  (encodeQdmaTxd3 0 true)
    Hal.wr32 (descPa + 12) 0
    Hal.wr32 (descPa + 16) 0
    Hal.wr32 (descPa + 20) 0
    Hal.wr32 (descPa + 24) 0
    Hal.wr32 (descPa + 28) 0

  -- Populate 16 dummy QDMA RX descriptors (HW-owned)
  for i in [:16] do
    let descPa := qdmaRxDummyPa + i.toUInt64 * descStride
    let bufPa  := qdmaRxBufPa + i.toUInt64 * pktBufStride
    Hal.wr32 (descPa + 0) bufPa.toUInt32
    Hal.wr32 (descPa + 4) (encodeRxd2 pktBufStride.toUInt32 false)

  Hal.dmb

  if !isQemuVirt then
    let fe := win.feBase
    Hal.wr32 (fe + qdmaGloCfgOff) 0
    Hal.dmb
    let stopDeadline := (← Hal.timeMs) + 10
    let mut busy := true
    while busy && (← Hal.timeMs) < stopDeadline do
      let g ← Hal.rd32 (fe + qdmaGloCfgOff)
      if (g &&& 0x0A) == 0 then busy := false

    -- Program Free Queue (FQ)
    Hal.wr32 (fe + qdmaFqHeadOff)  fqRingBase.toUInt32
    Hal.wr32 (fe + qdmaFqTailOff)  (fqRingBase + (qdmaFqEntries - 1).toUInt64 * descStride).toUInt32
    Hal.wr32 (fe + qdmaFqCountOff) ((qdmaFqEntries <<< 16) ||| qdmaFqEntries)
    Hal.wr32 (fe + qdmaFqBlenOff)  (pktBufStride.toUInt32 <<< 16)

    -- Program dummy QDMA RX ring 0
    Hal.wr32 (fe + qdmaRxPtrOff)   qdmaRxDummyPa.toUInt32
    Hal.wr32 (fe + qdmaRxCntOff)   16
    Hal.wr32 (fe + qdmaRstIdxOff)  ((1 : UInt32) <<< 16)
    Hal.wr32 (fe + qdmaQcrxPtrOff) 15

    -- Program QDMA TX ring pointers
    let tailPa := (ringBase + (qdmaTxEntries - 1).toUInt64 * descStride).toUInt32
    Hal.wr32 (fe + qdmaCtxPtrOff) ringBase.toUInt32
    Hal.wr32 (fe + qdmaDtxPtrOff) ringBase.toUInt32
    Hal.wr32 (fe + qdmaCrxPtrOff) tailPa
    Hal.wr32 (fe + qdmaDrxPtrOff) tailPa

    -- Program all 16 QTX queues (uncapped max rate, min 10 Mbps WFQ)
    for q in [:16] do
      let ofs := q.toUInt64 * 0x10
      Hal.wr32 (fe + qdmaQtxCfgOff + ofs) 0x00000404 -- (QDMA_RES_THRES << 8) | QDMA_RES_THRES
      Hal.wr32 (fe + qdmaQtxSchOff + ofs) 0x38140000 -- MIN_RATE_EN | MAN=1 | EXP=4 | LEAKY_BUCKET_SIZE
    Hal.wr32 (fe + qdmaTxSchRate0) 0x80008000
    Hal.wr32 (fe + qdmaTxSchRate1) 0x80008000

    -- Random early drop thresholds
    Hal.wr32 (fe + qdmaFcThOff) 0x00174444 -- FC_THRES_DROP_MODE | FC_THRES_DROP_EN | FC_THRES_MIN
    Hal.wr32 (fe + qdmaHredOff) 0

    -- MT7988A NETSYSv3 PSE/CDM init from Linux mtk_hw_init
    Hal.wr32 (fe + 0x010C) 0x000E0001 -- PSE_DUMY_REQ: PSE_DUMMY_WORK_GDM(1|2|3) | DUMMY_PAGE_THR
    Hal.wr32 (fe + 0x015C) 0x00600009 -- PSE_IQ_REV(8)
    let cdmq ← Hal.rd32 (fe + 0x1400)
    Hal.wr32 (fe + 0x1400) (cdmq ||| 1) -- MTK_CDMQ_IG_CTRL |= MTK_CDMQ_STAG_EN
    Hal.wr32 (fe + 0x164C) 0x08000707 -- MTK_CDMW0_THRES
    Hal.wr32 (fe + 0x1650) 0x00000077 -- MTK_CDMW1_THRES

    -- Enable QDMA TX + RX DMA
    Hal.dmb
    Hal.wr32 (fe + qdmaGloCfgOff) qdmaGloEnableVal
    Hal.dmb

  qdmaStateRef.set {
    initialized := true, curIdx := 0, lastFreeIdx := qdmaTxEntries - 1,
    freeCount := qdmaTxEntries - 2, ringBasePa := ringBase, txBufBasePa := bufBase,
    ulPoolInit := true, ulFreeHead := 0, ulFreeTail := 0,
    ulFreeCount := ulPoolCount, ulZcCount := 0, ulMinFree := ulPoolCount }
  return true

/-- Reclaims up to 128 completed QDMA TX descriptors (reading `drx_ptr` once) and returns any
    associated zero-copy UL buffer base PAs back into `ulFreeRingPa`. -/
def qdmaReclaimUl (win : @& Hal.MtkEthWin) : BaseIO Unit := do
  let st ← qdmaStateRef.get
  if !st.initialized then return ()
  let fe := win.feBase
  let mask := qdmaTxEntries - 1
  let ulMask := ulPoolCount - 1
  let ringBase := st.ringBasePa
  let drxPtr ← Hal.rd32 (fe + qdmaDrxPtrOff)
  let drxIdx := ((drxPtr - ringBase.toUInt32) >>> 5) &&& mask
  let mut lfIdx := st.lastFreeIdx &&& mask
  let mut fc := st.freeCount
  let mut ulTail := st.ulFreeTail &&& ulMask
  let mut ulFree := st.ulFreeCount
  let mut reclaimed : UInt32 := 0
  for _ in [:256] do
    if lfIdx == drxIdx then break
    let nextFree := (lfIdx + 1) &&& mask
    let d3 ← Hal.rd32 (ringBase + nextFree.toUInt64 * descStride + 8)
    if (d3 &&& ((1 : UInt32) <<< 31)) == 0 then break
    let slotBase ← Hal.rd32 (ulSlotBasePa + nextFree.toUInt64 * 4)
    if slotBase != 0 then
      if ulFree < ulPoolCount then
        Hal.wr32 (ulFreeRingPa + ulTail.toUInt64 * 4) slotBase
        ulTail := (ulTail + 1) &&& ulMask
        ulFree := ulFree + 1
      Hal.wr32 (ulSlotBasePa + nextFree.toUInt64 * 4) 0
    lfIdx := nextFree
    fc := fc + 1
    reclaimed := reclaimed + 1
  if reclaimed > 0 then
    Hal.dmb
    Hal.wr32 (fe + qdmaCrxPtrOff) (ringBase + lfIdx.toUInt64 * descStride).toUInt32
    qdmaStateRef.set { st with
      lastFreeIdx := lfIdx, freeCount := fc,
      ulFreeTail := ulTail, ulFreeCount := ulFree }

/-- Checks whether `eth_sram` QDMA TX + UL zero-copy pool has capacity for at least one frame. -/
def qdmaHasTxSpace (win : @& Hal.MtkEthWin) : BaseIO Bool := do
  let mut st ← qdmaStateRef.get
  if !st.initialized then
    let _ ← initQdmaTx false win
    st ← qdmaStateRef.get
  if st.freeCount <= 64 || st.ulFreeCount < 64 then
    qdmaReclaimUl win
    st ← qdmaStateRef.get
  return st.initialized && st.freeCount > 4 && st.ulFreeCount > 0

/-- Zero-copy real-silicon UL TX directly onto `eth_sram` QDMA (`txd1 = framePa`, 0 byte copies!).
    Returns `(true, replBufPa)` where `replBufPa` is a fresh 2 KiB-aligned replacement buffer for
    `MT7996 RX4/RX5` (`rxReleasePaWithBuf`). Caller batches `qdmaFlushCtx` (which issues `Hal.dmb` before `ctx_ptr`).
    Note: `psePortGdma1` (`1`, MT7531 1GbE RJ45 switch in untagged mode) returns `(false, 0)` so callers
    use untagged PDMAv3 (`txRawFrameFromPa`) instead of QDMA `MTK_CDMQ_STAG_EN` (`0x81000001`). -/
def qdmaTxZeroCopyPa (win : @& Hal.MtkEthWin) (fport : UInt8)
    (framePa : UInt64) (pktLen : UInt32) : BaseIO (Bool × UInt64) := do
  if fport == psePortGdma1 || pktLen < 14 || pktLen > 1536 then return (false, 0)
  let mut st ← qdmaStateRef.get
  if !st.initialized then
    let _ ← initQdmaTx false win
    st ← qdmaStateRef.get
  if st.freeCount <= 64 || st.ulFreeCount < 64 then
    qdmaReclaimUl win
    st ← qdmaStateRef.get
  if !st.initialized || st.freeCount <= 4 || st.ulFreeCount == 0 then
    return (false, 0)
  let mask := qdmaTxEntries - 1
  let ulMask := ulPoolCount - 1
  let idx := st.curIdx &&& mask
  let ulHead := st.ulFreeHead &&& ulMask
  let replPa := (← Hal.rd32 (ulFreeRingPa + ulHead.toUInt64 * 4)).toUInt64
  if replPa == 0 then return (false, 0)
  let bufBasePa := framePa &&& (~~~(2047 : UInt64))
  Hal.wr32 (ulSlotBasePa + idx.toUInt64 * 4) bufBasePa.toUInt32
  let totalLen : UInt32 := if pktLen < 60 then 60 else pktLen
  if pktLen < 60 then
    Hal.memzero (framePa + pktLen.toUInt64) (60 - pktLen).toUInt64
  let descPa := st.ringBasePa + idx.toUInt64 * descStride
  Hal.wr32 (descPa + 0)  framePa.toUInt32
  Hal.wr64 (descPa + 8)  ((encodeQdmaTxd3 totalLen false).toUInt64 ||| ((encodeQdmaTxd4 fport 0).toUInt64 <<< 32))
  Hal.wr64 (descPa + 16) 0
  Hal.wr64 (descPa + 24) 0
  let nextIdx := (idx + 1) &&& mask
  let newUlFree := st.ulFreeCount - 1
  let newMinFree := if newUlFree < st.ulMinFree then newUlFree else st.ulMinFree
  qdmaStateRef.set { st with
    curIdx := nextIdx
    freeCount := st.freeCount - 1
    ulFreeHead := (ulHead + 1) &&& ulMask
    ulFreeCount := newUlFree
    ulZcCount := st.ulZcCount + 1
    ulMinFree := newMinFree }
  return (true, replPa)

/-- Unique-ownership (`@* Hal.DmaBuf`) zero-copy UL TX handoff onto `eth_sram` QDMA.
    Consumes `buf` so Lean++ rejects double-handoff or use-after-handoff of the same token.
    Returns `(true, replBufPa)` when HW accepted ownership; `(false, 0)` on transient full ring. -/
@[noinline] def qdmaTxZeroCopyDma (win : @& Hal.MtkEthWin) (fport : UInt8)
    (buf : @* Hal.DmaBuf) : BaseIO (Bool × UInt64) := do
  let (framePa, pktLen, _spent) := buf.consume
  qdmaTxZeroCopyPa win fport framePa pktLen

/-- Bounds-checked zero-copy UL TX fast path onto `eth_sram` QDMA.
    Uses inline `Hal.isValidDmaSlice` (zero heap allocation; saves ~150-230 ns/pkt vs `Option (@* DmaBuf)`).
    Use `qdmaTxZeroCopyDma` directly when holding a compile-time `@* Hal.DmaBuf` capability token. -/
@[noinline] def qdmaTxZeroCopyChecked (win : @& Hal.MtkEthWin) (fport : UInt8)
    (framePa : UInt64) (pktLen : UInt32) : BaseIO (Bool × UInt64) := do
  if !Hal.isValidDmaSlice framePa pktLen then return (false, 0)
  qdmaTxZeroCopyPa win fport framePa pktLen

/-- Flushes batched `eth_sram` QDMA TX `ctx_ptr` doorbell once after enqueuing a UL burst. -/
def qdmaFlushCtx (win : @& Hal.MtkEthWin) : BaseIO Unit := do
  let st ← qdmaStateRef.get
  if !st.initialized then return ()
  Hal.dmb
  Hal.wr32 (win.feBase + qdmaCtxPtrOff) (st.ringBasePa + (st.curIdx &&& (qdmaTxEntries - 1)).toUInt64 * descStride).toUInt32

/-- Returns `(ulFreeCount, ulZcCount, ulMinFree)` for `WifiAp.statusJson`. -/
def getUlPoolStats : BaseIO (UInt32 × UInt64 × UInt32) := do
  let st ← qdmaStateRef.get
  return (st.ulFreeCount, st.ulZcCount, st.ulMinFree)

/-- Dumps live MT7988A QDMA, PSE, CDM, GDMA2, XGMAC1, ETHSYS, topckgen clocks, and eth_sram probe. -/
def qdmaDump (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) : BaseIO String := do
  let _ ← initQdmaTx isQemuVirt win
  if isQemuVirt then
    return "SFP QDMA DUMP qemu"
  let fe := win.feBase
  let glo   ← Hal.probeRd32 (fe + qdmaGloCfgOff)
  let cfg0  ← Hal.probeRd32 (fe + qdmaQtxCfgOff)
  let sch0  ← Hal.probeRd32 (fe + qdmaQtxSchOff)
  let tsch0 ← Hal.probeRd32 (fe + qdmaTxSchRate0)
  let tsch1 ← Hal.probeRd32 (fe + qdmaTxSchRate1)
  let fqCnt ← Hal.probeRd32 (fe + qdmaFqCountOff)
  let fcTh  ← Hal.probeRd32 (fe + qdmaFcThOff)
  let feGlo ← Hal.probeRd32 (fe + 0x0000)
  let pDumy ← Hal.probeRd32 (fe + 0x010C)
  let pIq0  ← Hal.probeRd32 (fe + 0x0180)
  let pOq0  ← Hal.probeRd32 (fe + 0x01A0)
  let cdmq  ← Hal.probeRd32 (fe + 0x1400)
  let g2Fwd ← Hal.probeRd32 (fe + gdma2BaseOff)
  let g2Eg  ← Hal.probeRd32 (fe + gdma2BaseOff + 0x04)
  let xm1   ← Hal.probeRd32 (fe + 0x12000)
  let esAg  ← Hal.probeRd32 (ethsysBasePa + 0x408)
  let clk0  ← Hal.probeRd32 (topckgenBasePa + 0x000)
  let clk1  ← Hal.probeRd32 (topckgenBasePa + 0x010)
  let clk17 ← Hal.probeRd32 (topckgenBasePa + 0x110)
  let sramAddr := ethSramBasePa + 0x1F000
  let sramOrig ← Hal.probeRd32 sramAddr
  let sramOk : Bool ←
    if sramOrig == 0xDEADFA17 then pure false
    else do
      Hal.wr32 sramAddr 0x5110CAFE
      Hal.dmb
      let rd ← Hal.probeRd32 sramAddr
      Hal.wr32 sramAddr sramOrig
      Hal.dmb
      pure (rd == 0x5110CAFE)
  let st ← qdmaStateRef.get
  return "SFP QDMA DUMP" ++
    " glo=0x" ++ hex32Eth glo ++
    " cfg0=0x" ++ hex32Eth cfg0 ++
    " sch0=0x" ++ hex32Eth sch0 ++
    " tsch0=0x" ++ hex32Eth tsch0 ++
    " tsch1=0x" ++ hex32Eth tsch1 ++
    " fq_cnt=0x" ++ hex32Eth fqCnt ++
    " fc_th=0x" ++ hex32Eth fcTh ++
    " fe_glo=0x" ++ hex32Eth feGlo ++
    " pse_dumy=0x" ++ hex32Eth pDumy ++
    " pse_iq0=0x" ++ hex32Eth pIq0 ++
    " pse_oq0=0x" ++ hex32Eth pOq0 ++
    " cdmq_ig=0x" ++ hex32Eth cdmq ++
    " gdma2_fwd=0x" ++ hex32Eth g2Fwd ++
    " gdma2_eg=0x" ++ hex32Eth g2Eg ++
    " xmac1_mcr=0x" ++ hex32Eth xm1 ++
    " ethsys_ag=0x" ++ hex32Eth esAg ++
    " clk_cfg0=0x" ++ hex32Eth clk0 ++
    " clk_cfg1=0x" ++ hex32Eth clk1 ++
    " clk_cfg17=0x" ++ hex32Eth clk17 ++
    " sram_ok=" ++ (if sramOk then "1" else "0") ++
    " ring=0x" ++ hex32Eth st.ringBasePa.toUInt32 ++
    " buf=0x" ++ hex32Eth st.txBufBasePa.toUInt32

/-- Boosts MT7988A `topckgen` `CLK_CFG_0` NETSYS muxes to full speed (`0x01010101`:
    netsys=400M, netsys_500m=500M, netsys_2x=800M, netsys_gsw=625M). -/
def boostNetsysClocks (isQemuVirt : Bool) : BaseIO String := do
  if isQemuVirt then
    return "SFP CLK BOOST OK qemu"
  let before ← Hal.probeRd32 (topckgenBasePa + 0x000)
  if before == 0xDEADFA17 then
    return "SFP CLK BOOST ERR probe"
  Hal.wr32 (topckgenBasePa + 0x008) 0x83838383 -- CLR mux+gate bits
  Hal.wr32 (topckgenBasePa + 0x004) 0x01010101 -- SET full-speed parent indices
  Hal.wr32 (topckgenBasePa + 0x1C0) 0x0000000F -- UPD bits 0..3
  Hal.dmb
  let after ← Hal.probeRd32 (topckgenBasePa + 0x000)
  return "SFP CLK BOOST OK before=0x" ++ hex32Eth before ++ " after=0x" ++ hex32Eth after

/-- Stops QDMA cleanly and re-initializes TX/FQ rings in on-chip `eth_sram` (`0x15400000`) or DDR4. -/
def qdmaReinitWithBase (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (useSram : Bool) : BaseIO String := do
  if useSram && !isQemuVirt then
    let testAddr := ethSramBasePa + 0x1F000
    let orig ← Hal.probeRd32 testAddr
    if orig == 0xDEADFA17 then
      return "SFP QDMA SRAM ERR probe"
    Hal.wr32 testAddr 0x5110CAFE
    Hal.dmb
    let rd ← Hal.probeRd32 testAddr
    Hal.wr32 testAddr orig
    Hal.dmb
    if rd != 0x5110CAFE then
      return "SFP QDMA SRAM ERR probe"

  let prevSt ← qdmaStateRef.get
  if prevSt.initialized && !isQemuVirt then
    qdmaReclaimUl win
  let prevSt2 ← qdmaStateRef.get
  let ringBase   := if useSram then qdmaSramTxRingPa else qdmaTxRingPa
  let fqRingBase := if useSram then qdmaSramFqRingPa else qdmaFqRingPa
  let bufBase    := if useSram then qdmaSramTxBufPa  else qdmaTxBufPa

  if !isQemuVirt then
    let fe := win.feBase
    Hal.wr32 (fe + qdmaGloCfgOff) 0
    Hal.dmb
    let stopDeadline := (← Hal.timeMs) + 10
    let mut busy := true
    while busy && (← Hal.timeMs) < stopDeadline do
      let g ← Hal.rd32 (fe + qdmaGloCfgOff)
      if (g &&& 0x0A) == 0 then busy := false

  Hal.memzero ringBase   (qdmaTxEntries.toUInt64 * descStride)
  Hal.memzero fqRingBase (qdmaFqEntries.toUInt64 * descStride)
  if !prevSt2.ulPoolInit then initUlPoolHw

  for i in [:qdmaFqEntries.toNat] do
    let descPa := fqRingBase + i.toUInt64 * descStride
    let bufPa  := qdmaFqBufPa + i.toUInt64 * pktBufStride
    let nextPa : UInt32 :=
      if i + 1 < qdmaFqEntries.toNat then (fqRingBase + (i + 1).toUInt64 * descStride).toUInt32
      else 0
    Hal.wr32 (descPa + 0)  bufPa.toUInt32
    Hal.wr32 (descPa + 4)  nextPa
    Hal.wr32 (descPa + 8)  (pktBufStride.toUInt32 <<< 8)
    Hal.wr32 (descPa + 12) 0
    Hal.wr32 (descPa + 16) 0
    Hal.wr32 (descPa + 20) 0
    Hal.wr32 (descPa + 24) 0
    Hal.wr32 (descPa + 28) 0

  for i in [:qdmaTxEntries.toNat] do
    let nextIdx := (i + 1) % qdmaTxEntries.toNat
    let descPa := ringBase + i.toUInt64 * descStride
    let nextPa := (ringBase + nextIdx.toUInt64 * descStride).toUInt32
    Hal.wr32 (descPa + 0)  0
    Hal.wr32 (descPa + 4)  nextPa
    Hal.wr32 (descPa + 8)  (encodeQdmaTxd3 0 true)
    Hal.wr32 (descPa + 12) 0
    Hal.wr32 (descPa + 16) 0
    Hal.wr32 (descPa + 20) 0
    Hal.wr32 (descPa + 24) 0
    Hal.wr32 (descPa + 28) 0
  Hal.dmb

  if !isQemuVirt then
    let fe := win.feBase
    Hal.wr32 (fe + qdmaFqHeadOff)  fqRingBase.toUInt32
    Hal.wr32 (fe + qdmaFqTailOff)  (fqRingBase + (qdmaFqEntries - 1).toUInt64 * descStride).toUInt32
    Hal.wr32 (fe + qdmaFqCountOff) ((qdmaFqEntries <<< 16) ||| qdmaFqEntries)
    Hal.wr32 (fe + qdmaFqBlenOff)  (pktBufStride.toUInt32 <<< 16)

    let tailPa := (ringBase + (qdmaTxEntries - 1).toUInt64 * descStride).toUInt32
    Hal.wr32 (fe + qdmaCtxPtrOff) ringBase.toUInt32
    Hal.wr32 (fe + qdmaDtxPtrOff) ringBase.toUInt32
    Hal.wr32 (fe + qdmaCrxPtrOff) tailPa
    Hal.wr32 (fe + qdmaDrxPtrOff) tailPa

    Hal.dmb
    Hal.wr32 (fe + qdmaGloCfgOff) qdmaGloEnableVal
    Hal.dmb

  qdmaStateRef.set { prevSt2 with
    initialized := true
    curIdx := 0
    lastFreeIdx := qdmaTxEntries - 1
    freeCount := qdmaTxEntries - 2
    ringBasePa := ringBase
    txBufBasePa := bufBase
    ulPoolInit := true
    ulFreeCount := if prevSt2.ulPoolInit then prevSt2.ulFreeCount else ulPoolCount
    ulMinFree := if prevSt2.ulPoolInit then prevSt2.ulMinFree else ulPoolCount }
  let tag := if useSram then "SRAM" else "DRAM"
  return "SFP QDMA " ++ tag ++ " OK ring=0x" ++ hex32Eth ringBase.toUInt32 ++
    " fq=0x" ++ hex32Eth fqRingBase.toUInt32 ++
    " buf=0x" ++ hex32Eth bufBase.toUInt32

/-- Live-tunes MT7988A QDMA `glo_cfg`, `qtx_cfg0`, and `qtx_sch0` without reflashing, returning readback values. -/
def qdmaTune (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (gloVal qtxCfgVal qtxSchVal : UInt32) : BaseIO String := do
  let _ ← initQdmaTx isQemuVirt win
  if isQemuVirt then
    return "SFP QDMA TUNE OK qemu"
  let fe := win.feBase
  Hal.dmb
  Hal.wr32 (fe + qdmaQtxCfgOff) qtxCfgVal
  Hal.wr32 (fe + qdmaQtxSchOff) qtxSchVal
  Hal.wr32 (fe + qdmaGloCfgOff) gloVal
  Hal.dmb
  let gloRd  ← Hal.probeRd32 (fe + qdmaGloCfgOff)
  let cfgRd  ← Hal.probeRd32 (fe + qdmaQtxCfgOff)
  let schRd  ← Hal.probeRd32 (fe + qdmaQtxSchOff)
  return "SFP QDMA TUNE OK glo=0x" ++ hex32Eth gloRd ++
    " cfg0=0x" ++ hex32Eth cfgRd ++
    " sch0=0x" ++ hex32Eth schRd

private structure QdmaTxRes where
  curIdx      : UInt32
  lastFreeIdx : UInt32
  freeCount   : UInt32
  sentPkts    : UInt64
  reclaims    : UInt64
  emptyWaits  : UInt64
  submits     : UInt64
  deriving Inhabited

/-- Unboxed single-function tail-recursive QDMA TX hot loop (zero heap allocation per packet/burst).
    Reads `drxReg` ONCE per reclaim pass (no per-descriptor MMIO reads!) and submits up to `batchLim`.
    `mode == 0`: read `drxPtr` once and enter reclaim (`mode == 2`).
    `mode == 2`: advance `lastFreeIdx` toward `drxIdx` with 0 MMIO reads, flush `crxReg` once.
    `mode == 1`: submit up to `batchLim` descriptors with `Hal.dmb; wr32 ctxReg` once. -/
private partial def qdmaTxLoop (ringBase ctxReg crxReg drxReg : UInt64) (txd3Arm : UInt32) (batchLim : UInt32)
    (endMs : UInt64) (mode batchCnt curIdx lastFreeIdx drxIdx freeCount : UInt32)
    (sentPkts reclaims emptyWaits submits : UInt64) (outerIter : UInt32)
    : BaseIO QdmaTxRes := do
  let mask := qdmaTxEntries - 1
  if mode == 0 then
    if freeCount >= (qdmaTxEntries / 2) && (outerIter &&& 0x3) != 0 then
      qdmaTxLoop ringBase ctxReg crxReg drxReg txd3Arm batchLim endMs 1 0 curIdx lastFreeIdx drxIdx freeCount
        sentPkts reclaims emptyWaits submits outerIter
    else
      let drxPtr ← Hal.rd32 drxReg
      let dIdx := ((drxPtr - ringBase.toUInt32) >>> 5) &&& mask
      qdmaTxLoop ringBase ctxReg crxReg drxReg txd3Arm batchLim endMs 2 0 curIdx lastFreeIdx dIdx freeCount
        sentPkts reclaims emptyWaits submits outerIter
  else if mode == 2 then
    if lastFreeIdx == drxIdx || batchCnt >= 512 then
      if batchCnt > 0 then
        Hal.wr32 crxReg (ringBase + lastFreeIdx.toUInt64 * descStride).toUInt32
      qdmaTxLoop ringBase ctxReg crxReg drxReg txd3Arm batchLim endMs 1 0 curIdx lastFreeIdx drxIdx freeCount
        sentPkts (reclaims + batchCnt.toUInt64) emptyWaits submits outerIter
    else
      let nextFree := (lastFreeIdx + 1) &&& mask
      let nextDescPa := ringBase + nextFree.toUInt64 * descStride
      let d3 ← Hal.rd32 (nextDescPa + 8)
      if (d3 &&& ((1 : UInt32) <<< 31)) != 0 then
        qdmaTxLoop ringBase ctxReg crxReg drxReg txd3Arm batchLim endMs 2 (batchCnt + 1) curIdx nextFree drxIdx
          (freeCount + 1) sentPkts reclaims emptyWaits submits outerIter
      else
        if batchCnt > 0 then
          Hal.wr32 crxReg (ringBase + lastFreeIdx.toUInt64 * descStride).toUInt32
        qdmaTxLoop ringBase ctxReg crxReg drxReg txd3Arm batchLim endMs 1 0 curIdx lastFreeIdx drxIdx freeCount
          sentPkts (reclaims + batchCnt.toUInt64) emptyWaits submits outerIter
  else
    if batchCnt < batchLim && freeCount > 4 then
      let descPa := ringBase + curIdx.toUInt64 * descStride
      Hal.wr32 (descPa + 8) txd3Arm
      let nextIdx := (curIdx + 1) &&& mask
      qdmaTxLoop ringBase ctxReg crxReg drxReg txd3Arm batchLim endMs 1 (batchCnt + 1) nextIdx lastFreeIdx drxIdx
        (freeCount - 1) sentPkts reclaims emptyWaits submits outerIter
    else
      let newSent := if batchCnt > 0 then sentPkts + batchCnt.toUInt64 else sentPkts
      let newSubmits := if batchCnt > 0 then submits + 1 else submits
      let newEmpty := if batchCnt == 0 then emptyWaits + 1 else emptyWaits
      if batchCnt > 0 then
        Hal.dmb
        Hal.wr32 ctxReg (ringBase + curIdx.toUInt64 * descStride).toUInt32
      let nextIter := outerIter + 1
      if (nextIter &&& 0xFF) == 0 then
        let now ← Hal.timeMs
        if now >= endMs then
          return {
            curIdx := curIdx, lastFreeIdx := lastFreeIdx, freeCount := freeCount,
            sentPkts := newSent, reclaims := reclaims, emptyWaits := newEmpty, submits := newSubmits }
      qdmaTxLoop ringBase ctxReg crxReg drxReg txd3Arm batchLim endMs 0 0 curIdx lastFreeIdx drxIdx freeCount
        newSent reclaims newEmpty newSubmits nextIter

/-- Zero-copy bare-metal 10G QDMA TX benchmark on `fport`: pre-loads up to 4 static frames (for
    4-way RSS across receiver threads) and blasts via MT7988A QDMA for `durationMs` ms.
    Returns `(elapsedMs, sentPkts, wireBytes, dtxOff, drxOff, reclaims, emptyWaits, submits)`. -/
def qdmaTxBenchZeroCopy (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (fport : UInt8)
    (frames : @& Array ByteArray) (durationMs : UInt64)
    (batchSize : UInt32 := 128) (_nQueues : UInt32 := 1)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt32 × UInt32 × UInt64 × UInt64 × UInt64) := do
  if frames.size == 0 then return (0, 0, 0, 0, 0, 0, 0, 0)
  let pktLen := frames[0]!.size.toUInt32
  if pktLen < 60 || pktLen > 1536 then return (0, 0, 0, 0, 0, 0, 0, 0)
  let _ ← initQdmaTx isQemuVirt win
  if isQemuVirt then
    return (durationMs, 1000, 1000 * pktLen.toUInt64, 0, 0, 0, 0, 0)
  let fe := win.feBase
  let ctxReg := fe + qdmaCtxPtrOff
  let dtxReg := fe + qdmaDtxPtrOff
  let crxReg := fe + qdmaCrxPtrOff
  let drxReg := fe + qdmaDrxPtrOff
  let mask := qdmaTxEntries - 1
  let st0 ← qdmaStateRef.get
  let ringBase := st0.ringBasePa
  let txBufBase := st0.txBufBasePa
  let batchLim : UInt32 := if batchSize == 0 then 128 else min batchSize 512
  let nQ : Nat := 1 -- strictly single queue (qid=0) so txd2 circular order matches drxIdx

  -- Drain any prior in-flight QDMA descriptors (returning any UL zero-copy buffers!) before overwriting static frame buffers
  qdmaReclaimUl win
  let st1 ← qdmaStateRef.get
  let mut lfIdx := st1.lastFreeIdx &&& mask
  let mut freeCnt := st1.freeCount
  let drainStart := (← Hal.timeMs) + 20
  while freeCnt < qdmaTxEntries - 2 && (← Hal.timeMs) < drainStart do
    let drxPtr ← Hal.rd32 drxReg
    let curFreePa := (ringBase + lfIdx.toUInt64 * descStride).toUInt32
    if curFreePa != drxPtr then
      let nextFree := (lfIdx + 1) &&& mask
      let d3 ← Hal.rd32 (ringBase + nextFree.toUInt64 * descStride + 8)
      if (d3 &&& ((1 : UInt32) <<< 31)) != 0 then
        lfIdx := nextFree
        freeCnt := freeCnt + 1
        Hal.wr32 crxReg (ringBase + lfIdx.toUInt64 * descStride).toUInt32
  qdmaReclaimUl win
  let st0 ← qdmaStateRef.get
  lfIdx := st0.lastFreeIdx &&& mask
  freeCnt := st0.freeCount

  -- Copy up to 4 frames into QDMA TX buffers (DDR4 or on-chip eth_sram)
  let nFrames := min 4 frames.size
  for k in [:nFrames] do
    let f := frames[k]!
    Hal.writeBytes (txBufBase + k.toUInt64 * pktBufStride) f 0 pktLen

  -- Pre-populate static descriptor fields (`txd1`, `txd4..txd8`), preserving linked-list `txd2` and `OWNER_CPU`
  let txd3Idle := encodeQdmaTxd3 0 true
  for i in [:qdmaTxEntries.toNat] do
    let descPa := ringBase + i.toUInt64 * descStride
    let bufPa  := txBufBase + (i % nFrames).toUInt64 * pktBufStride
    let txd4Val := encodeQdmaTxd4 fport (i % nQ).toUInt8
    Hal.wr32 (descPa + 0)  bufPa.toUInt32
    Hal.wr32 (descPa + 8)  txd3Idle
    Hal.wr32 (descPa + 12) txd4Val
    Hal.wr32 (descPa + 16) 0
    Hal.wr32 (descPa + 20) 0
    Hal.wr32 (descPa + 24) 0
    Hal.wr32 (descPa + 28) 0
  Hal.dmb

  let txd3Arm := encodeQdmaTxd3 pktLen false
  let startMs ← Hal.timeMs
  let endMs := startMs + durationMs
  let res ← qdmaTxLoop ringBase ctxReg crxReg drxReg txd3Arm batchLim endMs 0 0 (st0.curIdx &&& mask) lfIdx lfIdx freeCnt 0 0 0 0 0
  let elapsedMs := (← Hal.timeMs) - startMs

  -- Drain final in-flight QDMA descriptors
  let mut lfEnd := res.lastFreeIdx
  let mut fcEnd := res.freeCount
  let endDrain := (← Hal.timeMs) + 50
  while fcEnd < qdmaTxEntries - 2 && (← Hal.timeMs) < endDrain do
    let drxPtr ← Hal.rd32 drxReg
    let curFreePa := (ringBase + lfEnd.toUInt64 * descStride).toUInt32
    if curFreePa != drxPtr then
      let nextFree := (lfEnd + 1) &&& mask
      let d3 ← Hal.rd32 (ringBase + nextFree.toUInt64 * descStride + 8)
      if (d3 &&& ((1 : UInt32) <<< 31)) != 0 then
        lfEnd := nextFree
        fcEnd := fcEnd + 1
        Hal.wr32 crxReg (ringBase + lfEnd.toUInt64 * descStride).toUInt32

  let dtxNow ← Hal.rd32 dtxReg
  let drxNow ← Hal.rd32 drxReg
  let dtxOff := (dtxNow - ringBase.toUInt32) / 32
  let drxOff := (drxNow - ringBase.toUInt32) / 32
  qdmaStateRef.set { st0 with curIdx := res.curIdx, lastFreeIdx := lfEnd, freeCount := fcEnd }
  return (elapsedMs, res.sentPkts, res.sentPkts * pktLen.toUInt64, dtxOff, drxOff, res.reclaims, res.emptyWaits, res.submits)

private structure RxBenchRes where
  curIdx        : UInt32
  matchPkts     : UInt64
  payBytes      : UInt64
  wireBytes     : UInt64
  totalPortPkts : UInt64
  allRxPkts     : UInt64
  allRxBytes    : UInt64
  deriving Inhabited

/-- Unboxed single-function tail-recursive PDMAv3 RX hot loop (zero heap allocation per packet/burst).
    Flushes `CRX_IDX` every 128 descriptors or when ring drains; checks UDP dstPort via 1 aligned `rd32`. -/
private partial def rxBenchLoop (pdmaCrxReg : UInt64) (fport : UInt8) (udpPort : UInt16)
    (portSwapped : UInt32) (endMs : UInt64) (curIdx lastIdx batchCnt : UInt32)
    (matchPkts payBytes wireBytes totalPortPkts allRxPkts allRxBytes : UInt64) (outerIter : UInt32)
    : BaseIO RxBenchRes := do
  let mask := rxRingEntries - 1
  if batchCnt >= 128 then
    Hal.dmb
    Hal.wr32 pdmaCrxReg lastIdx
    let nextIter := outerIter + 1
    if (nextIter &&& 0x1F) == 0 then
      let now ← Hal.timeMs
      if now >= endMs then
        return {
          curIdx := curIdx, matchPkts := matchPkts, payBytes := payBytes,
          wireBytes := wireBytes, totalPortPkts := totalPortPkts,
          allRxPkts := allRxPkts, allRxBytes := allRxBytes }
    rxBenchLoop pdmaCrxReg fport udpPort portSwapped endMs curIdx lastIdx 0
      matchPkts payBytes wireBytes totalPortPkts allRxPkts allRxBytes nextIter
  else
    let descPa := ethRxRingPa + curIdx.toUInt64 * descStride
    let rxd2 ← Hal.rd32 (descPa + 4)
    if (rxd2 &&& ((1 : UInt32) <<< 31)) == 0 then
      if batchCnt > 0 then
        Hal.dmb
        Hal.wr32 pdmaCrxReg lastIdx
      let nextIter := outerIter + 1
      if (nextIter &&& 0x1FF) == 0 then
        let now ← Hal.timeMs
        if now >= endMs then
          return {
            curIdx := curIdx, matchPkts := matchPkts, payBytes := payBytes,
            wireBytes := wireBytes, totalPortPkts := totalPortPkts,
            allRxPkts := allRxPkts, allRxBytes := allRxBytes }
      rxBenchLoop pdmaCrxReg fport udpPort portSwapped endMs curIdx lastIdx 0
        matchPkts payBytes wireBytes totalPortPkts allRxPkts allRxBytes nextIter
    else
      let pktLen := (rxd2 >>> 8) &&& 0xFFFF
      let rxd5 ← Hal.rd32 (descPa + 16)
      let sp := ((rxd5 >>> 26) &&& 0xF).toUInt8
      let sport := if sp == psePortGdma2 || sp == psePortGdma3 then sp else psePortGdma1
      let nextIdx := (curIdx + 1) &&& mask
      let rxd2Rearm : UInt32 := (pktBufStride.toUInt32 <<< 8) -- 0x00080000, DDONE=0
      if sport == fport then
        let tp1 := totalPortPkts + 1
        if udpPort == 0 then
          Hal.wr32 (descPa + 4) rxd2Rearm
          let payAdd := if pktLen > 42 then (pktLen - 42).toUInt64 else 0
          rxBenchLoop pdmaCrxReg fport udpPort portSwapped endMs nextIdx curIdx (batchCnt + 1)
            (matchPkts + 1) (payBytes + payAdd) (wireBytes + pktLen.toUInt64) tp1
            (allRxPkts + 1) (allRxBytes + pktLen.toUInt64) outerIter
        else if pktLen >= 42 then
          let bufPa := (← Hal.rd32 descPa).toUInt64
          let w36 ← Hal.rd32 (bufPa + 36)
          Hal.wr32 (descPa + 4) rxd2Rearm
          if (w36 &&& 0xFFFF) == portSwapped then
            rxBenchLoop pdmaCrxReg fport udpPort portSwapped endMs nextIdx curIdx (batchCnt + 1)
              (matchPkts + 1) (payBytes + (pktLen - 42).toUInt64) (wireBytes + pktLen.toUInt64) tp1
              (allRxPkts + 1) (allRxBytes + pktLen.toUInt64) outerIter
          else
            rxBenchLoop pdmaCrxReg fport udpPort portSwapped endMs nextIdx curIdx (batchCnt + 1)
              matchPkts payBytes wireBytes tp1
              (allRxPkts + 1) (allRxBytes + pktLen.toUInt64) outerIter
        else
          Hal.wr32 (descPa + 4) rxd2Rearm
          rxBenchLoop pdmaCrxReg fport udpPort portSwapped endMs nextIdx curIdx (batchCnt + 1)
            matchPkts payBytes wireBytes tp1
            (allRxPkts + 1) (allRxBytes + pktLen.toUInt64) outerIter
      else
        Hal.wr32 (descPa + 4) rxd2Rearm
        rxBenchLoop pdmaCrxReg fport udpPort portSwapped endMs nextIdx curIdx (batchCnt + 1)
          matchPkts payBytes wireBytes totalPortPkts
          (allRxPkts + 1) (allRxBytes + pktLen.toUInt64) outerIter

/-- Zero-allocation bare-metal 10G RX benchmark on `fport`: drains PDMAv3 RX ring 0 for `durationMs` ms
    and counts IPv4 UDP packets matching `udpPort` (or all frames on `fport` if `udpPort == 0`).
    Returns `(elapsedMs, matchPkts, payBytes, wireBytes, totalPortPkts)`. -/
def rxBenchZeroCopy (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (_dma : @& Hal.BpiDmaArena)
    (fport : UInt8) (udpPort : UInt16) (durationMs : UInt64)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let st ← ethStateRef.get
  if !st.initialized then return (0, 0, 0, 0, 0)
  if isQemuVirt then
    return (durationMs, 1000, 1000 * 1472, 1000 * 1514, 1000)
  let mask := rxRingEntries - 1
  let pdmaCrxReg := win.feBase + pdmaV3BaseOff + pdmaRxCrxIdx 0
  let portSwapped : UInt32 := (((udpPort &&& 0xFF).toUInt32 <<< 8) ||| (udpPort >>> 8).toUInt32)
  let startMs ← Hal.timeMs
  let endMs := startMs + durationMs
  let res ← rxBenchLoop pdmaCrxReg fport udpPort portSwapped endMs (st.rxIdx &&& mask) 0 0 0 0 0 0 0 0 0
  let elapsedMs := (← Hal.timeMs) - startMs
  ethStateRef.set { st with
    rxIdx := res.curIdx
    rxPackets := st.rxPackets + res.allRxPkts
    rxBytes := st.rxBytes + res.allRxBytes }
  return (elapsedMs, res.matchPkts, res.payBytes, res.wireBytes, res.totalPortPkts)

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
    br0 == psePortGdma1 && sw2Ok && br2 == psePortGdma2 && swBadOk && sw1Ok && br1 == psePortGdma1 &&
    selectBridgePort true true == psePortGdma3 &&
    selectBridgePort true false == psePortGdma3 &&
    selectBridgePort false true == psePortGdma2 &&
    selectBridgePort false false == psePortGdma1

  -- 6. Verify MT7988A QDMA disjoint NC DMA layout & descriptor encoding
  let qInitOk ← initQdmaTx true win
  let qTxd3Arm := encodeQdmaTxd3 1514 false
  let qTxd3Cpu := encodeQdmaTxd3 0 true
  let qTxd4G2  := encodeQdmaTxd4 psePortGdma2 0
  let qdmaLayoutOk :=
    qInitOk &&
    rxInitBufPa 1023 + pktBufStride <= qdmaTxRingPa &&
    qdmaTxRingPa + qdmaTxEntries.toUInt64 * descStride <= qdmaFqRingPa &&
    qdmaFqRingPa + qdmaFqEntries.toUInt64 * descStride <= qdmaFqBufPa &&
    qdmaFqBufPa + qdmaFqEntries.toUInt64 * pktBufStride <= qdmaTxBufPa &&
    qdmaTxBufPa + 4 * pktBufStride <= qdmaRxDummyPa &&
    qdmaRxDummyPa + 16 * descStride <= qdmaRxBufPa &&
    qdmaRxBufPa + 16 * pktBufStride <= 0x55000000 &&
    0x55820000 <= ulPoolBufsBase &&
    ulPoolBufsBase + ulPoolCount.toUInt64 * pktBufStride <= ulFreeRingPa &&
    ulFreeRingPa + ulPoolCount.toUInt64 * 4 <= 0x56000000 &&
    ulSlotBasePa + qdmaTxEntries.toUInt64 * 4 <= 0x543D8000 &&
    ((qTxd3Arm >>> 8) &&& 0xFFFF) == 1514 &&
    (qTxd3Arm &&& ((1 : UInt32) <<< 30)) != 0 &&
    (qTxd3Arm &&& ((1 : UInt32) <<< 31)) == 0 &&
    (qTxd3Cpu &&& ((1 : UInt32) <<< 31)) != 0 &&
    qTxd4G2 == 0x40000200

  -- 7. Verify BPI-R4 2-WAN / 4-LAN port-split partition and disjoint VLAN IDs
  let pm := defaultBpiPortMap
  let allRoles := #[
    classifyPort pm psePortGdma3 0, -- SFP1
    classifyPort pm psePortGdma2 0, -- SFP2
    classifyPort pm psePortGdma1 0, -- RJ45 port 0
    classifyPort pm psePortGdma1 1, -- RJ45 port 1
    classifyPort pm psePortGdma1 2, -- RJ45 port 2
    classifyPort pm psePortGdma1 3  -- RJ45 port 3
  ]
  let wanCount := allRoles.foldl (fun n r => if r == .wan then n + 1 else n) 0
  let lanCount := allRoles.foldl (fun n r => if r == .lan then n + 1 else n) 0
  let splitInitOk ← initPortSplitConfig true pm
  let badPmOk := !(← initPortSplitConfig true { pm with lanVid := pm.wanVid })
  let portSplitOk :=
    splitInitOk && badPmOk &&
    validPortSplitVlans pm &&
    pm.wanVid == 2 && pm.lanVid == 1 && pm.wanVid != pm.lanVid &&
    wanCount == 2 && lanCount == 4 &&
    classifyPort pm psePortGdma3 0 == .wan &&
    classifyPort pm psePortGdma1 0 == .wan &&
    classifyPort pm psePortGdma2 0 == .lan &&
    classifyPort pm psePortGdma1 1 == .lan &&
    classifyPort pm psePortGdma1 2 == .lan &&
    classifyPort pm psePortGdma1 3 == .lan &&
    mt7531PortPvid pm 0 == 2 &&
    mt7531PortPvid pm 1 == 1 &&
    mt7531PortPvid pm 2 == 1 &&
    mt7531PortPvid pm 3 == 1 &&
    mt7531PortMatrix pm 0 == 0x40 &&
    mt7531PortMatrix pm 1 == 0x4C &&
    mt7531PortMatrix pm 2 == 0x4A &&
    mt7531PortMatrix pm 3 == 0x46

  let dmaBufOk :=
    (Hal.mintDmaBuf? 0x53FFF800 64 Hal.dmaPoolWifiRx).isNone &&
    (Hal.mintDmaBuf? 0x56000000 64 Hal.dmaPoolWifiRx).isNone &&
    (Hal.mintDmaBuf? 0x559007E0 64 Hal.dmaPoolWifiRx).isNone &&
    (Hal.mintDmaBuf? 0x55900000 2049 Hal.dmaPoolWifiRx).isNone &&
    match Hal.mintDmaBuf? 0x55900080 1514 Hal.dmaPoolWifiRx with
    | some b => b.rawPa == 0x55900080 && b.basePa == 0x55900000 && b.frameLen == 1514 &&
        b.poolId == Hal.dmaPoolWifiRx && (let (p, l, _) := b.consume; p == 0x55900080 && l == 1514)
    | none => false

  -- 8. Verify MT7988A GPIO mode shifts, MT7531 MDIO C22/C45 encoding, PHY LED0 polarity, and QEMU no-ops
  initInternalSwitch true
  initAllSfp10g true win
  let ledOk :=
    gpioModeRegShift 63 == (0x370, 28) &&
    gpioModeRegShift 64 == (0x380, 0) &&
    gpioModeRegShift 65 == (0x380, 4) &&
    gpioModeRegShift 66 == (0x380, 8) &&
    gpioModeRegShift 67 == (0x380, 12) &&
    gpioModeRegShift 79 == (0x390, 28) &&
    encodeGswMdioCmd false 0 2 phyMmdVend2 phyLed0OnCtrlReg ==
      ((0x80000000 : UInt32) ||| ((0x1F : UInt32) <<< 25) ||| ((2 : UInt32) <<< 20) ||| 0x0024) &&
    encodeGswMdioCmd false 1 2 phyMmdVend2 0x8007 ==
      ((0x80000000 : UInt32) ||| ((1 : UInt32) <<< 18) ||| ((0x1F : UInt32) <<< 25) ||| ((2 : UInt32) <<< 20) ||| 0x8007) &&
    encodeGswMdioCmd false 2 2 phyMmdVend2 0 ==
      ((0x80000000 : UInt32) ||| ((2 : UInt32) <<< 18) ||| ((0x1F : UInt32) <<< 25) ||| ((2 : UInt32) <<< 20)) &&
    encodeGswMdioCmd true 2 3 1 0 ==
      ((0x80000000 : UInt32) ||| ((1 : UInt32) <<< 16) ||| ((2 : UInt32) <<< 18) ||| ((1 : UInt32) <<< 25) ||| ((3 : UInt32) <<< 20)) &&
    mt7988PhyLed0OnCtrl 0x0000 0x5 0 == 0x8007 &&
    mt7988PhyLed0OnCtrl 0x0000 0x5 1 == 0xC007 &&
    mt7988PhyLed0OnCtrl 0x0000 0x5 2 == 0x8007 &&
    mt7988PhyLed0OnCtrl 0x0000 0x5 3 == 0xC007 &&
    mt7988PhyLed0OnCtrl 0x1200 0x5 0 == 0x9207 &&
    mt7988PhyLed0OnCtrl 0x1200 0x5 1 == 0xD207

  let ok := initOk && descOk && tagOk && txOk && rxOk && rxLayoutOk && backpressureOk && sfpMetaOk && qdmaLayoutOk && portSplitOk && dmaBufOk && ledOk
  Console.puts scratchBase "BPI-R4 MtkEth     : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end MtkEth

end SiloEl2
