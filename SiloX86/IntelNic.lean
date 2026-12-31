import Init.Data.MutByteSlice
import SiloX86.Hal
import SiloX86.Pci

/-! # SiloX86.IntelNic — Pure-Lean 4 Multi-Port Polling Driver for Intel X553 (`ixgbe`), I225-V (`igc`), and 82576 (`igb`)

Uses Intel's unified 16-byte Advanced Descriptor format across all three controller families
with pre-allocated non-cached/coherent DMA rings below 2 GiB (zero heap allocations on the
forwarding and benchmark fast paths). -/

namespace SiloX86

namespace IntelNic

def maxPorts     : Nat    := 8
def portStride   : UInt64 := 0x220000 -- 2.125 MiB per port (8 ports = 17 MiB <= 32 MiB DMA arena)
def ringEntries  : UInt32 := 512
def descStride   : UInt64 := 16
def pktBufStride : UInt64 := 2048

@[inline] def rxRingPa (dmaBase : UInt64) (p : Nat) : UInt64 :=
  dmaBase + p.toUInt64 * portStride

@[inline] def txRingPa (dmaBase : UInt64) (p : Nat) : UInt64 :=
  rxRingPa dmaBase p + 0x2000

@[inline] def rxBufPa (dmaBase : UInt64) (p i : Nat) : UInt64 :=
  rxRingPa dmaBase p + 0x4000 + i.toUInt64 * pktBufStride

@[inline] def txBufPa (dmaBase : UInt64) (p i : Nat) : UInt64 :=
  rxRingPa dmaBase p + 0x104000 + i.toUInt64 * pktBufStride

-- Shadow buffer-address tables for zero-copy RX↔TX DMA buffer swapping (strictly inside portStride 0x220000)
@[inline] def rxSlotBufPa (dmaBase : UInt64) (p i : Nat) : UInt64 :=
  rxRingPa dmaBase p + 0x204000 + i.toUInt64 * 8

@[inline] def txSlotBufPa (dmaBase : UInt64) (p i : Nat) : UInt64 :=
  rxRingPa dmaBase p + 0x205000 + i.toUInt64 * 8

-- Zero-allocation 2-way set-associative L2 MAC FDB in DMA arena (`0x01320000` offset, strictly above BlockDev & Nat44)
def fdbOffset : UInt64 := 0x01320000
def fdbBytes  : UInt64 := 0x1000

@[inline] def fdbBasePa (dmaBase : UInt64) : UInt64 :=
  dmaBase + fdbOffset

def fdbClear (dmaBase : UInt64) : BaseIO Unit := do
  if dmaBase != 0 then
    Hal.memzero (fdbBasePa dmaBase) fdbBytes

@[inline] def readMac48Pa (pa : UInt64) : BaseIO UInt64 := do
  let lo ← Hal.rd32 pa
  let hi ← Hal.rd16 (pa + 4)
  return lo.toUInt64 ||| (hi.toUInt64 <<< 32)

@[inline] def mac48OfBytes (b : @& ByteArray) (off : Nat) : UInt64 :=
  if off + 6 > b.size then 0
  else
    (b.get! off).toUInt64 |||
    ((b.get! (off + 1)).toUInt64 <<< 8) |||
    ((b.get! (off + 2)).toUInt64 <<< 16) |||
    ((b.get! (off + 3)).toUInt64 <<< 24) |||
    ((b.get! (off + 4)).toUInt64 <<< 32) |||
    ((b.get! (off + 5)).toUInt64 <<< 40)

@[inline] def fdbHash (mac48 : UInt64) : UInt64 :=
  ((mac48 >>> 40) ^^^ (mac48 >>> 32) ^^^ (mac48 >>> 24) ^^^
   (mac48 >>> 16) ^^^ (mac48 >>> 8) ^^^ mac48) &&& 0xFF

def fdbLearnMac48 (dmaBase mac48 : UInt64) (srcPort : Nat) : BaseIO Unit := do
  if dmaBase == 0 || mac48 == 0 || (mac48 &&& 1) != 0 then return ()
  let bucketPa := fdbBasePa dmaBase + (fdbHash mac48) * 16
  let m48 := mac48 &&& 0xFFFFFFFFFFFF
  let entry : UInt64 := ((1 : UInt64) <<< 63) ||| ((srcPort.toUInt64 &&& 0xFF) <<< 48) ||| m48
  let e0 ← Hal.rd64 bucketPa
  if (e0 &&& ((1 : UInt64) <<< 63)) == 0 || (e0 &&& 0xFFFFFFFFFFFF) == m48 then
    Hal.wr64 bucketPa entry
  else
    let e1 ← Hal.rd64 (bucketPa + 8)
    if (e1 &&& ((1 : UInt64) <<< 63)) == 0 || (e1 &&& 0xFFFFFFFFFFFF) == m48 then
      Hal.wr64 (bucketPa + 8) entry
    else
      Hal.wr64 bucketPa entry

def fdbLookupDestMask (dmaBase da48 : UInt64) (activeMask : UInt32) (srcPort : Nat) : BaseIO UInt32 := do
  let srcBit : UInt32 := (1 : UInt32) <<< srcPort.toUInt32
  let floodMask : UInt32 := activeMask &&& (~~~srcBit)
  if dmaBase == 0 || da48 == 0 || (da48 &&& 1) != 0 then
    return floodMask
  let m48 := da48 &&& 0xFFFFFFFFFFFF
  let bucketPa := fdbBasePa dmaBase + (fdbHash m48) * 16
  let e0 ← Hal.rd64 bucketPa
  if (e0 &&& ((1 : UInt64) <<< 63)) != 0 && (e0 &&& 0xFFFFFFFFFFFF) == m48 then
    let dstPort := ((e0 >>> 48) &&& 0xFF).toNat
    if dstPort == srcPort then return 0
    let dstBit : UInt32 := (1 : UInt32) <<< dstPort.toUInt32
    return if (activeMask &&& dstBit) != 0 then dstBit else floodMask
  let e1 ← Hal.rd64 (bucketPa + 8)
  if (e1 &&& ((1 : UInt64) <<< 63)) != 0 && (e1 &&& 0xFFFFFFFFFFFF) == m48 then
    let dstPort := ((e1 >>> 48) &&& 0xFF).toNat
    if dstPort == srcPort then return 0
    let dstBit : UInt32 := (1 : UInt32) <<< dstPort.toUInt32
    return if (activeMask &&& dstBit) != 0 then dstBit else floodMask
  return floodMask

-- Unified 16-byte Advanced TX Data Descriptor command/olinfo encoding
-- DEXT (bit 29) | RS (bit 27) | IFCS (bit 25) | EOP (bit 24) | DTYP_DATA (0x3 << 20)
def advTxdCmdBase : UInt32 := 0x2B300000

@[inline] def encodeAdvTxdCmdLen (pktLen : UInt32) : UInt32 :=
  (pktLen &&& 0xFFFF) ||| advTxdCmdBase

@[inline] def encodeAdvTxdOlInfo (pktLen : UInt32) : UInt32 :=
  (pktLen &&& 0x3FFFF) <<< 14

-- `igb` (82576) / `igc` (I225-V / I226) register offsets
def regIgbCtrl    : UInt64 := 0x00000
def regIgbStatus  : UInt64 := 0x00008
def regIgbCtrlExt : UInt64 := 0x00018
def regIgbMdic    : UInt64 := 0x00020
def regIgbImc     : UInt64 := 0x000D8
def regIgbLedctl  : UInt64 := 0x00E00
def regIgcPhpm    : UInt64 := 0x00E14
def regIgbRctl    : UInt64 := 0x00100
def regIgbTctl    : UInt64 := 0x00400
def regIgbTipg    : UInt64 := 0x00410
def regIgbCrcerrs : UInt64 := 0x04000
def regIgbMpc     : UInt64 := 0x04010
def regIgbRal0    : UInt64 := 0x05400
def regIgbRah0    : UInt64 := 0x05404
def regIgbRdbal0  : UInt64 := 0x0C000
def regIgbRdbah0  : UInt64 := 0x0C004
def regIgbRdlen0  : UInt64 := 0x0C008
def regIgbSrrctl0 : UInt64 := 0x0C00C
def regIgbRdh0    : UInt64 := 0x0C010
def regIgbRdt0    : UInt64 := 0x0C018
def regIgbRxdctl0 : UInt64 := 0x0C028
def regIgbTdbal0  : UInt64 := 0x0E000
def regIgbTdbah0  : UInt64 := 0x0E004
def regIgbTdlen0  : UInt64 := 0x0E008
def regIgbTdh0    : UInt64 := 0x0E010
def regIgbTdt0    : UInt64 := 0x0E018
def regIgbTxdctl0 : UInt64 := 0x0E028

-- `ixgbe` (Intel X553 10GbE SFP+ / 1GbE combo) register offsets
def regIxCtrl        : UInt64 := 0x00000
def regIxStatus      : UInt64 := 0x00008
def regIxCtrlExt     : UInt64 := 0x00018
def regIxEsdp        : UInt64 := 0x00020
def regIxLedctl      : UInt64 := 0x00200
def regIxEimc        : UInt64 := 0x00888
def regIxRdbal0      : UInt64 := 0x01000
def regIxRdbah0      : UInt64 := 0x01004
def regIxRdlen0      : UInt64 := 0x01008
def regIxRdh0        : UInt64 := 0x01010
def regIxSrrctl0     : UInt64 := 0x01014
def regIxRdt0        : UInt64 := 0x01018
def regIxRxdctl0     : UInt64 := 0x01028
def regIxRdrxctl     : UInt64 := 0x02F00
def regIxRxctrl      : UInt64 := 0x03000
def regIxMpc0        : UInt64 := 0x03FA0
def regIxRxpbsize0   : UInt64 := 0x03C00
def regIxCrcerrs     : UInt64 := 0x04000
def regIxHlreg0      : UInt64 := 0x04240
def regIxLinks       : UInt64 := 0x042A4
def regIxLinks2      : UInt64 := 0x04324
def regIxRttdcs      : UInt64 := 0x04900
def regIxTxpbthresh0 : UInt64 := 0x04950
def regIxDmatxctl    : UInt64 := 0x04A80
def regIxFctrl       : UInt64 := 0x05080
def regIxRal0Alt     : UInt64 := 0x05400
def regIxRah0Alt     : UInt64 := 0x05404
def regIxTdbal0      : UInt64 := 0x06000
def regIxTdbah0      : UInt64 := 0x06004
def regIxTdlen0      : UInt64 := 0x06008
def regIxTdh0        : UInt64 := 0x06010
def regIxTdt0        : UInt64 := 0x06018
def regIxTxdctl0     : UInt64 := 0x06028
def regIxMtqc        : UInt64 := 0x08120
def regIxSecrxctrl   : UInt64 := 0x08D00
def regIxRal0        : UInt64 := 0x0A200
def regIxRah0        : UInt64 := 0x0A204
def regIxTxpbsize0   : UInt64 := 0x0CC00
def regIxIosfCtrl    : UInt64 := 0x11144
def regIxIosfData    : UInt64 := 0x11148
def regIxNwMngIfSel  : UInt64 := 0x11178
def regIxI2cctl      : UInt64 := 0x15F5C
def regIxSwfwSyncA   : UInt64 := 0x15F78

structure PortState where
  nic         : Pci.PciNic
  mac         : ByteArray := ByteArray.mk #[0x02, 0x51, 0x61, 0x00, 0x00, 0x00]
  mac48       : UInt64    := 0x000000615102
  dmaBase     : UInt64    := 0
  rxCur       : UInt32    := 0
  txTail      : UInt32    := 0
  txCachedTdh : UInt32    := 0
  linkUp      : Bool      := false
  speedMbps   : UInt32    := 0
  rxPkts      : UInt64    := 0
  txPkts      : UInt64    := 0
  rxBytes     : UInt64    := 0
  txBytes     : UInt64    := 0
  txDrops     : UInt64    := 0
  rxCrcErrs   : UInt64    := 0
  rxMissed    : UInt64    := 0
  origLedctl  : UInt32    := 0
  initialized : Bool      := false
  deriving Inhabited

initialize portsRef : IO.Ref (Array PortState) ← IO.mkRef #[]

structure PeerEntry where
  portIdx : Nat
  mac48   : UInt64    := 0
  ip      : UInt32    := 0
  lastMs  : UInt64    := 0
  pkts    : UInt64    := 0
  hint    : String    := "L2"
  deriving Inhabited

initialize peersRef : IO.Ref (Array PeerEntry) ← IO.mkRef #[]

def getPorts : BaseIO (Array PortState) := portsRef.get

def getPort? (idx : Nat) : BaseIO (Option PortState) := do
  let ps ← portsRef.get
  return ps[idx]?

def portCount : BaseIO Nat := do
  return (← portsRef.get).size

def faceplateName (nic : Pci.PciNic) (idx : Nat) : String :=
  if nic.bus == 2 && nic.func == 0 then "WAN1(1G)"
  else if nic.bus == 2 && nic.func == 1 then "WAN2(1G)"
  else if nic.bus == 3 && nic.func == 0 then "OPT1(10G)"
  else if nic.bus == 3 && nic.func == 1 then "OPT2(10G)"
  else if nic.bus == 4 then "LAN1(2.5G)"
  else if nic.bus == 5 then "LAN2(2.5G)"
  else if nic.bus == 6 then "LAN3(2.5G)"
  else if nic.bus == 7 then "LAN4(2.5G)"
  else "PORT" ++ Nat.repr idx

private def macEq (a b : @& ByteArray) : Bool :=
  a.size >= 6 && b.size >= 6 &&
  a.get! 0 == b.get! 0 && a.get! 1 == b.get! 1 && a.get! 2 == b.get! 2 &&
  a.get! 3 == b.get! 3 && a.get! 4 == b.get! 4 && a.get! 5 == b.get! 5

private def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s
  else s ++ String.ofList (List.replicate (w - s.length) ' ')

private def fmtIpv4 (ip : UInt32) : String :=
  if ip == 0 then "-"
  else
    Nat.repr ((ip >>> 24) &&& (0xFF : UInt32)).toNat ++ "." ++
    Nat.repr ((ip >>> 16) &&& (0xFF : UInt32)).toNat ++ "." ++
    Nat.repr ((ip >>> 8) &&& (0xFF : UInt32)).toNat ++ "." ++
    Nat.repr (ip &&& (0xFF : UInt32)).toNat

private def macFromRalRah (ral rah : UInt32) : ByteArray :=
  ByteArray.mk #[
    (ral &&& 0xFF).toUInt8,
    ((ral >>> 8) &&& 0xFF).toUInt8,
    ((ral >>> 16) &&& 0xFF).toUInt8,
    ((ral >>> 24) &&& 0xFF).toUInt8,
    (rah &&& 0xFF).toUInt8,
    ((rah >>> 8) &&& 0xFF).toUInt8 ]

private def isValidMac (m : ByteArray) : Bool :=
  if m.size < 6 then false
  else
    let allZero := m.get! 0 == 0 && m.get! 1 == 0 && m.get! 2 == 0 &&
                   m.get! 3 == 0 && m.get! 4 == 0 && m.get! 5 == 0
    let allFf   := m.get! 0 == 0xFF && m.get! 1 == 0xFF && m.get! 2 == 0xFF &&
                   m.get! 3 == 0xFF && m.get! 4 == 0xFF && m.get! 5 == 0xFF
    let isMcast := (m.get! 0 &&& 1) != 0
    !allZero && !allFf && !isMcast

private def ralOfMac (m : ByteArray) : UInt32 :=
  (m.get! 0).toUInt32 ||| ((m.get! 1).toUInt32 <<< 8) |||
  ((m.get! 2).toUInt32 <<< 16) ||| ((m.get! 3).toUInt32 <<< 24)

private def rahOfMac (m : ByteArray) : UInt32 :=
  (m.get! 4).toUInt32 ||| ((m.get! 5).toUInt32 <<< 8) ||| 0x80000000

@[inline] def isValidMac48 (m48 : UInt64) : Bool :=
  let m := m48 &&& 0xFFFFFFFFFFFF
  m != 0 && m != 0xFFFFFFFFFFFF && (m &&& 1) == 0

def formatMac48 (m48 : UInt64) : String :=
  Hal.hexU8 (m48 &&& 0xFF).toUInt8 ++ ":" ++
  Hal.hexU8 ((m48 >>> 8) &&& 0xFF).toUInt8 ++ ":" ++
  Hal.hexU8 ((m48 >>> 16) &&& 0xFF).toUInt8 ++ ":" ++
  Hal.hexU8 ((m48 >>> 24) &&& 0xFF).toUInt8 ++ ":" ++
  Hal.hexU8 ((m48 >>> 32) &&& 0xFF).toUInt8 ++ ":" ++
  Hal.hexU8 ((m48 >>> 40) &&& 0xFF).toUInt8

def formatMac (m : ByteArray) : String :=
  if m.size < 6 then "00:00:00:00:00:00"
  else formatMac48 (mac48OfBytes m 0)

@[inline] def rdtOff (fam : Pci.NicFamily) : UInt64 :=
  if fam == .ixgbe then regIxRdt0 else regIgbRdt0

@[inline] def tdtOff (fam : Pci.NicFamily) : UInt64 :=
  if fam == .ixgbe then regIxTdt0 else regIgbTdt0

@[inline] def tdhOff (fam : Pci.NicFamily) : UInt64 :=
  if fam == .ixgbe then regIxTdh0 else regIgbTdh0

private def initRxDescriptors (dmaBase : UInt64) (p : Nat) : BaseIO Unit := do
  let rBase := rxRingPa dmaBase p
  for i in [:ringEntries.toNat] do
    let dPa := rBase + i.toUInt64 * descStride
    let bPa := rxBufPa dmaBase p i
    Hal.wr64 (rxSlotBufPa dmaBase p i) bPa
    Hal.wr64 (dPa + 0) bPa
    Hal.wr64 (dPa + 8) 0
  Hal.mfence

private def initTxDescriptors (dmaBase : UInt64) (p : Nat) : BaseIO Unit := do
  let tBase := txRingPa dmaBase p
  for i in [:ringEntries.toNat] do
    let dPa := tBase + i.toUInt64 * descStride
    let bPa := txBufPa dmaBase p i
    Hal.wr64 (txSlotBufPa dmaBase p i) bPa
    Hal.wr64 (dPa + 0) bPa
    Hal.wr32 (dPa + 8) 0
    Hal.wr32 (dPa + 12) 0x1 -- DD=1 marks initial TX slots idle and safe for zero-copy swap
  Hal.mfence

private def readLinkHw (nic : Pci.PciNic) : BaseIO (Bool × UInt32) := do
  let bar := nic.bar0Pa
  if nic.family == .ixgbe then
    -- IXGBE_LINKS is latch-low; read twice back-to-back per Linux ixgbe_check_mac_link_generic
    let _ ← Hal.rd32 (bar + regIxLinks)
    let links ← Hal.rd32 (bar + regIxLinks)
    let up := (links &&& ((1 : UInt32) <<< 30)) != 0
    let spdBits := (links >>> 28) &&& 0x3
    let nonStd := (links &&& (0x08000000 : UInt32)) != 0
    let mbps : UInt32 :=
      if !up then 0
      else if spdBits == 3 then (if nonStd then 2500 else 10000)
      else if spdBits == 2 then 1000
      else if spdBits == 1 then (if nonStd then 5000 else 100)
      else 0
    return (up, mbps)
  else
    let sts ← Hal.rd32 (bar + regIgbStatus)
    let up := (sts &&& 0x2) != 0
    let spdBits := (sts >>> 6) &&& 0x3
    let mbps : UInt32 :=
      if !up then 0
      else if spdBits == 2 then
        if nic.family == .igc && (sts &&& 0x00400000) != 0 then 2500 else 1000
      else if spdBits == 1 then 100
      else 10
    return (up, mbps)

def mdicRead (bar : UInt64) (phyAddr reg : UInt32) : BaseIO UInt32 := do
  -- OP_READ (2 << 26) | PHYADD << 21 | REG << 16
  let cmd : UInt32 := (2 : UInt32) <<< 26 ||| ((phyAddr &&& 0x1F) <<< 21) ||| ((reg &&& 0x1F) <<< 16)
  Hal.wr32 (bar + regIgbMdic) cmd
  let mut v : UInt32 := 0
  for _ in [:50] do
    v ← Hal.rd32 (bar + regIgbMdic)
    if (v &&& 0x10000000) != 0 then return v
    Hal.delayUs 100
  return v

def mdicWrite (bar : UInt64) (phyAddr reg data : UInt32) : BaseIO UInt32 := do
  let cmd : UInt32 := (1 : UInt32) <<< 26 ||| ((phyAddr &&& 0x1F) <<< 21) |||
    ((reg &&& 0x1F) <<< 16) ||| (data &&& 0xFFFF)
  Hal.wr32 (bar + regIgbMdic) cmd
  let mut v : UInt32 := 0
  for _ in [:50] do
    v ← Hal.rd32 (bar + regIgbMdic)
    if (v &&& 0x10000000) != 0 then return v
    Hal.delayUs 100
  return v

private def readMmdReg (bar : UInt64) (phyAddr mmd reg : UInt32) : BaseIO UInt16 := do
  let _ ← mdicWrite bar phyAddr 13 mmd
  let _ ← mdicWrite bar phyAddr 14 reg
  let _ ← mdicWrite bar phyAddr 13 (0x4000 ||| mmd)
  let v ← mdicRead bar phyAddr 14
  return (v &&& 0xFFFF).toUInt16

private def writeMmdReg (bar : UInt64) (phyAddr mmd reg val : UInt32) : BaseIO Unit := do
  let _ ← mdicWrite bar phyAddr 13 mmd
  let _ ← mdicWrite bar phyAddr 14 reg
  let _ ← mdicWrite bar phyAddr 13 (0x4000 ||| mmd)
  let _ ← mdicWrite bar phyAddr 14 (val &&& 0xFFFF)

def ixgbeReadIosf (bar : UInt64) (regAddr target : UInt32) : BaseIO UInt32 := do
  for _ in [:50] do
    let v ← Hal.rd32 (bar + regIxIosfCtrl)
    if (v &&& (0x80000000 : UInt32)) == 0 then break
    Hal.delayUs 100
  let cmd : UInt32 := (regAddr &&& (0xFFFF : UInt32)) ||| ((target &&& (0x7 : UInt32)) <<< 28)
  Hal.wr32 (bar + regIxIosfCtrl) cmd
  for _ in [:50] do
    let v ← Hal.rd32 (bar + regIxIosfCtrl)
    if (v &&& (0x80000000 : UInt32)) == 0 then break
    Hal.delayUs 100
  Hal.rd32 (bar + regIxIosfData)

def ixgbeWriteIosf (bar : UInt64) (regAddr target data : UInt32) : BaseIO UInt32 := do
  for _ in [:50] do
    let v ← Hal.rd32 (bar + regIxIosfCtrl)
    if (v &&& (0x80000000 : UInt32)) == 0 then break
    Hal.delayUs 100
  let cmd : UInt32 := (regAddr &&& (0xFFFF : UInt32)) ||| ((target &&& (0x7 : UInt32)) <<< 28)
  Hal.wr32 (bar + regIxIosfCtrl) cmd
  Hal.wr32 (bar + regIxIosfData) data
  let mut st : UInt32 := 0
  for _ in [:50] do
    st ← Hal.rd32 (bar + regIxIosfCtrl)
    if (st &&& (0x80000000 : UInt32)) == 0 then break
    Hal.delayUs 100
  return st

/-- Configures X553 native SFP+ (`0x15c4`) internal KR/SFI PHY and triggers `TETH_AN_RESTART` + `FW_AN_RESTART`.
    Modes: 0=da, 1=sr, 2=lr, 3=1g, 4=an, 5=2g5, 6=sgmii. Returns `(stResp1, stResp2, stResp3)`. -/
private def setupSfiBar (bar : UInt64) (lanFunc : UInt8) (mode : UInt32) : BaseIO (UInt32 × UInt32 × UInt32) := do
  let regLc1  : UInt32 := if lanFunc == 0 then 0x420C else 0x820C
  let regSt20 : UInt32 := if lanFunc == 0 then 0x5054 else 0x9054
  let st20 ← ixgbeReadIosf bar regSt20 0
  let clearMask : UInt32 := 0x7E300000
  let modeBits : UInt32 :=
    if mode == 0 then 0x30000000      -- 10G DA
    else if mode == 1 then 0x30100000 -- 10G SR
    else if mode == 2 then 0x30200000 -- 10G LR
    else if mode == 3 then 0x20100000 -- 1G SR
    else if mode == 5 then 0x70100000 -- 2.5G SR
    else if mode == 6 then 0x46000000 -- SPEED_AN | AN37_EN | SGMII_EN
    else 0x48100000                   -- AN + AN_EN + SR
  let r1 ← ixgbeWriteIosf bar regSt20 0 ((st20 &&& (~~~clearMask)) ||| modeBits)
  let lc1 ← ixgbeReadIosf bar regLc1 0
  let lc1Base :=
    if mode == 4 then lc1 ||| (0x20000000 : UInt32) -- TETH_AN_ENABLE
    else if mode == 6 then
      (lc1 &&& (~~~(0x20000700 : UInt32))) ||| (0x00003000 : UInt32) -- SGMII_EN | CLAUSE_37_EN
    else lc1 &&& (~~~(0x20000000 : UInt32))
  let r2 ← ixgbeWriteIosf bar regLc1 0 (lc1Base ||| (0x80000000 : UInt32)) -- TETH_AN_RESTART
  let st20b ← ixgbeReadIosf bar regSt20 0
  let r3 ← ixgbeWriteIosf bar regSt20 0 (st20b ||| (0x80000000 : UInt32)) -- FW_AN_RESTART
  return (r1, r2, r3)

def ixgbeSetupSfi (portIdx : Nat) (mode : UInt32) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "IXSFI ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    let (r1, r2, r3) ← setupSfiBar bar st.nic.func mode
    Hal.delayMs 300
    let (up, mbps) ← readLinkHw st.nic
    portsRef.set (ps.set portIdx { st with linkUp := up, speedMbps := mbps })
    let _ ← Hal.rd32 (bar + regIxLinks)
    let links ← Hal.rd32 (bar + regIxLinks)
    let regS1   : UInt32 := if st.nic.func == 0 then 0x4200 else 0x8200
    let regLc1  : UInt32 := if st.nic.func == 0 then 0x420C else 0x820C
    let regSt20 : UInt32 := if st.nic.func == 0 then 0x5054 else 0x9054
    let s1 ← ixgbeReadIosf bar regS1 0
    let lc1 ← ixgbeReadIosf bar regLc1 0
    let st20 ← ixgbeReadIosf bar regSt20 0
    let modeName :=
      if mode == 0 then "da" else if mode == 1 then "sr"
      else if mode == 2 then "lr" else if mode == 3 then "1g"
      else if mode == 5 then "2g5" else if mode == 6 then "sgmii" else "an"
    return "IXSFI OK port=" ++ Nat.repr portIdx ++ " mode=" ++ modeName ++
      " resp=" ++ Nat.repr ((r1 >>> 18) &&& 3).toNat ++ "/" ++
      Nat.repr ((r2 >>> 18) &&& 3).toNat ++ "/" ++
      Nat.repr ((r3 >>> 18) &&& 3).toNat ++
      " link=" ++ (if up then "UP" else "DOWN") ++ " speed=" ++ Nat.repr mbps.toNat ++ "M" ++
      " LINKS=0x" ++ Hal.hexU32 links ++
      " KRM_S1=0x" ++ Hal.hexU32 s1 ++
      " KRM_LC1=0x" ++ Hal.hexU32 lc1 ++
      " KRM_ST20=0x" ++ Hal.hexU32 st20 ++ "\n"
  return "IXSFI ERR invalid port\n"

-- X550 I2CCTL bit-bang helpers (`0x15F5C`)
private def i2cBbEn    : UInt32 := 0x0100
private def i2cClkOut  : UInt32 := 0x0200
private def i2cDataOut : UInt32 := 0x0400
private def i2cDataOeN : UInt32 := 0x0800
private def i2cDataIn  : UInt32 := 0x1000
private def i2cClkOeN  : UInt32 := 0x2000
private def i2cClkIn   : UInt32 := 0x4000

private def i2cSetData (bar : UInt64) (cur : UInt32) (high : Bool) : BaseIO UInt32 := do
  let v0 := (if high then cur ||| i2cDataOut else cur &&& (~~~i2cDataOut)) &&& (~~~i2cDataOeN)
  Hal.wr32 (bar + regIxI2cctl) v0
  Hal.delayUs 5
  return v0

private def i2cRaiseClk (bar : UInt64) (cur : UInt32) : BaseIO UInt32 := do
  let mut v := cur ||| i2cClkOeN
  Hal.wr32 (bar + regIxI2cctl) v
  v := v ||| i2cClkOut
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  for _ in [:20] do
    let r ← Hal.rd32 (bar + regIxI2cctl)
    if (r &&& i2cClkIn) != 0 then break
    Hal.delayUs 5
  return v

private def i2cLowerClk (bar : UInt64) (cur : UInt32) : BaseIO UInt32 := do
  let v := cur &&& (~~~i2cClkOut) &&& (~~~i2cClkOeN)
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  return v

private def i2cStart (bar : UInt64) (cur : UInt32) : BaseIO UInt32 := do
  let mut v ← i2cSetData bar cur true
  v ← i2cRaiseClk bar v
  v ← i2cSetData bar v false
  v ← i2cLowerClk bar v
  return v

private def i2cStop (bar : UInt64) (cur : UInt32) : BaseIO UInt32 := do
  let mut v ← i2cSetData bar cur false
  v ← i2cRaiseClk bar v
  v ← i2cSetData bar v true
  Hal.delayUs 5
  return v

private def i2cWriteByte (bar : UInt64) (cur : UInt32) (b : UInt8) : BaseIO (UInt32 × Bool) := do
  let mut v := cur
  for i in [:8] do
    let bit := ((b >>> (7 - i).toUInt8) &&& 1) != 0
    v ← i2cSetData bar v bit
    v ← i2cRaiseClk bar v
    v ← i2cLowerClk bar v
  -- Release SDA for ACK
  v := v ||| i2cDataOeN
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  v ← i2cRaiseClk bar v
  let r ← Hal.rd32 (bar + regIxI2cctl)
  let ack := (r &&& i2cDataIn) == 0
  v ← i2cLowerClk bar v
  return (v, ack)

private def i2cReadByte (bar : UInt64) (cur : UInt32) (sendAck : Bool) : BaseIO (UInt32 × UInt8) := do
  let mut v := cur ||| i2cDataOeN
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  let mut out : UInt8 := 0
  for _ in [:8] do
    v ← i2cRaiseClk bar v
    let r ← Hal.rd32 (bar + regIxI2cctl)
    let bit : UInt8 := if (r &&& i2cDataIn) != 0 then 1 else 0
    out := (out <<< 1) ||| bit
    v ← i2cLowerClk bar v
  v ← i2cSetData bar v (!sendAck)
  v ← i2cRaiseClk bar v
  v ← i2cLowerClk bar v
  return (v, out)

private def sanitizeAscii (bs : @& ByteArray) (off len : Nat) : String := Id.run do
  let mut s := ""
  for i in [:len] do
    if off + i < bs.size then
      let c := bs.get! (off + i)
      s := s.push (if c >= 0x20 && c <= 0x7E then Char.ofNat c.toNat else '.')
  return s

private def i2cReadBlock (bar : UInt64) (devAddr startOff : UInt8) (len : Nat)
    : BaseIO (Option ByteArray) := do
  let orig ← Hal.rd32 (bar + regIxI2cctl)
  let mut v := orig ||| i2cBbEn
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  v ← i2cStart bar v
  let (v1, ack1) ← i2cWriteByte bar v devAddr
  if !ack1 then
    let _ ← i2cStop bar v1
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayMs 1
    return none
  let (v2, ack2) ← i2cWriteByte bar v1 startOff
  if !ack2 then
    let _ ← i2cStop bar v2
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayMs 1
    return none
  v ← i2cStart bar v2
  let (v3, ack3) ← i2cWriteByte bar v (devAddr ||| (1 : UInt8))
  if !ack3 then
    let _ ← i2cStop bar v3
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayMs 1
    return none
  let mut buf := ByteArray.emptyWithCapacity len
  let mut vc := v3
  for i in [:len] do
    let (vn, b) ← i2cReadByte bar vc (i + 1 < len)
    vc := vn
    buf := buf.push b
  let _ ← i2cStop bar vc
  Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
  Hal.delayMs 1
  return some buf

private def i2cWriteReg (bar : UInt64) (devAddr regOff val : UInt8) : BaseIO Bool := do
  let orig ← Hal.rd32 (bar + regIxI2cctl)
  let mut v := orig ||| i2cBbEn
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  v ← i2cStart bar v
  let (v1, ack1) ← i2cWriteByte bar v devAddr
  if !ack1 then
    let _ ← i2cStop bar v1
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayMs 1
    return false
  let (v2, ack2) ← i2cWriteByte bar v1 regOff
  if !ack2 then
    let _ ← i2cStop bar v2
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayMs 1
    return false
  let (v3, ack3) ← i2cWriteByte bar v2 val
  let _ ← i2cStop bar v3
  Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
  Hal.delayMs 1
  return ack3

private def i2cProbeAddr (bar : UInt64) (devAddr : UInt8) : BaseIO Bool := do
  let orig ← Hal.rd32 (bar + regIxI2cctl)
  let mut v := orig ||| i2cBbEn
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  v ← i2cStart bar v
  let (v1, ack) ← i2cWriteByte bar v devAddr
  let _ ← i2cStop bar v1
  Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
  Hal.delayUs 200
  return ack

private def i2cC22Read (bar : UInt64) (devAddr reg : UInt8) : BaseIO (Option UInt16) := do
  let orig ← Hal.rd32 (bar + regIxI2cctl)
  let mut v := orig ||| i2cBbEn
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  v ← i2cStart bar v
  let (v1, ack1) ← i2cWriteByte bar v devAddr
  if !ack1 then
    let _ ← i2cStop bar v1
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return none
  let (v2, ack2) ← i2cWriteByte bar v1 reg
  if !ack2 then
    let _ ← i2cStop bar v2
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return none
  v ← i2cStart bar v2
  let (v3, ack3) ← i2cWriteByte bar v (devAddr ||| (1 : UInt8))
  if !ack3 then
    let _ ← i2cStop bar v3
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return none
  let (v4, hi) ← i2cReadByte bar v3 true
  let (v5, lo) ← i2cReadByte bar v4 false
  let _ ← i2cStop bar v5
  Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
  Hal.delayUs 200
  return some ((hi.toUInt16 <<< 8) ||| lo.toUInt16)

private def i2cC22Write (bar : UInt64) (devAddr reg : UInt8) (val : UInt16) : BaseIO Bool := do
  let orig ← Hal.rd32 (bar + regIxI2cctl)
  let mut v := orig ||| i2cBbEn
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  v ← i2cStart bar v
  let (v1, ack1) ← i2cWriteByte bar v devAddr
  if !ack1 then
    let _ ← i2cStop bar v1
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return false
  let (v2, ack2) ← i2cWriteByte bar v1 reg
  if !ack2 then
    let _ ← i2cStop bar v2
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return false
  let (v3, ack3) ← i2cWriteByte bar v2 (val >>> 8).toUInt8
  if !ack3 then
    let _ ← i2cStop bar v3
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return false
  let (v4, ack4) ← i2cWriteByte bar v3 (val &&& (0xFF : UInt16)).toUInt8
  let _ ← i2cStop bar v4
  Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
  Hal.delayUs 200
  return ack4

private def i2cC45Read (bar : UInt64) (devAddr devad : UInt8) (reg : UInt16) : BaseIO (Option UInt16) := do
  let orig ← Hal.rd32 (bar + regIxI2cctl)
  let mut v := orig ||| i2cBbEn
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  v ← i2cStart bar v
  let (v1, ack1) ← i2cWriteByte bar v devAddr
  if !ack1 then
    let _ ← i2cStop bar v1
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return none
  let (v2, ack2) ← i2cWriteByte bar v1 ((0x20 : UInt8) ||| (devad &&& (0x1F : UInt8)))
  if !ack2 then
    let _ ← i2cStop bar v2
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return none
  let (v3, ack3) ← i2cWriteByte bar v2 (reg >>> 8).toUInt8
  if !ack3 then
    let _ ← i2cStop bar v3
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return none
  let (v4, ack4) ← i2cWriteByte bar v3 (reg &&& (0xFF : UInt16)).toUInt8
  if !ack4 then
    let _ ← i2cStop bar v4
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return none
  v ← i2cStart bar v4
  let (v5, ack5) ← i2cWriteByte bar v (devAddr ||| (1 : UInt8))
  if !ack5 then
    let _ ← i2cStop bar v5
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return none
  let (v6, hi) ← i2cReadByte bar v5 true
  let (v7, lo) ← i2cReadByte bar v6 false
  let _ ← i2cStop bar v7
  Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
  Hal.delayUs 200
  return some ((hi.toUInt16 <<< 8) ||| lo.toUInt16)

private def i2cC45Write (bar : UInt64) (devAddr devad : UInt8) (reg val : UInt16) : BaseIO Bool := do
  let orig ← Hal.rd32 (bar + regIxI2cctl)
  let mut v := orig ||| i2cBbEn
  Hal.wr32 (bar + regIxI2cctl) v
  Hal.delayUs 5
  v ← i2cStart bar v
  let (v1, ack1) ← i2cWriteByte bar v devAddr
  if !ack1 then
    let _ ← i2cStop bar v1
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return false
  let (v2, ack2) ← i2cWriteByte bar v1 (devad &&& (0x1F : UInt8))
  if !ack2 then
    let _ ← i2cStop bar v2
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return false
  let (v3, ack3) ← i2cWriteByte bar v2 (reg >>> 8).toUInt8
  if !ack3 then
    let _ ← i2cStop bar v3
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return false
  let (v4, ack4) ← i2cWriteByte bar v3 (reg &&& (0xFF : UInt16)).toUInt8
  if !ack4 then
    let _ ← i2cStop bar v4
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return false
  let (v5, ack5) ← i2cWriteByte bar v4 (val >>> 8).toUInt8
  if !ack5 then
    let _ ← i2cStop bar v5
    Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
    Hal.delayUs 200
    return false
  let (v6, ack6) ← i2cWriteByte bar v5 (val &&& (0xFF : UInt16)).toUInt8
  let _ ← i2cStop bar v6
  Hal.wr32 (bar + regIxI2cctl) (orig &&& (~~~i2cBbEn))
  Hal.delayUs 200
  return ack6

private def fmtOptU16 (v : Option UInt16) : String :=
  match v with
  | some x => Hal.hexU16 x
  | none => "----"

def ixgbeSfpPhyDump (portIdx : Nat) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "SFPPHY ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    let mut acks := ""
    for a in [0x08:0x78] do
      let addr8 : UInt8 := (a * 2).toUInt8
      if ← i2cProbeAddr bar addr8 then
        if acks.length > 0 then acks := acks ++ ","
        acks := acks ++ "0x" ++ Hal.hexU8 addr8
    let mut c22 := "C22:"
    for r in #[0, 1, 2, 3, 4, 5, 9, 10, 15] do
      let v ← i2cC22Read bar 0xAC r.toUInt8
      c22 := c22 ++ " r" ++ Nat.repr r ++ "=" ++ fmtOptU16 v
    let mut mmd1 := "MMD1:"
    for r in #[0x0000, 0x0001, 0x0002, 0x0003, 0x0007, 0x0008, 0x0081] do
      let v ← i2cC45Read bar 0xAC 1 r.toUInt16
      mmd1 := mmd1 ++ " " ++ Hal.hexU16 r.toUInt16 ++ "=" ++ fmtOptU16 v
    let mut mmd34 := "MMD3:"
    for r in #[0x0000, 0x0001, 0x0002, 0x0003, 0x0020] do
      let v ← i2cC45Read bar 0xAC 3 r.toUInt16
      mmd34 := mmd34 ++ " " ++ Hal.hexU16 r.toUInt16 ++ "=" ++ fmtOptU16 v
    mmd34 := mmd34 ++ " | MMD4:"
    for r in #[0x0000, 0x0001, 0x0002, 0x0003, 0x0020, 0x1001] do
      let v ← i2cC45Read bar 0xAC 4 r.toUInt16
      mmd34 := mmd34 ++ " " ++ Hal.hexU16 r.toUInt16 ++ "=" ++ fmtOptU16 v
    let mut mmd7 := "MMD7:"
    for r in #[0x0000, 0x0001, 0x0010, 0x0020, 0x0021] do
      let v ← i2cC45Read bar 0xAC 7 r.toUInt16
      mmd7 := mmd7 ++ " " ++ Hal.hexU16 r.toUInt16 ++ "=" ++ fmtOptU16 v
    mmd7 := mmd7 ++ " | MMD30:"
    for r in #[0x0002, 0x0003, 0xC800, 0xE812] do
      let v ← i2cC45Read bar 0xAC 30 r.toUInt16
      mmd7 := mmd7 ++ " " ++ Hal.hexU16 r.toUInt16 ++ "=" ++ fmtOptU16 v
    mmd7 := mmd7 ++ " | MMD31:"
    for r in #[0xF000, 0xF001] do
      let v ← i2cC45Read bar 0xAC 31 r.toUInt16
      mmd7 := mmd7 ++ " " ++ Hal.hexU16 r.toUInt16 ++ "=" ++ fmtOptU16 v
    return "SFPPHY port=" ++ Nat.repr portIdx ++ " i2c_acks=" ++ acks ++ "\n" ++
      c22 ++ "\n" ++ mmd1 ++ "\n" ++ mmd34 ++ "\n" ++ mmd7 ++ "\n"
  return "SFPPHY ERR invalid port\n"

def ixgbeSfpC45Cmd (portIdx : Nat) (isWrite : Bool) (devad : UInt8) (reg val : UInt16) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "SFPC45 ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    if !isWrite then
      match ← i2cC45Read bar 0xAC devad reg with
      | some x =>
        return "SFPC45 R port=" ++ Nat.repr portIdx ++ " mmd=" ++ Nat.repr devad.toNat ++
          " reg=0x" ++ Hal.hexU16 reg ++ " val=0x" ++ Hal.hexU16 x ++ "\n"
      | none =>
        return "SFPC45 R port=" ++ Nat.repr portIdx ++ " mmd=" ++ Nat.repr devad.toNat ++
          " reg=0x" ++ Hal.hexU16 reg ++ " nack\n"
    else
      let ok ← i2cC45Write bar 0xAC devad reg val
      Hal.delayMs 20
      let rb ← i2cC45Read bar 0xAC devad reg
      return "SFPC45 W port=" ++ Nat.repr portIdx ++ " mmd=" ++ Nat.repr devad.toNat ++
        " reg=0x" ++ Hal.hexU16 reg ++ " val=0x" ++ Hal.hexU16 val ++
        " ack=" ++ (if ok then "1" else "0") ++ " rb=" ++ fmtOptU16 rb ++ "\n"
  return "SFPC45 ERR invalid port\n"

def ixgbeSfpC22Cmd (portIdx : Nat) (isWrite : Bool) (reg : UInt8) (val : UInt16) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "SFPC22 ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    if !isWrite then
      match ← i2cC22Read bar 0xAC reg with
      | some x =>
        return "SFPC22 R port=" ++ Nat.repr portIdx ++ " reg=" ++ Nat.repr reg.toNat ++
          " val=0x" ++ Hal.hexU16 x ++ "\n"
      | none =>
        return "SFPC22 R port=" ++ Nat.repr portIdx ++ " reg=" ++ Nat.repr reg.toNat ++ " nack\n"
    else
      let ok ← i2cC22Write bar 0xAC reg val
      Hal.delayMs 20
      let rb ← i2cC22Read bar 0xAC reg
      return "SFPC22 W port=" ++ Nat.repr portIdx ++ " reg=" ++ Nat.repr reg.toNat ++
        " val=0x" ++ Hal.hexU16 val ++
        " ack=" ++ (if ok then "1" else "0") ++ " rb=" ++ fmtOptU16 rb ++ "\n"
  return "SFPC22 ERR invalid port\n"

def ixgbeReadSfpEeprom (portIdx : Nat) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "SFPINFO ERR not ixgbe\n"
    match ← i2cReadBlock st.nic.bar0Pa 0xA0 0x00 64 with
    | none => return "SFPINFO port=" ++ Nat.repr portIdx ++ " no_module (nack 0xA0)\n"
    | some buf =>
      return "SFPINFO port=" ++ Nat.repr portIdx ++
        " id=0x" ++ Hal.hexU8 (buf.get! 0) ++
        " ext=0x" ++ Hal.hexU8 (buf.get! 1) ++
        " conn=0x" ++ Hal.hexU8 (buf.get! 2) ++
        " comp10g=0x" ++ Hal.hexU8 (buf.get! 3) ++
        " comp1g=0x" ++ Hal.hexU8 (buf.get! 6) ++
        " vendor=\"" ++ sanitizeAscii buf 20 16 ++ "\"" ++
        " part=\"" ++ sanitizeAscii buf 40 16 ++ "\"\n"
  return "SFPINFO ERR invalid port\n"

def ixgbeSfpDiag (portIdx : Nat) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "SFPDIAG ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    match ← i2cReadBlock bar 0xA0 0x00 96 with
    | none => return "SFPDIAG port=" ++ Nat.repr portIdx ++ " no_module (nack 0xA0)\n"
    | some b =>
      let opt : UInt16 := ((b.get! 64).toUInt16 <<< 8) ||| (b.get! 65).toUInt16
      let mut out := "SFPDIAG port=" ++ Nat.repr portIdx ++
        " id=0x" ++ Hal.hexU8 (b.get! 0) ++
        " ext=0x" ++ Hal.hexU8 (b.get! 1) ++
        " conn=0x" ++ Hal.hexU8 (b.get! 2) ++
        " comp10g=0x" ++ Hal.hexU8 (b.get! 3) ++
        " comp1g=0x" ++ Hal.hexU8 (b.get! 6) ++
        " tech=0x" ++ Hal.hexU8 (b.get! 8) ++
        " br=" ++ Nat.repr (b.get! 12).toNat ++
        " opt=0x" ++ Hal.hexU16 opt ++
        " ddm=0x" ++ Hal.hexU8 (b.get! 92) ++
        " rev=0x" ++ Hal.hexU8 (b.get! 94) ++
        " vendor=\"" ++ sanitizeAscii b 20 16 ++ "\"" ++
        " part=\"" ++ sanitizeAscii b 40 16 ++ "\"" ++
        " sn=\"" ++ sanitizeAscii b 68 16 ++ "\""
      match ← i2cReadBlock bar 0xA2 96 32 with
      | none =>
        out := out ++ " a2=NACK"
      | some d =>
        let tempRaw : UInt16 := ((d.get! 0).toUInt16 <<< 8) ||| (d.get! 1).toUInt16
        let vccRaw : UInt16 := ((d.get! 2).toUInt16 <<< 8) ||| (d.get! 3).toUInt16
        let vccMv := vccRaw.toNat / 10
        let b110 := d.get! 14
        let b118 := d.get! 22
        let page := d.get! 31
        let txDis := (b110 >>> 7) &&& (1 : UInt8)
        let softTxDis := (b110 >>> 6) &&& (1 : UInt8)
        let rs1 := (b110 >>> 5) &&& (1 : UInt8)
        let rs0 := (b110 >>> 4) &&& (1 : UInt8)
        let softRs0 := (b110 >>> 3) &&& (1 : UInt8)
        let txFlt := (b110 >>> 2) &&& (1 : UInt8)
        let rxLos := (b110 >>> 1) &&& (1 : UInt8)
        let rdyN := b110 &&& (1 : UInt8)
        let softRs1 := (b118 >>> 3) &&& (1 : UInt8)
        out := out ++ " a2=OK temp=0x" ++ Hal.hexU16 tempRaw ++
          " vcc_mv=" ++ Nat.repr vccMv ++
          " b110=0x" ++ Hal.hexU8 b110 ++
          " (tx_dis=" ++ Nat.repr txDis.toNat ++
          " soft_tx_dis=" ++ Nat.repr softTxDis.toNat ++
          " rs1=" ++ Nat.repr rs1.toNat ++
          " rs0=" ++ Nat.repr rs0.toNat ++
          " soft_rs0=" ++ Nat.repr softRs0.toNat ++
          " tx_flt=" ++ Nat.repr txFlt.toNat ++
          " rx_los=" ++ Nat.repr rxLos.toNat ++
          " rdy_n=" ++ Nat.repr rdyN.toNat ++ ")" ++
          " b118=0x" ++ Hal.hexU8 b118 ++
          " (soft_rs1=" ++ Nat.repr softRs1.toNat ++ ")" ++
          " page=0x" ++ Hal.hexU8 page
      let acOk ← i2cProbeAddr bar 0xAC
      out := out ++ (if acOk then " ac=ACK\n" else " ac=NACK\n")
      return out
  return "SFPDIAG ERR invalid port\n"

def ixgbeSetRateSelect (portIdx : Nat) (is10g : Bool) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "IXRATE ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    match ← i2cReadBlock bar 0xA2 0x6E 1 with
    | none => return "IXRATE ERR nack 0xA2\n"
    | some d0 =>
      let old110 := d0.get! 0
      let new110 : UInt8 := (old110 &&& (~~~(0x48 : UInt8))) ||| (if is10g then (0x08 : UInt8) else (0x00 : UInt8))
      let w0 ← i2cWriteReg bar 0xA2 0x6E new110
      let mut r118Str := "nack"
      match ← i2cReadBlock bar 0xA2 0x76 1 with
      | none => pure ()
      | some d1 =>
        let old118 := d1.get! 0
        let new118 : UInt8 := (old118 &&& (~~~(0x08 : UInt8))) ||| (if is10g then (0x08 : UInt8) else (0x00 : UInt8))
        let w1 ← i2cWriteReg bar 0xA2 0x76 new118
        r118Str := "0x" ++ Hal.hexU8 old118 ++ "->0x" ++ Hal.hexU8 new118 ++ (if w1 then "(ok)" else "(err)")
      Hal.delayMs 50
      let after110 ← match ← i2cReadBlock bar 0xA2 0x6E 1 with
        | some b => pure ("0x" ++ Hal.hexU8 (b.get! 0))
        | none => pure "nack"
      let after118 ← match ← i2cReadBlock bar 0xA2 0x76 1 with
        | some b => pure ("0x" ++ Hal.hexU8 (b.get! 0))
        | none => pure "nack"
      let (up, mbps) ← readLinkHw st.nic
      portsRef.set (ps.set portIdx { st with linkUp := up, speedMbps := mbps })
      let _ ← Hal.rd32 (bar + regIxLinks)
      let links ← Hal.rd32 (bar + regIxLinks)
      return "IXRATE OK port=" ++ Nat.repr portIdx ++
        " mode=" ++ (if is10g then "10g" else "1g") ++
        " b110=0x" ++ Hal.hexU8 old110 ++ "->0x" ++ Hal.hexU8 new110 ++ (if w0 then "(ok)" else "(err)") ++
        " rb110=" ++ after110 ++
        " b118=" ++ r118Str ++
        " rb118=" ++ after118 ++
        " link=" ++ (if up then "UP" else "DOWN") ++ " speed=" ++ Nat.repr mbps.toNat ++ "M" ++
        " LINKS=0x" ++ Hal.hexU32 links ++ "\n"
  return "IXRATE ERR invalid port\n"

def ixgbeWriteEsdp (portIdx : Nat) (val : UInt32) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "IXESDP ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    let old ← Hal.rd32 (bar + regIxEsdp)
    Hal.wr32 (bar + regIxEsdp) val
    Hal.delayMs 100
    let cur ← Hal.rd32 (bar + regIxEsdp)
    let (up, mbps) ← readLinkHw st.nic
    portsRef.set (ps.set portIdx { st with linkUp := up, speedMbps := mbps })
    let _ ← Hal.rd32 (bar + regIxLinks)
    let links ← Hal.rd32 (bar + regIxLinks)
    return "IXESDP OK port=" ++ Nat.repr portIdx ++
      " old=0x" ++ Hal.hexU32 old ++ " new=0x" ++ Hal.hexU32 cur ++
      " link=" ++ (if up then "UP" else "DOWN") ++ " speed=" ++ Nat.repr mbps.toNat ++ "M" ++
      " LINKS=0x" ++ Hal.hexU32 links ++ "\n"
  return "IXESDP ERR invalid port\n"

def ixgbeMmioCmd (portIdx : Nat) (isWrite : Bool) (off val : UInt32) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "IXMMIO ERR not ixgbe\n"
    if off >= (0x20000 : UInt32) || (off &&& (3 : UInt32)) != 0 then
      return "IXMMIO ERR range\n"
    let bar := st.nic.bar0Pa
    if !isWrite then
      let v ← Hal.rd32 (bar + off.toUInt64)
      return "IXMMIO R port=" ++ Nat.repr portIdx ++
        " off=0x" ++ Hal.hexU32 off ++ " val=0x" ++ Hal.hexU32 v ++ "\n"
    else
      let old ← Hal.rd32 (bar + off.toUInt64)
      Hal.wr32 (bar + off.toUInt64) val
      Hal.delayMs 5
      let cur ← Hal.rd32 (bar + off.toUInt64)
      return "IXMMIO W port=" ++ Nat.repr portIdx ++
        " off=0x" ++ Hal.hexU32 off ++
        " old=0x" ++ Hal.hexU32 old ++ " new=0x" ++ Hal.hexU32 cur ++ "\n"
  return "IXMMIO ERR invalid port\n"

def ixgbeIosfCmd (portIdx : Nat) (isWrite : Bool) (regAddr val : UInt32) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "IXIOSF ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    if !isWrite then
      let v ← ixgbeReadIosf bar regAddr 0
      return "IXIOSF R port=" ++ Nat.repr portIdx ++
        " reg=0x" ++ Hal.hexU16 (regAddr &&& (0xFFFF : UInt32)).toUInt16 ++
        " val=0x" ++ Hal.hexU32 v ++ "\n"
    else
      let old ← ixgbeReadIosf bar regAddr 0
      let rsp ← ixgbeWriteIosf bar regAddr 0 val
      Hal.delayMs 20
      let cur ← ixgbeReadIosf bar regAddr 0
      let (up, mbps) ← readLinkHw st.nic
      portsRef.set (ps.set portIdx { st with linkUp := up, speedMbps := mbps })
      let _ ← Hal.rd32 (bar + regIxLinks)
      let links ← Hal.rd32 (bar + regIxLinks)
      return "IXIOSF W port=" ++ Nat.repr portIdx ++
        " reg=0x" ++ Hal.hexU16 (regAddr &&& (0xFFFF : UInt32)).toUInt16 ++
        " resp=" ++ Nat.repr ((rsp >>> 18) &&& (3 : UInt32)).toNat ++
        " old=0x" ++ Hal.hexU32 old ++ " new=0x" ++ Hal.hexU32 cur ++
        " link=" ++ (if up then "UP" else "DOWN") ++
        " LINKS=0x" ++ Hal.hexU32 links ++ "\n"
  return "IXIOSF ERR invalid port\n"

private def bswap32 (x : UInt32) : UInt32 :=
  ((x &&& (0xFF : UInt32)) <<< 24) |||
  (((x >>> 8) &&& (0xFF : UInt32)) <<< 16) |||
  (((x >>> 16) &&& (0xFF : UInt32)) <<< 8) |||
  ((x >>> 24) &&& (0xFF : UInt32))

def ixgbeHicPhyCmd (portIdx : Nat) (isWrite : Bool) (regAddr : UInt16) (val : UInt32) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "IXHIC ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    let regFlexMng : UInt64 := 0x15800
    let regHicr    : UInt64 := 0x15F00
    let regFwsts   : UInt64 := 0x15F0C
    let fwsts ← Hal.rd32 (bar + regFwsts)
    Hal.wr32 (bar + regFwsts) (fwsts ||| (0x200 : UInt32)) -- IXGBE_FWSTS_FWRI
    let hicr0 ← Hal.rd32 (bar + regHicr)
    if (hicr0 &&& (0x1 : UInt32)) == 0 then
      return "IXHIC ERR disabled HICR=0x" ++ Hal.hexU32 hicr0 ++ "\n"
    let dw0 : UInt32 := 0xFF000A0B
    let cmdType : UInt32 := if isWrite then 1 else 0
    let addrHi : UInt32 := ((regAddr >>> 8) &&& (0xFF : UInt16)).toUInt32
    let addrLo : UInt32 := (regAddr &&& (0xFF : UInt16)).toUInt32
    let dw1 : UInt32 := st.nic.func.toUInt32 ||| (cmdType <<< 8) ||| (addrHi <<< 16) ||| (addrLo <<< 24)
    let dw2 : UInt32 :=
      if isWrite then
        (((val >>> 24) &&& (0xFF : UInt32)) <<< 16) |||
        (((val >>> 16) &&& (0xFF : UInt32)) <<< 24)
      else 0
    let dw3 : UInt32 :=
      if isWrite then
        ((val >>> 8) &&& (0xFF : UInt32)) |||
        ((val &&& (0xFF : UInt32)) <<< 8)
      else 0
    Hal.wr32 (bar + regFlexMng + 0) dw0
    Hal.wr32 (bar + regFlexMng + 4) dw1
    Hal.wr32 (bar + regFlexMng + 8) dw2
    Hal.wr32 (bar + regFlexMng + 12) dw3
    Hal.mfence
    Hal.wr32 (bar + regHicr) (hicr0 ||| (0x2 : UInt32)) -- IXGBE_HICR_C
    let mut hicr2 ← Hal.rd32 (bar + regHicr)
    for _ in [:200] do
      if (hicr2 &&& (0x2 : UInt32)) == 0 then break
      Hal.delayMs 1
      hicr2 ← Hal.rd32 (bar + regHicr)
    let rsp0 ← Hal.rd32 (bar + regFlexMng + 0)
    let rsp1 ← Hal.rd32 (bar + regFlexMng + 4)
    let rdVal := bswap32 rsp1
    let (up, mbps) ← readLinkHw st.nic
    portsRef.set (ps.set portIdx { st with linkUp := up, speedMbps := mbps })
    let _ ← Hal.rd32 (bar + regIxLinks)
    let links ← Hal.rd32 (bar + regIxLinks)
    return "IXHIC " ++ (if isWrite then "W" else "R") ++
      " port=" ++ Nat.repr portIdx ++
      " reg=0x" ++ Hal.hexU16 regAddr ++
      " hicr=0x" ++ Hal.hexU32 hicr2 ++
      " rsp0=0x" ++ Hal.hexU32 rsp0 ++
      " data=0x" ++ Hal.hexU32 rdVal ++
      " link=" ++ (if up then "UP" else "DOWN") ++
      " LINKS=0x" ++ Hal.hexU32 links ++ "\n"
  return "IXHIC ERR invalid port\n"

def ixgbeLinkReset (portIdx : Nat) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if st.nic.family != .ixgbe then return "IXRST ERR not ixgbe\n"
    let bar := st.nic.bar0Pa
    let ctrl0 ← Hal.rd32 (bar + regIxCtrl)
    Hal.wr32 (bar + regIxCtrl) (ctrl0 ||| (0x00000008 : UInt32)) -- IXGBE_CTRL_LNK_RST
    Hal.delayMs 10
    for _ in [:50] do
      let c ← Hal.rd32 (bar + regIxCtrl)
      if (c &&& (0x04000008 : UInt32)) == 0 then break
      Hal.delayMs 1
    Hal.delayMs 50
    let (r1, r2, r3) ← setupSfiBar bar st.nic.func 1
    Hal.delayMs 300
    let (up, mbps) ← readLinkHw st.nic
    portsRef.set (ps.set portIdx { st with linkUp := up, speedMbps := mbps })
    let _ ← Hal.rd32 (bar + regIxLinks)
    let links ← Hal.rd32 (bar + regIxLinks)
    let s1 ← ixgbeReadIosf bar (if st.nic.func == 0 then 0x4200 else 0x8200) 0
    let lc1 ← ixgbeReadIosf bar (if st.nic.func == 0 then 0x420C else 0x820C) 0
    let st20 ← ixgbeReadIosf bar (if st.nic.func == 0 then 0x5054 else 0x9054) 0
    return "IXRST OK port=" ++ Nat.repr portIdx ++
      " resp=" ++ Nat.repr ((r1 >>> 18) &&& 3).toNat ++ "/" ++
      Nat.repr ((r2 >>> 18) &&& 3).toNat ++ "/" ++
      Nat.repr ((r3 >>> 18) &&& 3).toNat ++
      " link=" ++ (if up then "UP" else "DOWN") ++ " speed=" ++ Nat.repr mbps.toNat ++ "M" ++
      " LINKS=0x" ++ Hal.hexU32 links ++
      " KRM_S1=0x" ++ Hal.hexU32 s1 ++
      " KRM_LC1=0x" ++ Hal.hexU32 lc1 ++
      " KRM_ST20=0x" ++ Hal.hexU32 st20 ++ "\n"
  return "IXRST ERR invalid port\n"

def dumpPortRegs (portIdx : Nat) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    let bar := st.nic.bar0Pa
    let (up, mbps) ← readLinkHw st.nic
    if st.nic.family == .ixgbe then
      let ctrl ← Hal.rd32 (bar + regIxCtrl)
      let sts ← Hal.rd32 (bar + regIxStatus)
      let cext ← Hal.rd32 (bar + regIxCtrlExt)
      let esdp ← Hal.rd32 (bar + regIxEsdp)
      let links0 ← Hal.rd32 (bar + regIxLinks)
      let links ← Hal.rd32 (bar + regIxLinks)
      let hl0 ← Hal.rd32 (bar + regIxHlreg0)
      let fctrl ← Hal.rd32 (bar + regIxFctrl)
      let rxpb0 ← Hal.rd32 (bar + regIxRxpbsize0)
      let txpb0 ← Hal.rd32 (bar + regIxTxpbsize0)
      let secrx ← Hal.rd32 (bar + regIxSecrxctrl)
      let i2c ← Hal.rd32 (bar + regIxI2cctl)
      let nwmng ← Hal.rd32 (bar + regIxNwMngIfSel)
      let swfw ← Hal.rd32 (bar + regIxSwfwSyncA)
      let is1 := st.nic.func != 0
      let krmCar ← ixgbeReadIosf bar (if is1 then 0x8010 else 0x4010) 0
      let krmS1 ← ixgbeReadIosf bar (if is1 then 0x8200 else 0x4200) 0
      let krmLc1 ← ixgbeReadIosf bar (if is1 then 0x820C else 0x420C) 0
      let krmAn1 ← ixgbeReadIosf bar (if is1 then 0x822C else 0x422C) 0
      let krmSgmii ← ixgbeReadIosf bar (if is1 then 0x82A0 else 0x42A0) 0
      let krmTrn ← ixgbeReadIosf bar (if is1 then 0x8B00 else 0x4B00) 0
      let krmSt20 ← ixgbeReadIosf bar (if is1 then 0x9054 else 0x5054) 0
      return "NICREG port=" ++ Nat.repr portIdx ++ " fam=ixgbe" ++
        " link=" ++ (if up then "UP" else "DOWN") ++ " speed=" ++ Nat.repr mbps.toNat ++ "M" ++
        " CTRL=0x" ++ Hal.hexU32 ctrl ++ " STATUS=0x" ++ Hal.hexU32 sts ++
        " CEXT=0x" ++ Hal.hexU32 cext ++ " ESDP=0x" ++ Hal.hexU32 esdp ++
        " L0=0x" ++ Hal.hexU32 links0 ++ " LINKS=0x" ++ Hal.hexU32 links ++
        " HLREG0=0x" ++ Hal.hexU32 hl0 ++ " FCTRL=0x" ++ Hal.hexU32 fctrl ++
        " RXPB0=0x" ++ Hal.hexU32 rxpb0 ++ " TXPB0=0x" ++ Hal.hexU32 txpb0 ++
        " SECRX=0x" ++ Hal.hexU32 secrx ++ " I2C=0x" ++ Hal.hexU32 i2c ++
        " NWM=0x" ++ Hal.hexU32 nwmng ++ " SWFW=0x" ++ Hal.hexU32 swfw ++
        " CAR=0x" ++ Hal.hexU32 krmCar ++ " S1=0x" ++ Hal.hexU32 krmS1 ++
        " LC1=0x" ++ Hal.hexU32 krmLc1 ++ " AN1=0x" ++ Hal.hexU32 krmAn1 ++
        " SGM=0x" ++ Hal.hexU32 krmSgmii ++ " TRN=0x" ++ Hal.hexU32 krmTrn ++
        " ST20=0x" ++ Hal.hexU32 krmSt20 ++ "\n"
    let ctrl ← Hal.rd32 (bar + regIgbCtrl)
    let sts ← Hal.rd32 (bar + regIgbStatus)
    let cext ← Hal.rd32 (bar + regIgbCtrlExt)
    let phpm ← Hal.rd32 (bar + regIgcPhpm)
    let rctl ← Hal.rd32 (bar + regIgbRctl)
    let tctl ← Hal.rd32 (bar + regIgbTctl)
    let mut phyAddr : UInt32 := 0
    let mut id1 ← mdicRead bar 0 2
    if (id1 &&& 0x40000000) != 0 || (id1 &&& 0xFFFF) == 0xFFFF || (id1 &&& 0xFFFF) == 0 then
      phyAddr := 1
      id1 ← mdicRead bar 1 2
    let bmcr ← mdicRead bar phyAddr 0
    let bmsr ← mdicRead bar phyAddr 1
    let id2  ← mdicRead bar phyAddr 3
    let adv  ← mdicRead bar phyAddr 4
    let lpa  ← mdicRead bar phyAddr 5
    let c1k  ← mdicRead bar phyAddr 9
    let s1k  ← mdicRead bar phyAddr 10
    let mmd32 ← readMmdReg bar phyAddr 7 32
    let mmd33 ← readMmdReg bar phyAddr 7 33
    return "NICREG port=" ++ Nat.repr portIdx ++ " fam=" ++ st.nic.family.label ++
      " link=" ++ (if up then "UP" else "DOWN") ++ " speed=" ++ Nat.repr mbps.toNat ++ "M" ++
      " CTRL=0x" ++ Hal.hexU32 ctrl ++ " STATUS=0x" ++ Hal.hexU32 sts ++
      " CEXT=0x" ++ Hal.hexU32 cext ++ " PHPM=0x" ++ Hal.hexU32 phpm ++
      " RCTL=0x" ++ Hal.hexU32 rctl ++ " TCTL=0x" ++ Hal.hexU32 tctl ++
      " PHY=" ++ Nat.repr phyAddr.toNat ++
      " BMCR=0x" ++ Hal.hexU16 (bmcr &&& 0xFFFF).toUInt16 ++
      " BMSR=0x" ++ Hal.hexU16 (bmsr &&& 0xFFFF).toUInt16 ++
      " ID=" ++ Hal.hexU16 (id1 &&& 0xFFFF).toUInt16 ++ ":" ++ Hal.hexU16 (id2 &&& 0xFFFF).toUInt16 ++
      " ADV=0x" ++ Hal.hexU16 (adv &&& 0xFFFF).toUInt16 ++
      " LPA=0x" ++ Hal.hexU16 (lpa &&& 0xFFFF).toUInt16 ++
      " 1KC=0x" ++ Hal.hexU16 (c1k &&& 0xFFFF).toUInt16 ++
      " 1KS=0x" ++ Hal.hexU16 (s1k &&& 0xFFFF).toUInt16 ++
      " MMD7.32=0x" ++ Hal.hexU16 mmd32 ++
      " MMD7.33=0x" ++ Hal.hexU16 mmd33 ++ "\n"
  return "NICREG ERR invalid port\n"

private def initOneIgbIgc (dmaBase : UInt64) (p : Nat) (nic : Pci.PciNic) : BaseIO PortState := do
  let bar := nic.bar0Pa
  -- Preserve pre-reset MAC address from RAL0/RAH0
  let ral0 ← Hal.rd32 (bar + regIgbRal0)
  let rah0 ← Hal.rd32 (bar + regIgbRah0)
  let mac0 := macFromRalRah ral0 rah0
  let mac := if isValidMac mac0 then mac0 else ByteArray.mk #[0x02, 0x51, 0x61, 0x00, 0x00, p.toUInt8]

  -- Disable interrupts & reset MAC
  Hal.wr32 (bar + regIgbImc) 0xFFFFFFFF
  let ctrl0 ← Hal.rd32 (bar + regIgbCtrl)
  Hal.wr32 (bar + regIgbCtrl) (ctrl0 ||| ((1 : UInt32) <<< 26)) -- CTRL_RST
  Hal.delayMs 10
  for _ in [:20] do
    let c ← Hal.rd32 (bar + regIgbCtrl)
    if (c &&& ((1 : UInt32) <<< 26)) == 0 then break
    Hal.delayMs 1
  Hal.wr32 (bar + regIgbImc) 0xFFFFFFFF
  let ctrl1 ← Hal.rd32 (bar + regIgbCtrl)
  if nic.family == .igc then
    -- Clear LRST (3), FRCSPD (11), FRCDPLX (12), PHY_RST (31); assert FD (0) | SLU (6)
    let clearMask : UInt32 := ((1 : UInt32) <<< 3) ||| ((1 : UInt32) <<< 11) |||
      ((1 : UInt32) <<< 12) ||| ((1 : UInt32) <<< 31)
    Hal.wr32 (bar + regIgbCtrl) ((ctrl1 &&& (~~~clearMask)) ||| 0x00000041)
    Hal.delayMs 10
    -- Assert CTRL_EXT_DRV_LOAD (bit 28) and clear PHPM speed-disable / link-disconnect bits
    let ctrlExt ← Hal.rd32 (bar + regIgbCtrlExt)
    Hal.wr32 (bar + regIgbCtrlExt) (ctrlExt ||| 0x10000000)
    let phpm ← Hal.rd32 (bar + regIgcPhpm)
    Hal.wr32 (bar + regIgcPhpm) (phpm &&& (~~~(0x00006068 : UInt32)))
    -- Advertise 10/100/1000/2500BASE-T Full-Duplex on GPY PHY and restart auto-negotiation
    let mut phyAddr : UInt32 := 0
    let id1 ← mdicRead bar 0 2
    if (id1 &&& 0x40000000) != 0 || (id1 &&& 0xFFFF) == 0xFFFF || (id1 &&& 0xFFFF) == 0 then
      phyAddr := 1
    let _ ← mdicWrite bar phyAddr 4 0x0DE1
    let _ ← mdicWrite bar phyAddr 9 0x0200
    let mmd32 ← readMmdReg bar phyAddr 7 32
    writeMmdReg bar phyAddr 7 32 (mmd32.toUInt32 ||| 0x0080)
    let bmcr ← mdicRead bar phyAddr 0
    let _ ← mdicWrite bar phyAddr 0 (((bmcr &&& 0xFFFF) &&& (~~~(0x0800 : UInt32))) ||| 0x1200)
  else
    -- Clear LRST (bit 3) and PHY_RST (bit 31); assert FD (bit 0), ASDE (bit 5), and SLU (bit 6)
    let ctrlUp := (ctrl1 &&& (~~~((1 : UInt32) <<< 3)) &&& (~~~((1 : UInt32) <<< 31))) |||
      0x00000061
    Hal.wr32 (bar + regIgbCtrl) ctrlUp
    Hal.delayMs 10
    -- Assert CTRL_EXT_DRV_LOAD (bit 28) and trigger PHY auto-negotiation via MDIC
    let ctrlExt ← Hal.rd32 (bar + regIgbCtrlExt)
    Hal.wr32 (bar + regIgbCtrlExt) (ctrlExt ||| 0x10000000)
    -- OP_WRITE (1<<26) | PHYADD (1<<21) | REG 0 (MII_BMCR) | DATA 0x1340 (AUTOEN | ANRESTART | DUPLEX | SPEED1000)
    let mdicVal ← mdicWrite bar 1 0 0x1340
    if (mdicVal &&& 0x40000000) != 0 then
      let _ ← mdicWrite bar 2 0 0x1340

  -- Program RAL0/RAH0 with Address Valid bit
  Hal.wr32 (bar + regIgbRal0) (ralOfMac mac)
  Hal.wr32 (bar + regIgbRah0) (rahOfMac mac)

  -- Disable RX/TX globally while configuring rings
  Hal.wr32 (bar + regIgbRctl) 0
  Hal.wr32 (bar + regIgbTctl) 0

  -- Zero ring memory and initialize 512 RX + 512 TX Advanced descriptors
  Hal.memzero (rxRingPa dmaBase p) 0x4000
  initRxDescriptors dmaBase p
  initTxDescriptors dmaBase p

  -- Configure RX Queue 0 (1-buffer Advanced descriptor, 2 KiB packet buffer)
  let rPa := rxRingPa dmaBase p
  Hal.wr32 (bar + regIgbRdbal0) (rPa &&& 0xFFFFFFFF).toUInt32
  Hal.wr32 (bar + regIgbRdbah0) (rPa >>> 32).toUInt32
  Hal.wr32 (bar + regIgbRdlen0) (ringEntries * descStride.toUInt32)
  Hal.wr32 (bar + regIgbSrrctl0) 0x02000002 -- DESCTYPE_ADV_ONEBUF | BSIZEPACKET=2 KiB
  Hal.wr32 (bar + regIgbRdh0) 0
  Hal.wr32 (bar + regIgbRdt0) 0
  Hal.wr32 (bar + regIgbRxdctl0) 0x02010108 -- RXDCTL_QUEUE_ENABLE | WTHRESH=1 | HTHRESH=1 | PTHRESH=8
  for _ in [:20] do
    let v ← Hal.rd32 (bar + regIgbRxdctl0)
    if (v &&& 0x02000000) != 0 then break
    Hal.delayUs 100

  -- Configure TX Queue 0
  let tPa := txRingPa dmaBase p
  Hal.wr32 (bar + regIgbTdbal0) (tPa &&& 0xFFFFFFFF).toUInt32
  Hal.wr32 (bar + regIgbTdbah0) (tPa >>> 32).toUInt32
  Hal.wr32 (bar + regIgbTdlen0) (ringEntries * descStride.toUInt32)
  Hal.wr32 (bar + regIgbTdh0) 0
  Hal.wr32 (bar + regIgbTdt0) 0
  Hal.wr32 (bar + regIgbTxdctl0) 0x02010108 -- TXDCTL_QUEUE_ENABLE | WTHRESH=1 | HTHRESH=1 | PTHRESH=8

  -- Enable RX (EN | UPE | MPE | BAM | SECRC) and TX (EN | PSP | CT=0x10 | COLD=0x40)
  Hal.wr32 (bar + regIgbTipg) 0x00602008
  Hal.wr32 (bar + regIgbRctl) 0x0400801A
  Hal.wr32 (bar + regIgbTctl) 0x0004010A
  Hal.mfence
  -- Hand descriptors 0..254 to hardware (leave one slot empty so RDT != RDH)
  Hal.wr32 (bar + regIgbRdt0) (ringEntries - 1)
  Hal.mfence

  -- Wait up to 1000 ms for PHY auto-negotiation to complete and assert STATUS_LU
  let origLedctl ← Hal.rd32 (bar + regIgbLedctl)
  let mut linkUp := false
  let mut speedMbps : UInt32 := 0
  for _ in [:50] do
    let (up, spd) ← readLinkHw nic
    linkUp := up
    speedMbps := spd
    if linkUp then break
    Hal.delayMs 20
  return {
    nic := nic
    mac := mac
    mac48 := mac48OfBytes mac 0
    dmaBase := dmaBase
    rxCur := 0
    txTail := 0
    txCachedTdh := 0
    linkUp := linkUp
    speedMbps := speedMbps
    origLedctl := origLedctl
    initialized := true }

private def initOneIxgbe (dmaBase : UInt64) (p : Nat) (nic : Pci.PciNic) : BaseIO PortState := do
  let bar := nic.bar0Pa
  -- Preserve MAC from RAL0/RAH0 (try 0x0A200 first, fall back to 0x05400)
  let ralA ← Hal.rd32 (bar + regIxRal0)
  let rahA ← Hal.rd32 (bar + regIxRah0)
  let macA := macFromRalRah ralA rahA
  let mac ←
    if isValidMac macA then pure macA
    else
      let ralB ← Hal.rd32 (bar + regIxRal0Alt)
      let rahB ← Hal.rd32 (bar + regIxRah0Alt)
      let macB := macFromRalRah ralB rahB
      if isValidMac macB then pure macB
      else pure (ByteArray.mk #[0x02, 0x51, 0x61, 0x00, 0x00, p.toUInt8])

  -- Disable interrupts & issue software+link reset
  Hal.wr32 (bar + regIxEimc) 0x7FFFFFFF
  let ctrl0 ← Hal.rd32 (bar + regIxCtrl)
  Hal.wr32 (bar + regIxCtrl) (ctrl0 ||| ((1 : UInt32) <<< 26)) -- RST
  Hal.delayMs 10
  for _ in [:50] do
    let c ← Hal.rd32 (bar + regIxCtrl)
    if (c &&& ((1 : UInt32) <<< 26)) == 0 then break
    Hal.delayMs 1
  -- Wait for internal DMA initialization (RDRXCTL.DMAIDONE, bit 3)
  for _ in [:50] do
    let r ← Hal.rd32 (bar + regIxRdrxctl)
    if (r &&& 0x8) != 0 then break
    Hal.delayMs 1
  Hal.wr32 (bar + regIxEimc) 0x7FFFFFFF

  -- Assert CTRL_EXT.DRV_LOAD (bit 28) and clear SECRXCTRL so RX_DIS cannot drop frames
  let cext ← Hal.rd32 (bar + regIxCtrlExt)
  Hal.wr32 (bar + regIxCtrlExt) (cext ||| (0x10000000 : UInt32))
  Hal.wr32 (bar + regIxSecrxctrl) 0

  -- Configure X553 non-DCB TC0 packet buffers & TX arbiter
  let rtt0 ← Hal.rd32 (bar + regIxRttdcs)
  Hal.wr32 (bar + regIxRttdcs) (rtt0 ||| (0x40 : UInt32)) -- ARBDIS
  Hal.wr32 (bar + regIxMtqc) 0
  for tc in [:8] do
    Hal.wr32 (bar + regIxRxpbsize0 + tc.toUInt64 * 4) (if tc == 0 then ((384 : UInt32) <<< 10) else 0)
    Hal.wr32 (bar + regIxTxpbsize0 + tc.toUInt64 * 4) (if tc == 0 then ((160 : UInt32) <<< 10) else 0)
    Hal.wr32 (bar + regIxTxpbthresh0 + tc.toUInt64 * 4) (if tc == 0 then 140 else 0)
  let rtt1 ← Hal.rd32 (bar + regIxRttdcs)
  Hal.wr32 (bar + regIxRttdcs) (rtt1 &&& (~~~(0x40 : UInt32)))

  -- Program MAC filter in both 0x0A200 and 0x05400 banks
  Hal.wr32 (bar + regIxRal0) (ralOfMac mac)
  Hal.wr32 (bar + regIxRah0) (rahOfMac mac)
  Hal.wr32 (bar + regIxRal0Alt) (ralOfMac mac)
  Hal.wr32 (bar + regIxRah0Alt) (rahOfMac mac)

  -- Disable RX/TX engines while configuring rings
  Hal.wr32 (bar + regIxRxctrl) 0
  Hal.wr32 (bar + regIxDmatxctl) 0
  Hal.wr32 (bar + regIxRxdctl0) 0
  Hal.wr32 (bar + regIxTxdctl0) 0

  Hal.memzero (rxRingPa dmaBase p) 0x4000
  initRxDescriptors dmaBase p
  initTxDescriptors dmaBase p

  -- Configure RX Queue 0
  let rPa := rxRingPa dmaBase p
  Hal.wr32 (bar + regIxRdbal0) (rPa &&& 0xFFFFFFFF).toUInt32
  Hal.wr32 (bar + regIxRdbah0) (rPa >>> 32).toUInt32
  Hal.wr32 (bar + regIxRdlen0) (ringEntries * descStride.toUInt32)
  Hal.wr32 (bar + regIxSrrctl0) 0x02000002 -- ADV_ONEBUF | BSIZEPACKET=2 KiB
  Hal.wr32 (bar + regIxRdh0) 0
  Hal.wr32 (bar + regIxRdt0) 0

  -- CRC strip (bit 1), clear RSCFRSTSIZE [29:25], padding, broadcast/multicast/unicast accept
  let rdrx ← Hal.rd32 (bar + regIxRdrxctl)
  Hal.wr32 (bar + regIxRdrxctl) ((rdrx &&& (~~~(0x3E000000 : UInt32))) ||| 0x2)
  let hl0 ← Hal.rd32 (bar + regIxHlreg0)
  Hal.wr32 (bar + regIxHlreg0) (hl0 ||| 0x403) -- TXCRCEN | RXCRCSTRP | TXPADEN
  let fctrl ← Hal.rd32 (bar + regIxFctrl)
  Hal.wr32 (bar + regIxFctrl) ((fctrl &&& (~~~(0x2 : UInt32))) ||| 0x700) -- BAM | UPE | MPE

  -- Enable RX Queue 0, wait for latch, then advance RDT0
  Hal.wr32 (bar + regIxRxdctl0) 0x02000000
  for _ in [:20] do
    let v ← Hal.rd32 (bar + regIxRxdctl0)
    if (v &&& 0x02000000) != 0 then break
    Hal.delayUs 100
  Hal.mfence
  Hal.wr32 (bar + regIxRdt0) (ringEntries - 1)
  Hal.wr32 (bar + regIxRxctrl) 0x1 -- RXEN

  -- Configure TX Queue 0 & enable TX DMA
  let tPa := txRingPa dmaBase p
  Hal.wr32 (bar + regIxTdbal0) (tPa &&& 0xFFFFFFFF).toUInt32
  Hal.wr32 (bar + regIxTdbah0) (tPa >>> 32).toUInt32
  Hal.wr32 (bar + regIxTdlen0) (ringEntries * descStride.toUInt32)
  Hal.wr32 (bar + regIxTdh0) 0
  Hal.wr32 (bar + regIxTdt0) 0
  Hal.wr32 (bar + regIxDmatxctl) 0x1 -- TE
  Hal.wr32 (bar + regIxTxdctl0) 0x02000000 -- ENABLE
  for _ in [:20] do
    let v ← Hal.rd32 (bar + regIxTxdctl0)
    if (v &&& 0x02000000) != 0 then break
    Hal.delayUs 100
  Hal.mfence

  -- On X553 native SFP+ (`0x15c4`), auto-detect DA vs SR from EEPROM, set 10G soft rate select, and bring up SFI
  if nic.deviceId == 0x15C4 then
    let mut mode : UInt32 := 1 -- default 10G SR
    match ← i2cReadBlock bar 0xA0 0x00 16 with
    | some eep =>
      if (eep.get! 8 &&& (0x04 : UInt8)) != 0 then
        mode := 0 -- passive DA copper (e.g. QSFPTEK QT-SFP-10G-T)
      match ← i2cReadBlock bar 0xA2 0x6E 1 with
      | some d0 =>
        if d0.get! 0 != (0xFF : UInt8) then
          let new110 : UInt8 := (d0.get! 0 &&& (~~~(0x48 : UInt8))) ||| (0x08 : UInt8)
          let _ ← i2cWriteReg bar 0xA2 0x6E new110
      | none => pure ()
      match ← i2cReadBlock bar 0xA2 0x76 1 with
      | some d1 =>
        if d1.get! 0 != (0xFF : UInt8) then
          let new118 : UInt8 := (d1.get! 0 &&& (~~~(0x08 : UInt8))) ||| (0x08 : UInt8)
          let _ ← i2cWriteReg bar 0xA2 0x76 new118
      | none => pure ()
      Hal.delayMs 40
    | none => pure ()
    let _ ← setupSfiBar bar nic.func mode
    Hal.delayMs 50

  let origLedctl ← Hal.rd32 (bar + regIxLedctl)
  let (linkUp, speedMbps) ← readLinkHw nic
  return {
    nic := nic
    mac := mac
    mac48 := mac48OfBytes mac 0
    dmaBase := dmaBase
    rxCur := 0
    txTail := 0
    txCachedTdh := 0
    linkUp := linkUp
    speedMbps := speedMbps
    origLedctl := origLedctl
    initialized := true }

/-- Initializes up to `maxPorts` (8) discovered Intel NICs with dedicated 1.5 MiB DMA arenas. -/
def initAll (nics : Array Pci.PciNic) : BaseIO Nat := do
  let dmaBase ← Hal.dmaBase
  let dmaSize ← Hal.dmaSize
  if dmaSize >= fdbOffset + fdbBytes then
    fdbClear dmaBase
  let cap := min maxPorts (min nics.size (dmaSize / portStride).toNat)
  let mut ps : Array PortState := #[]
  for p in [:cap] do
    let nic := nics[p]!
    let pst ←
      if nic.family == .ixgbe then initOneIxgbe dmaBase p nic
      else initOneIgbIgc dmaBase p nic
    ps := ps.push pst
  portsRef.set ps
  return ps.size

def pollLink (portIdx : Nat) : BaseIO (Bool × UInt32) := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    let (up, mbps) ← readLinkHw st.nic
    portsRef.set (ps.set portIdx { st with linkUp := up, speedMbps := mbps })
    return (up, mbps)
  return (false, 0)

private def upsertPeer (portIdx : Nat) (mac48 : UInt64) (ip : UInt32) (hint : String) : BaseIO Unit := do
  let m48 := mac48 &&& 0xFFFFFFFFFFFF
  if !isValidMac48 m48 then return ()
  let nowMs ← Hal.timeMs
  let peers ← peersRef.get
  for i in [:peers.size] do
    let e := peers[i]!
    if e.portIdx == portIdx && e.mac48 == m48 then
      let keptIp := if ip != 0 then ip else e.ip
      peersRef.set (peers.set! i { e with ip := keptIp, lastMs := nowMs, pkts := e.pkts + 1, hint := hint })
      return ()
  let entry : PeerEntry := { portIdx := portIdx, mac48 := m48, ip := ip, lastMs := nowMs, pkts := 1, hint := hint }
  if peers.size < 32 then
    peersRef.set (peers.push entry)
  else
    let mut oldestIdx : Nat := 0
    let mut oldestMs : UInt64 := peers[0]!.lastMs
    for i in [1:peers.size] do
      if peers[i]!.lastMs < oldestMs then
        oldestMs := peers[i]!.lastMs
        oldestIdx := i
    peersRef.set (peers.set! oldestIdx entry)

private def recordPeerFromFrame (portIdx : Nat) (frame : @& ByteArray) : BaseIO Unit := do
  if frame.size < 14 then return ()
  let m48 := mac48OfBytes frame 6
  let ethType : UInt16 := ((frame.get! 12).toUInt16 <<< 8) ||| (frame.get! 13).toUInt16
  if ethType == 0x0806 && frame.size >= 32 then
    let ip : UInt32 := ((frame.get! 28).toUInt32 <<< 24) ||| ((frame.get! 29).toUInt32 <<< 16) |||
                       ((frame.get! 30).toUInt32 <<< 8) ||| (frame.get! 31).toUInt32
    upsertPeer portIdx m48 ip "ARP"
  else if ethType == 0x0800 && frame.size >= 34 then
    let ip : UInt32 := ((frame.get! 26).toUInt32 <<< 24) ||| ((frame.get! 27).toUInt32 <<< 16) |||
                       ((frame.get! 28).toUInt32 <<< 8) ||| (frame.get! 29).toUInt32
    let proto := frame.get! 23
    let hint :=
      if proto == 1 then "ICMP"
      else if proto == 6 then "TCP"
      else if proto == 17 then
        if frame.size >= 38 then
          let sp : UInt16 := ((frame.get! 34).toUInt16 <<< 8) ||| (frame.get! 35).toUInt16
          let dp : UInt16 := ((frame.get! 36).toUInt16 <<< 8) ||| (frame.get! 37).toUInt16
          if sp == 67 || sp == 68 || dp == 67 || dp == 68 then "DHCP" else "UDP"
        else "UDP"
      else "IPv4"
    upsertPeer portIdx m48 ip hint
  else
    upsertPeer portIdx m48 0 "L2"

def recordPeerFromPa (portIdx : Nat) (pa : UInt64) (len : UInt32) : BaseIO Unit := do
  if len < 14 then return ()
  let s := MutByteSlice.fromRawAddr pa len
  let m48 ← readMac48Pa (pa + 6)
  let ethType ← s.getU16BE 12
  if ethType == 0x0806 && len >= 32 then
    let ip ← s.getU32BE 28
    upsertPeer portIdx m48 ip "ARP"
  else if ethType == 0x0800 && len >= 34 then
    let ip ← s.getU32BE 26
    let proto ← s.getU8 23
    let hint ←
      if proto == 1 then pure "ICMP"
      else if proto == 6 then pure "TCP"
      else if proto == 17 then
        if len >= 38 then do
          let sp ← s.getU16BE 34
          let dp ← s.getU16BE 36
          pure (if sp == 67 || sp == 68 || dp == 67 || dp == 68 then "DHCP" else "UDP")
        else pure "UDP"
      else pure "IPv4"
    upsertPeer portIdx m48 ip hint
  else
    upsertPeer portIdx m48 0 "L2"

def formatPeers : BaseIO String := do
  let ps ← portsRef.get
  let peers ← peersRef.get
  if peers.size == 0 then
    return "(no peers observed yet)\n"
  let nowMs ← Hal.timeMs
  let mut out := "PORT LABEL      MAC               IP              AGE    PKTS     HINT\n"
  for i in [:peers.size] do
    let e := peers[i]!
    let lbl := match ps[e.portIdx]? with
      | some p => faceplateName p.nic e.portIdx
      | none => "PORT" ++ Nat.repr e.portIdx
    let ageS := (if nowMs >= e.lastMs then (nowMs - e.lastMs) / 1000 else 0).toNat
    out := out ++
      padRight (Nat.repr e.portIdx) 5 ++
      padRight lbl 11 ++
      padRight (formatMac48 e.mac48) 18 ++
      padRight (fmtIpv4 e.ip) 16 ++
      padRight (Nat.repr ageS ++ "s") 7 ++
      padRight (Nat.repr e.pkts.toNat) 9 ++
      e.hint ++ "\n"
  return out

def setPortLed (portIdx : Nat) (mode : String) : BaseIO String := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    let bar := st.nic.bar0Pa
    let regOff := if st.nic.family == .ixgbe then regIxLedctl else regIgbLedctl
    let target : UInt32 :=
      if st.nic.family == .ixgbe then
        if mode == "off" then 0x000F0F0F
        else if mode == "on" then 0x000E0E0E
        else if mode == "blink" then 0x008E8E8E
        else st.origLedctl
      else
        if mode == "off" then 0x00010101
        else if mode == "on" then 0x00000000
        else if mode == "blink" then 0x00808080
        else st.origLedctl
    if mode != "auto" && mode != "on" && mode != "off" && mode != "blink" then
      return "LED ERR mode (use auto|on|off|blink)\n"
    let old ← Hal.rd32 (bar + regOff)
    Hal.wr32 (bar + regOff) target
    let cur ← Hal.rd32 (bar + regOff)
    return "LED OK port=" ++ Nat.repr portIdx ++
      " label=" ++ faceplateName st.nic portIdx ++
      " mode=" ++ mode ++
      " old=0x" ++ Hal.hexU32 old ++
      " new=0x" ++ Hal.hexU32 cur ++ "\n"
  return "LED ERR invalid port\n"

private def fmtTempC (raw : UInt16) : String :=
  let v := raw.toNat
  if v >= 0x8000 then
    let neg := (0x10000 - v) / 256
    "-" ++ Nat.repr neg ++ "C"
  else
    let pos := v / 256
    let frac := ((v &&& 0xFF) * 10) / 256
    Nat.repr pos ++ "." ++ Nat.repr frac ++ "C"

private def sfiModeLabel (st20 : UInt32) : String :=
  let spd := (st20 >>> 28) &&& (0x7 : UInt32)
  let sfi := (st20 >>> 20) &&& (0x3 : UInt32)
  if (st20 &&& (0x02000000 : UInt32)) != 0 then "SGMII"
  else if spd == 4 then "AN"
  else if spd == 2 then "1G"
  else if spd == 7 then "2.5G"
  else if sfi == 0 then "DA"
  else if sfi == 1 then "SR"
  else if sfi == 2 then "LR"
  else "UNK"

def formatDiag (slotStr upState : String) (heapLive heapPeak : UInt64)
    (fwdOn : Bool) (fwdA fwdB : Nat) (fwdPkts fwdBytes : UInt64) (bridgeMask : UInt32 := 0)
    (routerSummary : String := "") : BaseIO String := do
  let n ← portCount
  for i in [:n] do
    let _ ← pollLink i
  -- Sample & accumulate read-to-clear MAC error counters (CRCERRS / MPC)
  let ps0 ← portsRef.get
  let mut ps := ps0
  for i in [:ps.size] do
    let st := ps[i]!
    if st.initialized then
      let bar := st.nic.bar0Pa
      let crc ← Hal.rd32 (bar + (if st.nic.family == .ixgbe then regIxCrcerrs else regIgbCrcerrs))
      let mpc ← Hal.rd32 (bar + (if st.nic.family == .ixgbe then regIxMpc0 else regIgbMpc))
      ps := ps.set! i { st with
        rxCrcErrs := st.rxCrcErrs + crc.toUInt64
        rxMissed := st.rxMissed + mpc.toUInt64 }
  portsRef.set ps
  let upS := (← Hal.timeMs) / 1000
  let tscMhz := (← Hal.tscKhz) / 1000
  let fwdStr :=
    if routerSummary != "" then routerSummary
    else if !fwdOn then "OFF"
    else if bridgeMask != 0 && (bridgeMask &&& (bridgeMask - 1)) != 0 then
      "BRIDGE(mask=0x" ++ Hal.hexU32 bridgeMask ++ " pkts=" ++ Nat.repr fwdPkts.toNat ++ " B=" ++ Nat.repr fwdBytes.toNat ++ ")"
    else
      "ON(" ++ Nat.repr fwdA ++ "<->" ++ Nat.repr fwdB ++ " pkts=" ++ Nat.repr fwdPkts.toNat ++ " B=" ++ Nat.repr fwdBytes.toNat ++ ")"
  let mut out := "SILO6100 DIAG slot=" ++ slotStr ++ " state=" ++ upState ++
    " up=" ++ Nat.repr upS.toNat ++ "s tsc=" ++ Nat.repr tscMhz.toNat ++ "MHz" ++
    " heap=" ++ Nat.repr heapLive.toNat ++ "/" ++ Nat.repr heapPeak.toNat ++ "B" ++
    " fwd=" ++ fwdStr ++ "\n"
  out := out ++ "PORT LABEL      LINK SPEED  RX       TX       CRC MPC DROP DETAIL\n"
  for i in [:ps.size] do
    let st := ps[i]!
    let bar := st.nic.bar0Pa
    let lbl := faceplateName st.nic i
    let mut detail := ""
    if st.nic.deviceId == 0x15C4 then
      let st20 ← ixgbeReadIosf bar (if st.nic.func == 0 then 0x5054 else 0x9054) 0
      let ml := sfiModeLabel st20
      match ← i2cReadBlock bar 0xA0 0x00 64 with
      | none =>
        detail := "no_sfp mode=" ++ ml
      | some eep =>
        let vend := (sanitizeAscii eep 20 16).trimAscii.toString
        let part := (sanitizeAscii eep 40 16).trimAscii.toString
        match ← i2cReadBlock bar 0xA2 96 16 with
        | none =>
          detail := vend ++ " " ++ part ++ " mode=" ++ ml
        | some d =>
          let b110 := d.get! 14
          let vccRaw : UInt16 := ((d.get! 2).toUInt16 <<< 8) ||| (d.get! 3).toUInt16
          if b110 == (0xFF : UInt8) || vccRaw == (0xFFFF : UInt16) then
            detail := vend ++ " " ++ part ++ " mode=" ++ ml ++ " passive"
          else
            let tempRaw : UInt16 := ((d.get! 0).toUInt16 <<< 8) ||| (d.get! 1).toUInt16
            let los := (b110 >>> 1) &&& (1 : UInt8)
            let txDis := (b110 >>> 7) &&& (1 : UInt8)
            detail := vend ++ " " ++ part ++ " mode=" ++ ml ++ " " ++
              fmtTempC tempRaw ++ " " ++ Nat.repr (vccRaw.toNat / 10) ++ "mV" ++
              " los=" ++ Nat.repr los.toNat ++ " txdis=" ++ Nat.repr txDis.toNat
    else if st.nic.family == .igc || st.nic.family == .igb then
      let mut phyAddr : UInt32 := 0
      let id1 ← mdicRead bar 0 2
      if (id1 &&& 0x40000000) != 0 || (id1 &&& 0xFFFF) == 0xFFFF || (id1 &&& 0xFFFF) == 0 then
        phyAddr := 1
      let lpa ← mdicRead bar phyAddr 5
      let s1k ← mdicRead bar phyAddr 10
      let mmd33 ← if st.nic.family == .igc then readMmdReg bar phyAddr 7 33 else pure 0
      let partner :=
        if (mmd33 &&& (0x0020 : UInt16)) != 0 then "2.5G"
        else if (s1k &&& (0x0C00 : UInt32)) != 0 then "1G"
        else if (lpa &&& (0x0180 : UInt32)) != 0 then "100M"
        else "none"
      let led ← Hal.rd32 (bar + regIgbLedctl)
      detail := "partner=" ++ partner ++ " led=0x" ++ Hal.hexU32 led
    else
      let led ← Hal.rd32 (bar + regIxLedctl)
      detail := "1G-combo led=0x" ++ Hal.hexU32 led
    out := out ++
      padRight (Nat.repr i) 5 ++
      padRight lbl 11 ++
      padRight (if st.linkUp then "UP" else "DOWN") 5 ++
      padRight (Nat.repr st.speedMbps.toNat ++ "M") 7 ++
      padRight (Nat.repr st.rxPkts.toNat) 9 ++
      padRight (Nat.repr st.txPkts.toNat) 9 ++
      padRight (Nat.repr st.rxCrcErrs.toNat) 4 ++
      padRight (Nat.repr st.rxMissed.toNat) 4 ++
      padRight (Nat.repr st.txDrops.toNat) 5 ++
      detail ++ "\n"
  out := out ++ "\nPEERS:\n" ++ (← formatPeers)
  return out

/-- Polls one received frame for the control plane (`ARP` / `ICMP` / `TCP :5112`). -/
def rxPoll (portIdx : Nat) : BaseIO (Option ByteArray) := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if !st.initialized then return none
    let mask := ringEntries - 1
    let idx := st.rxCur &&& mask
    let dPa := rxRingPa st.dmaBase portIdx + idx.toUInt64 * descStride
    let status ← Hal.rd32 (dPa + 8)
    if (status &&& 0x1) == 0 then return none
    let pktLen := (← Hal.rd32 (dPa + 12)) &&& 0xFFFF
    let bPa ← Hal.rd64 (rxSlotBufPa st.dmaBase portIdx idx.toNat)
    let frame ←
      if pktLen > 0 && pktLen <= 1536 then Hal.readBytes bPa pktLen
      else pure ByteArray.empty
    -- Re-arm descriptor for hardware
    Hal.wr64 (dPa + 0) bPa
    Hal.wr64 (dPa + 8) 0
    Hal.mfence
    Hal.wr32 (st.nic.bar0Pa + rdtOff st.nic.family) idx
    let nextCur := (idx + 1) &&& mask
    portsRef.set (ps.set portIdx { st with
      rxCur := nextCur
      rxPkts := st.rxPkts + 1
      rxBytes := st.rxBytes + pktLen.toUInt64 })
    if frame.size >= 14 then
      recordPeerFromFrame portIdx frame
    if frame.size > 0 then return some frame else return none
  return none

/-- Transmits one Ethernet frame out `portIdx` (pads `< 60 B` to `60 B`, enforces `nextTail != tdh`).
    Fails immediately without spinning when the port link is DOWN. -/
def txFrame (portIdx : Nat) (frame : @& ByteArray) : BaseIO Bool := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if !st.initialized || frame.size == 0 || frame.size > 1536 then return false
    if !st.linkUp then
      portsRef.set (ps.set portIdx { st with txDrops := st.txDrops + 1 })
      return false
    let mask := ringEntries - 1
    let tail := st.txTail &&& mask
    let nextTail := (tail + 1) &&& mask
    let bar := st.nic.bar0Pa
    let tdhR := tdhOff st.nic.family
    let mut tdh := (← Hal.rd32 (bar + tdhR)) &&& mask
    if nextTail == tdh then
      -- Wait briefly for hardware to advance TDH
      for _ in [:2000] do
        Hal.pause
        tdh := (← Hal.rd32 (bar + tdhR)) &&& mask
        if nextTail != tdh then break
      if nextTail == tdh then
        portsRef.set (ps.set portIdx { st with txDrops := st.txDrops + 1 })
        return false
    let pktLen : UInt32 := if frame.size < 60 then 60 else frame.size.toUInt32
    let bPa ← Hal.rd64 (txSlotBufPa st.dmaBase portIdx tail.toNat)
    Hal.writeBytes bPa frame 0 frame.size.toUInt32
    if frame.size < 60 then
      Hal.memzero (bPa + frame.size.toUInt64) (60 - frame.size).toUInt64
    let dPa := txRingPa st.dmaBase portIdx + tail.toUInt64 * descStride
    Hal.wr64 (dPa + 0) bPa
    Hal.wr32 (dPa + 8) (encodeAdvTxdCmdLen pktLen)
    Hal.wr32 (dPa + 12) (encodeAdvTxdOlInfo pktLen)
    Hal.mfence
    Hal.wr32 (bar + tdtOff st.nic.family) nextTail
    portsRef.set (ps.set portIdx { st with
      txTail := nextTail
      txPkts := st.txPkts + 1
      txBytes := st.txBytes + pktLen.toUInt64 })
    return true
  return false

/-- Checks whether TX slot `txTail` on `dstPort` is ready for zero-copy swap (`nextTail != TDH` and `DD == 1`).
    Returns unboxed `(ready, updatedCachedTdh)`. -/
private def checkTxSlotReady (dBar tdPa : UInt64) (dFam : Pci.NicFamily)
    (nextTail cachedTdh0 : UInt32) : BaseIO (Bool × UInt32) := do
  let mask := ringEntries - 1
  let mut cachedTdh := cachedTdh0 &&& mask
  if nextTail == cachedTdh then
    cachedTdh := (← Hal.rd32 (dBar + tdhOff dFam)) &&& mask
    if nextTail == cachedTdh then
      for _ in [:200] do
        Hal.pause
        cachedTdh := (← Hal.rd32 (dBar + tdhOff dFam)) &&& mask
        if nextTail != cachedTdh then break
    if nextTail == cachedTdh then
      return (false, cachedTdh)
  let mut wb ← Hal.rd32 (tdPa + 12)
  if (wb &&& 0x1) == 0 then
    for _ in [:200] do
      Hal.pause
      wb ← Hal.rd32 (tdPa + 12)
      if (wb &&& 0x1) != 0 then break
  if (wb &&& 0x1) == 0 then
    return (false, cachedTdh)
  return (true, cachedTdh)

/-- Compile-time linear (`@* DmaBuf`) zero-copy RX↔TX descriptor buffer swap:
    consumes `rxBuf` onto `tdPa`/`slotPa` and returns the retired `replBuf : @* DmaBuf`. -/
def swapTxSlotDma (slotPa tdPa : UInt64) (rxBuf : @* DmaBuf) (txLen : UInt32) : BaseIO (@* DmaBuf) := do
  let replPa ← Hal.rd64 slotPa
  let srcPa := DmaBuf.intoPa rxBuf
  Hal.wr64 slotPa srcPa
  Hal.wr64 (tdPa + 0) srcPa
  Hal.wr32 (tdPa + 8) (encodeAdvTxdCmdLen txLen)
  Hal.wr32 (tdPa + 12) (encodeAdvTxdOlInfo txLen)
  DmaBuf.fromPa replPa

@[noinline] private def execSwapSlotDma (slotPa tdPa srcPa : UInt64) (txLen : UInt32) : BaseIO UInt64 := do
  let rxBuf ← DmaBuf.fromPa srcPa
  let replBuf ← swapTxSlotDma slotPa tdPa rxBuf txLen
  return DmaBuf.intoPa replBuf

private def swapRxBufToTxHw (dDmaBase dBar : UInt64) (dstPort : Nat) (dFam : Pci.NicFamily)
    (txTail0 cachedTdh0 : UInt32) (srcPa : UInt64) (txLen : UInt32)
    : BaseIO (Bool × UInt32 × UInt32 × UInt64) := do
  let mask := ringEntries - 1
  let txTail := txTail0 &&& mask
  let nextTail := (txTail + 1) &&& mask
  let dTBase := txRingPa dDmaBase dstPort
  let tdPa := dTBase + txTail.toUInt64 * descStride
  let (ready, cachedTdh) ← checkTxSlotReady dBar tdPa dFam nextTail cachedTdh0
  if !ready then
    return (false, txTail, cachedTdh, srcPa)
  let slotPa := txSlotBufPa dDmaBase dstPort txTail.toNat
  let replPa ← execSwapSlotDma slotPa tdPa srcPa txLen
  return (true, nextTail, cachedTdh, replPa)

/-- Zero-copy DMA-to-DMA L2 burst forwarding from `srcPort` to `dstPort` via `@* DmaBuf` RX↔TX swap
    (zero `Hal.memmove` payload copies; pads `< 60 B` in-place inside the 2 KiB RX buffer) with
    batched `RDT0` / `TDT0` doorbells. Leaves ARP and IPv4 packets addressed to `skipLocalIp`
    on the RX ring so `NetControl.pollAllPorts` handles management without losing `:5112`.
    Returns `(forwardedPkts, forwardedBytes)`. -/
def forwardBurst (srcPort dstPort : Nat) (maxPkts : Nat := 64) (skipLocalIp : UInt32 := 0)
    : BaseIO (UInt64 × UInt64) := do
  if srcPort == dstPort then return (0, 0)
  let ps ← portsRef.get
  if hs : srcPort < ps.size then
    if hd : dstPort < ps.size then
      let s := ps[srcPort]
      let d := ps[dstPort]
      if !s.initialized || !d.initialized || !s.linkUp || !d.linkUp then return (0, 0)
      let mask := ringEntries - 1
      let sBar := s.nic.bar0Pa
      let dBar := d.nic.bar0Pa
      let sRBase := rxRingPa s.dmaBase srcPort
      let mut rxCur := s.rxCur &&& mask
      let mut txTail := d.txTail &&& mask
      let mut dTdh := (← Hal.rd32 (dBar + tdhOff d.nic.family)) &&& mask
      let mut fwdPkts : UInt64 := 0
      let mut fwdBytes : UInt64 := 0
      let mut dropPkts : UInt64 := 0
      let mut lastRdt : UInt32 := 0
      let mut didRx := false
      for _ in [:maxPkts] do
        let rdPa := sRBase + rxCur.toUInt64 * descStride
        let status ← Hal.rd32 (rdPa + 8)
        if (status &&& 0x1) == 0 then break
        let rawLen := (← Hal.rd32 (rdPa + 12)) &&& 0xFFFF
        let rxSlotPa := rxSlotBufPa s.dmaBase srcPort rxCur.toNat
        let srcBuf ← Hal.rd64 rxSlotPa
        let mut refillBuf := srcBuf
        if skipLocalIp != 0 && rawLen >= 14 then
          let hdr := MutByteSlice.fromRawAddr srcBuf rawLen
          let ethType ← hdr.getU16BE 12
          if ethType == 0x0806 then
            break
          if ethType == 0x0800 && rawLen >= 34 then
            let dstIp ← hdr.getU32BE 30
            if dstIp == skipLocalIp then
              break
        if fwdPkts == 0 && rawLen >= 14 then
          recordPeerFromPa srcPort srcBuf rawLen
        if rawLen >= 14 && rawLen <= 1536 then
          let pktLen := if rawLen < 60 then 60 else rawLen
          if rawLen < 60 then
            (MutByteSlice.fromRawAddr srcBuf 60).zeroRange rawLen (60 - rawLen)
          let (swapped, nextTail, nextTdh, outPa) ←
            swapRxBufToTxHw d.dmaBase dBar dstPort d.nic.family txTail dTdh srcBuf pktLen
          dTdh := nextTdh
          if swapped then
            txTail := nextTail
            refillBuf := outPa
            Hal.wr64 rxSlotPa outPa
            fwdPkts := fwdPkts + 1
            fwdBytes := fwdBytes + pktLen.toUInt64
          else
            dropPkts := dropPkts + 1
        -- Re-arm source RX descriptor
        Hal.wr64 (rdPa + 0) refillBuf
        Hal.wr64 (rdPa + 8) 0
        lastRdt := rxCur
        rxCur := (rxCur + 1) &&& mask
        didRx := true
      if didRx then
        Hal.mfence
        Hal.wr32 (sBar + rdtOff s.nic.family) lastRdt
        if fwdPkts > 0 then
          Hal.wr32 (dBar + tdtOff d.nic.family) txTail
        let ps1 := ps.set srcPort { s with
          rxCur := rxCur
          rxPkts := s.rxPkts + fwdPkts + dropPkts
          rxBytes := s.rxBytes + fwdBytes }
        have hd1 : dstPort < ps1.size := by rw [Array.size_set]; exact hd
        portsRef.set (ps1.set dstPort { d with
          txTail := txTail
          txCachedTdh := dTdh
          txPkts := d.txPkts + fwdPkts
          txBytes := d.txBytes + fwdBytes
          txDrops := d.txDrops + dropPkts } hd1)
      return (fwdPkts, fwdBytes)
  return (0, 0)

/-- Computes the bitmask of currently initialized and link-up ports inside `bridgeMask`. -/
def activeBridgeMask (ps : @& Array PortState) (bridgeMask : UInt32) : UInt32 := Id.run do
  let mut m : UInt32 := 0
  for i in [:ps.size] do
    let p := ps[i]!
    let bit : UInt32 := (1 : UInt32) <<< i.toUInt32
    if (bridgeMask &&& bit) != 0 && p.initialized && p.linkUp then
      m := m ||| bit
  return m

/-- Enqueues one raw DMA frame (`srcBuf`, `rawLen` in `14..1536`) onto `dstPort`'s TX ring and kicks `TDT0`. -/
private def enqueueRawDmaToPort (dstPort : Nat) (srcBuf : UInt64) (rawLen : UInt32) : BaseIO Bool := do
  let ps ← portsRef.get
  if hd : dstPort < ps.size then
    let d := ps[dstPort]
    if !d.initialized || !d.linkUp then return false
    let mask := ringEntries - 1
    let dBar := d.nic.bar0Pa
    let dTBase := txRingPa d.dmaBase dstPort
    let txTail := d.txTail &&& mask
    let nextTail := (txTail + 1) &&& mask
    let mut dTdh := (← Hal.rd32 (dBar + tdhOff d.nic.family)) &&& mask
    if nextTail == dTdh then
      for _ in [:400] do
        Hal.pause
        dTdh := (← Hal.rd32 (dBar + tdhOff d.nic.family)) &&& mask
        if nextTail != dTdh then break
    if nextTail == dTdh then
      portsRef.set (ps.set dstPort { d with txDrops := d.txDrops + 1, txCachedTdh := dTdh } hd)
      return false
    let pktLen := if rawLen < 60 then 60 else rawLen
    let tdPa := dTBase + txTail.toUInt64 * descStride
    let mut wb ← Hal.rd32 (tdPa + 12)
    if (wb &&& 0x1) == 0 then
      for _ in [:400] do
        Hal.pause
        wb ← Hal.rd32 (tdPa + 12)
        if (wb &&& 0x1) != 0 then break
    if (wb &&& 0x1) == 0 then
      portsRef.set (ps.set dstPort { d with txDrops := d.txDrops + 1, txCachedTdh := dTdh } hd)
      return false
    let dstBuf ← Hal.rd64 (txSlotBufPa d.dmaBase dstPort txTail.toNat)
    Hal.memmove dstBuf srcBuf rawLen.toUInt64
    if rawLen < 60 then
      Hal.memzero (dstBuf + rawLen.toUInt64) (60 - rawLen).toUInt64
    Hal.wr64 (tdPa + 0) dstBuf
    Hal.wr32 (tdPa + 8) (encodeAdvTxdCmdLen pktLen)
    Hal.wr32 (tdPa + 12) (encodeAdvTxdOlInfo pktLen)
    Hal.mfence
    Hal.wr32 (dBar + tdtOff d.nic.family) nextTail
    portsRef.set (ps.set dstPort { d with
      txTail := nextTail
      txCachedTdh := dTdh
      txPkts := d.txPkts + 1
      txBytes := d.txBytes + pktLen.toUInt64 } hd)
    return true
  return false

/-- Batched DMA enqueue operating on a caller-cached `Array PortState`:
    only polls PCIe `TDH` when `nextTail == txCachedTdh`, defers `mfence` + `TDT` doorbell +
    `portsRef.set` to once per burst for dramatic 10G↔10G bridge throughput gains. -/
def enqueueRawDmaLocal (ps : Array PortState) (dstPort : Nat)
    (srcBuf : UInt64) (rawLen : UInt32) : BaseIO (Array PortState × Bool) := do
  if hd : dstPort < ps.size then
    let d := ps[dstPort]
    if !d.initialized || !d.linkUp then return (ps, false)
    let mask := ringEntries - 1
    let dBar := d.nic.bar0Pa
    let dTBase := txRingPa d.dmaBase dstPort
    let txTail := d.txTail &&& mask
    let nextTail := (txTail + 1) &&& mask
    let mut cachedTdh := d.txCachedTdh &&& mask
    if nextTail == cachedTdh then
      -- Flush any queued descriptors isn't possible per-port without mfence, so poll live TDH
      cachedTdh := (← Hal.rd32 (dBar + tdhOff d.nic.family)) &&& mask
      if nextTail == cachedTdh then
        -- Brief spin for hardware to advance TDH before counting a drop
        for _ in [:200] do
          Hal.pause
          cachedTdh := (← Hal.rd32 (dBar + tdhOff d.nic.family)) &&& mask
          if nextTail != cachedTdh then break
      if nextTail == cachedTdh then
        return (ps.set dstPort { d with txDrops := d.txDrops + 1, txCachedTdh := cachedTdh } hd, false)
    let pktLen := if rawLen < 60 then 60 else rawLen
    let tdPa := dTBase + txTail.toUInt64 * descStride
    let mut wb ← Hal.rd32 (tdPa + 12)
    if (wb &&& 0x1) == 0 then
      for _ in [:200] do
        Hal.pause
        wb ← Hal.rd32 (tdPa + 12)
        if (wb &&& 0x1) != 0 then break
    if (wb &&& 0x1) == 0 then
      return (ps.set dstPort { d with txDrops := d.txDrops + 1, txCachedTdh := cachedTdh } hd, false)
    let dstBuf ← Hal.rd64 (txSlotBufPa d.dmaBase dstPort txTail.toNat)
    Hal.memmove dstBuf srcBuf rawLen.toUInt64
    if rawLen < 60 then
      Hal.memzero (dstBuf + rawLen.toUInt64) (60 - rawLen).toUInt64
    Hal.wr64 (tdPa + 0) dstBuf
    Hal.wr32 (tdPa + 8) (encodeAdvTxdCmdLen pktLen)
    Hal.wr32 (tdPa + 12) (encodeAdvTxdOlInfo pktLen)
    let ps' := ps.set dstPort { d with
      txTail := nextTail
      txCachedTdh := cachedTdh
      txPkts := d.txPkts + 1
      txBytes := d.txBytes + pktLen.toUInt64 } hd
    return (ps', true)
  return (ps, false)

/-- True zero-copy `@* DmaBuf` buffer-swap TX enqueue for single-destination unicast frames:
    pads `< 60 B` in-place inside the 2 KiB RX buffer, delegates linear `@* DmaBuf` swap to
    `tryZeroCopySwapDma`, and returns `(ps', some replPa)` on success or `(ps', none)` when transiently full. -/
def enqueueZeroCopySwapLocal (ps : Array PortState) (dstPort : Nat)
    (srcBuf : UInt64) (rawLen : UInt32) : BaseIO (Array PortState × Option UInt64) := do
  if hd : dstPort < ps.size then
    let d := ps[dstPort]
    if !d.initialized || !d.linkUp then return (ps, none)
    let txLen := if rawLen < 60 then 60 else rawLen
    if rawLen < 60 then
      (MutByteSlice.fromRawAddr srcBuf 60).zeroRange rawLen (60 - rawLen)
    let (swapped, nextTail, cachedTdh, outPa) ←
      swapRxBufToTxHw d.dmaBase d.nic.bar0Pa dstPort d.nic.family d.txTail d.txCachedTdh srcBuf txLen
    if !swapped then
      return (ps.set dstPort { d with txCachedTdh := cachedTdh } hd, none)
    let ps' := ps.set dstPort { d with
      txTail := nextTail
      txCachedTdh := cachedTdh
      txPkts := d.txPkts + 1
      txBytes := d.txBytes + txLen.toUInt64 } hd
    return (ps', some outPa)
  return (ps, none)

/-- Returns the lowest set port index `0..7` in a non-zero single-bit mask. -/
@[inline] def singleBitPort (m : UInt32) : Nat :=
  if (m &&& 0x01) != 0 then 0
  else if (m &&& 0x02) != 0 then 1
  else if (m &&& 0x04) != 0 then 2
  else if (m &&& 0x08) != 0 then 3
  else if (m &&& 0x10) != 0 then 4
  else if (m &&& 0x20) != 0 then 5
  else if (m &&& 0x40) != 0 then 6
  else 7

/-- Flushes deferred `TDT` doorbells for every port marked in `dirtyTxMask` after a single `Hal.mfence`. -/
def flushDirtyTxDoorbells (ps : @& Array PortState) (dirtyTxMask : UInt32) : BaseIO Unit := do
  if dirtyTxMask == 0 then return ()
  Hal.mfence
  for dp in [:ps.size] do
    if (dirtyTxMask &&& ((1 : UInt32) <<< dp.toUInt32)) != 0 then
      let d := ps[dp]!
      Hal.wr32 (d.nic.bar0Pa + tdtOff d.nic.family) d.txTail

/-- Switches a materialized slow-path frame (such as non-local ARP broadcast or non-local IPv4)
    across active linked ports in `bridgeMask` with FDB MAC learning. -/
def bridgeSlowFrame (srcPort : Nat) (bridgeMask : UInt32) (frame : @& ByteArray) : BaseIO (UInt64 × UInt64) := do
  if frame.size < 14 || frame.size > 1536 then return (0, 0)
  let ps ← portsRef.get
  let srcBit : UInt32 := (1 : UInt32) <<< srcPort.toUInt32
  if (bridgeMask &&& srcBit) == 0 then return (0, 0)
  let actMask := activeBridgeMask ps bridgeMask
  if (actMask &&& (actMask - 1)) == 0 then return (0, 0)
  let dmaBase ← Hal.dmaBase
  let sa48 := mac48OfBytes frame 6
  let da48 := mac48OfBytes frame 0
  fdbLearnMac48 dmaBase sa48 srcPort
  let outMask ← fdbLookupDestMask dmaBase da48 actMask srcPort
  if outMask == 0 then return (0, 0)
  let mut pkts : UInt64 := 0
  let mut bytes : UInt64 := 0
  for dstPort in [:ps.size] do
    if (outMask &&& ((1 : UInt32) <<< dstPort.toUInt32)) != 0 then
      if ← txFrame dstPort frame then
        pkts := pkts + 1
        bytes := bytes + (max 60 frame.size).toUInt64
  return (pkts, bytes)

/-- Zero-allocation multi-port L2 MAC-learning switch poll across all active linked ports in `bridgeMask`
    (e.g. `0xF4` = `OPT1 10G Port 2 ↔ LAN1..LAN4 Ports 4..7`).
    - Learns source MACs directly in DMA-backed 2-way FDB (`fdbBasePa`).
    - Unicast frames to learned destinations forward solely to their target port (fast batched `Hal.memmove`).
    - Broadcast/multicast/unknown-unicast flood only to `linkUp == true` ports (never stalling on unlinked jacks).
    - Leaves ARP and local management IPv4 frames on RX rings for `NetControl.pollAllPorts`. -/
def bridgePollGroup (bridgeMask : UInt32) (maxPktsPerPort : Nat := 128) (skipLocalIp : UInt32 := 0)
    : BaseIO (UInt64 × UInt64) := do
  if (bridgeMask &&& (bridgeMask - 1)) == 0 then return (0, 0)
  let mut ps ← portsRef.get
  let actMask := activeBridgeMask ps bridgeMask
  if (actMask &&& (actMask - 1)) == 0 then return (0, 0)
  let mask := ringEntries - 1
  let burstLim : Nat := min maxPktsPerPort (ringEntries.toNat / 2)
  let mut totalPkts : UInt64 := 0
  let mut totalBytes : UInt64 := 0
  let mut anyDirty := false
  for srcPort in [:ps.size] do
    let srcBit : UInt32 := (1 : UInt32) <<< srcPort.toUInt32
    if (actMask &&& srcBit) != 0 then
      if hs : srcPort < ps.size then
        let s := ps[srcPort]
        if s.initialized && s.linkUp then
          let sBar := s.nic.bar0Pa
          let sRBase := rxRingPa s.dmaBase srcPort
          let mut rxCur := s.rxCur &&& mask
          let mut rxDrained : UInt64 := 0
          let mut rxBytesAcc : UInt64 := 0
          let mut lastRdt : UInt32 := 0
          let mut didRx := false
          let mut dirtyTxMask : UInt32 := 0
          for _ in [:burstLim] do
            let rdPa := sRBase + rxCur.toUInt64 * descStride
            let status ← Hal.rd32 (rdPa + 8)
            if (status &&& 0x1) == 0 then break
            let rawLen := (← Hal.rd32 (rdPa + 12)) &&& 0xFFFF
            let srcBuf ← Hal.rd64 (rxSlotBufPa s.dmaBase srcPort rxCur.toNat)
            let mut refillBuf := srcBuf
            if skipLocalIp != 0 && rawLen >= 14 then
              let hdr := MutByteSlice.fromRawAddr srcBuf rawLen
              let ethType ← hdr.getU16BE 12
              if ethType == 0x0806 then
                break
              if ethType == 0x0800 && rawLen >= 34 then
                let dstIp ← hdr.getU32BE 30
                if dstIp == skipLocalIp || (skipLocalIp == 0xC0A802D8 && dstIp == 0xC0A802D9) then
                  break
            if rawLen >= 14 && rawLen <= 1536 then
              if rxDrained == 0 then
                recordPeerFromPa srcPort srcBuf rawLen
              let sa48 ← readMac48Pa (srcBuf + 6)
              let da48 ← readMac48Pa srcBuf
              fdbLearnMac48 s.dmaBase sa48 srcPort
              let outMask ← fdbLookupDestMask s.dmaBase da48 actMask srcPort
              let pktLen := if rawLen < 60 then 60 else rawLen
              rxBytesAcc := rxBytesAcc + pktLen.toUInt64
              if outMask != 0 && (outMask &&& (outMask - 1)) == 0 then
                -- Zero-copy unicast @* DmaBuf swap fast path (0 payload bytes copied!)
                let dstPort := singleBitPort outMask
                let dstBit : UInt32 := (1 : UInt32) <<< dstPort.toUInt32
                let (psNext, repl0?) ← enqueueZeroCopySwapLocal ps dstPort srcBuf rawLen
                ps := psNext
                let mut repl? := repl0?
                if repl?.isNone && (dirtyTxMask &&& dstBit) != 0 then
                  flushDirtyTxDoorbells ps dirtyTxMask
                  dirtyTxMask := 0
                  let (psRetry, repl1?) ← enqueueZeroCopySwapLocal ps dstPort srcBuf rawLen
                  ps := psRetry
                  repl? := repl1?
                match repl? with
                | some repl =>
                  refillBuf := repl
                  Hal.wr64 (rxSlotBufPa s.dmaBase srcPort rxCur.toNat) repl
                  dirtyTxMask := dirtyTxMask ||| dstBit
                  totalPkts := totalPkts + 1
                  totalBytes := totalBytes + pktLen.toUInt64
                  if (rxDrained &&& 31) == 31 then
                    flushDirtyTxDoorbells ps dirtyTxMask
                    dirtyTxMask := 0
                | none =>
                  if hdp : dstPort < ps.size then
                    let dp := ps[dstPort]
                    ps := ps.set dstPort { dp with txDrops := dp.txDrops + 1 } hdp
              else if outMask != 0 then
                for dstPort in [:ps.size] do
                  let dstBit : UInt32 := (1 : UInt32) <<< dstPort.toUInt32
                  if (outMask &&& dstBit) != 0 then
                    let (psNext, ok) ← enqueueRawDmaLocal ps dstPort srcBuf rawLen
                    ps := psNext
                    if ok then
                      dirtyTxMask := dirtyTxMask ||| dstBit
                      totalPkts := totalPkts + 1
                      totalBytes := totalBytes + pktLen.toUInt64
                      if (rxDrained &&& 31) == 31 then
                        flushDirtyTxDoorbells ps dirtyTxMask
                        dirtyTxMask := 0
            Hal.wr64 (rdPa + 0) refillBuf
            Hal.wr64 (rdPa + 8) 0
            lastRdt := rxCur
            rxCur := (rxCur + 1) &&& mask
            rxDrained := rxDrained + 1
            didRx := true
          if didRx || dirtyTxMask != 0 then
            if dirtyTxMask != 0 then
              flushDirtyTxDoorbells ps dirtyTxMask
            else
              Hal.mfence
            if didRx then
              Hal.wr32 (sBar + rdtOff s.nic.family) lastRdt
              if hs2 : srcPort < ps.size then
                let sCur := ps[srcPort]
                ps := ps.set srcPort { sCur with
                  rxCur := rxCur
                  rxPkts := sCur.rxPkts + rxDrained
                  rxBytes := sCur.rxBytes + rxBytesAcc } hs2
            anyDirty := true
  if anyDirty then
    portsRef.set ps
  return (totalPkts, totalBytes)

/-- Zero-allocation bare-metal RX benchmark on `portIdx` for `durationMs` ms.
    Counts IPv4 UDP packets matching `udpPort` (or all frames if `udpPort == 0`).
    Returns `(elapsedMs, matchPkts, payBytes, wireBytes)`. -/
def rxBenchZeroCopy (portIdx : Nat) (udpPort : UInt16) (durationMs : UInt64)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if !st.initialized then return (0, 0, 0, 0)
    let mask := ringEntries - 1
    let rBase := rxRingPa st.dmaBase portIdx
    let rdtR := st.nic.bar0Pa + rdtOff st.nic.family
    let portHi : UInt8 := (udpPort >>> 8).toUInt8
    let portLo : UInt8 := (udpPort &&& 0xFF).toUInt8
    let startMs ← Hal.timeMs
    let endMs := startMs + durationMs
    let mut cur := st.rxCur &&& mask
    let mut matchPkts : UInt64 := 0
    let mut payBytes : UInt64 := 0
    let mut wireBytes : UInt64 := 0
    let mut allPkts : UInt64 := 0
    let mut allBytes : UInt64 := 0
    let mut outer : UInt32 := 0
    let mut running := true
    while running do
      let mut batch : UInt32 := 0
      let mut lastIdx : UInt32 := 0
      while batch < 64 do
        let dPa := rBase + cur.toUInt64 * descStride
        let status ← Hal.rd32 (dPa + 8)
        if (status &&& 0x1) == 0 then break
        let pktLen := (← Hal.rd32 (dPa + 12)) &&& 0xFFFF
        let bPa ← Hal.rd64 (rxSlotBufPa st.dmaBase portIdx cur.toNat)
        if udpPort == 0 then
          matchPkts := matchPkts + 1
          wireBytes := wireBytes + pktLen.toUInt64
          payBytes := payBytes + (if pktLen > 42 then (pktLen - 42).toUInt64 else 0)
        else if pktLen >= 42 then
          let etHi ← Hal.rd8 (bPa + 12)
          let etLo ← Hal.rd8 (bPa + 13)
          let proto ← Hal.rd8 (bPa + 23)
          if etHi == 0x08 && etLo == 0x00 && proto == 17 then
            let dpHi ← Hal.rd8 (bPa + 36)
            let dpLo ← Hal.rd8 (bPa + 37)
            if dpHi == portHi && dpLo == portLo then
              matchPkts := matchPkts + 1
              wireBytes := wireBytes + pktLen.toUInt64
              payBytes := payBytes + (pktLen - 42).toUInt64
        Hal.wr64 (dPa + 0) bPa
        Hal.wr64 (dPa + 8) 0
        lastIdx := cur
        cur := (cur + 1) &&& mask
        batch := batch + 1
        allPkts := allPkts + 1
        allBytes := allBytes + pktLen.toUInt64
      if batch > 0 then
        Hal.mfence
        Hal.wr32 rdtR lastIdx
      outer := outer + 1
      if (outer &&& 0xFF) == 0 then
        if (← Hal.timeMs) >= endMs then
          running := false
    let elapsedMs := (← Hal.timeMs) - startMs
    portsRef.set (ps.set portIdx { st with
      rxCur := cur
      rxPkts := st.rxPkts + allPkts
      rxBytes := st.rxBytes + allBytes })
    return (elapsedMs, matchPkts, payBytes, wireBytes)
  return (0, 0, 0, 0)

/-- Zero-copy bare-metal TX benchmark on `portIdx` for `durationMs` ms.
    Strictly guards BOTH `nextTail != tdh` AND descriptor `DD` bit before reusing any slot,
    and waits for final TX ring drain on exit. Returns `(elapsedMs, sentPkts, wireBytes)`. -/
def txBenchZeroCopy (portIdx : Nat) (frame : @& ByteArray) (durationMs : UInt64)
    : BaseIO (UInt64 × UInt64 × UInt64) := do
  let ps ← portsRef.get
  if h : portIdx < ps.size then
    let st := ps[portIdx]
    if !st.initialized || frame.size < 60 || frame.size > 1536 then return (0, 0, 0)
    let mask := ringEntries - 1
    let tBase := txRingPa st.dmaBase portIdx
    let bar := st.nic.bar0Pa
    let tdhR := bar + tdhOff st.nic.family
    let tdtR := bar + tdtOff st.nic.family
    let pktLen := frame.size.toUInt32
    let cmdLen := encodeAdvTxdCmdLen pktLen
    let olInfo := encodeAdvTxdOlInfo pktLen

    -- Wait for any prior TX descriptors to drain before reusing slot 0 buffer
    let preDeadline := (← Hal.timeMs) + 50
    while (← Hal.rd32 tdhR) != st.txTail && (← Hal.timeMs) < preDeadline do
      Hal.pause

    -- Copy frame once into TX slot 0 buffer
    let bPa ← Hal.rd64 (txSlotBufPa st.dmaBase portIdx 0)
    Hal.writeBytes bPa frame 0 pktLen
    -- Pre-fill all descriptor buffer pointers (and mark DD=1 so initial check passes when free)
    for i in [:ringEntries.toNat] do
      let dPa := tBase + i.toUInt64 * descStride
      Hal.wr64 (dPa + 0) bPa
      Hal.wr32 (dPa + 8) 0
      Hal.wr32 (dPa + 12) 0x1
    Hal.mfence

    let startMs ← Hal.timeMs
    let endMs := startMs + durationMs
    let mut tail := st.txTail &&& mask
    let mut sentPkts : UInt64 := 0
    let mut outer : UInt32 := 0
    let mut running := true
    while running do
      let tdh := (← Hal.rd32 tdhR) &&& mask
      let mut batch : UInt32 := 0
      while batch < 32 do
        let nextTail := (tail + 1) &&& mask
        if nextTail == tdh then break
        let dPa := tBase + tail.toUInt64 * descStride
        let wb ← Hal.rd32 (dPa + 12)
        if (wb &&& 0x1) == 0 then break
        Hal.wr64 (dPa + 0) bPa
        Hal.wr32 (dPa + 8) cmdLen
        Hal.wr32 (dPa + 12) olInfo
        tail := nextTail
        batch := batch + 1
      if batch > 0 then
        Hal.mfence
        Hal.wr32 tdtR tail
        sentPkts := sentPkts + batch.toUInt64
      outer := outer + 1
      if (outer &&& 0xFF) == 0 then
        if (← Hal.timeMs) >= endMs then
          running := false
    let elapsedMs := (← Hal.timeMs) - startMs
    -- Drain all in-flight TX descriptors and restore shadow buffer pointers + DD=1 for zero-copy swap
    let endDeadline := (← Hal.timeMs) + 50
    while (← Hal.rd32 tdhR) != tail && (← Hal.timeMs) < endDeadline do
      Hal.pause
    for i in [:ringEntries.toNat] do
      let dPa := tBase + i.toUInt64 * descStride
      let slotBuf ← Hal.rd64 (txSlotBufPa st.dmaBase portIdx i)
      Hal.wr64 (dPa + 0) slotBuf
      Hal.wr32 (dPa + 8) 0
      Hal.wr32 (dPa + 12) 0x1
    Hal.mfence
    let wireBytes := sentPkts * pktLen.toUInt64
    portsRef.set (ps.set portIdx { st with
      txTail := tail
      txCachedTdh := tail
      txPkts := st.txPkts + sentPkts
      txBytes := st.txBytes + wireBytes })
    return (elapsedMs, sentPkts, wireBytes)
  return (0, 0, 0)

def selfTestIntelNic : BaseIO Bool := do
  let dmaBase : UInt64 := 0x10000000
  let ringGeomOk :=
    rxRingPa dmaBase 0 == 0x10000000 &&
    txRingPa dmaBase 0 == 0x10002000 &&
    rxBufPa dmaBase 0 1 == 0x10004800 &&
    txBufPa dmaBase 0 0 == 0x10104000 &&
    rxRingPa dmaBase 1 == 0x10220000 &&
    rxSlotBufPa dmaBase 0 0 == 0x10204000 &&
    txSlotBufPa dmaBase 0 511 + 8 <= dmaBase + portStride &&
    (maxPorts.toUInt64 * portStride <= 32 * 1024 * 1024)
  let descOk :=
    encodeAdvTxdCmdLen 1514 == 0x2B3005EA &&
    encodeAdvTxdOlInfo 1514 == ((1514 : UInt32) <<< 14) &&
    encodeAdvTxdCmdLen 60 == 0x2B30003C
  let macOk :=
    isValidMac (macFromRalRah 0x77EC9000 0x8000196A) &&
    !isValidMac (ByteArray.mk #[0, 0, 0, 0, 0, 0]) &&
    !isValidMac (ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]) &&
    !isValidMac (ByteArray.mk #[0x01, 0x00, 0x5E, 0x00, 0x00, 0x01])
  let liveDma ← Hal.dmaBase
  let liveSz  ← Hal.dmaSize
  let fdbOk ←
    if liveDma != 0 && liveSz >= fdbOffset + fdbBytes then do
      fdbClear liveDma
      let act : UInt32 := 0x34 -- Port 2 (OPT1) + Port 4 (LAN1) + Port 5 (LAN2) linked
      let macUplink := mac48OfBytes (ByteArray.mk #[0x02, 0xAA, 0xBB, 0xCC, 0x00, 0x02]) 0
      let macAp1    := mac48OfBytes (ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x01]) 0
      let macAp2    := mac48OfBytes (ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x01, 0x01]) 0
      let bcast48   := mac48OfBytes (ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]) 0
      let unkMask ← fdbLookupDestMask liveDma macAp1 act 2
      fdbLearnMac48 liveDma macUplink 2
      fdbLearnMac48 liveDma macAp1 4
      fdbLearnMac48 liveDma macAp2 5
      let toAp1 ← fdbLookupDestMask liveDma macAp1 act 2
      let toAp2 ← fdbLookupDestMask liveDma macAp2 act 2
      let toUp  ← fdbLookupDestMask liveDma macUplink act 5
      let hair  ← fdbLookupDestMask liveDma macAp1 act 4
      let bcast ← fdbLookupDestMask liveDma bcast48 act 2
      -- Roaming / downed port fallback: if Port 4 drops out of activeMask, traffic floods to discover roamed port
      let roam  ← fdbLookupDestMask liveDma macAp1 0x24 2
      fdbClear liveDma
      pure (unkMask == 0x30 && toAp1 == 0x10 && toAp2 == 0x20 &&
            toUp == 0x04 && hair == 0 && bcast == 0x30 && roam == 0x20)
    else pure true
  let ok := ringGeomOk && descOk && macOk && fdbOk
  Hal.serialPuts "X86 IntelNic      : "
  Hal.serialPrintln (if ok then "PASS" else "FAIL")
  return ok

end IntelNic

end SiloX86
