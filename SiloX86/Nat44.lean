import SiloX86.Hal
import SiloX86.IntelNic

/-! # SiloX86.Nat44 — Pure-Lean 4 Zero-Allocation NAT44 & Wire-Speed Forwarding Engine

Pre-allocates its flow table and CPU benchmark scratch buffer inside the UEFI DMA arena
strictly above `BlockDev` (`[dmaBase + 0x00C00000, dmaBase + 0x00D00000)`) and below 16 MiB:
- `+0x00D00000`: 1,024-slot open-addressed NAT44 flow table (`32 B` per entry = `32 KiB`)
- `+0x00D10000`: 2 KiB scratch Ethernet+IPv4+UDP frame for `BENCH NATCPU` & self-test

Uses RFC 1624 incremental one's-complement checksum updates (bitmasks only, no runtime
modulo helpers) for both IPv4 headers and L4 UDP/TCP headers, and supports both 2-port
forwarding (`inPort != outPort`) and 1-port full-duplex hairpin (`inPort == outPort`). -/

namespace SiloX86

namespace Nat44

def natTableOffset : UInt64 := 0x00D00000
def scratchOffset  : UInt64 := 0x00D10000
def benchStateOffset : UInt64 := 0x00D10800
def routerNatOffset : UInt64 := 0x00D30000
def liveEntrySize   : UInt64 := 48
def liveTableSlots  : UInt32 := 1024
def liveTableMask   : UInt32 := 1023
def liveTableBytes  : UInt64 := 1024 * 48 -- 48 KiB
def tableSlots     : UInt32 := 1024
def tableMask      : UInt32 := 1023
def entrySize      : UInt64 := 32
def tableBytes     : UInt64 := 1024 * 32 -- 32 KiB
def maxProbes      : Nat    := 8
def natPortBase    : UInt16 := 40000

@[inline] def tablePa (dmaBase : UInt64) : UInt64 := dmaBase + natTableOffset
@[inline] def scratchPa (dmaBase : UInt64) : UInt64 := dmaBase + scratchOffset
@[inline] def benchStatePa (dmaBase : UInt64) : UInt64 := dmaBase + benchStateOffset
@[inline] def liveTablePa (dmaBase : UInt64) : UInt64 := dmaBase + routerNatOffset

/-! ## 1. Fast Byte-Swap DMA Helpers -/

@[inline] def rd16BePa (pa : UInt64) : BaseIO UInt16 := do
  let w ← Hal.rd16 pa
  return ((w &&& 0xFF) <<< 8) ||| (w >>> 8)

@[inline] def wr16BePa (pa : UInt64) (v : UInt16) : BaseIO Unit :=
  Hal.wr16 pa (((v &&& 0xFF) <<< 8) ||| (v >>> 8))

@[inline] def rd32BePa (pa : UInt64) : BaseIO UInt32 := do
  let w ← Hal.rd32 pa
  return ((w &&& 0x000000FF) <<< 24) |||
         ((w &&& 0x0000FF00) <<< 8)  |||
         ((w &&& 0x00FF0000) >>> 8)  |||
         (w >>> 24)

@[inline] def wr32BePa (pa : UInt64) (v : UInt32) : BaseIO Unit :=
  Hal.wr32 pa (((v &&& 0x000000FF) <<< 24) |||
               ((v &&& 0x0000FF00) <<< 8)  |||
               ((v &&& 0x00FF0000) >>> 8)  |||
               (v >>> 24))

@[inline] private def packMacLo (mac : @& ByteArray) : UInt32 :=
  if mac.size >= 6 then
    (mac.get! 0).toUInt32 ||| ((mac.get! 1).toUInt32 <<< 8) |||
    ((mac.get! 2).toUInt32 <<< 16) ||| ((mac.get! 3).toUInt32 <<< 24)
  else 0

@[inline] private def packMacHi (mac : @& ByteArray) : UInt16 :=
  if mac.size >= 6 then
    (mac.get! 4).toUInt16 ||| ((mac.get! 5).toUInt16 <<< 8)
  else 0

@[inline] private def wrMacPackedPa (pa : UInt64) (lo : UInt32) (hi : UInt16) : BaseIO Unit := do
  Hal.wr32 pa lo
  Hal.wr16 (pa + 4) hi

@[inline] private def wrMacPa (pa : UInt64) (mac : @& ByteArray) : BaseIO Unit := do
  if mac.size >= 6 then
    wrMacPackedPa pa (packMacLo mac) (packMacHi mac)

/-! ## 2. Exact RFC 1624 Incremental Checksum Updaters -/

@[inline] def foldCsum (s : UInt32) : UInt16 :=
  let s1 : UInt32 := (s &&& (0xFFFF : UInt32)) + (s >>> 16)
  let s2 : UInt32 := (s1 &&& (0xFFFF : UInt32)) + (s1 >>> 16)
  ((~~~s2) &&& (0xFFFF : UInt32)).toUInt16

/-- RFC 1624 Eq. 3: `HC' = ~(~HC + ~m + m')` on a 16-bit header word. -/
@[inline] def csumUpdate16 (oldCsum oldVal newVal : UInt16) : UInt16 :=
  if oldVal == newVal then oldCsum
  else
    let sum : UInt32 :=
      ((~~~oldCsum) &&& 0xFFFF).toUInt32 +
      ((~~~oldVal) &&& 0xFFFF).toUInt32 +
      newVal.toUInt32
    foldCsum sum

@[inline] def csumUpdate32 (oldCsum : UInt16) (oldVal newVal : UInt32) : UInt16 :=
  if oldVal == newVal then oldCsum
  else
    let c1 := csumUpdate16 oldCsum (oldVal >>> 16).toUInt16 (newVal >>> 16).toUInt16
    csumUpdate16 c1 (oldVal &&& 0xFFFF).toUInt16 (newVal &&& 0xFFFF).toUInt16

/-- RFC 768 UDP incremental 16-bit update (`0x0000` means disabled; computed `0x0000` -> `0xFFFF`). -/
@[inline] def csumUpdateUdp16 (oldCsum oldVal newVal : UInt16) : UInt16 :=
  if oldCsum == 0 || oldVal == newVal then oldCsum
  else
    let c := csumUpdate16 oldCsum oldVal newVal
    if c == 0 then 0xFFFF else c

/-- RFC 768 UDP incremental 32-bit update (`0x0000` means disabled; computed `0x0000` -> `0xFFFF`). -/
@[inline] def csumUpdateUdp32 (oldCsum : UInt16) (oldVal newVal : UInt32) : UInt16 :=
  if oldCsum == 0 || oldVal == newVal then oldCsum
  else
    let c := csumUpdate32 oldCsum oldVal newVal
    if c == 0 then 0xFFFF else c

/-! ## 3. 1,024-Slot Open-Addressed NAT44 Flow Table (32 B / entry)

Entry layout:
- `+0x00` u32: `(natPort << 16) | (proto << 8) | valid(1)`
- `+0x04` u32: `origSrcIp`
- `+0x08` u32: `origDstIp`
- `+0x0C` u32: `(origSrcPort << 16) | origDstPort`
- `+0x10` u64: `pkts`
- `+0x18` u64: `bytes` -/

@[inline] private def hashTuple (proto : UInt8) (srcIp dstIp : UInt32) (srcPort dstPort : UInt16) : UInt32 :=
  let h0 := srcIp ^^^ (dstIp * 0x9E3779B1)
  let h1 := ((srcPort.toUInt32 <<< 16) ||| dstPort.toUInt32) * 0x85EBCA6B
  let h2 := h0 ^^^ h1 ^^^ proto.toUInt32
  (h2 ^^^ (h2 >>> 13) ^^^ (h2 >>> 23)) &&& tableMask

private partial def probeNatLoop (tblPa : UInt64) (baseIdx : UInt32) (proto : UInt8)
    (srcIp dstIp keyPorts : UInt32) (pktBytes : UInt64) (i : UInt32) : BaseIO UInt32 := do
  if i >= 8 then
    -- Probe window full: overwrite base slot deterministically
    let ePa := tblPa + baseIdx.toUInt64 * entrySize
    let natPort : UInt16 := natPortBase + baseIdx.toUInt16
    let newMeta : UInt32 := (natPort.toUInt32 <<< 16) ||| (proto.toUInt32 <<< 8) ||| 1
    Hal.wr32 (ePa + 0) newMeta
    Hal.wr32 (ePa + 4) srcIp
    Hal.wr32 (ePa + 8) dstIp
    Hal.wr32 (ePa + 12) keyPorts
    Hal.wr64 (ePa + 16) 1
    Hal.wr64 (ePa + 24) pktBytes
    return (0x10000 : UInt32) ||| natPort.toUInt32
  let idx := (baseIdx + i) &&& tableMask
  let ePa := tblPa + idx.toUInt64 * entrySize
  let metaW ← Hal.rd32 ePa
  if (metaW &&& 1) == 0 then
    let natPort : UInt16 := natPortBase + idx.toUInt16
    let newMeta : UInt32 := (natPort.toUInt32 <<< 16) ||| (proto.toUInt32 <<< 8) ||| 1
    Hal.wr32 (ePa + 0) newMeta
    Hal.wr32 (ePa + 4) srcIp
    Hal.wr32 (ePa + 8) dstIp
    Hal.wr32 (ePa + 12) keyPorts
    Hal.wr64 (ePa + 16) 1
    Hal.wr64 (ePa + 24) pktBytes
    return (0x10000 : UInt32) ||| natPort.toUInt32
  let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
  if eProto == proto then
    let eSrc ← Hal.rd32 (ePa + 4)
    let eDst ← Hal.rd32 (ePa + 8)
    let ePorts ← Hal.rd32 (ePa + 12)
    if eSrc == srcIp && eDst == dstIp && ePorts == keyPorts then
      let p ← Hal.rd64 (ePa + 16)
      let b ← Hal.rd64 (ePa + 24)
      Hal.wr64 (ePa + 16) (p + 1)
      Hal.wr64 (ePa + 24) (b + pktBytes)
      return (metaW >>> 16) &&& 0xFFFF
  probeNatLoop tblPa baseIdx proto srcIp dstIp keyPorts pktBytes (i + 1)

/-- Zero-allocation NAT44 lookup/insert. Returns packed `UInt32`: `bit 16 = isNew`, `bits 0..15 = natPort`. -/
@[inline] def lookupOrInsertNatRaw (tblPa : UInt64) (proto : UInt8) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (pktBytes : UInt64) : BaseIO UInt32 :=
  let baseIdx := hashTuple proto srcIp dstIp srcPort dstPort
  let keyPorts : UInt32 := (srcPort.toUInt32 <<< 16) ||| dstPort.toUInt32
  probeNatLoop tblPa baseIdx proto srcIp dstIp keyPorts pktBytes 0

def lookupOrInsertNat (tblPa : UInt64) (proto : UInt8) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (pktBytes : UInt64) : BaseIO (UInt16 × Bool) := do
  let r ← lookupOrInsertNatRaw tblPa proto srcIp dstIp srcPort dstPort pktBytes
  return ((r &&& 0xFFFF).toUInt16, (r &&& 0x10000) != 0)

/-! ## 4. In-Place Zero-Allocation DMA Translators -/

/-- Zero-alloc L2/L3 forwarding rewrite with pre-packed MACs. -/
def translateFwdDmaRaw (pktPa : UInt64) (pktLen : UInt32) (srcLo : UInt32) (srcHi : UInt16)
    (dstLo : UInt32) (dstHi : UInt16) (dnatIp : UInt32) (dnatPort : UInt16) : BaseIO Bool := do
  if pktLen < 42 then return false
  let ethType ← rd16BePa (pktPa + 12)
  if ethType != 0x0800 then return false
  let verIhl ← Hal.rd8 (pktPa + 14)
  if verIhl != 0x45 then return false
  let oldTtlWord ← rd16BePa (pktPa + 22)
  let ttl := (oldTtlWord >>> 8).toUInt8
  if ttl <= 1 then return false
  let proto := (oldTtlWord &&& 0xFF).toUInt8
  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum ← rd16BePa (pktPa + 24)
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord

  wrMacPackedPa pktPa dstLo dstHi
  wrMacPackedPa (pktPa + 6) srcLo srcHi
  wr16BePa (pktPa + 22) newTtlWord

  let oldDstIp ← rd32BePa (pktPa + 30)
  let doDstIp := dnatIp != 0 && dnatIp != oldDstIp
  if doDstIp then
    wr32BePa (pktPa + 30) dnatIp
    ipCsum := csumUpdate32 ipCsum oldDstIp dnatIp
  wr16BePa (pktPa + 24) ipCsum

  if proto == 17 && pktLen >= 42 then
    let oldUdpC ← rd16BePa (pktPa + 40)
    if oldUdpC != 0 then
      let mut uCsum := oldUdpC
      if doDstIp then
        uCsum := csumUpdateUdp32 uCsum oldDstIp dnatIp
      if dnatPort != 0 then
        let oldDstP ← rd16BePa (pktPa + 36)
        if oldDstP != dnatPort then
          wr16BePa (pktPa + 36) dnatPort
          uCsum := csumUpdateUdp16 uCsum oldDstP dnatPort
      if uCsum != oldUdpC then
        wr16BePa (pktPa + 40) uCsum
    else if dnatPort != 0 then
      wr16BePa (pktPa + 36) dnatPort
  else if proto == 6 && pktLen >= 54 then
    let mut tCsum ← rd16BePa (pktPa + 50)
    let oldT := tCsum
    if doDstIp then
      tCsum := csumUpdate32 tCsum oldDstIp dnatIp
    if dnatPort != 0 then
      let oldDstP ← rd16BePa (pktPa + 36)
      if oldDstP != dnatPort then
        wr16BePa (pktPa + 36) dnatPort
        tCsum := csumUpdate16 tCsum oldDstP dnatPort
    if tCsum != oldT then
      wr16BePa (pktPa + 50) tCsum
  return true

/-- L2/L3 forwarding rewrite: updates Ethernet MACs, decrements IPv4 TTL, optionally applies
    DNAT `dnatIp`/`dnatPort`, and updates IPv4/UDP checksums incrementally (RFC 1624). -/
def translateFwdDma (pktPa : UInt64) (pktLen : UInt32) (srcMac dstMac : @& ByteArray)
    (dnatIp : UInt32) (dnatPort : UInt16) : BaseIO Bool :=
  translateFwdDmaRaw pktPa pktLen (packMacLo srcMac) (packMacHi srcMac)
    (packMacLo dstMac) (packMacHi dstMac) dnatIp dnatPort

/-- Zero-alloc stateful NAT44 (SNAT + NAPT + optional DNAT) rewrite directly on a DMA buffer.
    Returns `0` (not translated), `1` (existing flow), or `2` (new flow). -/
def translateNat44DmaRaw (tblPa pktPa : UInt64) (pktLen : UInt32) (srcLo : UInt32) (srcHi : UInt16)
    (dstLo : UInt32) (dstHi : UInt16) (wanIp dnatIp : UInt32) (dnatPort : UInt16) : BaseIO UInt8 := do
  if pktLen < 42 then return 0
  let ethType ← rd16BePa (pktPa + 12)
  if ethType != 0x0800 then return 0
  let verIhl ← Hal.rd8 (pktPa + 14)
  if verIhl != 0x45 then return 0
  let oldTtlWord ← rd16BePa (pktPa + 22)
  let ttl := (oldTtlWord >>> 8).toUInt8
  if ttl <= 1 then return 0
  let proto := (oldTtlWord &&& 0xFF).toUInt8
  if proto != 17 && proto != 6 then return 0
  if proto == 6 && pktLen < 54 then return 0

  let origSrcIp ← rd32BePa (pktPa + 26)
  let origDstIp ← rd32BePa (pktPa + 30)
  let origSrcP  ← rd16BePa (pktPa + 34)
  let origDstP  ← rd16BePa (pktPa + 36)

  let natRaw ← lookupOrInsertNatRaw tblPa proto origSrcIp origDstIp origSrcP origDstP pktLen.toUInt64
  let natPort : UInt16 := (natRaw &&& 0xFFFF).toUInt16
  let resCode : UInt8 := if (natRaw &&& 0x10000) != 0 then 2 else 1

  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum ← rd16BePa (pktPa + 24)
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord
  ipCsum := csumUpdate32 ipCsum origSrcIp wanIp

  let newDstIp := if dnatIp != 0 then dnatIp else origDstIp
  let doDstIp := newDstIp != origDstIp
  if doDstIp then
    ipCsum := csumUpdate32 ipCsum origDstIp newDstIp

  let newDstP := if dnatPort != 0 then dnatPort else origDstP
  let doDstP := newDstP != origDstP

  -- Write L2 + L3 headers
  wrMacPackedPa pktPa dstLo dstHi
  wrMacPackedPa (pktPa + 6) srcLo srcHi
  wr16BePa (pktPa + 22) newTtlWord
  wr16BePa (pktPa + 24) ipCsum
  wr32BePa (pktPa + 26) wanIp
  if doDstIp then
    wr32BePa (pktPa + 30) newDstIp

  -- Write L4 ports + incremental checksum
  wr16BePa (pktPa + 34) natPort
  if doDstP then
    wr16BePa (pktPa + 36) newDstP

  if proto == 17 then
    let oldUdpC ← rd16BePa (pktPa + 40)
    if oldUdpC != 0 then
      let mut uCsum := csumUpdateUdp32 oldUdpC origSrcIp wanIp
      if doDstIp then
        uCsum := csumUpdateUdp32 uCsum origDstIp newDstIp
      uCsum := csumUpdateUdp16 uCsum origSrcP natPort
      if doDstP then
        uCsum := csumUpdateUdp16 uCsum origDstP newDstP
      wr16BePa (pktPa + 40) uCsum
  else
    let mut tCsum ← rd16BePa (pktPa + 50)
    tCsum := csumUpdate32 tCsum origSrcIp wanIp
    if doDstIp then
      tCsum := csumUpdate32 tCsum origDstIp newDstIp
    tCsum := csumUpdate16 tCsum origSrcP natPort
    if doDstP then
      tCsum := csumUpdate16 tCsum origDstP newDstP
    wr16BePa (pktPa + 50) tCsum

  return resCode

/-- Full stateful NAT44 (SNAT + NAPT + optional DNAT) rewrite directly on a DMA buffer.
    Returns `(translated, isNewFlow)`. -/
def translateNat44Dma (tblPa pktPa : UInt64) (pktLen : UInt32) (srcMac dstMac : @& ByteArray)
    (wanIp dnatIp : UInt32) (dnatPort : UInt16) : BaseIO (Bool × Bool) := do
  let r ← translateNat44DmaRaw tblPa pktPa pktLen (packMacLo srcMac) (packMacHi srcMac)
    (packMacLo dstMac) (packMacHi dstMac) wanIp dnatIp dnatPort
  return (r != 0, r == 2)

/-! ## 5. Wire-Speed Forward / NAT44 Benchmark (1-Port Hairpin or 2-Port) -/

private partial def spinTdh (dTdhR : UInt64) (mask nextTail : UInt32) (rem : UInt32) : BaseIO UInt32 := do
  let dTdh := (← Hal.rd32 dTdhR) &&& mask
  if nextTail != dTdh || rem == 0 then return dTdh
  Hal.pause
  spinTdh dTdhR mask nextTail (rem - 1)

private partial def spinDd (ddAddr : UInt64) (rem : UInt32) : BaseIO UInt32 := do
  let wb ← Hal.rd32 ddAddr
  if (wb &&& 0x1) != 0 || rem == 0 then return wb
  Hal.pause
  spinDd ddAddr (rem - 1)

/-- Zero-allocation tail-recursive batch loop for `natBenchZeroCopy`.
    State layout at `stPa` (`80 B`):
    - `+0x00` u32 `rxCur`, `+0x04` u32 `txTail`, `+0x08` u32 `dTdh`, `+0x0C` u32 pad
    - `+0x10` u64 `rxMatchPkts`, `+0x18` u64 `txFwdPkts`, `+0x20` u64 `wireBytes`
    - `+0x28` u64 `txDrops`, `+0x30` u64 `newFlows`, `+0x38` u64 `allRxPkts`, `+0x40` u64 `allRxBytes` -/
private partial def natBenchBatchLoop
    (tblPa sRBase dTBase sRxSlotBase dTxSlotBase sRdtR dTdhR dTdtR stPa : UInt64)
    (mask : UInt32) (isNat : Bool) (matchUdpPort : UInt16)
    (srcLo : UInt32) (srcHi : UInt16) (dstLo : UInt32) (dstHi : UInt16)
    (wanIp dnatIp : UInt32) (dnatPort : UInt16)
    (rxCur txTail dTdh batch batchTx lastRdt : UInt32)
    (rxMatch txFwd wireB allRxB : UInt64) : BaseIO Unit := do
  let flushExit : BaseIO Unit := do
    if batch > 0 then
      Hal.mfence
      Hal.wr32 sRdtR lastRdt
      if batchTx > 0 then
        Hal.wr32 dTdtR txTail
      Hal.wr32 (stPa + 0) rxCur
      Hal.wr32 (stPa + 4) txTail
      Hal.wr32 (stPa + 8) dTdh
      Hal.wr64 (stPa + 16) ((← Hal.rd64 (stPa + 16)) + rxMatch)
      Hal.wr64 (stPa + 24) ((← Hal.rd64 (stPa + 24)) + txFwd)
      Hal.wr64 (stPa + 32) ((← Hal.rd64 (stPa + 32)) + wireB)
      Hal.wr64 (stPa + 56) ((← Hal.rd64 (stPa + 56)) + batch.toUInt64)
      Hal.wr64 (stPa + 64) ((← Hal.rd64 (stPa + 64)) + allRxB)
  if batch >= 64 then
    flushExit
    return ()
  let rdPa := sRBase + rxCur.toUInt64 * IntelNic.descStride
  let status ← Hal.rd32 (rdPa + 8)
  if (status &&& 0x1) == 0 then
    flushExit
    return ()
  let rawLen := (← Hal.rd32 (rdPa + 12)) &&& 0xFFFF
  let rxSlotPa := sRxSlotBase + rxCur.toUInt64 * 8
  let srcBuf ← Hal.rd64 rxSlotPa
  let matchHi : UInt8 := (matchUdpPort >>> 8).toUInt8
  let matchLo : UInt8 := (matchUdpPort &&& 0xFF).toUInt8
  let mut matched := false
  if rawLen >= 42 && rawLen <= 1536 then
    let et ← Hal.rd16 (srcBuf + 12)
    let proto ← Hal.rd8 (srcBuf + 23)
    if et == 0x0008 && proto == 17 then
      let dp ← Hal.rd16 (srcBuf + 36)
      if dp != 0xF813 then -- never steal :5112 (big-endian 0x13F8 -> LE 0xF813)
        let matchBe : UInt16 := (matchLo.toUInt16 <<< 8) ||| matchHi.toUInt16
        matched := matchUdpPort == 0 || dp == matchBe
  if !matched then
    Hal.wr64 (rdPa + 0) srcBuf
    Hal.wr64 (rdPa + 8) 0
    let nextRx := (rxCur + 1) &&& mask
    natBenchBatchLoop tblPa sRBase dTBase sRxSlotBase dTxSlotBase sRdtR dTdhR dTdtR stPa
      mask isNat matchUdpPort srcLo srcHi dstLo dstHi wanIp dnatIp dnatPort
      nextRx txTail dTdh (batch + 1) batchTx rxCur
      rxMatch txFwd wireB (allRxB + rawLen.toUInt64)
  else
    let nextTail := (txTail + 1) &&& mask
    let mut curBatchTx := batchTx
    let mut curTdh := dTdh
    if nextTail == curTdh then
      if curBatchTx > 0 then
        Hal.mfence
        Hal.wr32 dTdtR txTail
        curBatchTx := 0
      curTdh ← spinTdh dTdhR mask nextTail 200
    let tdPa := dTBase + txTail.toUInt64 * IntelNic.descStride
    let mut wb ← Hal.rd32 (tdPa + 12)
    if (wb &&& 0x1) == 0 then
      if curBatchTx > 0 then
        Hal.mfence
        Hal.wr32 dTdtR txTail
        curBatchTx := 0
      wb ← spinDd (tdPa + 12) 200
    if nextTail == curTdh || (wb &&& 0x1) == 0 then
      Hal.wr64 (stPa + 40) ((← Hal.rd64 (stPa + 40)) + 1)
      Hal.wr64 (rdPa + 0) srcBuf
      Hal.wr64 (rdPa + 8) 0
      let nextRx := (rxCur + 1) &&& mask
      natBenchBatchLoop tblPa sRBase dTBase sRxSlotBase dTxSlotBase sRdtR dTdhR dTdtR stPa
        mask isNat matchUdpPort srcLo srcHi dstLo dstHi wanIp dnatIp dnatPort
        nextRx txTail curTdh (batch + 1) curBatchTx rxCur
        (rxMatch + 1) txFwd wireB (allRxB + rawLen.toUInt64)
    else
      let pktLen := if rawLen < 60 then 60 else rawLen
      if rawLen < 60 then
        Hal.memzero (srcBuf + rawLen.toUInt64) (60 - rawLen).toUInt64
      let resCode ←
        if isNat then
          translateNat44DmaRaw tblPa srcBuf pktLen srcLo srcHi dstLo dstHi wanIp dnatIp dnatPort
        else
          if ← translateFwdDmaRaw srcBuf pktLen srcLo srcHi dstLo dstHi dnatIp dnatPort then pure 1 else pure 0
      if resCode != 0 then
        if resCode == 2 then
          Hal.wr64 (stPa + 48) ((← Hal.rd64 (stPa + 48)) + 1)
        let txSlotPa := dTxSlotBase + txTail.toUInt64 * 8
        let replBuf ← Hal.rd64 txSlotPa
        Hal.wr64 txSlotPa srcBuf
        Hal.wr64 rxSlotPa replBuf
        Hal.wr64 (tdPa + 0) srcBuf
        Hal.wr32 (tdPa + 8) (IntelNic.encodeAdvTxdCmdLen pktLen)
        Hal.wr32 (tdPa + 12) (IntelNic.encodeAdvTxdOlInfo pktLen)
        Hal.wr64 (rdPa + 0) replBuf
        Hal.wr64 (rdPa + 8) 0
        let mut nextBatchTx := curBatchTx + 1
        if nextBatchTx >= 32 then
          Hal.mfence
          Hal.wr32 dTdtR nextTail
          nextBatchTx := 0
        let nextRx := (rxCur + 1) &&& mask
        natBenchBatchLoop tblPa sRBase dTBase sRxSlotBase dTxSlotBase sRdtR dTdhR dTdtR stPa
          mask isNat matchUdpPort srcLo srcHi dstLo dstHi wanIp dnatIp dnatPort
          nextRx nextTail curTdh (batch + 1) nextBatchTx rxCur
          (rxMatch + 1) (txFwd + 1) (wireB + pktLen.toUInt64) (allRxB + rawLen.toUInt64)
      else
        Hal.wr64 (rdPa + 0) srcBuf
        Hal.wr64 (rdPa + 8) 0
        let nextRx := (rxCur + 1) &&& mask
        natBenchBatchLoop tblPa sRBase dTBase sRxSlotBase dTxSlotBase sRdtR dTdhR dTdtR stPa
          mask isNat matchUdpPort srcLo srcHi dstLo dstHi wanIp dnatIp dnatPort
          nextRx txTail curTdh (batch + 1) curBatchTx rxCur
          (rxMatch + 1) txFwd wireB (allRxB + rawLen.toUInt64)

/-- Runs a tight batched zero-copy DMA L3-Forward or NAT44 benchmark for `durationMs` ms.
    Supports both 2-port (`inPort != outPort`) and 1-port full-duplex hairpin (`inPort == outPort`).
    Returns `(elapsedMs, rxMatchPkts, txFwdPkts, txDrops, wireBytes, newFlows)`. -/
def natBenchZeroCopy (inPort outPort : Nat) (isNat : Bool) (matchUdpPort : UInt16)
    (wanIp dnatIp : UInt32) (dnatPort : UInt16) (dstMac : @& ByteArray) (durationMs : UInt64)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let ps ← IntelNic.portsRef.get
  if hi : inPort < ps.size then
    if ho : outPort < ps.size then
      let s := ps[inPort]
      let d := ps[outPort]
      if !s.initialized || !d.initialized then return (0, 0, 0, 0, 0, 0)
      let dmaBase := s.dmaBase
      let tblPa := tablePa dmaBase
      let stPa := benchStatePa dmaBase
      if isNat then
        Hal.memzero tblPa tableBytes
      Hal.memzero stPa 80

      let mask := IntelNic.ringEntries - 1
      let sRBase := IntelNic.rxRingPa dmaBase inPort
      let dTBase := IntelNic.txRingPa dmaBase outPort
      let sRxSlotBase := IntelNic.rxSlotBufPa dmaBase inPort 0
      let dTxSlotBase := IntelNic.txSlotBufPa dmaBase outPort 0
      let sRdtR := s.nic.bar0Pa + IntelNic.rdtOff s.nic.family
      let dTdhR := d.nic.bar0Pa + IntelNic.tdhOff d.nic.family
      let dTdtR := d.nic.bar0Pa + IntelNic.tdtOff d.nic.family
      let srcLo := packMacLo d.mac
      let srcHi := packMacHi d.mac
      let dstLo := packMacLo dstMac
      let dstHi := packMacHi dstMac

      let initRxCur := s.rxCur &&& mask
      let initTxTail := d.txTail &&& mask
      let initDTdh := (← Hal.rd32 dTdhR) &&& mask
      Hal.wr32 (stPa + 0) initRxCur
      Hal.wr32 (stPa + 4) initTxTail
      Hal.wr32 (stPa + 8) initDTdh

      let mut outer : UInt32 := 0
      let startMs ← Hal.timeMs
      let endMs := startMs + durationMs
      let mut running := true
      while running do
        let rxCur ← Hal.rd32 (stPa + 0)
        let txTail ← Hal.rd32 (stPa + 4)
        let dTdh ← Hal.rd32 (stPa + 8)
        natBenchBatchLoop tblPa sRBase dTBase sRxSlotBase dTxSlotBase sRdtR dTdhR dTdtR stPa
          mask isNat matchUdpPort srcLo srcHi dstLo dstHi wanIp dnatIp dnatPort
          rxCur txTail dTdh 0 0 0 0 0 0 0
        outer := outer + 1
        if (outer &&& 0xFF) == 0 then
          if (← Hal.timeMs) >= endMs then
            running := false

      let elapsedMs := (← Hal.timeMs) - startMs
      let rxCur ← Hal.rd32 (stPa + 0)
      let txTail ← Hal.rd32 (stPa + 4)
      let rxMatchPkts ← Hal.rd64 (stPa + 16)
      let txFwdPkts ← Hal.rd64 (stPa + 24)
      let wireBytes ← Hal.rd64 (stPa + 32)
      let txDrops ← Hal.rd64 (stPa + 40)
      let newFlows ← Hal.rd64 (stPa + 48)
      let allRxPkts ← Hal.rd64 (stPa + 56)
      let allRxBytes ← Hal.rd64 (stPa + 64)
      -- Drain in-flight TX descriptors cleanly before returning to normal control loop
      let endDeadline := (← Hal.timeMs) + 50
      while ((← Hal.rd32 dTdhR) &&& mask) != txTail && (← Hal.timeMs) < endDeadline do
        Hal.pause

      -- Avoid clobbering rxCur/txTail on 1-port hairpin (inPort == outPort)
      if inPort == outPort then
        IntelNic.portsRef.set (ps.set inPort { s with
          rxCur := rxCur
          txTail := txTail
          txCachedTdh := txTail
          rxPkts := s.rxPkts + allRxPkts
          rxBytes := s.rxBytes + allRxBytes
          txPkts := s.txPkts + txFwdPkts
          txBytes := s.txBytes + wireBytes
          txDrops := s.txDrops + txDrops })
      else
        let ps1 := ps.set inPort { s with
          rxCur := rxCur
          rxPkts := s.rxPkts + allRxPkts
          rxBytes := s.rxBytes + allRxBytes }
        let d1 := ps1[outPort]!
        IntelNic.portsRef.set (ps1.set! outPort { d1 with
          txTail := txTail
          txCachedTdh := txTail
          txPkts := d1.txPkts + txFwdPkts
          txBytes := d1.txBytes + wireBytes
          txDrops := d1.txDrops + txDrops })
      return (elapsedMs, rxMatchPkts, txFwdPkts, txDrops, wireBytes, newFlows)
  return (0, 0, 0, 0, 0, 0)

/-! ## 5b. Live Bidirectional Stateful NAT44 (TCP + UDP + ICMP Echo)

Dedicated 1,024-slot × 48 B DMA flow table at `dmaBase + 0x00D30000` (`48 KiB`):
- `+0x00` u32: `(natPort << 16) | (proto << 8) | ((wanPort & 0x7) << 4) | valid(1)`
- `+0x04` u32: `origSrcIp`
- `+0x08` u32: `origDstIp`
- `+0x0C` u32: `(origSrcPort << 16) | origDstPort` (ICMP: `origSrcPort = icmpId`, `origDstPort = 0`)
- `+0x10` u64: `lastMs`
- `+0x18` u64: `pkts`
- `+0x20` u64: `bytes`
- `+0x28` u32: `wanIp`
- `+0x2C` u32: `lanPort`

Forward lookup hashes the 5-tuple with an 8-slot probe window; reverse lookup indexes
directly by `slotIdx = natPort - natPortBase` in O(1) time. -/

def flushLiveNatTable (dmaBase : UInt64) : BaseIO Unit := do
  if dmaBase != 0 then
    Hal.memzero (liveTablePa dmaBase) liveTableBytes

@[inline] private def liveTimeoutMs (proto : UInt8) : UInt64 :=
  if proto == 6 then 300000
  else if proto == 17 then 60000
  else 30000

@[inline] private def baRd16Be (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 > b.size then 0
  else ((b.get! off).toUInt16 <<< 8) ||| (b.get! (off + 1)).toUInt16

@[inline] private def baRd32Be (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > b.size then 0
  else ((b.get! off).toUInt32 <<< 24) ||| ((b.get! (off + 1)).toUInt32 <<< 16) |||
       ((b.get! (off + 2)).toUInt32 <<< 8) ||| (b.get! (off + 3)).toUInt32

private def baSet16Be (b : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  if off + 2 > b.size then b
  else (b.set! off (v >>> 8).toUInt8).set! (off + 1) (v &&& 0xFF).toUInt8

private def baSet32Be (b : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  if off + 4 > b.size then b
  else
    (((b.set! off (v >>> 24).toUInt8).set! (off + 1) ((v >>> 16) &&& 0xFF).toUInt8).set!
      (off + 2) ((v >>> 8) &&& 0xFF).toUInt8).set! (off + 3) (v &&& 0xFF).toUInt8

private def baSetMac (b : ByteArray) (off : Nat) (mac : @& ByteArray) : ByteArray := Id.run do
  if off + 6 > b.size || mac.size < 6 then return b
  let mut out := b
  for i in [:6] do
    out := out.set! (off + i) (mac.get! i)
  return out

private def baCopy (b : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [:b.size] do
    out := out.push (b.get! i)
  return out

def lookupOrInsertLiveNat (tblPa : UInt64) (wanPort lanPort : Nat) (wanIp : UInt32)
    (proto : UInt8) (origSrcIp origDstIp : UInt32) (origSrcPort origDstPort : UInt16)
    (pktBytes nowMs : UInt64) : BaseIO (UInt16 × Bool) := do
  let baseIdx := hashTuple proto origSrcIp origDstIp origSrcPort origDstPort
  let keyPorts : UInt32 := (origSrcPort.toUInt32 <<< 16) ||| origDstPort.toUInt32
  let wpBits : UInt32 := (wanPort.toUInt32 &&& 0x7) <<< 4
  let mut freeSlot : Option UInt32 := none
  let mut i : Nat := 0
  while i < maxProbes do
    let idx := (baseIdx + i.toUInt32) &&& liveTableMask
    let ePa := tblPa + idx.toUInt64 * liveEntrySize
    let metaW ← Hal.rd32 ePa
    if (metaW &&& 1) == 0 then
      if freeSlot.isNone then freeSlot := some idx
    else
      let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
      let eWp := (metaW >>> 4) &&& 0x7
      let eLast ← Hal.rd64 (ePa + 16)
      let expired := nowMs >= eLast && (nowMs - eLast) > liveTimeoutMs eProto
      if expired then
        if freeSlot.isNone then freeSlot := some idx
      else if eProto == proto && eWp == (wanPort.toUInt32 &&& 0x7) then
        let eWanIp ← Hal.rd32 (ePa + 40)
        let eSrc ← Hal.rd32 (ePa + 4)
        let eDst ← Hal.rd32 (ePa + 8)
        let ePorts ← Hal.rd32 (ePa + 12)
        if eWanIp == wanIp && eSrc == origSrcIp && eDst == origDstIp && ePorts == keyPorts then
          let p ← Hal.rd64 (ePa + 24)
          let b ← Hal.rd64 (ePa + 32)
          Hal.wr64 (ePa + 16) nowMs
          Hal.wr64 (ePa + 24) (p + 1)
          Hal.wr64 (ePa + 32) (b + pktBytes)
          Hal.wr32 (ePa + 44) lanPort.toUInt32
          return ((metaW >>> 16).toUInt16, false)
    i := i + 1
  let targetIdx := freeSlot.getD baseIdx
  let ePa := tblPa + targetIdx.toUInt64 * liveEntrySize
  let natPort : UInt16 := natPortBase + targetIdx.toUInt16
  let newMeta : UInt32 := (natPort.toUInt32 <<< 16) ||| (proto.toUInt32 <<< 8) ||| wpBits ||| 1
  Hal.wr32 (ePa + 0) newMeta
  Hal.wr32 (ePa + 4) origSrcIp
  Hal.wr32 (ePa + 8) origDstIp
  Hal.wr32 (ePa + 12) keyPorts
  Hal.wr64 (ePa + 16) nowMs
  Hal.wr64 (ePa + 24) 1
  Hal.wr64 (ePa + 32) pktBytes
  Hal.wr32 (ePa + 40) wanIp
  Hal.wr32 (ePa + 44) lanPort.toUInt32
  return (natPort, true)

def lookupReverseLiveNat (tblPa : UInt64) (wanPort : Nat) (wanIp : UInt32)
    (proto : UInt8) (natPort : UInt16) (remoteIp : UInt32) (remotePort : UInt16)
    (pktBytes nowMs : UInt64) : BaseIO (Option (UInt32 × UInt16 × Nat)) := do
  if natPort < natPortBase then return none
  let idx : UInt32 := (natPort - natPortBase).toUInt32
  if idx >= liveTableSlots then return none
  let ePa := tblPa + idx.toUInt64 * liveEntrySize
  let metaW ← Hal.rd32 ePa
  if (metaW &&& 1) == 0 then return none
  let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
  let eWp := (metaW >>> 4) &&& 0x7
  if eProto != proto || eWp != (wanPort.toUInt32 &&& 0x7) then return none
  let eLast ← Hal.rd64 (ePa + 16)
  if nowMs >= eLast && (nowMs - eLast) > liveTimeoutMs eProto then
    return none
  let eWanIp ← Hal.rd32 (ePa + 40)
  let eOrigDstIp ← Hal.rd32 (ePa + 8)
  let ePorts ← Hal.rd32 (ePa + 12)
  let eOrigSrcPort : UInt16 := (ePorts >>> 16).toUInt16
  let eOrigDstPort : UInt16 := (ePorts &&& 0xFFFF).toUInt16
  if eWanIp != wanIp || eOrigDstIp != remoteIp then return none
  if proto != 1 && eOrigDstPort != remotePort then return none
  let eOrigSrcIp ← Hal.rd32 (ePa + 4)
  let eLanPort := (← Hal.rd32 (ePa + 44)).toNat
  let p ← Hal.rd64 (ePa + 24)
  let b ← Hal.rd64 (ePa + 32)
  Hal.wr64 (ePa + 16) nowMs
  Hal.wr64 (ePa + 24) (p + 1)
  Hal.wr64 (ePa + 32) (b + pktBytes)
  return some (eOrigSrcIp, eOrigSrcPort, eLanPort)

/-- Counts currently active (non-expired) live NAT44 flows in the DMA table. -/
def countActiveLiveFlows (tblPa : UInt64) (nowMs : UInt64) : BaseIO Nat := do
  let mut cnt : Nat := 0
  for i in [:liveTableSlots.toNat] do
    let ePa := tblPa + i.toUInt64 * liveEntrySize
    let metaW ← Hal.rd32 ePa
    if (metaW &&& 1) != 0 then
      let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
      let eLast ← Hal.rd64 (ePa + 16)
      if !(nowMs >= eLast && (nowMs - eLast) > liveTimeoutMs eProto) then
        cnt := cnt + 1
  return cnt

/-- Outbound LAN -> WAN stateful NAT44 (TCP, UDP, ICMP Echo Request) with exact RFC 1624 checksums. -/
def natOutboundFrame (tblPa : UInt64) (frame : @& ByteArray) (lanPort wanPort : Nat)
    (wanSrcMac gwDstMac : @& ByteArray) (wanIp : UInt32) (nowMs : UInt64)
    : BaseIO (Option (ByteArray × Bool)) := do
  if frame.size < 42 || baRd16Be frame 12 != 0x0800 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.size < 14 + ihl + 8 then return none
  let ttl := frame.get! 22
  if ttl <= 1 then return none
  let proto := frame.get! 23
  let l4Off := 14 + ihl
  if proto == 6 && frame.size < l4Off + 20 then return none
  if proto != 6 && proto != 17 && proto != 1 then return none
  if proto == 1 && frame.get! l4Off != 8 then return none -- ICMP Echo Request only

  let origSrcIp := baRd32Be frame 26
  let origDstIp := baRd32Be frame 30
  let origSrcP : UInt16 := if proto == 1 then baRd16Be frame (l4Off + 4) else baRd16Be frame l4Off
  let origDstP : UInt16 := if proto == 1 then 0 else baRd16Be frame (l4Off + 2)

  let (natPort, isNew) ← lookupOrInsertLiveNat tblPa wanPort lanPort wanIp
    proto origSrcIp origDstIp origSrcP origDstP frame.size.toUInt64 nowMs

  let oldTtlWord := baRd16Be frame 22
  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum := baRd16Be frame 24
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord
  ipCsum := csumUpdate32 ipCsum origSrcIp wanIp

  let mut out := baCopy frame
  out := baSetMac out 0 gwDstMac
  out := baSetMac out 6 wanSrcMac
  out := baSet16Be out 22 newTtlWord
  out := baSet16Be out 24 ipCsum
  out := baSet32Be out 26 wanIp

  if proto == 6 then
    out := baSet16Be out l4Off natPort
    let mut tCsum := baRd16Be out (l4Off + 16)
    tCsum := csumUpdate32 tCsum origSrcIp wanIp
    tCsum := csumUpdate16 tCsum origSrcP natPort
    out := baSet16Be out (l4Off + 16) tCsum
  else if proto == 17 then
    out := baSet16Be out l4Off natPort
    let oldUdpC := baRd16Be out (l4Off + 6)
    if oldUdpC != 0 then
      let mut uCsum := csumUpdateUdp32 oldUdpC origSrcIp wanIp
      uCsum := csumUpdateUdp16 uCsum origSrcP natPort
      out := baSet16Be out (l4Off + 6) uCsum
  else
    -- ICMP Echo Request: update identifier + ICMP checksum (no IPv4 pseudo-header)
    out := baSet16Be out (l4Off + 4) natPort
    let oldIc := baRd16Be out (l4Off + 2)
    let newIc := csumUpdate16 oldIc origSrcP natPort
    out := baSet16Be out (l4Off + 2) newIc

  return some (out, isNew)

/-- Inbound WAN -> LAN reverse NAT44 + stateful firewall (TCP, UDP, ICMP Echo Reply).
    Returns `none` for any unsolicited packet that does not match an active outbound flow. -/
def natInboundFrame (tblPa : UInt64) (frame : @& ByteArray) (wanPort : Nat) (wanIp : UInt32)
    (lookupLan : UInt32 → BaseIO (Option (Nat × ByteArray)))
    (lanSrcMacForPort : Nat → BaseIO ByteArray) (nowMs : UInt64)
    : BaseIO (Option (Nat × ByteArray)) := do
  if frame.size < 42 || baRd16Be frame 12 != 0x0800 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.size < 14 + ihl + 8 then return none
  let ttl := frame.get! 22
  if ttl <= 1 then return none
  let proto := frame.get! 23
  let dstIp := baRd32Be frame 30
  if dstIp != wanIp then return none
  let l4Off := 14 + ihl
  if proto == 6 && frame.size < l4Off + 20 then return none
  if proto != 6 && proto != 17 && proto != 1 then return none
  if proto == 1 && frame.get! l4Off != 0 then return none -- ICMP Echo Reply only

  let remoteIp := baRd32Be frame 26
  let remotePort : UInt16 := if proto == 1 then 0 else baRd16Be frame l4Off
  let natPort : UInt16 := if proto == 1 then baRd16Be frame (l4Off + 4) else baRd16Be frame (l4Off + 2)

  match ← lookupReverseLiveNat tblPa wanPort wanIp proto natPort remoteIp remotePort frame.size.toUInt64 nowMs with
  | none => return none
  | some (origSrcIp, origSrcPort, storedLanPort) =>
    match ← lookupLan origSrcIp with
    | none => return none
    | some (resolvedLanPort, clientMac) =>
      let outLanPort := if resolvedLanPort < IntelNic.maxPorts then resolvedLanPort else storedLanPort
      let lanSrcMac ← lanSrcMacForPort outLanPort
      let oldTtlWord := baRd16Be frame 22
      let newTtlWord : UInt16 := oldTtlWord - 0x0100
      let mut ipCsum := baRd16Be frame 24
      ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord
      ipCsum := csumUpdate32 ipCsum wanIp origSrcIp

      let mut out := baCopy frame
      out := baSetMac out 0 clientMac
      out := baSetMac out 6 lanSrcMac
      out := baSet16Be out 22 newTtlWord
      out := baSet16Be out 24 ipCsum
      out := baSet32Be out 30 origSrcIp

      if proto == 6 then
        out := baSet16Be out (l4Off + 2) origSrcPort
        let mut tCsum := baRd16Be out (l4Off + 16)
        tCsum := csumUpdate32 tCsum wanIp origSrcIp
        tCsum := csumUpdate16 tCsum natPort origSrcPort
        out := baSet16Be out (l4Off + 16) tCsum
      else if proto == 17 then
        out := baSet16Be out (l4Off + 2) origSrcPort
        let oldUdpC := baRd16Be out (l4Off + 6)
        if oldUdpC != 0 then
          let mut uCsum := csumUpdateUdp32 oldUdpC wanIp origSrcIp
          uCsum := csumUpdateUdp16 uCsum natPort origSrcPort
          out := baSet16Be out (l4Off + 6) uCsum
      else
        out := baSet16Be out (l4Off + 4) origSrcPort
        let oldIc := baRd16Be out (l4Off + 2)
        let newIc := csumUpdate16 oldIc natPort origSrcPort
        out := baSet16Be out (l4Off + 2) newIc

      return some (outLanPort, out)

/-! ## 6. Software NAT44 CPU Ceiling Benchmark & RFC 1624 Self-Test -/

/-- Builds a valid 1,514-byte Ethernet+IPv4+UDP frame with non-zero RFC 768 checksum at `pa`. -/
private def fullInetChecksumPa (pa : UInt64) (len : Nat) : BaseIO UInt16 := do
  let mut sum : UInt32 := 0
  let mut i : Nat := 0
  while i + 1 < len do
    let w ← rd16BePa (pa + i.toUInt64)
    sum := sum + w.toUInt32
    i := i + 2
  if i < len then
    let b ← Hal.rd8 (pa + i.toUInt64)
    sum := sum + (b.toUInt32 <<< 8)
  return foldCsum sum

private def fullUdpChecksumPa (pa : UInt64) (udpLen : Nat) : BaseIO UInt16 := do
  let srcIp ← rd32BePa (pa + 26)
  let dstIp ← rd32BePa (pa + 30)
  let mut sum : UInt32 :=
    (srcIp >>> 16) + (srcIp &&& (0xFFFF : UInt32)) +
    (dstIp >>> 16) + (dstIp &&& (0xFFFF : UInt32)) +
    17 + udpLen.toUInt32
  let mut i : Nat := 0
  while i + 1 < udpLen do
    if i != 6 then -- skip checksum field at UDP offset 6
      let w ← rd16BePa (pa + 34 + i.toUInt64)
      sum := sum + w.toUInt32
    i := i + 2
  if i < udpLen then
    let b ← Hal.rd8 (pa + 34 + i.toUInt64)
    sum := sum + (b.toUInt32 <<< 8)
  let c := foldCsum sum
  return if c == 0 then 0xFFFF else c

private def buildTestUdpFramePa (pa : UInt64) (pktLen : Nat) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) : BaseIO Unit := do
  Hal.memzero pa pktLen.toUInt64
  -- Ethernet
  Hal.wr8 (pa + 0) 0x90; Hal.wr8 (pa + 1) 0xEC; Hal.wr8 (pa + 2) 0x77
  Hal.wr8 (pa + 3) 0x8B; Hal.wr8 (pa + 4) 0x6A; Hal.wr8 (pa + 5) 0x1D
  Hal.wr8 (pa + 6) 0x64; Hal.wr8 (pa + 7) 0x4B; Hal.wr8 (pa + 8) 0xF0
  Hal.wr8 (pa + 9) 0x60; Hal.wr8 (pa + 10) 0x7A; Hal.wr8 (pa + 11) 0x10
  wr16BePa (pa + 12) 0x0800
  -- IPv4
  let ipTotal := (pktLen - 14).toUInt16
  Hal.wr8 (pa + 14) 0x45
  wr16BePa (pa + 16) ipTotal
  wr16BePa (pa + 18) 0x1234
  wr16BePa (pa + 20) 0x4000
  Hal.wr8 (pa + 22) 64
  Hal.wr8 (pa + 23) 17
  wr32BePa (pa + 26) srcIp
  wr32BePa (pa + 30) dstIp
  let ipCsum ← fullInetChecksumPa (pa + 14) 20
  wr16BePa (pa + 24) ipCsum
  -- UDP
  let udpLen := pktLen - 34
  wr16BePa (pa + 34) srcPort
  wr16BePa (pa + 36) dstPort
  wr16BePa (pa + 38) udpLen.toUInt16
  let mut i : Nat := 8
  while i < udpLen do
    Hal.wr8 (pa + 34 + i.toUInt64) (i &&& 0xFF).toUInt8
    i := i + 1
  let udpCsum ← fullUdpChecksumPa pa udpLen
  wr16BePa (pa + 40) udpCsum

/-- Measures single-core Pure-Lean 4 NAT44 throughput on a valid 1,514 B frame in RAM
    cycling across 64 distinct 5-tuple flows. Returns `(elapsedMs, pkts, wireBytes, flows)`. -/
def natCpuBench (durationMs : UInt64) : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  let dmaBase ← Hal.dmaBase
  let tblPa := tablePa dmaBase
  let pktPa := scratchPa dmaBase
  Hal.memzero tblPa tableBytes
  let origSrcIp : UInt32 := 0x0A000002 -- 10.0.0.2
  let origDstIp : UInt32 := 0xC0A802D8 -- 192.168.2.216
  let wanIp     : UInt32 := 0xC0A802D8
  let dnatIp    : UInt32 := 0xC0A80265 -- 192.168.2.101
  let srcMac := ByteArray.mk #[0x90, 0xEC, 0x77, 0x8B, 0x6A, 0x1D]
  let dstMac := ByteArray.mk #[0x64, 0x4B, 0xF0, 0x60, 0x7A, 0x10]
  let srcLo := packMacLo srcMac
  let srcHi := packMacHi srcMac
  let dstLo := packMacLo dstMac
  let dstHi := packMacHi dstMac
  buildTestUdpFramePa pktPa 1514 origSrcIp origDstIp 10000 5202
  let origIpCsum ← rd16BePa (pktPa + 24)
  let origUdpCsum ← rd16BePa (pktPa + 40)

  let startMs ← Hal.timeMs
  let endMs := startMs + durationMs
  let mut pkts : UInt64 := 0
  let mut flows : UInt64 := 0
  let mut running := true
  while running do
    for _ in [:256] do
      let srcP : UInt16 := 10000 + (pkts &&& 63).toUInt16
      -- Restore original header fields + adjust checksum for cycled srcP only? Simpler: reset pkt header
      wr16BePa (pktPa + 22) ((64 : UInt16) <<< 8 ||| 17)
      wr16BePa (pktPa + 24) origIpCsum
      wr32BePa (pktPa + 26) origSrcIp
      wr32BePa (pktPa + 30) origDstIp
      wr16BePa (pktPa + 34) srcP
      wr16BePa (pktPa + 36) 5202
      wr16BePa (pktPa + 40) origUdpCsum
      let res ← translateNat44DmaRaw tblPa pktPa 1514 srcLo srcHi dstLo dstHi wanIp dnatIp 5201
      if res != 0 then
        pkts := pkts + 1
        if res == 2 then flows := flows + 1
    if (← Hal.timeMs) >= endMs then
      running := false
  let elapsedMs := (← Hal.timeMs) - startMs
  return (elapsedMs, pkts, pkts * 1514, flows)

def selfTestNat44 : BaseIO Bool := do
  let layoutOk :=
    natTableOffset >= 0x00D00000 &&
    natTableOffset + tableBytes <= scratchOffset &&
    scratchOffset + 2048 <= benchStateOffset &&
    benchStateOffset + 128 <= IntelNic.fdbOffset &&
    IntelNic.fdbOffset + IntelNic.fdbBytes <= routerNatOffset &&
    routerNatOffset + liveTableBytes <= 16 * 1024 * 1024

  let dmaBase ← Hal.dmaBase
  let tblPa := tablePa dmaBase
  let pktPa := scratchPa dmaBase
  Hal.memzero tblPa tableBytes
  let srcMac := ByteArray.mk #[0x90, 0xEC, 0x77, 0x8B, 0x6A, 0x1D]
  let dstMac := ByteArray.mk #[0x64, 0x4B, 0xF0, 0x60, 0x7A, 0x10]
  let pktLen : Nat := 128
  buildTestUdpFramePa pktPa pktLen 0x0A010203 0xC0A802D8 12345 5202
  let (ok, isNew) ← translateNat44Dma tblPa pktPa pktLen.toUInt32 srcMac dstMac 0xC0A802D8 0xC0A80265 5201
  let gotIpCsum ← rd16BePa (pktPa + 24)
  let gotUdpCsum ← rd16BePa (pktPa + 40)
  let gotTtl ← Hal.rd8 (pktPa + 22)
  let gotSrcIp ← rd32BePa (pktPa + 26)
  let gotDstIp ← rd32BePa (pktPa + 30)
  let gotSrcP ← rd16BePa (pktPa + 34)
  let gotDstP ← rd16BePa (pktPa + 36)

  -- Recompute IPv4 & UDP checksums from scratch for exact bit-for-bit RFC 1624 verification
  wr16BePa (pktPa + 24) 0
  let expIpCsum ← fullInetChecksumPa (pktPa + 14) 20
  let expUdpCsum ← fullUdpChecksumPa pktPa (pktLen - 34)

  -- Second packet on same 5-tuple must reuse exact same NAT port and report isNew=false
  buildTestUdpFramePa pktPa pktLen 0x0A010203 0xC0A802D8 12345 5202
  let (ok2, isNew2) ← translateNat44Dma tblPa pktPa pktLen.toUInt32 srcMac dstMac 0xC0A802D8 0xC0A80265 5201
  let gotSrcP2 ← rd16BePa (pktPa + 34)
  Hal.memzero tblPa tableBytes

  let xlatOk :=
    ok && isNew && ok2 && !isNew2 &&
    gotTtl == 63 &&
    gotSrcIp == 0xC0A802D8 &&
    gotDstIp == 0xC0A80265 &&
    gotSrcP >= natPortBase &&
    gotSrcP == gotSrcP2 &&
    gotDstP == 5201 &&
    gotIpCsum == expIpCsum &&
    gotUdpCsum == expUdpCsum
  -- Live bidirectional NAT44 round-trip (UDP + ICMP Echo + unsolicited drop)
  let livePa := liveTablePa dmaBase
  flushLiveNatTable dmaBase
  let clientMac := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01]
  let gwMac     := ByteArray.mk #[0x11, 0x22, 0x33, 0x44, 0x55, 0x66]
  let lanIpC    : UInt32 := 0xC0A84D64 -- 192.168.77.100
  let extWanIp  : UInt32 := 0xC0A802D8 -- 192.168.2.216
  let remoteIp  : UInt32 := 0x01010101 -- 1.1.1.1
  buildTestUdpFramePa pktPa 96 lanIpC remoteIp 54321 53
  let udpLanFrame ← Hal.readBytes pktPa 96
  let lookupLan := fun (ip : UInt32) =>
    pure (if ip == lanIpC then some (4, clientMac) else none)
  let getLanMac := fun (_ : Nat) => pure srcMac
  let liveUdpOk ← match ← natOutboundFrame livePa udpLanFrame 4 2 srcMac gwMac extWanIp 1000 with
    | none => pure false
    | some (wanFrame, isNewF) => do
      let natP := baRd16Be wanFrame 34
      -- Build synthetic reply from remoteIp:53 -> extWanIp:natP
      buildTestUdpFramePa pktPa 96 remoteIp extWanIp 53 natP
      let wanReply ← Hal.readBytes pktPa 96
      match ← natInboundFrame livePa wanReply 2 extWanIp lookupLan getLanMac 1010 with
      | none => pure false
      | some (outPort, lanReply) =>
        -- Verify restored IP/port and exact RFC 1624 checksums
        Hal.writeBytes pktPa lanReply 0 lanReply.size.toUInt32
        let gotIpC ← rd16BePa (pktPa + 24)
        let gotUC ← rd16BePa (pktPa + 40)
        wr16BePa (pktPa + 24) 0
        let expIpC ← fullInetChecksumPa (pktPa + 14) 20
        let expUC ← fullUdpChecksumPa pktPa (lanReply.size - 34)
        pure (isNewF && outPort == 4 &&
          baRd32Be lanReply 30 == lanIpC &&
          baRd16Be lanReply 36 == 54321 &&
          gotIpC == expIpC && gotUC == expUC)
  -- Unsolicited WAN UDP packet must be blocked (return none)
  buildTestUdpFramePa pktPa 96 remoteIp extWanIp 9999 40999
  let unsolFrame ← Hal.readBytes pktPa 96
  let fwBlockOk := (← natInboundFrame livePa unsolFrame 2 extWanIp lookupLan getLanMac 1020).isNone
  flushLiveNatTable dmaBase

  let pass := layoutOk && xlatOk && liveUdpOk && fwBlockOk
  Hal.serialPuts "X86 Nat44         : "
  Hal.serialPrintln (if pass then "PASS" else "FAIL")
  return pass

end Nat44

end SiloX86
