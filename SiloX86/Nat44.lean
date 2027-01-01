import Init.Data.MutByteSlice
import SiloX86.Hal
import SiloX86.IntelNic

/-! # SiloX86.Nat44 — Pure-Lean 4 Zero-Allocation NAT44 & Wire-Speed Forwarding Engine

Pre-allocates its flow table and CPU benchmark scratch buffer inside the UEFI DMA arena
strictly above `BlockDev` (`[dmaBase + 0x00C00000, dmaBase + 0x00D00000)`) and below 16 MiB:
- `+0x00D00000`: 1,024-slot open-addressed NAT44 flow table (`32 B` per entry = `32 KiB`)
- `+0x00D10000`: 2 KiB scratch Ethernet+IPv4+UDP frame for `BENCH NATCPU` & self-test

Uses RFC 1624 incremental one's-complement checksum updates (bitmasks only, no runtime
modulo helpers) for both IPv4 headers and L4 UDP/TCP headers, `Init.Data.MutByteSlice` for
in-place packet header rewrites, and `@* DmaBuf` linear ownership for compile-time-checked
zero-copy RX↔TX DMA buffer swapping. -/

namespace SiloX86

namespace Nat44

def natTableOffset  : UInt64 := 0x01300000
def scratchOffset   : UInt64 := 0x01310000
def routerNatOffset : UInt64 := 0x01330000
def synTrackOffset  : UInt64 := 0x013B0000
def dstSteerOffset  : UInt64 := 0x013B2000
def liveEntrySize   : UInt64 := 64
def liveTableSlots  : UInt32 := 8192
def liveTableMask   : UInt32 := 8191
def liveTableBytes  : UInt64 := 8192 * 64 -- 512 KiB
def steerSlots      : UInt32 := 256
def steerMask       : UInt32 := 255
def steerEntrySize  : UInt64 := 32
def steerTableBytes : UInt64 := 256 * 32 -- 8 KiB
def tableSlots      : UInt32 := 1024
def tableMask       : UInt32 := 1023
def entrySize       : UInt64 := 32
def tableBytes      : UInt64 := 1024 * 32 -- 32 KiB
def maxProbes       : Nat    := 8
def maxLiveProbes   : Nat    := 16
def natPortBase     : UInt16 := 40000

def flagSeenSyn    : UInt64 := 1
def flagSeenEstab  : UInt64 := 2
def flagSeenFinRst : UInt64 := 4
def flagSteered    : UInt64 := 8

@[inline] def tablePa (dmaBase : UInt64) : UInt64 := dmaBase + natTableOffset
@[inline] def scratchPa (dmaBase : UInt64) : UInt64 := dmaBase + scratchOffset
@[inline] def liveTablePa (dmaBase : UInt64) : UInt64 := dmaBase + routerNatOffset
@[inline] def synTrackPa (dmaBase : UInt64) : UInt64 := dmaBase + synTrackOffset
@[inline] def dstSteerPa (dmaBase : UInt64) : UInt64 := dmaBase + dstSteerOffset

/-! ## 1. Packed MAC & Linear DMA Slot Helpers -/

@[inline] def packMacLo (mac : @& ByteArray) : UInt32 :=
  if mac.size >= 6 then
    (mac.get! 0).toUInt32 ||| ((mac.get! 1).toUInt32 <<< 8) |||
    ((mac.get! 2).toUInt32 <<< 16) ||| ((mac.get! 3).toUInt32 <<< 24)
  else 0

@[inline] def packMacHi (mac : @& ByteArray) : UInt16 :=
  if mac.size >= 6 then
    (mac.get! 4).toUInt16 ||| ((mac.get! 5).toUInt16 <<< 8)
  else 0

@[inline] def wrMacSlice (pkt : @& MutByteSlice) (off : UInt32) (lo : UInt32) (hi : UInt16) : BaseIO Unit := do
  pkt.setU32LE off lo
  pkt.setU16LE (off + 4) hi

@[inline] def takeRxSlot (rxSlotPa : UInt64) : BaseIO (@* DmaBuf) := do
  let pa ← Hal.rd64 rxSlotPa
  DmaBuf.fromPa pa

@[inline] def refillRxSlot (rxSlotPa rdPa : UInt64) (buf : @* DmaBuf) : BaseIO Unit := do
  let pa := DmaBuf.intoPa buf
  Hal.wr64 rxSlotPa pa
  Hal.wr64 (rdPa + 0) pa
  Hal.wr64 (rdPa + 8) 0

@[inline] def swapTxSlot (txSlotPa tdPa : UInt64) (pktLen : UInt32)
    (pkt : @* DmaBuf) : BaseIO (@* DmaBuf) := do
  let replPa ← Hal.rd64 txSlotPa
  let pktPa := DmaBuf.intoPa pkt
  Hal.wr64 txSlotPa pktPa
  Hal.wr64 (tdPa + 0) pktPa
  Hal.wr32 (tdPa + 8) (IntelNic.encodeAdvTxdCmdLen pktLen)
  Hal.wr32 (tdPa + 12) (IntelNic.encodeAdvTxdOlInfo pktLen)
  DmaBuf.fromPa replPa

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

@[inline] private def hashLiveTuple (proto : UInt8) (srcIp dstIp : UInt32) (srcPort dstPort : UInt16) : UInt32 :=
  let h0 := srcIp ^^^ (dstIp * 0x9E3779B1)
  let h1 := ((srcPort.toUInt32 <<< 16) ||| dstPort.toUInt32) * 0x85EBCA6B
  let h2 := h0 ^^^ h1 ^^^ proto.toUInt32
  (h2 ^^^ (h2 >>> 13) ^^^ (h2 >>> 23)) &&& liveTableMask

/-- Zero-allocation NAT44 lookup/insert. Returns unboxed `(natPort, isNew)`. -/
def lookupOrInsertNat (tblPa : UInt64) (proto : UInt8) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (pktBytes : UInt64) : BaseIO (UInt16 × Bool) := do
  let baseIdx := hashTuple proto srcIp dstIp srcPort dstPort
  let keyPorts : UInt32 := (srcPort.toUInt32 <<< 16) ||| dstPort.toUInt32
  for i in [:maxProbes] do
    let idx := (baseIdx + i.toUInt32) &&& tableMask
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
      return (natPort, true)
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
        return (((metaW >>> 16) &&& 0xFFFF).toUInt16, false)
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
  return (natPort, true)

/-! ## 4. In-Place Zero-Allocation `MutByteSlice` Translators -/

/-- L2/L3 forwarding rewrite in-place on a `MutByteSlice`: updates Ethernet MACs, decrements
    IPv4 TTL, optionally applies DNAT `dnatIp`/`dnatPort`, and updates IPv4/UDP/TCP checksums
    incrementally (RFC 1624). -/
def translateFwdDma (pkt : @& MutByteSlice) (srcLo : UInt32) (srcHi : UInt16)
    (dstLo : UInt32) (dstHi : UInt16) (dnatIp : UInt32) (dnatPort : UInt16) : BaseIO Bool := do
  let pktLen := pkt.size
  if pktLen < 42 then return false
  let ethType ← pkt.getU16BE 12
  if ethType != 0x0800 then return false
  let verIhl ← pkt.getU8 14
  if verIhl != 0x45 then return false
  let oldTtlWord ← pkt.getU16BE 22
  let ttl := (oldTtlWord >>> 8).toUInt8
  if ttl <= 1 then return false
  let proto := (oldTtlWord &&& 0xFF).toUInt8
  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum ← pkt.getU16BE 24
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord

  wrMacSlice pkt 0 dstLo dstHi
  wrMacSlice pkt 6 srcLo srcHi
  pkt.setU16BE 22 newTtlWord

  let oldDstIp ← pkt.getU32BE 30
  let doDstIp := dnatIp != 0 && dnatIp != oldDstIp
  if doDstIp then
    pkt.setU32BE 30 dnatIp
    ipCsum := csumUpdate32 ipCsum oldDstIp dnatIp
  pkt.setU16BE 24 ipCsum

  if proto == 17 && pktLen >= 42 then
    let oldUdpC ← pkt.getU16BE 40
    if oldUdpC != 0 then
      let mut uCsum := oldUdpC
      if doDstIp then
        uCsum := csumUpdateUdp32 uCsum oldDstIp dnatIp
      if dnatPort != 0 then
        let oldDstP ← pkt.getU16BE 36
        if oldDstP != dnatPort then
          pkt.setU16BE 36 dnatPort
          uCsum := csumUpdateUdp16 uCsum oldDstP dnatPort
      if uCsum != oldUdpC then
        pkt.setU16BE 40 uCsum
    else if dnatPort != 0 then
      pkt.setU16BE 36 dnatPort
  else if proto == 6 && pktLen >= 54 then
    let mut tCsum ← pkt.getU16BE 50
    let oldT := tCsum
    if doDstIp then
      tCsum := csumUpdate32 tCsum oldDstIp dnatIp
    if dnatPort != 0 then
      let oldDstP ← pkt.getU16BE 36
      if oldDstP != dnatPort then
        pkt.setU16BE 36 dnatPort
        tCsum := csumUpdate16 tCsum oldDstP dnatPort
    if tCsum != oldT then
      pkt.setU16BE 50 tCsum
  return true

/-- Full stateful NAT44 (SNAT + NAPT + optional DNAT) rewrite in-place on a `MutByteSlice`.
    Returns unboxed `(translated, isNewFlow)`. -/
def translateNat44Dma (tblPa : UInt64) (pkt : @& MutByteSlice) (srcLo : UInt32) (srcHi : UInt16)
    (dstLo : UInt32) (dstHi : UInt16) (wanIp dnatIp : UInt32) (dnatPort : UInt16)
    : BaseIO (Bool × Bool) := do
  let pktLen := pkt.size
  if pktLen < 42 then return (false, false)
  let ethType ← pkt.getU16BE 12
  if ethType != 0x0800 then return (false, false)
  let verIhl ← pkt.getU8 14
  if verIhl != 0x45 then return (false, false)
  let oldTtlWord ← pkt.getU16BE 22
  let ttl := (oldTtlWord >>> 8).toUInt8
  if ttl <= 1 then return (false, false)
  let proto := (oldTtlWord &&& 0xFF).toUInt8
  if proto != 17 && proto != 6 then return (false, false)
  if proto == 6 && pktLen < 54 then return (false, false)

  let origSrcIp ← pkt.getU32BE 26
  let origDstIp ← pkt.getU32BE 30
  let origSrcP  ← pkt.getU16BE 34
  let origDstP  ← pkt.getU16BE 36

  let (natPort, isNew) ← lookupOrInsertNat tblPa proto origSrcIp origDstIp origSrcP origDstP pktLen.toUInt64

  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum ← pkt.getU16BE 24
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord
  ipCsum := csumUpdate32 ipCsum origSrcIp wanIp

  let newDstIp := if dnatIp != 0 then dnatIp else origDstIp
  let doDstIp := newDstIp != origDstIp
  if doDstIp then
    ipCsum := csumUpdate32 ipCsum origDstIp newDstIp

  let newDstP := if dnatPort != 0 then dnatPort else origDstP
  let doDstP := newDstP != origDstP

  -- Write L2 + L3 headers
  wrMacSlice pkt 0 dstLo dstHi
  wrMacSlice pkt 6 srcLo srcHi
  pkt.setU16BE 22 newTtlWord
  pkt.setU16BE 24 ipCsum
  pkt.setU32BE 26 wanIp
  if doDstIp then
    pkt.setU32BE 30 newDstIp

  -- Write L4 ports + incremental checksum
  pkt.setU16BE 34 natPort
  if doDstP then
    pkt.setU16BE 36 newDstP

  if proto == 17 then
    let oldUdpC ← pkt.getU16BE 40
    if oldUdpC != 0 then
      let mut uCsum := csumUpdateUdp32 oldUdpC origSrcIp wanIp
      if doDstIp then
        uCsum := csumUpdateUdp32 uCsum origDstIp newDstIp
      uCsum := csumUpdateUdp16 uCsum origSrcP natPort
      if doDstP then
        uCsum := csumUpdateUdp16 uCsum origDstP newDstP
      pkt.setU16BE 40 uCsum
  else
    let mut tCsum ← pkt.getU16BE 50
    tCsum := csumUpdate32 tCsum origSrcIp wanIp
    if doDstIp then
      tCsum := csumUpdate32 tCsum origDstIp newDstIp
    tCsum := csumUpdate16 tCsum origSrcP natPort
    if doDstP then
      tCsum := csumUpdate16 tCsum origDstP newDstP
    pkt.setU16BE 50 tCsum

  return (true, isNew)

/-! ## 5. Wire-Speed Forward / NAT44 Benchmark (1-Port Hairpin or 2-Port) -/

/-- Runs a tight batched zero-copy DMA L3-Forward or NAT44 benchmark for `durationMs` ms.
    Supports both 2-port (`inPort != outPort`) and 1-port full-duplex hairpin (`inPort == outPort`).
    Uses idiomatic nested `while`/`for` + `let mut` locals, `MutByteSlice` in-place header
    rewrites, and `@* DmaBuf` linear ownership for compile-time-checked RX↔TX buffer swaps.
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
      if isNat then
        Hal.memzero tblPa tableBytes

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
      let matchBe : UInt16 := ((matchUdpPort &&& 0xFF) <<< 8) ||| (matchUdpPort >>> 8)

      let mut rxCur := s.rxCur &&& mask
      let mut txTail := d.txTail &&& mask
      let mut dTdh := (← Hal.rd32 dTdhR) &&& mask
      let mut rxMatchPkts : UInt64 := 0
      let mut txFwdPkts : UInt64 := 0
      let mut wireBytes : UInt64 := 0
      let mut txDrops : UInt64 := 0
      let mut newFlows : UInt64 := 0
      let mut allRxPkts : UInt64 := 0
      let mut allRxBytes : UInt64 := 0
      let mut outer : UInt32 := 0

      let startMs ← Hal.timeMs
      let endMs := startMs + durationMs
      let mut running := true
      while running do
        let mut batch : UInt32 := 0
        let mut batchTx : UInt32 := 0
        let mut lastRdt : UInt32 := 0
        while batch < 64 do
          let rdPa := sRBase + rxCur.toUInt64 * IntelNic.descStride
          let status ← Hal.rd32 (rdPa + 8)
          if (status &&& 0x1) == 0 then break
          let rawLen := (← Hal.rd32 (rdPa + 12)) &&& 0xFFFF
          let rxSlotPa := sRxSlotBase + rxCur.toUInt64 * 8
          let srcBuf ← takeRxSlot rxSlotPa
          let mut matched := false
          if rawLen >= 42 && rawLen <= 1536 then
            let rxSlice := srcBuf.asSlice rawLen
            let et ← rxSlice.getU16LE 12
            let proto ← rxSlice.getU8 23
            if et == 0x0008 && proto == 17 then
              let dp ← rxSlice.getU16LE 36
              if dp != 0xF813 then -- never steal :5112 (big-endian 0x13F8 -> LE 0xF813)
                matched := matchUdpPort == 0 || dp == matchBe
          if !matched then
            refillRxSlot rxSlotPa rdPa srcBuf
          else
            rxMatchPkts := rxMatchPkts + 1
            let nextTail := (txTail + 1) &&& mask
            if nextTail == dTdh then
              if batchTx > 0 then
                Hal.mfence
                Hal.wr32 dTdtR txTail
                batchTx := 0
              for _ in [:200] do
                dTdh := (← Hal.rd32 dTdhR) &&& mask
                if nextTail != dTdh then break
                Hal.pause
            let tdPa := dTBase + txTail.toUInt64 * IntelNic.descStride
            let mut wb ← Hal.rd32 (tdPa + 12)
            if (wb &&& 0x1) == 0 then
              if batchTx > 0 then
                Hal.mfence
                Hal.wr32 dTdtR txTail
                batchTx := 0
              for _ in [:200] do
                wb ← Hal.rd32 (tdPa + 12)
                if (wb &&& 0x1) != 0 then break
                Hal.pause
            if nextTail == dTdh || (wb &&& 0x1) == 0 then
              txDrops := txDrops + 1
              refillRxSlot rxSlotPa rdPa srcBuf
            else
              let pktLen := if rawLen < 60 then 60 else rawLen
              let pktSlice := srcBuf.asSlice pktLen
              if rawLen < 60 then
                pktSlice.zeroRange rawLen (60 - rawLen)
              let (ok, isNew) ←
                if isNat then
                  translateNat44Dma tblPa pktSlice srcLo srcHi dstLo dstHi wanIp dnatIp dnatPort
                else
                  let fwdOk ← translateFwdDma pktSlice srcLo srcHi dstLo dstHi dnatIp dnatPort
                  pure (fwdOk, false)
              if ok then
                if isNew then newFlows := newFlows + 1
                let txSlotPa := dTxSlotBase + txTail.toUInt64 * 8
                let replBuf ← swapTxSlot txSlotPa tdPa pktLen srcBuf
                refillRxSlot rxSlotPa rdPa replBuf
                txTail := nextTail
                txFwdPkts := txFwdPkts + 1
                wireBytes := wireBytes + pktLen.toUInt64
                batchTx := batchTx + 1
                if batchTx >= 32 then
                  Hal.mfence
                  Hal.wr32 dTdtR txTail
                  batchTx := 0
              else
                refillRxSlot rxSlotPa rdPa srcBuf
          lastRdt := rxCur
          rxCur := (rxCur + 1) &&& mask
          batch := batch + 1
          allRxPkts := allRxPkts + 1
          allRxBytes := allRxBytes + rawLen.toUInt64
        if batch > 0 then
          Hal.mfence
          Hal.wr32 sRdtR lastRdt
          if batchTx > 0 then
            Hal.wr32 dTdtR txTail
        outer := outer + 1
        if (outer &&& 0xFF) == 0 then
          if (← Hal.timeMs) >= endMs then
            running := false

      let elapsedMs := (← Hal.timeMs) - startMs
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

Dedicated 8,192-slot × 64 B cache-line-aligned DMA flow table at `dmaBase + 0x01330000` (`512 KiB`):
- `+0x00` u32: `(natPort << 16) | (proto << 8) | ((wanPort & 0x7) << 4) | valid(1)`
- `+0x04` u32: `origSrcIp`
- `+0x08` u32: `origDstIp`
- `+0x0C` u32: `(origSrcPort << 16) | origDstPort` (ICMP: `origSrcPort = icmpId`, `origDstPort = 0`)
- `+0x10` u64: `lastMs`
- `+0x18` u64: `pkts`
- `+0x20` u64: `bytes`
- `+0x28` u32: `wanIp`
- `+0x2C` u32: `lanPort`
- `+0x30` u64: `clientMac48` (little-endian 6 bytes in low 48 bits for O(1) WAN→LAN return)
- `+0x38` u64: reserved

Forward lookup hashes the 5-tuple with an 8-slot probe window; reverse lookup indexes
directly by `slotIdx = natPort - natPortBase` (`40000..48191`) in O(1) time. -/

def flushLiveNatTable (dmaBase : UInt64) : BaseIO Unit := do
  if dmaBase != 0 then
    Hal.memzero (liveTablePa dmaBase) liveTableBytes

/-- Selectively clears only live NAT44 entries bound to `wanPort` so healthy standby WAN flows survive. -/
def flushLiveNatTableForWan (dmaBase : UInt64) (wanPort : Nat) : BaseIO Unit := do
  if dmaBase == 0 then return ()
  let tblPa := liveTablePa dmaBase
  let wpVal := wanPort.toUInt32 &&& 0x7
  for i in [:liveTableSlots.toNat] do
    let ePa := tblPa + i.toUInt64 * liveEntrySize
    let metaW ← Hal.rd32 ePa
    if (metaW &&& 1) != 0 && (((metaW >>> 4) &&& 0x7) == wpVal) then
      Hal.memzero ePa liveEntrySize

def flushSteerTables (dmaBase : UInt64) : BaseIO Unit := do
  if dmaBase != 0 then
    Hal.memzero (synTrackPa dmaBase) steerTableBytes
    Hal.memzero (dstSteerPa dmaBase) steerTableBytes

@[inline] def liveTimeoutMs (proto : UInt8) (stateFlags : UInt64 := 0) : UInt64 :=
  if proto == 6 then
    if (stateFlags &&& flagSeenFinRst) != 0 then 30000      -- 30 s closing
    else if (stateFlags &&& flagSeenEstab) != 0 then 7200000 -- 2 h established (RFC 5382)
    else 60000                                               -- 60 s opening
  else if proto == 17 then 120000                            -- 2 min UDP
  else 30000                                                 -- 30 s ICMP

@[inline] private def nextTcpFlagsOut (cur : UInt64) (tcpFlags : UInt8) : UInt64 :=
  let f0 := if (tcpFlags &&& 0x02) != 0 then cur ||| flagSeenSyn else cur
  if (tcpFlags &&& 0x05) != 0 then f0 ||| flagSeenFinRst else f0

@[inline] private def nextTcpFlagsIn (cur : UInt64) (tcpFlags : UInt8) : UInt64 :=
  let f0 := if (tcpFlags &&& 0x10) != 0 then cur ||| flagSeenEstab else cur
  if (tcpFlags &&& 0x05) != 0 then f0 ||| flagSeenFinRst else f0

@[inline] private def hashSteerTuple (srcIp dstIp : UInt32) (srcPort dstPort : UInt16) : UInt32 :=
  let h0 := srcIp ^^^ (dstIp * 0x9E3779B1)
  let h1 := ((srcPort.toUInt32 <<< 16) ||| dstPort.toUInt32) * 0x85EBCA6B
  (h0 ^^^ h1 ^^^ ((h0 ^^^ h1) >>> 13)) &&& steerMask

@[inline] private def hashDstPrefix24 (prefix24 : UInt32) : UInt32 :=
  let h := prefix24 * 0x9E3779B1
  (h ^^^ (h >>> 11) ^^^ (h >>> 19)) &&& steerMask

/-- Records an outbound TCP SYN for retransmit detection.
    Returns `true` when the same 4-tuple retransmits a SYN `500..8000 ms` after its first SYN
    without having observed an inbound SYN-ACK (blackholed/stalled destination on primary WAN). -/
def observeOutboundSyn (dmaBase : UInt64) (srcIp dstIp : UInt32) (srcPort dstPort : UInt16)
    (wanPort : Nat) (nowMs : UInt64) : BaseIO Bool := do
  if dmaBase == 0 then return false
  let base := synTrackPa dmaBase
  let h := hashSteerTuple srcIp dstIp srcPort dstPort
  let ports : UInt32 := (srcPort.toUInt32 <<< 16) ||| dstPort.toUInt32
  let mut freeIdx : UInt32 := 0xFFFFFFFF
  for i in [:4] do
    let idx := (h + i.toUInt32) &&& steerMask
    let ePa := base + idx.toUInt64 * steerEntrySize
    let w3 ← Hal.rd32 (ePa + 12)
    let valid := (w3 &&& 0x01000000) != 0
    if !valid then
      if freeIdx == 0xFFFFFFFF then freeIdx := idx
    else
      let eFirst ← Hal.rd64 (ePa + 16)
      if nowMs >= eFirst && (nowMs - eFirst) > 10000 then
        if freeIdx == 0xFFFFFFFF then freeIdx := idx
      else
        let eSrc ← Hal.rd32 (ePa + 0)
        let eDst ← Hal.rd32 (ePa + 4)
        let ePorts ← Hal.rd32 (ePa + 8)
        if eSrc == srcIp && eDst == dstIp && ePorts == ports then
          let gotAck := (w3 &&& (0x00000100 : UInt32)) != 0
          let eWp := (w3 &&& (0xFF : UInt32)).toNat
          let cnt := (w3 >>> 16) &&& (0xFF : UInt32)
          let newCnt : UInt32 := if cnt < 255 then cnt + 1 else 255
          let newW3 : UInt32 := (w3 &&& (0xFF00FFFF : UInt32)) ||| (newCnt <<< 16)
          Hal.wr32 (ePa + 12) newW3
          Hal.wr64 (ePa + 24) nowMs
          if !gotAck && eWp == wanPort && nowMs >= eFirst && (nowMs - eFirst) >= 500 && (nowMs - eFirst) <= 8000 then
            return true
          return false
  let target := if freeIdx != 0xFFFFFFFF then freeIdx else h
  let ePa := base + target.toUInt64 * steerEntrySize
  let w3 : UInt32 := (wanPort.toUInt32 &&& (0xFF : UInt32)) ||| ((1 : UInt32) <<< 16) ||| (0x01000000 : UInt32)
  Hal.wr32 (ePa + 0) srcIp
  Hal.wr32 (ePa + 4) dstIp
  Hal.wr32 (ePa + 8) ports
  Hal.wr32 (ePa + 12) w3
  Hal.wr64 (ePa + 16) nowMs
  Hal.wr64 (ePa + 24) nowMs
  return false

/-- Marks a tracked outbound TCP SYN 4-tuple as healthy once an inbound SYN-ACK arrives. -/
def observeInboundSynAck (dmaBase : UInt64) (remoteIp origSrcIp : UInt32)
    (remotePort origSrcPort : UInt16) : BaseIO Unit := do
  if dmaBase == 0 then return ()
  let base := synTrackPa dmaBase
  let h := hashSteerTuple origSrcIp remoteIp origSrcPort remotePort
  let ports : UInt32 := (origSrcPort.toUInt32 <<< 16) ||| remotePort.toUInt32
  for i in [:4] do
    let idx := (h + i.toUInt32) &&& steerMask
    let ePa := base + idx.toUInt64 * steerEntrySize
    let w3 ← Hal.rd32 (ePa + 12)
    if (w3 &&& 0x01000000) != 0 then
      let eSrc ← Hal.rd32 (ePa + 0)
      let eDst ← Hal.rd32 (ePa + 4)
      let ePorts ← Hal.rd32 (ePa + 8)
      if eSrc == origSrcIp && eDst == remoteIp && ePorts == ports then
        Hal.wr32 (ePa + 12) (w3 ||| 0x00000100)
        return ()

/-- Looks up an active `/24` destination steering override for `dstIp`. -/
def lookupSteerWan (dmaBase : UInt64) (dstIp : UInt32) (nowMs : UInt64) : BaseIO (Option Nat) := do
  if dmaBase == 0 then return none
  let p24 := dstIp &&& 0xFFFFFF00
  let base := dstSteerPa dmaBase
  let h := hashDstPrefix24 p24
  for i in [:4] do
    let idx := (h + i.toUInt32) &&& steerMask
    let ePa := base + idx.toUInt64 * steerEntrySize
    let metaW ← Hal.rd32 (ePa + 4)
    if (metaW &&& 0x100) != 0 then
      let eExp ← Hal.rd64 (ePa + 8)
      if nowMs >= eExp then
        Hal.wr32 (ePa + 4) 0
      else
        let eP24 ← Hal.rd32 (ePa + 0)
        if eP24 == p24 then
          let hits ← Hal.rd64 (ePa + 16)
          Hal.wr64 (ePa + 16) (hits + 1)
          return some (metaW &&& 0xFF).toNat
  return none

/-- Inserts or refreshes a `/24` destination steering override toward `targetWan`. -/
def recordDstSteer (dmaBase : UInt64) (dstIp : UInt32) (targetWan : Nat)
    (ttlMs nowMs : UInt64) : BaseIO Unit := do
  if dmaBase == 0 then return ()
  let p24 := dstIp &&& 0xFFFFFF00
  let base := dstSteerPa dmaBase
  let h := hashDstPrefix24 p24
  let mut freeIdx : UInt32 := 0xFFFFFFFF
  for i in [:4] do
    let idx := (h + i.toUInt32) &&& steerMask
    let ePa := base + idx.toUInt64 * steerEntrySize
    let metaW ← Hal.rd32 (ePa + 4)
    if (metaW &&& 0x100) == 0 then
      if freeIdx == 0xFFFFFFFF then freeIdx := idx
    else
      let eExp ← Hal.rd64 (ePa + 8)
      if nowMs >= eExp then
        if freeIdx == 0xFFFFFFFF then freeIdx := idx
      else
        let eP24 ← Hal.rd32 (ePa + 0)
        if eP24 == p24 then
          Hal.wr32 (ePa + 4) ((targetWan.toUInt32 &&& 0xFF) ||| 0x100)
          Hal.wr64 (ePa + 8) (nowMs + ttlMs)
          let hits ← Hal.rd64 (ePa + 16)
          Hal.wr64 (ePa + 16) (hits + 1)
          return ()
  let target := if freeIdx != 0xFFFFFFFF then freeIdx else h
  let ePa := base + target.toUInt64 * steerEntrySize
  Hal.wr32 (ePa + 0) p24
  Hal.wr32 (ePa + 4) ((targetWan.toUInt32 &&& 0xFF) ||| 0x100)
  Hal.wr64 (ePa + 8) (nowMs + ttlMs)
  Hal.wr64 (ePa + 16) 1
  Hal.wr64 (ePa + 24) nowMs

/-- Invalidates any `/24` steering entries pointing to `wanPort` (e.g. when that WAN drops). -/
def clearSteersForWan (dmaBase : UInt64) (wanPort : Nat) : BaseIO Unit := do
  if dmaBase == 0 then return ()
  let base := dstSteerPa dmaBase
  let wp := wanPort.toUInt32 &&& 0xFF
  for i in [:steerSlots.toNat] do
    let ePa := base + i.toUInt64 * steerEntrySize
    let metaW ← Hal.rd32 (ePa + 4)
    if (metaW &&& 0x100) != 0 && (metaW &&& 0xFF) == wp then
      Hal.wr32 (ePa + 4) 0

def countActiveSteers (dmaBase : UInt64) (nowMs : UInt64) : BaseIO Nat := do
  if dmaBase == 0 then return 0
  let base := dstSteerPa dmaBase
  let mut cnt : Nat := 0
  for i in [:steerSlots.toNat] do
    let ePa := base + i.toUInt64 * steerEntrySize
    let metaW ← Hal.rd32 (ePa + 4)
    if (metaW &&& 0x100) != 0 then
      let eExp ← Hal.rd64 (ePa + 8)
      if nowMs < eExp then cnt := cnt + 1
      else Hal.wr32 (ePa + 4) 0
  return cnt

/-- Returns active `(prefix24, targetWan, remSec, hits)` entries (capped at `limit`). -/
def listActiveSteers (dmaBase : UInt64) (nowMs : UInt64) (limit : Nat := 16)
    : BaseIO (Array (UInt32 × Nat × UInt64 × UInt64)) := do
  if dmaBase == 0 then return #[]
  let base := dstSteerPa dmaBase
  let mut out : Array (UInt32 × Nat × UInt64 × UInt64) := #[]
  for i in [:steerSlots.toNat] do
    if out.size >= limit then break
    let ePa := base + i.toUInt64 * steerEntrySize
    let metaW ← Hal.rd32 (ePa + 4)
    if (metaW &&& 0x100) != 0 then
      let eExp ← Hal.rd64 (ePa + 8)
      if nowMs < eExp then
        let p24 ← Hal.rd32 (ePa + 0)
        let hits ← Hal.rd64 (ePa + 16)
        out := out.push (p24, (metaW &&& 0xFF).toNat, (eExp - nowMs) / 1000, hits)
      else
        Hal.wr32 (ePa + 4) 0
  return out

def countWanFlows (tblPa : UInt64) (wanPort : Nat) (nowMs : UInt64) : BaseIO Nat := do
  let mut cnt : Nat := 0
  let wp := wanPort.toUInt32 &&& 0x7
  for i in [:liveTableSlots.toNat] do
    let ePa := tblPa + i.toUInt64 * liveEntrySize
    let metaW ← Hal.rd32 ePa
    if (metaW &&& 1) != 0 && ((metaW >>> 4) &&& 0x7) == wp then
      let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
      let eFlags ← Hal.rd64 (ePa + 56)
      let eLast ← Hal.rd64 (ePa + 16)
      if !(nowMs >= eLast && (nowMs - eLast) > liveTimeoutMs eProto eFlags) then
        cnt := cnt + 1
  return cnt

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
    (clientMac48 pktBytes nowMs : UInt64) (tcpFlags : UInt8 := 0) (initSteered : Bool := false)
    : BaseIO (UInt16 × Bool) := do
  let baseIdx := hashLiveTuple proto origSrcIp origDstIp origSrcPort origDstPort
  let keyPorts : UInt32 := (origSrcPort.toUInt32 <<< 16) ||| origDstPort.toUInt32
  let wpBits : UInt32 := (wanPort.toUInt32 &&& 0x7) <<< 4
  let wpVal : UInt32 := wanPort.toUInt32 &&& 0x7
  let mut freeIdx : UInt32 := 0xFFFFFFFF
  let mut closingIdx : UInt32 := 0xFFFFFFFF
  for i in [:maxLiveProbes] do
    let idx := (baseIdx + i.toUInt32) &&& liveTableMask
    let ePa := tblPa + idx.toUInt64 * liveEntrySize
    let metaW ← Hal.rd32 ePa
    if (metaW &&& 1) == 0 then
      if freeIdx == 0xFFFFFFFF then freeIdx := idx
    else
      let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
      let eWp := (metaW >>> 4) &&& 0x7
      let eFlags ← Hal.rd64 (ePa + 56)
      let eLast ← Hal.rd64 (ePa + 16)
      let expired := nowMs >= eLast && (nowMs - eLast) > liveTimeoutMs eProto eFlags
      if expired then
        if freeIdx == 0xFFFFFFFF then freeIdx := idx
      else
        if eProto == 6 && (eFlags &&& flagSeenFinRst) != 0 && closingIdx == 0xFFFFFFFF then
          closingIdx := idx
        if eProto == proto && eWp == wpVal then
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
            Hal.wr64 (ePa + 48) clientMac48
            if proto == 6 && tcpFlags != 0 then
              Hal.wr64 (ePa + 56) (nextTcpFlagsOut eFlags tcpFlags)
            return (((metaW >>> 16) &&& 0xFFFF).toUInt16, false)
  let targetIdx :=
    if freeIdx != 0xFFFFFFFF then freeIdx
    else if closingIdx != 0xFFFFFFFF then closingIdx
    else baseIdx
  let ePa := tblPa + targetIdx.toUInt64 * liveEntrySize
  let natPort : UInt16 := natPortBase + targetIdx.toUInt16
  let newMeta : UInt32 := (natPort.toUInt32 <<< 16) ||| (proto.toUInt32 <<< 8) ||| wpBits ||| 1
  let fBase := if proto == 6 then nextTcpFlagsOut 0 tcpFlags else 0
  let initFlags := if initSteered then fBase ||| flagSteered else fBase
  Hal.wr32 (ePa + 0) newMeta
  Hal.wr32 (ePa + 4) origSrcIp
  Hal.wr32 (ePa + 8) origDstIp
  Hal.wr32 (ePa + 12) keyPorts
  Hal.wr64 (ePa + 16) nowMs
  Hal.wr64 (ePa + 24) 1
  Hal.wr64 (ePa + 32) pktBytes
  Hal.wr32 (ePa + 40) wanIp
  Hal.wr32 (ePa + 44) lanPort.toUInt32
  Hal.wr64 (ePa + 48) clientMac48
  Hal.wr64 (ePa + 56) initFlags
  return (natPort, true)

/-- Zero-alloc O(1) reverse NAT44 lookup returning unboxed
    `(found, origSrcIp, origSrcPort, lanPort, clientMac48)`. -/
def lookupReverseLiveNatDma (tblPa : UInt64) (wanPort : Nat) (wanIp : UInt32)
    (proto : UInt8) (natPort : UInt16) (remoteIp : UInt32) (remotePort : UInt16)
    (pktBytes nowMs : UInt64) (tcpFlags : UInt8 := 0)
    : BaseIO (Bool × UInt32 × UInt16 × UInt32 × UInt64) := do
  if natPort < natPortBase then return (false, 0, 0, 0, 0)
  let idx : UInt32 := (natPort - natPortBase).toUInt32
  if idx >= liveTableSlots then return (false, 0, 0, 0, 0)
  let ePa := tblPa + idx.toUInt64 * liveEntrySize
  let metaW ← Hal.rd32 ePa
  if (metaW &&& 1) == 0 then return (false, 0, 0, 0, 0)
  let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
  let eWp := (metaW >>> 4) &&& 0x7
  if eProto != proto || eWp != (wanPort.toUInt32 &&& 0x7) then return (false, 0, 0, 0, 0)
  let eFlags ← Hal.rd64 (ePa + 56)
  let eLast ← Hal.rd64 (ePa + 16)
  if nowMs >= eLast && (nowMs - eLast) > liveTimeoutMs eProto eFlags then
    return (false, 0, 0, 0, 0)
  let eWanIp ← Hal.rd32 (ePa + 40)
  let eOrigDstIp ← Hal.rd32 (ePa + 8)
  let ePorts ← Hal.rd32 (ePa + 12)
  let eOrigSrcPort : UInt16 := (ePorts >>> 16).toUInt16
  let eOrigDstPort : UInt16 := (ePorts &&& 0xFFFF).toUInt16
  if eWanIp != wanIp || eOrigDstIp != remoteIp then return (false, 0, 0, 0, 0)
  if proto != 1 && eOrigDstPort != remotePort then return (false, 0, 0, 0, 0)
  let eOrigSrcIp ← Hal.rd32 (ePa + 4)
  let eLanPort ← Hal.rd32 (ePa + 44)
  let eClientMac ← Hal.rd64 (ePa + 48)
  let p ← Hal.rd64 (ePa + 24)
  let b ← Hal.rd64 (ePa + 32)
  Hal.wr64 (ePa + 16) nowMs
  Hal.wr64 (ePa + 24) (p + 1)
  Hal.wr64 (ePa + 32) (b + pktBytes)
  if proto == 6 && tcpFlags != 0 then
    Hal.wr64 (ePa + 56) (nextTcpFlagsIn eFlags tcpFlags)
  return (true, eOrigSrcIp, eOrigSrcPort, eLanPort, eClientMac)

def lookupReverseLiveNat (tblPa : UInt64) (wanPort : Nat) (wanIp : UInt32)
    (proto : UInt8) (natPort : UInt16) (remoteIp : UInt32) (remotePort : UInt16)
    (pktBytes nowMs : UInt64) (tcpFlags : UInt8 := 0) : BaseIO (Option (UInt32 × UInt16 × Nat)) := do
  let (ok, origSrcIp, origSrcPort, lanPort, _) ←
    lookupReverseLiveNatDma tblPa wanPort wanIp proto natPort remoteIp remotePort pktBytes nowMs tcpFlags
  if ok then return some (origSrcIp, origSrcPort, lanPort.toNat)
  else return none

/-- Zero-copy outbound LAN -> WAN live stateful NAT44 (TCP, UDP, ICMP Echo Request)
    operating in-place on a `MutByteSlice` with exact RFC 1624 incremental checksums.
    Returns unboxed `(translated, isNewFlow)`. -/
def natOutboundDma (tblPa : UInt64) (pkt : @& MutByteSlice) (lanPort wanPort : Nat)
    (wanSrcLo : UInt32) (wanSrcHi : UInt16) (gwDstLo : UInt32) (gwDstHi : UInt16)
    (wanIp : UInt32) (nowMs : UInt64) : BaseIO (Bool × Bool) := do
  let pktLen := pkt.size
  if pktLen < 42 then return (false, false)
  let ethType ← pkt.getU16BE 12
  if ethType != 0x0800 then return (false, false)
  let verIhl ← pkt.getU8 14
  if verIhl != 0x45 then return (false, false)
  let oldTtlWord ← pkt.getU16BE 22
  let ttl := (oldTtlWord >>> 8).toUInt8
  if ttl <= 1 then return (false, false)
  let proto := (oldTtlWord &&& 0xFF).toUInt8
  if proto == 6 && pktLen < 54 then return (false, false)
  if proto != 6 && proto != 17 && proto != 1 then return (false, false)
  if proto == 1 && (← pkt.getU8 34) != 8 then return (false, false) -- ICMP Echo Request only

  let clientMac48 : UInt64 := (← pkt.getU32LE 6).toUInt64 ||| ((← pkt.getU16LE 10).toUInt64 <<< 32)
  let origSrcIp ← pkt.getU32BE 26
  let origDstIp ← pkt.getU32BE 30
  let origSrcP : UInt16 ← if proto == 1 then pkt.getU16BE 38 else pkt.getU16BE 34
  let origDstP : UInt16 ← if proto == 1 then pure 0 else pkt.getU16BE 36
  let tcpFlags : UInt8 ← if proto == 6 then pkt.getU8 47 else pure 0

  let (natPort, isNew) ← lookupOrInsertLiveNat tblPa wanPort lanPort wanIp
    proto origSrcIp origDstIp origSrcP origDstP clientMac48 pktLen.toUInt64 nowMs tcpFlags

  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum ← pkt.getU16BE 24
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord
  ipCsum := csumUpdate32 ipCsum origSrcIp wanIp

  wrMacSlice pkt 0 gwDstLo gwDstHi
  wrMacSlice pkt 6 wanSrcLo wanSrcHi
  pkt.setU16BE 22 newTtlWord
  pkt.setU16BE 24 ipCsum
  pkt.setU32BE 26 wanIp

  if proto == 6 then
    pkt.setU16BE 34 natPort
    let mut tCsum ← pkt.getU16BE 50
    tCsum := csumUpdate32 tCsum origSrcIp wanIp
    tCsum := csumUpdate16 tCsum origSrcP natPort
    pkt.setU16BE 50 tCsum
  else if proto == 17 then
    pkt.setU16BE 34 natPort
    let oldUdpC ← pkt.getU16BE 40
    if oldUdpC != 0 then
      let mut uCsum := csumUpdateUdp32 oldUdpC origSrcIp wanIp
      uCsum := csumUpdateUdp16 uCsum origSrcP natPort
      pkt.setU16BE 40 uCsum
  else
    pkt.setU16BE 38 natPort
    let oldIc ← pkt.getU16BE 36
    let newIc := csumUpdate16 oldIc origSrcP natPort
    pkt.setU16BE 36 newIc

  return (true, isNew)

/-- Applies an already-resolved inbound reverse NAT44 rewrite in-place on a `MutByteSlice`.
    Writes Ethernet dst MAC (`clientMac48`), TTL−1, IPv4 checksum, `dstIp := origSrcIp`,
    L4 `dstPort`/`icmpId := origSrcPort`, and incremental RFC 1624 L4 checksum. -/
@[inline] def applyInboundNatDma (pkt : @& MutByteSlice) (proto : UInt8) (oldTtlWord : UInt16)
    (wanIp origSrcIp : UInt32) (natPort origSrcPort : UInt16) (clientMac48 : UInt64) : BaseIO Unit := do
  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum ← pkt.getU16BE 24
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord
  ipCsum := csumUpdate32 ipCsum wanIp origSrcIp

  pkt.setU32LE 0 (clientMac48 &&& 0xFFFFFFFF).toUInt32
  pkt.setU16LE 4 ((clientMac48 >>> 32) &&& 0xFFFF).toUInt16
  pkt.setU16BE 22 newTtlWord
  pkt.setU16BE 24 ipCsum
  pkt.setU32BE 30 origSrcIp

  if proto == 6 then
    pkt.setU16BE 36 origSrcPort
    let mut tCsum ← pkt.getU16BE 50
    tCsum := csumUpdate32 tCsum wanIp origSrcIp
    tCsum := csumUpdate16 tCsum natPort origSrcPort
    pkt.setU16BE 50 tCsum
  else if proto == 17 then
    pkt.setU16BE 36 origSrcPort
    let oldUdpC ← pkt.getU16BE 40
    if oldUdpC != 0 then
      let mut uCsum := csumUpdateUdp32 oldUdpC wanIp origSrcIp
      uCsum := csumUpdateUdp16 uCsum natPort origSrcPort
      pkt.setU16BE 40 uCsum
  else
    pkt.setU16BE 38 origSrcPort
    let oldIc ← pkt.getU16BE 36
    let newIc := csumUpdate16 oldIc natPort origSrcPort
    pkt.setU16BE 36 newIc

/-- Zero-copy inbound WAN -> LAN reverse NAT44 + stateful firewall (TCP, UDP, ICMP Echo Reply)
    operating in-place on a `MutByteSlice`. Writes Ethernet dst MAC from the inline flow entry;
    caller writes `lanSrcMac` at offset 6 for `outLanPort` before TX swap.
    Returns unboxed `(matched, outLanPort)`. -/
def natInboundDma (tblPa : UInt64) (pkt : @& MutByteSlice) (wanPort : Nat) (wanIp : UInt32)
    (nowMs : UInt64) : BaseIO (Bool × UInt32) := do
  let pktLen := pkt.size
  if pktLen < 42 then return (false, 0)
  let ethType ← pkt.getU16BE 12
  if ethType != 0x0800 then return (false, 0)
  let verIhl ← pkt.getU8 14
  if verIhl != 0x45 then return (false, 0)
  let oldTtlWord ← pkt.getU16BE 22
  let ttl := (oldTtlWord >>> 8).toUInt8
  if ttl <= 1 then return (false, 0)
  let proto := (oldTtlWord &&& 0xFF).toUInt8
  let dstIp ← pkt.getU32BE 30
  if dstIp != wanIp then return (false, 0)
  if proto == 6 && pktLen < 54 then return (false, 0)
  if proto != 6 && proto != 17 && proto != 1 then return (false, 0)
  if proto == 1 && (← pkt.getU8 34) != 0 then return (false, 0) -- ICMP Echo Reply only

  let remoteIp ← pkt.getU32BE 26
  let remotePort : UInt16 ← if proto == 1 then pure 0 else pkt.getU16BE 34
  let natPort : UInt16 ← if proto == 1 then pkt.getU16BE 38 else pkt.getU16BE 36
  let tcpFlags : UInt8 ← if proto == 6 then pkt.getU8 47 else pure 0

  let (ok, origSrcIp, origSrcPort, outLanPort, clientMac48) ←
    lookupReverseLiveNatDma tblPa wanPort wanIp proto natPort remoteIp remotePort pktLen.toUInt64 nowMs tcpFlags
  if !ok then return (false, 0)

  applyInboundNatDma pkt proto oldTtlWord wanIp origSrcIp natPort origSrcPort clientMac48
  return (true, outLanPort)

/-- Counts currently active (non-expired) live NAT44 flows in the DMA table. -/
def countActiveLiveFlows (tblPa : UInt64) (nowMs : UInt64) : BaseIO Nat := do
  let mut cnt : Nat := 0
  for i in [:liveTableSlots.toNat] do
    let ePa := tblPa + i.toUInt64 * liveEntrySize
    let metaW ← Hal.rd32 ePa
    if (metaW &&& 1) != 0 then
      let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
      let eFlags ← Hal.rd64 (ePa + 56)
      let eLast ← Hal.rd64 (ePa + 16)
      if !(nowMs >= eLast && (nowMs - eLast) > liveTimeoutMs eProto eFlags) then
        cnt := cnt + 1
  return cnt

private def baInetChecksum (b : @& ByteArray) (off len : Nat) : UInt16 := Id.run do
  let mut sum : UInt32 := 0
  let mut i := off
  let stop := min b.size (off + len)
  while i + 1 < stop do
    sum := sum + (((b.get! i).toUInt32 <<< 8) ||| (b.get! (i + 1)).toUInt32)
    i := i + 2
  if i < stop then
    sum := sum + ((b.get! i).toUInt32 <<< 8)
  return foldCsum sum

/-- Builds an RFC 792 ICMP Time Exceeded (Type 11, Code 0) reply embedding original IPv4 hdr + 8B. -/
def buildIcmpTimeExceeded (myIp : UInt32) (myMac : @& ByteArray) (origFrame : @& ByteArray)
    : Option ByteArray := Id.run do
  if origFrame.size < 34 || baRd16Be origFrame 12 != 0x0800 then return none
  let origIhl := ((origFrame.get! 14) &&& 0x0F).toNat * 4
  if origIhl < 20 || origFrame.size < 14 + origIhl then return none
  let embedLen := min (origIhl + 8) (origFrame.size - 14)
  let icmpLen := 8 + embedLen
  let totalIpLen := 20 + icmpLen
  let mut out := ByteArray.emptyWithCapacity (14 + totalIpLen)
  for i in [:6] do out := out.push (origFrame.get! (6 + i)) -- dst = orig src MAC
  for i in [:6] do out := out.push (if i < myMac.size then myMac.get! i else 0x02)
  out := (out.push 0x08).push 0x00
  -- IPv4 header
  out := (out.push 0x45).push 0x00
  out := (out.push (totalIpLen >>> 8).toUInt8).push (totalIpLen &&& 0xFF).toUInt8
  out := ((out.push 0x00).push 0x00).push 0x00 |>.push 0x00
  out := (out.push 64).push 1 -- TTL=64, ICMP=1
  out := (out.push 0).push 0  -- csum placeholder at 24
  out := (out.push (myIp >>> 24).toUInt8).push ((myIp >>> 16) &&& 0xFF).toUInt8
  out := (out.push ((myIp >>> 8) &&& 0xFF).toUInt8).push (myIp &&& 0xFF).toUInt8
  let origSrcIp := baRd32Be origFrame 26
  out := (out.push (origSrcIp >>> 24).toUInt8).push ((origSrcIp >>> 16) &&& 0xFF).toUInt8
  out := (out.push ((origSrcIp >>> 8) &&& 0xFF).toUInt8).push (origSrcIp &&& 0xFF).toUInt8
  -- ICMP header (Type 11, Code 0, csum=0, unused=0) + embedded IPv4+8B
  out := (((out.push 11).push 0).push 0).push 0
  out := (((out.push 0).push 0).push 0).push 0
  for i in [:embedLen] do out := out.push (origFrame.get! (14 + i))
  let ipC := baInetChecksum out 14 20
  let icC := baInetChecksum out 34 icmpLen
  out := baSet16Be out 24 ipC
  out := baSet16Be out 36 icC
  return some out

/-- Reverse-NATs inbound WAN ICMP Error messages (Type 3 Dest Unreachable incl. Code 4 PMTUD,
    and Type 11 Time Exceeded) by matching the embedded original IPv4 header + 8 B L4 header. -/
def natInboundIcmpError (tblPa : UInt64) (frame : @& ByteArray) (wanPort : Nat) (wanIp : UInt32)
    (lookupLan : UInt32 → BaseIO (Option (Nat × ByteArray)))
    (lanSrcMacForPort : Nat → BaseIO ByteArray) (nowMs : UInt64)
    : BaseIO (Option (Nat × ByteArray)) := do
  if frame.size < 14 + 20 + 8 + 20 + 8 || baRd16Be frame 12 != 0x0800 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.get! 23 != 1 then return none
  if (baRd16Be frame 20 &&& 0x1FFF) != 0 then return none
  if frame.get! 22 <= 1 then return none
  if baRd32Be frame 30 != wanIp then return none
  let l4Off := 14 + ihl
  let icmpType := frame.get! l4Off
  if icmpType != 3 && icmpType != 11 then return none
  let embIpOff := l4Off + 8
  if frame.size < embIpOff + 20 + 8 then return none
  let embIhl := ((frame.get! embIpOff) &&& 0x0F).toNat * 4
  if embIhl < 20 || frame.size < embIpOff + embIhl + 8 then return none
  let embProto := frame.get! (embIpOff + 9)
  if embProto != 6 && embProto != 17 && embProto != 1 then return none
  let embSrcIp := baRd32Be frame (embIpOff + 12)
  if embSrcIp != wanIp then return none
  let remoteIp := baRd32Be frame (embIpOff + 16)
  let embL4Off := embIpOff + embIhl
  let natPort : UInt16 := if embProto == 1 then baRd16Be frame (embL4Off + 4) else baRd16Be frame embL4Off
  let remotePort : UInt16 := if embProto == 1 then 0 else baRd16Be frame (embL4Off + 2)
  match ← lookupReverseLiveNat tblPa wanPort wanIp embProto natPort remoteIp remotePort frame.size.toUInt64 nowMs with
  | none => return none
  | some (origSrcIp, origSrcPort, storedLanPort) =>
    match ← lookupLan origSrcIp with
    | none => return none
    | some (resolvedLanPort, clientMac) =>
      let outLanPort := if resolvedLanPort < IntelNic.maxPorts then resolvedLanPort else storedLanPort
      let lanSrcMac ← lanSrcMacForPort outLanPort
      let mut out := baCopy frame
      -- Outer Ethernet + IPv4
      out := baSetMac out 0 clientMac
      out := baSetMac out 6 lanSrcMac
      let oldTtlWord := baRd16Be out 22
      let newTtlWord : UInt16 := oldTtlWord - 0x0100
      let mut outerIpC := baRd16Be out 24
      outerIpC := csumUpdate16 outerIpC oldTtlWord newTtlWord
      outerIpC := csumUpdate32 outerIpC wanIp origSrcIp
      out := baSet16Be out 22 newTtlWord
      out := baSet16Be out 24 outerIpC
      out := baSet32Be out 30 origSrcIp
      -- Embedded original IPv4 header: restore origSrcIp + update inner checksum
      let mut embIpC := baRd16Be out (embIpOff + 10)
      embIpC := csumUpdate32 embIpC wanIp origSrcIp
      out := baSet16Be out (embIpOff + 10) embIpC
      out := baSet32Be out (embIpOff + 12) origSrcIp
      -- Embedded original L4 header: restore origSrcPort / icmpId (+ UDP csum if present)
      if embProto == 1 then
        out := baSet16Be out (embL4Off + 4) origSrcPort
      else
        out := baSet16Be out embL4Off origSrcPort
        if embProto == 17 then
          let oldEmbUc := baRd16Be out (embL4Off + 6)
          if oldEmbUc != 0 then
            let mut uC := csumUpdateUdp32 oldEmbUc wanIp origSrcIp
            uC := csumUpdateUdp16 uC natPort origSrcPort
            out := baSet16Be out (embL4Off + 6) uC
      -- Recompute outer ICMP checksum across [l4Off, ipEnd)
      let ipTotal := (baRd16Be out 16).toNat
      let ipEnd := min out.size (14 + ipTotal)
      let icmpLen := if ipEnd > l4Off then ipEnd - l4Off else 0
      out := baSet16Be out (l4Off + 2) 0
      let newIcC := baInetChecksum out l4Off icmpLen
      out := baSet16Be out (l4Off + 2) newIcC
      return some (outLanPort, out)

/-- Outbound LAN -> WAN stateful NAT44 (TCP, UDP, ICMP Echo Request) with exact RFC 1624 checksums. -/
def natOutboundFrame (tblPa : UInt64) (frame : @& ByteArray) (lanPort wanPort : Nat)
    (wanSrcMac gwDstMac : @& ByteArray) (wanIp : UInt32) (nowMs : UInt64)
    (initSteered : Bool := false)
    : BaseIO (Option (ByteArray × Bool)) := do
  if frame.size < 42 || baRd16Be frame 12 != 0x0800 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.size < 14 + ihl + 8 then return none
  if (baRd16Be frame 20 &&& 0x1FFF) != 0 then return none -- skip non-initial IPv4 fragments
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
  let tcpFlags : UInt8 := if proto == 6 then frame.get! (l4Off + 13) else 0

  let clientMac48 := IntelNic.mac48OfBytes frame 6
  let (natPort, isNew) ← lookupOrInsertLiveNat tblPa wanPort lanPort wanIp
    proto origSrcIp origDstIp origSrcP origDstP clientMac48 frame.size.toUInt64 nowMs tcpFlags initSteered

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
  if (baRd16Be frame 20 &&& 0x1FFF) != 0 then return none -- skip non-initial IPv4 fragments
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
  let tcpFlags : UInt8 := if proto == 6 then frame.get! (l4Off + 13) else 0

  match ← lookupReverseLiveNat tblPa wanPort wanIp proto natPort remoteIp remotePort frame.size.toUInt64 nowMs tcpFlags with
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

/-- Computes RFC 1071 one's-complement checksum over `[off, off + len)` of `pkt`. -/
private def fullInetChecksumSlice (pkt : @& MutByteSlice) (off len : UInt32) : BaseIO UInt16 := do
  let mut sum : UInt32 := 0
  let mut i : UInt32 := 0
  while i + 1 < len do
    let w ← pkt.getU16BE (off + i)
    sum := sum + w.toUInt32
    i := i + 2
  if i < len then
    let b ← pkt.getU8 (off + i)
    sum := sum + (b.toUInt32 <<< 8)
  return foldCsum sum

private def fullUdpChecksumSlice (pkt : @& MutByteSlice) (udpLen : UInt32) : BaseIO UInt16 := do
  let srcIp ← pkt.getU32BE 26
  let dstIp ← pkt.getU32BE 30
  let mut sum : UInt32 :=
    (srcIp >>> 16) + (srcIp &&& (0xFFFF : UInt32)) +
    (dstIp >>> 16) + (dstIp &&& (0xFFFF : UInt32)) +
    17 + udpLen
  let mut i : UInt32 := 0
  while i + 1 < udpLen do
    if i != 6 then -- skip checksum field at UDP offset 6
      let w ← pkt.getU16BE (34 + i)
      sum := sum + w.toUInt32
    i := i + 2
  if i < udpLen then
    let b ← pkt.getU8 (34 + i)
    sum := sum + (b.toUInt32 <<< 8)
  let c := foldCsum sum
  return if c == 0 then 0xFFFF else c

/-- Builds a valid Ethernet+IPv4+UDP frame with non-zero RFC 768 checksum in `pkt`. -/
private def buildTestUdpFrameSlice (pkt : @& MutByteSlice) (pktLen : UInt32) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) : BaseIO Unit := do
  pkt.zeroRange 0 pktLen
  -- Ethernet
  pkt.setU8 0 0x90; pkt.setU8 1 0xEC; pkt.setU8 2 0x77
  pkt.setU8 3 0x8B; pkt.setU8 4 0x6A; pkt.setU8 5 0x1D
  pkt.setU8 6 0x64; pkt.setU8 7 0x4B; pkt.setU8 8 0xF0
  pkt.setU8 9 0x60; pkt.setU8 10 0x7A; pkt.setU8 11 0x10
  pkt.setU16BE 12 0x0800
  -- IPv4
  let ipTotal := (pktLen - 14).toUInt16
  pkt.setU8 14 0x45
  pkt.setU16BE 16 ipTotal
  pkt.setU16BE 18 0x1234
  pkt.setU16BE 20 0x4000
  pkt.setU8 22 64
  pkt.setU8 23 17
  pkt.setU32BE 26 srcIp
  pkt.setU32BE 30 dstIp
  let ipCsum ← fullInetChecksumSlice pkt 14 20
  pkt.setU16BE 24 ipCsum
  -- UDP
  let udpLen := pktLen - 34
  pkt.setU16BE 34 srcPort
  pkt.setU16BE 36 dstPort
  pkt.setU16BE 38 udpLen.toUInt16
  let mut i : UInt32 := 8
  while i < udpLen do
    pkt.setU8 (34 + i) (i &&& 0xFF).toUInt8
    i := i + 1
  let udpCsum ← fullUdpChecksumSlice pkt udpLen
  pkt.setU16BE 40 udpCsum

/-- Measures single-core Pure-Lean 4 NAT44 throughput on a valid 1,514 B frame in RAM
    cycling across 64 distinct 5-tuple flows. Returns `(elapsedMs, pkts, wireBytes, flows)`. -/
def natCpuBench (durationMs : UInt64) : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  let dmaBase ← Hal.dmaBase
  let tblPa := tablePa dmaBase
  let pkt := MutByteSlice.fromRawAddr (scratchPa dmaBase) 1514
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
  buildTestUdpFrameSlice pkt 1514 origSrcIp origDstIp 10000 5202
  let origIpCsum ← pkt.getU16BE 24
  let origUdpCsum ← pkt.getU16BE 40

  let startMs ← Hal.timeMs
  let endMs := startMs + durationMs
  let mut pkts : UInt64 := 0
  let mut flows : UInt64 := 0
  let mut running := true
  while running do
    for _ in [:256] do
      let srcP : UInt16 := 10000 + (pkts &&& 63).toUInt16
      pkt.setU16BE 22 ((64 : UInt16) <<< 8 ||| 17)
      pkt.setU16BE 24 origIpCsum
      pkt.setU32BE 26 origSrcIp
      pkt.setU32BE 30 origDstIp
      pkt.setU16BE 34 srcP
      pkt.setU16BE 36 5202
      pkt.setU16BE 40 origUdpCsum
      let (ok, isNew) ← translateNat44Dma tblPa pkt srcLo srcHi dstLo dstHi wanIp dnatIp 5201
      if ok then
        pkts := pkts + 1
        if isNew then flows := flows + 1
    if (← Hal.timeMs) >= endMs then
      running := false
  let elapsedMs := (← Hal.timeMs) - startMs
  return (elapsedMs, pkts, pkts * 1514, flows)

def selfTestNat44 : BaseIO Bool := do
  let layoutOk :=
    natTableOffset >= 0x01300000 &&
    natTableOffset + tableBytes <= scratchOffset &&
    scratchOffset + 2048 <= IntelNic.fdbOffset &&
    IntelNic.fdbOffset + IntelNic.fdbBytes <= routerNatOffset &&
    routerNatOffset + liveTableBytes <= synTrackOffset &&
    synTrackOffset + steerTableBytes <= dstSteerOffset &&
    dstSteerOffset + steerTableBytes <= 32 * 1024 * 1024

  let dmaBase ← Hal.dmaBase
  let tblPa := tablePa dmaBase
  let pktPa := scratchPa dmaBase
  Hal.memzero tblPa tableBytes
  let srcMac := ByteArray.mk #[0x90, 0xEC, 0x77, 0x8B, 0x6A, 0x1D]
  let dstMac := ByteArray.mk #[0x64, 0x4B, 0xF0, 0x60, 0x7A, 0x10]
  let srcLo := packMacLo srcMac
  let srcHi := packMacHi srcMac
  let dstLo := packMacLo dstMac
  let dstHi := packMacHi dstMac
  let pktLen : UInt32 := 128
  let pkt := MutByteSlice.fromRawAddr pktPa pktLen
  buildTestUdpFrameSlice pkt pktLen 0x0A010203 0xC0A802D8 12345 5202
  let (ok, isNew) ← translateNat44Dma tblPa pkt srcLo srcHi dstLo dstHi 0xC0A802D8 0xC0A80265 5201
  let gotIpCsum ← pkt.getU16BE 24
  let gotUdpCsum ← pkt.getU16BE 40
  let gotTtl ← pkt.getU8 22
  let gotSrcIp ← pkt.getU32BE 26
  let gotDstIp ← pkt.getU32BE 30
  let gotSrcP ← pkt.getU16BE 34
  let gotDstP ← pkt.getU16BE 36

  -- Recompute IPv4 & UDP checksums from scratch for exact bit-for-bit RFC 1624 verification
  pkt.setU16BE 24 0
  let expIpCsum ← fullInetChecksumSlice pkt 14 20
  let expUdpCsum ← fullUdpChecksumSlice pkt (pktLen - 34)

  -- Second packet on same 5-tuple must reuse exact same NAT port and report isNew=false
  buildTestUdpFrameSlice pkt pktLen 0x0A010203 0xC0A802D8 12345 5202
  let (ok2, isNew2) ← translateNat44Dma tblPa pkt srcLo srcHi dstLo dstHi 0xC0A802D8 0xC0A80265 5201
  let gotSrcP2 ← pkt.getU16BE 34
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
  let pkt96 := MutByteSlice.fromRawAddr pktPa 96
  buildTestUdpFrameSlice pkt96 96 lanIpC remoteIp 54321 53
  let udpLanFrame ← Hal.readBytes pktPa 96
  let lookupLan := fun (ip : UInt32) =>
    pure (if ip == lanIpC then some (4, clientMac) else none)
  let getLanMac := fun (_ : Nat) => pure srcMac
  let liveUdpOk ← match ← natOutboundFrame livePa udpLanFrame 4 2 srcMac gwMac extWanIp 1000 with
    | none => pure false
    | some (wanFrame, isNewF) => do
      let natP := baRd16Be wanFrame 34
      -- Build synthetic reply from remoteIp:53 -> extWanIp:natP
      buildTestUdpFrameSlice pkt96 96 remoteIp extWanIp 53 natP
      let wanReply ← Hal.readBytes pktPa 96
      match ← natInboundFrame livePa wanReply 2 extWanIp lookupLan getLanMac 1010 with
      | none => pure false
      | some (outPort, lanReply) =>
        -- Verify restored IP/port and exact RFC 1624 checksums
        Hal.writeBytes pktPa lanReply 0 lanReply.size.toUInt32
        let gotIpC ← pkt96.getU16BE 24
        let gotUC ← pkt96.getU16BE 40
        pkt96.setU16BE 24 0
        let expIpC ← fullInetChecksumSlice pkt96 14 20
        let expUC ← fullUdpChecksumSlice pkt96 (lanReply.size.toUInt32 - 34)
        pure (isNewF && outPort == 4 &&
          baRd32Be lanReply 30 == lanIpC &&
          baRd16Be lanReply 36 == 54321 &&
          gotIpC == expIpC && gotUC == expUC)
  -- Unsolicited WAN UDP packet must be blocked (return none)
  buildTestUdpFrameSlice pkt96 96 remoteIp extWanIp 9999 40999
  let unsolFrame ← Hal.readBytes pktPa 96
  let fwBlockOk := (← natInboundFrame livePa unsolFrame 2 extWanIp lookupLan getLanMac 1020).isNone
  flushLiveNatTable dmaBase

  -- Zero-copy live NAT44 DMA round-trips (UDP + TCP + ICMP Echo + unsolicited drop)
  let cliLo := packMacLo clientMac
  let cliHi := packMacHi clientMac
  let gwLo  := packMacLo gwMac
  let gwHi  := packMacHi gwMac
  let wanLo := packMacLo srcMac
  let wanHi := packMacHi srcMac
  -- 1) UDP
  buildTestUdpFrameSlice pkt96 96 lanIpC remoteIp 54322 53
  wrMacSlice pkt96 6 cliLo cliHi
  let (zcUOut, zcUNew) ← natOutboundDma livePa pkt96 4 2 wanLo wanHi gwLo gwHi extWanIp 2000
  let zcUNatP ← pkt96.getU16BE 34
  buildTestUdpFrameSlice pkt96 96 remoteIp extWanIp 53 zcUNatP
  let (zcUIn, zcUPort) ← natInboundDma livePa pkt96 2 extWanIp 2010
  let zcUGotIpC ← pkt96.getU16BE 24
  let zcUGotUC  ← pkt96.getU16BE 40
  let zcUGotMac0 ← pkt96.getU32LE 0
  let zcUGotMac4 ← pkt96.getU16LE 4
  pkt96.setU16BE 24 0
  let zcUExpIpC ← fullInetChecksumSlice pkt96 14 20
  let zcUExpUC  ← fullUdpChecksumSlice pkt96 (96 - 34)
  let zcUdpOk := zcUOut && zcUNew && zcUIn && zcUPort == 4 &&
    zcUGotMac0 == cliLo && zcUGotMac4 == cliHi &&
    zcUGotIpC == zcUExpIpC && zcUGotUC == zcUExpUC
  -- 2) TCP (SYN -> SYN-ACK reverse NAT)
  pkt96.zeroRange 0 96
  wrMacSlice pkt96 6 cliLo cliHi
  pkt96.setU16BE 12 0x0800; pkt96.setU8 14 0x45; pkt96.setU16BE 16 82
  pkt96.setU8 22 64; pkt96.setU8 23 6; pkt96.setU32BE 26 lanIpC; pkt96.setU32BE 30 remoteIp
  pkt96.setU16BE 24 (← fullInetChecksumSlice pkt96 14 20)
  pkt96.setU16BE 34 49152; pkt96.setU16BE 36 443; pkt96.setU8 46 0x50; pkt96.setU8 47 0x02; pkt96.setU16BE 50 0x1234
  let (zcTOut, zcTNew) ← natOutboundDma livePa pkt96 5 2 wanLo wanHi gwLo gwHi extWanIp 2020
  let zcTNatP ← pkt96.getU16BE 34
  pkt96.setU32BE 26 remoteIp; pkt96.setU32BE 30 extWanIp
  pkt96.setU16BE 34 443; pkt96.setU16BE 36 zcTNatP; pkt96.setU8 47 0x12
  let (zcTIn, zcTPort) ← natInboundDma livePa pkt96 2 extWanIp 2030
  let zcTDstIp ← pkt96.getU32BE 30
  let zcTDstP  ← pkt96.getU16BE 36
  let zcTcpOk := zcTOut && zcTNew && zcTIn && zcTPort == 5 && zcTDstIp == lanIpC && zcTDstP == 49152
  -- 3) ICMP Echo Request -> Reply reverse NAT + exact ICMP checksum
  pkt96.zeroRange 0 96
  wrMacSlice pkt96 6 cliLo cliHi
  pkt96.setU16BE 12 0x0800; pkt96.setU8 14 0x45; pkt96.setU16BE 16 82
  pkt96.setU8 22 64; pkt96.setU8 23 1; pkt96.setU32BE 26 lanIpC; pkt96.setU32BE 30 remoteIp
  pkt96.setU16BE 24 (← fullInetChecksumSlice pkt96 14 20)
  pkt96.setU8 34 8; pkt96.setU8 35 0; pkt96.setU16BE 38 0x7777; pkt96.setU16BE 40 1
  pkt96.setU16BE 36 (← fullInetChecksumSlice pkt96 34 (96 - 34))
  let (zcIOut, zcINew) ← natOutboundDma livePa pkt96 6 2 wanLo wanHi gwLo gwHi extWanIp 2040
  let zcINatId ← pkt96.getU16BE 38
  pkt96.setU32BE 26 remoteIp; pkt96.setU32BE 30 extWanIp; pkt96.setU8 34 0; pkt96.setU16BE 36 0
  pkt96.setU16BE 36 (← fullInetChecksumSlice pkt96 34 (96 - 34))
  let (zcIIn, zcIPort) ← natInboundDma livePa pkt96 2 extWanIp 2050
  let zcIGotIc ← pkt96.getU16BE 36
  let zcIGotId ← pkt96.getU16BE 38
  pkt96.setU16BE 36 0
  let zcIExpIc ← fullInetChecksumSlice pkt96 34 (96 - 34)
  let zcIcmpOk := zcIOut && zcINew && zcINatId >= natPortBase && zcIIn && zcIPort == 6 && zcIGotId == 0x7777 && zcIGotIc == zcIExpIc
  -- 4) Unsolicited WAN drop
  buildTestUdpFrameSlice pkt96 96 remoteIp extWanIp 9999 47777
  let (zcDropOk, _) ← natInboundDma livePa pkt96 2 extWanIp 2060

  -- 5) RFC 5382 TCP timeouts (opening 60s, established 2h, closing 30s) + selective per-WAN flush
  let timeoutOk :=
    liveTimeoutMs 6 0 == 60000 &&
    liveTimeoutMs 6 flagSeenEstab == 7200000 &&
    liveTimeoutMs 6 (flagSeenEstab ||| flagSeenFinRst) == 30000 &&
    liveTimeoutMs 17 0 == 120000 &&
    liveTimeoutMs 1 0 == 30000
  flushLiveNatTable dmaBase
  let _ ← lookupOrInsertLiveNat livePa 2 4 extWanIp 6 lanIpC remoteIp 50001 443 0 64 1000 0x02
  let _ ← lookupOrInsertLiveNat livePa 0 4 0x0A000002 6 lanIpC 0x08080808 50002 443 0 64 1000 0x02
  flushLiveNatTableForWan dmaBase 2
  let selectiveFlushOk := (← countWanFlows livePa 2 1010) == 0 && (← countWanFlows livePa 0 1010) == 1
  flushLiveNatTable dmaBase

  -- 6) ICMP Error reverse-NAT (Type 3 Code 4 PMTUD) + exact ICMP checksum + buildIcmpTimeExceeded
  buildTestUdpFrameSlice pkt96 96 lanIpC remoteIp 54444 53
  let pmtudLan ← Hal.readBytes pktPa 96
  let icmpErrOk ← match ← natOutboundFrame livePa pmtudLan 4 2 srcMac gwMac extWanIp 3000 with
    | none => pure false
    | some (wanU, _) => do
      -- Construct WAN ICMP Type 3 Code 4 embedding wanU's IPv4 header + 8 B UDP
      let mut ie := ByteArray.emptyWithCapacity (14 + 20 + 8 + 28)
      for i in [:6] do ie := ie.push (srcMac.get! i)
      for i in [:6] do ie := ie.push (gwMac.get! i)
      ie := (ie.push 0x08).push 0x00
      ie := (ie.push 0x45).push 0x00
      ie := (ie.push 0x00).push 56 -- 20 + 8 + 28
      ie := (((ie.push 0).push 1).push 0).push 0
      ie := (ie.push 64).push 1
      ie := (ie.push 0).push 0
      ie := (((ie.push 1).push 1).push 1).push 1
      ie := (ie.push (extWanIp >>> 24).toUInt8).push ((extWanIp >>> 16) &&& 0xFF).toUInt8
      ie := (ie.push ((extWanIp >>> 8) &&& 0xFF).toUInt8).push (extWanIp &&& 0xFF).toUInt8
      ie := (((ie.push 3).push 4).push 0).push 0 -- Type 3, Code 4 (Frag Needed)
      ie := (((ie.push 0).push 0).push 0x05).push 0xDC -- Next-Hop MTU = 1500
      for i in [:28] do ie := ie.push (wanU.get! (14 + i))
      ie := baSet16Be ie 24 (baInetChecksum ie 14 20)
      ie := baSet16Be ie 36 (baInetChecksum ie 34 36)
      match ← natInboundIcmpError livePa ie 2 extWanIp lookupLan getLanMac 3010 with
      | none => pure false
      | some (outP, outIe) =>
        let gotIc := baRd16Be outIe 36
        let expIc := baInetChecksum (baSet16Be outIe 36 0) 34 36
        let gotEmbIpC := baRd16Be outIe (42 + 10)
        let expEmbIpC := baInetChecksum (baSet16Be outIe (42 + 10) 0) 42 20
        pure (outP == 4 && baRd32Be outIe 30 == lanIpC && baRd32Be outIe (42 + 12) == lanIpC &&
          baRd16Be outIe (42 + 20) == 54444 && gotIc == expIc && gotEmbIpC == expEmbIpC)
  let ttlExOk := match buildIcmpTimeExceeded 0xC0A80201 srcMac pmtudLan with
    | some te => te.get! 34 == 11 && te.get! 35 == 0 && baRd32Be te 30 == lanIpC
    | none => false

  -- 7) Per-destination TCP SYN-retry steering + SYN-ACK suppression + TTL expiry
  flushSteerTables dmaBase
  let s1 := !(← observeOutboundSyn dmaBase lanIpC 0xCB00710A 41000 443 2 1000)
  let s2 := ← observeOutboundSyn dmaBase lanIpC 0xCB00710A 41000 443 2 2200
  let s3 := !(← observeOutboundSyn dmaBase lanIpC 0xCB00710B 41001 443 2 1000)
  observeInboundSynAck dmaBase 0xCB00710B lanIpC 443 41001
  let s4 := !(← observeOutboundSyn dmaBase lanIpC 0xCB00710B 41001 443 2 2200)
  recordDstSteer dmaBase 0xCB00710A 0 60000 2200
  let stHit := match ← lookupSteerWan dmaBase 0xCB007142 3000 with | some 0 => true | _ => false
  let stExp := (← lookupSteerWan dmaBase 0xCB007142 70000).isNone
  flushSteerTables dmaBase
  flushLiveNatTable dmaBase
  let steerOk := s1 && s2 && s3 && s4 && stHit && stExp

  let pass := layoutOk && xlatOk && liveUdpOk && fwBlockOk && zcUdpOk && zcTcpOk && zcIcmpOk &&
    !zcDropOk && timeoutOk && selectiveFlushOk && icmpErrOk && ttlExOk && steerOk
  Hal.serialPuts "X86 Nat44         : "
  Hal.serialPrintln (if pass then "PASS" else "FAIL")
  return pass

end Nat44

end SiloX86
