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

def natTableOffset  : UInt64 := 0x00D00000
def scratchOffset   : UInt64 := 0x00D10000
def routerNatOffset : UInt64 := 0x00D30000
def liveEntrySize   : UInt64 := 48
def liveTableSlots  : UInt32 := 1024
def liveTableMask   : UInt32 := 1023
def liveTableBytes  : UInt64 := 1024 * 48 -- 48 KiB
def tableSlots      : UInt32 := 1024
def tableMask       : UInt32 := 1023
def entrySize       : UInt64 := 32
def tableBytes      : UInt64 := 1024 * 32 -- 32 KiB
def maxProbes       : Nat    := 8
def natPortBase     : UInt16 := 40000

@[inline] def tablePa (dmaBase : UInt64) : UInt64 := dmaBase + natTableOffset
@[inline] def scratchPa (dmaBase : UInt64) : UInt64 := dmaBase + scratchOffset
@[inline] def liveTablePa (dmaBase : UInt64) : UInt64 := dmaBase + routerNatOffset

/-! ## 1. Packed MAC & Linear DMA Slot Helpers -/

@[inline] def packMac48 (mac : @& ByteArray) : UInt64 :=
  IntelNic.mac48OfBytes mac 0

@[inline] def wrMac48Slice (pkt : @& MutByteSlice) (off : UInt32) (mac48 : UInt64) : BaseIO Unit := do
  pkt.setU32LE off mac48.toUInt32
  pkt.setU16LE (off + 4) ((mac48 >>> 32) &&& 0xFFFF).toUInt16

@[inline] private def packMacLo (mac : @& ByteArray) : UInt32 :=
  if mac.size >= 6 then
    (mac.get! 0).toUInt32 ||| ((mac.get! 1).toUInt32 <<< 8) |||
    ((mac.get! 2).toUInt32 <<< 16) ||| ((mac.get! 3).toUInt32 <<< 24)
  else 0

@[inline] private def packMacHi (mac : @& ByteArray) : UInt16 :=
  if mac.size >= 6 then
    (mac.get! 4).toUInt16 ||| ((mac.get! 5).toUInt16 <<< 8)
  else 0

@[inline] private def wrMacSlice (pkt : @& MutByteSlice) (off : UInt32) (lo : UInt32) (hi : UInt16) : BaseIO Unit := do
  pkt.setU32LE off lo
  pkt.setU16LE (off + 4) hi

@[inline] private def takeRxSlot (rxSlotPa : UInt64) : BaseIO (@* DmaBuf) := do
  let pa ← Hal.rd64 rxSlotPa
  DmaBuf.fromPa pa

@[inline] private def refillRxSlot (rxSlotPa rdPa : UInt64) (buf : @* DmaBuf) : BaseIO Unit := do
  let pa := DmaBuf.intoPa buf
  Hal.wr64 rxSlotPa pa
  Hal.wr64 (rdPa + 0) pa
  Hal.wr64 (rdPa + 8) 0

@[inline] private def swapTxSlot (txSlotPa tdPa : UInt64) (pktLen : UInt32)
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

def lookupOrInsertLiveNat (tblPa : UInt64) (wanPort lanPort : UInt8) (wanIp : UInt32)
    (proto : UInt8) (origSrcIp origDstIp : UInt32) (origSrcPort origDstPort : UInt16)
    (pktBytes nowMs : UInt64) : BaseIO (UInt16 × Bool) := do
  let baseIdx := hashTuple proto origSrcIp origDstIp origSrcPort origDstPort
  let keyPorts : UInt32 := (origSrcPort.toUInt32 <<< 16) ||| origDstPort.toUInt32
  let wpBits : UInt32 := (wanPort.toUInt32 &&& 0x7) <<< 4
  let mut hasFree : Bool := false
  let mut freeSlot : UInt32 := baseIdx
  let mut i : UInt32 := 0
  while i < maxProbes.toUInt32 do
    let idx := (baseIdx + i) &&& liveTableMask
    let ePa := tblPa + idx.toUInt64 * liveEntrySize
    let metaW ← Hal.rd32 ePa
    if (metaW &&& 1) == 0 then
      if !hasFree then
        hasFree := true
        freeSlot := idx
    else
      let eProto := ((metaW >>> 8) &&& 0xFF).toUInt8
      let eWp := (metaW >>> 4) &&& 0x7
      let eLast ← Hal.rd64 (ePa + 16)
      let expired := nowMs >= eLast && (nowMs - eLast) > liveTimeoutMs eProto
      if expired then
        if !hasFree then
          hasFree := true
          freeSlot := idx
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
  let targetIdx := freeSlot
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

def lookupReverseLiveNat (tblPa : UInt64) (wanPort : UInt8) (wanIp : UInt32)
    (proto : UInt8) (natPort : UInt16) (remoteIp : UInt32) (remotePort : UInt16)
    (pktBytes nowMs : UInt64) : BaseIO (Option (UInt32 × UInt16 × UInt8)) := do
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
  let eLanPort := (← Hal.rd32 (ePa + 44)).toUInt8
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

/-- Zero-allocation in-place outbound LAN -> WAN stateful NAT44 (TCP, UDP, ICMP Echo Request)
    over `MutByteSlice` with exact RFC 1624 incremental checksums.
    Returns unboxed `some (isNewFlow, isTcpSyn)` on translation, or `none` when unroutable. -/
def translateLiveOutboundDma (tblPa : UInt64) (pkt : @& MutByteSlice)
    (lanPort wanPort : UInt8) (wanSrcMac48 gwDstMac48 : UInt64) (wanIp : UInt32) (nowMs : UInt64)
    : BaseIO (Option (Bool × Bool)) := do
  let pktLen := pkt.size
  if pktLen < 42 then return none
  if (← pkt.getU16BE 12) != 0x0800 then return none
  let ihl : UInt32 := ((← pkt.getU8 14) &&& 0x0F).toUInt32 * 4
  if ihl < 20 || pktLen < 14 + ihl + 8 then return none
  let oldTtlWord ← pkt.getU16BE 22
  let ttl := (oldTtlWord >>> 8).toUInt8
  if ttl <= 1 then return none
  let proto := (oldTtlWord &&& 0xFF).toUInt8
  let l4Off : UInt32 := 14 + ihl
  if proto == 6 && pktLen < l4Off + 20 then return none
  if proto != 6 && proto != 17 && proto != 1 then return none
  if proto == 1 && (← pkt.getU8 l4Off) != 8 then return none -- ICMP Echo Request only

  let origSrcIp ← pkt.getU32BE 26
  let origDstIp ← pkt.getU32BE 30
  let origSrcP : UInt16 ← if proto == 1 then pkt.getU16BE (l4Off + 4) else pkt.getU16BE l4Off
  let origDstP : UInt16 ← if proto == 1 then pure 0 else pkt.getU16BE (l4Off + 2)
  let isTcpSyn : Bool ←
    if proto == 6 then pure (((← pkt.getU8 (l4Off + 13)) &&& 0x12) == 0x02)
    else pure false

  let (natPort, isNew) ← lookupOrInsertLiveNat tblPa wanPort lanPort wanIp
    proto origSrcIp origDstIp origSrcP origDstP pktLen.toUInt64 nowMs

  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum ← pkt.getU16BE 24
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord
  ipCsum := csumUpdate32 ipCsum origSrcIp wanIp

  wrMac48Slice pkt 0 gwDstMac48
  wrMac48Slice pkt 6 wanSrcMac48
  pkt.setU16BE 22 newTtlWord
  pkt.setU16BE 24 ipCsum
  pkt.setU32BE 26 wanIp

  if proto == 6 then
    pkt.setU16BE l4Off natPort
    let mut tCsum ← pkt.getU16BE (l4Off + 16)
    tCsum := csumUpdate32 tCsum origSrcIp wanIp
    tCsum := csumUpdate16 tCsum origSrcP natPort
    pkt.setU16BE (l4Off + 16) tCsum
  else if proto == 17 then
    pkt.setU16BE l4Off natPort
    let oldUdpC ← pkt.getU16BE (l4Off + 6)
    if oldUdpC != 0 then
      let mut uCsum := csumUpdateUdp32 oldUdpC origSrcIp wanIp
      uCsum := csumUpdateUdp16 uCsum origSrcP natPort
      pkt.setU16BE (l4Off + 6) uCsum
  else
    pkt.setU16BE (l4Off + 4) natPort
    let oldIc ← pkt.getU16BE (l4Off + 2)
    pkt.setU16BE (l4Off + 2) (csumUpdate16 oldIc origSrcP natPort)

  return some (isNew, isTcpSyn)

/-- Pure-scalar reverse-NAT44 match record (6 scalar leaves; `Option LiveInboundMatch` unboxes with 0 allocs!). -/
structure LiveInboundMatch where
  origSrcIp     : UInt32
  origSrcPort   : UInt16
  natPort       : UInt16
  storedLanPort : UInt8
  proto         : UInt8
  l4Off         : UInt32
  isTcpSynAck   : Bool
  deriving Inhabited

/-- Zero-allocation inbound WAN -> LAN reverse-NAT44 + stateful firewall lookup over `MutByteSlice`.
    Returns `none` for any unsolicited packet that does not match an active outbound flow. -/
def lookupLiveInboundDma (tblPa : UInt64) (pkt : @& MutByteSlice)
    (wanPort : UInt8) (wanIp : UInt32) (nowMs : UInt64)
    : BaseIO (Option LiveInboundMatch) := do
  let pktLen := pkt.size
  if pktLen < 42 then return none
  if (← pkt.getU16BE 12) != 0x0800 then return none
  let ihl : UInt32 := ((← pkt.getU8 14) &&& 0x0F).toUInt32 * 4
  if ihl < 20 || pktLen < 14 + ihl + 8 then return none
  let oldTtlWord ← pkt.getU16BE 22
  let ttl := (oldTtlWord >>> 8).toUInt8
  if ttl <= 1 then return none
  let proto := (oldTtlWord &&& 0xFF).toUInt8
  if (← pkt.getU32BE 30) != wanIp then return none
  let l4Off : UInt32 := 14 + ihl
  if proto == 6 && pktLen < l4Off + 20 then return none
  if proto != 6 && proto != 17 && proto != 1 then return none
  if proto == 1 && (← pkt.getU8 l4Off) != 0 then return none -- ICMP Echo Reply only

  let remoteIp ← pkt.getU32BE 26
  let remotePort : UInt16 ← if proto == 1 then pure 0 else pkt.getU16BE l4Off
  let natPort : UInt16 ← if proto == 1 then pkt.getU16BE (l4Off + 4) else pkt.getU16BE (l4Off + 2)
  let isSynAck : Bool ←
    if proto == 6 then pure (((← pkt.getU8 (l4Off + 13)) &&& 0x12) == 0x12)
    else pure false

  match ← lookupReverseLiveNat tblPa wanPort wanIp proto natPort remoteIp remotePort pktLen.toUInt64 nowMs with
  | none => return none
  | some (origSrcIp, origSrcPort, storedLanPort) =>
    return some {
      origSrcIp := origSrcIp
      origSrcPort := origSrcPort
      natPort := natPort
      storedLanPort := storedLanPort
      proto := proto
      l4Off := l4Off
      isTcpSynAck := isSynAck }

/-- Applies a matched reverse-NAT44 translation in-place on `pkt` with exact RFC 1624 checksums (0 allocs!). -/
def applyLiveInboundDma (pkt : @& MutByteSlice) (m : LiveInboundMatch)
    (wanIp : UInt32) (lanSrcMac48 clientMac48 : UInt64) : BaseIO Unit := do
  let oldTtlWord ← pkt.getU16BE 22
  let newTtlWord : UInt16 := oldTtlWord - 0x0100
  let mut ipCsum ← pkt.getU16BE 24
  ipCsum := csumUpdate16 ipCsum oldTtlWord newTtlWord
  ipCsum := csumUpdate32 ipCsum wanIp m.origSrcIp

  wrMac48Slice pkt 0 clientMac48
  wrMac48Slice pkt 6 lanSrcMac48
  pkt.setU16BE 22 newTtlWord
  pkt.setU16BE 24 ipCsum
  pkt.setU32BE 30 m.origSrcIp

  if m.proto == 6 then
    pkt.setU16BE (m.l4Off + 2) m.origSrcPort
    let mut tCsum ← pkt.getU16BE (m.l4Off + 16)
    tCsum := csumUpdate32 tCsum wanIp m.origSrcIp
    tCsum := csumUpdate16 tCsum m.natPort m.origSrcPort
    pkt.setU16BE (m.l4Off + 16) tCsum
  else if m.proto == 17 then
    pkt.setU16BE (m.l4Off + 2) m.origSrcPort
    let oldUdpC ← pkt.getU16BE (m.l4Off + 6)
    if oldUdpC != 0 then
      let mut uCsum := csumUpdateUdp32 oldUdpC wanIp m.origSrcIp
      uCsum := csumUpdateUdp16 uCsum m.natPort m.origSrcPort
      pkt.setU16BE (m.l4Off + 6) uCsum
  else
    pkt.setU16BE (m.l4Off + 4) m.origSrcPort
    let oldIc ← pkt.getU16BE (m.l4Off + 2)
    pkt.setU16BE (m.l4Off + 2) (csumUpdate16 oldIc m.natPort m.origSrcPort)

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
    natTableOffset >= 0x00D00000 &&
    natTableOffset + tableBytes <= scratchOffset &&
    scratchOffset + 2048 <= IntelNic.fdbOffset &&
    IntelNic.fdbOffset + IntelNic.fdbBytes <= routerNatOffset &&
    routerNatOffset + liveTableBytes <= 16 * 1024 * 1024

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
  -- Live bidirectional in-place MutByteSlice NAT44 round-trip (UDP + unsolicited firewall drop)
  let livePa := liveTablePa dmaBase
  flushLiveNatTable dmaBase
  let clientMac48 := packMac48 (ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01])
  let gwMac48     := packMac48 (ByteArray.mk #[0x11, 0x22, 0x33, 0x44, 0x55, 0x66])
  let srcMac48    := packMac48 srcMac
  let lanIpC      : UInt32 := 0xC0A84D64 -- 192.168.77.100
  let extWanIp    : UInt32 := 0xC0A802D8 -- 192.168.2.216
  let remoteIp    : UInt32 := 0x01010101 -- 1.1.1.1
  let pkt96 := MutByteSlice.fromRawAddr pktPa 96
  buildTestUdpFrameSlice pkt96 96 lanIpC remoteIp 54321 53
  let liveUdpOk ← match ← translateLiveOutboundDma livePa pkt96 4 2 srcMac48 gwMac48 extWanIp 1000 with
    | none => pure false
    | some (isNewF, isSynF) => do
      let natP ← pkt96.getU16BE 34
      -- Build synthetic reply from remoteIp:53 -> extWanIp:natP directly in pkt96
      buildTestUdpFrameSlice pkt96 96 remoteIp extWanIp 53 natP
      match ← lookupLiveInboundDma livePa pkt96 2 extWanIp 1010 with
      | none => pure false
      | some m =>
        applyLiveInboundDma pkt96 m extWanIp srcMac48 clientMac48
        let restoredDstIp ← pkt96.getU32BE 30
        let restoredDstP  ← pkt96.getU16BE 36
        let gotIpC ← pkt96.getU16BE 24
        let gotUC ← pkt96.getU16BE 40
        pkt96.setU16BE 24 0
        let expIpC ← fullInetChecksumSlice pkt96 14 20
        let expUC ← fullUdpChecksumSlice pkt96 (96 - 34)
        pure (isNewF && !isSynF && m.storedLanPort == 4 &&
          restoredDstIp == lanIpC &&
          restoredDstP == 54321 &&
          gotIpC == expIpC && gotUC == expUC)
  -- Unsolicited WAN UDP packet must be blocked (return none)
  buildTestUdpFrameSlice pkt96 96 remoteIp extWanIp 9999 40999
  let fwBlockOk := (← lookupLiveInboundDma livePa pkt96 2 extWanIp 1020).isNone
  flushLiveNatTable dmaBase

  let pass := layoutOk && xlatOk && liveUdpOk && fwBlockOk
  Hal.serialPuts "X86 Nat44         : "
  Hal.serialPrintln (if pass then "PASS" else "FAIL")
  return pass

end Nat44

end SiloX86
