import SiloNet.Crossbar

/-! # SiloMirage.CrossbarDnsGuest — Isolated EL1 DNS App (VMID 4 / Core 2)

Trapless SPSC burst-polling EL1 guest running continuously on Core 2:
- Reads exclusively from its own Stage-2 mapped `DnsRx` ring (`ringBase + 0x000000`).
- Writes exclusively to its own Stage-2 mapped `DnsTx` ring (`ringBase + 0x024000`).
- Zero HVCs during normal packet processing.
- Normal DNS A-query: replies via `SiloNet.Crossbar.buildDnsAReplyFrame frame 0x0A350001`
  (`10.53.0.1`) and pushes to `DnsTx`.
- Poison DNS query (`txId == 0xDEAD`): calls `xb_trigger_illegal_write (natBase + 0x1000)`
  to provoke a real hardware ARM64 Stage-2 Data Abort (`EC = 0x24`), proving Stage-2 blocks
  cross-guest writes and isolates the fault to VMID 4 only.
- Cleanly exits (`hvcExit 0`) when `rx[offState] == 1` and `DnsRx` is drained. -/

namespace SiloMirage.CrossbarDnsGuest

open SiloNet.Crossbar

@[extern "xb_ring_base"]             opaque ringBase            : BaseIO UInt64
@[extern "xb_nat_base"]              opaque natBase             : BaseIO UInt64
@[extern "xb_rd16"]                  opaque rd16                (off : UInt64) : BaseIO UInt16
@[extern "xb_wr16"]                  opaque wr16                (off : UInt64) (v : UInt16) : BaseIO Unit
@[extern "xb_rd32"]                  opaque rd32                (off : UInt64) : BaseIO UInt32
@[extern "xb_wr32"]                  opaque wr32                (off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "xb_rd64"]                  opaque rd64                (off : UInt64) : BaseIO UInt64
@[extern "xb_wr64"]                  opaque wr64                (off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "xb_read_frame"]            opaque readFrame           (slotOff : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "xb_write_frame"]           opaque writeFrame          (slotOff : UInt64) (frame : @& ByteArray) : BaseIO Unit
@[extern "xb_dmb"]                   opaque dmb                 : BaseIO Unit
@[extern "xb_dcache_civac"]          opaque dcacheCivac         (off len : UInt64) : BaseIO Unit
@[extern "xb_cntpct"]                opaque cntpct              : BaseIO UInt64
@[extern "xb_yield"]                 opaque yield               : BaseIO Unit
@[extern "xb_exit"]                  opaque exit                (code : UInt64) : BaseIO Unit
@[extern "xb_trigger_illegal_write"] opaque triggerIllegalWrite (addr : UInt64) : BaseIO Unit

def rxRingOff : UInt64 := 0x000000
def txRingOff : UInt64 := ringAllocStride.toUInt64 -- 0x024000
def maxBatch  : Nat    := 32
def dnsAnsIp  : UInt32 := 0x0A350001 -- 10.53.0.1
def poisonTxId : UInt16 := 0xDEAD

@[inline] private def slotOffOf (base idx : UInt64) : UInt64 :=
  base + ringHdrBytes.toUInt64 + (idx &&& ringMask.toUInt64) * slotStride.toUInt64

private def isPoisonDnsQuery (frame : @& ByteArray) : Bool :=
  if frame.size < 44 then false
  else if SiloNet.Packet.rd16Be frame 12 != 0x0800 then false
  else
    let verIhl := SiloNet.Packet.byteAt frame 14
    let ihlWords := (verIhl &&& 0x0F).toNat
    if (verIhl >>> 4) != 4 || ihlWords < 5 || SiloNet.Packet.byteAt frame 23 != 17 then false
    else
      let dnsOff := 14 + ihlWords * 4 + 8
      frame.size >= dnsOff + 2 && SiloNet.Packet.rd16Be frame dnsOff == poisonTxId

private partial def waitTxSpace (txHead : UInt64) : BaseIO Unit := do
  dmb
  let txTail ← rd64 (txRingOff + offTail.toUInt64)
  if txHead - txTail < ringSlots.toUInt64 then
    return ()
  waitTxSpace txHead

private def pushTx (txHead : UInt64) (port flags : UInt16) (seq : UInt64) (frame : @& ByteArray) : BaseIO UInt64 := do
  waitTxSpace txHead
  let sOff := slotOffOf txRingOff txHead
  let ts ← cntpct
  let len := frame.size.toUInt32
  wr16 (sOff + slotOffPort.toUInt64)  port
  wr16 (sOff + slotOffFlags.toUInt64) flags
  wr32 (sOff + slotOffLen.toUInt64)   len
  wr64 (sOff + slotOffSeq.toUInt64)   seq
  wr64 (sOff + slotOffTs.toUInt64)    ts
  wr64 (sOff + slotOffTag.toUInt64)   0
  writeFrame (sOff + slotOffData.toUInt64) frame
  return txHead + 1

private partial def processBurst (natPa rxHead rxTail txHead txPkts txBytes : UInt64) (rem : Nat)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  if rem == 0 || rxTail == rxHead then
    return (rxTail, txHead, txPkts, txBytes)
  let sOff  := slotOffOf rxRingOff rxTail
  let port  ← rd16 (sOff + slotOffPort.toUInt64)
  let len0  ← rd32 (sOff + slotOffLen.toUInt64)
  let seq   ← rd64 (sOff + slotOffSeq.toUInt64)
  let len   := if len0 > maxFrameBytes.toUInt32 then maxFrameBytes.toUInt32 else len0
  let frame ← readFrame (sOff + slotOffData.toUInt64) len
  if isPoisonDnsQuery frame then
    -- Flush any pending replies and advance rxTail so post-restart VMID 4 will not re-read the poison query.
    wr64 (txRingOff + offPkts.toUInt64)  txPkts
    wr64 (txRingOff + offBytes.toUInt64) txBytes
    dmb
    wr64 (txRingOff + offHead.toUInt64)  txHead
    wr64 (rxRingOff + offTail.toUInt64)  (rxTail + 1)
    dmb
    dcacheCivac (txRingOff + offHead.toUInt64) 64
    dcacheCivac (rxRingOff + offTail.toUInt64) 64
    -- Attempt cross-guest write into NAT Guest memory: must trigger hardware Stage-2 Data Abort!
    triggerIllegalWrite (natPa + 0x1000)
    -- Fail-closed guard if hardware trap somehow ever resumed here.
    exit 0xBAD0DEAD
    return (rxTail + 1, txHead, txPkts, txBytes)
  let (txHead', txPkts', txBytes') ←
    match buildDnsAReplyFrame frame dnsAnsIp with
    | some rep =>
      let th ← pushTx txHead port flagDnsIntercept seq rep
      pure (th, txPkts + 1, txBytes + rep.size.toUInt64)
    | none =>
      pure (txHead, txPkts, txBytes)
  processBurst natPa rxHead (rxTail + 1) txHead' txPkts' txBytes' (rem - 1)

private partial def pollLoop (natPa rxTail txHead rxPkts txPkts txBytes : UInt64) : BaseIO UInt64 := do
  let rxHead ← rd64 (rxRingOff + offHead.toUInt64)
  if rxHead != rxTail then
    dmb
    let (rxTail', txHead', txPkts', txBytes') ←
      processBurst natPa rxHead rxTail txHead txPkts txBytes maxBatch
    let delta := rxTail' - rxTail
    let rxPkts' := rxPkts + delta
    wr64 (txRingOff + offPkts.toUInt64)  txPkts'
    wr64 (txRingOff + offBytes.toUInt64) txBytes'
    dmb
    wr64 (txRingOff + offHead.toUInt64)  txHead'
    wr64 (rxRingOff + offPkts.toUInt64)  rxPkts'
    wr64 (rxRingOff + offTail.toUInt64)  rxTail'
    dmb
    dcacheCivac (txRingOff + offHead.toUInt64) 64
    dcacheCivac (rxRingOff + offTail.toUInt64) 64
    pollLoop natPa rxTail' txHead' rxPkts' txPkts' txBytes'
  else
    dmb
    let st ← rd64 (rxRingOff + offState.toUInt64)
    if st == 1 then
      dmb
      wr64 (txRingOff + offState.toUInt64) 1
      dcacheCivac (txRingOff + offState.toUInt64) 64
      return 0
    pollLoop natPa rxTail txHead rxPkts txPkts txBytes

@[export silo_xb_dns_guest_main]
def main : BaseIO UInt64 := do
  let rb ← ringBase
  if rb == 0 then return 1
  let natPa ← natBase
  wr32 (txRingOff + offMagic.toUInt64) ringMagic
  wr64 (txRingOff + offState.toUInt64) 0
  dmb
  let rxTail ← rd64 (rxRingOff + offTail.toUInt64)
  let txHead ← rd64 (txRingOff + offHead.toUInt64)
  pollLoop natPa rxTail txHead 0 0 0

end SiloMirage.CrossbarDnsGuest
