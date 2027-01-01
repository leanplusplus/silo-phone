import SiloNet.Crossbar

/-! # SiloMirage.CrossbarNatGuest — Isolated EL1 NAT + Fail-Open DNS Stub App (VMID 2 / Core 1)

Trapless SPSC burst-polling EL1 guest running continuously on Core 1:
- Reads exclusively from its own Stage-2 mapped `NatRx` ring (`ringBase + 0x000000`).
- Writes exclusively to its own Stage-2 mapped `NatTx` ring (`ringBase + 0x024000`).
- Batches up to 32 frames per pass with **zero HVCs** during packet processing.
- Normal frames (`flags == 0`): runs `SiloNet.Crossbar.natRewriteUdpFrame` with WAN IP
  `203.0.113.10` (`0xCB00710A`).
- Fail-open DNS frames (`(flags &&& flagFailOpen) != 0`): runs
  `SiloNet.Crossbar.buildDnsAReplyFrame frame 0x0A350063` (`10.53.0.99`).
- Cleanly exits (`hvcExit 0`) when `rx[offState] == 1` and `NatRx` is drained. -/

namespace SiloMirage.CrossbarNatGuest

open SiloNet.Crossbar

@[extern "xb_ring_base"]    opaque ringBase   : BaseIO UInt64
@[extern "xb_arg0"]         opaque arg0       : BaseIO UInt64
@[extern "xb_rd16"]         opaque rd16       (off : UInt64) : BaseIO UInt16
@[extern "xb_wr16"]         opaque wr16       (off : UInt64) (v : UInt16) : BaseIO Unit
@[extern "xb_rd32"]         opaque rd32       (off : UInt64) : BaseIO UInt32
@[extern "xb_wr32"]         opaque wr32       (off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "xb_rd64"]         opaque rd64       (off : UInt64) : BaseIO UInt64
@[extern "xb_wr64"]         opaque wr64       (off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "xb_read_frame"]   opaque readFrame  (slotOff : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "xb_write_frame"]  opaque writeFrame (slotOff : UInt64) (frame : @& ByteArray) : BaseIO Unit
@[extern "xb_dmb"]          opaque dmb        : BaseIO Unit
@[extern "xb_dcache_civac"] opaque dcacheCivac (off len : UInt64) : BaseIO Unit
@[extern "xb_cntpct"]       opaque cntpct     : BaseIO UInt64
@[extern "xb_yield"]        opaque yield      : BaseIO Unit
@[extern "xb_exit"]         opaque exit       (code : UInt64) : BaseIO Unit

def rxRingOff : UInt64 := 0x000000
def txRingOff : UInt64 := ringAllocStride.toUInt64 -- 0x024000
def maxBatch  : Nat    := 32
def wanIp     : UInt32 := 0xCB00710A -- 203.0.113.10
def failOpenIp : UInt32 := 0x0A350063 -- 10.53.0.99

@[inline] private def slotOffOf (base idx : UInt64) : UInt64 :=
  base + ringHdrBytes.toUInt64 + (idx &&& ringMask.toUInt64) * slotStride.toUInt64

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

private partial def processBurst (rxHead rxTail txHead txPkts txBytes : UInt64) (rem : Nat)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  if rem == 0 || rxTail == rxHead then
    return (rxTail, txHead, txPkts, txBytes)
  let sOff := slotOffOf rxRingOff rxTail
  let port  ← rd16 (sOff + slotOffPort.toUInt64)
  let flags ← rd16 (sOff + slotOffFlags.toUInt64)
  let len0  ← rd32 (sOff + slotOffLen.toUInt64)
  let seq   ← rd64 (sOff + slotOffSeq.toUInt64)
  let len   := if len0 > maxFrameBytes.toUInt32 then maxFrameBytes.toUInt32 else len0
  let frame ← readFrame (sOff + slotOffData.toUInt64) len
  let (txHead', txPkts', txBytes') ←
    if (flags &&& flagFailOpen) != 0 then
      match buildDnsAReplyFrame frame failOpenIp with
      | some rep =>
        let th ← pushTx txHead port flagFailOpen seq rep
        pure (th, txPkts + 1, txBytes + rep.size.toUInt64)
      | none =>
        pure (txHead, txPkts, txBytes)
    else
      let extPort : UInt16 := (40000 + (seq &&& 0x3FFF)).toUInt16
      let outFrame := natRewriteUdpFrame frame wanIp extPort
      let th ← pushTx txHead port 0 seq outFrame
      pure (th, txPkts + 1, txBytes + outFrame.size.toUInt64)
  processBurst rxHead (rxTail + 1) txHead' txPkts' txBytes' (rem - 1)

private partial def pollLoop (rxTail txHead rxPkts rxBytes txPkts txBytes : UInt64) : BaseIO UInt64 := do
  let rxHead ← rd64 (rxRingOff + offHead.toUInt64)
  if rxHead != rxTail then
    dmb
    let (rxTail', txHead', txPkts', txBytes') ←
      processBurst rxHead rxTail txHead txPkts txBytes maxBatch
    let delta := rxTail' - rxTail
    let rxPkts' := rxPkts + delta
    -- Publish TX frames and RX consumer tail once per burst (zero HVCs).
    wr64 (txRingOff + offPkts.toUInt64)  txPkts'
    wr64 (txRingOff + offBytes.toUInt64) txBytes'
    dmb
    wr64 (txRingOff + offHead.toUInt64)  txHead'
    wr64 (rxRingOff + offPkts.toUInt64)  rxPkts'
    wr64 (rxRingOff + offTail.toUInt64)  rxTail'
    dmb
    dcacheCivac (txRingOff + offHead.toUInt64) 64
    dcacheCivac (rxRingOff + offTail.toUInt64) 64
    pollLoop rxTail' txHead' rxPkts' rxBytes txPkts' txBytes'
  else
    dmb
    let st ← rd64 (rxRingOff + offState.toUInt64)
    if st == 1 then
      dmb
      wr64 (txRingOff + offState.toUInt64) 1
      dcacheCivac (txRingOff + offState.toUInt64) 64
      return 0
    pollLoop rxTail txHead rxPkts rxBytes txPkts txBytes

@[export silo_xb_nat_guest_main]
def main : BaseIO UInt64 := do
  let rb ← ringBase
  if rb == 0 then return 1
  -- Ensure both rings are live and visible before polling.
  wr32 (txRingOff + offMagic.toUInt64) ringMagic
  wr64 (txRingOff + offState.toUInt64) 0
  dmb
  let rxTail ← rd64 (rxRingOff + offTail.toUInt64)
  let txHead ← rd64 (txRingOff + offHead.toUInt64)
  pollLoop rxTail txHead 0 0 0 0

end SiloMirage.CrossbarNatGuest
