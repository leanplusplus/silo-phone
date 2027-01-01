import SiloNet.Crossbar
import SiloApps.DnsApp

/-! # SiloX86.Ring3Guests — Pure-Lean 4 x86_64 Ring-3 Crossbar Guest Apps

Standalone SysV-ELF Ring-3 guests running on AP cores under strict per-app
`CR3`/PCID + 4 KiB W^X sandboxes:
- **App 1 (`dnsMain`, Core 1)**: Trapless SPSC poll on `DnsRx`/`DnsTx` running the real
  isolated `SiloApps.DnsApp` (`silo.net.dns` v1.0.0) state machine (local DHCP `*.lan`
  leases, blocklist NXDOMAIN + `0.0.0.0` sinkhole, bounded 64-entry cache). Poison query
  `txId == 0xDEAD` attempts an illegal write to the Core 0 supervisor-only NAT sentinel
  address (passed in `RSI`), provoking a real x86 hardware `#PF` (vector 14).
- **App 2 (`monMain`, Core 2)**: Trapless SPSC poll on `MonRx`/`MonTx`. Echoes
  and aggregates telemetry snapshots from Core 0 (`uptime_measure` model) with
  monotonic counter & RDTSC timestamp.

Both apps exit cleanly via `INT 0x80` (`rdi = 0`) when `rx[offState] == 1` and
their RX ring is drained. Zero host function calls. -/

namespace SiloX86.Ring3Guests

open SiloNet.Crossbar
open SiloApps.DnsApp

@[extern "x86_r3g_ring_base"]             opaque ringBase            : BaseIO UInt64
@[extern "x86_r3g_sentinel"]              opaque natSentinel         : BaseIO UInt64
@[extern "x86_r3g_rd16"]                  opaque rd16                (off : UInt64) : BaseIO UInt16
@[extern "x86_r3g_wr16"]                  opaque wr16                (off : UInt64) (v : UInt16) : BaseIO Unit
@[extern "x86_r3g_rd32"]                  opaque rd32                (off : UInt64) : BaseIO UInt32
@[extern "x86_r3g_wr32"]                  opaque wr32                (off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "x86_r3g_rd64"]                  opaque rd64                (off : UInt64) : BaseIO UInt64
@[extern "x86_r3g_wr64"]                  opaque wr64                (off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "x86_r3g_read_frame"]            opaque readFrame           (slotOff : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "x86_r3g_write_frame"]           opaque writeFrame          (slotOff : UInt64) (frame : @& ByteArray) : BaseIO Unit
@[extern "x86_r3g_mfence"]                opaque mfence              : BaseIO Unit
@[extern "x86_r3g_pause"]                 opaque pause               : BaseIO Unit
@[extern "x86_r3g_rdtsc"]                 opaque rdtsc               : BaseIO UInt64
@[extern "x86_r3g_exit"]                  opaque exit                (code : UInt64) : BaseIO Unit
@[extern "x86_r3g_trigger_illegal_write"] opaque triggerIllegalWrite (addr : UInt64) : BaseIO Unit

def rxRingOff  : UInt64 := 0x000000
def txRingOff  : UInt64 := ringAllocStride.toUInt64 -- 0x024000
def maxBatch   : Nat    := 32
def dnsAnsIp   : UInt32 := 0x0A350001 -- 10.53.0.1
def umbrelIp   : UInt32 := 0xC0A84D14 -- 192.168.77.20
def torGwIp    : UInt32 := 0xC0A84D15 -- 192.168.77.21
def cachedIp   : UInt32 := 0x0A35002A -- 10.53.0.42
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
  mfence
  let txTail ← rd64 (txRingOff + offTail.toUInt64)
  if txHead - txTail < ringSlots.toUInt64 then
    return ()
  pause
  waitTxSpace txHead

private def pushTx (txHead : UInt64) (port flags : UInt16) (seq tag : UInt64) (frame : @& ByteArray)
    : BaseIO UInt64 := do
  waitTxSpace txHead
  let sOff := slotOffOf txRingOff txHead
  let ts ← rdtsc
  let len := frame.size.toUInt32
  wr16 (sOff + slotOffPort.toUInt64)  port
  wr16 (sOff + slotOffFlags.toUInt64) flags
  wr32 (sOff + slotOffLen.toUInt64)   len
  wr64 (sOff + slotOffSeq.toUInt64)   seq
  wr64 (sOff + slotOffTs.toUInt64)    ts
  wr64 (sOff + slotOffTag.toUInt64)   tag
  writeFrame (sOff + slotOffData.toUInt64) frame
  return txHead + 1

/-! ## App 1: Isolated Ring-3 `SiloApps.DnsApp` Guest (Core 1) -/

/-- Builds initial isolated `DnsAppState` with local `.lan` leases, blocklist & seeded cache. -/
private def initRing3DnsState : DnsAppState :=
  let base : DnsAppState := {
    leases := #[
      { hostname := "router", ip := dnsAnsIp, expiresMs := 0, active := true },
      { hostname := "restarted", ip := dnsAnsIp, expiresMs := 0, active := true },
      { hostname := "umbrel", ip := umbrelIp, expiresMs := 0, active := true },
      { hostname := "winnow-tor-gateway", ip := torGwIp, expiresMs := 0, active := true }
    ]
    blocklist := #[
      { domain := "ads.tracker.example", mode := .nxdomain, matchSuffix := true },
      { domain := "sink.vendor.test", mode := .sinkholeZero, matchSuffix := false }
    ]
  }
  let qSeed := buildDnsQueryA 0x0001 "cached.silo.test"
  let qKey := makeQuestionKey "cached.silo.test" 1 1
  let respSeed := buildDnsReplyA qSeed qSeed.size cachedIp 120 false
  storeCache base qKey respSeed 120 0

private partial def dnsProcessBurst (sentinelPa rxHead rxTail txHead txPkts txBytes : UInt64)
    (dnsSt : DnsAppState) (rem : Nat)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64 × DnsAppState) := do
  if rem == 0 || rxTail == rxHead then
    return (rxTail, txHead, txPkts, txBytes, dnsSt)
  let sOff  := slotOffOf rxRingOff rxTail
  let port  ← rd16 (sOff + slotOffPort.toUInt64)
  let len0  ← rd32 (sOff + slotOffLen.toUInt64)
  let seq   ← rd64 (sOff + slotOffSeq.toUInt64)
  let len   := if len0 > maxFrameBytes.toUInt32 then maxFrameBytes.toUInt32 else len0
  let frame ← readFrame (sOff + slotOffData.toUInt64) len
  if isPoisonDnsQuery frame then
    -- Flush pending replies and advance rxTail so post-restart App 1 won't re-read the poison query.
    wr64 (txRingOff + offPkts.toUInt64)  txPkts
    wr64 (txRingOff + offBytes.toUInt64) txBytes
    mfence
    wr64 (txRingOff + offHead.toUInt64)  txHead
    wr64 (rxRingOff + offTail.toUInt64)  (rxTail + 1)
    mfence
    -- Attempt illegal write to supervisor-only Core 0 NAT sentinel -> real x86 hardware #PF (vec 14)!
    triggerIllegalWrite sentinelPa
    -- Fail-closed guard if execution somehow resumed.
    exit 0xBAD0DEAD
    return (rxTail + 1, txHead, txPkts, txBytes, dnsSt)
  let (dnsSt', outcome) := handleCrossbarFrame dnsSt frame 1000
  let (txHead', txPkts', txBytes') ←
    match outcome with
    | .replyFrame rep =>
      let th ← pushTx txHead port flagDnsIntercept seq 0 rep
      pure (th, txPkts + 1, txBytes + rep.size.toUInt64)
    | _ =>
      pure (txHead, txPkts, txBytes)
  dnsProcessBurst sentinelPa rxHead (rxTail + 1) txHead' txPkts' txBytes' dnsSt' (rem - 1)

private partial def dnsPollLoop (sentinelPa rxTail txHead rxPkts txPkts txBytes : UInt64)
    (dnsSt : DnsAppState) : BaseIO UInt64 := do
  let rxHead ← rd64 (rxRingOff + offHead.toUInt64)
  if rxHead != rxTail then
    mfence
    let (rxTail', txHead', txPkts', txBytes', dnsSt') ←
      dnsProcessBurst sentinelPa rxHead rxTail txHead txPkts txBytes dnsSt maxBatch
    let delta := rxTail' - rxTail
    let rxPkts' := rxPkts + delta
    wr64 (txRingOff + offPkts.toUInt64)  txPkts'
    wr64 (txRingOff + offBytes.toUInt64) txBytes'
    mfence
    wr64 (txRingOff + offHead.toUInt64)  txHead'
    wr64 (rxRingOff + offPkts.toUInt64)  rxPkts'
    wr64 (rxRingOff + offTail.toUInt64)  rxTail'
    mfence
    dnsPollLoop sentinelPa rxTail' txHead' rxPkts' txPkts' txBytes' dnsSt'
  else
    mfence
    let st ← rd64 (rxRingOff + offState.toUInt64)
    if st == 1 then
      mfence
      wr64 (txRingOff + offState.toUInt64) 1
      mfence
      return 0
    pause
    dnsPollLoop sentinelPa rxTail txHead rxPkts txPkts txBytes dnsSt

@[export silo_x86_r3_dns_main]
def dnsMain : BaseIO UInt64 := do
  let rb ← ringBase
  if rb == 0 then return 1
  let sentinelPa ← natSentinel
  wr32 (txRingOff + offMagic.toUInt64) ringMagic
  wr64 (txRingOff + offState.toUInt64) 0
  mfence
  let rxTail ← rd64 (rxRingOff + offTail.toUInt64)
  let txHead ← rd64 (txRingOff + offHead.toUInt64)
  dnsPollLoop sentinelPa rxTail txHead 0 0 0 initRing3DnsState

/-! ## App 2: Isolated Ring-3 Telemetry / `uptime_measure` Guest (Core 2) -/

private def setU32Be (b : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let b := if h : off < b.size     then b.set off     (v >>> 24).toUInt8 h else b
  let b := if h : off + 1 < b.size then b.set (off+1) ((v >>> 16) &&& 0xFF).toUInt8 h else b
  let b := if h : off + 2 < b.size then b.set (off+2) ((v >>> 8) &&& 0xFF).toUInt8 h else b
  if h : off + 3 < b.size          then b.set (off+3) (v &&& 0xFF).toUInt8 h else b

private partial def monProcessBurst (rxHead rxTail txHead txPkts txBytes : UInt64) (rem : Nat)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  if rem == 0 || rxTail == rxHead then
    return (rxTail, txHead, txPkts, txBytes)
  let sOff  := slotOffOf rxRingOff rxTail
  let port  ← rd16 (sOff + slotOffPort.toUInt64)
  let len0  ← rd32 (sOff + slotOffLen.toUInt64)
  let seq   ← rd64 (sOff + slotOffSeq.toUInt64)
  let tag   ← rd64 (sOff + slotOffTag.toUInt64)
  let len   := if len0 > maxFrameBytes.toUInt32 then maxFrameBytes.toUInt32 else len0
  let frame ← readFrame (sOff + slotOffData.toUInt64) len
  let newCnt := txPkts + 1
  -- Stamp aggregated telemetry count + ACK tag into payload (preserving frame bounds).
  let rep := if frame.size >= 16 then
      let f1 := setU32Be frame 0 0x4D4F4E52 -- "MONR"
      let f2 := setU32Be f1 4 newCnt.toUInt32
      setU32Be f2 8 (seq.toUInt32 ^^^ 0x55AA55AA)
    else
      frame
  let th ← pushTx txHead port flagWanTagged seq (tag + newCnt) rep
  monProcessBurst rxHead (rxTail + 1) th newCnt (txBytes + rep.size.toUInt64) (rem - 1)

private partial def monPollLoop (rxTail txHead rxPkts txPkts txBytes : UInt64) : BaseIO UInt64 := do
  let rxHead ← rd64 (rxRingOff + offHead.toUInt64)
  if rxHead != rxTail then
    mfence
    let (rxTail', txHead', txPkts', txBytes') ←
      monProcessBurst rxHead rxTail txHead txPkts txBytes maxBatch
    let delta := rxTail' - rxTail
    let rxPkts' := rxPkts + delta
    wr64 (txRingOff + offPkts.toUInt64)  txPkts'
    wr64 (txRingOff + offBytes.toUInt64) txBytes'
    mfence
    wr64 (txRingOff + offHead.toUInt64)  txHead'
    wr64 (rxRingOff + offPkts.toUInt64)  rxPkts'
    wr64 (rxRingOff + offTail.toUInt64)  rxTail'
    mfence
    monPollLoop rxTail' txHead' rxPkts' txPkts' txBytes'
  else
    mfence
    let st ← rd64 (rxRingOff + offState.toUInt64)
    if st == 1 then
      mfence
      wr64 (txRingOff + offState.toUInt64) 1
      mfence
      return 0
    pause
    monPollLoop rxTail txHead rxPkts txPkts txBytes

@[export silo_x86_r3_mon_main]
def monMain : BaseIO UInt64 := do
  let rb ← ringBase
  if rb == 0 then return 1
  wr32 (txRingOff + offMagic.toUInt64) ringMagic
  wr64 (txRingOff + offState.toUInt64) 0
  mfence
  let rxTail ← rd64 (rxRingOff + offTail.toUInt64)
  let txHead ← rd64 (txRingOff + offHead.toUInt64)
  monPollLoop rxTail txHead 0 0 0

end SiloX86.Ring3Guests
