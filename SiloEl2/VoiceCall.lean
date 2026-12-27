import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.WifiWpa
import SiloEl2.WifiKexec
import SiloEl2.Tls13
import SiloEl2.Drbg
import SiloEl2.ModemAims
import SiloEl2.Modem
import SiloEl2.Beeper
import SiloEl2.SipPhone
import SiloEl2.Aoc
import SiloEl2.Audio

/-! Pure Lean 4 Wi-Fi 7 SIP/RTP Voice Call Manager & CS35L41/CS40L26A Audio Bridge. -/

namespace SiloEl2

namespace VoiceCall

-- Gateway config (`gwIpRef` = outbound gateway/trunk IPv4, `regIpRef` = inbound registrar IPv4 in dual-host mode)
initialize gwIpRef    : IO.Ref UInt32 ← IO.mkRef 0
initialize regIpRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize gwPortRef  : IO.Ref UInt16 ← IO.mkRef 5060
initialize gwMacHiRef : IO.Ref UInt32 ← IO.mkRef 0
initialize gwMacLoRef : IO.Ref UInt32 ← IO.mkRef 0

-- WAN SIP (0=LAN UDP relay, 1=WAN UDP Digest, 2=WAN TLS 1.3 Digest)
initialize sipModeRef    : IO.Ref UInt8     ← IO.mkRef 0
initialize sipHostRef    : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize sipDomainRef  : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize sipUserRef    : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize sipPassRef    : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize sipSpkiPinRef : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)

-- RFC 2617 Digest Auth challenge caches (separated for INVITE vs REGISTER so dual-host 401/407 qop=auth nonces never collide)
initialize sipRealmRef       : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize sipNonceRef       : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize sipIsProxyAuthRef : IO.Ref Bool      ← IO.mkRef false
initialize sipHasQopAuthRef  : IO.Ref Bool      ← IO.mkRef false
initialize sipRegRealmRef    : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize sipRegNonceRef    : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize sipRegIsProxyRef  : IO.Ref Bool      ← IO.mkRef false
initialize sipRegHasQopRef   : IO.Ref Bool      ← IO.mkRef false
initialize sipRegAuthTryRef  : IO.Ref UInt8     ← IO.mkRef 0
initialize sipCallAuthTryRef : IO.Ref UInt8     ← IO.mkRef 0
initialize sipNextKaMsRef    : IO.Ref UInt64    ← IO.mkRef 0
initialize sipNextDnsMsRef   : IO.Ref UInt64    ← IO.mkRef 0

-- Deterministic self-test TX capture hook (avoids PCIe/rmnet MMIO during QEMU ColdBoot unit tests)
initialize testCaptureTxRef   : IO.Ref Bool      ← IO.mkRef false
initialize testLastTxFrameRef : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize testTxPktCntRef    : IO.Ref UInt32    ← IO.mkRef 0

private def sipTlsArenaPa : UInt64 := 0x84E80000
private def sipTlsRxPa    : UInt64 := 0x84E90000
private def sipTlsTxPa    : UInt64 := 0x84E90800
private def sipTlsMsgPa   : UInt64 := 0x84E91000
private def sipTlsMsgCap  : Nat    := 8192

initialize sipTlsPhaseRef    : IO.Ref UInt8  ← IO.mkRef 0 -- 0=idle,1=syn,2=hs,3=est
initialize sipTlsDstMacHiRef : IO.Ref UInt32 ← IO.mkRef 0
initialize sipTlsDstMacLoRef : IO.Ref UInt32 ← IO.mkRef 0
initialize sipTlsDstIpRef    : IO.Ref UInt32 ← IO.mkRef 0
initialize sipTlsMyIpRef     : IO.Ref UInt32 ← IO.mkRef 0
initialize sipTlsSportRef    : IO.Ref UInt16 ← IO.mkRef 52600
initialize sipTlsPortRef     : IO.Ref UInt16 ← IO.mkRef 5061
initialize sipTlsMySeqRef    : IO.Ref UInt32 ← IO.mkRef 0
initialize sipTlsSrvSeqRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize sipTlsRxLenRef    : IO.Ref Nat    ← IO.mkRef 0
initialize sipTlsNextTryRef  : IO.Ref UInt64 ← IO.mkRef 0
initialize sipTlsNextPortRef : IO.Ref UInt16 ← IO.mkRef 52600

-- SIP registration state (0=idle, 1=registering, 2=regOk, 3=regFail)
initialize regStateRef            : IO.Ref UInt8  ← IO.mkRef 0
initialize regCidRef              : IO.Ref UInt32 ← IO.mkRef 0
initialize regCseqRef             : IO.Ref UInt32 ← IO.mkRef 0
initialize lastRegMsRef           : IO.Ref UInt64 ← IO.mkRef 0
initialize sipRegConflictRetryRef : IO.Ref UInt8  ← IO.mkRef 0

-- Call state (0=Idle, 1=Dialing, 2=RingingOut, 3=Active, 4=Ended, 5=Incoming)
initialize callStateRef   : IO.Ref UInt8  ← IO.mkRef 0
initialize qemuSimRef     : IO.Ref Bool   ← IO.mkRef false

def seedQemuSim : BaseIO Unit := do
  qemuSimRef.set true
  regStateRef.set 2
initialize incActiveRef   : IO.Ref Bool   ← IO.mkRef false
initialize incToTagRef    : IO.Ref UInt32 ← IO.mkRef 1
initialize callIdRef      : IO.Ref UInt32 ← IO.mkRef 0x5110CA00
initialize callCseqRef    : IO.Ref UInt32 ← IO.mkRef 1
initialize callRtpPortRef : IO.Ref UInt32 ← IO.mkRef 5062
initialize callRtpIpRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize peerIpRef      : IO.Ref UInt32 ← IO.mkRef 0
initialize peerPortRef    : IO.Ref UInt32 ← IO.mkRef 5060
initialize peerMacHiRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize peerMacLoRef   : IO.Ref UInt32 ← IO.mkRef 0

-- Caller / dialed number display
initialize callerBcdRef : IO.Ref UInt64    ← IO.mkRef 0
initialize callerLenRef : IO.Ref UInt64    ← IO.mkRef 0
initialize dialAsciiRef : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)

-- Media & timer counters
initialize callStartMsRef       : IO.Ref UInt64 ← IO.mkRef 0
initialize callElapsedRef       : IO.Ref UInt32 ← IO.mkRef 0
initialize rtpRxPktsRef         : IO.Ref UInt32 ← IO.mkRef 0
initialize rtpTxPktsRef         : IO.Ref UInt32 ← IO.mkRef 0
initialize rtpSeqRef            : IO.Ref UInt32 ← IO.mkRef 1
initialize rtpTsRef             : IO.Ref UInt32 ← IO.mkRef 0
initialize lastRtpTxMsRef       : IO.Ref UInt64 ← IO.mkRef 0
initialize lastRingMsRef        : IO.Ref UInt64 ← IO.mkRef 0
initialize lastElapsedTickMsRef : IO.Ref UInt64 ← IO.mkRef 0

-- Adaptive 2-4 frame (40-80 ms) RTP downlink jitter buffer
def jitterCapFrames : Nat := 4
def jitterMinTarget : Nat := 2
def jitterMaxTarget : Nat := 4

structure JitterSlot where
  valid    : Bool      := false
  seq      : UInt16    := 0
  nSamples : UInt32    := 0
  pcm      : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

structure JitterSlots4 where
  s0 : JitterSlot := {}
  s1 : JitterSlot := {}
  s2 : JitterSlot := {}
  s3 : JitterSlot := {}
  deriving Inhabited

structure RtpJitterState where
  started     : Bool   := false
  primed      : Bool   := false
  nextPlaySeq : UInt16 := 0
  targetDepth : Nat    := jitterMinTarget
  buffered    : Nat    := 0
  dropped     : UInt32 := 0
  underruns   : UInt32 := 0
  slots       : JitterSlots4 := {}
  deriving Inhabited

initialize rtpJitterRef : IO.Ref RtpJitterState ← IO.mkRef {}

/-- Drift-free 20 ms RTP TX anchor: advances `lastTx += 20` on each tick while clamping
    stalls `> 80 ms` to `now` to prevent large catch-up bursts. -/
def advanceRtpTxAnchor (lastTx now : UInt64) : Bool × UInt64 :=
  if lastTx == 0 then (true, now)
  else if now < lastTx + 20 then (false, lastTx)
  else if now - lastTx > 80 then (true, now)
  else (true, lastTx + 20)

private def getSlot (slots : JitterSlots4) (idx : Nat) : JitterSlot :=
  match idx &&& 3 with
  | 0 => slots.s0
  | 1 => slots.s1
  | 2 => slots.s2
  | _ => slots.s3

private def setSlot (slots : JitterSlots4) (idx : Nat) (v : JitterSlot) : JitterSlots4 :=
  match idx &&& 3 with
  | 0 => { slots with s0 := v }
  | 1 => { slots with s1 := v }
  | 2 => { slots with s2 := v }
  | _ => { slots with s3 := v }

private def countValidSlots (slots : JitterSlots4) : Nat :=
  (if slots.s0.valid then 1 else 0) +
  (if slots.s1.valid then 1 else 0) +
  (if slots.s2.valid then 1 else 0) +
  (if slots.s3.valid then 1 else 0)

def jitterPushPure (jb : RtpJitterState) (seq : UInt16) (nSamples : UInt32) (pcm : ByteArray) : RtpJitterState :=
  if nSamples == 0 || pcm.size == 0 then jb
  else
    let slotIdx := seq.toNat &&& 3
    let ent : JitterSlot := { valid := true, seq := seq, nSamples := nSamples, pcm := pcm }
    if !jb.started then
      let slots := setSlot {} slotIdx ent
      { started := true, primed := false, nextPlaySeq := seq, targetDepth := jitterMinTarget,
        buffered := 1, dropped := jb.dropped, underruns := jb.underruns, slots := slots }
    else
      let diff := (seq - jb.nextPlaySeq).toNat -- wrapping mod 65536
      if diff >= 0x8000 then
        -- Late or duplicate frame behind playout head: drop and adapt target up toward 4 frames (80 ms)
        let tgt := if jb.targetDepth < jitterMaxTarget then jb.targetDepth + 1 else jitterMaxTarget
        { jb with targetDepth := tgt, dropped := jb.dropped + 1 }
      else if diff >= jitterCapFrames then
        -- Large forward jump (> 80 ms): resynchronize buffer to new sequence
        let slots := setSlot {} slotIdx ent
        { jb with primed := false, nextPlaySeq := seq, buffered := 1, slots := slots }
      else
        let prev := getSlot jb.slots slotIdx
        let slots := setSlot jb.slots slotIdx ent
        let cnt := if prev.valid && prev.seq == seq then jb.buffered else countValidSlots slots
        let primed' := jb.primed || cnt >= jb.targetDepth
        { jb with primed := primed', buffered := cnt, slots := slots }

def jitterPopPure (jb : RtpJitterState) : Option JitterSlot × RtpJitterState :=
  if !jb.started || !jb.primed then (none, jb)
  else
    let slotIdx := jb.nextPlaySeq.toNat &&& 3
    let cur := getSlot jb.slots slotIdx
    let nextSeq : UInt16 := jb.nextPlaySeq + 1
    if cur.valid && cur.seq == jb.nextPlaySeq then
      let slots := setSlot jb.slots slotIdx {}
      let cnt := countValidSlots slots
      (some cur, { jb with nextPlaySeq := nextSeq, buffered := cnt, slots := slots })
    else
      let tgt := if jb.targetDepth < jitterMaxTarget then jb.targetDepth + 1 else jitterMaxTarget
      let primed' := jb.buffered > 0
      (none, { jb with nextPlaySeq := nextSeq, primed := primed', targetDepth := tgt, underruns := jb.underruns + 1 })

private def resetJitterBuffer : BaseIO Unit :=
  rtpJitterRef.set {}

-- UI / Audio flags
initialize uiDirtyRef           : IO.Ref Bool   ← IO.mkRef false
initialize autoSwitchPhoneRef   : IO.Ref Bool   ← IO.mkRef false
initialize audioInitDoneRef     : IO.Ref Bool   ← IO.mkRef false
initialize audioMaskRef         : IO.Ref UInt64 ← IO.mkRef 0
initialize hapticsEnabledRef    : IO.Ref Bool   ← IO.mkRef false
initialize scratchBaseRef       : IO.Ref UInt64 ← IO.mkRef 0
initialize callAudioPrepPendRef : IO.Ref Bool   ← IO.mkRef false
-- Call route: 0 = Wi-Fi 7 SIP/RTP, 1 = 5G VoLTE (AIMS)
initialize callRouteRef            : IO.Ref UInt8  ← IO.mkRef 0
initialize volteCallAudioActiveRef : IO.Ref Bool   ← IO.mkRef false
initialize prevVolteCallStateRef   : IO.Ref UInt8  ← IO.mkRef 0
initialize lastVolteTickMsRef      : IO.Ref UInt64 ← IO.mkRef 0
-- Last call placement failure reason: 0=none, 1=no_network, 2=sip_unconfigured, 3=gw_unreachable, 4=tx_failed, 5=volte_failed
initialize lastCallErrRef       : IO.Ref UInt8  ← IO.mkRef 0
-- RFC 3261 Timer A UDP INVITE retransmit state (prevents LTE RRC-wakeup single-packet loss wedge)
initialize invStartMsRef        : IO.Ref UInt64 ← IO.mkRef 0
initialize invNextRetryMsRef    : IO.Ref UInt64 ← IO.mkRef 0
initialize invRetryCntRef       : IO.Ref UInt8  ← IO.mkRef 0
-- RFC 5389 STUN external NAT mapping for local UDP 5062 (required by Twilio Elastic SIP Trunk RTP)
initialize stunPubIpRef         : IO.Ref UInt32 ← IO.mkRef 0
initialize stunPubPortRef       : IO.Ref UInt16 ← IO.mkRef 0
initialize stunNextTxMsRef      : IO.Ref UInt64 ← IO.mkRef 0
initialize stunTxSeqRef         : IO.Ref UInt32 ← IO.mkRef 1
initialize stunTryAltRef        : IO.Ref Bool   ← IO.mkRef false
-- RFC 3261 outbound dialog headers (To with remote tag, Contact URI, Record-Route) & last SIP status
initialize dialogToRef          : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize dialogContactRef     : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize dialogRouteRef       : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize lastSipStatusRef     : IO.Ref UInt32    ← IO.mkRef 0
initialize sipRxCntRef          : IO.Ref UInt32    ← IO.mkRef 0
initialize sipRejCntRef         : IO.Ref UInt32    ← IO.mkRef 0
initialize sipRejCodeRef        : IO.Ref UInt32    ← IO.mkRef 0
initialize sipRejArg1Ref        : IO.Ref UInt32    ← IO.mkRef 0
initialize sipRejArg2Ref        : IO.Ref UInt32    ← IO.mkRef 0
initialize lastAckLenRef        : IO.Ref UInt32    ← IO.mkRef 0
initialize lastByeLenRef        : IO.Ref UInt32    ← IO.mkRef 0
initialize sipHistRef           : IO.Ref String    ← IO.mkRef ""

def setScratchBase (scratchBase : UInt64) : BaseIO Unit :=
  scratchBaseRef.set scratchBase

def getCallRoute : BaseIO UInt8 := callRouteRef.get

def setCallRoute (route : UInt8) : BaseIO Unit := do
  let r := route &&& 1
  callRouteRef.set r
  Modem.setVolteAutoEnable (r == 1)
  uiDirtyRef.set true

def getLastCallErr : BaseIO UInt8 := lastCallErrRef.get

def clearLastCallErr : BaseIO Unit := lastCallErrRef.set 0

def isAudioInitialized : BaseIO Bool := audioInitDoneRef.get

def shouldUseVolteRoute (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  if ← qemuSimRef.get then
    return (← callRouteRef.get) == 1
  if (← callRouteRef.get) == 1 then return true
  let w ← wRef.get
  let wifiUp := w.active && w.dhcpIp != 0
  if !wifiUp && (← ModemAims.isRegistered) then return true
  return false

def canPlaceCall (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  if ← qemuSimRef.get then return true
  if ← shouldUseVolteRoute wRef then
    return ← ModemAims.isRegistered
  if (← gwIpRef.get) == 0 then return false
  return (← Modem.netCfg wRef).isSome

private def buildArpRequestFrame (myMacHi myMacLo myIp targetIp : UInt32) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 42
  for _ in [:6] do f := f.push 0xFF
  f := SiloPlatform.pushBe16 f myMacHi.toUInt16
  f := SiloPlatform.pushBe32 f myMacLo
  f := SiloPlatform.pushBe16 f 0x0806
  f := SiloPlatform.pushBe16 f 1
  f := SiloPlatform.pushBe16 f 0x0800
  f := (f.push 6).push 4
  f := SiloPlatform.pushBe16 f 1
  f := SiloPlatform.pushBe16 f myMacHi.toUInt16
  f := SiloPlatform.pushBe32 f myMacLo
  f := SiloPlatform.pushBe32 f myIp
  for _ in [:6] do f := f.push 0
  f := SiloPlatform.pushBe32 f targetIp
  return f

private def parseArpReplyFor (eth : @& ByteArray) (wantIp : UInt32) : Option (UInt32 × UInt32) :=
  if eth.size < 42 then none
  else if SiloPlatform.read16Be eth 12 != 0x0806 then none
  else if SiloPlatform.read16Be eth 14 != 1 || SiloPlatform.read16Be eth 16 != 0x0800 then none
  else if eth.get! 18 != 6 || eth.get! 19 != 4 then none
  else if SiloPlatform.read16Be eth 20 != 2 then none
  else if SiloPlatform.read32Be eth 28 != wantIp then none
  else some ((SiloPlatform.read16Be eth 22).toUInt32, SiloPlatform.read32Be eth 24)

private partial def arpWaitLoop
    (wRef : IO.Ref WifiKexec.WdevState) (req : @& ByteArray) (nextHop : UInt32)
    (t0 nextTx : UInt64) (rem : Nat) : BaseIO (Option (UInt32 × UInt32)) := do
  if rem == 0 then return none
  let now ← Hal.timeMs
  if now - t0 >= 450 then return none
  let nextTx' := if now >= nextTx then now + 150 else nextTx
  if now >= nextTx then
    let _ ← WifiKexec.txEthFrame wRef req
  let _ ← WifiKexec.drainTxCmpl wRef
  match ← WifiKexec.pollRxEth wRef with
  | some eth =>
    WifiKexec.maybeReplyArp wRef eth
    match parseArpReplyFor eth nextHop with
    | some (mhi, mlo) =>
      gwMacHiRef.set mhi
      gwMacLoRef.set mlo
      return some (mhi, mlo)
    | none => arpWaitLoop wRef req nextHop t0 nextTx' (rem - 1)
  | none =>
    Hal.delayMs 2
    arpWaitLoop wRef req nextHop t0 nextTx' (rem - 1)

private def resolveGwMac (wRef : IO.Ref WifiKexec.WdevState) (targetIp : UInt32) : BaseIO (Option (UInt32 × UInt32)) := do
  let mhi ← gwMacHiRef.get
  let mlo ← gwMacLoRef.get
  if mhi != 0 || mlo != 0 then return some (mhi, mlo)
  Modem.netResolveNextHopMac wRef targetIp fun wRef' ip => do
    let w ← wRef'.get
    if !w.active || w.dhcpIp == 0 || ip == 0 then return none
    let nextHop :=
      if w.dhcpMask != 0 && (ip &&& w.dhcpMask) == (w.dhcpIp &&& w.dhcpMask) then ip
      else if w.gwIp != 0 then w.gwIp
      else ip
    if nextHop == w.gwIp && (w.gwMacHi != 0 || w.gwMacLo != 0) then
      gwMacHiRef.set w.gwMacHi
      gwMacLoRef.set w.gwMacLo
      return some (w.gwMacHi, w.gwMacLo)
    let req := buildArpRequestFrame w.myMacHi w.myMacLo w.dhcpIp nextHop
    let t0 ← Hal.timeMs
    arpWaitLoop wRef' req nextHop t0 t0 150

private def nextSipTlsPort : BaseIO UInt16 := do
  let p ← sipTlsNextPortRef.get
  let nxt : UInt16 := if p >= 59999 then 52600 else p + 1
  sipTlsNextPortRef.set nxt
  return nxt

private def netTxFrameVc (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Bool := do
  if ← testCaptureTxRef.get then
    testLastTxFrameRef.set eth
    testTxPktCntRef.set ((← testTxPktCntRef.get) + 1)
    return true
  Modem.netTxEth wRef eth

private def txBuiltFrame (wRef : IO.Ref WifiKexec.WdevState) (len : UInt64) : BaseIO Bool := do
  if len < 42 || len > 1518 then return false
  let frame ← SipPhone.readTxFrame len.toUInt32
  netTxFrameVc wRef frame

private def sendTcpChunkOnSipTls (wRef : IO.Ref WifiKexec.WdevState) (bytes : @& ByteArray) : BaseIO Unit := do
  let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return ()
  let dstMacHi ← sipTlsDstMacHiRef.get
  let dstMacLo ← sipTlsDstMacLoRef.get
  let myIp ← sipTlsMyIpRef.get
  let dstIp ← sipTlsDstIpRef.get
  let sport ← sipTlsSportRef.get
  let dport ← sipTlsPortRef.get
  let mut seq ← sipTlsMySeqRef.get
  let srvSeq ← sipTlsSrvSeqRef.get
  let mut off : Nat := 0
  while off < bytes.size do
    let rem := bytes.size - off
    let chunk := if rem <= 1400 then rem else 1400
    let mut sub := ByteArray.emptyWithCapacity chunk
    for i in [:chunk] do
      sub := sub.push (bytes.get! (off + i))
    let frm := Beeper.buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
      sport dport seq srvSeq 0x18 32768 sub
    let _ ← netTxFrameVc wRef frm
    seq := seq + chunk.toUInt32
    off := off + chunk
  sipTlsMySeqRef.set seq

private def flushSipTlsPendingTx (wRef : IO.Ref WifiKexec.WdevState) (pendLen : Nat) : BaseIO Unit := do
  let mut off : Nat := 0
  while off < pendLen do
    let rem := pendLen - off
    let want := if rem <= 1400 then rem else 1400
    let got := (← Tls13.tlsReadTxChunk off.toUInt32 want.toUInt32).toNat
    if got == 0 then break
    let chunk ← Tls13.readTxBytes got
    Tls13.zeroTx got
    sendTcpChunkOnSipTls wRef chunk
    off := off + got

private def closeSipTlsSess (wRef : IO.Ref WifiKexec.WdevState) (sendCloseNotify : Bool) : BaseIO Unit := do
  let ph ← sipTlsPhaseRef.get
  if ph >= 2 then
    Tls13.setBufBases sipTlsArenaPa sipTlsRxPa sipTlsTxPa
    if sendCloseNotify && (← Tls13.tlsGetState) == Tls13.stEstablished then
      let cnl := (← Tls13.tlsBuildCloseNotify).toNat
      if cnl > 0 then
        let cnBytes ← Tls13.readTxBytes cnl
        Tls13.zeroTx cnl
        sendTcpChunkOnSipTls wRef cnBytes
    let _ ← Tls13.tlsWipe
    Tls13.zeroRx 1536
    Tls13.zeroTx 1536
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
  sipTlsPhaseRef.set 0
  sipTlsRxLenRef.set 0

private def sendSipTlsAppBytes (wRef : IO.Ref WifiKexec.WdevState) (pay : @& ByteArray) : BaseIO Bool := do
  if (← sipTlsPhaseRef.get) != 3 || pay.size == 0 || pay.size > 1500 then return false
  Tls13.setBufBases sipTlsArenaPa sipTlsRxPa sipTlsTxPa
  if (← Tls13.tlsGetState) != Tls13.stEstablished then
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    return false
  Tls13.writeRxBytes 0 pay
  let rsz := (← Tls13.tlsEncryptAppDataRx pay.size.toUInt32).toNat
  Tls13.zeroRx pay.size
  if rsz == 0 then
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    return false
  let enc ← Tls13.readTxBytes rsz
  Tls13.zeroTx rsz
  sendTcpChunkOnSipTls wRef enc
  Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
  return true

private def sendBuiltSip (wRef : IO.Ref WifiKexec.WdevState) (flen : UInt64) : BaseIO Bool := do
  if flen < 42 || flen > 1518 then return false
  if (← sipModeRef.get) == 2 then
    let pay ← SipPhone.readBuiltSipPayload flen true
    sendSipTlsAppBytes wRef pay
  else
    txBuiltFrame wRef flen

private def applyWanSdpEndpoint (mode : UInt8) : BaseIO Unit := do
  if mode != 0 then
    let pubIp ← stunPubIpRef.get
    let pubPt ← stunPubPortRef.get
    if pubIp != 0 then
      SipPhone.setSdpMediaEndpoint pubIp pubPt
    else
      SipPhone.setSdpMediaEndpoint 0 0
  else
    SipPhone.setSdpMediaEndpoint 0 0

/-- Resolves next-hop Ethernet destination MAC for an IPv4 target without blocking:
    - On LTE `rmnet0`: returns synthetic rmnet gateway MAC `(0x0200, 0x00000001)`.
    - On Wi-Fi on-link LAN target: uses `peerMacHi/Lo` if `dstIp == peerIp` (non-synthetic), else `w.gwMac`.
    - On Wi-Fi routed WAN target: ALWAYS uses the Wi-Fi next-hop router MAC (`w.gwMac` or routed `gwMac`),
      NEVER an on-link LAN signaling proxy's `srcMac` or synthetic LTE MAC. -/
private def selectNextHopMacPure
    (wifiUp rmnetUp : Bool) (dhcpIp dhcpMask wifiGwIp wifiGwMacHi wifiGwMacLo : UInt32)
    (gwIp gwMacHi gwMacLo peerIp peerMacHi peerMacLo dstIp : UInt32) : Option (UInt32 × UInt32) :=
  if dstIp == 0 then none
  else if !wifiUp then
    if rmnetUp then some (0x0200, 0x00000001) else none
  else
    let onLink := dhcpMask != 0 && (dstIp &&& dhcpMask) == (dhcpIp &&& dhcpMask)
    let peerIsSynth := peerMacHi == 0x0200 && peerMacLo == 0x00000001
    let gwIsSynth   := gwMacHi == 0x0200 && gwMacLo == 0x00000001
    if onLink then
      if dstIp == peerIp && (peerMacHi != 0 || peerMacLo != 0) && !peerIsSynth then
        some (peerMacHi, peerMacLo)
      else if dstIp == wifiGwIp && (wifiGwMacHi != 0 || wifiGwMacLo != 0) then
        some (wifiGwMacHi, wifiGwMacLo)
      else if dstIp == gwIp && (gwMacHi != 0 || gwMacLo != 0) && !gwIsSynth then
        some (gwMacHi, gwMacLo)
      else
        none
    else
      if wifiGwMacHi != 0 || wifiGwMacLo != 0 then
        some (wifiGwMacHi, wifiGwMacLo)
      else
        let gwRouted := gwIp != 0 && !(dhcpMask != 0 && (gwIp &&& dhcpMask) == (dhcpIp &&& dhcpMask))
        let peerRouted := peerIp != 0 && !(dhcpMask != 0 && (peerIp &&& dhcpMask) == (dhcpIp &&& dhcpMask))
        if gwRouted && (gwMacHi != 0 || gwMacLo != 0) && !gwIsSynth then
          some (gwMacHi, gwMacLo)
        else if peerRouted && (peerMacHi != 0 || peerMacLo != 0) && !peerIsSynth then
          some (peerMacHi, peerMacLo)
        else
          none

private def sendIncomingReply (wRef : IO.Ref WifiKexec.WdevState) (replyCode : UInt32) : BaseIO Bool := do
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return false
  let txBase ← SipPhone.txBufBaseRef.get
  let incCtxBase ← SipPhone.incCtxBaseRef.get
  Hal.memmove (txBase + SipPhone.sipIncCtxOff) incCtxBase 400
  let pIp ← peerIpRef.get
  let pPort ← peerPortRef.get
  let pMacHi ← peerMacHiRef.get
  let pMacLo ← peerMacLoRef.get
  let w ← wRef.get
  let wifiUp := w.active && w.dhcpIp != 0
  let rmnetUp ← if wifiUp then pure false else Modem.isRmnetReady
  let (dMacHi, dMacLo) :=
    (selectNextHopMacPure wifiUp rmnetUp w.dhcpIp w.dhcpMask w.gwIp w.gwMacHi w.gwMacLo
      (← gwIpRef.get) (← gwMacHiRef.get) (← gwMacLoRef.get) pIp pMacHi pMacLo pIp).getD (pMacHi, pMacLo)
  let tag ← incToTagRef.get
  if replyCode == 200 then
    applyWanSdpEndpoint (← sipModeRef.get)
  let flen ← SipPhone.buildSipIncomingReply replyCode myMacHi myMacLo dMacHi dMacLo
    myIp pIp (if pPort != 0 then pPort else 5060) tag
  if replyCode == 200 then
    SipPhone.setSdpMediaEndpoint 0 0
  sendBuiltSip wRef flen

private def sendIncomingBye (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return false
  let txBase ← SipPhone.txBufBaseRef.get
  let incCtxBase ← SipPhone.incCtxBaseRef.get
  Hal.memmove (txBase + SipPhone.sipIncCtxOff) incCtxBase 400
  let pIp ← peerIpRef.get
  let pPort ← peerPortRef.get
  let pMacHi ← peerMacHiRef.get
  let pMacLo ← peerMacLoRef.get
  let w ← wRef.get
  let wifiUp := w.active && w.dhcpIp != 0
  let rmnetUp ← if wifiUp then pure false else Modem.isRmnetReady
  let (dMacHi, dMacLo) :=
    (selectNextHopMacPure wifiUp rmnetUp w.dhcpIp w.dhcpMask w.gwIp w.gwMacHi w.gwMacLo
      (← gwIpRef.get) (← gwMacHiRef.get) (← gwMacLoRef.get) pIp pMacHi pMacLo pIp).getD (pMacHi, pMacLo)
  let tag ← incToTagRef.get
  let curCseq ← callCseqRef.get
  let cseq := curCseq + 1
  callCseqRef.set cseq
  let flen ← SipPhone.buildSipIncomingBye myMacHi myMacLo dMacHi dMacLo
    myIp pIp (if pPort != 0 then pPort else 5060) tag cseq
  sendBuiltSip wRef flen

def initSafeHaptics : BaseIO UInt64 := do
  let haptR ← Audio.hapticsInit
  if (haptR >>> 32) == 1 then
    hapticsEnabledRef.set true
  else
    hapticsEnabledRef.set false
  return haptR

def ensureCallAudioReady (isStallion : Bool) (scratchBase : UInt64 := 0) : BaseIO Bool := do
  let sc ← if scratchBase != 0 then pure scratchBase else scratchBaseRef.get
  if sc != 0 then
    scratchBaseRef.set sc
  if isStallion then
    if (← Audio.tas25xxOnlineMaskRef.get) == 0 then
      let tasR ← Audio.tas25xxInitStallion
      audioMaskRef.set tasR
    if !(← Aoc.aocStateRef.get).ready then
      let effSc ← if sc != 0 then pure sc else Hal.scratchPa
      let _ ← Aoc.bootAocFromUfs effSc true
    if (← Aoc.aocStateRef.get).ready && !(← Aoc.aocStateRef.get).voipPrepared then
      let _ ← Aoc.prepareVoipAudio true
    let ok := (← Aoc.aocStateRef.get).ready && (← Audio.tas25xxOnlineMaskRef.get) != 0
    if ok && !(← audioInitDoneRef.get) then
      audioInitDoneRef.set true
      uiDirtyRef.set true
    return ok
  else
    if !(← audioInitDoneRef.get) then
      let initWord ← Audio.audioInit
      audioMaskRef.set initWord
      if (initWord >>> 32) != 0 then
        audioInitDoneRef.set true
        uiDirtyRef.set true
    if !(← Aoc.aocStateRef.get).ready then
      let effSc ← if sc != 0 then pure sc else Hal.scratchPa
      let _ ← Aoc.bootAocFromUfs effSc false
    if (← Aoc.aocStateRef.get).ready && !(← Aoc.aocStateRef.get).voipPrepared then
      let _ ← Aoc.prepareVoipAudio false
    return (← audioInitDoneRef.get) && (← Aoc.aocStateRef.get).ready

def probeAudio (isStallion : Bool) (scratchBase : UInt64 := 0) : BaseIO String := do
  if scratchBase != 0 then
    scratchBaseRef.set scratchBase
  let haptR ← initSafeHaptics
  if isStallion then
    let tasR ← Audio.tas25xxInitStallion
    let aocMsg ←
      if scratchBase != 0 then Aoc.bootAocFromUfs scratchBase true
      else pure "AOC BOOT: ERR no_scratch\n"
    let voipOk ← Aoc.prepareVoipAudio true
    audioInitDoneRef.set true
    audioMaskRef.set tasR
    uiDirtyRef.set true
    return "AUDIO(stallion): tas=" ++ Console.hex64Str tasR ++
      " hapt=" ++ Console.hex64Str haptR ++
      " voip=" ++ (if voipOk then "1" else "0") ++ "\n" ++ aocMsg
  let initWord ← Audio.audioInit
  let aocMsg ←
    if scratchBase != 0 then Aoc.bootAocFromUfs scratchBase false
    else pure "AOC BOOT: ERR no_scratch\n"
  let voipOk ← Aoc.prepareVoipAudio false
  audioInitDoneRef.set true
  audioMaskRef.set initWord
  uiDirtyRef.set true
  return "AUDIO(komodo): init=" ++ Console.hex64Str initWord ++
    " hapt=" ++ Console.hex64Str haptR ++
    " voip=" ++ (if voipOk then "1" else "0") ++ "\n" ++ aocMsg

def warmAudioIfNeeded (isStallion : Bool) : BaseIO Bool :=
  ensureCallAudioReady isStallion

private def pulseRing (_isStallion : Bool) : BaseIO Unit := do
  if !(← hapticsEnabledRef.get) then return ()
  let _ ← Audio.audioRingtone 0

private def pulseClick (_isStallion : Bool) : BaseIO Unit := do
  if !(← hapticsEnabledRef.get) || !(← audioInitDoneRef.get) then return ()
  let _ ← Audio.audioDtmfTone 1

def pulseMsgNotif (_isStallion : Bool) : BaseIO Unit := do
  if !(← hapticsEnabledRef.get) then return ()
  let _ ← Audio.audioRingtone 1

private def enterCallAudio (isStallion : Bool) : BaseIO Unit := do
  if ← testCaptureTxRef.get then return ()
  let _ ← ensureCallAudioReady isStallion
  if (← Aoc.aocStateRef.get).ready then
    let _ ← Aoc.prepareVoipAudio isStallion
  let _ ← Audio.setVoicePlaybackEnable isStallion true

private def leaveCallAudio (isStallion : Bool) : BaseIO Unit := do
  if ← testCaptureTxRef.get then return ()
  let _ ← Audio.setVoicePlaybackEnable isStallion false
  Aoc.teardownVoipAudio

/-- Ensures smart amps (CS35L41/TAS2572) and AoC DSP are booted for cellular VoLTE voice
    WITHOUT binding the AP VoIP ring path (`src=8`). -/
def ensureCellAudioReady (isStallion : Bool) (scratchBase : UInt64 := 0) : BaseIO Bool := do
  let sc ← if scratchBase != 0 then pure scratchBase else scratchBaseRef.get
  if sc != 0 then scratchBaseRef.set sc
  if isStallion then
    if (← Audio.tas25xxOnlineMaskRef.get) == 0 then
      let tasR ← Audio.tas25xxInitStallion
      audioMaskRef.set tasR
    if !(← Aoc.aocStateRef.get).ready then
      let effSc ← if sc != 0 then pure sc else Hal.scratchPa
      let _ ← Aoc.bootAocFromUfs effSc true
    let ok := (← Aoc.aocStateRef.get).ready && (← Audio.tas25xxOnlineMaskRef.get) != 0
    if ok && !(← audioInitDoneRef.get) then
      audioInitDoneRef.set true
      uiDirtyRef.set true
    return ok
  else
    if !(← audioInitDoneRef.get) then
      let initWord ← Audio.audioInit
      audioMaskRef.set initWord
      if (initWord >>> 32) != 0 then
        audioInitDoneRef.set true
        uiDirtyRef.set true
    if !(← Aoc.aocStateRef.get).ready then
      let effSc ← if sc != 0 then pure sc else Hal.scratchPa
      let _ ← Aoc.bootAocFromUfs effSc false
    return (← audioInitDoneRef.get) && (← Aoc.aocStateRef.get).ready

/-- Synchronizes the `komodo` cellular VoLTE AoC path (`EP5 -> TDM_0_RX`, DMICs, CS35L41)
    with `ModemAims` call audio state. Cleanly separated from Wi-Fi SIP/RTP VoIP audio. -/
def syncVolteAudioState (isStallion : Bool) (audioShouldBeActive : Bool) : BaseIO Unit := do
  let wasActive ← volteCallAudioActiveRef.get
  if audioShouldBeActive && !wasActive then
    let _ ← ensureCellAudioReady isStallion
    if (← Aoc.aocStateRef.get).ready then
      let ok ← Aoc.prepareCellularVoiceAudio isStallion
      volteCallAudioActiveRef.set ok
    else
      volteCallAudioActiveRef.set false
    uiDirtyRef.set true
  else if !audioShouldBeActive && wasActive then
    Aoc.teardownCellularVoiceAudio isStallion
    volteCallAudioActiveRef.set false
    uiDirtyRef.set true

/-- True if `ip` (host-order big-endian IPv4 `UInt32`) is RFC 1918 private (`10/8`, `172.16/12`, `192.168/16`). -/
private def isRfc1918Ip (ip : UInt32) : Bool :=
  let o0 := (ip >>> 24) &&& 0xFF
  let o1 := (ip >>> 16) &&& 0xFF
  o0 == 10 || (o0 == 172 && o1 >= 16 && o1 <= 31) || (o0 == 192 && o1 == 168)

private def baNonEmpty (b : @& ByteArray) : Bool :=
  match b.data.toList with
  | [] => false
  | _  => true

private def asciiLo8 (a : UInt8) : UInt8 :=
  if a >= 0x41 && a <= 0x5A then a + 32 else a

private def listEqCi : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => asciiLo8 a == asciiLo8 b && listEqCi as bs
  | _, _ => false

private def dropListAux : Nat → List UInt8 → List UInt8
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropListAux n xs

private def hasSuffixListCi (xs sfx : List UInt8) : Bool :=
  if xs.length < sfx.length then false
  else listEqCi (dropListAux (xs.length - sfx.length) xs) sfx

private def hasSuffixAscii (bs sfx : @& ByteArray) : Bool :=
  hasSuffixListCi bs.data.toList sfx.data.toList

-- ".pstn.twilio.com" (16 ASCII bytes, kernel-reducible & zero String.toList runtime symbol)
private def pstnTwilioSfxBa : ByteArray :=
  ByteArray.mk #[0x2E, 0x70, 0x73, 0x74, 0x6E, 0x2E, 0x74, 0x77, 0x69, 0x6C, 0x69, 0x6F, 0x2E, 0x63, 0x6F, 0x6D]

private def isTwilioPstnTrunk (dom : @& ByteArray) : Bool :=
  hasSuffixAscii dom pstnTwilioSfxBa

/-- Parsed dual-host WAN SIP configuration from optional `"<outboundHost>|<inboundRegHost>"` syntax
    in `sipHost` and/or `sipDomain` (preserving 100% binary compatibility with `SILO_NV2` & `SipWanCfg`). -/
structure DualSipCfg where
  outHost        : ByteArray
  outDom         : ByteArray
  regHost        : ByteArray
  regDom         : ByteArray
  hasSeparateReg : Bool

private def splitPipeListAux : List UInt8 → List UInt8 → List UInt8 × Option (List UInt8)
  | [], acc => (acc.reverse, none)
  | 0x7C :: rest, acc =>
    match rest with
    | [] => (acc.reverse, none)
    | _  => (acc.reverse, some rest)
  | b :: rest, acc => splitPipeListAux rest (b :: acc)

def splitPipePairPure (bs : @& ByteArray) : ByteArray × Option ByteArray :=
  let (l, rOpt) := splitPipeListAux bs.data.toList []
  (⟨⟨l⟩⟩, rOpt.map (fun r => ⟨⟨r⟩⟩))

def parseDualSipCfg (rawHost rawDom : @& ByteArray) : DualSipCfg :=
  let (hOut0, hRegOpt) := splitPipePairPure rawHost
  let (dOut0, dRegOpt) := splitPipePairPure rawDom
  match hRegOpt, dRegOpt with
  | some hReg, some dReg =>
    let outH := if baNonEmpty hOut0 then hOut0 else dOut0
    let outD := if baNonEmpty dOut0 then dOut0 else outH
    let regH := hReg
    let regD := if baNonEmpty dReg then dReg else regH
    { outHost := outH, outDom := outD, regHost := regH, regDom := regD, hasSeparateReg := true }
  | some hReg, none =>
    let outH := if baNonEmpty hOut0 then hOut0 else hReg
    { outHost := outH, outDom := outH, regHost := hReg, regDom := hReg, hasSeparateReg := true }
  | none, some dReg =>
    let outD := if baNonEmpty dOut0 then dOut0 else dReg
    let outH := if baNonEmpty hOut0 then hOut0 else outD
    { outHost := outH, outDom := outD, regHost := dReg, regDom := dReg, hasSeparateReg := true }
  | none, none =>
    let outH := hOut0
    let outD := if baNonEmpty dOut0 then dOut0 else outH
    { outHost := outH, outDom := outD, regHost := outH, regDom := outD, hasSeparateReg := false }

/-- True ONLY for Case 1: single-host outbound-only `*.pstn.twilio.com` Elastic SIP Trunk (`--no-register`). -/
def isPstnTrunkNoRegPure (mode : UInt8) (cfg : @& DualSipCfg) : Bool :=
  mode != 0 && !cfg.hasSeparateReg &&
  (isTwilioPstnTrunk cfg.outDom || isTwilioPstnTrunk cfg.outHost)

private def getDualSipCfg : BaseIO DualSipCfg := do
  return parseDualSipCfg (← sipHostRef.get) (← sipDomainRef.get)

private def normalizeWanDialAscii (mode : UInt8) (dom ascii : @& ByteArray) : ByteArray :=
  if mode == 0 || ascii.size == 0 || ascii.get! 0 == 0x2B then ascii
  else if !isTwilioPstnTrunk dom && !hasSuffixAscii dom ".sip.twilio.com".toUTF8 then ascii
  else Id.run do
    let mut allDig := true
    for i in [:ascii.size] do
      let b := ascii.get! i
      if b < 0x30 || b > 0x39 then
        allDig := false
        break
    if !allDig then return ascii
    if ascii.size == 10 then
      let mut out := ByteArray.emptyWithCapacity 12
      out := (out.push 0x2B).push 0x31 -- "+1"
      for i in [:10] do out := out.push (ascii.get! i)
      return out
    else if ascii.size == 11 && ascii.get! 0 == 0x31 then
      let mut out := ByteArray.emptyWithCapacity 12
      out := out.push 0x2B -- "+"
      for i in [:11] do out := out.push (ascii.get! i)
      return out
    return ascii

private def rotateRegCid (wRef : IO.Ref WifiKexec.WdevState) : BaseIO UInt32 := do
  let prev ← regCidRef.get
  let cid ←
    if ← testCaptureTxRef.get then
      let nxt := (prev ^^^ 0x0000A55A) ||| 0x51100000
      pure (if nxt == prev || nxt == 0 then 0x51105247 else nxt)
    else
      let w ← wRef.get
      let rnd ← Drbg.nextUInt32 0x53495052 w.devKey
      let cnt ← Hal.cntpct
      let raw := rnd ^^^ (cnt ^^^ (cnt >>> 21)).toUInt32 ^^^ 0x51100000
      let c0 := if raw == 0 || raw == 0x51100001 || raw == prev then (raw ^^^ 0x005A5A59) else raw
      pure (if c0 == 0 then 0x5110A55A else c0)
  regCidRef.set cid
  regCseqRef.set 0
  return cid

def sendRegister (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  let mode ← sipModeRef.get
  let cfg ← getDualSipCfg
  let regIp ← if cfg.hasSeparateReg then regIpRef.get else gwIpRef.get
  let gwPort ← gwPortRef.get
  let w ← wRef.get
  let wifiUp := w.active && w.dhcpIp != 0
  -- Never send RFC1918 LAN SIP gateway REGISTER packets over carrier LTE `rmnet0`!
  if !wifiUp && regIp != 0 && isRfc1918Ip regIp then
    if (← regStateRef.get) != 0 then
      regStateRef.set 0
      uiDirtyRef.set true
    return false
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return false
  if isPstnTrunkNoRegPure mode cfg then
    if regIp == 0 then return false
    -- Outbound Twilio Elastic SIP Trunks do not use REGISTER (--no-register); INVITE authenticates directly via 407!
    if (← regStateRef.get) != 2 then
      regStateRef.set 2
      uiDirtyRef.set true
    lastRegMsRef.set (← Hal.timeMs)
    return true
  if regIp == 0 then return false
  if mode == 2 && (← sipTlsPhaseRef.get) != 3 then return false
  let some (dMacHi, dMacLo) ← resolveGwMac wRef regIp | return false
  if (← regCidRef.get) == 0 then
    let _ ← rotateRegCid wRef
  let cid ← regCidRef.get
  let curCseq ← regCseqRef.get
  let cseq := curCseq + 1
  regCseqRef.set cseq
  let port32 : UInt32 := if gwPort == 0 then (if mode == 2 then 5061 else 5060) else gwPort.toUInt32
  SipPhone.setExpectedSipPort port32.toUInt16
  let cfgUser ← sipUserRef.get
  let sipUser := if cfgUser.size > 0 then cfgUser else (if w.isStallion then "stallion" else "komodo").toUTF8
  let sipPass ← sipPassRef.get
  let rlm ← sipRegRealmRef.get
  let nnc ← sipRegNonceRef.get
  let isProxy ← sipRegIsProxyRef.get
  let hasQop ← sipRegHasQopRef.get
  let doAuth := sipPass.size > 0 && rlm.size > 0 && nnc.size > 0
  let lens ← SipPhone.stageAuthFields (ByteArray.emptyWithCapacity 0) sipUser cfg.regDom sipPass rlm nnc isProxy doAuth hasQop
  let regExp : UInt32 := if mode != 0 then 600 else 120
  let flen ← SipPhone.buildSipRegister myMacHi myMacLo dMacHi dMacLo myIp regIp port32 cid cseq regExp lens
  SipPhone.zeroStageRx
  if !(← sendBuiltSip wRef flen) then return false
  if (← regStateRef.get) != 2 then
    regStateRef.set 1
  lastRegMsRef.set (← Hal.timeMs)
  return true

private def resetRegAuthBudgetForCycle : BaseIO Unit := do
  sipRegAuthTryRef.set 0
  if ← sipRegHasQopRef.get then
    sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)

def forceRegister (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  sipRegConflictRetryRef.set 0
  if (← regStateRef.get) != 2 then
    let _ ← rotateRegCid wRef
  resetRegAuthBudgetForCycle
  sendRegister wRef

def provision (wRef : IO.Ref WifiKexec.WdevState) (gwIp : UInt32) (gwPort : UInt16) : BaseIO String := do
  if gwIp == 0 then return "SIP CFG: ERR bad_ip\n"
  -- Protect active WAN SIP trunk (e.g. Twilio PSTN) from automatic LAN RFC1918 host re-provisioning
  if (← sipModeRef.get) != 0 && (← sipHostRef.get).size > 0 && isRfc1918Ip gwIp then
    let rSt ← regStateRef.get
    return "SIP CFG: KEEP wan_sip_active reg=" ++ Nat.repr rSt.toNat ++ "\n"
  let prevIp ← gwIpRef.get
  if prevIp != gwIp then
    gwMacHiRef.set 0
    gwMacLoRef.set 0
    closeSipTlsSess wRef false
  let effPort := if gwPort == 0 then 5060 else gwPort
  sipModeRef.set 0
  gwIpRef.set gwIp
  regIpRef.set 0
  gwPortRef.set effPort
  SipPhone.setExpectedSipPort effPort
  sipRealmRef.set (ByteArray.emptyWithCapacity 0)
  sipNonceRef.set (ByteArray.emptyWithCapacity 0)
  sipRegRealmRef.set (ByteArray.emptyWithCapacity 0)
  sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)
  sipRegAuthTryRef.set 0
  sipRegConflictRetryRef.set 0
  regCidRef.set 0
  regCseqRef.set 0
  regStateRef.set 0
  uiDirtyRef.set true
  let ok ← sendRegister wRef
  let rSt ← regStateRef.get
  return "SIP CFG: ok port=" ++ Nat.repr (← gwPortRef.get).toNat ++
    " tx=" ++ (if ok then "1" else "0") ++
    " reg=" ++ Nat.repr rSt.toNat ++ "\n"

def provisionWan (wRef : IO.Ref WifiKexec.WdevState) (mode : UInt8) (gwIp : UInt32) (gwPort : UInt16)
    (host dom user pass pin : @& ByteArray) : BaseIO String := do
  closeSipTlsSess wRef false
  gwMacHiRef.set 0
  gwMacLoRef.set 0
  let effMode : UInt8 := if mode > 2 then 1 else mode
  let effPort : UInt16 := if gwPort == 0 then (if effMode == 2 then 5061 else 5060) else gwPort
  let cfg := parseDualSipCfg host dom
  sipModeRef.set effMode
  gwPortRef.set effPort
  SipPhone.setExpectedSipPort effPort
  sipHostRef.set host
  sipDomainRef.set dom
  sipUserRef.set user
  sipPassRef.set pass
  sipSpkiPinRef.set pin
  sipRealmRef.set (ByteArray.emptyWithCapacity 0)
  sipNonceRef.set (ByteArray.emptyWithCapacity 0)
  sipRegRealmRef.set (ByteArray.emptyWithCapacity 0)
  sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)
  sipRegAuthTryRef.set 0
  sipRegConflictRetryRef.set 0
  regCidRef.set 0
  regCseqRef.set 0
  sipCallAuthTryRef.set 0
  stunNextTxMsRef.set 0
  regStateRef.set 0
  uiDirtyRef.set true
  let resolvedOutIp ←
    if gwIp != 0 then pure gwIp
    else if cfg.outHost.size > 0 then
      match ← Beeper.resolveDnsA wRef cfg.outHost with
      | some ip => pure ip
      | none => pure 0
    else pure 0
  gwIpRef.set resolvedOutIp
  let resolvedRegIp ←
    if cfg.hasSeparateReg then
      if cfg.regHost.size > 0 then
        match ← Beeper.resolveDnsA wRef cfg.regHost with
        | some ip => pure ip
        | none => pure 0
      else pure 0
    else pure 0
  regIpRef.set resolvedRegIp
  let ok ← if effMode == 2 then pure true else sendRegister wRef
  return "SIP WAN: mode=" ++ Nat.repr effMode.toNat ++ " ip=" ++ Nat.repr resolvedOutIp.toNat ++
    " port=" ++ Nat.repr effPort.toNat ++ " dual=" ++ (if cfg.hasSeparateReg then "1" else "0") ++
    " tx=" ++ (if ok then "1" else "0") ++ "\n"

def autoProvisionFromHost (wRef : IO.Ref WifiKexec.WdevState) (hostIp : UInt32) : BaseIO Unit := do
  if (← gwIpRef.get) == 0 && hostIp != 0 then
    let _ ← provision wRef hostIp 5060

private def bcdToAsciiBytes (bcd len : UInt64) : ByteArray := Id.run do
  let n := if len.toNat > 15 then 15 else len.toNat
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let shift : UInt64 := ((n - 1 - i) * 4).toUInt64
    let nib := (bcd >>> shift) &&& (0xF : UInt64)
    let ch : UInt8 :=
      if nib <= 9 then (0x30 + nib.toUInt8)
      else if nib == 10 then 0x2A -- '*'
      else if nib == 11 then 0x23 -- '#'
      else 0x30
    out := out.push ch
  return out

private def stageDialAsciiToRx (bs : @& ByteArray) : BaseIO UInt32 := do
  let rxBase ← SipPhone.rxBufBaseRef.get
  let n := if bs.size > 15 then 15 else bs.size
  Hal.writeBytes rxBase bs 0 n.toUInt32
  return n.toUInt32

private def fmtIpv4Ascii (ip : UInt32) : ByteArray :=
  (Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++ Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
   Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++ Nat.repr (ip &&& 0xFF).toNat).toUTF8

private def buildSipTargetUri (ascii dom : @& ByteArray) (dstIp dstPort : UInt32) : ByteArray := Id.run do
  let mut out := "sip:".toUTF8
  for i in [:ascii.size] do out := out.push (ascii.get! i)
  out := out.push 0x40 -- '@'
  let hostBs := if dom.size > 0 then dom else fmtIpv4Ascii dstIp
  for i in [:hostBs.size] do out := out.push (hostBs.get! i)
  if dstPort != 0 && dstPort != 5060 then
    let ps := (":" ++ Nat.repr dstPort.toNat).toUTF8
    for i in [:ps.size] do out := out.push (ps.get! i)
  return out

def startOutgoingCall (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool) (dialBcd dialLen : UInt64) : BaseIO Bool := do
  if (← callStateRef.get) != 0 && (← callStateRef.get) != 4 then return false
  let (_, _, vcs0, _, _, _, _, _) ← ModemAims.getVolteUiStatus
  if vcs0 != 0 && vcs0 != 4 then return false
  lastCallErrRef.set 0
  if dialLen == 0 then return false
  if !(← qemuSimRef.get) && (← shouldUseVolteRoute wRef) then
    if !(← ModemAims.isRegistered) then
      lastCallErrRef.set 1
      uiDirtyRef.set true
      return false
    let ok ← ModemAims.startOutgoingCall dialBcd dialLen
    if !ok then
      lastCallErrRef.set 5
      uiDirtyRef.set true
      return false
    uiDirtyRef.set true
    pulseClick isStallion
    return true
  if ← qemuSimRef.get then
    let now ← Hal.timeMs
    callerBcdRef.set dialBcd
    callerLenRef.set dialLen
    callStateRef.set 3
    callStartMsRef.set now
    callElapsedRef.set 0
    rtpRxPktsRef.set 12
    rtpTxPktsRef.set 12
    return true
  let gwIp ← gwIpRef.get
  let gwPort ← gwPortRef.get
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | do
    lastCallErrRef.set 1
    uiDirtyRef.set true
    return false
  if gwIp == 0 then
    lastCallErrRef.set 2
    uiDirtyRef.set true
    return false
  let some (dMacHi, dMacLo) ← resolveGwMac wRef gwIp | do
    lastCallErrRef.set 3
    uiDirtyRef.set true
    return false
  let rawAscii := bcdToAsciiBytes dialBcd dialLen
  if rawAscii.size == 0 then return false
  let mode ← sipModeRef.get
  let cfg ← getDualSipCfg
  let sipDom := cfg.outDom
  let ascii := normalizeWanDialAscii mode sipDom rawAscii
  let prevCid ← callIdRef.get
  let cid := prevCid + 1
  callIdRef.set cid
  callCseqRef.set 1
  dialAsciiRef.set ascii
  sipCallAuthTryRef.set 0
  let port32 : UInt32 := if gwPort == 0 then (if mode == 2 then 5061 else 5060) else gwPort.toUInt32
  SipPhone.setExpectedSipPort port32.toUInt16
  let cfgUser ← sipUserRef.get
  applyWanSdpEndpoint mode
  let flen ←
    if cfgUser.size > 0 then
      let sipPass ← sipPassRef.get
      let rlm ← sipRealmRef.get
      let nnc ← sipNonceRef.get
      let doAuth := sipPass.size > 0 && rlm.size > 0 && nnc.size > 0
      let lens ← SipPhone.stageAuthFields ascii cfgUser sipDom sipPass rlm nnc (← sipIsProxyAuthRef.get) doAuth (← sipHasQopAuthRef.get)
      let f ← SipPhone.buildSipInviteAuth myMacHi myMacLo dMacHi dMacLo myIp gwIp port32 cid 1 lens
      SipPhone.zeroStageRx
      pure f
    else
      let nLen ← stageDialAsciiToRx ascii
      if nLen == 0 then pure 0
      else SipPhone.buildSipInvitePort myMacHi myMacLo dMacHi dMacLo myIp gwIp port32 cid 1 nLen
  SipPhone.setSdpMediaEndpoint 0 0
  if !(← sendBuiltSip wRef flen) then
    lastCallErrRef.set 4
    uiDirtyRef.set true
    return false
  incActiveRef.set false
  peerIpRef.set gwIp
  callRtpIpRef.set 0
  callRtpPortRef.set 0
  dialogToRef.set (ByteArray.emptyWithCapacity 0)
  dialogContactRef.set (ByteArray.emptyWithCapacity 0)
  dialogRouteRef.set (ByteArray.emptyWithCapacity 0)
  lastSipStatusRef.set 0
  sipRxCntRef.set 0
  sipRejCntRef.set 0
  sipRejCodeRef.set 0
  sipRejArg1Ref.set 0
  sipRejArg2Ref.set 0
  lastAckLenRef.set 0
  sipHistRef.set ""
  peerPortRef.set port32
  peerMacHiRef.set dMacHi
  peerMacLoRef.set dMacLo
  callerBcdRef.set dialBcd
  callerLenRef.set dialLen
  callElapsedRef.set 0
  rtpRxPktsRef.set 0
  rtpTxPktsRef.set 0
  let nowDial ← Hal.timeMs
  invStartMsRef.set nowDial
  invNextRetryMsRef.set (nowDial + 500)
  invRetryCntRef.set 0
  callStateRef.set 1
  if !(← audioInitDoneRef.get) then
    callAudioPrepPendRef.set true
  uiDirtyRef.set true
  pulseClick isStallion
  return true

/-- Converts ASCII phone digits (`0-9`, `*`, `#`, ignoring `+`/`-`/` `) to packed BCD and dials via `startOutgoingCall`. -/
def dialAsciiDigits (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool) (raw : @& ByteArray) : BaseIO Bool := do
  let (bcd, len) := ModemAims.asciiBytesToBcd raw
  if len == 0 then return false
  startOutgoingCall wRef isStallion bcd len

initialize sipArpPendingIpRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize sipArpLastTxMsRef    : IO.Ref UInt64 ← IO.mkRef 0

/-- Non-blocking gateway MAC lookup for `VoiceCall.tick`: on LTE returns synthetic MAC
    immediately; on Wi-Fi returns cached MAC or emits 1 ARP request non-blockingly. -/
private def tryGetGwMacNonBlock (wRef : IO.Ref WifiKexec.WdevState) (dstIp : UInt32) : BaseIO (Option (UInt32 × UInt32)) := do
  let w ← wRef.get
  if !(w.active && w.dhcpIp != 0) then
    if ← Modem.isRmnetReady then
      return some (0x0200, 0x00000001)
    return none
  let onLink := w.dhcpMask != 0 && (dstIp &&& w.dhcpMask) == (w.dhcpIp &&& w.dhcpMask)
  let nextHop := if onLink then dstIp else if w.gwIp != 0 then w.gwIp else dstIp
  if nextHop == w.gwIp && (w.gwMacHi != 0 || w.gwMacLo != 0) then
    gwMacHiRef.set w.gwMacHi
    gwMacLoRef.set w.gwMacLo
    return some (w.gwMacHi, w.gwMacLo)
  let cachedHi ← gwMacHiRef.get
  let cachedLo ← gwMacLoRef.get
  if (cachedHi != 0 || cachedLo != 0) && !(cachedHi == 0x0200 && cachedLo == 0x00000001) then
    return some (cachedHi, cachedLo)
  let now ← Hal.timeMs
  if (← sipArpPendingIpRef.get) != nextHop || now >= (← sipArpLastTxMsRef.get) + 500 then
    sipArpPendingIpRef.set nextHop
    sipArpLastTxMsRef.set now
    let req := buildArpRequestFrame w.myMacHi w.myMacLo w.dhcpIp nextHop
    let _ ← netTxFrameVc wRef req
  return none

/-- Non-blocking media next-hop MAC lookup: guarantees WAN/LTE RTP targets use the routed
    gateway MAC rather than an on-link signaling proxy `srcMac` or stale interface MAC. -/
private def resolveMediaDstMacNonBlock (wRef : IO.Ref WifiKexec.WdevState) (dstIp : UInt32) : BaseIO (Option (UInt32 × UInt32)) := do
  let w ← wRef.get
  let wifiUp := w.active && w.dhcpIp != 0
  let rmnetUp ← if wifiUp then pure false else Modem.isRmnetReady
  match selectNextHopMacPure wifiUp rmnetUp w.dhcpIp w.dhcpMask w.gwIp w.gwMacHi w.gwMacLo
          (← gwIpRef.get) (← gwMacHiRef.get) (← gwMacLoRef.get)
          (← peerIpRef.get) (← peerMacHiRef.get) (← peerMacLoRef.get) dstIp with
  | some m => return some m
  | none => tryGetGwMacNonBlock wRef dstIp

def answerIncomingCall (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool) : BaseIO Bool := do
  let (_, _, vcs, _, _, _, _, _) ← ModemAims.getVolteUiStatus
  if vcs == 5 then
    let _ ← ensureCellAudioReady isStallion
    let ok ← ModemAims.answerIncomingCall
    if ok then
      uiDirtyRef.set true
      pulseClick isStallion
    return ok
  if (← callStateRef.get) != 5 || !(← incActiveRef.get) then return false
  if !(← sendIncomingReply wRef 200) then return false
  let now ← Hal.timeMs
  callStateRef.set 3
  callStartMsRef.set now
  callElapsedRef.set 0
  rtpRxPktsRef.set 0
  rtpTxPktsRef.set 0
  lastRtpTxMsRef.set 0
  resetJitterBuffer
  lastElapsedTickMsRef.set now
  -- Immediately transmit 3 G.711 u-law silence RTP packets (`toneCode=3`) from UDP 5062
  -- to `(dstRtpIp, callRtpPort)` BEFORE audio amp bringup so LTE CGNAT opens the media pinhole right away!
  if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
    let pIp ← peerIpRef.get
    let curRi ← callRtpIpRef.get
    let dstRtpIp := if curRi != 0 then curRi else pIp
    let curRp ← callRtpPortRef.get
    let dstRtpPort := if curRp != 0 then curRp else 5062
    if dstRtpIp != 0 then
      let (dMacHi, dMacLo) ← match ← resolveMediaDstMacNonBlock wRef dstRtpIp with
        | some m => pure m
        | none   => pure (← peerMacHiRef.get, ← peerMacLoRef.get)
      for _ in [:3] do
        let seq ← rtpSeqRef.get
        let ts  ← rtpTsRef.get
        let pLen ← SipPhone.buildRtpPcmu myMacHi myMacLo dMacHi dMacLo
          myIp dstRtpIp dstRtpPort seq ts 0x5110C411 3
        if ← txBuiltFrame wRef pLen then
          rtpSeqRef.set ((seq + 1) &&& 0xFFFF)
          rtpTsRef.set (ts + 160)
          rtpTxPktsRef.set ((← rtpTxPktsRef.get) + 1)
  uiDirtyRef.set true
  enterCallAudio isStallion
  pulseClick isStallion
  return true

private def resetCallToIdle (isStallion : Bool) : BaseIO Unit := do
  callAudioPrepPendRef.set false
  invStartMsRef.set 0
  invNextRetryMsRef.set 0
  invRetryCntRef.set 0
  callRtpIpRef.set 0
  dialogToRef.set (ByteArray.emptyWithCapacity 0)
  dialogContactRef.set (ByteArray.emptyWithCapacity 0)
  dialogRouteRef.set (ByteArray.emptyWithCapacity 0)
  -- RFC 2617 qop=auth with fixed nc=00000001 cannot reuse a spent nonce on the next call (Twilio returns 403/stalls!)
  if ← sipHasQopAuthRef.get then
    sipNonceRef.set (ByteArray.emptyWithCapacity 0)
  leaveCallAudio isStallion
  callStateRef.set 0
  incActiveRef.set false
  callElapsedRef.set 0
  lastRtpTxMsRef.set 0
  resetJitterBuffer
  uiDirtyRef.set true

def hangupOrDecline (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool) : BaseIO Bool := do
  let (_, _, vcs, _, _, _, _, _) ← ModemAims.getVolteUiStatus
  if vcs != 0 && vcs != 4 then
    let ok ← ModemAims.hangupOrDecline
    syncVolteAudioState isStallion false
    uiDirtyRef.set true
    pulseClick isStallion
    return ok
  let cs ← callStateRef.get
  if ← qemuSimRef.get then
    if cs != 0 then
      callStateRef.set 0
      callerLenRef.set 0
      callElapsedRef.set 0
      return true
    return false
  let inc ← incActiveRef.get
  let mut sent := false
  if cs == 5 && inc then
    sent ← sendIncomingReply wRef 603
  else if cs == 3 && inc then
    sent ← sendIncomingBye wRef
  else if cs == 1 || cs == 2 || cs == 3 then
    if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
      let ascii ← dialAsciiRef.get
      let pIp ← peerIpRef.get
      let pPort ← peerPortRef.get
      let effPort := if pPort != 0 then pPort else 5060
      let dMacHi ← peerMacHiRef.get
      let dMacLo ← peerMacLoRef.get
      let cid ← callIdRef.get
      let curCseq ← callCseqRef.get
      let cseq := curCseq + 1
      callCseqRef.set cseq
      let dlgTo ← dialogToRef.get
      let flen ←
        if (← sipModeRef.get) != 0 && dlgTo.size > 0 then
          let dom := (← getDualSipCfg).outDom
          let cUri ← dialogContactRef.get
          let reqUri := if cUri.size > 0 then cUri else buildSipTargetUri ascii dom pIp effPort
          let br := (cid ^^^ cseq ^^^ 0xBEEF) &&& 0xFFFF
          SipPhone.buildSipDialogReq true myMacHi myMacLo dMacHi dMacLo myIp pIp effPort cid cseq br
            reqUri (← sipUserRef.get) dom dlgTo (← dialogRouteRef.get)
        else
          let nLen ← stageDialAsciiToRx ascii
          SipPhone.buildSipAckOrByePort 1 myMacHi myMacLo dMacHi dMacLo
            myIp pIp effPort cid cseq nLen
      lastByeLenRef.set flen.toUInt32
      sent ← sendBuiltSip wRef flen
  resetCallToIdle isStallion
  pulseClick isStallion
  return sent

private def sendNon2xxAck (wRef : IO.Ref WifiKexec.WdevState) (ackCseq : UInt32) (toHdr : @& ByteArray) : BaseIO Unit := do
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return ()
  let pIp ← peerIpRef.get
  let pPort ← peerPortRef.get
  let effPort := if pPort != 0 then pPort else 5060
  let dMacHi ← peerMacHiRef.get
  let dMacLo ← peerMacLoRef.get
  let ascii ← dialAsciiRef.get
  let cid ← callIdRef.get
  let flen ←
    if (← sipModeRef.get) != 0 && toHdr.size > 0 then
      let dom := (← getDualSipCfg).outDom
      let reqUri := buildSipTargetUri ascii dom pIp effPort
      let br := SipPhone.inviteBranchForCseq cid ackCseq
      SipPhone.buildSipDialogReq false myMacHi myMacLo dMacHi dMacLo myIp pIp effPort cid ackCseq br
        reqUri (← sipUserRef.get) dom toHdr (ByteArray.emptyWithCapacity 0)
    else
      let nLen ← stageDialAsciiToRx ascii
      SipPhone.buildSipAckOrByePort 0 myMacHi myMacLo dMacHi dMacLo myIp pIp effPort cid ackCseq nLen
  let _ ← sendBuiltSip wRef flen

private def retryInviteWithChallenge (wRef : IO.Ref WifiKexec.WdevState) (ethLen32 : UInt32) : BaseIO Bool := do
  let ch ← SipPhone.parseAuthChallenge ethLen32
  if (ch >>> 63) == 0 then return false
  let (rlm, nnc) ← SipPhone.readChallengeRealmNonce ch
  let isProxy := ((ch >>> 48) &&& 1) != 0
  let hasQop  := ((ch >>> 49) &&& 1) != 0
  sipRealmRef.set rlm
  sipNonceRef.set nnc
  sipIsProxyAuthRef.set isProxy
  sipHasQopAuthRef.set hasQop
  sipCallAuthTryRef.set ((← sipCallAuthTryRef.get) + 1)
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return false
  let pIp ← peerIpRef.get
  let pPort ← peerPortRef.get
  let effPort := if pPort != 0 then pPort else 5060
  let dMacHi ← peerMacHiRef.get
  let dMacLo ← peerMacLoRef.get
  let ascii ← dialAsciiRef.get
  let cid ← callIdRef.get
  let curCseq ← callCseqRef.get
  let nextCseq := curCseq + 1
  callCseqRef.set nextCseq
  let cfgUser ← sipUserRef.get
  let sipDom := (← getDualSipCfg).outDom
  let sipPass ← sipPassRef.get
  applyWanSdpEndpoint (← sipModeRef.get)
  let lens ← SipPhone.stageAuthFields ascii cfgUser sipDom sipPass rlm nnc isProxy true hasQop
  let invLen ← SipPhone.buildSipInviteAuth myMacHi myMacLo dMacHi dMacLo myIp pIp effPort cid nextCseq lens
  SipPhone.zeroStageRx
  SipPhone.setSdpMediaEndpoint 0 0
  let nowRetry ← Hal.timeMs
  invNextRetryMsRef.set (nowRetry + 1000)
  invRetryCntRef.set 0
  sendBuiltSip wRef invLen

private def handleSipPacketInRxBuf (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool)
    (ethLen32 : UInt32) (srcMacHi srcMacLo srcIp : UInt32) : BaseIO Unit := do
  let rStNow ← regStateRef.get
  if rStNow == 1 || rStNow == 2 then
    let rsr ← SipPhone.parseSipResponse ethLen32 (← regCidRef.get)
    if (rsr >>> 63) != 0 then
      let rst := ((rsr >>> 32) &&& 0xFFFF).toUInt32
      let rxRegEth ← Hal.readBytes (← SipPhone.rxBufBaseRef.get) ethLen32
      let regMeta := SipPhone.parseSipRespMeta rxRegEth
      if regMeta.viaReceived != 0 && (← stunPubIpRef.get) == 0 then
        stunPubIpRef.set regMeta.viaReceived
      let curRegCseq ← regCseqRef.get
      if regMeta.cseq != 0 && regMeta.cseq != curRegCseq then
        return ()
      if rst == 200 then
        lastSipStatusRef.set 200
        regStateRef.set 2
        sipRegAuthTryRef.set 0
        sipRegConflictRetryRef.set 0
        -- Do not replay spent qop=auth nc=00000001 nonce on the next 45s REGISTER refresh
        if ← sipRegHasQopRef.get then
          sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)
        uiDirtyRef.set true
      else if (rst == 401 || rst == 407) && (← sipPassRef.get).size > 0 && (← sipRegAuthTryRef.get) < 2 then
        let ch ← SipPhone.parseAuthChallenge ethLen32
        if (ch >>> 63) != 0 then
          let (rlm, nnc) ← SipPhone.readChallengeRealmNonce ch
          sipRegRealmRef.set rlm
          sipRegNonceRef.set nnc
          sipRegIsProxyRef.set (((ch >>> 48) &&& 1) != 0)
          sipRegHasQopRef.set (((ch >>> 49) &&& 1) != 0)
          sipRegAuthTryRef.set ((← sipRegAuthTryRef.get) + 1)
          let _ ← sendRegister wRef
        else
          lastSipStatusRef.set rst
          sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)
          regStateRef.set 3
          uiDirtyRef.set true
      else if rst >= 400 then
        lastSipStatusRef.set rst
        sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)
        sipRegAuthTryRef.set 0
        if (rst == 409 || rst == 400 || rst == 500) && (← sipRegConflictRetryRef.get) == 0 then
          sipRegConflictRetryRef.set 1
          let _ ← rotateRegCid wRef
          let _ ← sendRegister wRef
        else
          regStateRef.set 3
          uiDirtyRef.set true
      return ()

  let cs ← callStateRef.get
  if cs != 0 && !(← incActiveRef.get) then
    let sr ← SipPhone.parseSipResponse ethLen32 (← callIdRef.get)
    if (sr >>> 63) != 0 then
      let isBye := ((sr >>> 48) &&& 1) != 0
      let st := ((sr >>> 32) &&& 0xFFFF).toUInt32
      let rport := (sr &&& 0xFFFF).toUInt32
      let rxEth ← Hal.readBytes (← SipPhone.rxBufBaseRef.get) ethLen32
      let rmeta := SipPhone.parseSipRespMeta rxEth
      if rmeta.viaReceived != 0 && (← stunPubIpRef.get) == 0 then
        stunPubIpRef.set rmeta.viaReceived
      if !isBye && st != 0 then
        lastSipStatusRef.set st
        sipRxCntRef.set ((← sipRxCntRef.get) + 1)
        let h0 ← sipHistRef.get
        if h0.length < 48 then
          let s := Nat.repr st.toNat
          sipHistRef.set (if h0 == "" then s else h0 ++ "," ++ s)
      if !isBye && st == 100 then
        -- RFC 3261 §17.1.1.2: ANY 1xx response MUST cancel Timer A INVITE retransmission!
        invNextRetryMsRef.set 0
      else if (st == 401 || st == 407) && (cs == 1 || cs == 2) then
        invNextRetryMsRef.set 0
        let curCseq ← callCseqRef.get
        let ackCseq := if rmeta.cseq != 0 then rmeta.cseq else curCseq
        -- Parse challenge BEFORE sendNon2xxAck / rx_buf reuse, then ACK exact CSeq+branch!
        let isStaleRetx := rmeta.cseq != 0 && rmeta.cseq < curCseq
        if isStaleRetx then
          sendNon2xxAck wRef ackCseq rmeta.toHdr
        else if (← sipPassRef.get).size > 0 && (← sipCallAuthTryRef.get) < 2 then
          -- Re-load rxEth after ACK so retryInviteWithChallenge reads original 407 challenge cleanly
          sendNon2xxAck wRef ackCseq rmeta.toHdr
          SipPhone.loadRxFrame rxEth
          if !(← retryInviteWithChallenge wRef ethLen32) then
            resetCallToIdle isStallion
            pulseClick isStallion
        else
          sendNon2xxAck wRef ackCseq rmeta.toHdr
          resetCallToIdle isStallion
          pulseClick isStallion
      else if isBye || st >= 400 then
        if !isBye && st >= 400 then
          let curCseq ← callCseqRef.get
          let ackCseq := if rmeta.cseq != 0 then rmeta.cseq else curCseq
          sendNon2xxAck wRef ackCseq rmeta.toHdr
        resetCallToIdle isStallion
        pulseClick isStallion
      else if st == 180 || st == 183 then
        invNextRetryMsRef.set 0
        if rport != 0 then callRtpPortRef.set rport
        let rIp ← SipPhone.parseSdpConnIp ethLen32
        if rIp != 0 then callRtpIpRef.set rIp
        -- Pre-open carrier LTE CGNAT RTP pinhole on 183 early-media SDP!
        let curRp ← callRtpPortRef.get
        let curRi ← callRtpIpRef.get
        if curRp != 0 then
          if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
            let pIp ← peerIpRef.get
            let dstRtpIp := if curRi != 0 then curRi else pIp
            let (dMacHi, dMacLo) ← match ← resolveMediaDstMacNonBlock wRef dstRtpIp with
              | some m => pure m
              | none   => pure (← peerMacHiRef.get, ← peerMacLoRef.get)
            let pLen ← SipPhone.buildRtpPcmu myMacHi myMacLo dMacHi dMacLo
              myIp dstRtpIp curRp (← rtpSeqRef.get) (← rtpTsRef.get) 0x5110C411 3
            let _ ← txBuiltFrame wRef pLen
        if cs != 2 then
          callStateRef.set 2
          uiDirtyRef.set true
      else if st == 200 then
        invNextRetryMsRef.set 0
        -- CRITICAL: never clobber a valid RTP port already learned from 180/183 SDP when 200 OK omits SDP!
        if rport != 0 then callRtpPortRef.set rport
        else if (← callRtpPortRef.get) == 0 then callRtpPortRef.set 5062
        let rIp ← SipPhone.parseSdpConnIp ethLen32
        if rIp != 0 then callRtpIpRef.set rIp
        if rmeta.toHdr.size > 0 then dialogToRef.set rmeta.toHdr
        if rmeta.contactUri.size > 0 then dialogContactRef.set rmeta.contactUri
        if rmeta.recordRoute.size > 0 then dialogRouteRef.set rmeta.recordRoute
        -- Send 200 OK ACK BEFORE enterCallAudio (~500ms AoC/amp setup) so ACK leaves in <1ms and avoids Timer G 200 retransmits
        if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
          let ascii ← dialAsciiRef.get
          let pIp ← peerIpRef.get
          let pPort ← peerPortRef.get
          let effPort := if pPort != 0 then pPort else 5060
          let dMacHi ← peerMacHiRef.get
          let dMacLo ← peerMacLoRef.get
          let cid ← callIdRef.get
          let curCseq ← callCseqRef.get
          let ackCseq := if rmeta.cseq != 0 then rmeta.cseq else curCseq
          let dlgTo ← dialogToRef.get
          let flen ←
            if (← sipModeRef.get) != 0 && dlgTo.size > 0 then
              let dom := (← getDualSipCfg).outDom
              let cUri ← dialogContactRef.get
              let reqUri := if cUri.size > 0 then cUri else buildSipTargetUri ascii dom pIp effPort
              let br := (cid ^^^ ackCseq ^^^ 0xAC20) &&& 0xFFFF
              SipPhone.buildSipDialogReq false myMacHi myMacLo dMacHi dMacLo myIp pIp effPort cid ackCseq br
                reqUri (← sipUserRef.get) dom dlgTo (← dialogRouteRef.get)
            else
              let nLen ← stageDialAsciiToRx ascii
              SipPhone.buildSipAckOrByePort 0 myMacHi myMacLo dMacHi dMacLo myIp pIp effPort cid ackCseq nLen
          lastAckLenRef.set flen.toUInt32
          let _ ← sendBuiltSip wRef flen
        if cs != 3 then
          let now ← Hal.timeMs
          callStateRef.set 3
          callStartMsRef.set now
          callElapsedRef.set 0
          rtpRxPktsRef.set 0
          rtpTxPktsRef.set 0
          lastRtpTxMsRef.set 0
          resetJitterBuffer
          lastElapsedTickMsRef.set now
          enterCallAudio isStallion
          pulseClick isStallion
        uiDirtyRef.set true
      return ()
    else
      let (rcd, ra1, ra2) ← SipPhone.diagnoseSipRespReject ethLen32 (← callIdRef.get)
      sipRejCntRef.set ((← sipRejCntRef.get) + 1)
      sipRejCodeRef.set rcd
      sipRejArg1Ref.set ra1
      sipRejArg2Ref.set ra2

  let inc ← SipPhone.parseSipIncoming ethLen32
  if (inc >>> 63) == 0 then return ()
  let mk := ((inc >>> 56) &&& (0x7F : UInt64)).toUInt32
  let digLen : UInt64 := (inc >>> 48) &&& (0xFF : UInt64)
  let sdpPort := ((inc >>> 16) &&& 0xFFFF).toUInt32
  let srcPort := (inc &&& 0xFFFF).toUInt32
  let txBase ← SipPhone.txBufBaseRef.get
  let incCtxBase ← SipPhone.incCtxBaseRef.get

  if mk == 1 then -- INVITE
    let sdpIp ← SipPhone.parseSdpConnIp ethLen32
    let curCs ← callStateRef.get
    if curCs == 0 || curCs == 4 then
      Hal.memmove incCtxBase (txBase + SipPhone.sipIncCtxOff) 400
      let nextTag := ((← incToTagRef.get) + 1) &&& 0xFFFF
      incToTagRef.set (if nextTag == 0 then 1 else nextTag)
      let bcd ← Hal.rdBe64 (incCtxBase + 352)
      let clampedLen : UInt64 := if digLen > 15 then 15 else digLen
      let cid32 ← Hal.rdBe32 (incCtxBase + 388)
      callerBcdRef.set bcd
      callerLenRef.set clampedLen
      peerIpRef.set srcIp
      peerPortRef.set (if srcPort != 0 then srcPort else 5060)
      peerMacHiRef.set srcMacHi
      peerMacLoRef.set srcMacLo
      incActiveRef.set true
      -- Set callRtpIpRef from incoming SDP `c=IN IP4` (0 if absent so LAN fallback to peerIpRef works)
      callRtpIpRef.set sdpIp
      callRtpPortRef.set (if sdpPort != 0 then sdpPort else 5062)
      callIdRef.set cid32
      callCseqRef.set 1
      callElapsedRef.set 0
      rtpRxPktsRef.set 0
      rtpTxPktsRef.set 0
      let now ← Hal.timeMs
      lastRingMsRef.set now
      callStateRef.set 5
      if !(← audioInitDoneRef.get) then
        callAudioPrepPendRef.set true
      let _ ← sendIncomingReply wRef 180
      pulseRing isStallion
      uiDirtyRef.set true
      autoSwitchPhoneRef.set true
    else
      let rxCid32 ← Hal.rdBe32 (txBase + SipPhone.sipIncCid32Off)
      if (← incActiveRef.get) && rxCid32 == (← callIdRef.get) then
        -- RFC 3261 Timer A retransmission of the active incoming INVITE: re-send 180/200 instead of 486!
        Hal.memmove (txBase + SipPhone.sipIncCtxOff) incCtxBase 400
        if curCs == 5 then
          let _ ← sendIncomingReply wRef 180
        else if curCs == 3 then
          let _ ← sendIncomingReply wRef 200
      else
        if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
          let flen ← SipPhone.buildSipIncomingReply 486 myMacHi myMacLo srcMacHi srcMacLo
            myIp srcIp (if srcPort != 0 then srcPort else 5060) (((← incToTagRef.get) + 7) &&& 0xFFFF)
          let _ ← sendBuiltSip wRef flen
        if ← incActiveRef.get then
          Hal.memmove (txBase + SipPhone.sipIncCtxOff) incCtxBase 400
  else if mk == 2 && (← callStateRef.get) == 5 then -- CANCEL
    let tag ← incToTagRef.get
    if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
      let f200 ← SipPhone.buildSipIncomingReply 200 myMacHi myMacLo srcMacHi srcMacLo
        myIp srcIp (if srcPort != 0 then srcPort else 5060) tag
      let _ ← sendBuiltSip wRef f200
      if ← incActiveRef.get then
        Hal.memmove (txBase + SipPhone.sipIncCtxOff) incCtxBase 400
      let f487 ← SipPhone.buildSipIncomingReply 487 myMacHi myMacLo srcMacHi srcMacLo
        myIp srcIp (if srcPort != 0 then srcPort else 5060) tag
      let _ ← sendBuiltSip wRef f487
    resetCallToIdle isStallion
    pulseClick isStallion
  else if mk == 3 then -- BYE
    if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
      let f200 ← SipPhone.buildSipIncomingReply 200 myMacHi myMacLo srcMacHi srcMacLo
        myIp srcIp (if srcPort != 0 then srcPort else 5060) (← incToTagRef.get)
      let _ ← sendBuiltSip wRef f200
    resetCallToIdle isStallion
    pulseClick isStallion

private partial def drainSipTlsMsgs (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool) (fuel : Nat) : BaseIO Unit := do
  if fuel == 0 then return ()
  let tot ← sipTlsRxLenRef.get
  if tot == 0 then return ()
  -- Skip leading CRLF keepalives
  let mut start : Nat := 0
  while start < tot do
    let b ← Hal.rd8 (sipTlsMsgPa + start.toUInt64)
    if b == 0x0D || b == 0x0A then start := start + 1 else break
  if start > 0 then
    let rem := tot - start
    if rem > 0 then Hal.memmove sipTlsMsgPa (sipTlsMsgPa + start.toUInt64) rem.toUInt64
    sipTlsRxLenRef.set rem
    drainSipTlsMsgs wRef isStallion (fuel - 1)
    return ()
  -- Find "\r\n\r\n" header terminator
  let mut hdrEnd : Nat := 0
  if tot >= 4 then
    for i in [0 : tot - 3] do
      let b0 ← Hal.rd8 (sipTlsMsgPa + i.toUInt64)
      let b1 ← Hal.rd8 (sipTlsMsgPa + (i + 1).toUInt64)
      let b2 ← Hal.rd8 (sipTlsMsgPa + (i + 2).toUInt64)
      let b3 ← Hal.rd8 (sipTlsMsgPa + (i + 3).toUInt64)
      if b0 == 0x0D && b1 == 0x0A && b2 == 0x0D && b3 == 0x0A then
        hdrEnd := i + 4
        break
  if hdrEnd == 0 then return ()
  -- Simple Content-Length check (scan hdr for "content-length:")
  let mut clVal : Nat := 0
  for i in [:hdrEnd] do
    if i + 15 <= hdrEnd then
      let b0 ← Hal.rd8 (sipTlsMsgPa + i.toUInt64)
      let b7 ← Hal.rd8 (sipTlsMsgPa + (i + 7).toUInt64)
      let b14 ← Hal.rd8 (sipTlsMsgPa + (i + 14).toUInt64)
      if (b0 == 0x43 || b0 == 0x63) && b7 == 0x2D && b14 == 0x3A then
        let mut q := i + 15
        while q < hdrEnd do
          let c ← Hal.rd8 (sipTlsMsgPa + q.toUInt64)
          if c == 0x20 || c == 0x09 then q := q + 1 else break
        let mut v : Nat := 0
        while q < hdrEnd do
          let c ← Hal.rd8 (sipTlsMsgPa + q.toUInt64)
          if c >= 0x30 && c <= 0x39 then v := v * 10 + (c - 0x30).toNat; q := q + 1
          else break
        clVal := v
        break
  let msgLen := hdrEnd + clVal
  if tot < msgLen then return ()
  let msgBytes ← Hal.readBytes sipTlsMsgPa msgLen.toUInt32
  let rem := tot - msgLen
  if rem > 0 then Hal.memmove sipTlsMsgPa (sipTlsMsgPa + msgLen.toUInt64) rem.toUInt64
  sipTlsRxLenRef.set rem
  let dstIp ← sipTlsDstIpRef.get
  let myIp ← sipTlsMyIpRef.get
  let dport ← sipTlsPortRef.get
  let synLen ← SipPhone.stageSyntheticSipRx dstIp myIp dport msgBytes
  handleSipPacketInRxBuf wRef isStallion synLen (← sipTlsDstMacHiRef.get) (← sipTlsDstMacLoRef.get) dstIp
  drainSipTlsMsgs wRef isStallion (fuel - 1)

private partial def feedSipTlsLoop
    (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) (tOff segLen pos : Nat) (ph0 : UInt8) : BaseIO Bool := do
  if pos >= segLen then return false
  let rem := segLen - pos
  let take := if rem <= 1500 then rem else 1500
  Tls13.writeRxSlice 0 eth (tOff + pos) take
  let fr ← Tls13.tlsFeedRx take.toUInt32
  Tls13.zeroRx take
  if (fr >>> 63) == 0 then return true
  let st := (fr >>> 56) &&& 0xF
  let txPend := ((fr >>> 32) &&& 0xFFFF).toNat
  let mut ptAv := ((fr >>> 16) &&& 0xFFFF).toNat
  let cons := (fr &&& 0xFFFF).toNat
  if txPend > 0 then
    flushSipTlsPendingTx wRef txPend
  while ptAv > 0 do
    let want := if ptAv <= 1500 then ptAv else 1500
    let got := (← Tls13.tlsReadPtChunk want.toUInt32).toNat
    if got == 0 then break
    let curLen ← sipTlsRxLenRef.get
    let space := if sipTlsMsgCap > curLen then sipTlsMsgCap - curLen else 0
    let cp := if got <= space then got else space
    if cp > 0 then
      Tls13.copyTxToPhys (sipTlsMsgPa + curLen.toUInt64) cp
      sipTlsRxLenRef.set (curLen + cp)
    Tls13.zeroTx got
    ptAv := ptAv - got
  if st == Tls13.stEstablished && ph0 != 3 then
    sipTlsPhaseRef.set 3
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    let _ ← sendRegister wRef
    Tls13.setBufBases sipTlsArenaPa sipTlsRxPa sipTlsTxPa
  if st == Tls13.stClosed then return true
  if cons == 0 then return false
  feedSipTlsLoop wRef eth tOff segLen (pos + cons) (← sipTlsPhaseRef.get)

private def handleSipTlsEth (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool) (eth : @& ByteArray) : BaseIO Unit := do
  let ph ← sipTlsPhaseRef.get
  if ph == 0 then return ()
  let dstIp ← sipTlsDstIpRef.get
  let myIp ← sipTlsMyIpRef.get
  let dstPort ← sipTlsPortRef.get
  let sport ← sipTlsSportRef.get
  let some seg := Beeper.parseTcpSegmentMeta eth dstIp myIp dstPort sport | return ()
  let segFlags := seg.flags
  let segSeq := seg.seq
  let segAck := seg.ack
  let segTOff := seg.tOff
  let segLen := seg.len
  if (segFlags &&& 0x04) != 0 then
    closeSipTlsSess wRef false
    sipTlsNextTryRef.set ((← Hal.timeMs) + 3000)
    return ()
  if ph == 1 then
    let mySeq0 ← sipTlsMySeqRef.get
    if (segFlags &&& 0x12) == 0x12 && segAck == mySeq0 then
      let w ← wRef.get
      let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return ()
      let srvSeq0 := segSeq + 1
      sipTlsSrvSeqRef.set srvSeq0
      let ackFrm := Beeper.buildIpv4TcpFrame (← sipTlsDstMacHiRef.get) (← sipTlsDstMacLoRef.get)
        myMacHi myMacLo myIp dstIp sport dstPort mySeq0 srvSeq0 0x10 32768 (ByteArray.emptyWithCapacity 0)
      let _ ← netTxFrameVc wRef ackFrm
      let sipHost := (← getDualSipCfg).outHost
      let spkiPin ← sipSpkiPinRef.get
      Tls13.setBufBases sipTlsArenaPa sipTlsRxPa sipTlsTxPa
      let _ ← Tls13.tlsInit 0
      if spkiPin.size == 32 then
        Tls13.writeRxBytes 0 spkiPin
        let _ ← Tls13.tlsSetPinRx
        Tls13.zeroRx 64
      Tls13.zeroRx 192
      Tls13.writeRxBytes 0 sipHost
      let rxPa := sipTlsRxPa
      Drbg.reseed w.devKey rxPa 0x564F4943 0x45544C53
      Drbg.fillPhys (rxPa + 128) 64 w.devKey rxPa
      let chLen := (← Tls13.tlsBuildClientHelloRx sipHost.size.toUInt32).toNat
      Tls13.zeroRx 192
      if chLen == 0 then
        closeSipTlsSess wRef false
        sipTlsNextTryRef.set ((← Hal.timeMs) + 5000)
        return ()
      let chBytes ← Tls13.readTxBytes chLen
      Tls13.zeroTx chLen
      sendTcpChunkOnSipTls wRef chBytes
      sipTlsRxLenRef.set 0
      sipTlsPhaseRef.set 2
      Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
  else
    let srvSeq ← sipTlsSrvSeqRef.get
    if segLen > 0 then
      if segSeq == srvSeq then
        let srvSeq' := srvSeq + segLen.toUInt32
        sipTlsSrvSeqRef.set srvSeq'
        let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return ()
        let ackFrm := Beeper.buildIpv4TcpFrame (← sipTlsDstMacHiRef.get) (← sipTlsDstMacLoRef.get)
          myMacHi myMacLo myIp dstIp sport dstPort (← sipTlsMySeqRef.get) srvSeq' 0x10 32768 (ByteArray.emptyWithCapacity 0)
        let _ ← netTxFrameVc wRef ackFrm
        Tls13.setBufBases sipTlsArenaPa sipTlsRxPa sipTlsTxPa
        let closed ← feedSipTlsLoop wRef eth segTOff segLen 0 ph
        Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
        if !closed then
          drainSipTlsMsgs wRef isStallion 4
        if closed then
          closeSipTlsSess wRef false
          sipTlsNextTryRef.set ((← Hal.timeMs) + 3000)
      else
        let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return ()
        let ackFrm := Beeper.buildIpv4TcpFrame (← sipTlsDstMacHiRef.get) (← sipTlsDstMacLoRef.get)
          myMacHi myMacLo myIp dstIp sport dstPort (← sipTlsMySeqRef.get) srvSeq 0x10 32768 (ByteArray.emptyWithCapacity 0)
        let _ ← netTxFrameVc wRef ackFrm
    if (segFlags &&& 0x01) != 0 then
      closeSipTlsSess wRef false
      sipTlsNextTryRef.set ((← Hal.timeMs) + 3000)

initialize sipTlsStartMsRef        : IO.Ref UInt64 ← IO.mkRef 0
initialize lastRouteEpochRef       : IO.Ref UInt32 ← IO.mkRef 0
initialize lastRouteTagRef         : IO.Ref String ← IO.mkRef "none"
initialize sipDnsPendingRef        : IO.Ref Bool   ← IO.mkRef false
initialize sipDnsTxIdRef           : IO.Ref UInt16 ← IO.mkRef 0
initialize sipDnsSportRef          : IO.Ref UInt16 ← IO.mkRef 0
initialize sipDnsIpRef             : IO.Ref UInt32 ← IO.mkRef 0
initialize regDnsPendingRef        : IO.Ref Bool   ← IO.mkRef false
initialize regDnsTxIdRef           : IO.Ref UInt16 ← IO.mkRef 0
initialize regDnsSportRef          : IO.Ref UInt16 ← IO.mkRef 0
initialize regNextDnsMsRef         : IO.Ref UInt64 ← IO.mkRef 0
initialize routeOutDnsDirtyRef     : IO.Ref Bool   ← IO.mkRef false
initialize routeRegDnsDirtyRef     : IO.Ref Bool   ← IO.mkRef false
initialize routeReRegDeadlineMsRef : IO.Ref UInt64 ← IO.mkRef 0

private def fmtIpv4Vc (ip : UInt32) : String :=
  Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++ Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++ Nat.repr (ip &&& 0xFF).toNat

private def sendSipDnsQueryNonBlock (wRef : IO.Ref WifiKexec.WdevState) (host : @& ByteArray) (forReg : Bool) : BaseIO Bool := do
  if let some litIp := Beeper.parseIpv4Literal? host then
    if forReg then
      regIpRef.set litIp
      regDnsPendingRef.set false
      routeRegDnsDirtyRef.set false
    else
      gwIpRef.set litIp
      sipDnsPendingRef.set false
      routeOutDnsDirtyRef.set false
    return true
  let some (myIp, myMacHi, myMacLo, _, dnsIp) ← Modem.netCfg wRef | return false
  let effDns := if dnsIp != 0 then dnsIp else 0x01010101
  let some (dMacHi, dMacLo) ← tryGetGwMacNonBlock wRef effDns | return false
  let sport ← nextSipTlsPort
  let txId : UInt16 := sport ^^^ (if forReg then 0x5247 else 0x5150)
  match Beeper.buildDnsQueryA txId host with
  | none => return false
  | some qPay =>
    let frm := Beeper.buildIpv4UdpFrame dMacHi dMacLo myMacHi myMacLo myIp effDns sport 53 qPay
    if !(← netTxFrameVc wRef frm) then return false
    if forReg then
      regDnsTxIdRef.set txId
      regDnsSportRef.set sport
      regDnsPendingRef.set true
    else
      sipDnsTxIdRef.set txId
      sipDnsSportRef.set sport
      sipDnsIpRef.set effDns
      sipDnsPendingRef.set true
    return true

def onRxEth (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool) (eth : @& ByteArray) : BaseIO Unit := do
  -- Non-blocking ARP reply capture for SIP next-hop MAC
  if eth.size >= 42 && SiloPlatform.read16Be eth 12 == 0x0806 then
    let arpTgt ← sipArpPendingIpRef.get
    if arpTgt != 0 then
      let op := SiloPlatform.read16Be eth 20
      let spa := SiloPlatform.read32Be eth 28
      if op == 2 && spa == arpTgt then
        let mHi : UInt32 := ((eth.get! 22).toUInt32 <<< 8) ||| (eth.get! 23).toUInt32
        let mLo : UInt32 := ((eth.get! 24).toUInt32 <<< 24) ||| ((eth.get! 25).toUInt32 <<< 16) |||
                            ((eth.get! 26).toUInt32 <<< 8) ||| (eth.get! 27).toUInt32
        gwMacHiRef.set mHi
        gwMacLoRef.set mLo
        sipArpPendingIpRef.set 0
  if (← sipModeRef.get) == 2 then
    handleSipTlsEth wRef isStallion eth
  if eth.size < 42 || eth.size > 1518 then return ()
  if eth.get! 12 != 0x08 || eth.get! 13 != 0x00 then return ()
  if (eth.get! 14 &&& 0xF0) != 0x40 || (eth.get! 14 &&& 0x0F) < 5 then return ()
  if eth.get! 23 != 17 then return ()
  let ihlBytes := (eth.get! 14 &&& 0x0F).toNat * 4
  let udpOff := 14 + ihlBytes
  if eth.size < udpOff + 8 then return ()
  let srcPort := ((eth.get! udpOff).toUInt32 <<< 8) ||| (eth.get! (udpOff + 1)).toUInt32
  let dstPort := ((eth.get! (udpOff + 2)).toUInt32 <<< 8) ||| (eth.get! (udpOff + 3)).toUInt32
  -- Non-blocking DNS A reply capture for outbound WAN SIP host (`gwIpRef`)
  if (← sipDnsPendingRef.get) && srcPort == 53 && dstPort == (← sipDnsSportRef.get).toUInt32 then
    let uLen := (((eth.get! (udpOff + 4)).toUInt32 <<< 8) ||| (eth.get! (udpOff + 5)).toUInt32).toNat
    let dOff := udpOff + 8
    if uLen >= 12 && dOff + (uLen - 8) <= eth.size then
      let mut pay := ByteArray.emptyWithCapacity (uLen - 8)
      for i in [:(uLen - 8)] do pay := pay.push (eth.get! (dOff + i))
      if let some ip := Beeper.parseDnsAnswerA pay (← sipDnsTxIdRef.get) then
        gwIpRef.set ip
        sipDnsPendingRef.set false
        routeOutDnsDirtyRef.set false
        if !(← getDualSipCfg).hasSeparateReg then
          lastRegMsRef.set 0
        sipTlsNextTryRef.set 0
    return ()
  -- Non-blocking DNS A reply capture for inbound registrar SIP host (`regIpRef`)
  if (← regDnsPendingRef.get) && srcPort == 53 && dstPort == (← regDnsSportRef.get).toUInt32 then
    let uLen := (((eth.get! (udpOff + 4)).toUInt32 <<< 8) ||| (eth.get! (udpOff + 5)).toUInt32).toNat
    let dOff := udpOff + 8
    if uLen >= 12 && dOff + (uLen - 8) <= eth.size then
      let mut pay := ByteArray.emptyWithCapacity (uLen - 8)
      for i in [:(uLen - 8)] do pay := pay.push (eth.get! (dOff + i))
      if let some ip := Beeper.parseDnsAnswerA pay (← regDnsTxIdRef.get) then
        regIpRef.set ip
        regDnsPendingRef.set false
        routeRegDnsDirtyRef.set false
        lastRegMsRef.set 0
    return ()
  let gwPort32 := (← gwPortRef.get).toUInt32
  if dstPort != 5060 && dstPort != 5062 && dstPort != gwPort32 then return ()

  SipPhone.loadRxFrame eth
  let srcMacHi : UInt32 := ((eth.get! 6).toUInt32 <<< 8) ||| (eth.get! 7).toUInt32
  let srcMacLo : UInt32 := ((eth.get! 8).toUInt32 <<< 24) ||| ((eth.get! 9).toUInt32 <<< 16) |||
                           ((eth.get! 10).toUInt32 <<< 8) ||| (eth.get! 11).toUInt32
  let srcIp : UInt32 := SiloPlatform.read32Be eth 26
  let curGwIp ← gwIpRef.get
  let curRegIp ← regIpRef.get
  if srcIp != 0 && ((curGwIp != 0 && srcIp == curGwIp) || (curRegIp != 0 && srcIp == curRegIp)) then
    gwMacHiRef.set srcMacHi
    gwMacLoRef.set srcMacLo

  if dstPort == 5062 then
    -- RFC 5389 STUN Binding Response (type 0x0101, magic 0x2112A442) on local RTP port 5062
    let uLen := (((eth.get! (udpOff + 4)).toUInt32 <<< 8) ||| (eth.get! (udpOff + 5)).toUInt32).toNat
    let pOff := udpOff + 8
    if uLen >= 28 && pOff + (uLen - 8) <= eth.size &&
       eth.get! pOff == 0x01 && eth.get! (pOff + 1) == 0x01 then
      let pSz := uLen - 8
      let mut pay := ByteArray.emptyWithCapacity pSz
      for i in [:pSz] do pay := pay.push (eth.get! (pOff + i))
      if let some (pubIp, pubPt) := SipPhone.parseStunBindingResp pay 0x51105701 0xCAFEBABE (← stunTxSeqRef.get) then
        stunPubIpRef.set pubIp
        stunPubPortRef.set pubPt
        -- Immediately re-REGISTER as soon as STUN maps after a Wi-Fi <-> LTE route switch!
        if (← routeReRegDeadlineMsRef.get) != 0 then
          routeReRegDeadlineMsRef.set 0
          lastRegMsRef.set 0
          let _ ← sendRegister wRef
        return ()
    if (← callStateRef.get) == 3 then
      let voipUp ← Aoc.isVoipReady
      let rxOk ←
        if voipUp then
          let nDec ← SipPhone.decodeRtpPcmBuf eth.size.toUInt32
          if nDec > 0 && eth.size >= udpOff + 12 then
            let seq16 : UInt16 := (((eth.get! (udpOff + 10)).toUInt16 <<< 8) ||| (eth.get! (udpOff + 11)).toUInt16)
            let txBase ← SipPhone.txBufBaseRef.get
            let nBytes := if nDec > 256 then (512 : UInt32) else nDec * 2
            let pcm ← Hal.readBytes txBase nBytes
            let jb0 ← rtpJitterRef.get
            rtpJitterRef.set (jitterPushPure jb0 seq16 nDec pcm)
            pure true
          else pure false
        else
          let rr ← SipPhone.parseRtpPcmu eth.size.toUInt32 5062
          pure ((rr >>> 63) != 0)
      if rxOk then
        let prevRx ← rtpRxPktsRef.get
        let rxN := prevRx + 1
        rtpRxPktsRef.set rxN
        if rxN == 1 || (rxN % 25) == 0 then
          uiDirtyRef.set true
    return ()

  handleSipPacketInRxBuf wRef isStallion eth.size.toUInt32 srcMacHi srcMacLo srcIp

def tick (wRef : IO.Ref WifiKexec.WdevState) (isStallion : Bool) : BaseIO (Bool × Bool) := do
  let now ← Hal.timeMs
  if ← qemuSimRef.get then
    let cs ← callStateRef.get
    if cs == 2 && now >= (← callStartMsRef.get) + 1200 then
      callStateRef.set 3
      callStartMsRef.set now
      callElapsedRef.set 0
      lastElapsedTickMsRef.set now
      uiDirtyRef.set true
    else if cs == 3 then
      let prev ← lastElapsedTickMsRef.get
      if now >= prev + 1000 then
        lastElapsedTickMsRef.set now
        callElapsedRef.set ((now - (← callStartMsRef.get)) / 1000).toUInt32
        uiDirtyRef.set true
    let dirty ← uiDirtyRef.swap false
    let autoSw ← autoSwitchPhoneRef.swap false
    return (dirty, autoSw)
  let cfg ← getDualSipCfg
  let mode ← sipModeRef.get
  let ep ← Modem.refreshRouteEpoch wRef
  if ep != (← lastRouteEpochRef.get) then
    lastRouteEpochRef.set ep
    lastRouteTagRef.set (← Modem.activeRouteTag wRef)
    gwMacHiRef.set 0
    gwMacLoRef.set 0
    sipArpPendingIpRef.set 0
    sipDnsPendingRef.set false
    sipNextDnsMsRef.set 0
    regDnsPendingRef.set false
    regNextDnsMsRef.set 0
    if mode != 0 then
      if cfg.outHost.size > 0 && (Beeper.parseIpv4Literal? cfg.outHost).isNone then
        routeOutDnsDirtyRef.set true
      if cfg.hasSeparateReg && cfg.regHost.size > 0 && (Beeper.parseIpv4Literal? cfg.regHost).isNone then
        routeRegDnsDirtyRef.set true
    sipRealmRef.set (ByteArray.emptyWithCapacity 0)
    sipNonceRef.set (ByteArray.emptyWithCapacity 0)
    sipCallAuthTryRef.set 0
    sipRegRealmRef.set (ByteArray.emptyWithCapacity 0)
    sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)
    sipRegAuthTryRef.set 0
    stunPubIpRef.set 0
    stunPubPortRef.set 0
    stunNextTxMsRef.set now
    sipNextKaMsRef.set now
    closeSipTlsSess wRef false
    sipTlsNextTryRef.set 0
    lastRegMsRef.set 0
    if isPstnTrunkNoRegPure mode cfg then
      if (← regStateRef.get) != 2 then
        regStateRef.set 2
        uiDirtyRef.set true
      routeReRegDeadlineMsRef.set 0
    else
      if (← regStateRef.get) != 0 then
        regStateRef.set 0
        uiDirtyRef.set true
      if mode != 0 && (← Modem.isNetReady wRef) then
        routeReRegDeadlineMsRef.set (now + 1500)
      else
        routeReRegDeadlineMsRef.set 0
  -- 8s handshake timeout for TLS phase 1 (SYN) / phase 2 (ClientHello) so dead links never wedge SIP!
  let curTlsPh ← sipTlsPhaseRef.get
  if (curTlsPh == 1 || curTlsPh == 2) && now >= (← sipTlsStartMsRef.get) + 8000 then
    closeSipTlsSess wRef false
    sipTlsNextTryRef.set (now + 3000)
  let netReady ← Modem.isNetReady wRef
  if netReady && ((← gwIpRef.get) == 0 || (← routeOutDnsDirtyRef.get)) &&
     cfg.outHost.size > 0 && now >= (← sipNextDnsMsRef.get) then
    let sent ← sendSipDnsQueryNonBlock wRef cfg.outHost false
    sipNextDnsMsRef.set (now + (if sent then 4000 else 250))
  if netReady && cfg.hasSeparateReg && ((← regIpRef.get) == 0 || (← routeRegDnsDirtyRef.get)) &&
     cfg.regHost.size > 0 && now >= (← regNextDnsMsRef.get) then
    let sent ← sendSipDnsQueryNonBlock wRef cfg.regHost true
    regNextDnsMsRef.set (now + (if sent then 4000 else 250))
  let gwIp ← gwIpRef.get
  let effRegIp ← if cfg.hasSeparateReg then regIpRef.get else pure gwIp
  let wChk ← wRef.get
  let wifiUp := wChk.active && wChk.dhcpIp != 0
  let lanSipBlockedOnLte := !wifiUp && effRegIp != 0 && isRfc1918Ip effRegIp
  if lanSipBlockedOnLte then
    if (← regStateRef.get) != 0 then
      regStateRef.set 0
      uiDirtyRef.set true
  else if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
    -- RFC 5389 STUN NAT discovery + keepalive from UDP 5062 (runs before REGISTER so STUN fires immediately on route switch!)
    if mode != 0 && ((← callStateRef.get) == 0 || (← stunPubIpRef.get) == 0) && now >= (← stunNextTxMsRef.get) then
      let mapped := (← stunPubIpRef.get) != 0 && (← stunPubPortRef.get) != 0
      let useAlt ← stunTryAltRef.get
      let stunIp : UInt32 := if useAlt then 0x4A7DFA81 else 0xA29FCF00 -- stun.l.google.com / stun.cloudflare.com
      let stunPort : UInt16 := if useAlt then 19302 else 3478
      match ← tryGetGwMacNonBlock wRef stunIp with
      | some (dMacHi, dMacLo) =>
        let seq := (← stunTxSeqRef.get) + 1
        stunTxSeqRef.set seq
        let reqPay := SipPhone.buildStunBindingReq 0x51105701 0xCAFEBABE seq
        let frm := Beeper.buildIpv4UdpFrame dMacHi dMacLo myMacHi myMacLo myIp stunIp 5062 stunPort reqPay
        let _ ← netTxFrameVc wRef frm
        if !mapped then stunTryAltRef.set (!useAlt)
        stunNextTxMsRef.set (now + (if mapped then 20000 else 1500))
      | none =>
        stunNextTxMsRef.set (now + 500)

    if gwIp != 0 && mode == 2 && (← sipTlsPhaseRef.get) == 0 && now >= (← sipTlsNextTryRef.get) then
      match ← tryGetGwMacNonBlock wRef gwIp with
      | some (dMacHi, dMacLo) =>
        let sport ← nextSipTlsPort
        let dport := let p := (← gwPortRef.get); if p == 0 then 5061 else p
        let wNow ← wRef.get
        let iss ← Drbg.nextUInt32 0x53495054 wNow.devKey
        let synFrm := Beeper.buildIpv4TcpFrame dMacHi dMacLo myMacHi myMacLo myIp gwIp
          sport dport iss 0 0x02 32768 (ByteArray.emptyWithCapacity 0)
        let _ ← netTxFrameVc wRef synFrm
        sipTlsDstMacHiRef.set dMacHi
        sipTlsDstMacLoRef.set dMacLo
        sipTlsDstIpRef.set gwIp
        sipTlsMyIpRef.set myIp
        sipTlsSportRef.set sport
        sipTlsPortRef.set dport
        sipTlsMySeqRef.set (iss + 1)
        sipTlsStartMsRef.set now
        sipTlsPhaseRef.set 1
      | none =>
        sipTlsNextTryRef.set (now + 500)

    if effRegIp != 0 then
      let reRegDl ← routeReRegDeadlineMsRef.get
      if reRegDl != 0 && ((← stunPubIpRef.get) != 0 || now >= reRegDl) then
        routeReRegDeadlineMsRef.set 0
      if (← routeReRegDeadlineMsRef.get) == 0 then
        let rSt ← regStateRef.get
        let lastReg ← lastRegMsRef.get
        let dueReg :=
          rSt == 0 ||
          (rSt == 1 && now - lastReg >= 15000) ||
          (rSt == 3 && now - lastReg >= 45000) ||
          (rSt == 2 && now - lastReg >= 45000)
        if dueReg && (mode != 2 || (← sipTlsPhaseRef.get) == 3) then
          if mode == 2 || (← tryGetGwMacNonBlock wRef effRegIp).isSome then
            if rSt == 3 then
              sipRegConflictRetryRef.set 0
              let _ ← rotateRegCid wRef
            resetRegAuthBudgetForCycle
            let _ ← sendRegister wRef
      if (mode == 1 || mode == 2) && now >= (← sipNextKaMsRef.get) then
        sipNextKaMsRef.set (now + 25000)
        let ka := "\r\n\r\n".toUTF8
        if mode == 2 && (← sipTlsPhaseRef.get) == 3 then
          let _ ← sendSipTlsAppBytes wRef ka
        else if mode == 1 then
          match ← tryGetGwMacNonBlock wRef effRegIp with
          | some (dMacHi, dMacLo) =>
            let dport := let p := (← gwPortRef.get); if p == 0 then 5060 else p
            let kaFrm := Beeper.buildIpv4UdpFrame dMacHi dMacLo myMacHi myMacLo myIp effRegIp 5060 dport ka
            let _ ← netTxFrameVc wRef kaFrm
          | none => pure ()

    let cs ← callStateRef.get
    if cs == 1 then
      -- RFC 3261 Timer A/B: 12s timeout if no SIP response at all, 45s PSTN ring/routing timeout once 100 Trying arrived
      let tStart ← invStartMsRef.get
      let dialTmoMs : UInt64 := if (← lastSipStatusRef.get) == 0 then 12000 else 45000
      if tStart != 0 && now >= tStart + dialTmoMs then
        lastCallErrRef.set 4
        resetCallToIdle isStallion
      else if mode != 2 then
        let rCnt ← invRetryCntRef.get
        let nextR ← invNextRetryMsRef.get
        if rCnt < 3 && nextR != 0 && now >= nextR then
          let pIp ← peerIpRef.get
          let pPort ← peerPortRef.get
          let effPort := if pPort != 0 then pPort else 5060
          let dMacHi ← peerMacHiRef.get
          let dMacLo ← peerMacLoRef.get
          let ascii ← dialAsciiRef.get
          let cid ← callIdRef.get
          let curCseq ← callCseqRef.get
          let cfgUser ← sipUserRef.get
          applyWanSdpEndpoint mode
          let flen ←
            if cfgUser.size > 0 then
              let sipDom := cfg.outDom
              let sipPass ← sipPassRef.get
              let rlm ← sipRealmRef.get
              let nnc ← sipNonceRef.get
              let doAuth := sipPass.size > 0 && rlm.size > 0 && nnc.size > 0
              let lens ← SipPhone.stageAuthFields ascii cfgUser sipDom sipPass rlm nnc (← sipIsProxyAuthRef.get) doAuth (← sipHasQopAuthRef.get)
              let f ← SipPhone.buildSipInviteAuth myMacHi myMacLo dMacHi dMacLo myIp pIp effPort cid curCseq lens
              SipPhone.zeroStageRx
              pure f
            else
              let nLen ← stageDialAsciiToRx ascii
              if nLen == 0 then pure 0
              else SipPhone.buildSipInvitePort myMacHi myMacLo dMacHi dMacLo myIp pIp effPort cid curCseq nLen
          SipPhone.setSdpMediaEndpoint 0 0
          let _ ← sendBuiltSip wRef flen
          let nextCnt := rCnt + 1
          invRetryCntRef.set nextCnt
          let backoffMs : UInt64 := if nextCnt == 1 then 1000 else 2000
          invNextRetryMsRef.set (now + backoffMs)
    else if cs == 5 then
      if now - (← lastRingMsRef.get) >= 2500 then
        lastRingMsRef.set now
        let _ ← sendIncomingReply wRef 180
        pulseRing isStallion
    else if cs == 3 then
      let lastTx ← lastRtpTxMsRef.get
      let (due20, nextAnchor) := advanceRtpTxAnchor lastTx now
      if due20 then
        lastRtpTxMsRef.set nextAnchor
        -- Drain 1 frame (20 ms) from adaptive 2-4 frame (40-80 ms) RTP downlink jitter buffer
        if ← Aoc.isVoipReady then
          let (slotOpt, jb1) := jitterPopPure (← rtpJitterRef.get)
          rtpJitterRef.set jb1
          if let some sl := slotOpt then
            let txBase ← SipPhone.txBufBaseRef.get
            Hal.writeBytes (txBase + 512) sl.pcm 0 sl.pcm.size.toUInt32
            let _ ← Aoc.writeVoipDownlink8kUpsampled sl.nSamples
        let seq ← rtpSeqRef.get
        let ts ← rtpTsRef.get
        let pIp ← peerIpRef.get
        let ri ← callRtpIpRef.get
        let rtpIp := if ri != 0 then ri else pIp
        let rPort ← callRtpPortRef.get
        let (dMacHi, dMacLo) ← match ← resolveMediaDstMacNonBlock wRef rtpIp with
          | some m => pure m
          | none   => pure (← peerMacHiRef.get, ← peerMacLoRef.get)
        let dPort := if rPort != 0 then rPort else 5062
        let flen ←
          if ← Aoc.isVoipReady then
            let ur ← Aoc.readVoipUplinkFrame 160
            let cnt := (ur &&& 0xFFFF).toUInt32
            if (ur >>> 63) != 0 && cnt > 0 then
              SipPhone.buildRtpPcmBuf myMacHi myMacLo dMacHi dMacLo myIp rtpIp dPort seq ts 0x5110C411 cnt
            else
              SipPhone.buildRtpPcmu myMacHi myMacLo dMacHi dMacLo myIp rtpIp dPort seq ts 0x5110C411 0
          else
            SipPhone.buildRtpPcmu myMacHi myMacLo dMacHi dMacLo myIp rtpIp dPort seq ts 0x5110C411 0
        if ← txBuiltFrame wRef flen then
          rtpSeqRef.set ((seq + 1) &&& 0xFFFF)
          rtpTsRef.set (ts + 160)
          rtpTxPktsRef.set ((← rtpTxPktsRef.get) + 1)
      if now - (← lastElapsedTickMsRef.get) >= 1000 then
        lastElapsedTickMsRef.set now
        let el := ((now - (← callStartMsRef.get)) / 1000).toUInt32
        callElapsedRef.set el
        uiDirtyRef.set true

  -- Track VoLTE (AIMS) state transitions, incoming ring, elapsed ticker & cellular AoC audio
  let (_, _, vcs, _, vAud, _, _, _) ← ModemAims.getVolteUiStatus
  let prevVcs ← prevVolteCallStateRef.get
  if vcs != prevVcs then
    prevVolteCallStateRef.set vcs
    uiDirtyRef.set true
    if vcs == 5 then
      lastRingMsRef.set now
      pulseRing isStallion
      autoSwitchPhoneRef.set true
  else if vcs == 5 && now >= (← lastRingMsRef.get) + 2500 then
    lastRingMsRef.set now
    pulseRing isStallion
  else if vcs == 3 && now >= (← lastVolteTickMsRef.get) + 1000 then
    lastVolteTickMsRef.set now
    uiDirtyRef.set true
  if !vAud && (← volteCallAudioActiveRef.get) then
    syncVolteAudioState isStallion false

  let csNow ← callStateRef.get
  if (csNow == 1 || csNow == 2 || csNow == 5) && !(← uiDirtyRef.get) && !(← autoSwitchPhoneRef.get) && (← callAudioPrepPendRef.get) then
    callAudioPrepPendRef.set false
    let _ ← ensureCallAudioReady isStallion

  let dirty ← uiDirtyRef.get
  let autoSw ← autoSwitchPhoneRef.get
  if dirty then uiDirtyRef.set false
  if autoSw then autoSwitchPhoneRef.set false
  return (dirty, autoSw)

def getUiStatus : BaseIO (Bool × Bool × UInt8 × UInt32 × UInt32 × Bool × UInt64 × UInt64) := do
  let regSt ← regStateRef.get
  let cs ← callStateRef.get
  let (_, aimsReg, vcs, _, vAud, vBcd, vLen, _) ← ModemAims.getVolteUiStatus
  let vInCall := vcs == 1 || vcs == 2 || vcs == 3 || vcs == 5
  let aud ← audioInitDoneRef.get
  if vInCall || (cs == 0 && (← callRouteRef.get) == 1 && !(← qemuSimRef.get)) then
    let vEl ← ModemAims.getCallElapsedSec
    return (aimsReg, vInCall, vcs, vEl, 0, aud || vAud, vBcd, vLen)
  let sipOk := regSt == 2
  let inCall := cs == 1 || cs == 2 || cs == 3 || cs == 5
  let el ← callElapsedRef.get
  let rtpTot := (← rtpRxPktsRef.get) + (← rtpTxPktsRef.get)
  let bcd ← callerBcdRef.get
  let clen ← callerLenRef.get
  return (sipOk, inCall, cs, el, rtpTot, aud, bcd, clen)

def getCallState : BaseIO UInt8 := do
  let cs ← callStateRef.get
  if cs != 0 then return cs
  let (_, _, vcs, _, _, _, _, _) ← ModemAims.getVolteUiStatus
  return vcs

def statusString : BaseIO String := do
  let rSt ← regStateRef.get
  let cs ← callStateRef.get
  let rxP ← rtpRxPktsRef.get
  let txP ← rtpTxPktsRef.get
  let el ← callElapsedRef.get
  let aud ← audioInitDoneRef.get
  let mode ← sipModeRef.get
  let gwIp ← gwIpRef.get
  let tlsPh ← sipTlsPhaseRef.get
  let route ← lastRouteTagRef.get
  let rSel ← callRouteRef.get
  let rPort ← callRtpPortRef.get
  let rIpSet := (← callRtpIpRef.get) != 0
  let voipRdy ← Aoc.isVoipReady
  let lastSt ← lastSipStatusRef.get
  let sRx ← sipRxCntRef.get
  let sRej ← sipRejCntRef.get
  let sRc ← sipRejCodeRef.get
  let sR1 ← sipRejArg1Ref.get
  let sR2 ← sipRejArg2Ref.get
  let sAck ← lastAckLenRef.get
  let sBye ← lastByeLenRef.get
  let sHist ← sipHistRef.get
  let stunOk := (← stunPubIpRef.get) != 0
  let stunPt ← stunPubPortRef.get
  let regIpSet := (← regIpRef.get) != 0
  return "SIP STATUS: reg=" ++ Nat.repr rSt.toNat ++
    " state=" ++ Nat.repr cs.toNat ++
    " lastSt=" ++ Nat.repr lastSt.toNat ++
    " sipRx=" ++ Nat.repr sRx.toNat ++ "/" ++ Nat.repr sRej.toNat ++
    " rej=" ++ Nat.repr sRc.toNat ++ ":" ++ Nat.repr sR1.toNat ++ ":" ++ Nat.repr sR2.toNat ++
    " ab=" ++ Nat.repr sAck.toNat ++ "/" ++ Nat.repr sBye.toNat ++
    " hist=" ++ (if sHist == "" then "-" else sHist) ++
    " stun=" ++ (if stunOk then "1" else "0") ++
    " stunPt=" ++ Nat.repr stunPt.toNat ++
    " regIpSet=" ++ (if regIpSet then "1" else "0") ++
    " rtpRx=" ++ Nat.repr rxP.toNat ++
    " rtpTx=" ++ Nat.repr txP.toNat ++
    " rtpPort=" ++ Nat.repr rPort.toNat ++
    " rtpIpSet=" ++ (if rIpSet then "1" else "0") ++
    " elapsed=" ++ Nat.repr el.toNat ++
    " audio=" ++ (if aud then "1" else "0") ++
    " aocVoip=" ++ (if voipRdy then "1" else "0") ++
    " mode=" ++ Nat.repr mode.toNat ++
    " gwIp=" ++ fmtIpv4Vc gwIp ++
    " tlsPh=" ++ Nat.repr tlsPh.toNat ++
    " route=" ++ route ++
    " routeSel=" ++ (if rSel == 1 then "volte" else "sip") ++ "\n"

def exportPersistCfg : BaseIO (UInt8 × UInt32 × UInt16 × ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) := do
  return (← sipModeRef.get, ← gwIpRef.get, ← gwPortRef.get,
    ← sipHostRef.get, ← sipDomainRef.get, ← sipUserRef.get, ← sipPassRef.get, ← sipSpkiPinRef.get)

def importPersistCfg (sipMode : UInt8) (gwIp : UInt32) (gwPort : UInt16)
    (sipHost sipDomain sipUser sipPass sipSpkiPin : @& ByteArray) : BaseIO Unit := do
  let effPort := if gwPort == 0 then (if sipMode == 2 then 5061 else 5060) else gwPort
  let cfg := parseDualSipCfg sipHost sipDomain
  sipModeRef.set sipMode
  gwIpRef.set gwIp
  regIpRef.set (if cfg.hasSeparateReg then (Beeper.parseIpv4Literal? cfg.regHost |>.getD 0) else 0)
  gwPortRef.set effPort
  SipPhone.setExpectedSipPort effPort
  gwMacHiRef.set 0
  gwMacLoRef.set 0
  sipHostRef.set sipHost
  sipDomainRef.set sipDomain
  sipUserRef.set sipUser
  sipPassRef.set sipPass
  sipSpkiPinRef.set sipSpkiPin
  sipRegRealmRef.set (ByteArray.emptyWithCapacity 0)
  sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)
  sipRegAuthTryRef.set 0
  sipRegConflictRetryRef.set 0
  regCidRef.set 0
  regCseqRef.set 0
  if isPstnTrunkNoRegPure sipMode cfg then
    regStateRef.set 2
  else
    regStateRef.set 0

theorem voicecall_anchor_and_jitter_verified :
    let (d0, a0) := advanceRtpTxAnchor 0 1000
    let (d1, a1) := advanceRtpTxAnchor a0 1015
    let (d2, a2) := advanceRtpTxAnchor a1 1023
    let (d3, a3) := advanceRtpTxAnchor a2 1040
    let (d4, a4) := advanceRtpTxAnchor a3 1200
    d0 = true ∧ a0 = 1000 ∧ d1 = false ∧ a1 = 1000 ∧
    d2 = true ∧ a2 = 1020 ∧ d3 = true ∧ a3 = 1040 ∧
    d4 = true ∧ a4 = 1200 := by
  decide

theorem dual_sip_cfg_and_nexthop_verified :
    let emptyBa : ByteArray := ByteArray.mk #[]
    -- "out.pstn.twilio.com"
    let pstnBa  : ByteArray := ByteArray.mk #[
      0x6F, 0x75, 0x74, 0x2E, 0x70, 0x73, 0x74, 0x6E, 0x2E, 0x74, 0x77, 0x69, 0x6C, 0x69, 0x6F, 0x2E, 0x63, 0x6F, 0x6D]
    -- "in.sip.twilio.com"
    let sipBa   : ByteArray := ByteArray.mk #[
      0x69, 0x6E, 0x2E, 0x73, 0x69, 0x70, 0x2E, 0x74, 0x77, 0x69, 0x6C, 0x69, 0x6F, 0x2E, 0x63, 0x6F, 0x6D]
    -- "out.pstn.twilio.com|in.sip.twilio.com"
    let dualBa  : ByteArray := ByteArray.mk #[
      0x6F, 0x75, 0x74, 0x2E, 0x70, 0x73, 0x74, 0x6E, 0x2E, 0x74, 0x77, 0x69, 0x6C, 0x69, 0x6F, 0x2E, 0x63, 0x6F, 0x6D,
      0x7C,
      0x69, 0x6E, 0x2E, 0x73, 0x69, 0x70, 0x2E, 0x74, 0x77, 0x69, 0x6C, 0x69, 0x6F, 0x2E, 0x63, 0x6F, 0x6D]
    let c1 := parseDualSipCfg pstnBa emptyBa
    let c2 := parseDualSipCfg sipBa emptyBa
    let c3 := parseDualSipCfg dualBa emptyBa
    let routedMac := selectNextHopMacPure true false 0x0A00020F 0xFFFFFF00 0x0A000202 0x1122 0x33445566
                       0xC6336401 0 0 0x0A000232 0xAABB 0xCCDDEEFF 0xCB007137
    let onLinkMac := selectNextHopMacPure true false 0x0A00020F 0xFFFFFF00 0x0A000202 0x1122 0x33445566
                       0 0 0 0x0A000232 0xAABB 0xCCDDEEFF 0x0A000232
    let lteMac    := selectNextHopMacPure false true 0 0 0 0 0 0 0 0 0xC633640A 0xAABB 0xCCDDEEFF 0xCB007137
    !c1.hasSeparateReg && isPstnTrunkNoRegPure 1 c1 &&
    !c2.hasSeparateReg && !isPstnTrunkNoRegPure 1 c2 && c2.regDom.data.toList == sipBa.data.toList &&
    c3.hasSeparateReg && !isPstnTrunkNoRegPure 1 c3 &&
    c3.outHost.data.toList == pstnBa.data.toList && c3.outDom.data.toList == pstnBa.data.toList &&
    c3.regHost.data.toList == sipBa.data.toList && c3.regDom.data.toList == sipBa.data.toList &&
    routedMac == some (0x1122, 0x33445566) &&
    onLinkMac == some (0xAABB, 0xCCDDEEFF) &&
    lteMac == some (0x0200, 0x00000001) := by
  decide

def selfTestVoiceCall (scratchBase : UInt64) : BaseIO Bool := do
  -- 1. Verify drift-free 20 ms timer anchor + burst guard (> 80 ms)
  let (d0, a0) := advanceRtpTxAnchor 0 1000
  let (d1, a1) := advanceRtpTxAnchor a0 1015
  let (d2, a2) := advanceRtpTxAnchor a1 1023 -- 3 ms jitter: anchor advances to 1020, NOT 1023!
  let (d3, a3) := advanceRtpTxAnchor a2 1040 -- next 20 ms tick fires right at 1040
  let (d4, a4) := advanceRtpTxAnchor a3 1200 -- > 80 ms stall: re-anchors to 1200
  let timerOk := d0 && a0 == 1000 && !d1 && a1 == 1000 && d2 && a2 == 1020 && d3 && a3 == 1040 && d4 && a4 == 1200

  -- 2. Verify 2-4 frame (40-80 ms) adaptive jitter buffer ordering & pre-buffer gating
  let f1 := ByteArray.mk #[1, 1]
  let f2 := ByteArray.mk #[2, 2]
  let f3 := ByteArray.mk #[3, 3]
  let jb0 : RtpJitterState := {}
  let jb1 := jitterPushPure jb0 100 1 f1
  let (p1, jb1b) := jitterPopPure jb1 -- 1 frame < targetDepth (2): not primed yet!
  let jb2 := jitterPushPure jb1b 102 1 f3 -- out-of-order seq 102 arrives before 101
  let jb3 := jitterPushPure jb2 101 1 f2 -- seq 101 arrives; primed & ordered!
  let (p2, jb4) := jitterPopPure jb3
  let (p3, jb5) := jitterPopPure jb4
  let (p4, _)   := jitterPopPure jb5
  let jbOk :=
    p1.isNone && jb3.primed &&
    (match p2, p3, p4 with
     | some s0, some s1, some s2 => s0.seq == 100 && s1.seq == 101 && s2.seq == 102
     | _, _, _ => false)

  -- 3. Verify unprovisioned call error classification + QEMU sim call/hangup lifecycle
  let wOffRef ← IO.mkRef ({ fdtPa := 0, runtimeBase := 0 } : WifiKexec.WdevState)
  qemuSimRef.set false
  gwIpRef.set 0
  regIpRef.set 0
  callStateRef.set 0
  let noNetOk ← startOutgoingCall wOffRef true 0x15550199 8
  let errNoNet ← getLastCallErr
  let wOnlineRef ← IO.mkRef ({
    fdtPa := 0, runtimeBase := 0, active := true,
    dhcpIp := 0x0A00020F, dhcpMask := 0xFFFFFF00,
    gwIp := 0x0A000202, gwMacHi := 0x1122, gwMacLo := 0x33445566,
    myMacHi := 0x0200, myMacLo := 0x00000001
  } : WifiKexec.WdevState)
  let noSipOk ← startOutgoingCall wOnlineRef true 0x15550199 8
  let errNoSip ← getLastCallErr
  seedQemuSim
  let simDialOk ← startOutgoingCall wOnlineRef true 0x15550199 8
  let simCsActive ← getCallState
  let simRtp := (← rtpRxPktsRef.get) + (← rtpTxPktsRef.get)
  let simHangOk ← hangupOrDecline wOnlineRef true
  let simCsIdle ← getCallState

  -- 4. Verify Dual-Host splitting ("out.pstn.twilio.com|in.sip.twilio.com"), incoming INVITE
  --    SDP `c=IN IP4` media IP extraction, STUN `200 OK` SDP endpoint + 3 CGNAT pinhole RTP frames,
  --    and routed next-hop gateway MAC selection on active RTP TX!
  let rxPa := scratchBase + 0x20000
  let txPa := scratchBase + 0x21000
  let ctxPa := scratchBase + 0x22000
  Hal.memzero rxPa 2048
  Hal.memzero txPa 2048
  Hal.memzero ctxPa 512
  SipPhone.setBufBases rxPa txPa
  SipPhone.setIncCtxBase ctxPa
  qemuSimRef.set false
  testCaptureTxRef.set true
  testTxPktCntRef.set 0
  testLastTxFrameRef.set (ByteArray.emptyWithCapacity 0)

  -- (a) Dual-host split + Case 1 (--no-register) vs Case 3 (dual-host REGISTER to regIp)
  let split3 := parseDualSipCfg ("out.pstn.twilio.com|in.sip.twilio.com".toUTF8) (ByteArray.emptyWithCapacity 0)
  let split1 := parseDualSipCfg ("out.pstn.twilio.com".toUTF8) (ByteArray.emptyWithCapacity 0)
  let splitOk :=
    split3.hasSeparateReg &&
    split3.outHost == "out.pstn.twilio.com".toUTF8 &&
    split3.outDom == "out.pstn.twilio.com".toUTF8 &&
    split3.regHost == "in.sip.twilio.com".toUTF8 &&
    split3.regDom == "in.sip.twilio.com".toUTF8 &&
    !isPstnTrunkNoRegPure 1 split3 &&
    !split1.hasSeparateReg && isPstnTrunkNoRegPure 1 split1

  importPersistCfg 1 0xC6336401 5060 ("out.pstn.twilio.com|in.sip.twilio.com".toUTF8)
    (ByteArray.emptyWithCapacity 0) ("ext100".toUTF8) ("testpw".toUTF8) (ByteArray.emptyWithCapacity 0)
  regIpRef.set 0xC6336402 -- 198.51.100.2 (registrar IP distinct from outbound 198.51.100.1)
  let regTxOk ← sendRegister wOnlineRef
  let regFrm ← testLastTxFrameRef.get
  let regDstIp := if regFrm.size >= 34 then SiloPlatform.read32Be regFrm 30 else 0
  let dualRegOk := regTxOk && regDstIp == 0xC6336402 && (← regStateRef.get) == 1

  -- (a2) Verify `forceRegister` unwinds a wedged `reg=3` / `sipRegAuthTryRef=2` / spent `qop=auth` nonce
  regStateRef.set 3
  sipRegAuthTryRef.set 2
  sipRegHasQopRef.set true
  sipRegNonceRef.set "spent".toUTF8
  let unwedgeTxOk ← forceRegister wOnlineRef
  let regUnwedgeOk :=
    unwedgeTxOk &&
    (← sipRegAuthTryRef.get) == 0 &&
    (← sipRegNonceRef.get).size == 0 &&
    (← regStateRef.get) == 1
  sipRegHasQopRef.set false

  -- (a3) Verify `409 Conflict` auto-rotates `regCidRef`, resets `regCseqRef=1`, logs `lastSt=409`, and retries REGISTER
  let cidBefore ← regCidRef.get
  let cseqBefore ← regCseqRef.get
  let hexCid : String := Id.run do
    let mut s := ""
    for i in [:8] do
      let nib := (cidBefore.toUInt64 >>> ((7 - i) * 4).toUInt64) &&& 0xF
      s := s.push (Char.ofNat (SipPhone.hexCharPure nib).toNat)
    return s
  let conflictPay := (
    "SIP/2.0 409 Conflict\r\n" ++
    "Via: SIP/2.0/UDP 10.0.2.15:5060;rport;branch=z9hG4bK1234\r\n" ++
    "From: <sip:ext100@in.sip.twilio.com>;tag=0001\r\n" ++
    "To: <sip:ext100@in.sip.twilio.com>;tag=srv409\r\n" ++
    "Call-ID: " ++ hexCid ++ "@10.0.2.15\r\n" ++
    "CSeq: " ++ Nat.repr cseqBefore.toNat ++ " REGISTER\r\n" ++
    "Content-Length: 0\r\n\r\n"
  ).toUTF8
  let syn409Len ← SipPhone.stageSyntheticSipRx 0xC6336402 0x0A00020F 5060 conflictPay
  let syn409Eth ← Hal.readBytes (← SipPhone.rxBufBaseRef.get) syn409Len
  onRxEth wOnlineRef false syn409Eth
  let cidAfter ← regCidRef.get
  let conflictRotateOk :=
    cidBefore != 0 && cidAfter != 0 && cidAfter != cidBefore &&
    (← lastSipStatusRef.get) == 409 &&
    (← regCseqRef.get) == 1 &&
    (← regStateRef.get) == 1

  -- (b) Incoming INVITE from signaling proxy 10.0.2.50 (`srcMac = AABB:CCDDEEFF`)
  --     whose SDP `c=IN IP4 203.0.113.55` (`0xCB007137`) and `m=audio 16384` point to a routed WAN Media Gateway
  let invPay := (
    "INVITE sip:ext100@10.0.2.15:5060 SIP/2.0\r\n" ++
    "Via: SIP/2.0/UDP 10.0.2.50:5060;branch=z9hG4bKinc01\r\n" ++
    "From: <sip:5550100@in.sip.twilio.com>;tag=fr01\r\n" ++
    "To: <sip:ext100@in.sip.twilio.com>\r\n" ++
    "Call-ID: c4819a20inc1\r\n" ++
    "CSeq: 1 INVITE\r\n" ++
    "Content-Type: application/sdp\r\n" ++
    "Content-Length: 92\r\n\r\n" ++
    "v=0\r\n" ++
    "o=- 0 0 IN IP4 203.0.113.55\r\n" ++
    "s=-\r\n" ++
    "c=IN IP4 203.0.113.55\r\n" ++
    "t=0 0\r\n" ++
    "m=audio 16384 RTP/AVP 0\r\n"
  ).toUTF8
  let invFrm := Beeper.buildIpv4UdpFrame 0x0200 0x00000001 0xAABB 0xCCDDEEFF
    0x0A000232 0x0A00020F 5060 5060 invPay
  stunPubIpRef.set 0xCB00712A -- 203.0.113.42 (RFC 5737 TEST-NET-3)
  stunPubPortRef.set 53766
  onRxEth wOnlineRef true invFrm
  let incSdpIpOk :=
    (← callStateRef.get) == 5 &&
    (← peerIpRef.get) == 0x0A000232 &&
    (← callRtpIpRef.get) == 0xCB007137 &&
    (← callRtpPortRef.get) == 16384

  -- (c) `sendIncomingReply 200` emits STUN public IP:port in 200 OK SDP & resets `sdpMediaIp/Port` to 0,
  --     and `answerIncomingCall` sends 3 immediate PCMU silence pinhole packets to `(203.0.113.55, 16384)`
  --     via the routed Wi-Fi gateway MAC (`11:22:33:44:55:66`), NOT signaling `srcMac` (`AA:BB:CC:DD:EE:FF`)!
  let s200Ok ← sendIncomingReply wOnlineRef 200
  let f200 ← testLastTxFrameRef.get
  let sdpResetAfter200 := (← SipPhone.sdpMediaIpRef.get) == 0 && (← SipPhone.sdpMediaPortRef.get) == 0
  SipPhone.loadRxFrame f200
  let f200SdpIp ← SipPhone.parseSdpConnIp f200.size.toUInt32
  let f200Sr ← SipPhone.parseSipResponse f200.size.toUInt32 0
  let stun200Ok :=
    s200Ok && sdpResetAfter200 &&
    f200SdpIp == 0xCB00712A &&
    (f200Sr >>> 63) == 1 && ((f200Sr >>> 32) &&& 0xFFFF) == 200 && (f200Sr &&& 0xFFFF) == 53766

  let cntBeforeAns ← testTxPktCntRef.get
  let ansOk ← answerIncomingCall wOnlineRef true
  let cntAfterAns ← testTxPktCntRef.get
  let rtpFrm ← testLastTxFrameRef.get
  let rtpMacHi := if rtpFrm.size >= 6 then ((rtpFrm.get! 0).toUInt32 <<< 8) ||| (rtpFrm.get! 1).toUInt32 else 0
  let rtpMacLo := if rtpFrm.size >= 6 then SiloPlatform.read32Be rtpFrm 2 else 0
  let rtpDstIp := if rtpFrm.size >= 38 then SiloPlatform.read32Be rtpFrm 30 else 0
  let rtpDstPt := if rtpFrm.size >= 38 then (SiloPlatform.read16Be rtpFrm 36).toUInt32 else 0
  let pinholeAndMacOk :=
    ansOk && (← callStateRef.get) == 3 &&
    cntAfterAns == cntBeforeAns + 4 && -- 1x 200 OK + 3x PCMU silence pinhole packets!
    (← rtpTxPktsRef.get) == 3 &&
    rtpFrm.size == 214 &&
    rtpMacHi == 0x1122 && rtpMacLo == 0x33445566 &&
    rtpDstIp == 0xCB007137 && rtpDstPt == 16384

  -- Restore clean idle state and default hardware buffers after self-test
  let _ ← hangupOrDecline wOnlineRef true
  testCaptureTxRef.set false
  testLastTxFrameRef.set (ByteArray.emptyWithCapacity 0)
  testTxPktCntRef.set 0
  SipPhone.setBufBases 0x844A0000 0x844A1000
  SipPhone.setIncCtxBase SipPhone.incCtxPa
  SipPhone.setSdpMediaEndpoint 0 0
  qemuSimRef.set false
  sipModeRef.set 0
  gwIpRef.set 0
  regIpRef.set 0
  gwPortRef.set 5060
  gwMacHiRef.set 0
  gwMacLoRef.set 0
  sipHostRef.set (ByteArray.emptyWithCapacity 0)
  sipDomainRef.set (ByteArray.emptyWithCapacity 0)
  sipUserRef.set (ByteArray.emptyWithCapacity 0)
  sipPassRef.set (ByteArray.emptyWithCapacity 0)
  sipRealmRef.set (ByteArray.emptyWithCapacity 0)
  sipNonceRef.set (ByteArray.emptyWithCapacity 0)
  sipRegRealmRef.set (ByteArray.emptyWithCapacity 0)
  sipRegNonceRef.set (ByteArray.emptyWithCapacity 0)
  stunPubIpRef.set 0
  stunPubPortRef.set 0
  regStateRef.set 0
  regCidRef.set 0
  regCseqRef.set 0
  sipRegConflictRetryRef.set 0
  lastSipStatusRef.set 0
  callStateRef.set 0
  incActiveRef.set false
  callRtpIpRef.set 0
  callRtpPortRef.set 5062
  callerBcdRef.set 0
  callerLenRef.set 0
  rtpRxPktsRef.set 0
  rtpTxPktsRef.set 0
  rtpSeqRef.set 1
  rtpTsRef.set 0
  clearLastCallErr
  uiDirtyRef.set false
  autoSwitchPhoneRef.set false
  let callFlowOk :=
    !noNetOk && errNoNet == 1 &&
    !noSipOk && errNoSip == 2 &&
    simDialOk && simCsActive == 3 && simRtp >= 24 &&
    simHangOk && simCsIdle == 0
  let cgnatInboundOk := splitOk && dualRegOk && regUnwedgeOk && conflictRotateOk && incSdpIpOk && stun200Ok && pinholeAndMacOk

  let r0 ← getCallRoute
  setCallRoute 1
  let r1 ← getCallRoute
  setCallRoute 0
  let r2 ← getCallRoute
  uiDirtyRef.set false
  let routeOk := r0 == 0 && r1 == 1 && r2 == 0
  let ok := timerOk && jbOk && callFlowOk && routeOk && cgnatInboundOk
  Console.puts scratchBase "QEMU VoiceCall  : "
  Console.println scratchBase (if ok then "PASS (20ms-anchor/40-80ms-jitter/dual-sip/cgnat-2way)" else "FAIL")
  return ok

def runSelfTest (scratchBase : UInt64 := 0) : BaseIO Bool := do
  let effSc ← if scratchBase != 0 then pure scratchBase else Hal.scratchPa
  selfTestVoiceCall effSc

end VoiceCall

end SiloEl2
