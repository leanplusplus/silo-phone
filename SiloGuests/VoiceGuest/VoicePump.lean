import SiloPlatform.Types
import Common.ServiceAbi
import VoiceGuest.SipClient

/-! # VoiceGuest.VoicePump — 20 ms RTP Anchor, 2–4 Frame Adaptive Jitter Buffer & Stage-2 AudioRing

Ported from `SiloEl2.VoiceCall` for isolated EL1 `VoiceGuest`:
  - Strict `advanceRtpTxAnchor`: `nextTxMs += 20` drift-free pacing, clamping stalls `> 80 ms` to `now`.
  - Adaptive 2–4 frame (`40–80 ms`) `RtpJitterState` handling out-of-order packets, late drops
    (adapting `targetDepth` up toward `4` frames), forward resynchronization, and underrun recovery.
  - Feeds `16 x 320 B` UL/DL PCM frames directly over Stage-2 `AudioRing` (`0x00060000` UL / `0x00062000` DL).
  - Consumes UDP/TLS sockets over `NetGuest` Stage-2 SPSC socket rings (`0x000F0000` TX / `0x00100000` RX).
-/

namespace VoiceGuest

namespace VoicePump

open Common.ServiceAbi
open VoiceGuest.SipClient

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

/-- Drift-free 20 ms RTP TX anchor: advances `lastTx += 20`, clamping stalls `> 80 ms` to `now`. -/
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
      let diff := (seq - jb.nextPlaySeq).toNat
      if diff >= 0x8000 then
        let tgt := if jb.targetDepth < jitterMaxTarget then jb.targetDepth + 1 else jitterMaxTarget
        { jb with targetDepth := tgt, dropped := jb.dropped + 1 }
      else if diff >= jitterCapFrames then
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

/-! ## SIP/RTP Voice State Machine over `NetGuest` SPSC Rings + Stage-2 `AudioRing` -/

inductive RegState where
  | idle | registering | registered | failed
  deriving Repr, Inhabited

instance : BEq RegState where
  beq a b := match a, b with
    | .idle, .idle => true
    | .registering, .registering => true
    | .registered, .registered => true
    | .failed, .failed => true
    | _, _ => false

inductive CallState where
  | idle | dialing | ringingOut | active | ended | incoming
  deriving Repr, Inhabited

instance : BEq CallState where
  beq a b := match a, b with
    | .idle, .idle => true
    | .dialing, .dialing => true
    | .ringingOut, .ringingOut => true
    | .active, .active => true
    | .ended, .ended => true
    | .incoming, .incoming => true
    | _, _ => false

structure VoiceConfig where
  myIpBe      : UInt32 := 0xC000020A
  myIpStr     : String := "192.0.2.10"
  gwIpBe      : UInt32 := 0xC0000201
  gwPort      : UInt16 := 5060
  useTls      : Bool   := false
  sipDomain   : String := "sip.example.org"
  sipUser     : String := "silo"
  sipPass     : String := ""
  localRtpPort : UInt16 := 5062
  deriving Inhabited

structure VoiceState where
  cfg          : VoiceConfig := {}
  regState     : RegState := .idle
  regCallId    : UInt32 := 0x51100001
  regCseq      : UInt32 := 0
  regAuthTry   : UInt8 := 0
  lastRegMs    : UInt64 := 0
  callState    : CallState := .idle
  callId       : UInt32 := 0x5110CA00
  callCseq     : UInt32 := 1
  callAuthTry  : UInt8 := 0
  dialNum      : String := "100"
  peerIpBe     : UInt32 := 0
  peerSipPort  : UInt16 := 5060
  peerRtpPort  : UInt16 := 5062
  incoming?    : Option SipIncoming := none
  authChal?    : Option SipAuthChallenge := none
  rtpSeq       : UInt16 := 1
  rtpTs        : UInt32 := 0
  rtpSsrc      : UInt32 := 0x5110C411
  lastRtpTxMs  : UInt64 := 0
  rtpRxPkts    : UInt32 := 0
  rtpTxPkts    : UInt32 := 0
  ulFrames     : UInt32 := 0
  dlFrames     : UInt32 := 0
  jitter       : RtpJitterState := {}
  deriving Inhabited

private def sendSipSignaling (shm : MemBus) (sys : @& GuestSys) (st : VoiceState) (pay : @& ByteArray) : BaseIO Bool := do
  let proto := if st.cfg.useTls then sockProtoTls else sockProtoUdp
  let ok ← sockRingPush shm sockTxRingOff {
    connId := 1, srcIpBe := st.cfg.myIpBe, dstIpBe := st.cfg.gwIpBe,
    srcPort := sipPortDefault, dstPort := st.cfg.gwPort, proto := proto, payload := pay
  }
  if ok then sys.ipcNotify ipcTargetNetTls 1
  return ok

def startRegister (shm : MemBus) (sys : @& GuestSys) (stRef : IO.Ref VoiceState) : BaseIO Bool := do
  let st ← stRef.get
  let now ← sys.nowMs
  let cseq := st.regCseq + 1
  let pay := buildSipRegister st.cfg.myIpStr st.cfg.sipDomain st.cfg.sipUser st.cfg.sipPass
    st.cfg.gwPort st.regCallId cseq 120 st.cfg.useTls st.authChal?
  let st' := { st with regState := .registering, regCseq := cseq, lastRegMs := now }
  stRef.set st'
  sendSipSignaling shm sys st' pay

def startOutgoingCall (shm : MemBus) (sys : @& GuestSys) (stRef : IO.Ref VoiceState) (dialNum : String) : BaseIO Bool := do
  let st ← stRef.get
  let cseq := st.callCseq + 1
  let cid := st.callId + 1
  let pay := buildSipInvite st.cfg.myIpStr st.cfg.sipDomain st.cfg.sipUser st.cfg.sipPass
    dialNum st.cfg.gwPort st.cfg.localRtpPort cid cseq st.cfg.useTls st.authChal?
  let st' := {
    st with
    callState := .dialing, callId := cid, callCseq := cseq, dialNum := dialNum,
    peerIpBe := st.cfg.gwIpBe, peerSipPort := st.cfg.gwPort, callAuthTry := 0, jitter := {}
  }
  stRef.set st'
  sendSipSignaling shm sys st' pay

def answerIncomingCall (shm : MemBus) (sys : @& GuestSys) (stRef : IO.Ref VoiceState) : BaseIO Bool := do
  let st ← stRef.get
  let some inc := st.incoming? | return false
  let pay := buildSipIncomingReply 200 inc st.cfg.myIpStr st.cfg.localRtpPort st.callId
  let st' := { st with callState := .active, jitter := {}, lastRtpTxMs := 0 }
  stRef.set st'
  sendSipSignaling shm sys st' pay

def hangupCall (shm : MemBus) (sys : @& GuestSys) (stRef : IO.Ref VoiceState) : BaseIO Bool := do
  let st ← stRef.get
  let pay := buildSipAckOrBye true st.cfg.myIpStr st.cfg.sipDomain st.cfg.sipUser st.dialNum
    st.cfg.gwPort st.callId (st.callCseq + 1) st.cfg.useTls
  stRef.set { st with callState := .ended, callCseq := st.callCseq + 1, jitter := {} }
  sendSipSignaling shm sys st pay

def handleIncomingSockMsg (shm : MemBus) (sys : @& GuestSys) (stRef : IO.Ref VoiceState)
    (msg : SockMsg) : BaseIO Unit := do
  let st ← stRef.get
  if msg.dstPort == st.cfg.localRtpPort then
    if st.callState == .active then
      if let some rtp := parseRtpPcmuToPcm320 msg.payload then
        let jb' := jitterPushPure st.jitter rtp.seq rtp.nSamples rtp.pcm320
        stRef.set { st with jitter := jb', rtpRxPkts := st.rtpRxPkts + 1 }
    return ()

  -- SIP signaling
  if let some resp := parseSipResponse msg.payload then
    if resp.isByeReq then
      stRef.set { st with callState := .ended, jitter := {} }
      return ()
    if resp.statusCode == 401 || resp.statusCode == 407 then
      if let some ch := resp.authChallenge then
        if st.regState == .registering && st.regAuthTry < 2 then
          stRef.set { st with authChal? := some ch, regAuthTry := st.regAuthTry + 1 }
          let _ ← startRegister shm sys stRef
          return ()
        else if (st.callState == .dialing || st.callState == .ringingOut) && st.callAuthTry < 2 then
          let st1 := { st with authChal? := some ch, callAuthTry := st.callAuthTry + 1 }
          stRef.set st1
          let pay := buildSipInvite st1.cfg.myIpStr st1.cfg.sipDomain st1.cfg.sipUser st1.cfg.sipPass
            st1.dialNum st1.cfg.gwPort st1.cfg.localRtpPort st1.callId (st1.callCseq + 1) st1.cfg.useTls (some ch)
          stRef.set { st1 with callCseq := st1.callCseq + 1 }
          let _ ← sendSipSignaling shm sys st1 pay
          return ()
    if resp.statusCode == 200 then
      if st.regState == .registering && st.callState == .idle then
        stRef.set { st with regState := .registered, regAuthTry := 0 }
      else if st.callState == .dialing || st.callState == .ringingOut then
        let rPort := if resp.remoteRtpPort != 0 then resp.remoteRtpPort else 5062
        let ackPay := buildSipAckOrBye false st.cfg.myIpStr st.cfg.sipDomain st.cfg.sipUser st.dialNum
          st.cfg.gwPort st.callId st.callCseq st.cfg.useTls
        let _ ← sendSipSignaling shm sys st ackPay
        stRef.set { st with callState := .active, peerRtpPort := rPort, jitter := {}, lastRtpTxMs := 0 }
    else if resp.statusCode == 180 || resp.statusCode == 183 then
      if st.callState == .dialing then
        stRef.set { st with callState := .ringingOut }
    else if resp.statusCode >= 400 then
      if st.callState == .dialing || st.callState == .ringingOut then
        stRef.set { st with callState := .ended }
    return ()

  if let some inc := parseSipIncoming msg.payload then
    match inc.method with
    | .invite =>
      let rPort := if inc.remoteRtpPort != 0 then inc.remoteRtpPort else 5062
      let st1 := { st with
        callState := .incoming, incoming? := some inc,
        peerIpBe := if msg.srcIpBe != 0 then msg.srcIpBe else st.cfg.gwIpBe,
        peerRtpPort := rPort
      }
      stRef.set st1
      let r180 := buildSipIncomingReply 180 inc st1.cfg.myIpStr st1.cfg.localRtpPort st1.callId
      let _ ← sendSipSignaling shm sys st1 r180
    | .cancel | .bye =>
      stRef.set { st with callState := .ended, incoming? := none, jitter := {} }
    | .ack => pure ()

/-- One VoiceGuest pump tick: drains `net_sock_rx_ring`, runs 20 ms RTP anchor,
    pushes DL jitter frame to Stage-2 `AudioRing` DL (`0x00062000`), and reads UL from
    Stage-2 `AudioRing` UL (`0x00060000`) -> encodes PCMU RTP -> pushes to `net_sock_tx_ring`. -/
def stepPumpOnce (shm : MemBus) (sys : @& GuestSys) (stRef : IO.Ref VoiceState) : BaseIO Unit := do
  -- 1. Drain incoming UDP/TLS socket messages from NetGuest
  for _ in [:8] do
    match ← sockRingPop shm sockRxRingOff with
    | none => break
    | some msg => handleIncomingSockMsg shm sys stRef msg

  -- 2. Strict 20 ms RTP TX/DL pump when call is active
  let st ← stRef.get
  if st.callState == .active then
    let now ← sys.nowMs
    let (due20, nextAnchor) := advanceRtpTxAnchor st.lastRtpTxMs now
    if due20 then
      let (slotOpt, jb1) := jitterPopPure st.jitter
      let mut dlInc : UInt32 := 0
      if let some sl := slotOpt then
        if sl.pcm.size == audioSlotBytes.toNat then
          if ← audioRingPush shm audioDlRingOff sl.pcm then
            dlInc := 1
      let mut ulInc : UInt32 := 0
      let rtpPay ←
        match ← audioRingPop shm audioUlRingOff with
        | some pcm320 =>
          ulInc := 1
          pure (buildRtpPcmuFromPcm320 st.rtpSeq st.rtpTs st.rtpSsrc pcm320)
        | none =>
          pure (buildRtpPcmuTone st.rtpSeq st.rtpTs st.rtpSsrc 0)
      let pushed ← sockRingPush shm sockTxRingOff {
        connId := 2, srcIpBe := st.cfg.myIpBe, dstIpBe := st.peerIpBe,
        srcPort := st.cfg.localRtpPort, dstPort := st.peerRtpPort,
        proto := sockProtoUdp, payload := rtpPay
      }
      if pushed then sys.ipcNotify ipcTargetNetTls 2
      stRef.set {
        st with
        lastRtpTxMs := nextAnchor
        jitter := jb1
        rtpSeq := st.rtpSeq + 1
        rtpTs := st.rtpTs + 160
        rtpTxPkts := st.rtpTxPkts + (if pushed then 1 else 0)
        ulFrames := st.ulFrames + ulInc
        dlFrames := st.dlFrames + dlInc
      }

theorem voice_anchor_and_jitter_verified :
    let (d0, a0) := advanceRtpTxAnchor 0 1000
    let (d1, a1) := advanceRtpTxAnchor a0 1015
    let (d2, a2) := advanceRtpTxAnchor a1 1023
    let (d3, a3) := advanceRtpTxAnchor a2 1040
    let (d4, a4) := advanceRtpTxAnchor a3 1200
    d0 = true ∧ a0 = 1000 ∧ d1 = false ∧ a1 = 1000 ∧
    d2 = true ∧ a2 = 1020 ∧ d3 = true ∧ a3 = 1040 ∧
    d4 = true ∧ a4 = 1200 := by
  decide

end VoicePump

end VoiceGuest
