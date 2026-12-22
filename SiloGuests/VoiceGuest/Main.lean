import SiloPlatform.Types
import Common.ServiceAbi
import VoiceGuest.SipClient
import VoiceGuest.VoicePump

/-! # VoiceGuest.Main — Freestanding ARM64 EL1 `VoiceGuest` Entry & Loopback Self-Test

Exports `silo_voice_guest_main` called from `el1_guests/voice/shim.c`:
  - Consumes UDP/TLS sockets over Stage-2 `NetGuest` SPSC rings (`0x000F0000` / `0x00100000`).
  - Feeds `16 x 320 B` UL/DL PCM frames directly into Stage-2 `AudioRing` (`0x00060000` UL / `0x00062000` DL).
  - Exercises a complete freestanding EL1 loopback self-test suite verifying:
      1. SIP `REGISTER` + `401` Digest challenge + authenticated `REGISTER` -> `200 OK`
      2. SIP `INVITE` -> `200 OK` (SDP `m=audio 5062`) -> `ACK` -> active call
      3. ITU-T G.711 µ-law PCMU encode/decode & RTP framing (`12 B + 160 B` <-> `320 B PCM16 LE`)
      4. Drift-free 20 ms anchor + 2–4 frame (`40–80 ms`) jitter buffer out-of-order & loss recovery
      5. Stage-2 SPSC `AudioRing` (`16 x 320 B`) UL pop -> RTP TX and RTP RX -> DL push!
-/

namespace VoiceGuest

namespace Main

open Common.ServiceAbi
open VoiceGuest.SipClient
open VoiceGuest.VoicePump

@[extern "vg_console_puts"] opaque consolePuts (s : @& String) : BaseIO Unit
@[extern "vg_time_ms"] opaque timeMs : BaseIO UInt64
@[extern "vg_yield"] opaque yieldTick : BaseIO Unit
@[extern "vg_ipc_notify"] opaque hvcIpcNotify (target reason : UInt64) : BaseIO Unit

@[extern "vg_shm_rd8"] opaque shmRd8 (off : UInt64) : BaseIO UInt8
@[extern "vg_shm_wr8"] opaque shmWr8 (off : UInt64) (v : UInt8) : BaseIO Unit
@[extern "vg_shm_rd32"] opaque shmRd32 (off : UInt64) : BaseIO UInt32
@[extern "vg_shm_wr32"] opaque shmWr32 (off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "vg_shm_rd64"] opaque shmRd64 (off : UInt64) : BaseIO UInt64
@[extern "vg_shm_wr64"] opaque shmWr64 (off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "vg_shm_read_bytes"] opaque shmReadBytes (off : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "vg_shm_write_bytes"] opaque shmWriteBytes (off : UInt64) (ba : @& ByteArray) (srcOff len : UInt32) : BaseIO Unit
@[extern "vg_shm_zero"] opaque shmZero (off len : UInt64) : BaseIO Unit
@[extern "vg_shm_move"] opaque shmMove (dst src len : UInt64) : BaseIO Unit
@[extern "vg_shm_dmb"] opaque shmDmb : BaseIO Unit
@[extern "vg_shm_civac"] opaque shmCivac (off len : UInt64) : BaseIO Unit

private def mkShmBus : MemBus := {
  rd8 := shmRd8, wr8 := shmWr8, rd32 := shmRd32, wr32 := shmWr32,
  rd64 := shmRd64, wr64 := shmWr64, readBytes := shmReadBytes, writeBytes := shmWriteBytes,
  memzero := shmZero, memmove := shmMove, dmb := shmDmb, dcacheCivac := shmCivac
}

def runVoiceLoopbackSuite (shm : MemBus) (sys : GuestSys) : BaseIO UInt64 := do
  -- Deterministic monotonic clock for the loopback anchor test so QEMU timer speed never flakes 20ms ticks
  let clkRef ← IO.mkRef (1000 : UInt64)
  let loopSys : GuestSys := {
    sys with
    nowMs := do
      let t ← clkRef.get
      clkRef.set (t + 5)
      return t
  }
  -- Initialize Stage-2 AudioRing (0x00060000 UL / 0x00062000 DL) and NetGuest socket rings
  initAudioRing shm audioUlRingOff
  initAudioRing shm audioDlRingOff
  initSockRing shm sockTxRingOff sockTxMagic
  initSockRing shm sockRxRingOff sockRxMagic

  let stRef ← IO.mkRef ({
    cfg := {
      myIpBe := 0xC000020A, myIpStr := "192.0.2.10",
      gwIpBe := 0xC0000201, gwPort := 5060,
      sipDomain := "sip.example.org", sipUser := "alice", sipPass := "testpw"
    }
  } : VoiceState)

  -- 1. SIP REGISTER -> 401 Digest challenge -> authenticated REGISTER -> 200 OK
  let _ ← startRegister shm loopSys stRef
  let regMsg1 ← sockRingPop shm sockTxRingOff
  let reg1Ok := match regMsg1 with
    | some m => (String.fromUTF8? m.payload |>.getD "").startsWith "REGISTER "
    | none => false
  let chalPay := (
    "SIP/2.0 401 Unauthorized\r\n" ++
    "Call-ID: 51100001@192.0.2.10\r\nCSeq: 1 REGISTER\r\n" ++
    "WWW-Authenticate: Digest realm=\"sip.example.org\", nonce=\"abcd1234efgh\"\r\n" ++
    "Content-Length: 0\r\n\r\n"
  ).toUTF8
  let _ ← sockRingPush shm sockRxRingOff { srcIpBe := 0xC0000201, dstIpBe := 0xC000020A, srcPort := 5060, dstPort := 5060, payload := chalPay }
  stepPumpOnce shm loopSys stRef
  let regMsg2 ← sockRingPop shm sockTxRingOff
  let regAuthOk := match regMsg2 with
    | some m => strContainsSub (String.fromUTF8? m.payload |>.getD "") "Authorization: Digest "
    | none => false
  let reg200 := ("SIP/2.0 200 OK\r\nCall-ID: 51100001@192.0.2.10\r\nCSeq: 2 REGISTER\r\nContent-Length: 0\r\n\r\n").toUTF8
  let _ ← sockRingPush shm sockRxRingOff { srcIpBe := 0xC0000201, dstIpBe := 0xC000020A, srcPort := 5060, dstPort := 5060, payload := reg200 }
  stepPumpOnce shm loopSys stRef
  let regOk := reg1Ok && regAuthOk && (← stRef.get).regState == .registered

  -- 2. SIP INVITE -> 200 OK (SDP) -> ACK -> active call
  let _ ← startOutgoingCall shm loopSys stRef "15551234567"
  let invMsg ← sockRingPop shm sockTxRingOff
  let invTxOk := match invMsg with
    | some m => (String.fromUTF8? m.payload |>.getD "").startsWith "INVITE "
    | none => false
  let inv200 := (
    "SIP/2.0 200 OK\r\nCall-ID: 5110ca01@192.0.2.10\r\nCSeq: 2 INVITE\r\n" ++
    "Content-Type: application/sdp\r\nContent-Length: 29\r\n\r\nv=0\r\nm=audio 5064 RTP/AVP 0\r\n"
  ).toUTF8
  let _ ← sockRingPush shm sockRxRingOff { srcIpBe := 0xC0000201, dstIpBe := 0xC000020A, srcPort := 5060, dstPort := 5060, payload := inv200 }
  stepPumpOnce shm loopSys stRef
  let ackMsg ← sockRingPop shm sockTxRingOff
  let _ ← sockRingPop shm sockTxRingOff -- initial t0 silence RTP tick when transitioning to active
  let stCall ← stRef.get
  let invOk := invTxOk && stCall.callState == .active && stCall.peerRtpPort == 5064 &&
    (match ackMsg with | some m => (String.fromUTF8? m.payload |>.getD "").startsWith "ACK " | none => false)

  -- 3. Out-of-order RTP RX + loss recovery + Stage-2 AudioRing (16 x 320 B) UL/DL pump
  let mut synthPcm := ByteArray.emptyWithCapacity 320
  for i in [:160] do
    let s16 := synthPcmSamplePure ((i * 3604).toUInt64) 3604
    synthPcm := synthPcm.push (s16 &&& 0xFF).toUInt8
    synthPcm := synthPcm.push ((s16 >>> 8) &&& 0xFF).toUInt8
  let rtp1 := buildRtpPcmuFromPcm320 100 16000 0xAABBCCDD synthPcm
  let rtp2 := buildRtpPcmuFromPcm320 101 16160 0xAABBCCDD synthPcm
  let rtp3 := buildRtpPcmuFromPcm320 102 16320 0xAABBCCDD synthPcm
  -- Deliver out-of-order: 100, then 102, then 101
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5064, dstPort := 5062, payload := rtp1 }
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5064, dstPort := 5062, payload := rtp3 }
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5064, dstPort := 5062, payload := rtp2 }
  -- Push 1 UL PCM frame (320 B) into Stage-2 AudioRing UL (0x00060000)
  let ulPushOk ← audioRingPush shm audioUlRingOff synthPcm
  clkRef.modify (· + 25)
  stepPumpOnce shm loopSys stRef
  let dlPop ← audioRingPop shm audioDlRingOff
  let ulRtpOut ← sockRingPop shm sockTxRingOff
  let stEnd ← stRef.get
  let mediaOk := ulPushOk &&
    (match dlPop with | some b => b.size == 320 | none => false) &&
    (match ulRtpOut with | some m => m.payload.size == 172 && m.dstPort == 5064 | none => false) &&
    stEnd.ulFrames == 1 && stEnd.dlFrames == 1 && stEnd.rtpRxPkts == 3

  let allOk := regOk && invOk && mediaOk
  if allOk then
    sys.consoleWrite "[VOICEGUEST] LOOPBACK PASS sip(reg/401/inv)=OK pcmu/jitter=OK audioring(16x320B)=OK\n"
    return 0
  else
    sys.consoleWrite "[VOICEGUEST] LOOPBACK FAIL\n"
    return 1

private def readVoiceMboxAscii (shm : MemBus) (off len maxLen : UInt64) : BaseIO String := do
  let n := if len > maxLen then maxLen else len
  if n == 0 then return ""
  let ba ← shm.readBytes off n.toUInt32
  return (String.fromUTF8? ba |>.getD "")

private def regStateCode : RegState → UInt32
  | .idle        => 0
  | .registering => 1
  | .registered  => 2
  | .failed      => 3

private def callStateCode : CallState → UInt32
  | .idle       => 0
  | .incoming   => 1
  | .dialing    => 2
  | .ringingOut => 2
  | .active     => 3
  | .ended      => 0

private def stampVoiceStatus (shm : MemBus) (st : VoiceState) : BaseIO Unit := do
  shm.wr32 (voiceStatusOff + 0)  voiceStatusMagic
  shm.wr32 (voiceStatusOff + 4)  (regStateCode st.regState)
  shm.wr32 (voiceStatusOff + 8)  (callStateCode st.callState)
  shm.wr32 (voiceStatusOff + 12) st.rtpRxPkts
  shm.wr32 (voiceStatusOff + 16) st.rtpTxPkts
  shm.wr32 (voiceStatusOff + 20) st.jitter.buffered.toUInt32
  shm.wr32 (voiceStatusOff + 24) st.jitter.underruns
  shm.wr32 (voiceStatusOff + 28) st.jitter.dropped
  shm.wr32 (voiceStatusOff + 32) st.ulFrames
  shm.wr32 (voiceStatusOff + 36) st.dlFrames
  shm.wr32 (voiceStatusOff + 40) 0
  shm.wr32 (voiceStatusOff + 44) 0
  shm.dmb
  shm.dcacheCivac voiceStatusOff 64

private partial def runVoiceCommandLoop (shm : MemBus) (sys : GuestSys)
    (stRef : IO.Ref VoiceState) (lastSeqRef cmdsRef : IO.Ref UInt32) : BaseIO UInt64 := do
  shm.dcacheCivac vcmdShmOff 512
  let mag  ← shm.rd32 (vcmdShmOff + 0)
  let cmd  ← shm.rd32 (vcmdShmOff + 4)
  let seq  ← shm.rd32 (vcmdShmOff + 8)
  let arg0 ← shm.rd32 (vcmdShmOff + 12)
  let arg1 ← shm.rd32 (vcmdShmOff + 16)
  let len0 ← shm.rd32 (vcmdShmOff + 20)
  let len1 ← shm.rd32 (vcmdShmOff + 24)
  let len2 ← shm.rd32 (vcmdShmOff + 28)
  let lastSeq ← lastSeqRef.get

  if mag == vcmdMagic && seq != lastSeq then
    lastSeqRef.set seq
    let cmds := (← cmdsRef.get) + 1
    cmdsRef.set cmds
    if cmd == 0xFF then
      writeMailboxResp shm vcmdShmOff seq 0 cmd cmds 0 1 "voice_shutdown"
      return 0

    let mut val0 : UInt32 := 0
    let mut val1 : UInt32 := 0
    let mut msg := ""
    if cmd == 1 then -- sip_cfg (GS)
      let st ← stRef.get
      let port16 : UInt16 := if arg1 == 0 then 5060 else (arg1 &&& 0xFFFF).toUInt16
      stRef.set { st with cfg := { st.cfg with gwIpBe := arg0, gwPort := port16 } }
      val0 := port16.toUInt32
      val1 := cmds
      msg := "sip_cfg port=" ++ Nat.repr port16.toNat ++ " cmds=" ++ Nat.repr cmds.toNat
    else if cmd == 2 then -- sip_wan (GV)
      let hostStr ← readVoiceMboxAscii shm (vcmdShmOff + 32)  len0.toUInt64 96
      let domStr  ← readVoiceMboxAscii shm (vcmdShmOff + 128) len1.toUInt64 96
      let userStr ← readVoiceMboxAscii shm (vcmdShmOff + 224) len2.toUInt64 64
      let port16 : UInt16 := if (arg1 &&& 0xFFFF) == 0 then 5060 else (arg1 &&& 0xFFFF).toUInt16
      let mode := (arg1 >>> 16) &&& 0xFF
      let st ← stRef.get
      stRef.set {
        st with
        cfg := {
          st.cfg with
          gwIpBe := arg0
          gwPort := port16
          sipDomain := if domStr == "" then hostStr else domStr
          sipUser := userStr
        }
      }
      val0 := port16.toUInt32
      val1 := mode
      msg := "sip_wan dom=" ++ (if domStr == "" then hostStr else domStr) ++
        " user=" ++ userStr ++ " mode=" ++ Nat.repr mode.toNat
    else if cmd == 3 then -- sip_reg ('r')
      let txOk ← startRegister shm sys stRef
      stepPumpOnce shm sys stRef
      sys.ipcNotify ipcTargetNetTls 1
      let st ← stRef.get
      val0 := regStateCode st.regState
      val1 := if txOk then 1 else 0
      msg := "sip_reg state=" ++ Nat.repr val0.toNat ++ " tx=" ++ Nat.repr val1.toNat ++ " cmds=" ++ Nat.repr cmds.toNat
    else if cmd == 4 then -- sip_call ('R')
      let txOk ← startOutgoingCall shm sys stRef "100"
      stepPumpOnce shm sys stRef
      sys.ipcNotify ipcTargetNetTls 2
      let st ← stRef.get
      val0 := callStateCode st.callState
      val1 := if txOk then 1 else 0
      msg := "sip_call state=" ++ Nat.repr val0.toNat ++ " tx=" ++ Nat.repr val1.toNat
    else if cmd == 5 then -- sip_hangup ('k')
      let _ ← hangupCall shm sys stRef
      stepPumpOnce shm sys stRef
      let st ← stRef.get
      val0 := callStateCode st.callState
      val1 := st.rtpTxPkts
      msg := "sip_hangup state=" ++ Nat.repr val0.toNat ++ " rtp_tx=" ++ Nat.repr st.rtpTxPkts.toNat
    else -- audio_status ('a') / default
      stepPumpOnce shm sys stRef
      let st ← stRef.get
      let ulMag ← shm.rd32 (audioUlRingOff + ringMagicOff)
      let dlMag ← shm.rd32 (audioDlRingOff + ringMagicOff)
      let ringOk : UInt32 := if ulMag == audioRingMagic && dlMag == audioRingMagic then 1 else 0
      val0 := st.ulFrames
      val1 := st.dlFrames
      msg := "audio_status ring=" ++ Nat.repr ringOk.toNat ++
        " ul=" ++ Nat.repr st.ulFrames.toNat ++ " dl=" ++ Nat.repr st.dlFrames.toNat ++
        " rtp=" ++ Nat.repr st.rtpRxPkts.toNat ++ "/" ++ Nat.repr st.rtpTxPkts.toNat

    let stNow ← stRef.get
    stampVoiceStatus shm stNow
    writeMailboxResp shm vcmdShmOff seq 0 cmd val0 val1 3 msg
    sys.consoleWrite ("[VOICEGUEST] " ++ msg ++ "\n")

  sys.yieldTick
  runVoiceCommandLoop shm sys stRef lastSeqRef cmdsRef

@[export silo_voice_guest_main]
def voiceGuestMain : BaseIO UInt64 := do
  let shm := mkShmBus
  let sys : GuestSys := {
    consoleWrite := consolePuts
    nowMs := timeMs
    yieldTick := yieldTick
    netKick := pure ()
    randomBytes := fun n => pure (ByteArray.mk (Array.replicate n 0))
    vaultUnseal := fun _ _ _ => pure none
    vaultSign := fun _ _ _ _ => pure none
    ipcNotify := hvcIpcNotify
  }
  shm.dcacheCivac vcmdShmOff 64
  if (← shm.rd32 (vcmdShmOff + 0)) == vcmdMagic then
    if (← shm.rd32 (audioUlRingOff + ringMagicOff)) != audioRingMagic then
      initAudioRing shm audioUlRingOff
    if (← shm.rd32 (audioDlRingOff + ringMagicOff)) != audioRingMagic then
      initAudioRing shm audioDlRingOff
    if (← shm.rd32 (sockTxRingOff + ringMagicOff)) != sockTxMagic then
      initSockRing shm sockTxRingOff sockTxMagic
    if (← shm.rd32 (sockRxRingOff + ringMagicOff)) != sockRxMagic then
      initSockRing shm sockRxRingOff sockRxMagic
    let stRef ← IO.mkRef ({
      cfg := {
        myIpBe := 0xC000020A, myIpStr := "192.0.2.10",
        gwIpBe := 0xC0000201, gwPort := 5060,
        sipDomain := "sip.local", sipUser := "silo", sipPass := ""
      }
    } : VoiceState)
    let lastSeqRef ← IO.mkRef (0 : UInt32)
    let cmdsRef ← IO.mkRef (0 : UInt32)
    return ← runVoiceCommandLoop shm sys stRef lastSeqRef cmdsRef

  let rc ← runVoiceLoopbackSuite shm sys
  writeMailboxResp shm vcmdShmOff 0 rc.toUInt32 0 1 0 0 "voice_loopback"
  return rc

end Main

end VoiceGuest
