import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloSipPhone — Pure-Lean 4 RFC 3261 SIP + SDP + RFC 3550 RTP (G.711 µ-law PCMU) VoIP Phone Over Untethered Wi-Fi 7

Target: Google Pixel 9 Pro XL (`komodo`, Broadcom `BCM4390` Wi-Fi 7, zero Linux).
Provides a complete, standalone, freestanding VoIP phone engine riding directly over 802.3 + IPv4 + UDP:
  1. **ITU-T G.711 µ-law Audio Codec & 8 kHz Tone/DTMF Synthesizer**:
     - `silo_sip_ulaw_encode(pcm16)` / `silo_sip_ulaw_decode(ulaw)`: exact 14-bit linear PCM <-> 8-bit µ-law.
     - `silo_sip_synth_pcm_sample(phase, freqStep)`: pure-Lean quarter-wave sine LUT synthesizer (zero floats,
       supports 440/880 Hz voice test tones, US 440+480 Hz ringback, and all 12 dual-tone DTMF digits!).
  2. **RFC 3261 SIP + RFC 4566 SDP Client (`UDP 5060 -> 5060` or custom `<dstPort>`, fits `<= 512 B` @ 5060)**:
     - `silo_sip_build_invite` / `silo_sip_build_invite_port`: complete 802.3 + IPv4 + UDP +
       `INVITE sip:<num>@<dstIp>[:<dstPort>] SIP/2.0` + SDP (`m=audio 5062 RTP/AVP 0`, `a=rtpmap:0 PCMU/8000`)
       with exact RFC 1071 IPv4 & RFC 768 UDP checksums.
     - `silo_sip_build_ack_or_bye` / `silo_sip_build_ack_or_bye_port`: complete 802.3 + IPv4 + UDP
       `SIP ACK` (`isBye=0`) or `SIP BYE` (`isBye=1`) with distinct RFC 3261 `Via` branches.
     - `silo_sip_parse_response`: validates incoming `SIP/2.0 NNN` (`100..699`, e.g. `100`/`180`/`200`/`401`/`407`/`486`/`603`)
       or incoming `BYE` request (verifies IPv4 + UDP checksums and lengths) + parses SDP `m=audio <rtpPort>`.
  3. **RFC 3550 RTP G.711 µ-law PCMU Voice Engine (`UDP 5062 <-> remoteRtpPort`, 20 ms / 160 B frames)**:
     - `silo_sip_build_rtp_pcmu`: builds `214 B` (`14 Eth + 20 IP + 8 UDP + 12 RTP + 160 PCMU`) voice frames
       with continuous cross-packet tone phase derived from `ts * freqStep (mod 65536)`.
     - `silo_sip_parse_rtp_pcmu`: validates incoming `V=2, PT=0` RTP packets (skipping CSRC & extension headers)
       and computes peak audio amplitude (`0..32767`) for the OLED live voice VU meter.
     - `silo_sip_rtp_payload_offset`: returns byte offset of G.711 µ-law payload inside `rx_buf` (`0` if invalid).

Freestanding ARM64 EL2 invariants:
  - Zero Linux, zero `Nat` / `Int` / `String` runtime symbols, zero heap allocations, zero floats,
    zero `lean_uint64_mul`, zero `lean_uint64_div`, zero changes to `include/lean/lean.h`,
    **zero new C externs** (reuses existing `el2_net_rx_read8`, `el2_net_tx_read8`, `el2_net_tx_write8`).
  - 4. **RFC 1321 MD5 + RFC 2617 HTTP/SIP Digest Auth + `REGISTER` + Auth `INVITE`**:
       - `silo_sip_md5`, `silo_sip_build_digest_auth` (`HA1=MD5(user:realm:pass)`,
         `HA2=MD5(method:uri)`, `response=MD5(HA1:nonce:HA2)`).
       - `silo_sip_parse_auth_challenge`: parses `401`/`407` `WWW-Authenticate` / `Proxy-Authenticate`
         `realm="..."` and `nonce="..."`.
       - `silo_sip_build_register` & `silo_sip_build_invite_auth`: full `REGISTER` and authenticated
         `INVITE` builders supporting custom username, domain, port, and `Authorization:` /
         `Proxy-Authorization:` headers.
  - 5. **Incoming SIP Request Parser, Reply Builder & Live PCM16 RTP Frame Helpers** (4 new exports,
       zero `.bss` bloat, zero heap allocs, zero new C externs):
       - `silo_sip_parse_incoming`: parses incoming `INVITE` (`1`), `CANCEL` (`2`), `BYE` (`3`), `ACK` (`4`)
         into `tx_buf[1024..1423]` (raw `Via`/`From`/`To`/`Call-ID`, packed BCD caller digits matching
         `SiloCallUi`, `CSeq`, src IP/port, SDP `m=audio <rtpPort>`, `callId32`).
       - `silo_sip_build_incoming_reply`: builds `180 Ringing`, `200 OK` (+ SDP for `INVITE`),
         `486 Busy Here`, `487 Request Terminated`, or `603 Decline` in `tx_buf[0..1023]`, echoing exact
         `Via`/`From`/`To` (+tag)/`Call-ID`/`CSeq` without overwriting `tx_buf[1024..1423]`.
       - `silo_sip_build_rtp_pcm_buf`: encodes 160 signed 16-bit LE PCM samples from `rx_buf[0..319]`
         into a `214 B` RFC 3550 RTP G.711 µ-law PCMU frame in `tx_buf[0..213]`.
       - `silo_sip_decode_rtp_pcm_buf`: decodes incoming RTP PCMU payload in `rx_buf` into signed
         16-bit LE PCM samples in `tx_buf[0..319]` (returns sample count `0..160`).
  - 9 kernel-checked `decide` proof bundles (including `MD5("")`, `MD5("abc")`, RFC 2617 Digest,
    and incoming SIP context layout / BCD packing!).
-/

namespace SiloEl2

namespace SipPhone

/-! ## 1. Narrow Extern Boundaries (Reuses Existing `pixel_main.c` Staging Callbacks — 0 New Externs!) -/

initialize rxBufBaseRef   : IO.Ref UInt64 ← IO.mkRef 0x844A0000
initialize txBufBaseRef   : IO.Ref UInt64 ← IO.mkRef 0x844A1000
initialize sipExpectPortRef : IO.Ref UInt64 ← IO.mkRef 5060
initialize sdpMediaIpRef    : IO.Ref UInt32 ← IO.mkRef 0
initialize sdpMediaPortRef  : IO.Ref UInt16 ← IO.mkRef 0

def setExpectedSipPort (p : UInt16) : BaseIO Unit :=
  sipExpectPortRef.set (if p == 0 then 5060 else p.toUInt64)

def setSdpMediaEndpoint (ip : UInt32) (port : UInt16) : BaseIO Unit := do
  sdpMediaIpRef.set ip
  sdpMediaPortRef.set port

def incCtxPa : UInt64 := 0x844A2000
initialize incCtxBaseRef : IO.Ref UInt64 ← IO.mkRef 0x844A2000

def setIncCtxBase (pa : UInt64) : BaseIO Unit :=
  incCtxBaseRef.set (if pa == 0 then incCtxPa else pa)

def setBufBases (rxPa txPa : UInt64) : BaseIO Unit := do
  rxBufBaseRef.set rxPa
  txBufBaseRef.set txPa

def sipRxRead8 (idx : UInt32) : BaseIO UInt32 := do
  return (← SiloEl2.Hal.rd8 ((← rxBufBaseRef.get) + idx.toUInt64)).toUInt32

def sipTxWrite8 (idx val : UInt32) : BaseIO Unit := do
  SiloEl2.Hal.wr8 ((← txBufBaseRef.get) + idx.toUInt64) val.toUInt8

def sipTxRead8 (idx : UInt32) : BaseIO UInt32 := do
  return (← SiloEl2.Hal.rd8 ((← txBufBaseRef.get) + idx.toUInt64)).toUInt32

def loadRxFrame (eth : @& ByteArray) : BaseIO Unit := do
  let pa ← rxBufBaseRef.get
  SiloEl2.Hal.writeBytes pa eth 0 eth.size.toUInt32

def readTxFrame (len : UInt32) : BaseIO ByteArray := do
  let pa ← txBufBaseRef.get
  SiloEl2.Hal.readBytes pa len
/-! ## 2. Ethernet, IPv4, UDP, SIP & RTP Constants -/

def okBit                : UInt64 := (1 : UInt64) <<< 63
def ethHdrLen            : UInt64 := 14
def ethTypeIpv4          : UInt64 := 0x0800
def ethMaxFrameLen       : UInt64 := 1518
def ipv4MinHdrLen        : UInt64 := 20
def ipv4ProtoUdp         : UInt64 := 17
def ipv4DefaultTtl       : UInt64 := 64
def udpHdrLen            : UInt64 := 8
def ethIpUdpLen          : UInt64 := 42 -- 14 + 20 + 8

def sipPortDefault       : UInt64 := 5060
def rtpPortDefault       : UInt64 := 5062
def rtpHdrLen            : UInt64 := 12
def rtpPcmuSamples       : UInt64 := 160 -- 20 ms @ 8 kHz
def rtpPcmuFrameLen      : UInt64 := 214 -- 42 + 12 + 160
def rtpVer2Byte          : UInt64 := 0x80 -- V=2, P=0, X=0, CC=0
def rtpPtPcmu            : UInt64 := 0    -- ITU-T G.711 u-law 8 kHz

def ulawBias             : UInt64 := 0x84 -- 132
def ulawClip             : UInt64 := 32635
def ulawSilence          : UInt64 := 0xFF -- G.711 u-law +0

/-! ## 3. Pure ITU-T G.711 µ-law Codec, Sine/DTMF Synthesizer & RFC 1071 Checksums -/

/-- Exact ITU-T G.711 µ-law encoder: 16-bit signed two's-complement linear PCM -> 8-bit µ-law (`0..255`). -/
def ulawEncodePure (pcm16 : UInt64) : UInt64 :=
  let s16 := pcm16 &&& 0xFFFF
  let isNeg := (s16 &&& 0x8000) != 0
  let signBit : UInt64 := if isNeg then 0x80 else 0x00
  let mag0 : UInt64 := if isNeg then ((0x10000 - s16) &&& 0xFFFF) else s16
  let mag1 : UInt64 := if mag0 > ulawClip then ulawClip else mag0
  let biased : UInt64 := mag1 + ulawBias
  let exp : UInt64 :=
    if (biased &&& 0x4000) != 0 then 7
    else if (biased &&& 0x2000) != 0 then 6
    else if (biased &&& 0x1000) != 0 then 5
    else if (biased &&& 0x0800) != 0 then 4
    else if (biased &&& 0x0400) != 0 then 3
    else if (biased &&& 0x0200) != 0 then 2
    else if (biased &&& 0x0100) != 0 then 1
    else 0
  let mant := (biased >>> (exp + 3)) &&& 0x0F
  ((signBit ||| (exp <<< 4) ||| mant) ^^^ 0xFF) &&& 0xFF

/-- Exact ITU-T G.711 µ-law decoder: 8-bit µ-law (`0..255`) -> 16-bit signed two's-complement linear PCM. -/
def ulawDecodePure (ulaw : UInt64) : UInt64 :=
  let u := (ulaw ^^^ 0xFF) &&& 0xFF
  let isNeg := (u &&& 0x80) != 0
  let exp := (u >>> 4) &&& 0x07
  let mant := u &&& 0x0F
  let mag := (((mant <<< 3) + ulawBias) <<< exp) - ulawBias
  if isNeg then (0x10000 - mag) &&& 0xFFFF else mag &&& 0xFFFF

/-- Absolute amplitude (`0..32767`) of a 16-bit signed two's-complement PCM sample. -/
def pcmAbs16Pure (pcm16 : UInt64) : UInt64 :=
  let s16 := pcm16 &&& 0xFFFF
  let a := if (s16 &&& 0x8000) != 0 then ((0x10000 - s16) &&& 0xFFFF) else s16
  if a > 32767 then 32767 else a

/-- Quarter-wave 17-entry sine LUT (peak amplitude `16384`, 0..π/2 indexed by `0..16`). -/
def sinQuarterLut (idx : UInt64) : UInt64 :=
  if idx == 0 then 0
  else if idx == 1 then 1606
  else if idx == 2 then 3196
  else if idx == 3 then 4756
  else if idx == 4 then 6270
  else if idx == 5 then 7723
  else if idx == 6 then 9102
  else if idx == 7 then 10394
  else if idx == 8 then 11585
  else if idx == 9 then 12665
  else if idx == 10 then 13623
  else if idx == 11 then 14449
  else if idx == 12 then 15137
  else if idx == 13 then 15679
  else if idx == 14 then 16069
  else if idx == 15 then 16305
  else 16384

/-- Pure-Lean 8 kHz sine synthesizer: `phase` (`0..65535` = `0..2π`) + `freqStep` -> signed 16-bit PCM (`±16384`). -/
def synthPcmSamplePure (phase freqStep : UInt64) : UInt64 :=
  let p := (phase + freqStep) &&& 0xFFFF
  let quad := (p >>> 14) &&& 0x03
  let pos  := (p >>> 10) &&& 0x0F -- 0..15 within quadrant
  let amp :=
    if quad == 0 then sinQuarterLut pos
    else if quad == 1 then sinQuarterLut (16 - pos)
    else if quad == 2 then sinQuarterLut pos
    else sinQuarterLut (16 - pos)
  if quad >= 2 then (0x10000 - amp) &&& 0xFFFF else amp &&& 0xFFFF

/-- Signed 16-bit saturating average `(a + b) / 2` for dual-tone DTMF/ringback synthesis. -/
def pcmAvg2Pure (a b : UInt64) : UInt64 :=
  let sa := a &&& 0xFFFF
  let sb := b &&& 0xFFFF
  let aNeg := (sa &&& 0x8000) != 0
  let bNeg := (sb &&& 0x8000) != 0
  let aMag := if aNeg then (0x10000 - sa) &&& 0xFFFF else sa
  let bMag := if bNeg then (0x10000 - sb) &&& 0xFFFF else sb
  if aNeg == bNeg then
    let avg := (aMag + bMag) >>> 1
    if aNeg then (0x10000 - avg) &&& 0xFFFF else avg &&& 0xFFFF
  else if aMag >= bMag then
    let avg := (aMag - bMag) >>> 1
    if aNeg then (0x10000 - avg) &&& 0xFFFF else avg &&& 0xFFFF
  else
    let avg := (bMag - aMag) >>> 1
    if bNeg then (0x10000 - avg) &&& 0xFFFF else avg &&& 0xFFFF

/-- Unrolled 16-bit modular shift-add multiply `(a * b) &&& 0xFFFF` (zero `lean_uint64_mul`). -/
def mulU16Mod (a b : UInt64) : UInt64 :=
  let x := a &&& 0xFFFF
  let y := b &&& 0xFFFF
  let r0  : UInt64 := if (y &&& (0x0001 : UInt64)) != 0 then x else 0
  let r1  := r0  + (if (y &&& (0x0002 : UInt64)) != 0 then (x <<< 1)  else 0)
  let r2  := r1  + (if (y &&& (0x0004 : UInt64)) != 0 then (x <<< 2)  else 0)
  let r3  := r2  + (if (y &&& (0x0008 : UInt64)) != 0 then (x <<< 3)  else 0)
  let r4  := r3  + (if (y &&& (0x0010 : UInt64)) != 0 then (x <<< 4)  else 0)
  let r5  := r4  + (if (y &&& (0x0020 : UInt64)) != 0 then (x <<< 5)  else 0)
  let r6  := r5  + (if (y &&& (0x0040 : UInt64)) != 0 then (x <<< 6)  else 0)
  let r7  := r6  + (if (y &&& (0x0080 : UInt64)) != 0 then (x <<< 7)  else 0)
  let r8  := r7  + (if (y &&& (0x0100 : UInt64)) != 0 then (x <<< 8)  else 0)
  let r9  := r8  + (if (y &&& (0x0200 : UInt64)) != 0 then (x <<< 9)  else 0)
  let r10 := r9  + (if (y &&& (0x0400 : UInt64)) != 0 then (x <<< 10) else 0)
  let r11 := r10 + (if (y &&& (0x0800 : UInt64)) != 0 then (x <<< 11) else 0)
  let r12 := r11 + (if (y &&& (0x1000 : UInt64)) != 0 then (x <<< 12) else 0)
  let r13 := r12 + (if (y &&& (0x2000 : UInt64)) != 0 then (x <<< 13) else 0)
  let r14 := r13 + (if (y &&& (0x4000 : UInt64)) != 0 then (x <<< 14) else 0)
  let r15 := r14 + (if (y &&& (0x8000 : UInt64)) != 0 then (x <<< 15) else 0)
  r15 &&& 0xFFFF

/-- Phase step (`round(f * 65536 / 8000)`) for tone/DTMF low frequency. -/
def toneStepLo (toneCode : UInt64) : UInt64 :=
  if toneCode == 0 then 3604       -- 440 Hz (A4 voice test tone)
  else if toneCode == 1 then 7209  -- 880 Hz (A5)
  else if toneCode == 2 then 3604  -- US ringback 440 Hz
  else if toneCode == 3 then 0     -- silence
  else if toneCode == 0x31 || toneCode == 0x32 || toneCode == 0x33 then 5710 -- DTMF 697 Hz ('1','2','3')
  else if toneCode == 0x34 || toneCode == 0x35 || toneCode == 0x36 then 6308 -- DTMF 770 Hz ('4','5','6')
  else if toneCode == 0x37 || toneCode == 0x38 || toneCode == 0x39 then 6980 -- DTMF 852 Hz ('7','8','9')
  else if toneCode == 0x2A || toneCode == 0x30 || toneCode == 0x23 then 7709 -- DTMF 941 Hz ('*','0','#')
  else 3604

/-- Phase step for optional second frequency (`0` for single-tone). -/
def toneStepHi (toneCode : UInt64) : UInt64 :=
  if toneCode == 2 then 3932       -- US ringback 480 Hz
  else if toneCode == 0x31 || toneCode == 0x34 || toneCode == 0x37 || toneCode == 0x2A then 9904  -- DTMF 1209 Hz
  else if toneCode == 0x32 || toneCode == 0x35 || toneCode == 0x38 || toneCode == 0x30 then 10945 -- DTMF 1336 Hz
  else if toneCode == 0x33 || toneCode == 0x36 || toneCode == 0x39 || toneCode == 0x23 then 12100 -- DTMF 1477 Hz
  else 0

def ulawEncodeExport (pcm16 : UInt32) : UInt32 :=
  (ulawEncodePure pcm16.toUInt64).toUInt32

def ulawDecodeExport (ulaw : UInt32) : UInt32 :=
  (ulawDecodePure ulaw.toUInt64).toUInt32

def synthPcmSampleExport (phase freqStep : UInt32) : UInt32 :=
  (synthPcmSamplePure phase.toUInt64 freqStep.toUInt64).toUInt32

-- RFC 1071 / RFC 768 checksum helpers
def foldCsum16 (acc : UInt64) : UInt64 :=
  let s1 := (acc &&& (0xFFFF : UInt64)) + (acc >>> (16 : UInt64))
  let s2 := (s1 &&& (0xFFFF : UInt64)) + (s1 >>> (16 : UInt64))
  (s2 ^^^ (0xFFFF : UInt64)) &&& (0xFFFF : UInt64)

def foldUdpCsum16 (acc : UInt64) : UInt64 :=
  let c := foldCsum16 acc
  if c == 0 then 0xFFFF else c

@[inline]
def csumAdd16 (acc hi lo : UInt64) : UInt64 :=
  acc + (((hi &&& (0xFF : UInt64)) <<< (8 : UInt64)) ||| (lo &&& (0xFF : UInt64)))

@[inline]
def csumAddIp32 (acc ip : UInt64) : UInt64 :=
  acc + ((ip >>> (16 : UInt64)) &&& (0xFFFF : UInt64)) + (ip &&& (0xFFFF : UInt64))

def ipv4HdrCsumPure (totalLen idWord flagsFrag ttl proto srcIp dstIp : UInt64) : UInt64 :=
  let s0 : UInt64 := 0x4500
  let s1 := s0 + (totalLen &&& (0xFFFF : UInt64))
  let s2 := s1 + (idWord &&& (0xFFFF : UInt64))
  let s3 := s2 + (flagsFrag &&& (0xFFFF : UInt64))
  let s4 := s3 + (((ttl &&& (0xFF : UInt64)) <<< (8 : UInt64)) ||| (proto &&& (0xFF : UInt64)))
  let s5 := csumAddIp32 s4 srcIp
  let s6 := csumAddIp32 s5 dstIp
  foldCsum16 s6

/-- Pack `silo_sip_parse_response`: `(1 <<< 63) | (isByeReq <<< 48) | (statusCode <<< 32) | remoteRtpPort`. -/
def packSipRespResult (isByeReq statusCode remoteRtpPort : UInt64) : UInt64 :=
  okBit |||
  ((isByeReq &&& (1 : UInt64)) <<< (48 : UInt64)) |||
  ((statusCode &&& (0xFFFF : UInt64)) <<< (32 : UInt64)) |||
  (remoteRtpPort &&& (0xFFFF : UInt64))

/-- Pack `silo_sip_parse_rtp_pcmu`: `(1 <<< 63) | (peakAmp <<< 48) | (payLen <<< 32) | (seq <<< 16) | ssrcLo16`. -/
def packRtpRxResult (peakAmp payLen seq ssrcLo16 : UInt64) : UInt64 :=
  okBit |||
  ((peakAmp &&& (0x7FFF : UInt64)) <<< (48 : UInt64)) |||
  ((payLen &&& (0xFFFF : UInt64)) <<< (32 : UInt64)) |||
  ((seq &&& (0xFFFF : UInt64)) <<< (16 : UInt64)) |||
  (ssrcLo16 &&& (0xFFFF : UInt64))

/-- Branchless 3-digit ASCII decimal parser (no `lean_uint64_mul`). -/
def parseDec3Pure (c0 c1 c2 : UInt64) : UInt64 :=
  if c0 >= 0x30 && c0 <= 0x39 && c1 >= 0x30 && c1 <= 0x39 && c2 >= 0x30 && c2 <= 0x39 then
    let d0 := c0 - 0x30; let d1 := c1 - 0x30; let d2 := c2 - 0x30
    ((d0 <<< 6) + (d0 <<< 5) + (d0 <<< 2)) + ((d1 <<< 3) + (d1 <<< 1)) + d2
  else 0

def hexCharPure (nibble : UInt64) : UInt64 :=
  let n := nibble &&& 0x0F
  if n < 10 then 0x30 + n else 0x61 + (n - 10)

def isValidDialChar (b : UInt64) : Bool :=
  (b >= 0x30 && b <= 0x39) || b == 0x2A || b == 0x23 || b == 0x2B || b == 0x2D

/-! ## 4. Staging Buffer Byte / ASCII Formatting Helpers (`rx_buf` / `tx_buf`) -/

@[inline]
private def rxByte (off : UInt64) : BaseIO UInt64 := do
  let b ← sipRxRead8 off.toUInt32
  return b.toUInt64 &&& 0xFF

@[inline]
private def txByte (off val : UInt64) : BaseIO Unit :=
  sipTxWrite8 off.toUInt32 (val &&& 0xFF).toUInt32

@[inline]
private def txReadByte (off : UInt64) : BaseIO UInt64 := do
  let b ← sipTxRead8 off.toUInt32
  return b.toUInt64 &&& 0xFF

private def rxReadU16BE (off : UInt64) : BaseIO UInt64 := do
  let b0 ← rxByte off; let b1 ← rxByte (off + 1)
  return (b0 <<< 8) ||| b1

private def rxReadU32BE (off : UInt64) : BaseIO UInt64 := do
  let hi ← rxReadU16BE off; let lo ← rxReadU16BE (off + 2)
  return (hi <<< 16) ||| lo

private def txWriteU16BE (off val : UInt64) : BaseIO Unit := do
  txByte off (val >>> 8); txByte (off + 1) val

private def txWriteU32BE (off val : UInt64) : BaseIO Unit := do
  txByte off (val >>> 24); txByte (off + 1) (val >>> 16)
  txByte (off + 2) (val >>> 8); txByte (off + 3) val

private def txWriteMac (off hi16 lo32 : UInt64) : BaseIO Unit := do
  txByte off (hi16 >>> 8); txByte (off + 1) hi16
  txByte (off + 2) (lo32 >>> 24); txByte (off + 3) (lo32 >>> 16)
  txByte (off + 4) (lo32 >>> 8); txByte (off + 5) lo32

private partial def csumTxRangeLoop (pos stop acc : UInt64) : BaseIO UInt64 := do
  if pos >= stop then return acc
  let hi ← txReadByte pos
  if pos + 1 < stop then
    let lo ← txReadByte (pos + 1)
    csumTxRangeLoop (pos + 2) stop (csumAdd16 acc hi lo)
  else
    return csumAdd16 acc hi 0

private partial def csumRxRangeLoop (pos stop acc : UInt64) : BaseIO UInt64 := do
  if pos >= stop then return acc
  let hi ← rxByte pos
  if pos + 1 < stop then
    let lo ← rxByte (pos + 1)
    csumRxRangeLoop (pos + 2) stop (csumAdd16 acc hi lo)
  else
    return csumAdd16 acc hi 0

/-- Emit unsigned decimal integer (`0..65535`) at `tx_buf[off..]`, returning new offset (zero div/mul/alloc!). -/
private partial def countSubLoop (val step cnt : UInt64) : UInt64 :=
  if val >= step then countSubLoop (val - step) step (cnt + 1)
  else ((cnt &&& 0xFFFFFFFF) <<< 32) ||| (val &&& 0xFFFFFFFF)

private def txWriteDecU16 (off val : UInt64) : BaseIO UInt64 := do
  let v := if val > 65535 then (65535 : UInt64) else val
  let p4 := countSubLoop v 10000 0; let d4 := p4 >>> 32; let r4 := p4 &&& 0xFFFFFFFF
  let p3 := countSubLoop r4 1000 0; let d3 := p3 >>> 32; let r3 := p3 &&& 0xFFFFFFFF
  let p2 := countSubLoop r3 100 0;  let d2 := p2 >>> 32; let r2 := p2 &&& 0xFFFFFFFF
  let p1 := countSubLoop r2 10 0;   let d1 := p1 >>> 32; let d0 := p1 &&& 0xFFFFFFFF
  let mut p := off
  let mut started := false
  if d4 != 0 then txByte p (0x30 + d4); p := p + 1; started := true
  if started || d3 != 0 then txByte p (0x30 + d3); p := p + 1; started := true
  if started || d2 != 0 then txByte p (0x30 + d2); p := p + 1; started := true
  if started || d1 != 0 then txByte p (0x30 + d1); p := p + 1
  txByte p (0x30 + d0)
  return p + 1

private def txWriteHex16 (off val : UInt64) : BaseIO UInt64 := do
  txByte off       (hexCharPure (val >>> 12))
  txByte (off + 1) (hexCharPure (val >>> 8))
  txByte (off + 2) (hexCharPure (val >>> 4))
  txByte (off + 3) (hexCharPure val)
  return off + 4

private def txWriteHex32 (off val : UInt64) : BaseIO UInt64 := do
  let p1 ← txWriteHex16 off (val >>> 16)
  txWriteHex16 p1 (val &&& 0xFFFF)

private def txWriteIpDotted (off ip : UInt64) : BaseIO UInt64 := do
  let p1 ← txWriteDecU16 off ((ip >>> 24) &&& 0xFF); txByte p1 0x2E
  let p2 ← txWriteDecU16 (p1 + 1) ((ip >>> 16) &&& 0xFF); txByte p2 0x2E
  let p3 ← txWriteDecU16 (p2 + 1) ((ip >>> 8) &&& 0xFF); txByte p3 0x2E
  txWriteDecU16 (p3 + 1) (ip &&& 0xFF)

/-- Copy sanitized dialed number from `rx_buf[0 .. n-1]` (max 16 chars; fallback `"100"` if empty). -/
private partial def txCopyDialNumLoop (dst src rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return dst
  let b ← rxByte src
  let c : UInt64 := if isValidDialChar b then b else 0x30
  txByte dst c
  txCopyDialNumLoop (dst + 1) (src + 1) (rem - 1)

private def txWriteDialNum (off numLen : UInt64) : BaseIO UInt64 := do
  let n := if numLen > 16 then (16 : UInt64) else numLen
  if n == 0 then
    txByte off 0x31; txByte (off + 1) 0x30; txByte (off + 2) 0x30 -- "100"
    return off + 3
  txCopyDialNumLoop off 0 n

private def txWriteCrlf (off : UInt64) : BaseIO UInt64 := do
  txByte off 0x0D; txByte (off + 1) 0x0A; return off + 2

private def txWriteSipColon (off : UInt64) : BaseIO UInt64 := do
  txByte off 0x73; txByte (off + 1) 0x69; txByte (off + 2) 0x70; txByte (off + 3) 0x3A -- "sip:"
  return off + 4

private def txWriteSip20Crlf (off : UInt64) : BaseIO UInt64 := do
  -- " SIP/2.0\r\n"
  txByte off 0x20; txByte (off + 1) 0x53; txByte (off + 2) 0x49; txByte (off + 3) 0x50
  txByte (off + 4) 0x2F; txByte (off + 5) 0x32; txByte (off + 6) 0x2E; txByte (off + 7) 0x30
  txWriteCrlf (off + 8)

private def txWritePort5060 (off : UInt64) : BaseIO UInt64 := do
  -- ":5060"
  txByte off 0x3A; txByte (off + 1) 0x35; txByte (off + 2) 0x30
  txByte (off + 3) 0x36; txByte (off + 4) 0x30
  return off + 5

private def normalizeSipPort (dport : UInt64) : UInt64 :=
  let p := dport &&& 0xFFFF
  if p == 0 then sipPortDefault else p

private def txWriteDstPortIfCustom (off dport : UInt64) : BaseIO UInt64 := do
  let p := normalizeSipPort dport
  if p == sipPortDefault then return off
  txByte off 0x3A -- ':'
  txWriteDecU16 (off + 1) p

/-- Write common 802.3 + IPv4 + UDP headers at `tx_buf[0..41]` and compute exact IPv4 & UDP checksums
    for a UDP payload already written at `tx_buf[42 .. endOff-1]`. Returns `endOff`. -/
private def finalizeEthIpv4Udp
    (srcMacHi srcMacLo dstMacHi dstMacLo srcIp dstIp sport dport ipId endOff : UInt64) : BaseIO UInt64 := do
  if endOff < ethIpUdpLen || endOff > ethMaxFrameLen then return 0
  let udpLen := endOff - (ethHdrLen + ipv4MinHdrLen)
  let ipLen  := ipv4MinHdrLen + udpLen
  let ipCsum := ipv4HdrCsumPure ipLen ipId 0x4000 ipv4DefaultTtl ipv4ProtoUdp srcIp dstIp
  txWriteMac 0 dstMacHi dstMacLo
  txWriteMac 6 srcMacHi srcMacLo
  txWriteU16BE 12 ethTypeIpv4
  txByte 14 0x45; txByte 15 0x00
  txWriteU16BE 16 ipLen; txWriteU16BE 18 ipId; txWriteU16BE 20 0x4000
  txByte 22 ipv4DefaultTtl; txByte 23 ipv4ProtoUdp
  txWriteU16BE 24 ipCsum
  txWriteU32BE 26 srcIp; txWriteU32BE 30 dstIp
  txWriteU16BE 34 sport; txWriteU16BE 36 dport
  txWriteU16BE 38 udpLen; txWriteU16BE 40 0x0000
  let pseudo := csumAddIp32 (csumAddIp32 0 srcIp) dstIp + ipv4ProtoUdp + udpLen
  let acc ← csumTxRangeLoop 34 endOff pseudo
  txWriteU16BE 40 (foldUdpCsum16 acc)
  return endOff

/-- Write shared SIP headers (`Via`, `From`, `To`, `Call-ID`, `CSeq`, `Max-Forwards`).
    Uses distinct RFC 3261 `Via` branch suffixes for `INVITE` (`0`), 2xx `ACK` (`1`), and `BYE` (`2`). -/
private def txWriteSipCommonHdrsPort
    (off srcIp dstIp dstPort callId cseq numLen methodKind : UInt64) : BaseIO UInt64 := do
  let branchId :=
    if methodKind == 0 then callId &&& 0xFFFF
    else if methodKind == 1 then (callId ^^^ 0xACE0) &&& 0xFFFF
    else (callId ^^^ 0xBEEF) &&& 0xFFFF
  -- Via: SIP/2.0/UDP <srcIp>:5060;branch=z9hG4bK<branchId>\r\n
  let mut p := off
  txByte p 0x56; txByte (p+1) 0x69; txByte (p+2) 0x61; txByte (p+3) 0x3A; txByte (p+4) 0x20 -- "Via: "
  txByte (p+5) 0x53; txByte (p+6) 0x49; txByte (p+7) 0x50; txByte (p+8) 0x2F; txByte (p+9) 0x32
  txByte (p+10) 0x2E; txByte (p+11) 0x30; txByte (p+12) 0x2F; txByte (p+13) 0x55; txByte (p+14) 0x44
  txByte (p+15) 0x50; txByte (p+16) 0x20 -- "SIP/2.0/UDP "
  p ← txWriteIpDotted (p + 17) srcIp
  p ← txWritePort5060 p
  -- ";branch=z9hG4bK"
  txByte p 0x3B; txByte (p+1) 0x62; txByte (p+2) 0x72; txByte (p+3) 0x61; txByte (p+4) 0x6E
  txByte (p+5) 0x63; txByte (p+6) 0x68; txByte (p+7) 0x3D; txByte (p+8) 0x7A; txByte (p+9) 0x39
  txByte (p+10) 0x68; txByte (p+11) 0x47; txByte (p+12) 0x34; txByte (p+13) 0x62; txByte (p+14) 0x4B
  p ← txWriteHex16 (p + 15) branchId
  p ← txWriteCrlf p
  -- From: <sip:s@<srcIp>>;tag=<callIdLo16>\r\n
  txByte p 0x46; txByte (p+1) 0x72; txByte (p+2) 0x6F; txByte (p+3) 0x6D
  txByte (p+4) 0x3A; txByte (p+5) 0x20; txByte (p+6) 0x3C -- "From: <"
  p ← txWriteSipColon (p + 7)
  txByte p 0x73; txByte (p+1) 0x40 -- "s@"
  p ← txWriteIpDotted (p + 2) srcIp
  txByte p 0x3E; txByte (p+1) 0x3B; txByte (p+2) 0x74; txByte (p+3) 0x61; txByte (p+4) 0x67; txByte (p+5) 0x3D -- ">;tag="
  p ← txWriteHex16 (p + 6) (callId &&& 0xFFFF)
  p ← txWriteCrlf p
  -- To: <sip:<num>@<dstIp>[:<dstPort>]>\r\n
  txByte p 0x54; txByte (p+1) 0x6F; txByte (p+2) 0x3A; txByte (p+3) 0x20; txByte (p+4) 0x3C -- "To: <"
  p ← txWriteSipColon (p + 5)
  p ← txWriteDialNum p numLen
  txByte p 0x40
  p ← txWriteIpDotted (p + 1) dstIp
  p ← txWriteDstPortIfCustom p dstPort
  txByte p 0x3E
  p ← txWriteCrlf (p + 1)
  -- Call-ID: <callIdHex32>@<srcIp>\r\n
  txByte p 0x43; txByte (p+1) 0x61; txByte (p+2) 0x6C; txByte (p+3) 0x6C; txByte (p+4) 0x2D
  txByte (p+5) 0x49; txByte (p+6) 0x44; txByte (p+7) 0x3A; txByte (p+8) 0x20 -- "Call-ID: "
  p ← txWriteHex32 (p + 9) callId
  txByte p 0x40
  p ← txWriteIpDotted (p + 1) srcIp
  p ← txWriteCrlf p
  -- CSeq: <cseq> <INVITE|ACK|BYE>\r\n
  txByte p 0x43; txByte (p+1) 0x53; txByte (p+2) 0x65; txByte (p+3) 0x71; txByte (p+4) 0x3A; txByte (p+5) 0x20
  p ← txWriteDecU16 (p + 6) cseq
  txByte p 0x20; p := p + 1
  if methodKind == 0 then -- "INVITE"
    txByte p 0x49; txByte (p+1) 0x4E; txByte (p+2) 0x56; txByte (p+3) 0x49; txByte (p+4) 0x54; txByte (p+5) 0x45
    p := p + 6
  else if methodKind == 1 then -- "ACK"
    txByte p 0x41; txByte (p+1) 0x43; txByte (p+2) 0x4B
    p := p + 3
  else -- "BYE"
    txByte p 0x42; txByte (p+1) 0x59; txByte (p+2) 0x45
    p := p + 3
  p ← txWriteCrlf p
  -- Max-Forwards: 70\r\n
  txByte p 0x4D; txByte (p+1) 0x61; txByte (p+2) 0x78; txByte (p+3) 0x2D
  txByte (p+4) 0x46; txByte (p+5) 0x6F; txByte (p+6) 0x72; txByte (p+7) 0x77
  txByte (p+8) 0x61; txByte (p+9) 0x72; txByte (p+10) 0x64; txByte (p+11) 0x73
  txByte (p+12) 0x3A; txByte (p+13) 0x20; txByte (p+14) 0x37; txByte (p+15) 0x30
  txWriteCrlf (p + 16)

/-- Write RFC 4566 SDP body at `tx_buf[off..]` with explicit media IPv4 & UDP port. -/
private def txWriteSdpBodyFor (off mediaIp mediaPort : UInt64) : BaseIO UInt64 := do
  let mport := if mediaPort == 0 then rtpPortDefault else (mediaPort &&& 0xFFFF)
  let mut p := off
  -- "v=0\r\n"
  txByte p 0x76; txByte (p+1) 0x3D; txByte (p+2) 0x30; p ← txWriteCrlf (p + 3)
  -- "o=- 0 0 IN IP4 0.0.0.0\r\n"
  txByte p 0x6F; txByte (p+1) 0x3D; txByte (p+2) 0x2D; txByte (p+3) 0x20
  txByte (p+4) 0x30; txByte (p+5) 0x20; txByte (p+6) 0x30; txByte (p+7) 0x20
  txByte (p+8) 0x49; txByte (p+9) 0x4E; txByte (p+10) 0x20; txByte (p+11) 0x49
  txByte (p+12) 0x50; txByte (p+13) 0x34; txByte (p+14) 0x20; txByte (p+15) 0x30
  txByte (p+16) 0x2E; txByte (p+17) 0x30; txByte (p+18) 0x2E; txByte (p+19) 0x30
  txByte (p+20) 0x2E; txByte (p+21) 0x30; p ← txWriteCrlf (p + 22)
  -- "s=-\r\n"
  txByte p 0x73; txByte (p+1) 0x3D; txByte (p+2) 0x2D; p ← txWriteCrlf (p + 3)
  -- "c=IN IP4 <mediaIp>\r\n"
  txByte p 0x63; txByte (p+1) 0x3D; txByte (p+2) 0x49; txByte (p+3) 0x4E
  txByte (p+4) 0x20; txByte (p+5) 0x49; txByte (p+6) 0x50; txByte (p+7) 0x34; txByte (p+8) 0x20
  p ← txWriteIpDotted (p + 9) mediaIp; p ← txWriteCrlf p
  -- "t=0 0\r\n"
  txByte p 0x74; txByte (p+1) 0x3D; txByte (p+2) 0x30; txByte (p+3) 0x20; txByte (p+4) 0x30
  p ← txWriteCrlf (p + 5)
  -- "m=audio <mport> RTP/AVP 0\r\n"
  txByte p 0x6D; txByte (p+1) 0x3D; txByte (p+2) 0x61; txByte (p+3) 0x75
  txByte (p+4) 0x64; txByte (p+5) 0x69; txByte (p+6) 0x6F; txByte (p+7) 0x20
  p ← txWriteDecU16 (p + 8) mport
  txByte p 0x20; txByte (p+1) 0x52; txByte (p+2) 0x54; txByte (p+3) 0x50
  txByte (p+4) 0x2F; txByte (p+5) 0x41; txByte (p+6) 0x56; txByte (p+7) 0x50
  txByte (p+8) 0x20; txByte (p+9) 0x30; p ← txWriteCrlf (p + 10)
  -- "a=rtpmap:0 PCMU/8000\r\n"
  txByte p 0x61; txByte (p+1) 0x3D; txByte (p+2) 0x72; txByte (p+3) 0x74
  txByte (p+4) 0x70; txByte (p+5) 0x6D; txByte (p+6) 0x61; txByte (p+7) 0x70
  txByte (p+8) 0x3A; txByte (p+9) 0x30; txByte (p+10) 0x20; txByte (p+11) 0x50
  txByte (p+12) 0x43; txByte (p+13) 0x4D; txByte (p+14) 0x55; txByte (p+15) 0x2F
  txByte (p+16) 0x38; txByte (p+17) 0x30; txByte (p+18) 0x30; txByte (p+19) 0x30
  txWriteCrlf (p + 20)

private def txWriteSdpBody (off srcIp : UInt64) : BaseIO UInt64 :=
  txWriteSdpBodyFor off srcIp rtpPortDefault

/-- Compute exact dotted-IPv4 decimal string length (`7..15`) so `Content-Length` is known upfront. -/
def decByteLenPure (b : UInt64) : UInt64 :=
  let v := b &&& 0xFF
  if v >= 100 then 3 else if v >= 10 then 2 else 1

def decU16LenPure (v : UInt64) : UInt64 :=
  let x := v &&& 0xFFFF
  if x >= 10000 then 5 else if x >= 1000 then 4 else if x >= 100 then 3 else if x >= 10 then 2 else 1

def ipDottedLenPure (ip : UInt64) : UInt64 :=
  decByteLenPure (ip >>> 24) + decByteLenPure (ip >>> 16) +
  decByteLenPure (ip >>> 8) + decByteLenPure ip + 3

def sdpBodyLenForPure (mediaIp mediaPort : UInt64) : UInt64 :=
  let mport := if mediaPort == 0 then rtpPortDefault else (mediaPort &&& 0xFFFF)
  5 + 24 + 5 + 9 + ipDottedLenPure mediaIp + 2 + 7 + 8 + decU16LenPure mport + 12 + 22

def sdpBodyLenPure (srcIp : UInt64) : UInt64 :=
  sdpBodyLenForPure srcIp rtpPortDefault

/-! ## 5. Exported RFC 3261 SIP + SDP Client API -/

/-- Build a complete 802.3 + IPv4 + UDP (`5060 -> dstPort`, `0` defaults to `5060`) `SIP INVITE` + `SDP`
    packet in `tx_buf` (`<= 512 B` for port 5060, `<= 524 B` worst-case for custom 5-digit port).
    Reads dialed ASCII number from `rx_buf[0..numLen-1]`. Returns total Ethernet frame length. -/
def buildSipInvitePort
    (srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32 callId32 cseq32 numLen32 : UInt32)
    : BaseIO UInt64 := do
  let sip := srcIp32.toUInt64; let dip := dstIp32.toUInt64
  let dport := normalizeSipPort dstPort32.toUInt64
  let cid := callId32.toUInt64; let csq := cseq32.toUInt64
  let nlen := numLen32.toUInt64
  let mut p : UInt64 := ethIpUdpLen -- 42
  -- "INVITE sip:<num>@<dstIp>[:<dstPort>] SIP/2.0\r\n"
  txByte p 0x49; txByte (p+1) 0x4E; txByte (p+2) 0x56; txByte (p+3) 0x49
  txByte (p+4) 0x54; txByte (p+5) 0x45; txByte (p+6) 0x20
  p ← txWriteSipColon (p + 7)
  p ← txWriteDialNum p nlen
  txByte p 0x40
  p ← txWriteIpDotted (p + 1) dip
  p ← txWriteDstPortIfCustom p dport
  p ← txWriteSip20Crlf p
  p ← txWriteSipCommonHdrsPort p sip dip dport cid csq nlen 0
  -- Contact: <sip:s@<srcIp>:5060>\r\n
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74
  txByte (p+4) 0x61; txByte (p+5) 0x63; txByte (p+6) 0x74; txByte (p+7) 0x3A
  txByte (p+8) 0x20; txByte (p+9) 0x3C
  p ← txWriteSipColon (p + 10)
  txByte p 0x73; txByte (p+1) 0x40
  p ← txWriteIpDotted (p + 2) sip
  p ← txWritePort5060 p
  txByte p 0x3E; p ← txWriteCrlf (p + 1)
  -- Content-Type: application/sdp\r\n
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
  txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x54; txByte (p+9) 0x79
  txByte (p+10) 0x70; txByte (p+11) 0x65; txByte (p+12) 0x3A; txByte (p+13) 0x20
  txByte (p+14) 0x61; txByte (p+15) 0x70; txByte (p+16) 0x70; txByte (p+17) 0x6C
  txByte (p+18) 0x69; txByte (p+19) 0x63; txByte (p+20) 0x61; txByte (p+21) 0x74
  txByte (p+22) 0x69; txByte (p+23) 0x6F; txByte (p+24) 0x6E; txByte (p+25) 0x2F
  txByte (p+26) 0x73; txByte (p+27) 0x64; txByte (p+28) 0x70
  p ← txWriteCrlf (p + 29)
  -- Content-Length: <sdpLen>\r\n\r\n
  let ovIp ← sdpMediaIpRef.get
  let ovPort ← sdpMediaPortRef.get
  let sdpIp := if ovIp != 0 then ovIp.toUInt64 else sip
  let sdpPort := if ovPort != 0 then ovPort.toUInt64 else rtpPortDefault
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
  txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x4C; txByte (p+9) 0x65
  txByte (p+10) 0x6E; txByte (p+11) 0x67; txByte (p+12) 0x74; txByte (p+13) 0x68
  txByte (p+14) 0x3A; txByte (p+15) 0x20
  p ← txWriteDecU16 (p + 16) (sdpBodyLenForPure sdpIp sdpPort)
  p ← txWriteCrlf p
  p ← txWriteCrlf p
  p ← txWriteSdpBodyFor p sdpIp sdpPort
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip sipPortDefault dport (cid &&& 0xFFFF) p

/-- Build a complete 802.3 + IPv4 + UDP (`5060 -> 5060`) `SIP INVITE` + `SDP` packet in `tx_buf`
    (guaranteed `<= 512 B`!). Reads dialed ASCII number from `rx_buf[0..numLen-1]`.
    Returns total Ethernet frame length. -/
def buildSipInvite
    (srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 callId32 cseq32 numLen32 : UInt32)
    : BaseIO UInt64 :=
  buildSipInvitePort srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 5060 callId32 cseq32 numLen32

/-- Build a complete 802.3 + IPv4 + UDP (`5060 -> dstPort`, `0` defaults to `5060`) `SIP ACK` (`isBye=0`)
    or `SIP BYE` (`isBye!=0`) packet in `tx_buf`. Reads dialed ASCII number from `rx_buf[0..numLen-1]`.
    Returns total Ethernet length. -/
def buildSipAckOrByePort
    (isBye32 srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32 callId32 cseq32 numLen32 : UInt32)
    : BaseIO UInt64 := do
  let isBye := isBye32 != 0
  let sip := srcIp32.toUInt64; let dip := dstIp32.toUInt64
  let dport := normalizeSipPort dstPort32.toUInt64
  let cid := callId32.toUInt64; let csq := cseq32.toUInt64
  let nlen := numLen32.toUInt64
  let mut p : UInt64 := ethIpUdpLen
  if isBye then
    txByte p 0x42; txByte (p+1) 0x59; txByte (p+2) 0x45; txByte (p+3) 0x20 -- "BYE "
  else
    txByte p 0x41; txByte (p+1) 0x43; txByte (p+2) 0x4B; txByte (p+3) 0x20 -- "ACK "
  p ← txWriteSipColon (p + 4)
  p ← txWriteDialNum p nlen
  txByte p 0x40
  p ← txWriteIpDotted (p + 1) dip
  p ← txWriteDstPortIfCustom p dport
  p ← txWriteSip20Crlf p
  p ← txWriteSipCommonHdrsPort p sip dip dport cid csq nlen (if isBye then 2 else 1)
  -- Content-Length: 0\r\n\r\n
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
  txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x4C; txByte (p+9) 0x65
  txByte (p+10) 0x6E; txByte (p+11) 0x67; txByte (p+12) 0x74; txByte (p+13) 0x68
  txByte (p+14) 0x3A; txByte (p+15) 0x20; txByte (p+16) 0x30
  p ← txWriteCrlf (p + 17)
  p ← txWriteCrlf p
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip sipPortDefault dport ((cid ^^^ (if isBye then 0xBEEF else 0xACE0)) &&& 0xFFFF) p

/-- Build a complete 802.3 + IPv4 + UDP (`5060 -> 5060`) `SIP ACK` (`isBye=0`) or `SIP BYE` (`isBye!=0`)
    packet in `tx_buf`. Reads dialed ASCII number from `rx_buf[0..numLen-1]`. Returns total Ethernet length. -/
def buildSipAckOrBye
    (isBye32 srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 callId32 cseq32 numLen32 : UInt32)
    : BaseIO UInt64 :=
  buildSipAckOrByePort isBye32 srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 5060 callId32 cseq32 numLen32

/-- Parse decimal unsigned integer (`1..65535`) starting at `rx_buf[pos..limit-1]`. -/
private partial def parseDecPortLoop (pos limit acc digits : UInt64) : BaseIO UInt64 := do
  if pos >= limit || digits >= 5 then return acc
  let b ← rxByte pos
  if b >= 0x30 && b <= 0x39 then
    let nxt := ((acc <<< 3) + (acc <<< 1)) + (b - 0x30)
    parseDecPortLoop (pos + 1) limit nxt (digits + 1)
  else
    return acc

/-- Scan `rx_buf[pos..limit-1]` for `"m=audio "` (8 B) and parse decimal RTP port (`0` if absent). -/
private partial def findSdpAudioPortLoop (pos limit : UInt64) : BaseIO UInt64 := do
  if pos + 9 > limit then return 0
  let b0 ← rxByte pos
  if b0 == 0x6D then -- 'm'
    let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2); let b3 ← rxByte (pos+3)
    let b4 ← rxByte (pos+4); let b5 ← rxByte (pos+5); let b6 ← rxByte (pos+6); let b7 ← rxByte (pos+7)
    if b1 == 0x3D && b2 == 0x61 && b3 == 0x75 && b4 == 0x64 && b5 == 0x69 && b6 == 0x6F && b7 == 0x20 then
      let port ← parseDecPortLoop (pos + 8) limit 0 0
      if port > 0 && port <= 65535 then return port
  findSdpAudioPortLoop (pos + 1) limit

private partial def parseDecOctetLoop (pos limit acc digits : UInt64) : BaseIO (UInt64 × UInt64 × UInt64) := do
  if pos >= limit || digits >= 3 then return (pos, acc, digits)
  let b ← rxByte pos
  if b >= 0x30 && b <= 0x39 then
    let nxt := ((acc <<< 3) + (acc <<< 1)) + (b - 0x30)
    parseDecOctetLoop (pos + 1) limit nxt (digits + 1)
  else
    return (pos, acc, digits)

private def parseDottedIpv4Rx (pos limit : UInt64) : BaseIO UInt32 := do
  let (p1, o0, d0) ← parseDecOctetLoop pos limit 0 0
  if d0 == 0 || o0 > 255 || p1 >= limit || (← rxByte p1) != 0x2E then return 0
  let (p2, o1, d1) ← parseDecOctetLoop (p1 + 1) limit 0 0
  if d1 == 0 || o1 > 255 || p2 >= limit || (← rxByte p2) != 0x2E then return 0
  let (p3, o2, d2) ← parseDecOctetLoop (p2 + 1) limit 0 0
  if d2 == 0 || o2 > 255 || p3 >= limit || (← rxByte p3) != 0x2E then return 0
  let (_, o3, d3) ← parseDecOctetLoop (p3 + 1) limit 0 0
  if d3 == 0 || o3 > 255 then return 0
  return ((o0 <<< 24) ||| (o1 <<< 16) ||| (o2 <<< 8) ||| o3).toUInt32

/-- Scan `rx_buf[pos..limit-1]` for `"c=IN IP4 "` (9 B) and parse dotted IPv4 (`0` if absent). -/
private partial def findSdpConnIpLoop (pos limit : UInt64) : BaseIO UInt32 := do
  if pos + 16 > limit then return 0
  let b0 ← rxByte pos
  if b0 == 0x63 then -- 'c'
    let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2); let b3 ← rxByte (pos+3)
    let b4 ← rxByte (pos+4); let b5 ← rxByte (pos+5); let b6 ← rxByte (pos+6)
    let b7 ← rxByte (pos+7); let b8 ← rxByte (pos+8)
    if b1 == 0x3D && b2 == 0x49 && b3 == 0x4E && b4 == 0x20 &&
       b5 == 0x49 && b6 == 0x50 && b7 == 0x34 && b8 == 0x20 then
      let ip ← parseDottedIpv4Rx (pos + 9) limit
      if ip != 0 then return ip
  findSdpConnIpLoop (pos + 1) limit

private partial def findAudioLineOffLoop (pos limit : UInt64) : BaseIO UInt64 := do
  if pos + 9 > limit then return 0
  if (← rxByte pos) == 0x6D then
    let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2); let b3 ← rxByte (pos+3)
    let b4 ← rxByte (pos+4); let b5 ← rxByte (pos+5); let b6 ← rxByte (pos+6); let b7 ← rxByte (pos+7)
    if b1 == 0x3D && b2 == 0x61 && b3 == 0x75 && b4 == 0x64 && b5 == 0x69 && b6 == 0x6F && b7 == 0x20 then
      return pos + 8
  findAudioLineOffLoop (pos + 1) limit

private partial def findNextMediaLineLoop (pos limit : UInt64) : BaseIO UInt64 := do
  if pos + 3 > limit then return limit
  let b0 ← rxByte pos
  if (b0 == 0x0A || b0 == 0x0D) && (← rxByte (pos + 1)) == 0x6D && (← rxByte (pos + 2)) == 0x3D then
    return pos + 1
  findNextMediaLineLoop (pos + 1) limit

/-- Parses SDP `c=IN IP4 <a.b.c.d>` from a received SIP request (`INVITE`) or response (`180`/`183`/`200`)
    frame in `rx_buf[0..ethLen-1]`, preferring media-level `c=` under `m=audio` over session-level `c=`. -/
def parseSdpConnIp (ethLen32 : UInt32) : BaseIO UInt32 := do
  let rlen := ethLen32.toUInt64
  if rlen < ethIpUdpLen + 24 || rlen > ethMaxFrameLen then return 0
  let mOff ← findAudioLineOffLoop ethIpUdpLen rlen
  if mOff != 0 then
    let mStop ← findNextMediaLineLoop mOff rlen
    let mIp ← findSdpConnIpLoop mOff mStop
    if mIp != 0 then return mIp
  findSdpConnIpLoop ethIpUdpLen rlen

/-- Case-insensitive check if `rx_buf[pos..pos+7]` matches lowercase 8-char hex of `expectedCallId`. -/
private def asciiLower (b : UInt64) : UInt64 :=
  if b >= 0x41 && b <= 0x5A then b + 32 else b

private partial def findCallIdHexLoop (pos limit cid : UInt64) : BaseIO Bool := do
  if pos + 8 > limit then return false
  let c0 := hexCharPure (cid >>> 28)
  let b0 ← rxByte pos
  if asciiLower b0 == c0 then
    let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2); let b3 ← rxByte (pos+3)
    let b4 ← rxByte (pos+4); let b5 ← rxByte (pos+5); let b6 ← rxByte (pos+6); let b7 ← rxByte (pos+7)
    if asciiLower b1 == hexCharPure (cid >>> 24) &&
       asciiLower b2 == hexCharPure (cid >>> 20) &&
       asciiLower b3 == hexCharPure (cid >>> 16) &&
       asciiLower b4 == hexCharPure (cid >>> 12) &&
       asciiLower b5 == hexCharPure (cid >>> 8) &&
       asciiLower b6 == hexCharPure (cid >>> 4) &&
       asciiLower b7 == hexCharPure cid then
      return true
  findCallIdHexLoop (pos + 1) limit cid

/-- Zero-PII diagnostic code for why `parseSipResponse` rejected a frame in `rx_buf[0..ethLen-1]`:
    `1=len, 2=eth/ip, 3=ipCsum, 4=port, 5=udpLen, 6=udpCsum, 7=callIdMismatch, 8=notSipResp, 9=badStatus, 0=ok`. -/
def diagnoseSipRespReject (ethLen32 expectedCallId32 : UInt32) : BaseIO (UInt32 × UInt32 × UInt32) := do
  let rlen := ethLen32.toUInt64
  if rlen < ethIpUdpLen + 12 || rlen > ethMaxFrameLen then return (1, ethLen32, 0)
  let etype ← rxReadU16BE 12
  let verIhl ← rxByte 14
  let ihl := verIhl &&& 0xF
  let ipHdrLen := ihl <<< 2
  let ipTotalLen ← rxReadU16BE 16
  let proto ← rxByte 23
  if etype != ethTypeIpv4 || (verIhl >>> 4) != 4 || ihl < 5 || proto != ipv4ProtoUdp ||
     ipTotalLen < ipHdrLen + udpHdrLen + 12 || ethHdrLen + ipTotalLen > rlen then
    return (2, ipTotalLen.toUInt32, rlen.toUInt32)
  let ipAcc ← csumRxRangeLoop ethHdrLen (ethHdrLen + ipHdrLen) 0
  if foldCsum16 ipAcc != 0 then return (3, ipTotalLen.toUInt32, 0)
  let udpOff := ethHdrLen + ipHdrLen
  let sport ← rxReadU16BE udpOff
  let dport ← rxReadU16BE (udpOff + 2)
  let expPort ← sipExpectPortRef.get
  if sport != sipPortDefault && dport != sipPortDefault && sport != expPort && dport != expPort then
    return (4, sport.toUInt32, dport.toUInt32)
  let udpLen ← rxReadU16BE (udpOff + 4)
  if udpLen < udpHdrLen + 12 || udpOff + udpLen > ethHdrLen + ipTotalLen then
    return (5, udpLen.toUInt32, ipTotalLen.toUInt32)
  let udpCsum ← rxReadU16BE (udpOff + 6)
  if udpCsum != 0 then
    let srcIp ← rxReadU32BE 26
    let dstIp ← rxReadU32BE 30
    let pseudo := csumAddIp32 (csumAddIp32 0 srcIp) dstIp + ipv4ProtoUdp + udpLen
    let uAcc ← csumRxRangeLoop udpOff (udpOff + udpLen) pseudo
    if foldCsum16 uAcc != 0 then return (6, udpLen.toUInt32, udpCsum.toUInt32)
  let sipOff := udpOff + udpHdrLen
  let sipEnd := udpOff + udpLen
  let b0 ← rxByte sipOff; let b1 ← rxByte (sipOff+1); let b2 ← rxByte (sipOff+2); let b3 ← rxByte (sipOff+3)
  let stCode : UInt32 ←
    if b0 == 0x53 && b1 == 0x49 && b2 == 0x50 && b3 == 0x2F then do
      let d0 ← rxByte (sipOff + 8); let d1 ← rxByte (sipOff + 9); let d2 ← rxByte (sipOff + 10)
      pure (parseDec3Pure d0 d1 d2).toUInt32
    else
      pure ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3).toUInt32
  if expectedCallId32 != 0 then
    let okCid ← findCallIdHexLoop sipOff sipEnd expectedCallId32.toUInt64
    if !okCid then return (7, stCode, udpLen.toUInt32)
  if b0 == 0x42 && b1 == 0x59 && b2 == 0x45 && b3 == 0x20 then return (0, 0, udpLen.toUInt32)
  if b0 != 0x53 || b1 != 0x49 || b2 != 0x50 || b3 != 0x2F then return (8, stCode, udpLen.toUInt32)
  if stCode < 100 || stCode > 699 then return (9, stCode, udpLen.toUInt32)
  return (0, stCode, udpLen.toUInt32)

/-- Parse incoming 802.3 + IPv4 + UDP (`5060`) SIP response (`SIP/2.0 NNN`) or incoming `BYE` request
    in `rx_buf[0..ethLen-1]`, plus SDP `m=audio <rtpPort>`.
    Returns `(1 <<< 63) | (isByeReq <<< 48) | (statusCode <<< 32) | remoteRtpPort` (or `0`). -/
def parseSipResponse (ethLen32 expectedCallId32 : UInt32) : BaseIO UInt64 := do
  let rlen := ethLen32.toUInt64
  if rlen < ethIpUdpLen + 12 || rlen > ethMaxFrameLen then return 0
  let etype ← rxReadU16BE 12
  if etype != ethTypeIpv4 then return 0
  let verIhl ← rxByte 14
  if (verIhl >>> 4) != 4 then return 0
  let ihl := verIhl &&& 0xF
  if ihl < 5 then return 0
  let ipHdrLen := ihl <<< 2
  let ipTotalLen ← rxReadU16BE 16
  if ipTotalLen < ipHdrLen + udpHdrLen + 12 || ethHdrLen + ipTotalLen > rlen then return 0
  let proto ← rxByte 23
  if proto != ipv4ProtoUdp then return 0
  let ipAcc ← csumRxRangeLoop ethHdrLen (ethHdrLen + ipHdrLen) 0
  if foldCsum16 ipAcc != 0 then return 0
  let udpOff := ethHdrLen + ipHdrLen
  if udpOff + udpHdrLen + 12 > ethHdrLen + ipTotalLen then return 0
  let sport ← rxReadU16BE udpOff
  let dport ← rxReadU16BE (udpOff + 2)
  let expPort ← sipExpectPortRef.get
  if sport != sipPortDefault && dport != sipPortDefault && sport != expPort && dport != expPort then return 0
  let udpLen ← rxReadU16BE (udpOff + 4)
  if udpLen < udpHdrLen + 12 || udpOff + udpLen > ethHdrLen + ipTotalLen then return 0
  let udpCsum ← rxReadU16BE (udpOff + 6)
  if udpCsum != 0 then
    let srcIp ← rxReadU32BE 26
    let dstIp ← rxReadU32BE 30
    let pseudo := csumAddIp32 (csumAddIp32 0 srcIp) dstIp + ipv4ProtoUdp + udpLen
    let uAcc ← csumRxRangeLoop udpOff (udpOff + udpLen) pseudo
    if foldCsum16 uAcc != 0 then return 0
  let sipOff := udpOff + udpHdrLen
  let sipEnd := udpOff + udpLen
  if expectedCallId32 != 0 then
    let okCid ← findCallIdHexLoop sipOff sipEnd expectedCallId32.toUInt64
    if !okCid then return 0
  let b0 ← rxByte sipOff; let b1 ← rxByte (sipOff+1); let b2 ← rxByte (sipOff+2); let b3 ← rxByte (sipOff+3)
  -- Incoming "BYE " request from remote party
  if b0 == 0x42 && b1 == 0x59 && b2 == 0x45 && b3 == 0x20 then
    return packSipRespResult 1 0 0
  -- Incoming "SIP/2.0 NNN" response
  let b4 ← rxByte (sipOff+4); let b5 ← rxByte (sipOff+5); let b6 ← rxByte (sipOff+6); let b7 ← rxByte (sipOff+7)
  if b0 != 0x53 || b1 != 0x49 || b2 != 0x50 || b3 != 0x2F ||
     b4 != 0x32 || b5 != 0x2E || b6 != 0x30 || b7 != 0x20 then
    return 0
  let d0 ← rxByte (sipOff + 8); let d1 ← rxByte (sipOff + 9); let d2 ← rxByte (sipOff + 10)
  let status := parseDec3Pure d0 d1 d2
  if status < 100 || status > 699 then return 0
  let rtpPort ← findSdpAudioPortLoop (sipOff + 12) sipEnd
  return packSipRespResult 0 status rtpPort

/-! ## 6. Exported RFC 3550 RTP G.711 µ-law PCMU Voice Engine (`214 B`, 20 ms @ 8 kHz) -/

private partial def fillRtpPcmuLoop (idx off p1 p2 step1 step2 : UInt64) : BaseIO Unit := do
  if idx >= rtpPcmuSamples then return ()
  let u : UInt64 :=
    if step1 == 0 then ulawSilence
    else if step2 == 0 then ulawEncodePure (synthPcmSamplePure p1 step1)
    else ulawEncodePure (pcmAvg2Pure (synthPcmSamplePure p1 step1) (synthPcmSamplePure p2 step2))
  txByte (off + idx) u
  fillRtpPcmuLoop (idx + 1) off ((p1 + step1) &&& 0xFFFF) ((p2 + step2) &&& 0xFFFF) step1 step2

/-- Build a complete `214 B` 802.3 + IPv4 + UDP (`5062 -> dstPort`) + 12-byte RFC 3550 RTP
    (`V=2, PT=0 PCMU`) + 160 bytes (20 ms @ 8 kHz) live G.711 µ-law audio frame in `tx_buf`.
    `toneCode`: `0=440Hz`, `1=880Hz`, `2=ringback 440+480Hz`, `3=silence`, `'0'..'9'/'*'/'#'=DTMF`.
    Returns `214`. -/
def buildRtpPcmu
    (srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32
     seq32 ts32 ssrc32 toneCode32 : UInt32) : BaseIO UInt64 := do
  let sip := srcIp32.toUInt64; let dip := dstIp32.toUInt64
  let dport := dstPort32.toUInt64 &&& 0xFFFF
  let seq := seq32.toUInt64 &&& 0xFFFF
  let ts  := ts32.toUInt64
  let ssrc := ssrc32.toUInt64
  let tcode := toneCode32.toUInt64
  -- 12-byte RFC 3550 RTP header at tx_buf[42..53]
  txByte 42 rtpVer2Byte
  txByte 43 rtpPtPcmu
  txWriteU16BE 44 seq
  txWriteU32BE 46 ts
  txWriteU32BE 50 ssrc
  -- 160 bytes G.711 u-law PCMU at tx_buf[54..213] (exact continuous phase across packets via ts * step!)
  let s1 := toneStepLo tcode
  let s2 := toneStepHi tcode
  let initP1 := mulU16Mod ts s1
  let initP2 := mulU16Mod ts s2
  fillRtpPcmuLoop 0 54 initP1 initP2 s1 s2
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip rtpPortDefault dport seq rtpPcmuFrameLen

private partial def rtpPeakAmpLoop (pos stop best : UInt64) : BaseIO UInt64 := do
  if pos >= stop then return best
  let u ← rxByte pos
  let amp := pcmAbs16Pure (ulawDecodePure u)
  rtpPeakAmpLoop (pos + 1) stop (if amp > best then amp else best)

private def rtpResolvePayloadOff (rlen : UInt64) : BaseIO UInt64 := do
  if rlen < ethIpUdpLen + rtpHdrLen + 1 || rlen > ethMaxFrameLen then return 0
  let verIhl ← rxByte 14
  if (verIhl >>> 4) != 4 then return 0
  let ihl := verIhl &&& 0xF
  if ihl < 5 then return 0
  let ipHdrLen := ihl <<< 2
  let ipTotalLen ← rxReadU16BE 16
  if ipTotalLen < ipHdrLen + udpHdrLen + rtpHdrLen + 1 || ethHdrLen + ipTotalLen > rlen then return 0
  let udpOff := ethHdrLen + ipHdrLen
  let udpLen ← rxReadU16BE (udpOff + 4)
  if udpLen < udpHdrLen + rtpHdrLen + 1 || udpOff + udpLen > ethHdrLen + ipTotalLen then return 0
  let rtpOff := udpOff + udpHdrLen
  let b0 ← rxByte rtpOff
  if (b0 >>> 6) != 2 then return 0
  let csrcBytes := (b0 &&& 0x0F) <<< 2
  let rtpEnd := udpOff + udpLen
  let mut payOff := rtpOff + rtpHdrLen + csrcBytes
  if (b0 &&& 0x10) != 0 then
    if payOff + 4 > rtpEnd then return 0
    let extWords ← rxReadU16BE (payOff + 2)
    let extBytes : UInt64 := (4 : UInt64) + (extWords <<< 2)
    if payOff + extBytes >= rtpEnd then return 0
    payOff := payOff + extBytes
  if payOff >= rtpEnd then return 0
  return payOff

/-- Return byte offset of G.711 µ-law PCMU payload in `rx_buf[0..ethLen-1]` (typically `54`),
    or `0` if invalid/truncated. -/
def rtpPayloadOffset (ethLen32 : UInt32) : BaseIO UInt32 := do
  let off ← rtpResolvePayloadOff ethLen32.toUInt64
  return off.toUInt32

/-- Validate an incoming 802.3 + IPv4 + UDP (`dport == expectedDstPort`) + RFC 3550 RTP (`V=2, PT=0 PCMU`)
    packet in `rx_buf[0..ethLen-1]` and compute peak audio amplitude (`0..32767`) for live OLED VU meter.
    Returns `(1 <<< 63) | (peakAmp <<< 48) | (payLen <<< 32) | (seq <<< 16) | ssrcLo16` (or `0`). -/
def parseRtpPcmu (ethLen32 expectedDstPort32 : UInt32) : BaseIO UInt64 := do
  let rlen := ethLen32.toUInt64
  if rlen < ethIpUdpLen + rtpHdrLen + 1 || rlen > ethMaxFrameLen then return 0
  let etype ← rxReadU16BE 12
  if etype != ethTypeIpv4 then return 0
  let verIhl ← rxByte 14
  if (verIhl >>> 4) != 4 then return 0
  let ihl := verIhl &&& 0xF
  if ihl < 5 then return 0
  let ipHdrLen := ihl <<< 2
  let ipTotalLen ← rxReadU16BE 16
  if ipTotalLen < ipHdrLen + udpHdrLen + rtpHdrLen + 1 || ethHdrLen + ipTotalLen > rlen then return 0
  let proto ← rxByte 23
  if proto != ipv4ProtoUdp then return 0
  let ipAcc ← csumRxRangeLoop ethHdrLen (ethHdrLen + ipHdrLen) 0
  if foldCsum16 ipAcc != 0 then return 0
  let udpOff := ethHdrLen + ipHdrLen
  let dport ← rxReadU16BE (udpOff + 2)
  let expPort := expectedDstPort32.toUInt64 &&& 0xFFFF
  if expPort != 0 && dport != expPort then return 0
  let udpLen ← rxReadU16BE (udpOff + 4)
  if udpLen < udpHdrLen + rtpHdrLen + 1 || udpOff + udpLen > ethHdrLen + ipTotalLen then return 0
  let udpCsum ← rxReadU16BE (udpOff + 6)
  if udpCsum != 0 then
    let srcIp ← rxReadU32BE 26
    let dstIp ← rxReadU32BE 30
    let pseudo := csumAddIp32 (csumAddIp32 0 srcIp) dstIp + ipv4ProtoUdp + udpLen
    let uAcc ← csumRxRangeLoop udpOff (udpOff + udpLen) pseudo
    if foldCsum16 uAcc != 0 then return 0
  let rtpOff := udpOff + udpHdrLen
  let b1 ← rxByte (rtpOff + 1)
  if (b1 &&& 0x7F) != rtpPtPcmu then return 0 -- require PT=0 (PCMU)
  let payOff ← rtpResolvePayloadOff rlen
  if payOff == 0 then return 0
  let rtpEnd := udpOff + udpLen
  if payOff >= rtpEnd then return 0
  let payLen := rtpEnd - payOff
  let seq ← rxReadU16BE (rtpOff + 2)
  let ssrcLo16 ← rxReadU16BE (rtpOff + 10)
  let peak ← rtpPeakAmpLoop payOff rtpEnd 0
  return packRtpRxResult peak payLen seq ssrcLo16

/-! ## 6b. Pure-Lean 4 RFC 1321 MD5 & RFC 2617 SIP Digest Auth + `REGISTER` / Auth `INVITE` -/

-- Staging layout inside `g_net_rx_buf[1600]` (for Digest / REGISTER / Auth INVITE builders):
--   [0..31]    num    (dialed extension/number, max 32 B)
--   [32..63]   user   (SIP username/auth ID, max 32 B)
--   [64..127]  domain (SIP registrar domain or IPv4 ASCII, max 64 B)
--   [128..175] pass   (SIP password, max 48 B; zeroized by caller after use)
--   [176..239] realm  (401/407 challenge realm, max 64 B)
--   [240..303] nonce  (401/407 challenge nonce, max 64 B)
--
-- Internal scratch layout inside `g_net_tx_buf[1600]` (wiped to 0x00 before returning):
--   [1424..1455] HA1 hex (32 B)
--   [1456..1487] HA2 hex (32 B)
--   [1488..1519] Digest response hex (32 B)
--   [1520..1535] MD5 state A,B,C,D (16 B LE u32)
--   [1536..1599] MD5 64-byte block buffer (64 B)
def sipRxNumOff     : UInt64 := 0
def sipRxNumMax     : UInt64 := 32
def sipRxUserOff    : UInt64 := 32
def sipRxUserMax    : UInt64 := 32
def sipRxDomOff     : UInt64 := 64
def sipRxDomMax     : UInt64 := 64
def sipRxPassOff    : UInt64 := 128
def sipRxPassMax    : UInt64 := 48
def sipRxRealmOff   : UInt64 := 176
def sipRxRealmMax   : UInt64 := 64
def sipRxNonceOff   : UInt64 := 240
def sipRxNonceMax   : UInt64 := 64

def sipTxHa1HexOff  : UInt64 := 1424
def sipTxHa2HexOff  : UInt64 := 1456
def sipTxRespHexOff : UInt64 := 1488
def sipTxFrameMax   : UInt64 := 1420 -- strictly below scratch [1424..1599] and MTU 1518
def md5StateOff     : UInt64 := 1520
def md5BlockOff     : UInt64 := 1536
def sipScratchEnd   : UInt64 := 1600

def md5Mask32       : UInt64 := 0xFFFFFFFF
def md5IvA          : UInt64 := 0x67452301
def md5IvB          : UInt64 := 0xEFCDAB89
def md5IvC          : UInt64 := 0x98BADCFE
def md5IvD          : UInt64 := 0x10325476

def md5MsgIdx (i : UInt64) : UInt64 :=
  if i < 16 then i
  else if i < 32 then ((i <<< 2) + i + 1) &&& 0x0F
  else if i < 48 then ((i <<< 1) + i + 5) &&& 0x0F
  else ((i <<< 3) - i) &&& 0x0F

def md5Shift (i : UInt64) : UInt64 :=
  let k := i &&& 3
  if i < 16 then
    if k == 0 then 7 else if k == 1 then 12 else if k == 2 then 17 else 22
  else if i < 32 then
    if k == 0 then 5 else if k == 1 then 9 else if k == 2 then 14 else 20
  else if i < 48 then
    if k == 0 then 4 else if k == 1 then 11 else if k == 2 then 16 else 23
  else
    if k == 0 then 6 else if k == 1 then 10 else if k == 2 then 15 else 21

def md5Const (i : UInt64) : UInt64 :=
  if i < 16 then
    if i < 8 then
      if i == 0 then 0xD76AA478 else if i == 1 then 0xE8C7B756 else if i == 2 then 0x242070DB else if i == 3 then 0xC1BDCEEE
      else if i == 4 then 0xF57C0FAF else if i == 5 then 0x4787C62A else if i == 6 then 0xA8304613 else 0xFD469501
    else
      if i == 8 then 0x698098D8 else if i == 9 then 0x8B44F7AF else if i == 10 then 0xFFFF5BB1 else if i == 11 then 0x895CD7BE
      else if i == 12 then 0x6B901122 else if i == 13 then 0xFD987193 else if i == 14 then 0xA679438E else 0x49B40821
  else if i < 32 then
    if i < 24 then
      if i == 16 then 0xF61E2562 else if i == 17 then 0xC040B340 else if i == 18 then 0x265E5A51 else if i == 19 then 0xE9B6C7AA
      else if i == 20 then 0xD62F105D else if i == 21 then 0x02441453 else if i == 22 then 0xD8A1E681 else 0xE7D3FBC8
    else
      if i == 24 then 0x21E1CDE6 else if i == 25 then 0xC33707D6 else if i == 26 then 0xF4D50D87 else if i == 27 then 0x455A14ED
      else if i == 28 then 0xA9E3E905 else if i == 29 then 0xFCEFA3F8 else if i == 30 then 0x676F02D9 else 0x8D2A4C8A
  else if i < 48 then
    if i < 40 then
      if i == 32 then 0xFFFA3942 else if i == 33 then 0x8771F681 else if i == 34 then 0x6D9D6122 else if i == 35 then 0xFDE5380C
      else if i == 36 then 0xA4BEEA44 else if i == 37 then 0x4BDECFA9 else if i == 38 then 0xF6BB4B60 else 0xBEBFBC70
    else
      if i == 40 then 0x289B7EC6 else if i == 41 then 0xEAA127FA else if i == 42 then 0xD4EF3085 else if i == 43 then 0x04881D05
      else if i == 44 then 0xD9D4D039 else if i == 45 then 0xE6DB99E5 else if i == 46 then 0x1FA27CF8 else 0xC4AC5665
  else
    if i < 56 then
      if i == 48 then 0xF4292244 else if i == 49 then 0x432AFF97 else if i == 50 then 0xAB9423A7 else if i == 51 then 0xFC93A039
      else if i == 52 then 0x655B59C3 else if i == 53 then 0x8F0CCC92 else if i == 54 then 0xFFEFF47D else 0x85845DD1
    else
      if i == 56 then 0x6FA87E4F else if i == 57 then 0xFE2CE6E0 else if i == 58 then 0xA3014314 else if i == 59 then 0x4E0811A1
      else if i == 60 then 0xF7537E82 else if i == 61 then 0xBD3AF235 else if i == 62 then 0x2AD7D2BB else 0xEB86D391

/-- Single RFC 1321 MD5 round step returning updated register `b'`. -/
def md5Step (a b c d x s k rnd : UInt64) : UInt64 :=
  let f : UInt64 :=
    if rnd == 0 then ((b &&& c) ||| (((b ^^^ md5Mask32) &&& d) &&& md5Mask32)) &&& md5Mask32
    else if rnd == 1 then ((d &&& b) ||| (((d ^^^ md5Mask32) &&& c) &&& md5Mask32)) &&& md5Mask32
    else if rnd == 2 then (b ^^^ c ^^^ d) &&& md5Mask32
    else (c ^^^ (b ||| ((d ^^^ md5Mask32) &&& md5Mask32))) &&& md5Mask32
  let t := (a + f + k + x) &&& md5Mask32
  let r := ((t <<< s) ||| (t >>> (32 - s))) &&& md5Mask32
  (b + r) &&& md5Mask32

def isValidSipUserChar (b : UInt64) : Bool :=
  (b >= 0x30 && b <= 0x39) || (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) ||
  b == 0x2B || b == 0x2D || b == 0x2E || b == 0x5F || b == 0x2A || b == 0x23

def isValidSipHostChar (b : UInt64) : Bool :=
  (b >= 0x30 && b <= 0x39) || (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) ||
  b == 0x2D || b == 0x2E

def isValidAuthQuotedChar (b : UInt64) : Bool :=
  b >= 0x20 && b <= 0x7E && b != 0x22

/-- Pack `silo_sip_parse_auth_challenge` return value:
    `(1 <<< 63) | (isProxy <<< 48) | (statusCode <<< 32) | (nonceLen <<< 8) | realmLen`. -/
def packAuthChallengeResult (isProxy statusCode realmLen nonceLen : UInt64) : UInt64 :=
  okBit |||
  ((isProxy &&& 1) <<< 48) |||
  ((statusCode &&& 0xFFFF) <<< 32) |||
  ((nonceLen &&& 0xFF) <<< 8) |||
  (realmLen &&& 0xFF)

/-- Pack `lens64` parameter for `silo_sip_build_digest_auth`, `silo_sip_build_register`,
    and `silo_sip_build_invite_auth`. -/
def packSipAuthLens (numLen userLen domLen passLen realmLen nonceLen isProxy includeAuth : UInt64) : UInt64 :=
  (numLen &&& (0xFF : UInt64)) |||
  ((userLen &&& (0xFF : UInt64)) <<< (8 : UInt64)) |||
  ((domLen &&& (0xFF : UInt64)) <<< (16 : UInt64)) |||
  ((passLen &&& (0xFF : UInt64)) <<< (24 : UInt64)) |||
  ((realmLen &&& (0xFF : UInt64)) <<< (32 : UInt64)) |||
  ((nonceLen &&& (0xFF : UInt64)) <<< (40 : UInt64)) |||
  ((isProxy &&& (1 : UInt64)) <<< (48 : UInt64)) |||
  ((includeAuth &&& (1 : UInt64)) <<< (49 : UInt64))

private def txReadU32LE (off : UInt64) : BaseIO UInt64 := do
  let b0 ← txReadByte off
  let b1 ← txReadByte (off + 1)
  let b2 ← txReadByte (off + 2)
  let b3 ← txReadByte (off + 3)
  return b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def txWriteU32LE (off val : UInt64) : BaseIO Unit := do
  txByte off (val &&& 0xFF)
  txByte (off + 1) ((val >>> 8) &&& 0xFF)
  txByte (off + 2) ((val >>> 16) &&& 0xFF)
  txByte (off + 3) ((val >>> 24) &&& 0xFF)

private partial def zeroTxRangeLoop (pos stop : UInt64) : BaseIO Unit := do
  if pos >= stop then return ()
  txByte pos 0
  zeroTxRangeLoop (pos + 1) stop

private def md5InitState : BaseIO Unit := do
  txWriteU32LE md5StateOff md5IvA
  txWriteU32LE (md5StateOff + 4) md5IvB
  txWriteU32LE (md5StateOff + 8) md5IvC
  txWriteU32LE (md5StateOff + 12) md5IvD

private partial def md5RoundsIo (i a b c d : UInt64) : BaseIO Unit := do
  if i >= 64 then
    let a0 ← txReadU32LE md5StateOff
    let b0 ← txReadU32LE (md5StateOff + 4)
    let c0 ← txReadU32LE (md5StateOff + 8)
    let d0 ← txReadU32LE (md5StateOff + 12)
    txWriteU32LE md5StateOff ((a0 + a) &&& md5Mask32)
    txWriteU32LE (md5StateOff + 4) ((b0 + b) &&& md5Mask32)
    txWriteU32LE (md5StateOff + 8) ((c0 + c) &&& md5Mask32)
    txWriteU32LE (md5StateOff + 12) ((d0 + d) &&& md5Mask32)
    return ()
  let g := md5MsgIdx i
  let x ← txReadU32LE (md5BlockOff + (g <<< 2))
  let nb := md5Step a b c d x (md5Shift i) (md5Const i) (i >>> 4)
  md5RoundsIo (i + 1) d nb b c

private def md5CompressBlock : BaseIO Unit := do
  let a ← txReadU32LE md5StateOff
  let b ← txReadU32LE (md5StateOff + 4)
  let c ← txReadU32LE (md5StateOff + 8)
  let d ← txReadU32LE (md5StateOff + 12)
  md5RoundsIo 0 a b c d

private def md5PushByte (bpos byte : UInt64) : BaseIO UInt64 := do
  txByte (md5BlockOff + bpos) byte
  let nxt := bpos + 1
  if nxt == 64 then
    md5CompressBlock
    return 0
  return nxt

private partial def md5PushRxRange (pos rem bpos : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return bpos
  let ch ← rxByte pos
  let nb ← md5PushByte bpos ch
  md5PushRxRange (pos + 1) (rem - 1) nb

private partial def md5PushTxRange (pos rem bpos : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return bpos
  let ch ← txReadByte pos
  let nb ← md5PushByte bpos ch
  md5PushTxRange (pos + 1) (rem - 1) nb

private partial def md5ZeroBlockRange (pos stop : UInt64) : BaseIO Unit := do
  if pos >= stop then return ()
  txByte (md5BlockOff + pos) 0
  md5ZeroBlockRange (pos + 1) stop

private def txWriteByteHexLo (off b : UInt64) : BaseIO Unit := do
  txByte off (hexCharPure (b >>> 4))
  txByte (off + 1) (hexCharPure b)

private partial def md5EmitHexLoop (idx dstHexOff : UInt64) : BaseIO Unit := do
  if idx >= 16 then return ()
  let b ← txReadByte (md5StateOff + idx)
  txWriteByteHexLo (dstHexOff + (idx <<< 1)) b
  md5EmitHexLoop (idx + 1) dstHexOff

private partial def md5EmitRawLoop (idx dstRawOff : UInt64) : BaseIO Unit := do
  if idx >= 16 then return ()
  let b ← txReadByte (md5StateOff + idx)
  txByte (dstRawOff + idx) b
  md5EmitRawLoop (idx + 1) dstRawOff

private def md5Finish (bpos totalLen dstHexOff writeRaw dstRawOff : UInt64) : BaseIO Unit := do
  let p1 ← md5PushByte bpos 0x80
  let p2 : UInt64 ←
    if p1 > 56 then
      md5ZeroBlockRange p1 64
      md5CompressBlock
      pure 0
    else
      pure p1
  md5ZeroBlockRange p2 56
  let bitLen := totalLen <<< 3
  txWriteU32LE (md5BlockOff + 56) (bitLen &&& md5Mask32)
  txWriteU32LE (md5BlockOff + 60) ((bitLen >>> 32) &&& md5Mask32)
  md5CompressBlock
  if writeRaw != 0 then
    md5EmitRawLoop 0 dstRawOff
  md5EmitHexLoop 0 dstHexOff

private def md5PushDecU16 (bpos totalLen val : UInt64) : BaseIO UInt64 := do
  -- Returns packed (totalLen' <<< 8) | bpos'
  let v := if val > 65535 then (65535 : UInt64) else val
  let p4 := countSubLoop v 10000 0; let d4 := p4 >>> 32; let r4 := p4 &&& 0xFFFFFFFF
  let p3 := countSubLoop r4 1000 0; let d3 := p3 >>> 32; let r3 := p3 &&& 0xFFFFFFFF
  let p2 := countSubLoop r3 100 0;  let d2 := p2 >>> 32; let r2 := p2 &&& 0xFFFFFFFF
  let p1 := countSubLoop r2 10 0;   let d1 := p1 >>> 32; let d0 := p1 &&& 0xFFFFFFFF
  let mut bp := bpos
  let mut tl := totalLen
  let mut started := false
  if d4 != 0 then bp ← md5PushByte bp (0x30 + d4); tl := tl + 1; started := true
  if started || d3 != 0 then bp ← md5PushByte bp (0x30 + d3); tl := tl + 1; started := true
  if started || d2 != 0 then bp ← md5PushByte bp (0x30 + d2); tl := tl + 1; started := true
  if started || d1 != 0 then bp ← md5PushByte bp (0x30 + d1); tl := tl + 1
  bp ← md5PushByte bp (0x30 + d0); tl := tl + 1
  return (tl <<< 8) ||| (bp &&& 0xFF)

private def md5PushIpDotted (bpos totalLen ip : UInt64) : BaseIO UInt64 := do
  let mut bp := bpos
  let mut tl := totalLen
  let r0 ← md5PushDecU16 bp tl ((ip >>> 24) &&& 0xFF); bp := r0 &&& 0xFF; tl := r0 >>> 8
  bp ← md5PushByte bp 0x2E; tl := tl + 1
  let r1 ← md5PushDecU16 bp tl ((ip >>> 16) &&& 0xFF); bp := r1 &&& 0xFF; tl := r1 >>> 8
  bp ← md5PushByte bp 0x2E; tl := tl + 1
  let r2 ← md5PushDecU16 bp tl ((ip >>> 8) &&& 0xFF); bp := r2 &&& 0xFF; tl := r2 >>> 8
  bp ← md5PushByte bp 0x2E; tl := tl + 1
  md5PushDecU16 bp tl (ip &&& 0xFF)

private def md5PushMethod (methodKind bpos : UInt64) : BaseIO UInt64 := do
  -- Returns packed (len <<< 8) | bpos'
  let mut bp := bpos
  if methodKind == 0 then -- "INVITE"
    bp ← md5PushByte bp 0x49; bp ← md5PushByte bp 0x4E; bp ← md5PushByte bp 0x56
    bp ← md5PushByte bp 0x49; bp ← md5PushByte bp 0x54; bp ← md5PushByte bp 0x45
    return ((6 : UInt64) <<< 8) ||| bp
  else if methodKind == 1 then -- "REGISTER"
    bp ← md5PushByte bp 0x52; bp ← md5PushByte bp 0x45; bp ← md5PushByte bp 0x47; bp ← md5PushByte bp 0x49
    bp ← md5PushByte bp 0x53; bp ← md5PushByte bp 0x54; bp ← md5PushByte bp 0x45; bp ← md5PushByte bp 0x52
    return ((8 : UInt64) <<< 8) ||| bp
  else if methodKind == 2 then -- "ACK"
    bp ← md5PushByte bp 0x41; bp ← md5PushByte bp 0x43; bp ← md5PushByte bp 0x4B
    return ((3 : UInt64) <<< 8) ||| bp
  else -- "BYE"
    bp ← md5PushByte bp 0x42; bp ← md5PushByte bp 0x59; bp ← md5PushByte bp 0x45
    return ((3 : UInt64) <<< 8) ||| bp

private partial def md5PushSanitizedUser (srcOff rem bpos : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return bpos
  let b ← rxByte srcOff
  let c : UInt64 := if isValidSipUserChar b then b else 0x30
  let nb ← md5PushByte bpos c
  md5PushSanitizedUser (srcOff + 1) (rem - 1) nb

private partial def md5PushSanitizedHost (srcOff rem bpos : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return bpos
  let b ← rxByte srcOff
  let c : UInt64 := if isValidSipHostChar b then b else 0x2D
  let nb ← md5PushByte bpos c
  md5PushSanitizedHost (srcOff + 1) (rem - 1) nb

private partial def txCopySanitizedUserLoop (dst src rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return dst
  let b ← rxByte src
  let c : UInt64 := if isValidSipUserChar b then b else 0x30
  txByte dst c
  txCopySanitizedUserLoop (dst + 1) (src + 1) (rem - 1)

private partial def txCopySanitizedHostLoop (dst src rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return dst
  let b ← rxByte src
  let c : UInt64 := if isValidSipHostChar b then b else 0x2D
  txByte dst c
  txCopySanitizedHostLoop (dst + 1) (src + 1) (rem - 1)

private partial def txCopySanitizedQuotedLoop (dst src rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return dst
  let b ← rxByte src
  let c : UInt64 := if isValidAuthQuotedChar b then b else 0x20
  txByte dst c
  txCopySanitizedQuotedLoop (dst + 1) (src + 1) (rem - 1)

private partial def txCopyTxRangeLoop (dst src rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return dst
  let b ← txReadByte src
  txByte dst b
  txCopyTxRangeLoop (dst + 1) (src + 1) (rem - 1)

private def clampLen (v maxV : UInt64) : UInt64 :=
  if v > maxV then maxV else v

private partial def findUserPipeLoop (off len idx : UInt64) : BaseIO UInt64 := do
  if idx >= len then return len
  if (← rxByte (off + idx)) == 0x7C then return idx
  findUserPipeLoop off len (idx + 1)

private def txWriteUserOrS (off userLen : UInt64) : BaseIO UInt64 := do
  let ul := clampLen userLen sipRxUserMax
  let authLen ← findUserPipeLoop sipRxUserOff ul 0
  if authLen == 0 then
    txByte off 0x73 -- 's'
    return off + 1
  txCopySanitizedUserLoop off sipRxUserOff authLen

private def txWriteFromUserOrS (off userLen : UInt64) : BaseIO UInt64 := do
  let ul := clampLen userLen sipRxUserMax
  let pipeIdx ← findUserPipeLoop sipRxUserOff ul 0
  if pipeIdx + 1 < ul then
    txCopySanitizedUserLoop off (sipRxUserOff + pipeIdx + 1) (ul - pipeIdx - 1)
  else
    txWriteUserOrS off ul

private def txWriteNumOr100 (off numLen : UInt64) : BaseIO UInt64 := do
  let nl := clampLen numLen sipRxNumMax
  if nl == 0 then
    txByte off 0x31; txByte (off + 1) 0x30; txByte (off + 2) 0x30 -- "100"
    return off + 3
  txCopySanitizedUserLoop off sipRxNumOff nl

private def txWriteDomOrIp (off domLen dstIp : UInt64) : BaseIO UInt64 := do
  let dl := clampLen domLen sipRxDomMax
  if dl == 0 then
    txWriteIpDotted off dstIp
  else
    txCopySanitizedHostLoop off sipRxDomOff dl

/-- Compute RFC 2617 Digest `HA1` -> `tx[1424..1455]`, `HA2` -> `tx[1456..1487]`,
    and `response` -> `tx[1488..1519]`. Supports both RFC 2069 (`qop` absent) and
    RFC 2617 `qop=auth` (bit 50 of `lens64`, `nc=00000001`, `cnonce="silo0001"`). -/
private def computeSipDigestToScratch (methodKind dstIp dstPort lens64 : UInt64) : BaseIO Unit := do
  let nLen := clampLen (lens64 &&& 0xFF) sipRxNumMax
  let uLenRaw := clampLen ((lens64 >>> 8) &&& 0xFF) sipRxUserMax
  let uLen ← findUserPipeLoop sipRxUserOff uLenRaw 0
  let dLen := clampLen ((lens64 >>> 16) &&& 0xFF) sipRxDomMax
  let pLen := clampLen ((lens64 >>> 24) &&& 0xFF) sipRxPassMax
  let rLen := clampLen ((lens64 >>> 32) &&& 0xFF) sipRxRealmMax
  let ncLen := clampLen ((lens64 >>> 40) &&& 0xFF) sipRxNonceMax
  let useQopAuth := ((lens64 >>> 50) &&& 1) != 0
  let dport := normalizeSipPort dstPort
  -- 1. HA1 = MD5(user ":" realm ":" pass)
  md5InitState
  let mut bp : UInt64 := 0
  let mut tl : UInt64 := 0
  bp ← md5PushRxRange sipRxUserOff uLen bp; tl := tl + uLen
  bp ← md5PushByte bp 0x3A; tl := tl + 1
  bp ← md5PushRxRange sipRxRealmOff rLen bp; tl := tl + rLen
  bp ← md5PushByte bp 0x3A; tl := tl + 1
  bp ← md5PushRxRange sipRxPassOff pLen bp; tl := tl + pLen
  md5Finish bp tl sipTxHa1HexOff 0 0
  -- 2. HA2 = MD5(method ":" "sip:" [num "@"] (domain|ip) [":" port])
  md5InitState
  bp := 0; tl := 0
  let mr ← md5PushMethod methodKind bp; bp := mr &&& 0xFF; tl := tl + (mr >>> 8)
  bp ← md5PushByte bp 0x3A; tl := tl + 1
  bp ← md5PushByte bp 0x73; bp ← md5PushByte bp 0x69; bp ← md5PushByte bp 0x70; bp ← md5PushByte bp 0x3A -- "sip:"
  tl := tl + 4
  if methodKind != 1 then
    if nLen == 0 then
      bp ← md5PushByte bp 0x31; bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x30 -- "100"
      tl := tl + 3
    else
      bp ← md5PushSanitizedUser sipRxNumOff nLen bp
      tl := tl + nLen
    bp ← md5PushByte bp 0x40; tl := tl + 1 -- '@'
  if dLen == 0 then
    let ir ← md5PushIpDotted bp tl dstIp; bp := ir &&& 0xFF; tl := ir >>> 8
  else
    bp ← md5PushSanitizedHost sipRxDomOff dLen bp; tl := tl + dLen
  if dport != sipPortDefault then
    bp ← md5PushByte bp 0x3A; tl := tl + 1
    let pr ← md5PushDecU16 bp tl dport; bp := pr &&& 0xFF; tl := pr >>> 8
  md5Finish bp tl sipTxHa2HexOff 0 0
  -- 3. response = MD5(HA1 ":" nonce [":00000001:silo0001:auth"] ":" HA2)
  md5InitState
  bp := 0; tl := 0
  bp ← md5PushTxRange sipTxHa1HexOff 32 bp; tl := tl + 32
  bp ← md5PushByte bp 0x3A; tl := tl + 1
  bp ← md5PushRxRange sipRxNonceOff ncLen bp; tl := tl + ncLen
  if useQopAuth then
    -- ":00000001:silo0001:auth" (23 B)
    bp ← md5PushByte bp 0x3A
    bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x30
    bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x31
    bp ← md5PushByte bp 0x3A
    bp ← md5PushByte bp 0x73; bp ← md5PushByte bp 0x69; bp ← md5PushByte bp 0x6C; bp ← md5PushByte bp 0x6F
    bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x30; bp ← md5PushByte bp 0x31
    bp ← md5PushByte bp 0x3A
    bp ← md5PushByte bp 0x61; bp ← md5PushByte bp 0x75; bp ← md5PushByte bp 0x74; bp ← md5PushByte bp 0x68
    tl := tl + 23
  bp ← md5PushByte bp 0x3A; tl := tl + 1
  bp ← md5PushTxRange sipTxHa2HexOff 32 bp; tl := tl + 32
  md5Finish bp tl sipTxRespHexOff 0 0

private def txWriteAuthHeader (off methodKind dstIp dstPort lens64 : UInt64) : BaseIO UInt64 := do
  let nLen := clampLen (lens64 &&& 0xFF) sipRxNumMax
  let uLenRaw := clampLen ((lens64 >>> 8) &&& 0xFF) sipRxUserMax
  let uLen ← findUserPipeLoop sipRxUserOff uLenRaw 0
  let dLen := clampLen ((lens64 >>> 16) &&& 0xFF) sipRxDomMax
  let rLen := clampLen ((lens64 >>> 32) &&& 0xFF) sipRxRealmMax
  let ncLen := clampLen ((lens64 >>> 40) &&& 0xFF) sipRxNonceMax
  let isProxy := ((lens64 >>> 48) &&& 1) != 0
  let useQopAuth := ((lens64 >>> 50) &&& 1) != 0
  let mut p := off
  if isProxy then
    -- "Proxy-Authorization: Digest "
    txByte p 0x50; txByte (p+1) 0x72; txByte (p+2) 0x6F; txByte (p+3) 0x78; txByte (p+4) 0x79; txByte (p+5) 0x2D
    p := p + 6
  -- "Authorization: Digest username=\""
  txByte p 0x41; txByte (p+1) 0x75; txByte (p+2) 0x74; txByte (p+3) 0x68; txByte (p+4) 0x6F
  txByte (p+5) 0x72; txByte (p+6) 0x69; txByte (p+7) 0x7A; txByte (p+8) 0x61; txByte (p+9) 0x74
  txByte (p+10) 0x69; txByte (p+11) 0x6F; txByte (p+12) 0x6E; txByte (p+13) 0x3A; txByte (p+14) 0x20
  txByte (p+15) 0x44; txByte (p+16) 0x69; txByte (p+17) 0x67; txByte (p+18) 0x65; txByte (p+19) 0x73
  txByte (p+20) 0x74; txByte (p+21) 0x20
  txByte (p+22) 0x75; txByte (p+23) 0x73; txByte (p+24) 0x65; txByte (p+25) 0x72; txByte (p+26) 0x6E
  txByte (p+27) 0x61; txByte (p+28) 0x6D; txByte (p+29) 0x65; txByte (p+30) 0x3D; txByte (p+31) 0x22
  p ← txCopySanitizedQuotedLoop (p + 32) sipRxUserOff uLen
  -- "\", realm=\""
  txByte p 0x22; txByte (p+1) 0x2C; txByte (p+2) 0x20
  txByte (p+3) 0x72; txByte (p+4) 0x65; txByte (p+5) 0x61; txByte (p+6) 0x6C; txByte (p+7) 0x6D
  txByte (p+8) 0x3D; txByte (p+9) 0x22
  p ← txCopySanitizedQuotedLoop (p + 10) sipRxRealmOff rLen
  -- "\", nonce=\""
  txByte p 0x22; txByte (p+1) 0x2C; txByte (p+2) 0x20
  txByte (p+3) 0x6E; txByte (p+4) 0x6F; txByte (p+5) 0x6E; txByte (p+6) 0x63; txByte (p+7) 0x65
  txByte (p+8) 0x3D; txByte (p+9) 0x22
  p ← txCopySanitizedQuotedLoop (p + 10) sipRxNonceOff ncLen
  -- "\", uri=\"sip:"
  txByte p 0x22; txByte (p+1) 0x2C; txByte (p+2) 0x20
  txByte (p+3) 0x75; txByte (p+4) 0x72; txByte (p+5) 0x69; txByte (p+6) 0x3D; txByte (p+7) 0x22
  p ← txWriteSipColon (p + 8)
  if methodKind != 1 then
    p ← txWriteNumOr100 p nLen
    txByte p 0x40; p := p + 1
  p ← txWriteDomOrIp p dLen dstIp
  p ← txWriteDstPortIfCustom p dstPort
  -- "\", response=\""
  txByte p 0x22; txByte (p+1) 0x2C; txByte (p+2) 0x20
  txByte (p+3) 0x72; txByte (p+4) 0x65; txByte (p+5) 0x73; txByte (p+6) 0x70
  txByte (p+7) 0x6F; txByte (p+8) 0x6E; txByte (p+9) 0x73; txByte (p+10) 0x65
  txByte (p+11) 0x3D; txByte (p+12) 0x22
  p ← txCopyTxRangeLoop (p + 13) sipTxRespHexOff 32
  -- "\", algorithm=MD5"
  txByte p 0x22; txByte (p+1) 0x2C; txByte (p+2) 0x20
  txByte (p+3) 0x61; txByte (p+4) 0x6C; txByte (p+5) 0x67; txByte (p+6) 0x6F
  txByte (p+7) 0x72; txByte (p+8) 0x69; txByte (p+9) 0x74; txByte (p+10) 0x68
  txByte (p+11) 0x6D; txByte (p+12) 0x3D; txByte (p+13) 0x4D; txByte (p+14) 0x44; txByte (p+15) 0x35
  p := p + 16
  if useQopAuth then
    -- ", qop=auth, nc=00000001, cnonce=\"silo0001\"" (42 B)
    txByte p 0x2C; txByte (p+1) 0x20; txByte (p+2) 0x71; txByte (p+3) 0x6F; txByte (p+4) 0x70; txByte (p+5) 0x3D
    txByte (p+6) 0x61; txByte (p+7) 0x75; txByte (p+8) 0x74; txByte (p+9) 0x68
    txByte (p+10) 0x2C; txByte (p+11) 0x20; txByte (p+12) 0x6E; txByte (p+13) 0x63; txByte (p+14) 0x3D
    txByte (p+15) 0x30; txByte (p+16) 0x30; txByte (p+17) 0x30; txByte (p+18) 0x30
    txByte (p+19) 0x30; txByte (p+20) 0x30; txByte (p+21) 0x30; txByte (p+22) 0x31
    txByte (p+23) 0x2C; txByte (p+24) 0x20; txByte (p+25) 0x63; txByte (p+26) 0x6E; txByte (p+27) 0x6F
    txByte (p+28) 0x6E; txByte (p+29) 0x63; txByte (p+30) 0x65; txByte (p+31) 0x3D; txByte (p+32) 0x22
    txByte (p+33) 0x73; txByte (p+34) 0x69; txByte (p+35) 0x6C; txByte (p+36) 0x6F
    txByte (p+37) 0x30; txByte (p+38) 0x30; txByte (p+39) 0x30; txByte (p+40) 0x31; txByte (p+41) 0x22
    p := p + 42
  txWriteCrlf p

private def txWriteViaLine (off srcIp branchId : UInt64) : BaseIO UInt64 := do
  let mut p := off
  txByte p 0x56; txByte (p+1) 0x69; txByte (p+2) 0x61; txByte (p+3) 0x3A; txByte (p+4) 0x20 -- "Via: "
  txByte (p+5) 0x53; txByte (p+6) 0x49; txByte (p+7) 0x50; txByte (p+8) 0x2F; txByte (p+9) 0x32
  txByte (p+10) 0x2E; txByte (p+11) 0x30; txByte (p+12) 0x2F; txByte (p+13) 0x55; txByte (p+14) 0x44
  txByte (p+15) 0x50; txByte (p+16) 0x20 -- "SIP/2.0/UDP "
  p ← txWriteIpDotted (p + 17) srcIp
  p ← txWritePort5060 p
  -- ";rport;branch=z9hG4bK"
  txByte p 0x3B; txByte (p+1) 0x72; txByte (p+2) 0x70; txByte (p+3) 0x6F; txByte (p+4) 0x72; txByte (p+5) 0x74
  p := p + 6
  txByte p 0x3B; txByte (p+1) 0x62; txByte (p+2) 0x72; txByte (p+3) 0x61; txByte (p+4) 0x6E
  txByte (p+5) 0x63; txByte (p+6) 0x68; txByte (p+7) 0x3D; txByte (p+8) 0x7A; txByte (p+9) 0x39
  txByte (p+10) 0x68; txByte (p+11) 0x47; txByte (p+12) 0x34; txByte (p+13) 0x62; txByte (p+14) 0x4B
  p ← txWriteHex16 (p + 15) branchId
  txWriteCrlf p

private def txWriteMaxForwards (off : UInt64) : BaseIO UInt64 := do
  txByte off 0x4D; txByte (off+1) 0x61; txByte (off+2) 0x78; txByte (off+3) 0x2D
  txByte (off+4) 0x46; txByte (off+5) 0x6F; txByte (off+6) 0x72; txByte (off+7) 0x77
  txByte (off+8) 0x61; txByte (off+9) 0x72; txByte (off+10) 0x64; txByte (off+11) 0x73
  txByte (off+12) 0x3A; txByte (off+13) 0x20; txByte (off+14) 0x37; txByte (off+15) 0x30
  txWriteCrlf (off + 16)

private def txWriteCallIdLine (off srcIp callId : UInt64) : BaseIO UInt64 := do
  txByte off 0x43; txByte (off+1) 0x61; txByte (off+2) 0x6C; txByte (off+3) 0x6C; txByte (off+4) 0x2D
  txByte (off+5) 0x49; txByte (off+6) 0x44; txByte (off+7) 0x3A; txByte (off+8) 0x20
  let p ← txWriteHex32 (off + 9) callId
  txByte p 0x40
  let p2 ← txWriteIpDotted (p + 1) srcIp
  txWriteCrlf p2

private def txWriteContactUserLine (off srcIp userLen : UInt64) : BaseIO UInt64 := do
  txByte off 0x43; txByte (off+1) 0x6F; txByte (off+2) 0x6E; txByte (off+3) 0x74
  txByte (off+4) 0x61; txByte (off+5) 0x63; txByte (off+6) 0x74; txByte (off+7) 0x3A
  txByte (off+8) 0x20; txByte (off+9) 0x3C
  let mut p ← txWriteSipColon (off + 10)
  p ← txWriteUserOrS p userLen
  txByte p 0x40
  p ← txWriteIpDotted (p + 1) srcIp
  p ← txWritePort5060 p
  txByte p 0x3E
  txWriteCrlf (p + 1)

/-- Exported Pure-Lean RFC 1321 MD5 hash over `rx_buf[0..inLen-1]` (`inLen <= 1024`).
    Writes 16-byte raw digest to `tx_buf[0..15]` and 32-byte lowercase hex to `tx_buf[16..47]`,
    wipes scratch `tx_buf[1520..1599]`, and returns `32` (or `0` if `inLen > 1024`). -/
def sipMd5Export (inLen32 : UInt32) : BaseIO UInt32 := do
  let n := inLen32.toUInt64
  if n > 1024 then return 0
  md5InitState
  let bp ← md5PushRxRange 0 n 0
  md5Finish bp n 16 1 0
  zeroTxRangeLoop md5StateOff sipScratchEnd
  return 32

/-- Exported Pure-Lean RFC 2617 Digest calculator (`HA1 = MD5(user:realm:pass)`,
    `HA2 = MD5(method:uri)`, `response = MD5(HA1:nonce:HA2)`).
    Reads `num/user/domain/pass/realm/nonce` from `rx_buf[0..303]` per `lens64`.
    Writes 32-byte lowercase ASCII hex `response` to `tx_buf[0..31]`, wipes scratch
    `tx_buf[1424..1599]`, and returns `32` (or `0` on invalid args). -/
def buildDigestAuthExport (methodKind32 dstIp32 dstPort32 : UInt32) (lens64 : UInt64) : BaseIO UInt32 := do
  let mk := methodKind32.toUInt64
  if mk > 3 then return 0
  let rLen := clampLen ((lens64 >>> 32) &&& 0xFF) sipRxRealmMax
  let ncLen := clampLen ((lens64 >>> 40) &&& 0xFF) sipRxNonceMax
  if rLen == 0 || ncLen == 0 then return 0
  computeSipDigestToScratch mk dstIp32.toUInt64 dstPort32.toUInt64 lens64
  let _ ← txCopyTxRangeLoop 0 sipTxRespHexOff 32
  zeroTxRangeLoop sipTxHa1HexOff sipScratchEnd
  return 32

-- Case-insensitive header & quoted parameter scanners for `401` / `407` auth challenges.
private partial def matchAsciiLowerRx (pos : UInt64) (p0 p1 p2 p3 p4 p5 p6 p7 : UInt64) : BaseIO Bool := do
  let b0 ← rxByte pos; let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2); let b3 ← rxByte (pos+3)
  let b4 ← rxByte (pos+4); let b5 ← rxByte (pos+5); let b6 ← rxByte (pos+6); let b7 ← rxByte (pos+7)
  return asciiLower b0 == p0 && asciiLower b1 == p1 && asciiLower b2 == p2 && asciiLower b3 == p3 &&
         asciiLower b4 == p4 && asciiLower b5 == p5 && asciiLower b6 == p6 && asciiLower b7 == p7

private partial def matchWwwAuthHdr (pos limit : UInt64) : BaseIO Bool := do
  if pos + 17 > limit then return false
  let m0 ← matchAsciiLowerRx pos 0x77 0x77 0x77 0x2D 0x61 0x75 0x74 0x68 -- "www-auth"
  if !m0 then return false
  let m1 ← matchAsciiLowerRx (pos + 8) 0x65 0x6E 0x74 0x69 0x63 0x61 0x74 0x65 -- "enticate"
  if !m1 then return false
  let colon ← rxByte (pos + 16)
  return colon == 0x3A

private partial def matchProxyAuthHdr (pos limit : UInt64) : BaseIO Bool := do
  if pos + 19 > limit then return false
  let m0 ← matchAsciiLowerRx pos 0x70 0x72 0x6F 0x78 0x79 0x2D 0x61 0x75 -- "proxy-au"
  if !m0 then return false
  let m1 ← matchAsciiLowerRx (pos + 8) 0x74 0x68 0x65 0x6E 0x74 0x69 0x63 0x61 -- "thentica"
  if !m1 then return false
  let b16 ← rxByte (pos + 16); let b17 ← rxByte (pos + 17); let b18 ← rxByte (pos + 18)
  return asciiLower b16 == 0x74 && asciiLower b17 == 0x65 && b18 == 0x3A

private partial def findLineEnd (pos limit : UInt64) : BaseIO UInt64 := do
  if pos >= limit then return limit
  let b ← rxByte pos
  if b == 0x0D || b == 0x0A then return pos
  findLineEnd (pos + 1) limit

private partial def copyQuotedParamVal (src limit dst maxLen written : UInt64) : BaseIO UInt64 := do
  if src >= limit || written >= maxLen then return written
  let b ← rxByte src
  if b == 0x22 then return written
  if !isValidAuthQuotedChar b then return 0
  txByte (dst + written) b
  copyQuotedParamVal (src + 1) limit dst maxLen (written + 1)

private partial def findRealmOrNonceParam (pos limit isNonce dst maxLen : UInt64) : BaseIO UInt64 := do
  if pos + 7 > limit then return 0
  let prevOk : Bool ←
    if pos == 0 then pure true
    else do
      let pb ← rxByte (pos - 1)
      pure (pb == 0x20 || pb == 0x09 || pb == 0x2C || pb == 0x3A)
  if prevOk then
    let b0 ← rxByte pos; let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2)
    let b3 ← rxByte (pos+3); let b4 ← rxByte (pos+4); let b5 ← rxByte (pos+5); let b6 ← rxByte (pos+6)
    let hit :=
      if isNonce == 0 then
        asciiLower b0 == 0x72 && asciiLower b1 == 0x65 && asciiLower b2 == 0x61 &&
        asciiLower b3 == 0x6C && asciiLower b4 == 0x6D && b5 == 0x3D && b6 == 0x22
      else
        asciiLower b0 == 0x6E && asciiLower b1 == 0x6F && asciiLower b2 == 0x6E &&
        asciiLower b3 == 0x63 && asciiLower b4 == 0x65 && b5 == 0x3D && b6 == 0x22
    if hit then
      return ← copyQuotedParamVal (pos + 7) limit dst maxLen 0
  findRealmOrNonceParam (pos + 1) limit isNonce dst maxLen

private partial def findQopAuthParam (pos limit : UInt64) : BaseIO Bool := do
  if pos + 8 > limit then return false
  let prevOk : Bool ←
    if pos == 0 then pure true
    else do
      let pb ← rxByte (pos - 1)
      pure (pb == 0x20 || pb == 0x09 || pb == 0x2C || pb == 0x3A)
  if prevOk then
    let b0 ← rxByte pos; let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2); let b3 ← rxByte (pos+3)
    if asciiLower b0 == 0x71 && asciiLower b1 == 0x6F && asciiLower b2 == 0x70 && b3 == 0x3D then -- "qop="
      let v0 ← rxByte (pos + 4)
      let aPos := if v0 == 0x22 then pos + 5 else pos + 4
      if aPos + 4 <= limit then
        let c0 ← rxByte aPos; let c1 ← rxByte (aPos+1); let c2 ← rxByte (aPos+2); let c3 ← rxByte (aPos+3)
        if asciiLower c0 == 0x61 && asciiLower c1 == 0x75 && asciiLower c2 == 0x74 && asciiLower c3 == 0x68 then
          return true
  findQopAuthParam (pos + 1) limit

private partial def findAuthHdrValueStart (pos limit wantProxy : UInt64) : BaseIO UInt64 := do
  if pos >= limit then return 0
  if wantProxy != 0 then
    let mp ← matchProxyAuthHdr pos limit
    if mp then return pos + 19
  else
    let mw ← matchWwwAuthHdr pos limit
    if mw then return pos + 17
  let eol ← findLineEnd pos limit
  let nxt : UInt64 ←
    if eol < limit then
      let b ← rxByte eol
      if b == 0x0D && eol + 1 < limit then
        let b2 ← rxByte (eol + 1)
        pure (if b2 == 0x0A then eol + 2 else eol + 1)
      else pure (eol + 1)
    else pure limit
  if nxt == eol then return 0
  findAuthHdrValueStart nxt limit wantProxy

/-- Parse `401 Unauthorized` / `407 Proxy Authentication Required` Digest challenge from an incoming
    802.3 + IPv4 + UDP SIP response in `rx_buf[0..ethLen-1]`.
    Writes `realm` to `tx_buf[0..realmLen-1]` and `nonce` to `tx_buf[64..64+nonceLen-1]`.
    Returns `(1 <<< 63) | (isProxy <<< 48) | (statusCode <<< 32) | (nonceLen <<< 8) | realmLen`,
    or `0` if not a valid `401`/`407` with both `realm="..."` and `nonce="..."`. -/
def parseAuthChallenge (ethLen32 : UInt32) : BaseIO UInt64 := do
  let rlen := ethLen32.toUInt64
  if rlen < ethIpUdpLen + 24 || rlen > ethMaxFrameLen then return 0
  let etype ← rxReadU16BE 12
  if etype != ethTypeIpv4 then return 0
  let verIhl ← rxByte 14
  if (verIhl >>> 4) != 4 then return 0
  let ihl := verIhl &&& 0xF
  if ihl < 5 then return 0
  let ipHdrLen := ihl <<< 2
  let ipTotalLen ← rxReadU16BE 16
  if ipTotalLen < ipHdrLen + udpHdrLen + 24 || ethHdrLen + ipTotalLen > rlen then return 0
  let proto ← rxByte 23
  if proto != ipv4ProtoUdp then return 0
  let ipAcc ← csumRxRangeLoop ethHdrLen (ethHdrLen + ipHdrLen) 0
  if foldCsum16 ipAcc != 0 then return 0
  let udpOff := ethHdrLen + ipHdrLen
  let sport ← rxReadU16BE udpOff
  let dport ← rxReadU16BE (udpOff + 2)
  let expPort ← sipExpectPortRef.get
  if sport != sipPortDefault && dport != sipPortDefault && sport != expPort && dport != expPort then return 0
  let udpLen ← rxReadU16BE (udpOff + 4)
  if udpLen < udpHdrLen + 24 || udpOff + udpLen > ethHdrLen + ipTotalLen then return 0
  let udpCsum ← rxReadU16BE (udpOff + 6)
  if udpCsum != 0 then
    let srcIp ← rxReadU32BE 26
    let dstIp ← rxReadU32BE 30
    let pseudo := csumAddIp32 (csumAddIp32 0 srcIp) dstIp + ipv4ProtoUdp + udpLen
    let uAcc ← csumRxRangeLoop udpOff (udpOff + udpLen) pseudo
    if foldCsum16 uAcc != 0 then return 0
  let sipOff := udpOff + udpHdrLen
  let sipEnd := udpOff + udpLen
  let b0 ← rxByte sipOff; let b1 ← rxByte (sipOff+1); let b2 ← rxByte (sipOff+2); let b3 ← rxByte (sipOff+3)
  let b4 ← rxByte (sipOff+4); let b5 ← rxByte (sipOff+5); let b6 ← rxByte (sipOff+6); let b7 ← rxByte (sipOff+7)
  if b0 != 0x53 || b1 != 0x49 || b2 != 0x50 || b3 != 0x2F ||
     b4 != 0x32 || b5 != 0x2E || b6 != 0x30 || b7 != 0x20 then
    return 0
  let d0 ← rxByte (sipOff + 8); let d1 ← rxByte (sipOff + 9); let d2 ← rxByte (sipOff + 10)
  let status := parseDec3Pure d0 d1 d2
  if status != 401 && status != 407 then return 0
  let wantProxy : UInt64 := if status == 407 then 1 else 0
  let mut valStart ← findAuthHdrValueStart (sipOff + 12) sipEnd wantProxy
  let mut isProxy := wantProxy
  if valStart == 0 then
    let altProxy : UInt64 := if wantProxy == 1 then 0 else 1
    valStart ← findAuthHdrValueStart (sipOff + 12) sipEnd altProxy
    isProxy := altProxy
  if valStart == 0 then return 0
  let lineEnd ← findLineEnd valStart sipEnd
  let realmLen ← findRealmOrNonceParam valStart lineEnd 0 0 sipRxRealmMax
  if realmLen == 0 then return 0
  let nonceLen ← findRealmOrNonceParam valStart lineEnd 1 64 sipRxNonceMax
  if nonceLen == 0 then return 0
  let hasQop ← findQopAuthParam valStart lineEnd
  let qBit : UInt64 := if hasQop then ((1 : UInt64) <<< 49) else 0
  return (packAuthChallengeResult isProxy status realmLen nonceLen) ||| qBit

/-- Build a complete 802.3 + IPv4 + UDP (`5060 -> dstPort`) `SIP REGISTER` frame in `tx_buf`
    with optional RFC 2617 MD5 Digest `Authorization:` / `Proxy-Authorization:` header.
    Reads `user/domain/pass/realm/nonce` from `rx_buf[32..303]` per `lens64`.
    Returns total Ethernet frame length (or `0` on invalid args / overflow). -/
def buildSipRegister
    (srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32 callId32 cseq32 expires32 : UInt32)
    (lens64 : UInt64) : BaseIO UInt64 := do
  let sip := srcIp32.toUInt64; let dip := dstIp32.toUInt64
  let dport := normalizeSipPort dstPort32.toUInt64
  let cid := callId32.toUInt64; let csq := cseq32.toUInt64
  let exp := expires32.toUInt64
  let uLen := clampLen ((lens64 >>> 8) &&& 0xFF) sipRxUserMax
  let dLen := clampLen ((lens64 >>> 16) &&& 0xFF) sipRxDomMax
  let rLen := clampLen ((lens64 >>> 32) &&& 0xFF) sipRxRealmMax
  let ncLen := clampLen ((lens64 >>> 40) &&& 0xFF) sipRxNonceMax
  let doAuth := (((lens64 >>> 49) &&& 1) != 0) && rLen > 0 && ncLen > 0
  if doAuth then
    computeSipDigestToScratch 1 dip dport lens64
  let branchId := (cid ^^^ ((csq &&& 0x0FFF) <<< 4) ^^^ 0x5245) &&& 0xFFFF
  let mut p : UInt64 := ethIpUdpLen
  -- "REGISTER sip:<dom>[:<port>] SIP/2.0\r\n"
  txByte p 0x52; txByte (p+1) 0x45; txByte (p+2) 0x47; txByte (p+3) 0x49
  txByte (p+4) 0x53; txByte (p+5) 0x54; txByte (p+6) 0x45; txByte (p+7) 0x52; txByte (p+8) 0x20
  p ← txWriteSipColon (p + 9)
  p ← txWriteDomOrIp p dLen dip
  p ← txWriteDstPortIfCustom p dport
  p ← txWriteSip20Crlf p
  p ← txWriteViaLine p sip branchId
  -- From: <sip:<fromUser>@<dom>[:<port>]>;tag=<cidLo16>\r\n
  txByte p 0x46; txByte (p+1) 0x72; txByte (p+2) 0x6F; txByte (p+3) 0x6D
  txByte (p+4) 0x3A; txByte (p+5) 0x20; txByte (p+6) 0x3C
  p ← txWriteSipColon (p + 7)
  p ← txWriteFromUserOrS p uLen
  txByte p 0x40
  p ← txWriteDomOrIp (p + 1) dLen dip
  p ← txWriteDstPortIfCustom p dport
  txByte p 0x3E; txByte (p+1) 0x3B; txByte (p+2) 0x74; txByte (p+3) 0x61; txByte (p+4) 0x67; txByte (p+5) 0x3D
  p ← txWriteHex16 (p + 6) (cid &&& 0xFFFF)
  p ← txWriteCrlf p
  -- To: <sip:<user>@<dom>[:<port>]>\r\n
  txByte p 0x54; txByte (p+1) 0x6F; txByte (p+2) 0x3A; txByte (p+3) 0x20; txByte (p+4) 0x3C
  p ← txWriteSipColon (p + 5)
  p ← txWriteUserOrS p uLen
  txByte p 0x40
  p ← txWriteDomOrIp (p + 1) dLen dip
  p ← txWriteDstPortIfCustom p dport
  txByte p 0x3E; p ← txWriteCrlf (p + 1)
  p ← txWriteCallIdLine p sip cid
  -- CSeq: <cseq> REGISTER\r\n
  txByte p 0x43; txByte (p+1) 0x53; txByte (p+2) 0x65; txByte (p+3) 0x71; txByte (p+4) 0x3A; txByte (p+5) 0x20
  p ← txWriteDecU16 (p + 6) csq
  txByte p 0x20; txByte (p+1) 0x52; txByte (p+2) 0x45; txByte (p+3) 0x47; txByte (p+4) 0x49
  txByte (p+5) 0x53; txByte (p+6) 0x54; txByte (p+7) 0x45; txByte (p+8) 0x52
  p ← txWriteCrlf (p + 9)
  p ← txWriteMaxForwards p
  p ← txWriteContactUserLine p sip uLen
  -- Expires: <exp>\r\n
  txByte p 0x45; txByte (p+1) 0x78; txByte (p+2) 0x70; txByte (p+3) 0x69
  txByte (p+4) 0x72; txByte (p+5) 0x65; txByte (p+6) 0x73; txByte (p+7) 0x3A; txByte (p+8) 0x20
  p ← txWriteDecU16 (p + 9) exp
  p ← txWriteCrlf p
  if doAuth then
    p ← txWriteAuthHeader p 1 dip dport lens64
  -- Content-Length: 0\r\n\r\n
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
  txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x4C; txByte (p+9) 0x65
  txByte (p+10) 0x6E; txByte (p+11) 0x67; txByte (p+12) 0x74; txByte (p+13) 0x68
  txByte (p+14) 0x3A; txByte (p+15) 0x20; txByte (p+16) 0x30
  p ← txWriteCrlf (p + 17)
  p ← txWriteCrlf p
  if doAuth then zeroTxRangeLoop sipTxHa1HexOff sipScratchEnd
  if p > sipTxFrameMax then return 0
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip sipPortDefault dport (branchId &&& 0xFFFF) p

/-- Build a complete 802.3 + IPv4 + UDP (`5060 -> dstPort`) authenticated `SIP INVITE` + `SDP`
    frame in `tx_buf`, supporting custom username, domain, port, and RFC 2617 Digest
    `Authorization:` / `Proxy-Authorization:` header.
    Reads `num/user/domain/pass/realm/nonce` from `rx_buf[0..303]` per `lens64`.
    Returns total Ethernet frame length (or `0` on invalid args / overflow). -/
def buildSipInviteAuth
    (srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32 callId32 cseq32 : UInt32)
    (lens64 : UInt64) : BaseIO UInt64 := do
  let sip := srcIp32.toUInt64; let dip := dstIp32.toUInt64
  let dport := normalizeSipPort dstPort32.toUInt64
  let cid := callId32.toUInt64; let csq := cseq32.toUInt64
  let nLen := clampLen (lens64 &&& 0xFF) sipRxNumMax
  let uLen := clampLen ((lens64 >>> 8) &&& 0xFF) sipRxUserMax
  let dLen := clampLen ((lens64 >>> 16) &&& 0xFF) sipRxDomMax
  let rLen := clampLen ((lens64 >>> 32) &&& 0xFF) sipRxRealmMax
  let ncLen := clampLen ((lens64 >>> 40) &&& 0xFF) sipRxNonceMax
  let doAuth := (((lens64 >>> 49) &&& 1) != 0) && rLen > 0 && ncLen > 0
  if doAuth then
    computeSipDigestToScratch 0 dip dport lens64
  let cOff := if csq > 0 then csq - 1 else 0
  let branchId := (cid ^^^ ((cOff &&& 0xFF) <<< 8) ^^^ (cOff &&& 0xFF)) &&& 0xFFFF
  let mut p : UInt64 := ethIpUdpLen
  -- "INVITE sip:<num>@<dom>[:<port>] SIP/2.0\r\n"
  txByte p 0x49; txByte (p+1) 0x4E; txByte (p+2) 0x56; txByte (p+3) 0x49
  txByte (p+4) 0x54; txByte (p+5) 0x45; txByte (p+6) 0x20
  p ← txWriteSipColon (p + 7)
  p ← txWriteNumOr100 p nLen
  txByte p 0x40
  p ← txWriteDomOrIp (p + 1) dLen dip
  p ← txWriteDstPortIfCustom p dport
  p ← txWriteSip20Crlf p
  p ← txWriteViaLine p sip branchId
  -- From: <sip:<fromUser>@<dom>[:<port>]>;tag=<cidLo16>\r\n
  txByte p 0x46; txByte (p+1) 0x72; txByte (p+2) 0x6F; txByte (p+3) 0x6D
  txByte (p+4) 0x3A; txByte (p+5) 0x20; txByte (p+6) 0x3C
  p ← txWriteSipColon (p + 7)
  p ← txWriteFromUserOrS p uLen
  txByte p 0x40
  p ← txWriteDomOrIp (p + 1) dLen dip
  p ← txWriteDstPortIfCustom p dport
  txByte p 0x3E; txByte (p+1) 0x3B; txByte (p+2) 0x74; txByte (p+3) 0x61; txByte (p+4) 0x67; txByte (p+5) 0x3D
  p ← txWriteHex16 (p + 6) (cid &&& 0xFFFF)
  p ← txWriteCrlf p
  -- To: <sip:<num>@<dom>[:<port>]>\r\n
  txByte p 0x54; txByte (p+1) 0x6F; txByte (p+2) 0x3A; txByte (p+3) 0x20; txByte (p+4) 0x3C
  p ← txWriteSipColon (p + 5)
  p ← txWriteNumOr100 p nLen
  txByte p 0x40
  p ← txWriteDomOrIp (p + 1) dLen dip
  p ← txWriteDstPortIfCustom p dport
  txByte p 0x3E; p ← txWriteCrlf (p + 1)
  p ← txWriteCallIdLine p sip cid
  -- CSeq: <cseq> INVITE\r\n
  txByte p 0x43; txByte (p+1) 0x53; txByte (p+2) 0x65; txByte (p+3) 0x71; txByte (p+4) 0x3A; txByte (p+5) 0x20
  p ← txWriteDecU16 (p + 6) csq
  txByte p 0x20; txByte (p+1) 0x49; txByte (p+2) 0x4E; txByte (p+3) 0x56
  txByte (p+4) 0x49; txByte (p+5) 0x54; txByte (p+6) 0x45
  p ← txWriteCrlf (p + 7)
  p ← txWriteMaxForwards p
  p ← txWriteContactUserLine p sip uLen
  if doAuth then
    p ← txWriteAuthHeader p 0 dip dport lens64
  -- Content-Type: application/sdp\r\n
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
  txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x54; txByte (p+9) 0x79
  txByte (p+10) 0x70; txByte (p+11) 0x65; txByte (p+12) 0x3A; txByte (p+13) 0x20
  txByte (p+14) 0x61; txByte (p+15) 0x70; txByte (p+16) 0x70; txByte (p+17) 0x6C
  txByte (p+18) 0x69; txByte (p+19) 0x63; txByte (p+20) 0x61; txByte (p+21) 0x74
  txByte (p+22) 0x69; txByte (p+23) 0x6F; txByte (p+24) 0x6E; txByte (p+25) 0x2F
  txByte (p+26) 0x73; txByte (p+27) 0x64; txByte (p+28) 0x70
  p ← txWriteCrlf (p + 29)
  -- Content-Length: <sdpLen>\r\n\r\n
  let ovIp ← sdpMediaIpRef.get
  let ovPort ← sdpMediaPortRef.get
  let sdpIp := if ovIp != 0 then ovIp.toUInt64 else sip
  let sdpPort := if ovPort != 0 then ovPort.toUInt64 else rtpPortDefault
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
  txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x4C; txByte (p+9) 0x65
  txByte (p+10) 0x6E; txByte (p+11) 0x67; txByte (p+12) 0x74; txByte (p+13) 0x68
  txByte (p+14) 0x3A; txByte (p+15) 0x20
  p ← txWriteDecU16 (p + 16) (sdpBodyLenForPure sdpIp sdpPort)
  p ← txWriteCrlf p
  p ← txWriteCrlf p
  p ← txWriteSdpBodyFor p sdpIp sdpPort
  if doAuth then zeroTxRangeLoop sipTxHa1HexOff sipScratchEnd
  if p > sipTxFrameMax then return 0
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip sipPortDefault dport (branchId &&& 0xFFFF) p

/-! ## 6c. Incoming SIP Request Parser, Reply Builder & Live PCM16 RTP Buffers -/

-- Fixed incoming SIP context layout inside `g_net_tx_buf[1024..1423]` (400 B total):
--   Strictly disjoint from reply output `tx_buf[0..1023]` and Digest scratch `tx_buf[1424..1599]`.
--   [1024..1119] Via header value      (max 96 B)
--   [1120..1215] From header value     (max 96 B)
--   [1216..1311] To header value       (max 96 B)
--   [1312..1375] Call-ID header value  (max 64 B)
--   [1376..1383] Caller packed BCD     (BE uint64_t, matches SiloCallUi dialBuf)
--   [1384..1399] Caller digits ASCII   (0-padded, max 15 chars)
--   [1400..1403] CSeq number           (BE uint32_t)
--   [1404..1407] Source IPv4           (BE uint32_t)
--   [1408..1409] Source UDP port       (BE uint16_t)
--   [1410..1411] SDP m=audio port      (BE uint16_t, 0 if absent)
--   [1412..1415] callId32              (BE uint32_t: leading 8 hex chars or XOR-rot hash)
--   [1416]       viaLen                (0..96)
--   [1417]       fromLen               (0..96)
--   [1418]       toLen                 (0..96)
--   [1419]       callIdLen             (0..64)
--   [1420]       callerDigitsLen       (0..15, matches SiloCallUi dialLen)
--   [1421]       methodKind            (1=INVITE, 2=CANCEL, 3=BYE, 4=ACK)
--   [1422]       flags                 (bit0=fromHasPlus, bit1=toHasTag, bit2=hasSdp)
--   [1423]       reserved              (0)
def sipIncFrameMax  : UInt64 := 1024
def sipIncCtxOff    : UInt64 := 1024
def sipIncViaOff    : UInt64 := 1024
def sipIncViaMax    : UInt64 := 96
def sipIncFromOff   : UInt64 := 1120
def sipIncFromMax   : UInt64 := 96
def sipIncToOff     : UInt64 := 1216
def sipIncToMax     : UInt64 := 96
def sipIncCidOff    : UInt64 := 1312
def sipIncCidMax    : UInt64 := 64
def sipIncBcdOff    : UInt64 := 1376
def sipIncDigAscOff : UInt64 := 1384
def sipIncDigMax    : UInt64 := 15
def sipIncCseqOff   : UInt64 := 1400
def sipIncSrcIpOff  : UInt64 := 1404
def sipIncSrcPtOff  : UInt64 := 1408
def sipIncRtpPtOff  : UInt64 := 1410
def sipIncCid32Off  : UInt64 := 1412
def sipIncViaLenOff : UInt64 := 1416
def sipIncFrmLenOff : UInt64 := 1417
def sipIncToLenOff  : UInt64 := 1418
def sipIncCidLenOff : UInt64 := 1419
def sipIncDigLenOff : UInt64 := 1420
def sipIncMethodOff : UInt64 := 1421
def sipIncFlagsOff  : UInt64 := 1422
def sipIncCtxEnd    : UInt64 := 1424

def sipIncMethodInvite : UInt64 := 1
def sipIncMethodCancel : UInt64 := 2
def sipIncMethodBye    : UInt64 := 3
def sipIncMethodAck    : UInt64 := 4

def isValidSipHdrChar (b : UInt64) : Bool :=
  b >= 0x20 && b <= 0x7E

def hexNibbleVal (b : UInt64) : UInt64 :=
  if b >= 0x30 && b <= 0x39 then b - 0x30
  else if b >= 0x41 && b <= 0x46 then b - 0x41 + 10
  else if b >= 0x61 && b <= 0x66 then b - 0x61 + 10
  else 0xFF

def asciiToBcdNibble (b : UInt64) : UInt64 :=
  if b >= 0x30 && b <= 0x39 then b - 0x30
  else if b == 0x2A then 10 -- '*'
  else if b == 0x23 then 11 -- '#'
  else 0xFF

/-- Pack `silo_sip_parse_incoming` return value:
    `(1 <<< 63) | (methodKind <<< 56) | (callerDigitsLen <<< 48) | (cseqLo16 <<< 32) | (sdpRtpPort <<< 16) | srcUdpPort`. -/
def packIncomingResult (methodKind callerDigitsLen cseqLo16 sdpRtpPort srcUdpPort : UInt64) : UInt64 :=
  okBit |||
  ((methodKind &&& 0x7F) <<< 56) |||
  ((callerDigitsLen &&& 0xFF) <<< 48) |||
  ((cseqLo16 &&& 0xFFFF) <<< 32) |||
  ((sdpRtpPort &&& 0xFFFF) <<< 16) |||
  (srcUdpPort &&& 0xFFFF)

private def txWriteU64BE (off val : UInt64) : BaseIO Unit := do
  txWriteU32BE off (val >>> 32)
  txWriteU32BE (off + 4) (val &&& 0xFFFFFFFF)

private def txReadU16BE (off : UInt64) : BaseIO UInt64 := do
  let b0 ← txReadByte off; let b1 ← txReadByte (off + 1)
  return (b0 <<< 8) ||| b1

private def txReadU32BE (off : UInt64) : BaseIO UInt64 := do
  let hi ← txReadU16BE off; let lo ← txReadU16BE (off + 2)
  return (hi <<< 16) ||| lo

private partial def skipSpacesRx (pos limit : UInt64) : BaseIO UInt64 := do
  if pos >= limit then return pos
  let b ← rxByte pos
  if b == 0x20 || b == 0x09 then skipSpacesRx (pos + 1) limit else return pos

private partial def trimRightRx (pos start : UInt64) : BaseIO UInt64 := do
  if pos <= start then return start
  let b ← rxByte (pos - 1)
  if b == 0x20 || b == 0x09 then trimRightRx (pos - 1) start else return pos

private partial def nextLineOff (eol limit : UInt64) : BaseIO UInt64 := do
  if eol >= limit then return limit
  let b ← rxByte eol
  if b == 0x0D && eol + 1 < limit then
    let b2 ← rxByte (eol + 1)
    return if b2 == 0x0A then eol + 2 else eol + 1
  return eol + 1

private partial def copyHdrValRxToTx (src stop dst maxLen written : UInt64) : BaseIO UInt64 := do
  if src >= stop then return written
  if written >= maxLen then return 0xFFFF -- overflow sentinel: refuse truncation
  let b ← rxByte src
  let c := if isValidSipHdrChar b then b else 0x20
  txByte (dst + written) c
  copyHdrValRxToTx (src + 1) stop dst maxLen (written + 1)

private def matchHdrNameVia (pos limit : UInt64) : BaseIO UInt64 := do
  if pos + 4 <= limit then
    let b0 ← rxByte pos; let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2); let b3 ← rxByte (pos+3)
    if asciiLower b0 == 0x76 && asciiLower b1 == 0x69 && asciiLower b2 == 0x61 && b3 == 0x3A then
      return pos + 4
  return 0

private def matchHdrNameFrom (pos limit : UInt64) : BaseIO UInt64 := do
  if pos + 5 <= limit then
    let b0 ← rxByte pos; let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2)
    let b3 ← rxByte (pos+3); let b4 ← rxByte (pos+4)
    if asciiLower b0 == 0x66 && asciiLower b1 == 0x72 && asciiLower b2 == 0x6F &&
       asciiLower b3 == 0x6D && b4 == 0x3A then
      return pos + 5
  return 0

private def matchHdrNameTo (pos limit : UInt64) : BaseIO UInt64 := do
  if pos + 3 <= limit then
    let b0 ← rxByte pos; let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2)
    if asciiLower b0 == 0x74 && asciiLower b1 == 0x6F && b2 == 0x3A then
      return pos + 3
  return 0

private def matchHdrNameCallId (pos limit : UInt64) : BaseIO UInt64 := do
  if pos + 8 <= limit then
    let b0 ← rxByte pos; let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2); let b3 ← rxByte (pos+3)
    let b4 ← rxByte (pos+4); let b5 ← rxByte (pos+5); let b6 ← rxByte (pos+6); let b7 ← rxByte (pos+7)
    if asciiLower b0 == 0x63 && asciiLower b1 == 0x61 && asciiLower b2 == 0x6C && asciiLower b3 == 0x6C &&
       b4 == 0x2D && asciiLower b5 == 0x69 && asciiLower b6 == 0x64 && b7 == 0x3A then
      return pos + 8
  return 0

private def matchHdrNameCseq (pos limit : UInt64) : BaseIO UInt64 := do
  if pos + 5 <= limit then
    let b0 ← rxByte pos; let b1 ← rxByte (pos+1); let b2 ← rxByte (pos+2)
    let b3 ← rxByte (pos+3); let b4 ← rxByte (pos+4)
    if asciiLower b0 == 0x63 && asciiLower b1 == 0x73 && asciiLower b2 == 0x65 &&
       asciiLower b3 == 0x71 && b4 == 0x3A then
      return pos + 5
  return 0

private partial def parseDecU32Loop (pos limit acc digits : UInt64) : BaseIO UInt64 := do
  if pos >= limit || digits >= 9 then return acc
  let b ← rxByte pos
  if b >= 0x30 && b <= 0x39 then
    let nxt := ((acc <<< 3) + (acc <<< 1)) + (b - 0x30)
    parseDecU32Loop (pos + 1) limit nxt (digits + 1)
  else return acc

private partial def scanToHasTagLoop (pos stop : UInt64) : BaseIO Bool := do
  if pos + 5 > stop then return false
  let b0 ← txReadByte pos; let b1 ← txReadByte (pos+1); let b2 ← txReadByte (pos+2)
  let b3 ← txReadByte (pos+3); let b4 ← txReadByte (pos+4)
  if b0 == 0x3B && asciiLower b1 == 0x74 && asciiLower b2 == 0x61 &&
     asciiLower b3 == 0x67 && b4 == 0x3D then
    return true
  scanToHasTagLoop (pos + 1) stop

private partial def findSipColonInTx (pos stop : UInt64) : BaseIO UInt64 := do
  if pos + 4 > stop then return 0
  let b0 ← txReadByte pos; let b1 ← txReadByte (pos+1)
  let b2 ← txReadByte (pos+2); let b3 ← txReadByte (pos+3)
  if asciiLower b0 == 0x73 && asciiLower b1 == 0x69 && asciiLower b2 == 0x70 && b3 == 0x3A then
    return pos + 4
  findSipColonInTx (pos + 1) stop

private partial def extractCallerDigitsLoop (pos stop bcd cnt : UInt64) : BaseIO UInt64 := do
  -- Returns packed (bcd <<< 8) | cnt; wait caller reads bcd directly from tx[sipIncBcdOff]
  if pos >= stop || cnt >= sipIncDigMax then
    txWriteU64BE sipIncBcdOff bcd
    return cnt
  let b ← txReadByte pos
  if b == 0x40 || b == 0x3B || b == 0x3E || b == 0x20 then
    txWriteU64BE sipIncBcdOff bcd
    return cnt
  let nib := asciiToBcdNibble b
  if nib != 0xFF then
    txByte (sipIncDigAscOff + cnt) b
    extractCallerDigitsLoop (pos + 1) stop ((bcd <<< 4) ||| nib) (cnt + 1)
  else
    extractCallerDigitsLoop (pos + 1) stop bcd cnt

private partial def parseLeadingHex8Loop (pos stop idx acc : UInt64) : BaseIO UInt64 := do
  if idx >= 8 then return acc
  if pos + idx >= stop then return 0xFFFFFFFF00000000 -- sentinel: fewer than 8 hex chars
  let b ← txReadByte (pos + idx)
  let v := hexNibbleVal b
  if v == 0xFF then return 0xFFFFFFFF00000000
  parseLeadingHex8Loop pos stop (idx + 1) ((acc <<< 4) ||| v)

private partial def hashTxRangeLoop (pos stop acc : UInt64) : BaseIO UInt64 := do
  if pos >= stop then return acc &&& 0xFFFFFFFF
  let b ← txReadByte pos
  let rot := ((acc <<< 5) ||| (acc >>> 27)) &&& 0xFFFFFFFF
  hashTxRangeLoop (pos + 1) stop ((rot ^^^ b) &&& 0xFFFFFFFF)

private partial def parseIncomingHdrsLoop (pos limit bodyStart : UInt64) : BaseIO UInt64 := do
  if pos >= limit then return bodyStart
  let eol ← findLineEnd pos limit
  if eol == pos then
    let bs ← nextLineOff eol limit
    return bs
  let nxt ← nextLineOff eol limit
  let vVia ← matchHdrNameVia pos eol
  if vVia != 0 then
    let s ← skipSpacesRx vVia eol
    let e ← trimRightRx eol s
    let n ← copyHdrValRxToTx s e sipIncViaOff sipIncViaMax 0
    if n == 0xFFFF then return 0
    txByte sipIncViaLenOff n
    return ← parseIncomingHdrsLoop nxt limit bodyStart
  let vFrom ← matchHdrNameFrom pos eol
  if vFrom != 0 then
    let s ← skipSpacesRx vFrom eol
    let e ← trimRightRx eol s
    let n ← copyHdrValRxToTx s e sipIncFromOff sipIncFromMax 0
    if n == 0xFFFF then return 0
    txByte sipIncFrmLenOff n
    return ← parseIncomingHdrsLoop nxt limit bodyStart
  let vTo ← matchHdrNameTo pos eol
  if vTo != 0 then
    let s ← skipSpacesRx vTo eol
    let e ← trimRightRx eol s
    let n ← copyHdrValRxToTx s e sipIncToOff sipIncToMax 0
    if n == 0xFFFF then return 0
    txByte sipIncToLenOff n
    return ← parseIncomingHdrsLoop nxt limit bodyStart
  let vCid ← matchHdrNameCallId pos eol
  if vCid != 0 then
    let s ← skipSpacesRx vCid eol
    let e ← trimRightRx eol s
    let n ← copyHdrValRxToTx s e sipIncCidOff sipIncCidMax 0
    if n == 0xFFFF then return 0
    txByte sipIncCidLenOff n
    return ← parseIncomingHdrsLoop nxt limit bodyStart
  let vCs ← matchHdrNameCseq pos eol
  if vCs != 0 then
    let s ← skipSpacesRx vCs eol
    let cseq ← parseDecU32Loop s eol 0 0
    txWriteU32BE sipIncCseqOff cseq
    return ← parseIncomingHdrsLoop nxt limit bodyStart
  parseIncomingHdrsLoop nxt limit bodyStart

private def classifySipMethod (b0 b1 b2 b3 b4 b5 b6 : UInt64) : UInt64 :=
  if b0 == 0x49 then -- "INVITE "
    if b1 == 0x4E && b2 == 0x56 && b3 == 0x49 && b4 == 0x54 && b5 == 0x45 && b6 == 0x20 then
      sipIncMethodInvite
    else 0
  else if b0 == 0x43 then -- "CANCEL "
    if b1 == 0x41 && b2 == 0x4E && b3 == 0x43 && b4 == 0x45 && b5 == 0x4C && b6 == 0x20 then
      sipIncMethodCancel
    else 0
  else if b0 == 0x42 then -- "BYE "
    if b1 == 0x59 && b2 == 0x45 && b3 == 0x20 then sipIncMethodBye else 0
  else if b0 == 0x41 then -- "ACK "
    if b1 == 0x43 && b2 == 0x4B && b3 == 0x20 then sipIncMethodAck else 0
  else 0

/-- Parse an incoming 802.3 + IPv4 + UDP SIP request (`INVITE`/`CANCEL`/`BYE`/`ACK`) in
    `rx_buf[0..ethLen-1]`. Validates IPv4+UDP checksums and writes parsed headers/caller BCD/metadata
    into `tx_buf[1024..1423]` (zero `.bss`, zero heap allocs).
    Returns `(1 <<< 63) | (methodKind <<< 56) | (callerDigitsLen <<< 48) | (cseqLo16 <<< 32) | (sdpRtpPort <<< 16) | srcUdpPort`
    or `0` if invalid/unsupported/header-overflow. -/
def parseSipIncoming (ethLen32 : UInt32) : BaseIO UInt64 := do
  let rlen := ethLen32.toUInt64
  if rlen < ethIpUdpLen + 12 || rlen > ethMaxFrameLen then return 0
  let etype ← rxReadU16BE 12
  if etype != ethTypeIpv4 then return 0
  let verIhl ← rxByte 14
  if (verIhl >>> 4) != 4 then return 0
  let ihl := verIhl &&& 0xF
  if ihl < 5 then return 0
  let ipHdrLen := ihl <<< 2
  let ipTotalLen ← rxReadU16BE 16
  if ipTotalLen < ipHdrLen + udpHdrLen + 12 || ethHdrLen + ipTotalLen > rlen then return 0
  let proto ← rxByte 23
  if proto != ipv4ProtoUdp then return 0
  let ipAcc ← csumRxRangeLoop ethHdrLen (ethHdrLen + ipHdrLen) 0
  if foldCsum16 ipAcc != 0 then return 0
  let udpOff := ethHdrLen + ipHdrLen
  let sport ← rxReadU16BE udpOff
  let dport ← rxReadU16BE (udpOff + 2)
  let expPort ← sipExpectPortRef.get
  if sport != sipPortDefault && dport != sipPortDefault && sport != expPort && dport != expPort then return 0
  let udpLen ← rxReadU16BE (udpOff + 4)
  if udpLen < udpHdrLen + 12 || udpOff + udpLen > ethHdrLen + ipTotalLen then return 0
  let srcIp ← rxReadU32BE 26
  let udpCsum ← rxReadU16BE (udpOff + 6)
  if udpCsum != 0 then
    let dstIp ← rxReadU32BE 30
    let pseudo := csumAddIp32 (csumAddIp32 0 srcIp) dstIp + ipv4ProtoUdp + udpLen
    let uAcc ← csumRxRangeLoop udpOff (udpOff + udpLen) pseudo
    if foldCsum16 uAcc != 0 then return 0
  let sipOff := udpOff + udpHdrLen
  let sipEnd := udpOff + udpLen
  let b0 ← rxByte sipOff; let b1 ← rxByte (sipOff+1); let b2 ← rxByte (sipOff+2); let b3 ← rxByte (sipOff+3)
  let b4 ← rxByte (sipOff+4); let b5 ← rxByte (sipOff+5); let b6 ← rxByte (sipOff+6)
  let methodKind := classifySipMethod b0 b1 b2 b3 b4 b5 b6
  if methodKind == 0 then return 0
  zeroTxRangeLoop sipIncCtxOff sipIncCtxEnd
  let lineEnd0 ← findLineEnd sipOff sipEnd
  let hdrStart ← nextLineOff lineEnd0 sipEnd
  let bodyStart ← parseIncomingHdrsLoop hdrStart sipEnd sipEnd
  if bodyStart == 0 then return 0
  let viaLen ← txReadByte sipIncViaLenOff
  let frmLen ← txReadByte sipIncFrmLenOff
  let toLen  ← txReadByte sipIncToLenOff
  let cidLen ← txReadByte sipIncCidLenOff
  if viaLen == 0 || frmLen == 0 || toLen == 0 || cidLen == 0 then return 0
  let cseq ← txReadU32BE sipIncCseqOff
  if cseq == 0 then return 0
  let mut flags : UInt64 := 0
  let sipPos ← findSipColonInTx sipIncFromOff (sipIncFromOff + frmLen)
  let mut digLen : UInt64 := 0
  if sipPos != 0 then
    let mut startDig := sipPos
    if startDig < sipIncFromOff + frmLen then
      let ch0 ← txReadByte startDig
      if ch0 == 0x2B then -- '+'
        flags := flags ||| 1
        startDig := startDig + 1
    digLen ← extractCallerDigitsLoop startDig (sipIncFromOff + frmLen) 0 0
  let hasTag ← scanToHasTagLoop sipIncToOff (sipIncToOff + toLen)
  if hasTag then flags := flags ||| 2
  let rtpPort : UInt64 ←
    if methodKind == sipIncMethodInvite && bodyStart < sipEnd then
      findSdpAudioPortLoop bodyStart sipEnd
    else pure 0
  if rtpPort > 0 then flags := flags ||| 4
  let hexCid ← parseLeadingHex8Loop sipIncCidOff (sipIncCidOff + cidLen) 0 0
  let cid32 : UInt64 ←
    if (hexCid >>> 32) == 0 then pure (hexCid &&& 0xFFFFFFFF)
    else hashTxRangeLoop sipIncCidOff (sipIncCidOff + cidLen) 0x5110C1D0
  txWriteU32BE sipIncSrcIpOff srcIp
  txWriteU16BE sipIncSrcPtOff sport
  txWriteU16BE sipIncRtpPtOff rtpPort
  txWriteU32BE sipIncCid32Off cid32
  txByte sipIncDigLenOff digLen
  txByte sipIncMethodOff methodKind
  txByte sipIncFlagsOff flags
  return packIncomingResult methodKind digLen (cseq &&& 0xFFFF) rtpPort sport

private def txWriteMethodWord (off mk : UInt64) : BaseIO UInt64 := do
  if mk == sipIncMethodInvite then
    txByte off 0x49; txByte (off+1) 0x4E; txByte (off+2) 0x56
    txByte (off+3) 0x49; txByte (off+4) 0x54; txByte (off+5) 0x45
    return off + 6
  else if mk == sipIncMethodCancel then
    txByte off 0x43; txByte (off+1) 0x41; txByte (off+2) 0x4E
    txByte (off+3) 0x43; txByte (off+4) 0x45; txByte (off+5) 0x4C
    return off + 6
  else if mk == sipIncMethodBye then
    txByte off 0x42; txByte (off+1) 0x59; txByte (off+2) 0x45
    return off + 3
  else
    txByte off 0x41; txByte (off+1) 0x43; txByte (off+2) 0x4B
    return off + 3

/-- Build an RFC 3261 reply (`180 Ringing`, `200 OK` + SDP for `INVITE`, `486 Busy Here`,
    `487 Request Terminated`, `603 Decline`, or `200 OK` to `CANCEL`/`BYE`) in `tx_buf[0..1023]`
    using the parsed headers preserved in `tx_buf[1024..1423]` (never mutates `1024..1423`).
    If `dstIp32 == 0` / `dstPort32 == 0`, uses saved source IPv4 / UDP port from context.
    Returns total Ethernet frame length (`<= 1024 B`), or `0` on invalid code/context/overflow. -/
def buildSipIncomingReply
    (replyCode32 srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32 toTag16 : UInt32)
    : BaseIO UInt64 := do
  let code := replyCode32.toUInt64
  if code != 180 && code != 200 && code != 486 && code != 487 && code != 603 then return 0
  let viaLen ← txReadByte sipIncViaLenOff
  let frmLen ← txReadByte sipIncFrmLenOff
  let toLen  ← txReadByte sipIncToLenOff
  let cidLen ← txReadByte sipIncCidLenOff
  let mk     ← txReadByte sipIncMethodOff
  let flags  ← txReadByte sipIncFlagsOff
  if viaLen == 0 || viaLen > sipIncViaMax || frmLen == 0 || frmLen > sipIncFromMax ||
     toLen == 0 || toLen > sipIncToMax || cidLen == 0 || cidLen > sipIncCidMax || mk == 0 then
    return 0
  let cseq ← txReadU32BE sipIncCseqOff
  if cseq == 0 then return 0
  let sip := srcIp32.toUInt64
  let savedDip ← txReadU32BE sipIncSrcIpOff
  let savedDpt ← txReadU16BE sipIncSrcPtOff
  let dip := if dstIp32 != 0 then dstIp32.toUInt64 else savedDip
  let dport := if dstPort32 != 0 then (dstPort32.toUInt64 &&& 0xFFFF) else (if savedDpt != 0 then savedDpt else sipPortDefault)
  let cseqMk : UInt64 := if code == 487 then sipIncMethodInvite else mk
  let withSdp := (code == 200) && (mk == sipIncMethodInvite)
  let withContact := withSdp
  let mut p : UInt64 := ethIpUdpLen
  -- "SIP/2.0 <code> <reason>\r\n"
  txByte p 0x53; txByte (p+1) 0x49; txByte (p+2) 0x50; txByte (p+3) 0x2F
  txByte (p+4) 0x32; txByte (p+5) 0x2E; txByte (p+6) 0x30; txByte (p+7) 0x20
  p ← txWriteDecU16 (p + 8) code
  txByte p 0x20; p := p + 1
  if code == 180 then -- "Ringing"
    txByte p 0x52; txByte (p+1) 0x69; txByte (p+2) 0x6E; txByte (p+3) 0x67
    txByte (p+4) 0x69; txByte (p+5) 0x6E; txByte (p+6) 0x67; p := p + 7
  else if code == 200 then -- "OK"
    txByte p 0x4F; txByte (p+1) 0x4B; p := p + 2
  else if code == 486 then -- "Busy Here"
    txByte p 0x42; txByte (p+1) 0x75; txByte (p+2) 0x73; txByte (p+3) 0x79; txByte (p+4) 0x20
    txByte (p+5) 0x48; txByte (p+6) 0x65; txByte (p+7) 0x72; txByte (p+8) 0x65; p := p + 9
  else if code == 487 then -- "Request Terminated"
    txByte p 0x52; txByte (p+1) 0x65; txByte (p+2) 0x71; txByte (p+3) 0x75; txByte (p+4) 0x65
    txByte (p+5) 0x73; txByte (p+6) 0x74; txByte (p+7) 0x20; txByte (p+8) 0x54; txByte (p+9) 0x65
    txByte (p+10) 0x72; txByte (p+11) 0x6D; txByte (p+12) 0x69; txByte (p+13) 0x6E; txByte (p+14) 0x61
    txByte (p+15) 0x74; txByte (p+16) 0x65; txByte (p+17) 0x64; p := p + 18
  else -- "Decline"
    txByte p 0x44; txByte (p+1) 0x65; txByte (p+2) 0x63; txByte (p+3) 0x6C
    txByte (p+4) 0x69; txByte (p+5) 0x6E; txByte (p+6) 0x65; p := p + 7
  p ← txWriteCrlf p
  -- Via:
  txByte p 0x56; txByte (p+1) 0x69; txByte (p+2) 0x61; txByte (p+3) 0x3A; txByte (p+4) 0x20
  p ← txCopyTxRangeLoop (p + 5) sipIncViaOff viaLen
  p ← txWriteCrlf p
  -- From:
  txByte p 0x46; txByte (p+1) 0x72; txByte (p+2) 0x6F; txByte (p+3) 0x6D; txByte (p+4) 0x3A; txByte (p+5) 0x20
  p ← txCopyTxRangeLoop (p + 6) sipIncFromOff frmLen
  p ← txWriteCrlf p
  -- To: (+ ;tag=xxxx if absent)
  txByte p 0x54; txByte (p+1) 0x6F; txByte (p+2) 0x3A; txByte (p+3) 0x20
  p ← txCopyTxRangeLoop (p + 4) sipIncToOff toLen
  if (flags &&& 2) == 0 then
    txByte p 0x3B; txByte (p+1) 0x74; txByte (p+2) 0x61; txByte (p+3) 0x67; txByte (p+4) 0x3D
    let tagVal := if toTag16 != 0 then (toTag16.toUInt64 &&& 0xFFFF) else 0x5110
    p ← txWriteHex16 (p + 5) tagVal
  p ← txWriteCrlf p
  -- Call-ID:
  txByte p 0x43; txByte (p+1) 0x61; txByte (p+2) 0x6C; txByte (p+3) 0x6C; txByte (p+4) 0x2D
  txByte (p+5) 0x49; txByte (p+6) 0x44; txByte (p+7) 0x3A; txByte (p+8) 0x20
  p ← txCopyTxRangeLoop (p + 9) sipIncCidOff cidLen
  p ← txWriteCrlf p
  -- CSeq:
  txByte p 0x43; txByte (p+1) 0x53; txByte (p+2) 0x65; txByte (p+3) 0x71; txByte (p+4) 0x3A; txByte (p+5) 0x20
  p ← txWriteDecU16 (p + 6) (cseq &&& 0xFFFF)
  txByte p 0x20
  p ← txWriteMethodWord (p + 1) cseqMk
  p ← txWriteCrlf p
  if withContact then
    p ← txWriteContactUserLine p sip 0
  if withSdp then
    let ovIp ← sdpMediaIpRef.get
    let ovPort ← sdpMediaPortRef.get
    let sdpIp := if ovIp != 0 then ovIp.toUInt64 else sip
    let sdpPort := if ovPort != 0 then ovPort.toUInt64 else rtpPortDefault
    txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
    txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x54; txByte (p+9) 0x79
    txByte (p+10) 0x70; txByte (p+11) 0x65; txByte (p+12) 0x3A; txByte (p+13) 0x20
    txByte (p+14) 0x61; txByte (p+15) 0x70; txByte (p+16) 0x70; txByte (p+17) 0x6C
    txByte (p+18) 0x69; txByte (p+19) 0x63; txByte (p+20) 0x61; txByte (p+21) 0x74
    txByte (p+22) 0x69; txByte (p+23) 0x6F; txByte (p+24) 0x6E; txByte (p+25) 0x2F
    txByte (p+26) 0x73; txByte (p+27) 0x64; txByte (p+28) 0x70
    p ← txWriteCrlf (p + 29)
    txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
    txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x4C; txByte (p+9) 0x65
    txByte (p+10) 0x6E; txByte (p+11) 0x67; txByte (p+12) 0x74; txByte (p+13) 0x68
    txByte (p+14) 0x3A; txByte (p+15) 0x20
    p ← txWriteDecU16 (p + 16) (sdpBodyLenForPure sdpIp sdpPort)
    p ← txWriteCrlf p
    p ← txWriteCrlf p
    p ← txWriteSdpBodyFor p sdpIp sdpPort
  else
    txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
    txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x4C; txByte (p+9) 0x65
    txByte (p+10) 0x6E; txByte (p+11) 0x67; txByte (p+12) 0x74; txByte (p+13) 0x68
    txByte (p+14) 0x3A; txByte (p+15) 0x20; txByte (p+16) 0x30
    p ← txWriteCrlf (p + 17)
    p ← txWriteCrlf p
  if p > sipIncFrameMax then return 0
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip sipPortDefault dport ((cseq ^^^ code) &&& 0xFFFF) p

/-- Build an RFC 3261 §12.2.1.1 in-dialog `BYE` for an answered incoming call using the
    saved `INVITE` headers preserved in `tx_buf[1024..1423]` (never mutates `1024..1423`).
    Swaps `From`/`To` (appending `;tag=<toTag16>` to `From` when saved `To` lacked `;tag=`),
    echoes the exact incoming `Call-ID`, and sets `CSeq: <useCseq> BYE` (`cseq32 == 0` uses
    `savedCseq + 1`). If `dstIp32 == 0` / `dstPort32 == 0`, falls back to saved source IP/port.
    Returns total Ethernet frame length (`<= 1024 B`), or `0` on invalid context/overflow. -/
def buildSipIncomingBye
    (srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32 toTag16 cseq32 : UInt32)
    : BaseIO UInt64 := do
  let frmLen ← txReadByte sipIncFrmLenOff
  let toLen  ← txReadByte sipIncToLenOff
  let cidLen ← txReadByte sipIncCidLenOff
  let flags  ← txReadByte sipIncFlagsOff
  if frmLen == 0 || frmLen > sipIncFromMax ||
     toLen == 0 || toLen > sipIncToMax ||
     cidLen == 0 || cidLen > sipIncCidMax then
    return 0
  let savedCseq ← txReadU32BE sipIncCseqOff
  if savedCseq == 0 then return 0
  let sip := srcIp32.toUInt64
  let savedDip ← txReadU32BE sipIncSrcIpOff
  let savedDpt ← txReadU16BE sipIncSrcPtOff
  let dip := if dstIp32 != 0 then dstIp32.toUInt64 else savedDip
  if dip == 0 then return 0
  let dport := normalizeSipPort (if dstPort32 != 0 then dstPort32.toUInt64 else savedDpt)
  let tagVal := if toTag16 != 0 then (toTag16.toUInt64 &&& 0xFFFF) else 0x5110
  let useCseq := if cseq32 != 0 then cseq32.toUInt64 else (savedCseq + 1)
  let branchId := (useCseq ^^^ tagVal) &&& 0xFFFF
  let mut p : UInt64 := ethIpUdpLen
  -- "BYE sip:gw@<dip>[:<dport>] SIP/2.0\r\n"
  txByte p 0x42; txByte (p+1) 0x59; txByte (p+2) 0x45; txByte (p+3) 0x20
  p ← txWriteSipColon (p + 4)
  txByte p 0x67; txByte (p+1) 0x77; txByte (p+2) 0x40 -- "gw@"
  p ← txWriteIpDotted (p + 3) dip
  p ← txWriteDstPortIfCustom p dport
  p ← txWriteSip20Crlf p
  -- "Via: SIP/2.0/UDP <sip>:5060;branch=z9hG4bKib<hex16>\r\n"
  txByte p 0x56; txByte (p+1) 0x69; txByte (p+2) 0x61; txByte (p+3) 0x3A; txByte (p+4) 0x20
  txByte (p+5) 0x53; txByte (p+6) 0x49; txByte (p+7) 0x50; txByte (p+8) 0x2F; txByte (p+9) 0x32
  txByte (p+10) 0x2E; txByte (p+11) 0x30; txByte (p+12) 0x2F; txByte (p+13) 0x55; txByte (p+14) 0x44
  txByte (p+15) 0x50; txByte (p+16) 0x20
  p ← txWriteIpDotted (p + 17) sip
  p ← txWritePort5060 p
  txByte p 0x3B; txByte (p+1) 0x62; txByte (p+2) 0x72; txByte (p+3) 0x61; txByte (p+4) 0x6E
  txByte (p+5) 0x63; txByte (p+6) 0x68; txByte (p+7) 0x3D; txByte (p+8) 0x7A; txByte (p+9) 0x39
  txByte (p+10) 0x68; txByte (p+11) 0x47; txByte (p+12) 0x34; txByte (p+13) 0x62; txByte (p+14) 0x4B
  txByte (p+15) 0x69; txByte (p+16) 0x62 -- "ib"
  p ← txWriteHex16 (p + 17) branchId
  p ← txWriteCrlf p
  -- "From: <saved To>[;tag=<tagVal>]\r\n"
  txByte p 0x46; txByte (p+1) 0x72; txByte (p+2) 0x6F; txByte (p+3) 0x6D; txByte (p+4) 0x3A; txByte (p+5) 0x20
  p ← txCopyTxRangeLoop (p + 6) sipIncToOff toLen
  if (flags &&& 2) == 0 then
    txByte p 0x3B; txByte (p+1) 0x74; txByte (p+2) 0x61; txByte (p+3) 0x67; txByte (p+4) 0x3D
    p ← txWriteHex16 (p + 5) tagVal
  p ← txWriteCrlf p
  -- "To: <saved From>\r\n"
  txByte p 0x54; txByte (p+1) 0x6F; txByte (p+2) 0x3A; txByte (p+3) 0x20
  p ← txCopyTxRangeLoop (p + 4) sipIncFromOff frmLen
  p ← txWriteCrlf p
  -- "Call-ID: <saved Call-ID>\r\n"
  txByte p 0x43; txByte (p+1) 0x61; txByte (p+2) 0x6C; txByte (p+3) 0x6C; txByte (p+4) 0x2D
  txByte (p+5) 0x49; txByte (p+6) 0x44; txByte (p+7) 0x3A; txByte (p+8) 0x20
  p ← txCopyTxRangeLoop (p + 9) sipIncCidOff cidLen
  p ← txWriteCrlf p
  -- "CSeq: <useCseq> BYE\r\n"
  txByte p 0x43; txByte (p+1) 0x53; txByte (p+2) 0x65; txByte (p+3) 0x71; txByte (p+4) 0x3A; txByte (p+5) 0x20
  p ← txWriteDecU16 (p + 6) (useCseq &&& 0xFFFF)
  txByte p 0x20
  p ← txWriteMethodWord (p + 1) sipIncMethodBye
  p ← txWriteCrlf p
  p ← txWriteMaxForwards p
  -- "Content-Length: 0\r\n\r\n"
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
  txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x4C; txByte (p+9) 0x65
  txByte (p+10) 0x6E; txByte (p+11) 0x67; txByte (p+12) 0x74; txByte (p+13) 0x68
  txByte (p+14) 0x3A; txByte (p+15) 0x20; txByte (p+16) 0x30
  p ← txWriteCrlf (p + 17)
  p ← txWriteCrlf p
  if p > sipIncFrameMax then return 0
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip sipPortDefault dport branchId p

private partial def encodePcmBufToRtpLoop (idx n : UInt64) : BaseIO Unit := do
  if idx >= rtpPcmuSamples then return ()
  let u : UInt64 ←
    if idx < n then do
      let lo ← rxByte (idx <<< 1)
      let hi ← rxByte ((idx <<< 1) + 1)
      pure (ulawEncodePure (lo ||| (hi <<< 8)))
    else pure ulawSilence
  txByte (54 + idx) u
  encodePcmBufToRtpLoop (idx + 1) n

/-- Build a complete `214 B` RFC 3550 RTP G.711 µ-law PCMU frame in `tx_buf[0..213]`
    from up to 160 signed 16-bit little-endian PCM samples staged in `rx_buf[0..sampleCount*2-1]`.
    `sampleCount == 0` defaults to `160`; shorter buffers are padded with µ-law silence (`0xFF`).
    Never touches `tx_buf[1024..1599]`. Returns `214`. -/
def buildRtpPcmBuf
    (srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32
     seq32 ts32 ssrc32 sampleCount32 : UInt32) : BaseIO UInt64 := do
  let n0 := sampleCount32.toUInt64
  let n := if n0 == 0 || n0 > rtpPcmuSamples then rtpPcmuSamples else n0
  let sip := srcIp32.toUInt64; let dip := dstIp32.toUInt64
  let dport := dstPort32.toUInt64 &&& 0xFFFF
  let seq := seq32.toUInt64 &&& 0xFFFF
  txByte 42 rtpVer2Byte
  txByte 43 rtpPtPcmu
  txWriteU16BE 44 seq
  txWriteU32BE 46 ts32.toUInt64
  txWriteU32BE 50 ssrc32.toUInt64
  encodePcmBufToRtpLoop 0 n
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip rtpPortDefault dport seq rtpPcmuFrameLen

private partial def decodeRtpToPcmBufLoop (idx payOff n : UInt64) : BaseIO Unit := do
  if idx >= n then return ()
  let u ← rxByte (payOff + idx)
  let s16 := ulawDecodePure u
  txByte (idx <<< 1) (s16 &&& 0xFF)
  txByte ((idx <<< 1) + 1) ((s16 >>> 8) &&& 0xFF)
  decodeRtpToPcmBufLoop (idx + 1) payOff n

/-- Decode incoming RTP G.711 µ-law PCMU payload in `rx_buf[0..ethLen-1]` into up to 160
    signed 16-bit little-endian PCM samples written to `tx_buf[0..count*2-1]`.
    Never touches `tx_buf[1024..1599]`. Returns decoded sample count (`0` on invalid frame). -/
def decodeRtpPcmBuf (ethLen32 : UInt32) : BaseIO UInt32 := do
  let rlen := ethLen32.toUInt64
  let payOff ← rtpResolvePayloadOff rlen
  if payOff == 0 then return 0
  let ipHdrLen := ((← rxByte 14) &&& 0xF) <<< 2
  let udpOff := ethHdrLen + ipHdrLen
  let udpLen ← rxReadU16BE (udpOff + 4)
  let rtpEnd := udpOff + udpLen
  if payOff >= rtpEnd then return 0
  let rawLen := rtpEnd - payOff
  let n := if rawLen > rtpPcmuSamples then rtpPcmuSamples else rawLen
  decodeRtpToPcmBufLoop 0 payOff n
  return n.toUInt32

/-! ## 7. Kernel-Checked `decide` Proof Bundles (9 Suites) -/

set_option maxRecDepth 16384

/-- Proof 1: ITU-T G.711 µ-law canonical vectors (`0 -> 0xFF -> 0`, `-1 -> 0x7F`, monotonicity,
    sign symmetry, exact round-trip of encoded µ-law levels, and 8 kHz sine synthesizer peak). -/
theorem g711_ulaw_and_synth_verified :
    let u0 := ulawEncodePure 0
    let uPos := ulawEncodePure 8192
    let uNeg := ulawEncodePure ((0x10000 - 8192) &&& 0xFFFF)
    let dPos := ulawDecodePure uPos
    let dNeg := ulawDecodePure uNeg
    let peak := synthPcmSamplePure 0 0x4000 -- π/2 -> 16384
    let trough := synthPcmSamplePure 0x8000 0x4000 -- 3π/2 -> -16384
    u0 == ulawSilence && ulawDecodePure u0 == 0 &&
    (uPos ^^^ uNeg) == 0x80 &&
    pcmAbs16Pure dPos == pcmAbs16Pure dNeg &&
    ulawEncodePure dPos == uPos && ulawEncodePure dNeg == uNeg &&
    peak == 16384 && pcmAbs16Pure trough == 16384 &&
    toneStepLo 0x35 == 6308 && toneStepHi 0x35 == 10945 := by
  decide

/-- Proof 2: SIP response / `BYE` + SDP `m=audio` packing, 3-digit SIP status parser (`100`/`180`/`200`/`486`),
    dotted-IPv4 length & SDP `Content-Length` calculation, and guaranteed `<= 512 B` INVITE budget. -/
theorem sip_sdp_packing_and_lengths_verified :
    let r200 := packSipRespResult 0 200 5062
    let rBye := packSipRespResult 1 0 0
    parseDec3Pure 0x31 0x30 0x30 == 100 &&
    parseDec3Pure 0x31 0x38 0x30 == 180 &&
    parseDec3Pure 0x32 0x30 0x30 == 200 &&
    parseDec3Pure 0x34 0x38 0x36 == 486 &&
    parseDec3Pure 0x58 0x30 0x30 == 0 &&
    ipDottedLenPure 0xC0A8025E == 12 &&
    ipDottedLenPure 0xFFFFFFFF == 15 &&
    sdpBodyLenPure 0xC0A8025E == 110 &&
    sdpBodyLenPure 0xFFFFFFFF == 113 &&
    (r200 &&& okBit) != 0 && ((r200 >>> 48) &&& 1) == 0 &&
    ((r200 >>> 32) &&& 0xFFFF) == 200 && (r200 &&& 0xFFFF) == 5062 &&
    (rBye &&& okBit) != 0 && ((rBye >>> 48) &&& 1) == 1 := by
  decide

/-- Proof 3: RFC 3550 RTP G.711 µ-law PCMU frame geometry (`214 B = 14 + 20 + 8 + 12 + 160`),
    IPv4 header checksum round-trip (`verify == 0`), and `packRtpRxResult` non-overlapping fields. -/
theorem rtp_pcmu_framing_and_checksum_verified :
    let ipLen := ipv4MinHdrLen + udpHdrLen + rtpHdrLen + rtpPcmuSamples -- 200
    let csum := ipv4HdrCsumPure ipLen 42 0x4000 ipv4DefaultTtl ipv4ProtoUdp 0xC0A8025E 0xC0A80201
    let verify := foldCsum16 (0x4500 + ipLen + 42 + 0x4000 + 0x4011 + csum +
                              0xC0A8 + 0x025E + 0xC0A8 + 0x0201)
    let rx := packRtpRxResult 16384 160 0x1234 0xBEEF
    rtpPcmuFrameLen == ethIpUdpLen + rtpHdrLen + rtpPcmuSamples &&
    rtpPcmuFrameLen == 214 && ipLen == 200 && verify == 0 &&
    (rx &&& okBit) != 0 &&
    ((rx >>> 48) &&& 0x7FFF) == 16384 &&
    ((rx >>> 32) &&& 0xFFFF) == 160 &&
    ((rx >>> 16) &&& 0xFFFF) == 0x1234 &&
    (rx &&& 0xFFFF) == 0xBEEF := by
  decide

/-- Proof 4: Dial-digit sanitizer & lowercase hex encoder invariants. -/
theorem dial_sanitizer_and_hex_verified :
    isValidDialChar 0x35 && isValidDialChar 0x2B && isValidDialChar 0x2A && isValidDialChar 0x23 &&
    !isValidDialChar 0x0D && !isValidDialChar 0x0A && !isValidDialChar 0x20 &&
    hexCharPure 0 == 0x30 && hexCharPure 9 == 0x39 &&
    hexCharPure 10 == 0x61 && hexCharPure 15 == 0x66 := by
  decide

/-- Proof 5: Continuous RTP phase multiplier (`ts * step mod 65536`, zero `lean_uint64_mul`)
    and `normalizeSipPort` defaults. -/
theorem rtp_phase_continuity_and_port_verified :
    mulU16Mod 0 3604 == 0 &&
    mulU16Mod 1 3604 == 3604 &&
    mulU16Mod 160 3604 == ((160 * 3604) &&& 0xFFFF) &&
    mulU16Mod 320 3604 == ((mulU16Mod 160 3604 + mulU16Mod 160 3604) &&& 0xFFFF) &&
    mulU16Mod 160 6308 == ((160 * 6308) &&& 0xFFFF) &&
    mulU16Mod 160 10945 == ((160 * 10945) &&& 0xFFFF) &&
    normalizeSipPort 0 == 5060 &&
    normalizeSipPort 5080 == 5080 := by
  decide

/-! ### Pure MD5 & RFC 2617 Reference Evaluator (Kernel `Prop` Only — 100% Erased, Zero C Code) -/

private def md5KatProp : Prop :=
  let md5WordLePure (bs : List UInt64) (idx : Nat) : UInt64 :=
    let off := idx * 4
    let b0 := bs.getD off 0
    let b1 := bs.getD (off + 1) 0
    let b2 := bs.getD (off + 2) 0
    let b3 := bs.getD (off + 3) 0
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  let md5CompressBlockPure (st : UInt64 × UInt64 × UInt64 × UInt64) (blk : List UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
    let (a0, b0, c0, d0) := st
    let (a1, b1, c1, d1) :=
      (List.range 64).foldl (fun (a, b, c, d) idx =>
        let i := UInt64.ofNat idx
        let g := md5MsgIdx i
        let nb := md5Step a b c d (md5WordLePure blk g.toNat) (md5Shift i) (md5Const i) (i >>> 4)
        (d, nb, b, c)) (a0, b0, c0, d0)
    ((a0 + a1) &&& md5Mask32, (b0 + b1) &&& md5Mask32, (c0 + c1) &&& md5Mask32, (d0 + d1) &&& md5Mask32)
  let md5PadBytesPure (msg : List UInt64) : List UInt64 :=
    let len := msg.length
    let withOne := msg ++ [0x80]
    let rem := withOne.length % 64
    let padZeros := if rem <= 56 then 56 - rem else 120 - rem
    let bitLen : UInt64 := UInt64.ofNat len <<< 3
    let lenBytes : List UInt64 := [
      bitLen &&& 0xFF, (bitLen >>> 8) &&& 0xFF, (bitLen >>> 16) &&& 0xFF, (bitLen >>> 24) &&& 0xFF,
      (bitLen >>> 32) &&& 0xFF, (bitLen >>> 40) &&& 0xFF, (bitLen >>> 48) &&& 0xFF, (bitLen >>> 56) &&& 0xFF
    ]
    withOne ++ List.replicate padZeros 0 ++ lenBytes
  let md5WordToHexPure (w : UInt64) : List UInt64 :=
    [hexCharPure ((w >>> 4) &&& 0xF),  hexCharPure (w &&& 0xF),
     hexCharPure ((w >>> 12) &&& 0xF), hexCharPure ((w >>> 8) &&& 0xF),
     hexCharPure ((w >>> 20) &&& 0xF), hexCharPure ((w >>> 16) &&& 0xF),
     hexCharPure ((w >>> 28) &&& 0xF), hexCharPure ((w >>> 24) &&& 0xF)]
  let md5HexBytesPure (msg : List UInt64) : List UInt64 :=
    let padded := md5PadBytesPure msg
    let nBlks := padded.length / 64
    let (a, b, c, d) :=
      (List.range nBlks).foldl (fun st bi =>
        md5CompressBlockPure st ((padded.drop (bi * 64)).take 64)) (md5IvA, md5IvB, md5IvC, md5IvD)
    md5WordToHexPure a ++ md5WordToHexPure b ++ md5WordToHexPure c ++ md5WordToHexPure d
  let asciiBytes (s : String) : List UInt64 :=
    s.toList.map (fun ch => UInt64.ofNat ch.toNat &&& 0xFF)
  let ha1 := md5HexBytesPure (asciiBytes "Mufasa:testrealm@host.com:Circle Of Life")
  let ha2 := md5HexBytesPure (asciiBytes "GET:/dir/index.html")
  let rsp := md5HexBytesPure (ha1 ++ asciiBytes ":dcd98b7102dd2f0e8b11d0f600bfb0c093:" ++ ha2)
  (md5HexBytesPure [] == asciiBytes "d41d8cd98f00b204e9800998ecf8427e" &&
   md5HexBytesPure (asciiBytes "abc") == asciiBytes "900150983cd24fb0d6963f7d28e17f72" &&
   ha1 == asciiBytes "939e7578ed9e3c518a452acee763bce9" &&
   ha2 == asciiBytes "39aff3a2bab6126f332b942af96d3366" &&
   rsp == asciiBytes "670fd8c2df070c60b045671b8b24ff02") = true

set_option maxRecDepth 524288 in
/-- Proofs 6 & 7: Canonical RFC 1321 MD5 KAT vectors (`MD5("")`, `MD5("abc")`) AND
    RFC 2617 Section 3.5 Digest Auth KAT (`HA1`, `HA2`, and multi-block `MD5(HA1:nonce:HA2)`
    over 100-byte 2-block input) using the exact exported `md5Step`, `md5MsgIdx`, `md5Shift`,
    `md5Const`, and `md5IvA..D` definitions. -/
theorem md5_rfc1321_and_rfc2617_kat_verified : md5KatProp := by
  unfold md5KatProp
  decide

/-- Proof 8: SIP Auth challenge packing, `lens64` bit layout, and input sanitizers
    (CRLF/quote rejection). -/
theorem sip_auth_packing_and_sanitizers_verified :
    let ch := packAuthChallengeResult 1 407 18 32
    let ln := packSipAuthLens 12 10 15 16 18 32 1 1
    (ch &&& okBit) != 0 && ((ch >>> 48) &&& 1) == 1 &&
    ((ch >>> 32) &&& 0xFFFF) == 407 && ((ch >>> 8) &&& 0xFF) == 32 && (ch &&& 0xFF) == 18 &&
    (ln &&& 0xFF) == 12 && ((ln >>> 8) &&& 0xFF) == 10 &&
    ((ln >>> 16) &&& 0xFF) == 15 && ((ln >>> 24) &&& 0xFF) == 16 &&
    ((ln >>> 32) &&& 0xFF) == 18 && ((ln >>> 40) &&& 0xFF) == 32 &&
    ((ln >>> 48) &&& 1) == 1 && ((ln >>> 49) &&& 1) == 1 &&
    isValidSipUserChar 0x61 && isValidSipUserChar 0x5F && !isValidSipUserChar 0x0D && !isValidSipUserChar 0x22 &&
    isValidSipHostChar 0x2E && isValidSipHostChar 0x2D && !isValidSipHostChar 0x3A &&
    isValidAuthQuotedChar 0x20 && !isValidAuthQuotedChar 0x22 && !isValidAuthQuotedChar 0x0A &&
    sipTxFrameMax < sipTxHa1HexOff && sipTxRespHexOff + 32 == md5StateOff &&
    md5BlockOff + 64 == sipScratchEnd := by
  decide

/-- Proof 9: Incoming SIP context layout (zero overlap with reply frame `0..1023` or Digest scratch
    `1424..1599`), `packIncomingResult` bit packing, header sanitizer, and BCD/hex converters. -/
theorem sip_incoming_packing_and_bcd_verified :
    let inc := packIncomingResult sipIncMethodInvite 11 42 5062 49152
    sipIncFrameMax == sipIncCtxOff &&
    sipIncViaOff + sipIncViaMax == sipIncFromOff &&
    sipIncFromOff + sipIncFromMax == sipIncToOff &&
    sipIncToOff + sipIncToMax == sipIncCidOff &&
    sipIncCidOff + sipIncCidMax == sipIncBcdOff &&
    sipIncBcdOff + 8 == sipIncDigAscOff &&
    sipIncDigAscOff + 16 == sipIncCseqOff &&
    sipIncCtxEnd == sipTxHa1HexOff &&
    (inc &&& okBit) != 0 &&
    ((inc >>> 56) &&& 0x7F) == sipIncMethodInvite &&
    ((inc >>> 48) &&& 0xFF) == 11 &&
    ((inc >>> 32) &&& 0xFFFF) == 42 &&
    ((inc >>> 16) &&& 0xFFFF) == 5062 &&
    (inc &&& 0xFFFF) == 49152 &&
    isValidSipHdrChar 0x20 && isValidSipHdrChar 0x7E &&
    !isValidSipHdrChar 0x0D && !isValidSipHdrChar 0x0A &&
    asciiToBcdNibble 0x35 == 5 && asciiToBcdNibble 0x2A == 10 && asciiToBcdNibble 0x23 == 11 &&
    asciiToBcdNibble 0x41 == 0xFF &&
    hexNibbleVal 0x30 == 0 && hexNibbleVal 0x61 == 10 && hexNibbleVal 0x46 == 15 &&
    hexNibbleVal 0x7A == 0xFF := by
  decide


/-- Pure RFC 3261 `INVITE` Via branch ID matching `buildSipInviteAuth` for `cseq` (used for RFC 3261 §17.1.1.3 non-2xx ACK). -/
def inviteBranchForCseq (callId cseq : UInt32) : UInt32 :=
  let cOff := if cseq > 0 then cseq - 1 else 0
  (callId ^^^ ((cOff &&& 0xFF) <<< 8) ^^^ (cOff &&& 0xFF)) &&& 0xFFFF

/-- Pure RFC 5389 STUN magic cookie (`0x2112A442`). -/
def stunMagicCookie : UInt32 := 0x2112A442

/-- Pure RFC 5389 `XOR-MAPPED-ADDRESS (0x0020)` IPv4 + UDP port decoder. -/
def stunDecodeXorMappedPure (xPort : UInt16) (xIp : UInt32) : UInt32 × UInt16 :=
  (xIp ^^^ stunMagicCookie, xPort ^^^ 0x2112)

/-- Builds a 20-byte RFC 5389 STUN Binding Request UDP payload (`type=0x0001, len=0, cookie=0x2112A442, txId[12]`). -/
def buildStunBindingReq (tx0 tx1 tx2 : UInt32) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 20
  b := (((b.push 0x00).push 0x01).push 0x00).push 0x00
  b := (((b.push 0x21).push 0x12).push 0xA4).push 0x42
  b := (((b.push (tx0 >>> 24).toUInt8).push (tx0 >>> 16).toUInt8).push (tx0 >>> 8).toUInt8).push tx0.toUInt8
  b := (((b.push (tx1 >>> 24).toUInt8).push (tx1 >>> 16).toUInt8).push (tx1 >>> 8).toUInt8).push tx1.toUInt8
  b := (((b.push (tx2 >>> 24).toUInt8).push (tx2 >>> 16).toUInt8).push (tx2 >>> 8).toUInt8).push tx2.toUInt8
  return b

/-- Parses an RFC 5389 STUN Binding Success Response (`type=0x0101`, matching `tx0..tx2`) from UDP payload
    and returns `(publicIpv4Be, mappedUdpPort)` from `XOR-MAPPED-ADDRESS (0x0020)` or `MAPPED-ADDRESS (0x0001)`. -/
def parseStunBindingResp (pay : @& ByteArray) (tx0 tx1 tx2 : UInt32) : Option (UInt32 × UInt16) := Id.run do
  if pay.size < 20 then return none
  let rd16 := fun (o : Nat) => ((pay.get! o).toUInt16 <<< 8) ||| (pay.get! (o + 1)).toUInt16
  let rd32 := fun (o : Nat) =>
    ((pay.get! o).toUInt32 <<< 24) ||| ((pay.get! (o + 1)).toUInt32 <<< 16) |||
    ((pay.get! (o + 2)).toUInt32 <<< 8) ||| (pay.get! (o + 3)).toUInt32
  if rd16 0 != 0x0101 then return none
  let msgLen := (rd16 2).toNat
  if 20 + msgLen > pay.size then return none
  if rd32 4 != stunMagicCookie then return none
  if rd32 8 != tx0 || rd32 12 != tx1 || rd32 16 != tx2 then return none
  let stop := 20 + msgLen
  let mut off : Nat := 20
  let mut fallback : Option (UInt32 × UInt16) := none
  while off + 4 <= stop do
    let atype := rd16 off
    let alen := (rd16 (off + 2)).toNat
    let voff := off + 4
    if voff + alen > stop then break
    if atype == 0x0020 && alen >= 8 && pay.get! (voff + 1) == 0x01 then
      let (ip, pt) := stunDecodeXorMappedPure (rd16 (voff + 2)) (rd32 (voff + 4))
      if ip != 0 && pt != 0 then return some (ip, pt)
    else if atype == 0x0001 && alen >= 8 && pay.get! (voff + 1) == 0x01 then
      let pt := rd16 (voff + 2)
      let ip := rd32 (voff + 4)
      if ip != 0 && pt != 0 then fallback := some (ip, pt)
    let rem4 := alen &&& 3
    let padLen := if rem4 == 0 then alen else alen + (4 - rem4)
    off := voff + padLen
  return fallback

/-- Parsed RFC 3261 dialog metadata extracted from an incoming SIP response Ethernet frame. -/
structure SipRespMeta where
  cseq        : UInt32    := 0
  viaReceived : UInt32    := 0
  toHdr       : ByteArray := ByteArray.emptyWithCapacity 0
  contactUri  : ByteArray := ByteArray.emptyWithCapacity 0
  recordRoute : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

private def byteLower (b : UInt8) : UInt8 :=
  if b >= 0x41 && b <= 0x5A then b + 32 else b

private def startsWithCiBytes (bs : @& ByteArray) (off stop : Nat) (pfx : @& ByteArray) : Bool :=
  if off + pfx.size > stop then false
  else Id.run do
    for i in [:pfx.size] do
      if byteLower (bs.get! (off + i)) != byteLower (pfx.get! i) then
        return false
    return true

private def parseDottedIpv4Bytes (bs : @& ByteArray) (start stop : Nat) : UInt32 := Id.run do
  let mut pos := start
  let mut accIp : UInt32 := 0
  for oct in [:4] do
    let mut val : UInt32 := 0
    let mut digs : Nat := 0
    while pos < stop && digs < 3 do
      let b := bs.get! pos
      if b >= 0x30 && b <= 0x39 then
        val := val * 10 + (b - 0x30).toUInt32
        pos := pos + 1
        digs := digs + 1
      else break
    if digs == 0 || val > 255 then return 0
    accIp := (accIp <<< 8) ||| val
    if oct < 3 then
      if pos >= stop || bs.get! pos != 0x2E then return 0
      pos := pos + 1
  return accIp

private def copyTrimmedHdrBytes (bs : @& ByteArray) (start stop maxCap : Nat) : ByteArray := Id.run do
  let mut s := start
  while s < stop && (bs.get! s == 0x20 || bs.get! s == 0x09) do s := s + 1
  let mut e := stop
  while e > s && (bs.get! (e - 1) == 0x20 || bs.get! (e - 1) == 0x09) do e := e - 1
  let len := if e - s > maxCap then maxCap else e - s
  let mut out := ByteArray.emptyWithCapacity len
  for i in [:len] do
    let b := bs.get! (s + i)
    if b >= 0x20 && b <= 0x7E then out := out.push b
  return out

/-- Parses `CSeq`, `Via: received=`, `To:`, `Contact:` URI, and `Record-Route:` from a SIP response in `eth`. -/
def parseSipRespMeta (eth : @& ByteArray) : SipRespMeta := Id.run do
  if eth.size < 54 then return {}
  let ihl := ((eth.get! 14) &&& 0x0F).toNat * 4
  let udpOff := 14 + ihl
  if ihl < 20 || udpOff + 8 >= eth.size then return {}
  let uLen := (((eth.get! (udpOff + 4)).toNat <<< 8) ||| (eth.get! (udpOff + 5)).toNat)
  let sipStart := udpOff + 8
  let sipStop := if udpOff + uLen <= eth.size then udpOff + uLen else eth.size
  let pCseq := "cseq:".toUTF8
  let pVia  := "via:".toUTF8
  let pTo   := "to:".toUTF8
  let pCont := "contact:".toUTF8
  let pRr   := "record-route:".toUTF8
  let pRec  := "received=".toUTF8
  let mut cseq : UInt32 := 0
  let mut viaRec : UInt32 := 0
  let mut toHdr := ByteArray.emptyWithCapacity 0
  let mut contUri := ByteArray.emptyWithCapacity 0
  let mut rrHdr := ByteArray.emptyWithCapacity 0
  let mut pos := sipStart
  -- Skip status line
  while pos < sipStop && eth.get! pos != 0x0A do pos := pos + 1
  if pos < sipStop then pos := pos + 1
  while pos < sipStop do
    let lineStart := pos
    while pos < sipStop && eth.get! pos != 0x0D && eth.get! pos != 0x0A do pos := pos + 1
    let lineEnd := pos
    if pos < sipStop && eth.get! pos == 0x0D then pos := pos + 1
    if pos < sipStop && eth.get! pos == 0x0A then pos := pos + 1
    if lineEnd == lineStart then break -- end of SIP headers
    if cseq == 0 && startsWithCiBytes eth lineStart lineEnd pCseq then
      let mut q := lineStart + pCseq.size
      while q < lineEnd && (eth.get! q == 0x20 || eth.get! q == 0x09) do q := q + 1
      let mut v : UInt32 := 0
      while q < lineEnd do
        let b := eth.get! q
        if b >= 0x30 && b <= 0x39 then
          v := v * 10 + (b - 0x30).toUInt32
          q := q + 1
        else break
      cseq := v
    else if viaRec == 0 && startsWithCiBytes eth lineStart lineEnd pVia then
      let mut q := lineStart + pVia.size
      while q + pRec.size < lineEnd do
        if startsWithCiBytes eth q lineEnd pRec then
          let ip := parseDottedIpv4Bytes eth (q + pRec.size) lineEnd
          if ip != 0 then
            viaRec := ip
            break
        q := q + 1
    else if toHdr.size == 0 && startsWithCiBytes eth lineStart lineEnd pTo then
      toHdr := copyTrimmedHdrBytes eth (lineStart + pTo.size) lineEnd 192
    else if contUri.size == 0 && startsWithCiBytes eth lineStart lineEnd pCont then
      let mut s := lineStart + pCont.size
      let mut e := lineEnd
      let mut lt : Nat := lineEnd
      for k in [s : lineEnd] do
        if eth.get! k == 0x3C then lt := k; break -- '<'
      if lt < lineEnd then
        s := lt + 1
        for k in [s : lineEnd] do
          if eth.get! k == 0x3E then e := k; break -- '>'
      else
        while s < e && (eth.get! s == 0x20 || eth.get! s == 0x09) do s := s + 1
        for k in [s : e] do
          let b := eth.get! k
          if b == 0x3B || b == 0x20 || b == 0x09 then e := k; break
      contUri := copyTrimmedHdrBytes eth s e 128
    else if rrHdr.size == 0 && startsWithCiBytes eth lineStart lineEnd pRr then
      rrHdr := copyTrimmedHdrBytes eth (lineStart + pRr.size) lineEnd 192
  return { cseq := cseq, viaReceived := viaRec, toHdr := toHdr, contactUri := contUri, recordRoute := rrHdr }

private def txWriteCleanBytes (off : UInt64) (bs : @& ByteArray) (maxCap : Nat) : BaseIO UInt64 := do
  let n := if bs.size > maxCap then maxCap else bs.size
  let mut p := off
  for i in [:n] do
    let b := bs.get! i
    if b >= 0x20 && b <= 0x7E then
      txByte p b.toUInt64
      p := p + 1
  return p

/-- Builds an RFC 3261 compliant `ACK` (`isBye = false`) or `BYE` (`isBye = true`) in `tx_buf`,
    using exact `reqUri` (`Contact:` or `sip:<num>@<dom>`), exact `Via` branch (matching `INVITE`
    for 407 non-2xx ACK, fresh for 2xx ACK / BYE), optional `Route:`, exact `From:` (`fromUser@dom`),
    and exact `To:` (preserving the server's `;tag=...`). Returns total Ethernet frame length. -/
def buildSipDialogReq
    (isBye : Bool) (srcMacHi16 srcMacLo32 dstMacHi16 dstMacLo32 srcIp32 dstIp32 dstPort32 callId32 cseq32 branchHex16 : UInt32)
    (reqUri fromUser dom toHdr routeHdr : @& ByteArray) : BaseIO UInt64 := do
  let sip := srcIp32.toUInt64; let dip := dstIp32.toUInt64
  let dport := normalizeSipPort dstPort32.toUInt64
  let cid := callId32.toUInt64; let csq := cseq32.toUInt64
  let br := branchHex16.toUInt64 &&& 0xFFFF
  if reqUri.size == 0 || toHdr.size == 0 then return 0
  let mut p : UInt64 := ethIpUdpLen
  if isBye then
    txByte p 0x42; txByte (p+1) 0x59; txByte (p+2) 0x45; txByte (p+3) 0x20 -- "BYE "
  else
    txByte p 0x41; txByte (p+1) 0x43; txByte (p+2) 0x4B; txByte (p+3) 0x20 -- "ACK "
  p ← txWriteCleanBytes (p + 4) reqUri 128
  p ← txWriteSip20Crlf p
  p ← txWriteViaLine p sip br
  if routeHdr.size > 0 then
    -- "Route: <routeHdr>\r\n"
    txByte p 0x52; txByte (p+1) 0x6F; txByte (p+2) 0x75; txByte (p+3) 0x74; txByte (p+4) 0x65
    txByte (p+5) 0x3A; txByte (p+6) 0x20
    p ← txWriteCleanBytes (p + 7) routeHdr 192
    p ← txWriteCrlf p
  -- "From: <sip:<fromUser>@<dom|ip>[:<port>]>;tag=<cidLo16>\r\n"
  txByte p 0x46; txByte (p+1) 0x72; txByte (p+2) 0x6F; txByte (p+3) 0x6D
  txByte (p+4) 0x3A; txByte (p+5) 0x20; txByte (p+6) 0x3C
  p ← txWriteSipColon (p + 7)
  if fromUser.size > 0 then
    -- Support "authUser|callerId" split format used by Twilio trunks
    let mut pipeIdx := fromUser.size
    for i in [:fromUser.size] do
      if fromUser.get! i == 0x7C then pipeIdx := i; break
    if pipeIdx + 1 < fromUser.size then
      for i in [pipeIdx + 1 : fromUser.size] do
        let b := fromUser.get! i
        if isValidSipUserChar b.toUInt64 then txByte p b.toUInt64; p := p + 1
    else
      for i in [:pipeIdx] do
        let b := fromUser.get! i
        if isValidSipUserChar b.toUInt64 then txByte p b.toUInt64; p := p + 1
  else
    txByte p 0x73; p := p + 1
  txByte p 0x40; p := p + 1
  if dom.size > 0 then
    p ← txWriteCleanBytes p dom 64
  else
    p ← txWriteIpDotted p dip
  p ← txWriteDstPortIfCustom p dport
  txByte p 0x3E; txByte (p+1) 0x3B; txByte (p+2) 0x74; txByte (p+3) 0x61; txByte (p+4) 0x67; txByte (p+5) 0x3D
  p ← txWriteHex16 (p + 6) (cid &&& 0xFFFF)
  p ← txWriteCrlf p
  -- "To: <toHdr>\r\n"
  txByte p 0x54; txByte (p+1) 0x6F; txByte (p+2) 0x3A; txByte (p+3) 0x20
  p ← txWriteCleanBytes (p + 4) toHdr 192
  p ← txWriteCrlf p
  p ← txWriteCallIdLine p sip cid
  -- "CSeq: <cseq> (ACK|BYE)\r\n"
  txByte p 0x43; txByte (p+1) 0x53; txByte (p+2) 0x65; txByte (p+3) 0x71; txByte (p+4) 0x3A; txByte (p+5) 0x20
  p ← txWriteDecU16 (p + 6) csq
  txByte p 0x20; p := p + 1
  if isBye then
    txByte p 0x42; txByte (p+1) 0x59; txByte (p+2) 0x45; p := p + 3
  else
    txByte p 0x41; txByte (p+1) 0x43; txByte (p+2) 0x4B; p := p + 3
  p ← txWriteCrlf p
  p ← txWriteMaxForwards p
  -- "Content-Length: 0\r\n\r\n"
  txByte p 0x43; txByte (p+1) 0x6F; txByte (p+2) 0x6E; txByte (p+3) 0x74; txByte (p+4) 0x65
  txByte (p+5) 0x6E; txByte (p+6) 0x74; txByte (p+7) 0x2D; txByte (p+8) 0x4C; txByte (p+9) 0x65
  txByte (p+10) 0x6E; txByte (p+11) 0x67; txByte (p+12) 0x74; txByte (p+13) 0x68
  txByte (p+14) 0x3A; txByte (p+15) 0x20; txByte (p+16) 0x30
  p ← txWriteCrlf (p + 17)
  p ← txWriteCrlf p
  if p > sipTxFrameMax then return 0
  finalizeEthIpv4Udp
    srcMacHi16.toUInt64 srcMacLo32.toUInt64 dstMacHi16.toUInt64 dstMacLo32.toUInt64
    sip dip sipPortDefault dport br p

/-- Proof 10: RFC 5389 STUN XOR-MAPPED-ADDRESS decoding, `decU16LenPure`, custom SDP length,
    and RFC 3261 `inviteBranchForCseq` invariants. -/
theorem stun_and_sdp_len_verified :
    let (ip, pt) := stunDecodeXorMappedPure (53766 ^^^ 0x2112) (0xCB00712A ^^^ stunMagicCookie)
    ip == 0xCB00712A && pt == 53766 &&
    decU16LenPure 5062 == 4 && decU16LenPure 53766 == 5 &&
    sdpBodyLenForPure 0xC0A8025E 5062 == sdpBodyLenPure 0xC0A8025E &&
    sdpBodyLenForPure 0xC0A8025E 53766 == sdpBodyLenPure 0xC0A8025E + 1 &&
    inviteBranchForCseq 0x5110CA01 1 == 0xCA01 &&
    inviteBranchForCseq 0x5110CA01 2 == (0xCA01 ^^^ 0x0101) := by
  decide

/-- Stages `num/user/dom/pass/realm/nonce` into `rx_buf[0..303]` and returns `lens64` for `buildSipRegister`/`buildSipInviteAuth`. -/
def stageAuthFields (num user dom pass realm nonce : @& ByteArray)
    (isProxy doAuth : Bool) (useQopAuth : Bool := false) : BaseIO UInt64 := do
  let rxPa ← rxBufBaseRef.get
  SiloEl2.Hal.memzero rxPa 320
  let wrClamped := fun (off : UInt64) (bs : @& ByteArray) (cap : Nat) => do
    let n := if bs.size <= cap then bs.size else cap
    if n > 0 then SiloEl2.Hal.writeBytes (rxPa + off) bs 0 n.toUInt32
    pure n.toUInt64
  let nLen ← wrClamped sipRxNumOff num sipRxNumMax.toNat
  let uLen ← wrClamped sipRxUserOff user sipRxUserMax.toNat
  let dLen ← wrClamped sipRxDomOff dom sipRxDomMax.toNat
  let pLen ← wrClamped sipRxPassOff pass sipRxPassMax.toNat
  let rLen ← wrClamped sipRxRealmOff realm sipRxRealmMax.toNat
  let ncLen ← wrClamped sipRxNonceOff nonce sipRxNonceMax.toNat
  let pFlag : UInt64 := if isProxy then ((1 : UInt64) <<< 48) else 0
  let aFlag : UInt64 := if doAuth && rLen > 0 && ncLen > 0 then ((1 : UInt64) <<< 49) else 0
  let qFlag : UInt64 := if useQopAuth then ((1 : UInt64) <<< 50) else 0
  return nLen ||| (uLen <<< 8) ||| (dLen <<< 16) ||| (pLen <<< 24) |||
    (rLen <<< 32) ||| (ncLen <<< 40) ||| pFlag ||| aFlag ||| qFlag

def zeroStageRx : BaseIO Unit := do
  SiloEl2.Hal.memzero (← rxBufBaseRef.get) 320

def readChallengeRealmNonce (chalRes : UInt64) : BaseIO (ByteArray × ByteArray) := do
  let txPa ← txBufBaseRef.get
  let rLen := (chalRes &&& 0xFF).toUInt32
  let ncLen := ((chalRes >>> 8) &&& 0xFF).toUInt32
  let r ← if rLen > 0 && rLen <= 64 then SiloEl2.Hal.readBytes txPa rLen else pure (ByteArray.emptyWithCapacity 0)
  let n ← if ncLen > 0 && ncLen <= 64 then SiloEl2.Hal.readBytes (txPa + 64) ncLen else pure (ByteArray.emptyWithCapacity 0)
  return (r, n)

/-- Reads built SIP payload `[42..flen-1]` from `tx_buf`, optionally rewriting `"SIP/2.0/UDP "` -> `"SIP/2.0/TLS "`. -/
def readBuiltSipPayload (flen : UInt64) (useTlsVia : Bool) : BaseIO ByteArray := do
  if flen <= ethIpUdpLen then return ByteArray.emptyWithCapacity 0
  let payLen := (flen - ethIpUdpLen).toNat
  let txPa ← txBufBaseRef.get
  let mut out ← SiloEl2.Hal.readBytes (txPa + ethIpUdpLen) payLen.toUInt32
  if useTlsVia && out.size >= 16 then
    for i in [0 : out.size - 12] do
      if out.get! i == 0x53 && out.get! (i + 1) == 0x49 && out.get! (i + 2) == 0x50 &&
         out.get! (i + 3) == 0x2F && out.get! (i + 4) == 0x32 && out.get! (i + 5) == 0x2E &&
         out.get! (i + 6) == 0x30 && out.get! (i + 7) == 0x2F && out.get! (i + 8) == 0x55 &&
         out.get! (i + 9) == 0x44 && out.get! (i + 10) == 0x50 && out.get! (i + 11) == 0x20 then
        out := ((out.set! (i + 8) 0x54).set! (i + 9) 0x4C).set! (i + 10) 0x53 -- "TLS"
  return out

/-- Wraps a raw SIP payload (e.g. from TLS 1.3 stream) in a valid 42-byte IPv4/UDP header inside `rx_buf`. -/
def stageSyntheticSipRx (srcIp dstIp : UInt32) (srcPort : UInt16) (pay : @& ByteArray) : BaseIO UInt32 := do
  let payN := if pay.size <= 1450 then pay.size else 1450
  let totalLen : UInt64 := ethIpUdpLen + payN.toUInt64
  let rxPa ← rxBufBaseRef.get
  SiloEl2.Hal.memzero rxPa ethIpUdpLen
  SiloEl2.Hal.wr8 (rxPa + 12) 0x08
  SiloEl2.Hal.wr8 (rxPa + 13) 0x00
  let ipTotal := totalLen - ethHdrLen
  SiloEl2.Hal.wr8 (rxPa + 14) 0x45
  SiloEl2.Hal.wr8 (rxPa + 16) ((ipTotal >>> 8).toUInt8)
  SiloEl2.Hal.wr8 (rxPa + 17) ipTotal.toUInt8
  SiloEl2.Hal.wr8 (rxPa + 19) 1
  SiloEl2.Hal.wr8 (rxPa + 20) 0x40
  SiloEl2.Hal.wr8 (rxPa + 22) 64
  SiloEl2.Hal.wr8 (rxPa + 23) 17
  SiloEl2.Hal.wr8 (rxPa + 26) (srcIp >>> 24).toUInt8
  SiloEl2.Hal.wr8 (rxPa + 27) (srcIp >>> 16).toUInt8
  SiloEl2.Hal.wr8 (rxPa + 28) (srcIp >>> 8).toUInt8
  SiloEl2.Hal.wr8 (rxPa + 29) srcIp.toUInt8
  SiloEl2.Hal.wr8 (rxPa + 30) (dstIp >>> 24).toUInt8
  SiloEl2.Hal.wr8 (rxPa + 31) (dstIp >>> 16).toUInt8
  SiloEl2.Hal.wr8 (rxPa + 32) (dstIp >>> 8).toUInt8
  SiloEl2.Hal.wr8 (rxPa + 33) dstIp.toUInt8
  let ipCsum := ipv4HdrCsumPure ipTotal 1 0x4000 64 17 srcIp.toUInt64 dstIp.toUInt64
  SiloEl2.Hal.wr8 (rxPa + 24) ((ipCsum >>> 8).toUInt8)
  SiloEl2.Hal.wr8 (rxPa + 25) ipCsum.toUInt8
  let udpLen := totalLen - 34
  let sp := if srcPort == 0 then sipPortDefault else srcPort.toUInt64
  SiloEl2.Hal.wr8 (rxPa + 34) (sp >>> 8).toUInt8
  SiloEl2.Hal.wr8 (rxPa + 35) sp.toUInt8
  SiloEl2.Hal.wr8 (rxPa + 36) 0x13
  SiloEl2.Hal.wr8 (rxPa + 37) 0xC4
  SiloEl2.Hal.wr8 (rxPa + 38) ((udpLen >>> 8).toUInt8)
  SiloEl2.Hal.wr8 (rxPa + 39) udpLen.toUInt8
  SiloEl2.Hal.writeBytes (rxPa + ethIpUdpLen) pay 0 payN.toUInt32
  return totalLen.toUInt32

def selfTestSip (scratchBase : UInt64) : BaseIO Bool := do
  let rxPa := scratchBase + 0x6200
  let txPa := scratchBase + 0x6A00
  SiloEl2.Hal.memzero rxPa 2048
  SiloEl2.Hal.memzero txPa 2048
  setBufBases rxPa txPa

  -- 1. ITU-T G.711 u-law encode/decode round-trip
  let u0 := ulawEncodePure 0
  let uPos := ulawEncodePure 8192
  let dPos := ulawDecodePure uPos
  let ulawOk := u0 == ulawSilence && ulawDecodePure u0 == 0 && ulawEncodePure dPos == uPos

  -- 2. SIP REGISTER builder
  let regLen ← buildSipRegister 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF 0xC0A8025E 0xC0A80201 5060 0x51100001 1 120 0
  let regDstPort := ((← txReadU16BE 36) : UInt64)
  let regOk := regLen >= 80 && regLen <= 1420 && regDstPort == 5060

  -- 3. SIP INVITE builder ("100" staged in rxBuf[0..2])
  SiloEl2.Hal.wr8 rxPa 0x31
  SiloEl2.Hal.wr8 (rxPa + 1) 0x30
  SiloEl2.Hal.wr8 (rxPa + 2) 0x30
  let invLen ← buildSipInvitePort 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF 0xC0A8025E 0xC0A80201 5060 0x51100002 1 3
  let invOk := invLen >= 100 && invLen <= 1420

  -- 4. RTP PCMU build -> copy TX->RX -> parseRtpPcmu
  let rtpLen ← buildRtpPcmu 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF 0xC0A8025E 0xC0A80201 5062 0x1234 160 0x5110CAFE 1
  SiloEl2.Hal.memmove rxPa txPa rtpLen
  let rtpRes ← parseRtpPcmu rtpLen.toUInt32 5062
  let rtpOk := rtpLen == 214 && (rtpRes >>> 63) == 1 && ((rtpRes >>> 16) &&& 0xFFFF) == 0x1234

  -- 5. Synthetic incoming INVITE -> parseSipIncoming -> 180 & 200 replies
  let sipPay : String :=
    "INVITE sip:s@192.168.2.94:5060 SIP/2.0\r\n" ++
    "Via: SIP/2.0/UDP 192.168.2.1:5060;branch=z9hG4bKtest1\r\n" ++
    "From: <sip:15551234567@192.168.2.1>;tag=t1\r\n" ++
    "To: <sip:s@192.168.2.94>\r\n" ++
    "Call-ID: cid-test-1\r\n" ++
    "CSeq: 1 INVITE\r\n" ++
    "Content-Type: application/sdp\r\n" ++
    "Content-Length: 42\r\n\r\n" ++
    "v=0\r\nm=audio 5062 RTP/AVP 0\r\na=rtpmap:0\r\n"
  let payBytes := sipPay.toUTF8
  let totalLen : UInt64 := 42 + payBytes.size.toUInt64
  SiloEl2.Hal.memzero rxPa 2048
  -- Eth: ethertype 0x0800
  SiloEl2.Hal.wr8 (rxPa + 12) 0x08
  SiloEl2.Hal.wr8 (rxPa + 13) 0x00
  -- IPv4: 20 B, proto UDP (17), src 192.168.2.1 -> dst 192.168.2.94
  let ipTotal := totalLen - 14
  SiloEl2.Hal.wr8 (rxPa + 14) 0x45
  SiloEl2.Hal.wr8 (rxPa + 16) ((ipTotal >>> 8).toUInt8)
  SiloEl2.Hal.wr8 (rxPa + 17) (ipTotal.toUInt8)
  SiloEl2.Hal.wr8 (rxPa + 19) 1
  SiloEl2.Hal.wr8 (rxPa + 20) 0x40
  SiloEl2.Hal.wr8 (rxPa + 22) 64
  SiloEl2.Hal.wr8 (rxPa + 23) 17
  SiloEl2.Hal.wr8 (rxPa + 26) 192; SiloEl2.Hal.wr8 (rxPa + 27) 168; SiloEl2.Hal.wr8 (rxPa + 28) 2; SiloEl2.Hal.wr8 (rxPa + 29) 1
  SiloEl2.Hal.wr8 (rxPa + 30) 192; SiloEl2.Hal.wr8 (rxPa + 31) 168; SiloEl2.Hal.wr8 (rxPa + 32) 2; SiloEl2.Hal.wr8 (rxPa + 33) 94
  let ipCsum := ipv4HdrCsumPure ipTotal 1 0x4000 64 17 0xC0A80201 0xC0A8025E
  SiloEl2.Hal.wr8 (rxPa + 24) ((ipCsum >>> 8).toUInt8)
  SiloEl2.Hal.wr8 (rxPa + 25) (ipCsum.toUInt8)
  -- UDP: 5060 -> 5060, checksum=0 (allowed by parser when 0)
  let udpLen := totalLen - 34
  SiloEl2.Hal.wr8 (rxPa + 34) 0x13; SiloEl2.Hal.wr8 (rxPa + 35) 0xC4
  SiloEl2.Hal.wr8 (rxPa + 36) 0x13; SiloEl2.Hal.wr8 (rxPa + 37) 0xC4
  SiloEl2.Hal.wr8 (rxPa + 38) ((udpLen >>> 8).toUInt8)
  SiloEl2.Hal.wr8 (rxPa + 39) (udpLen.toUInt8)
  SiloEl2.Hal.writeBytes (rxPa + 42) payBytes 0 payBytes.size.toUInt32
  let inc ← parseSipIncoming totalLen.toUInt32
  let incOk := (inc >>> 63) == 1 && ((inc >>> 56) &&& 0x7F) == sipIncMethodInvite &&
               ((inc >>> 16) &&& 0xFFFF) == 5062
  let rep180 ← buildSipIncomingReply 180 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF 0xC0A8025E 0xC0A80201 5060 7
  let rep200 ← buildSipIncomingReply 200 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF 0xC0A8025E 0xC0A80201 5060 7
  -- Verify `buildSipIncomingReply 200` honors `setSdpMediaEndpoint` (STUN public IP + mapped port in 200 OK SDP)
  setSdpMediaEndpoint 0xCB00712A 53766
  let rep200Stun ← buildSipIncomingReply 200 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF 0x0A00020F 0xC633640A 5060 7
  setSdpMediaEndpoint 0 0
  SiloEl2.Hal.memmove rxPa txPa rep200Stun
  let stun200Ip ← parseSdpConnIp rep200Stun.toUInt32
  let stun200Sr ← parseSipResponse rep200Stun.toUInt32 0
  let repOk := rep180 >= 80 && rep200 >= 150 && rep200Stun >= 150 &&
               stun200Ip == 0xCB00712A && (stun200Sr >>> 63) == 1 &&
               ((stun200Sr >>> 32) &&& 0xFFFF) == 200 && (stun200Sr &&& 0xFFFF) == 53766

  -- 6. RFC 2617 401 Digest Auth challenge -> authenticated REGISTER & INVITE + SIP-over-TLS payload rewrite
  let chalPay := (
    "SIP/2.0 401 Unauthorized\r\n" ++
    "Call-ID: 51100001@192.0.2.10\r\n" ++
    "CSeq: 1 REGISTER\r\n" ++
    "WWW-Authenticate: Digest realm=\"sip.example.org\", nonce=\"abcd1234efgh\"\r\n" ++
    "Content-Length: 0\r\n\r\n"
  ).toUTF8
  let synLen ← stageSyntheticSipRx 0x34010203 0xC000020A 5061 chalPay
  setExpectedSipPort 5061
  let chalRes ← parseAuthChallenge synLen
  let (rlm, nnc) ← readChallengeRealmNonce chalRes
  let lens ← stageAuthFields "15551234567".toUTF8 "testuser".toUTF8 "sip.example.org".toUTF8 "secretpw".toUTF8 rlm nnc false true
  let authRegLen ← buildSipRegister 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF 0xC000020A 0x34010203 5061 0x51100001 2 120 lens
  let tlsPay ← readBuiltSipPayload authRegLen true
  let authInvLen ← buildSipInviteAuth 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF 0xC000020A 0x34010203 5061 0x51100003 2 lens
  zeroStageRx
  setExpectedSipPort 5060
  let authOk := (chalRes >>> 63) == 1 && rlm.size == 15 && nnc.size == 12 &&
                authRegLen > 160 && authInvLen > 180 && tlsPay.size > 120

  -- 7. RFC 5389 STUN Binding Req/Resp + RFC 3261 parseSipRespMeta & buildSipDialogReq
  let sReq := buildStunBindingReq 0x11223344 0x55667788 0x99AABBCC
  let xPort : UInt16 := 53766 ^^^ 0x2112
  let xIp : UInt32 := 0xCB00712A ^^^ stunMagicCookie
  let sResp := ByteArray.mk #[
    0x01, 0x01, 0x00, 0x0C, 0x21, 0x12, 0xA4, 0x42,
    0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xAA, 0xBB, 0xCC,
    0x00, 0x20, 0x00, 0x08, 0x00, 0x01, (xPort >>> 8).toUInt8, xPort.toUInt8,
    (xIp >>> 24).toUInt8, (xIp >>> 16).toUInt8, (xIp >>> 8).toUInt8, xIp.toUInt8
  ]
  let stunOk := sReq.size == 20 &&
    (match parseStunBindingResp sResp 0x11223344 0x55667788 0x99AABBCC with
     | some (ip, pt) => ip == 0xCB00712A && pt == 53766
     | none => false)
  let r200Pay := (
    "SIP/2.0 200 OK\r\n" ++
    "Via: SIP/2.0/UDP 192.0.0.2:5060;received=203.0.113.42;rport=5060;branch=z9hG4bKca01\r\n" ++
    "Record-Route: <sip:54.172.60.0;lr>\r\n" ++
    "To: <sip:+13034997111@ex.pstn.twilio.com>;tag=srvtag99\r\n" ++
    "Contact: <sip:172.18.1.2:5060>\r\n" ++
    "CSeq: 2 INVITE\r\n" ++
    "Content-Length: 0\r\n\r\n"
  ).toUTF8
  let syn200Len ← stageSyntheticSipRx 0x36AC3C00 0xC0000002 5060 r200Pay
  let syn200Eth ← SiloEl2.Hal.readBytes rxPa syn200Len
  let meta200 := parseSipRespMeta syn200Eth
  let dlgAckLen ← buildSipDialogReq false 0x0090 0x4C12D001 0xAABB 0xCCDDEEFF
    0xC0000002 0x36AC3C00 5060 0x5110CA01 2 0xAC20
    meta200.contactUri "u|+15551234567".toUTF8 "ex.pstn.twilio.com".toUTF8 meta200.toHdr meta200.recordRoute
  let dlgOk := meta200.cseq == 2 && meta200.viaReceived == 0xCB00712A &&
    meta200.toHdr.size > 20 && meta200.contactUri.size > 10 && meta200.recordRoute.size > 10 &&
    dlgAckLen > 120

  setBufBases 0x844A0000 0x844A1000
  let ok := ulawOk && regOk && invOk && rtpOk && incOk && repOk && authOk && stunOk && dlgOk
  SiloEl2.Console.puts scratchBase "QEMU SipPhone   : "
  if ok then SiloEl2.Console.println scratchBase "PASS (uLaw/REG/INV/RTP/INC)"
  else
    SiloEl2.Console.puts scratchBase "FAIL u="
    SiloEl2.Console.putDec scratchBase (if ulawOk then 1 else 0)
    SiloEl2.Console.puts scratchBase " reg="
    SiloEl2.Console.putDec scratchBase (if regOk then 1 else 0)
    SiloEl2.Console.puts scratchBase " inv="
    SiloEl2.Console.putDec scratchBase (if invOk then 1 else 0)
    SiloEl2.Console.puts scratchBase " rtp="
    SiloEl2.Console.putDec scratchBase (if rtpOk then 1 else 0)
    SiloEl2.Console.puts scratchBase " inc="
    SiloEl2.Console.putHex64 scratchBase inc
    SiloEl2.Console.puts scratchBase " rep="
    SiloEl2.Console.putDec scratchBase (if repOk then 1 else 0)
    SiloEl2.Console.println scratchBase ""
  return ok

end SipPhone

end SiloEl2
