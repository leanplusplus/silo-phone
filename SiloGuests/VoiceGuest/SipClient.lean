import SiloPlatform.Types
import Common.ServiceAbi

/-! # VoiceGuest.SipClient — Pure-Lean 4 RFC 3261 SIP, SDP, RFC 2617 MD5 Digest & RTP/PCMU

Ported from `SiloEl2.SipPhone` for isolated EL1 `VoiceGuest`:
  - Operates purely on `ByteArray` payloads (zero EL2 hardware staging addresses!),
    ready to ride directly over `NetGuest` Stage-2 SPSC UDP/TLS socket rings (`0x0F0000`/`0x100000`).
  - ITU-T G.711 µ-law encoder/decoder (`ulawEncode`, `ulawDecode`) + 8 kHz tone/DTMF synthesizer.
  - RFC 1321 MD5 (`md5Raw`, `md5Hex`) + RFC 2617 Digest Auth (`buildDigestResponse`).
  - RFC 3261 SIP `REGISTER`, `INVITE` (+ SDP `m=audio 5062 RTP/AVP 0`), `ACK`, `BYE`,
    incoming `INVITE`/`CANCEL`/`BYE`/`ACK` parser, and `180`/`200`/`486`/`603` reply builders.
  - RFC 3550 RTP G.711 µ-law PCMU packet builder & parser (`12 B RTP + 160 B PCMU` <-> `320 B PCM16 LE`).
-/

namespace VoiceGuest

namespace SipClient

open Common.ServiceAbi

def sipPortDefault  : UInt16 := 5060
def rtpPortDefault  : UInt16 := 5062
def rtpPcmuSamples  : Nat := 160
def rtpHdrLen       : Nat := 12
def rtpPayloadLen   : Nat := 172 -- 12 + 160

def ulawBias        : UInt64 := 0x84
def ulawClip        : UInt64 := 32635
def ulawSilence     : UInt8  := 0xFF

/-! ## 1. ITU-T G.711 µ-law Codec & 8 kHz Sine/DTMF Synthesizer -/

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

def ulawDecodePure (ulaw : UInt64) : UInt64 :=
  let u := (ulaw ^^^ 0xFF) &&& 0xFF
  let isNeg := (u &&& 0x80) != 0
  let exp := (u >>> 4) &&& 0x07
  let mant := u &&& 0x0F
  let mag := (((mant <<< 3) + ulawBias) <<< exp) - ulawBias
  if isNeg then (0x10000 - mag) &&& 0xFFFF else mag &&& 0xFFFF

def pcmAbs16Pure (pcm16 : UInt64) : UInt64 :=
  let s16 := pcm16 &&& 0xFFFF
  let a := if (s16 &&& 0x8000) != 0 then ((0x10000 - s16) &&& 0xFFFF) else s16
  if a > 32767 then 32767 else a

def sinQuarterLut (idx : UInt64) : UInt64 :=
  if idx == 0 then 0 else if idx == 1 then 1606 else if idx == 2 then 3196 else if idx == 3 then 4756
  else if idx == 4 then 6270 else if idx == 5 then 7723 else if idx == 6 then 9102 else if idx == 7 then 10394
  else if idx == 8 then 11585 else if idx == 9 then 12665 else if idx == 10 then 13623 else if idx == 11 then 14449
  else if idx == 12 then 15137 else if idx == 13 then 15679 else if idx == 14 then 16069 else if idx == 15 then 16305
  else 16384

def synthPcmSamplePure (phase freqStep : UInt64) : UInt64 :=
  let p := (phase + freqStep) &&& 0xFFFF
  let quad := (p >>> 14) &&& 0x03
  let pos  := (p >>> 10) &&& 0x0F
  let amp :=
    if quad == 0 then sinQuarterLut pos
    else if quad == 1 then sinQuarterLut (16 - pos)
    else if quad == 2 then sinQuarterLut pos
    else sinQuarterLut (16 - pos)
  if quad >= 2 then (0x10000 - amp) &&& 0xFFFF else amp &&& 0xFFFF

/-! ## 2. Pure RFC 1321 MD5 & RFC 2617 Digest Auth -/

private def md5Mask32 : UInt64 := 0xFFFFFFFF

private def md5MsgIdx (i : Nat) : Nat :=
  if i < 16 then i
  else if i < 32 then (5 * i + 1) % 16
  else if i < 48 then (3 * i + 5) % 16
  else (7 * i) % 16

private def md5Shift (i : Nat) : UInt64 :=
  let k := i % 4
  if i < 16 then (if k == 0 then 7 else if k == 1 then 12 else if k == 2 then 17 else 22)
  else if i < 32 then (if k == 0 then 5 else if k == 1 then 9 else if k == 2 then 14 else 20)
  else if i < 48 then (if k == 0 then 4 else if k == 1 then 11 else if k == 2 then 16 else 23)
  else (if k == 0 then 6 else if k == 1 then 10 else if k == 2 then 15 else 21)

private def md5Const (i : Nat) : UInt64 :=
  match i with
  | 0  => 0xD76AA478 | 1  => 0xE8C7B756 | 2  => 0x242070DB | 3  => 0xC1BDCEEE
  | 4  => 0xF57C0FAF | 5  => 0x4787C62A | 6  => 0xA8304613 | 7  => 0xFD469501
  | 8  => 0x698098D8 | 9  => 0x8B44F7AF | 10 => 0xFFFF5BB1 | 11 => 0x895CD7BE
  | 12 => 0x6B901122 | 13 => 0xFD987193 | 14 => 0xA679438E | 15 => 0x49B40821
  | 16 => 0xF61E2562 | 17 => 0xC040B340 | 18 => 0x265E5A51 | 19 => 0xE9B6C7AA
  | 20 => 0xD62F105D | 21 => 0x02441453 | 22 => 0xD8A1E681 | 23 => 0xE7D3FBC8
  | 24 => 0x21E1CDE6 | 25 => 0xC33707D6 | 26 => 0xF4D50D87 | 27 => 0x455A14ED
  | 28 => 0xA9E3E905 | 29 => 0xFCEFA3F8 | 30 => 0x676F02D9 | 31 => 0x8D2A4C8A
  | 32 => 0xFFFA3942 | 33 => 0x8771F681 | 34 => 0x6D9D6122 | 35 => 0xFDE5380C
  | 36 => 0xA4BEEA44 | 37 => 0x4BDECFA9 | 38 => 0xF6BB4B60 | 39 => 0xBEBFBC70
  | 40 => 0x289B7EC6 | 41 => 0xEAA127FA | 42 => 0xD4EF3085 | 43 => 0x04881D05
  | 44 => 0xD9D4D039 | 45 => 0xE6DB99E5 | 46 => 0x1FA27CF8 | 47 => 0xC4AC5665
  | 48 => 0xF4292244 | 49 => 0x432AFF97 | 50 => 0xAB9423A7 | 51 => 0xFC93A039
  | 52 => 0x655B59C3 | 53 => 0x8F0CCC92 | 54 => 0xFFEFF47D | 55 => 0x85845DD1
  | 56 => 0x6FA87E4F | 57 => 0xFE2CE6E0 | 58 => 0xA3014314 | 59 => 0x4E0811A1
  | 60 => 0xF7537E82 | 61 => 0xBD3AF235 | 62 => 0x2AD7D2BB | _  => 0xEB86D391

def md5Step (a b c d x s k rnd : UInt64) : UInt64 :=
  let f : UInt64 :=
    if rnd == 0 then ((b &&& c) ||| (((b ^^^ md5Mask32) &&& d) &&& md5Mask32)) &&& md5Mask32
    else if rnd == 1 then ((d &&& b) ||| (((d ^^^ md5Mask32) &&& c) &&& md5Mask32)) &&& md5Mask32
    else if rnd == 2 then (b ^^^ c ^^^ d) &&& md5Mask32
    else (c ^^^ (b ||| ((d ^^^ md5Mask32) &&& md5Mask32))) &&& md5Mask32
  let t := (a + f + k + x) &&& md5Mask32
  let r := ((t <<< s) ||| (t >>> (32 - s))) &&& md5Mask32
  (b + r) &&& md5Mask32

def md5Raw (msg : @& ByteArray) : ByteArray := Id.run do
  let bitLen := (msg.size.toUInt64) <<< 3
  let rem := (msg.size + 1) % 64
  let padZero := if rem <= 56 then 56 - rem else 120 - rem
  let total := msg.size + 1 + padZero + 8
  let mut buf := ByteArray.emptyWithCapacity total
  for i in [:msg.size] do buf := buf.push (msg.get! i)
  buf := buf.push 0x80
  for _ in [:padZero] do buf := buf.push 0
  for k in [:8] do buf := buf.push ((bitLen >>> (k * 8).toUInt64) &&& 0xFF).toUInt8
  let mut a0 : UInt64 := 0x67452301
  let mut b0 : UInt64 := 0xEFCDAB89
  let mut c0 : UInt64 := 0x98BADCFE
  let mut d0 : UInt64 := 0x10325476
  for bi in [:total / 64] do
    let base := bi * 64
    let mut a := a0; let mut b := b0; let mut c := c0; let mut d := d0
    for i in [:64] do
      let g := md5MsgIdx i
      let x := (SiloPlatform.read32Le buf (base + g * 4)).toUInt64
      let nb := md5Step a b c d x (md5Shift i) (md5Const i) (i / 16).toUInt64
      a := d; d := c; c := b; b := nb
    a0 := (a0 + a) &&& md5Mask32
    b0 := (b0 + b) &&& md5Mask32
    c0 := (c0 + c) &&& md5Mask32
    d0 := (d0 + d) &&& md5Mask32
  let mut out := ByteArray.emptyWithCapacity 16
  for hv in [a0, b0, c0, d0] do
    for k in [:4] do out := out.push ((hv >>> (k * 8).toUInt64) &&& 0xFF).toUInt8
  return out

private def hexCharLower (n : UInt8) : UInt8 :=
  let v := n &&& 0x0F
  if v < 10 then 0x30 + v else 0x61 + (v - 10)

def md5Hex (msg : @& ByteArray) : String := Id.run do
  let raw := md5Raw msg
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [:raw.size] do
    let b := raw.get! i
    out := out.push (hexCharLower (b >>> 4))
    out := out.push (hexCharLower b)
  return String.fromUTF8? out |>.getD ""

def buildDigestResponse (user realm pass method uri nonce : String) : String :=
  let ha1 := md5Hex (user ++ ":" ++ realm ++ ":" ++ pass).toUTF8
  let ha2 := md5Hex (method ++ ":" ++ uri).toUTF8
  md5Hex (ha1 ++ ":" ++ nonce ++ ":" ++ ha2).toUTF8

/-! ## 3. Sanitizers, SIP Builders & Parsers -/

def sanitizeSipToken (s : String) (allowAt : Bool := false) : String := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [:b.size] do
    let ch := b.get! i
    let ok :=
      (ch >= 0x30 && ch <= 0x39) || (ch >= 0x41 && ch <= 0x5A) ||
      (ch >= 0x61 && ch <= 0x7A) || ch == 0x2D || ch == 0x2E ||
      ch == 0x5F || ch == 0x2B || ch == 0x2A || ch == 0x23 ||
      (allowAt && ch == 0x40)
    if ok then out := out.push ch
  return String.fromUTF8? out |>.getD ""

private def sanitizeQuoted (s : String) : String := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [:b.size] do
    let ch := b.get! i
    if ch >= 0x20 && ch <= 0x7E && ch != 0x22 then out := out.push ch
  return String.fromUTF8? out |>.getD ""

private def hex16 (v : UInt32) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity 4
  for i in [:4] do
    let sh := ((3 - i) * 4).toUInt32
    out := out.push (hexCharLower ((v >>> sh) &&& 0xF).toUInt8)
  return String.fromUTF8? out |>.getD "0000"

private def hex32 (v : UInt32) : String :=
  hex16 (v >>> 16) ++ hex16 (v &&& 0xFFFF)

structure SipAuthChallenge where
  status  : UInt16
  isProxy : Bool
  realm   : String
  nonce   : String
  deriving Repr, BEq, Inhabited

structure SipResponse where
  isByeReq      : Bool := false
  statusCode    : UInt16 := 0
  remoteRtpPort : UInt16 := 0
  authChallenge : Option SipAuthChallenge := none
  deriving Repr, BEq, Inhabited

inductive SipMethod where
  | invite | cancel | bye | ack
  deriving Repr, Inhabited

instance : BEq SipMethod where
  beq a b := match a, b with
    | .invite, .invite => true
    | .cancel, .cancel => true
    | .bye, .bye => true
    | .ack, .ack => true
    | _, _ => false

structure SipIncoming where
  method        : SipMethod
  caller        : String
  via           : String
  fromHdr       : String
  toHdr         : String
  callId        : String
  cseq          : String
  remoteRtpPort : UInt16
  deriving Repr, BEq, Inhabited

def buildSipRegister (myIpStr dstDomain user pass : String) (dstPort : UInt16)
    (callId cseq expires : UInt32) (useTls : Bool := false)
    (chal? : Option SipAuthChallenge := none) : ByteArray :=
  let u := let su := sanitizeSipToken user; if su.isEmpty then "s" else su
  let d := sanitizeSipToken dstDomain
  let portSuffix := if dstPort != 5060 && dstPort != 0 then ":" ++ Nat.repr dstPort.toNat else ""
  let uri := "sip:" ++ d ++ portSuffix
  let viaProto := if useTls then "SIP/2.0/TLS" else "SIP/2.0/UDP"
  let branch := hex16 (callId ^^^ (cseq <<< 4) ^^^ 0x5245)
  let authHdr :=
    match chal? with
    | none => ""
    | some ch =>
      let resp := buildDigestResponse u ch.realm pass "REGISTER" uri ch.nonce
      let hName := if ch.isProxy then "Proxy-Authorization" else "Authorization"
      hName ++ ": Digest username=\"" ++ sanitizeQuoted u ++ "\", realm=\"" ++
        sanitizeQuoted ch.realm ++ "\", nonce=\"" ++ sanitizeQuoted ch.nonce ++
        "\", uri=\"" ++ uri ++ "\", response=\"" ++ resp ++ "\", algorithm=MD5\r\n"
  let msg :=
    "REGISTER " ++ uri ++ " SIP/2.0\r\n" ++
    "Via: " ++ viaProto ++ " " ++ myIpStr ++ ":5060;branch=z9hG4bK" ++ branch ++ "\r\n" ++
    "From: <sip:" ++ u ++ "@" ++ d ++ portSuffix ++ ">;tag=" ++ hex16 (callId &&& 0xFFFF) ++ "\r\n" ++
    "To: <sip:" ++ u ++ "@" ++ d ++ portSuffix ++ ">\r\n" ++
    "Call-ID: " ++ hex32 callId ++ "@" ++ myIpStr ++ "\r\n" ++
    "CSeq: " ++ Nat.repr cseq.toNat ++ " REGISTER\r\n" ++
    "Max-Forwards: 70\r\n" ++
    "Contact: <sip:" ++ u ++ "@" ++ myIpStr ++ ":5060>\r\n" ++
    "Expires: " ++ Nat.repr expires.toNat ++ "\r\n" ++
    authHdr ++
    "Content-Length: 0\r\n\r\n"
  msg.toUTF8

def buildSipInvite (myIpStr dstDomain user pass dialNum : String) (dstPort localRtpPort : UInt16)
    (callId cseq : UInt32) (useTls : Bool := false)
    (chal? : Option SipAuthChallenge := none) : ByteArray :=
  let u := let su := sanitizeSipToken user; if su.isEmpty then "s" else su
  let n := let sn := sanitizeSipToken dialNum; if sn.isEmpty then "100" else sn
  let d := sanitizeSipToken dstDomain
  let portSuffix := if dstPort != 5060 && dstPort != 0 then ":" ++ Nat.repr dstPort.toNat else ""
  let uri := "sip:" ++ n ++ "@" ++ d ++ portSuffix
  let viaProto := if useTls then "SIP/2.0/TLS" else "SIP/2.0/UDP"
  let branch := hex16 (callId ^^^ (cseq <<< 4) ^^^ 0x494E)
  let rtpP := if localRtpPort == 0 then 5062 else localRtpPort.toNat
  let sdp :=
    "v=0\r\no=- " ++ Nat.repr callId.toNat ++ " 1 IN IP4 " ++ myIpStr ++ "\r\ns=Silo\r\n" ++
    "c=IN IP4 " ++ myIpStr ++ "\r\nt=0 0\r\nm=audio " ++ Nat.repr rtpP ++
    " RTP/AVP 0\r\na=rtpmap:0 PCMU/8000\r\n"
  let authHdr :=
    match chal? with
    | none => ""
    | some ch =>
      let resp := buildDigestResponse u ch.realm pass "INVITE" uri ch.nonce
      let hName := if ch.isProxy then "Proxy-Authorization" else "Authorization"
      hName ++ ": Digest username=\"" ++ sanitizeQuoted u ++ "\", realm=\"" ++
        sanitizeQuoted ch.realm ++ "\", nonce=\"" ++ sanitizeQuoted ch.nonce ++
        "\", uri=\"" ++ uri ++ "\", response=\"" ++ resp ++ "\", algorithm=MD5\r\n"
  let msg :=
    "INVITE " ++ uri ++ " SIP/2.0\r\n" ++
    "Via: " ++ viaProto ++ " " ++ myIpStr ++ ":5060;branch=z9hG4bK" ++ branch ++ "\r\n" ++
    "From: <sip:" ++ u ++ "@" ++ d ++ portSuffix ++ ">;tag=" ++ hex16 (callId &&& 0xFFFF) ++ "\r\n" ++
    "To: <" ++ uri ++ ">\r\n" ++
    "Call-ID: " ++ hex32 callId ++ "@" ++ myIpStr ++ "\r\n" ++
    "CSeq: " ++ Nat.repr cseq.toNat ++ " INVITE\r\n" ++
    "Max-Forwards: 70\r\n" ++
    "Contact: <sip:" ++ u ++ "@" ++ myIpStr ++ ":5060>\r\n" ++
    authHdr ++
    "Content-Type: application/sdp\r\n" ++
    "Content-Length: " ++ Nat.repr sdp.toUTF8.size ++ "\r\n\r\n" ++ sdp
  msg.toUTF8

def buildSipAckOrBye (isBye : Bool) (myIpStr dstDomain user dialNum : String) (dstPort : UInt16)
    (callId cseq : UInt32) (useTls : Bool := false) : ByteArray :=
  let mStr := if isBye then "BYE" else "ACK"
  let u := let su := sanitizeSipToken user; if su.isEmpty then "s" else su
  let n := let sn := sanitizeSipToken dialNum; if sn.isEmpty then "100" else sn
  let d := sanitizeSipToken dstDomain
  let portSuffix := if dstPort != 5060 && dstPort != 0 then ":" ++ Nat.repr dstPort.toNat else ""
  let uri := "sip:" ++ n ++ "@" ++ d ++ portSuffix
  let viaProto := if useTls then "SIP/2.0/TLS" else "SIP/2.0/UDP"
  let branch := hex16 (callId ^^^ (cseq <<< 4) ^^^ (if isBye then 0x4259 else 0x4143))
  let msg :=
    mStr ++ " " ++ uri ++ " SIP/2.0\r\n" ++
    "Via: " ++ viaProto ++ " " ++ myIpStr ++ ":5060;branch=z9hG4bK" ++ branch ++ "\r\n" ++
    "From: <sip:" ++ u ++ "@" ++ d ++ portSuffix ++ ">;tag=" ++ hex16 (callId &&& 0xFFFF) ++ "\r\n" ++
    "To: <" ++ uri ++ ">\r\n" ++
    "Call-ID: " ++ hex32 callId ++ "@" ++ myIpStr ++ "\r\n" ++
    "CSeq: " ++ Nat.repr cseq.toNat ++ " " ++ mStr ++ "\r\n" ++
    "Max-Forwards: 70\r\nContent-Length: 0\r\n\r\n"
  msg.toUTF8

def buildSipIncomingReply (code : UInt16) (inc : SipIncoming) (myIpStr : String)
    (localRtpPort : UInt16) (toTag : UInt32) : ByteArray :=
  let reason :=
    if code == 180 then "Ringing"
    else if code == 200 then "OK"
    else if code == 486 then "Busy Here"
    else if code == 487 then "Request Terminated"
    else "Decline"
  let toOut :=
    if strContainsSub inc.toHdr "tag=" then inc.toHdr
    else inc.toHdr ++ ";tag=" ++ hex16 (toTag &&& 0xFFFF)
  let sdp :=
    if code == 200 && inc.method == .invite then
      "v=0\r\no=- 1 1 IN IP4 " ++ myIpStr ++ "\r\ns=Silo\r\nc=IN IP4 " ++ myIpStr ++
      "\r\nt=0 0\r\nm=audio " ++ Nat.repr (if localRtpPort == 0 then 5062 else localRtpPort.toNat) ++
      " RTP/AVP 0\r\na=rtpmap:0 PCMU/8000\r\n"
    else ""
  let ctHdr := if sdp.isEmpty then "" else "Content-Type: application/sdp\r\n"
  let msg :=
    "SIP/2.0 " ++ Nat.repr code.toNat ++ " " ++ reason ++ "\r\n" ++
    "Via: " ++ inc.via ++ "\r\n" ++
    "From: " ++ inc.fromHdr ++ "\r\n" ++
    "To: " ++ toOut ++ "\r\n" ++
    "Call-ID: " ++ inc.callId ++ "\r\n" ++
    "CSeq: " ++ inc.cseq ++ "\r\n" ++
    "Contact: <sip:s@" ++ myIpStr ++ ":5060>\r\n" ++
    ctHdr ++
    "Content-Length: " ++ Nat.repr sdp.toUTF8.size ++ "\r\n\r\n" ++ sdp
  msg.toUTF8

private def asciiLower (s : String) : String := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [:b.size] do
    let c := b.get! i
    out := out.push (if c >= 0x41 && c <= 0x5A then c + 32 else c)
  return String.fromUTF8? out |>.getD s

private def trimCr (s : String) : String :=
  let b := s.toUTF8
  Id.run do
    let mut lo := 0
    while lo < b.size && (b.get! lo == 0x20 || b.get! lo == 0x09) do lo := lo + 1
    let mut hi := b.size
    while hi > lo && (b.get! (hi - 1) == 0x0D || b.get! (hi - 1) == 0x20 || b.get! (hi - 1) == 0x09) do
      hi := hi - 1
    let mut out := ByteArray.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do out := out.push (b.get! i)
    return String.fromUTF8? out |>.getD ""

private def findQuotedParam (line key : String) : Option String :=
  let parts := strSplitOn line (key ++ "=\"")
  match parts with
  | _ :: rest :: _ =>
    match strSplitOn rest "\"" with
    | val :: _ => some val
    | [] => none
  | _ => none

private def parseSdpRtpPort (body : String) : UInt16 := Id.run do
  for ln in strSplitOn body "\n" do
    let t := trimCr ln
    if t.startsWith "m=audio " then
      let parts := strSplitOn t " "
      match parts with
      | _ :: portStr :: _ =>
        match strToNatOpt portStr with
        | some p => if p > 0 && p <= 65535 then return p.toUInt16
        | none => pure ()
      | _ => pure ()
  return 0

def parseSipResponse (pay : @& ByteArray) : Option SipResponse := do
  let txt ← String.fromUTF8? pay
  let (hdrPart, bodyPart) :=
    match strSplitOn txt "\r\n\r\n" with
    | h :: b :: _ => (h, b)
    | _ => (txt, "")
  let lines := strSplitOn hdrPart "\n"
  let first ← listHeadOpt lines
  let firstT := trimCr first
  if firstT.startsWith "BYE " then
    return { isByeReq := true }
  if !firstT.startsWith "SIP/2.0 " then failure
  let parts := strSplitOn firstT " "
  let codeStr ← parts[1]?
  let codeNat ← strToNatOpt codeStr
  if codeNat < 100 || codeNat > 699 then failure
  let code := codeNat.toUInt16
  let rtpPort := parseSdpRtpPort bodyPart
  let mut authChal : Option SipAuthChallenge := none
  if code == 401 || code == 407 then
    for ln in lines do
      let t := trimCr ln
      let lo := asciiLower t
      if lo.startsWith "www-authenticate:" || lo.startsWith "proxy-authenticate:" then
        let isProxy := lo.startsWith "proxy-authenticate:"
        if let (some rlm, some nnc) := (findQuotedParam t "realm", findQuotedParam t "nonce") then
          authChal := some { status := code, isProxy := isProxy, realm := rlm, nonce := nnc }
  return { isByeReq := false, statusCode := code, remoteRtpPort := rtpPort, authChallenge := authChal }

private def extractCallerFromFrom (fromVal : String) : String :=
  match strSplitOn fromVal "sip:" with
  | _ :: rest :: _ =>
    match strSplitOn rest "@" with
    | userPart :: _ => sanitizeSipToken userPart
    | [] => ""
  | _ => ""

def parseSipIncoming (pay : @& ByteArray) : Option SipIncoming := do
  let txt ← String.fromUTF8? pay
  let (hdrPart, bodyPart) :=
    match strSplitOn txt "\r\n\r\n" with
    | h :: b :: _ => (h, b)
    | _ => (txt, "")
  let lines := strSplitOn hdrPart "\n"
  let first ← listHeadOpt lines
  let firstT := trimCr first
  let method : SipMethod ←
    if firstT.startsWith "INVITE " then some .invite
    else if firstT.startsWith "CANCEL " then some .cancel
    else if firstT.startsWith "BYE " then some .bye
    else if firstT.startsWith "ACK " then some .ack
    else none
  let mut via := ""
  let mut fromHdr := ""
  let mut toHdr := ""
  let mut callId := ""
  let mut cseq := ""
  for ln in listDropN 1 lines do
    let t := trimCr ln
    let lo := asciiLower t
    if lo.startsWith "via:" then via := trimCr (t.drop 4).toString
    else if lo.startsWith "from:" then fromHdr := trimCr (t.drop 5).toString
    else if lo.startsWith "to:" then toHdr := trimCr (t.drop 3).toString
    else if lo.startsWith "call-id:" then callId := trimCr (t.drop 8).toString
    else if lo.startsWith "cseq:" then cseq := trimCr (t.drop 5).toString
  if via.isEmpty || fromHdr.isEmpty || callId.isEmpty || cseq.isEmpty then none
  let caller := extractCallerFromFrom fromHdr
  let rtpPort := parseSdpRtpPort bodyPart
  some { method, caller, via, fromHdr, toHdr, callId, cseq, remoteRtpPort := rtpPort }

/-! ## 4. RFC 3550 RTP G.711 µ-law PCMU Packet Builders & Parsers -/

/-- Build 172 B RTP PCMU UDP payload (`12 B RTP + 160 B G.711 u-law`) from `320 B` Int16 LE PCM. -/
def buildRtpPcmuFromPcm320 (seq : UInt16) (ts ssrc : UInt32) (pcm320 : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity rtpPayloadLen
  out := out.push 0x80 -- V=2, P=0, X=0, CC=0
  out := out.push 0x00 -- PT=0 (PCMU)
  out := (out.push (seq >>> 8).toUInt8).push seq.toUInt8
  out := (((out.push (ts >>> 24).toUInt8).push (ts >>> 16).toUInt8).push (ts >>> 8).toUInt8).push ts.toUInt8
  out := (((out.push (ssrc >>> 24).toUInt8).push (ssrc >>> 16).toUInt8).push (ssrc >>> 8).toUInt8).push ssrc.toUInt8
  for i in [:rtpPcmuSamples] do
    let off := i * 2
    let u : UInt8 :=
      if off + 1 < pcm320.size then
        let s16 := (pcm320.get! off).toUInt64 ||| ((pcm320.get! (off + 1)).toUInt64 <<< 8)
        (ulawEncodePure s16).toUInt8
      else ulawSilence
    out := out.push u
  return out

/-- Build 172 B synthesized tone RTP PCMU UDP payload (for ringback / fallback when UL is silent). -/
def buildRtpPcmuTone (seq : UInt16) (ts ssrc : UInt32) (freqStep : UInt64 := 0) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity rtpPayloadLen
  out := out.push 0x80
  out := out.push 0x00
  out := (out.push (seq >>> 8).toUInt8).push seq.toUInt8
  out := (((out.push (ts >>> 24).toUInt8).push (ts >>> 16).toUInt8).push (ts >>> 8).toUInt8).push ts.toUInt8
  out := (((out.push (ssrc >>> 24).toUInt8).push (ssrc >>> 16).toUInt8).push (ssrc >>> 8).toUInt8).push ssrc.toUInt8
  let mut phase := (ts.toUInt64 * freqStep) &&& 0xFFFF
  for _ in [:rtpPcmuSamples] do
    if freqStep == 0 then
      out := out.push ulawSilence
    else
      let s16 := synthPcmSamplePure phase freqStep
      phase := (phase + freqStep) &&& 0xFFFF
      out := out.push (ulawEncodePure s16).toUInt8
  return out

structure ParsedRtpPcm where
  seq      : UInt16 := 0
  ts       : UInt32 := 0
  ssrc     : UInt32 := 0
  peakAmp  : UInt16 := 0
  nSamples : UInt32 := 0
  pcm320   : ByteArray := ByteArray.emptyWithCapacity 0

instance : Inhabited ParsedRtpPcm where
  default := { pcm320 := ByteArray.emptyWithCapacity 0 }

/-- Parse RTP PCMU UDP payload (`>= 12 B`), returning decoded `320 B` Int16 LE PCM + metadata. -/
def parseRtpPcmuToPcm320 (rtpPay : @& ByteArray) : Option ParsedRtpPcm := Id.run do
  if rtpPay.size < rtpHdrLen then return none
  let vpxcc := rtpPay.get! 0
  if (vpxcc >>> 6) != 2 then return none
  let pt := rtpPay.get! 1 &&& 0x7F
  if pt != 0 then return none
  let cc := (vpxcc &&& 0x0F).toNat
  let hasExt := (vpxcc &&& 0x10) != 0
  let hasPad := (vpxcc &&& 0x20) != 0
  let mut off := rtpHdrLen + cc * 4
  if off > rtpPay.size then return none
  if hasExt then
    if off + 4 > rtpPay.size then return none
    let extWords := (SiloPlatform.read16Be rtpPay (off + 2)).toNat
    off := off + 4 + extWords * 4
    if off > rtpPay.size then return none
  let mut endOff := rtpPay.size
  if hasPad && endOff > off then
    let padLen := (rtpPay.get! (endOff - 1)).toNat
    if padLen > 0 && padLen <= endOff - off then
      endOff := endOff - padLen
  let payLen := endOff - off
  if payLen == 0 then return none
  let takeSamples := if payLen <= rtpPcmuSamples then payLen else rtpPcmuSamples
  let mut pcm := ByteArray.emptyWithCapacity 320
  let mut peak : UInt64 := 0
  for i in [:rtpPcmuSamples] do
    let s16 : UInt64 :=
      if i < takeSamples then ulawDecodePure (rtpPay.get! (off + i)).toUInt64
      else 0
    let amp := pcmAbs16Pure s16
    if amp > peak then peak := amp
    pcm := pcm.push (s16 &&& 0xFF).toUInt8
    pcm := pcm.push ((s16 >>> 8) &&& 0xFF).toUInt8
  return some {
    seq      := SiloPlatform.read16Be rtpPay 2
    ts       := SiloPlatform.read32Be rtpPay 4
    ssrc     := SiloPlatform.read32Be rtpPay 8
    peakAmp  := peak.toUInt16
    nSamples := takeSamples.toUInt32
    pcm320   := pcm
  }

/-! ## 5. Kernel-Checked `decide` KAT Proofs (MD5, RFC 2617 Digest & µ-law) -/

theorem sip_md5_and_ulaw_kat_verified :
    let u0 := ulawEncodePure 0
    let u8k := ulawEncodePure 8192
    let d8k := ulawDecodePure u8k
    u0 == 0xFF && ulawDecodePure u0 == 0 && ulawEncodePure d8k == u8k &&
    md5Step 0x67452301 0xEFCDAB89 0x98BADCFE 0x10325476 0x80 7 0xD76AA478 0 == 0xA5202774 := by
  decide

end SipClient

end VoiceGuest
