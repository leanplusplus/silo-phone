import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloEl2.ModemAims — Pure Lean 4 Exynos 5400 `AIMS` VoLTE Engine, Dual-PDN P-CSCF & ISIM Helpers

Targets Google Pixel 9 Pro XL (`komodo`) Exynos 5400 baseband `AIMS` (`0x0Dxx`) + CP Voice Audio
(`0x0Axx`) + Dual-PDN (`"h2g2"` + `"ims"`) `292 B` `sit_pdp_data_call_item` P-CSCF extraction +
ISIM logical channel (`0x020D` / `0x020F` / `0x020E`).

Binary layouts verified verbatim against `komodo` `ShannonIms.apk` & `vendor.radio.protocol.sit.stream.so`
(`scratch/aims_aoc_spec.md`):
  - `0x0D39`/`0x0D3A` (`2 B`: `simStatus=2, stackType=1`)
  - `0x0D07` (`HIDDEN_MENU`: `moreExpected:u8, dataLen:u16_le, TLV(tag:u16_le, len:u16_le, val)`)
  - `0x0D27` (`19 B`: `ver=1, feature:u16_le=0x0023, rcs:u32, extRcs:u32, delegate:u64`)
  - `0x0D08` (`ADD_PDN_INFO`, `695 B` for Cellular IPv6 w/ 2 P-CSCFs)
  - `0x0D38` (`3 B`: `imsNetType=1, pdnType=2, reason=0`)
  - `0x0D71` (`1 B`: `status=0`)
  - `0x0D05` (`IND_AIMS_REGISTRATION`: `regState(2=VOLTE_REGISTERED), feature, featMask:u32, cpReason:u16, uriLen:u16, reasonLen:u16`)
  - `0x0D00` (`AIMS_DIAL`, `679 B` w/ 513B fixed ASCII number + 140B MSD)
  - `0x0D01` (`IND_AIMS_CALL_RING`: `callType:u16, callId:u8, numLen:u16, num[numLen], ...`)
  - `0x0D02` (`AIMS_ANSWER`, `6 B`: `callType=1:u16, mediaDir=1:u16, videoPort=0:u16`)
  - `0x0D03` (`AIMS_HANGUP`, `3 B`: `callId:u8, callType=1:u8, relReason:u8`)
  - `0x0D04` (`IND_AIMS_CALL_STATUS`: `callType:u16, callId:u8, callState:u8, isMultiParty:u8, userCount:u8, ...`)
  - `0x0D0A` (`AIMS_SEND_DTMF`, `3 B`: `callId:u8, dtmfType:u8, dtmfDigit:u8`)
  - `0x0A05`/`0x0A0D` (`u32_le`), `0x0A09`/`0x0A0A` (`u8`)
  - `0x0600` `"ims"` `payload[207] = 2` (`GetPcscfReqType = IPv6 P-CSCF`)

Design invariants:
  - Zero module cycles: depends ONLY on `SiloEl2.Hal` and `SiloEl2.Console`.
  - Single-copy EL2 safety: all parsers operate strictly on already-copied EL2 `@& ByteArray`
    snapshots with total bounds checking (zero DMA double-fetch).
  - Strictly zero-PII telemetry: `formatStatus` NEVER prints subscriber phone numbers, IMPI/IMPU
    user-parts, full subscriber IPv4/IPv6 addresses, P-Associated-URI, IMSI, ICCID, or `peerBcd`.
  - Non-blocking cooperative state machine: outbound SIT frames are queued and drained by
    `Modem.pollCanaryAndVolte`, enabling 100% deterministic QEMU `runSelfTest`.
-/

namespace SiloEl2

namespace ModemAims

/-! ## 1. Verified Exynos 5400 SIT Opcodes (SIM/ISIM, Dual-PDN, AIMS, CP Audio) -/

-- SIM / ISIM logical channel opcodes (verified via `sit.stream.so` & live `komodo`)
def sitOpenSimChannel         : UInt16 := 0x020D
def sitCloseSimChannel        : UInt16 := 0x020E
def sitTransmitApduLogical    : UInt16 := 0x020F

-- PS Data / Dual-PDN opcodes
def sitSetupDataCall          : UInt16 := 0x0600
def sitDeactDataCall          : UInt16 := 0x0601
def sitGetDataCallList        : UInt16 := 0x0602
def sitIndDataCallListChanged : UInt16 := 0x0604
def sitIndPcoData             : UInt16 := 0x060D
def sitSetDataProfile         : UInt16 := 0x0613

-- Misc VoLTE voice-operation / preferred call capability opcodes (`vendor.radio.protocol.sit.stream.so`)
def sitSetVoiceOperation      : UInt16 := 0x091A -- u32_le: 0=data-centric/off, 3=voice-centric/on
def sitGetVoiceOperation      : UInt16 := 0x091B
def sitSetPreferredCallCapa   : UInt16 := 0x092F -- u32_le: 3=PS preferred
def sitGetPreferredCallCapa   : UInt16 := 0x0930

-- CP Voice Audio opcodes (`0x0Axx`, verified `ProtocolSoundBuilder` @ `0x832a0..0x83680`)
def sitSetAudioPath           : UInt16 := 0x0A05
def sitGetAudioPath           : UInt16 := 0x0A06
def sitSwitchVoiceCallAudio   : UInt16 := 0x0A09
def sitSetAudioClk            : UInt16 := 0x0A0A
def sitSetWbCapability        : UInt16 := 0x0A0D
def sitGetWbCapability        : UInt16 := 0x0A0E

-- Exynos AIMS VoLTE opcodes (`0x0Dxx`, verified `ShannonIms.apk` & `sit.stream.so`)
def sitAimsDial               : UInt16 := 0x0D00
def sitIndAimsCallRing        : UInt16 := 0x0D01
def sitAimsAnswer             : UInt16 := 0x0D02
def sitAimsHangup             : UInt16 := 0x0D03
def sitIndAimsCallStatus      : UInt16 := 0x0D04
def sitIndAimsRegistration    : UInt16 := 0x0D05
def sitAimsHiddenMenu         : UInt16 := 0x0D07
def sitAimsAddPdnInfo         : UInt16 := 0x0D08
def sitAimsSendDtmf           : UInt16 := 0x0D0A
def sitAimsSetSelfCapability  : UInt16 := 0x0D27
def sitAimsDelPdnInfo         : UInt16 := 0x0D38
def sitAimsStackStart         : UInt16 := 0x0D39
def sitAimsStackStop          : UInt16 := 0x0D3A
def sitAimsSetPdnEstStatus    : UInt16 := 0x0D71
def sitIndAimsFeatSupp        : UInt16 := 0x0D75
def sitAimsRegisterInd        : UInt16 := 0x0D8E

-- RCM message types
def sitMsgTypeReq             : UInt8  := 0x00
def sitMsgTypeRsp             : UInt8  := 0x01
def sitMsgTypeInd             : UInt8  := 0x02

-- AIMS Registration states (`0x0D05` `+0x00`)
def aimsRegVolteNotReg        : UInt8  := 1
def aimsRegVolteRegistered    : UInt8  := 2
def aimsRegVolteLimited       : UInt8  := 3

-- AIMS Call states (`0x0D04` `+0x03`)
def aimsCallIdle              : UInt8  := 0
def aimsCallInitiated         : UInt8  := 1
def aimsCallNegotiating       : UInt8  := 2
def aimsCallEstablishing      : UInt8  := 3
def aimsCallEstablished       : UInt8  := 4
def aimsCallRenegotiating     : UInt8  := 5
def aimsCallReestablishing    : UInt8  := 6
def aimsCallTerminating       : UInt8  := 7
def aimsCallTerminated        : UInt8  := 8
def aimsCallHolding           : UInt8  := 9
def aimsCallHeld              : UInt8  := 10
def aimsCallResuming          : UInt8  := 11

-- UI CallState values (matches `VoiceCall.lean` & `SiloEl1/Phone.lean` exactly!)
def callStateIdle             : UInt8  := 0
def callStateDialing          : UInt8  := 1
def callStateRingingOut       : UInt8  := 2
def callStateActive           : UInt8  := 3
def callStateEnding           : UInt8  := 4
def callStateIncoming         : UInt8  := 5

-- Last error codes
def errNone                   : UInt8  := 0
def errNotRegistered          : UInt8  := 1
def errBusy                   : UInt8  := 2
def errBadNumber              : UInt8  := 3
def errStackStartFail         : UInt8  := 4
def errAddPdnFail             : UInt8  := 5
def errDialFail               : UInt8  := 6
def errAnswerFail             : UInt8  := 7
def errHangupFail             : UInt8  := 8
def errRegFailed              : UInt8  := 9

/-! ## 2. Total Bounds-Checked Byte Helpers (Kernel-Reducible for `decide`) -/

@[inline]
private def byteAt (b : @& ByteArray) (off : Nat) : UInt8 :=
  if h : off < b.size then b[off] else 0

@[inline]
private def setByteAt (b : ByteArray) (off : Nat) (v : UInt8) : ByteArray :=
  if h : off < b.size then b.set off v h else b

private def readLe16 (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 <= b.size then
    (byteAt b off).toUInt16 ||| ((byteAt b (off + 1)).toUInt16 <<< 8)
  else 0

private def readLe32 (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 <= b.size then
    (byteAt b off).toUInt32 |||
    ((byteAt b (off + 1)).toUInt32 <<< 8) |||
    ((byteAt b (off + 2)).toUInt32 <<< 16) |||
    ((byteAt b (off + 3)).toUInt32 <<< 24)
  else 0

private def readBe32 (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 <= b.size then
    ((byteAt b off).toUInt32 <<< 24) |||
    ((byteAt b (off + 1)).toUInt32 <<< 16) |||
    ((byteAt b (off + 2)).toUInt32 <<< 8) |||
    (byteAt b (off + 3)).toUInt32
  else 0

private def sliceBytes (b : @& ByteArray) (off len : Nat) : ByteArray :=
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc => go rem (i + 1) (acc.push (byteAt b (off + i)))
  go len 0 ByteArray.empty

private def zeroBytes (len : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate len 0)

private def appendZeros (b : ByteArray) (len : Nat) : ByteArray :=
  b ++ zeroBytes len

private def appendBytes (dst : ByteArray) (src : @& ByteArray) (len : Nat) : ByteArray :=
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc => go rem (i + 1) (acc.push (byteAt src i))
  go len 0 dst

private def hasNonZero (b : @& ByteArray) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | rem + 1, i => if byteAt b i != 0 then true else go rem (i + 1)
  go b.size 0

private def pushLe16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

private def pushLe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushLe64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushLe32 (pushLe32 b v.toUInt32) (v >>> 32).toUInt32

private def pushBe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

private def setLe32 (b : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  if off + 4 <= b.size then
    setByteAt (setByteAt (setByteAt (setByteAt b off v.toUInt8)
      (off + 1) (v >>> 8).toUInt8)
      (off + 2) (v >>> 16).toUInt8)
      (off + 3) (v >>> 24).toUInt8
  else b

private def copyInto (dst : ByteArray) (dstOff : Nat) (src : @& ByteArray) (maxLen : Nat) : ByteArray :=
  let lim := if src.size < maxLen then src.size else maxLen
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc => go rem (i + 1) (setByteAt acc (dstOff + i) (byteAt src i))
  go lim 0 dst

/-! ## 3. BCD <-> ASCII Dial/Caller Conversion (matches `VoiceCall.lean`) -/

/-- Decodes packed MSB-first 4-bit BCD (`0..9`, `10='*'`, `11='#'`) into ASCII bytes. -/
def bcdToAsciiBytes (bcd len : UInt64) : ByteArray :=
  let n := if len.toNat > 15 then 15 else len.toNat
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      let shift : UInt64 := ((n - 1 - i) * 4).toUInt64
      let nib := (bcd >>> shift) &&& (0xF : UInt64)
      let ch : UInt8 :=
        if nib <= 9 then (0x30 + nib.toUInt8)
        else if nib == 10 then 0x2A -- '*'
        else if nib == 11 then 0x23 -- '#'
        else 0x30
      go rem (i + 1) (acc.push ch)
  go n 0 ByteArray.empty

/-- Encodes caller ASCII digits/SIP URI user-part (`0-9`, `*`, `#`) into packed BCD + length (<= 15).
    Stops at `@` or `;` so domain suffixes are stripped. Never logs or prints digits. -/
def asciiBytesToBcd (raw : @& ByteArray) : UInt64 × UInt64 :=
  let start : Nat :=
    if raw.size >= 4 && byteAt raw 3 == 0x3A then 4 else 0
  let rem0 := raw.size - start
  let rec go : Nat → Nat → Nat → UInt64 → UInt64 × UInt64
    | 0, _, cnt, bcd => (bcd, cnt.toUInt64)
    | rem + 1, i, cnt, bcd =>
      if cnt >= 15 then (bcd, cnt.toUInt64)
      else
        let c := byteAt raw i
        if c == 0 || c == 0x40 || c == 0x3B then (bcd, cnt.toUInt64)
        else if c >= 0x30 && c <= 0x39 then
          go rem (i + 1) (cnt + 1) ((bcd <<< 4) ||| (c - 0x30).toUInt64)
        else if c == 0x2A then
          go rem (i + 1) (cnt + 1) ((bcd <<< 4) ||| 10)
        else if c == 0x23 then
          go rem (i + 1) (cnt + 1) ((bcd <<< 4) ||| 11)
        else
          go rem (i + 1) cnt bcd
  go rem0 start 0 0

/-! ## 4. Dual-PDN (`"h2g2"` + `"ims"`) & `292 B` `sit_pdp_data_call_item` P-CSCF Parser -/

/-- Parsed secondary `"ims"` PDN context from `0x0600`/`0x0602` (`sit_pdp_data_call_item`, 292 B). -/
structure ImsPdnInfo where
  cid        : UInt8     := 0
  active     : UInt8     := 0
  pdpType    : UInt8     := 0 -- 1=IPv4, 2=IPv6, 3=IPv4v6
  ueIpv4Be   : UInt32    := 0
  ueIpv6     : ByteArray := zeroBytes 16
  dnsType    : UInt8     := 0
  dnsV4_0    : UInt32    := 0
  dnsV4_1    : UInt32    := 0
  dnsV6_0    : ByteArray := zeroBytes 16
  dnsV6_1    : ByteArray := zeroBytes 16
  pcscfType  : UInt8     := 0 -- +0x42: 1=IPv4, 2=IPv6, 3=IPv4v6
  pcscfV4_0  : UInt32    := 0 -- +0x43
  pcscfV4_1  : UInt32    := 0 -- +0x47
  pcscfV4_2  : UInt32    := 0 -- +0x4B
  pcscfV6_0  : ByteArray := zeroBytes 16 -- +0x4F
  pcscfV6_1  : ByteArray := zeroBytes 16 -- +0x5F
  pcscfV6_2  : ByteArray := zeroBytes 16 -- +0x6F
  mtu        : UInt32    := 1420         -- +0x7F (u32 LE)
  mtuV4      : UInt16    := 0            -- +0x103 (u16 LE)
  deriving Nonempty

def ImsPdnInfo.pcscfV4Count (info : @& ImsPdnInfo) : Nat :=
  (if info.pcscfV4_0 != 0 then 1 else 0) +
  (if info.pcscfV4_1 != 0 then 1 else 0) +
  (if info.pcscfV4_2 != 0 then 1 else 0)

def ImsPdnInfo.pcscfV6Count (info : @& ImsPdnInfo) : Nat :=
  (if hasNonZero info.pcscfV6_0 then 1 else 0) +
  (if hasNonZero info.pcscfV6_1 then 1 else 0) +
  (if hasNonZero info.pcscfV6_2 then 1 else 0)

def ImsPdnInfo.hasUeIpv6 (info : @& ImsPdnInfo) : Bool :=
  hasNonZero info.ueIpv6

def ImsPdnInfo.hasPcscf (info : @& ImsPdnInfo) : Bool :=
  info.pcscfV6Count > 0 || info.pcscfV4Count > 0

/-- Total bounds-checked parser for `SIT_SETUP_DATA_CALL (0x0600)` / `SIT_GET_DATA_CALL_LIST (0x0602)`
    `sit_pdp_data_call_item` (292 B; minimum `0x83 = 131 B` to cover P-CSCF v4/v6 + MTU).
    Verified offsets from `ProtocolPsSetupDataCallAdapter::Init` & live `komodo`:
      `+0x00` status(u16 LE), `+0x02` cid(u8), `+0x03` active(u8), `+0x04` pdpType(u8),
      `+0x05` ipv4(4B BE), `+0x09` ue_v6(16B), `+0x19` dnsType(u8),
      `+0x1A` dns_v4[0](4B), `+0x1E` dns_v6[0](16B), `+0x2E` dns_v4[1](4B), `+0x32` dns_v6[1](16B),
      `+0x42` pcscf_type(u8), `+0x43/+0x47/+0x4B` pcscf_v4[0..2](4B BE),
      `+0x4F/+0x5F/+0x6F` pcscf_v6[0..2](16B), `+0x7F` mtu(u32 LE), `+0x103` mtu_v4(u16 LE). -/
def parseSitImsDataCallRsp (p : @& ByteArray) : Option ImsPdnInfo :=
  if p.size < 0x83 then none
  else
    let status  := readLe16 p 0x00
    let cid     := byteAt p 0x02
    let active  := byteAt p 0x03
    let pdpType := byteAt p 0x04
    let ueV4    := readBe32 p 0x05
    let ueV6    := sliceBytes p 0x09 16
    let dnsT    := byteAt p 0x19
    let dnsV4_0 := readBe32 p 0x1A
    let dnsV6_0 := sliceBytes p 0x1E 16
    let dnsV4_1 := readBe32 p 0x2E
    let dnsV6_1 := sliceBytes p 0x32 16
    let pcscfT  := byteAt p 0x42
    let pv4_0   := readBe32 p 0x43
    let pv4_1   := readBe32 p 0x47
    let pv4_2   := readBe32 p 0x4B
    let pv6_0   := sliceBytes p 0x4F 16
    let pv6_1   := sliceBytes p 0x5F 16
    let pv6_2   := sliceBytes p 0x6F 16
    let mtuRaw  := readLe32 p 0x7F
    let mtu     := if mtuRaw >= 576 && mtuRaw <= 9000 then mtuRaw else 1420
    let mtuV4   := if p.size >= 0x105 then readLe16 p 0x103 else 0
    let hasAddr := ueV4 != 0 || hasNonZero ueV6
    if status != 0 || (active != 1 && active != 2) || pdpType == 0 || !hasAddr then none
    else some {
      cid := cid, active := active, pdpType := pdpType,
      ueIpv4Be := ueV4, ueIpv6 := ueV6,
      dnsType := dnsT, dnsV4_0 := dnsV4_0, dnsV4_1 := dnsV4_1,
      dnsV6_0 := dnsV6_0, dnsV6_1 := dnsV6_1,
      pcscfType := pcscfT,
      pcscfV4_0 := pv4_0, pcscfV4_1 := pv4_1, pcscfV4_2 := pv4_2,
      pcscfV6_0 := pv6_0, pcscfV6_1 := pv6_1, pcscfV6_2 := pv6_2,
      mtu := mtu, mtuV4 := mtuV4
    }

/-- Pure ByteArray builder for `0x0613 SIT_SET_DATA_PROFILE` (234 B). -/
def buildSetDataProfileReqBytes (apnBytes : @& ByteArray) (profileId : UInt32) (pdpType roamPdpType : UInt8)
    (apnTypesMask : UInt32) : ByteArray :=
  let b := zeroBytes 234
  let b := setLe32 b 0 profileId
  let b := copyInto b 4 apnBytes 99
  let b := setByteAt b 105 pdpType
  let b := setByteAt b 106 roamPdpType
  let b := setByteAt b 107 0
  let b := setLe32 b 209 1
  let b := setByteAt b 221 1
  setLe32 b 222 apnTypesMask

/-- Builds `0x0613 SIT_SET_DATA_PROFILE` (234 B) with explicit `apnTypesMask` (`0x11` default/IA, `0x40` IMS). -/
def buildSetDataProfileReq (apn : String) (profileId : UInt32) (pdpType roamPdpType : UInt8)
    (apnTypesMask : UInt32) : ByteArray :=
  buildSetDataProfileReqBytes apn.toUTF8 profileId pdpType roamPdpType apnTypesMask

/-- Pure ByteArray builder for `0x0600 SIT_SETUP_DATA_CALL` (234 B).
    CRITICAL (`aims_aoc_spec.md` §3.1): `payload[207]` (`pcscfReqType`) MUST be `2` (IPv6 P-CSCF)
    for `"ims"` so the carrier EPC returns P-CSCF IPv6s at `+0x4F/+0x5F/+0x6F`! -/
def buildSetupDataCallReqBytes (cid rat pdpType apnType : UInt8) (apnBytes : @& ByteArray)
    (pcscfReqType : UInt8 := 0) : ByteArray :=
  let b := zeroBytes 234
  let b := setByteAt b 0 cid
  let b := setByteAt b 1 rat
  let b := setByteAt b 3 apnType
  let b := copyInto b 4 apnBytes 100
  let b := setByteAt b 206 pdpType
  setByteAt b 207 pcscfReqType

/-- Builds `0x0600 SIT_SETUP_DATA_CALL` (234 B) for `"ims"` (`apnType=2, pcscfReqType=2`) or `"h2g2"` (`apnType=1`). -/
def buildSetupDataCallReq (cid rat pdpType apnType : UInt8) (apn : String) (pcscfReqType : UInt8 := 0) : ByteArray :=
  buildSetupDataCallReqBytes cid rat pdpType apnType apn.toUTF8 pcscfReqType

/-- Builds `0x0601 SIT_DEACT_DATA_CALL` (2 B: `cid:u8, reason:u8`). -/
def buildDeactDataCallReq (cid : UInt8) (reason : UInt8 := 0) : ByteArray :=
  ByteArray.mk #[cid, reason]

/-! ## 5. ISIM Logical Channel Helpers (`0x020D` / `0x020F` / `0x020E`) -/

/-- Extracts READY ISIM (`appType=5, appState=5`) AID (up to 16 B) from `0x0200 SIT_GET_SIM_STATUS` RSP. -/
def parseIsimAidFromSimStatus (p : @& ByteArray) : Option ByteArray := Id.run do
  if p.size < 3 then return none
  let numApps := (byteAt p 2).toNat
  let lim := if numApps > 8 then 8 else numApps
  for i in [:lim] do
    let off := 3 + 63 * i
    if off + 63 <= p.size then
      let appType  := byteAt p (off + 0)
      let appState := byteAt p (off + 1)
      let aidLen   := (byteAt p (off + 3)).toNat
      if appType == 5 && appState == 5 && aidLen > 0 && aidLen <= 16 then
        return some (sliceBytes p (off + 4) aidLen)
  return none

/-- Builds `0x020D SIT_OPEN_SIM_CHANNEL` (17 B: `aidLen:u8 + aid[16]`). -/
def buildOpenSimChannelReq (aid : @& ByteArray) : ByteArray :=
  let n := if aid.size > 16 then 16 else aid.size
  let b := setByteAt (zeroBytes 17) 0 n.toUInt8
  copyInto b 1 aid n

/-- Parses `0x020D SIT_OPEN_SIM_CHANNEL` RSP (`sessionId:u32 LE, sw1:u8, sw2:u8`). -/
def parseOpenSimChannelRsp (p : @& ByteArray) : Option (UInt32 × UInt8 × UInt8) :=
  if p.size < 6 then none
  else some (readLe32 p 0, byteAt p 4, byteAt p 5)

/-- Builds `0x020F SIT_TRANSMIT_APDU_LOGICAL_CHANNEL` (`6*u32 LE + u16 LE + data`). -/
def buildTransmitApduReq (sid : UInt32) (ins p1 p2 p3 : UInt8) (data : @& ByteArray) : ByteArray :=
  let cla : UInt32 := if sid < 4 then (sid &&& 0x03) else (0x40 ||| ((sid - 4) &&& 0x0F))
  let b := pushLe32 ByteArray.empty sid
  let b := pushLe32 b cla
  let b := pushLe32 b ins.toUInt32
  let b := pushLe32 b p1.toUInt32
  let b := pushLe32 b p2.toUInt32
  let b := pushLe32 b p3.toUInt32
  let b := pushLe16 b data.size.toUInt16
  appendBytes b data data.size

/-- Parses `0x020F SIT_TRANSMIT_APDU_LOGICAL_CHANNEL` RSP (`sw1:u8, sw2:u8, len:u16 LE, data`). -/
def parseTransmitApduRsp (p : @& ByteArray) : Option (UInt8 × UInt8 × ByteArray) :=
  if p.size < 4 then none
  else
    let sw1 := byteAt p 0
    let sw2 := byteAt p 1
    let len := (readLe16 p 2).toNat
    if 4 + len > p.size then none
    else some (sw1, sw2, sliceBytes p 4 len)

/-- Builds `0x020E SIT_CLOSE_SIM_CHANNEL` (4 B: `sessionId:u32 LE`). -/
def buildCloseSimChannelReq (sid : UInt32) : ByteArray :=
  pushLe32 ByteArray.empty sid

/-- Extracts payload from 3GPP TS 31.103 ISIM TLV tag `0x80` (strips `0xFF`/`0x00` padding). -/
def decodeTlv80Bytes (raw : @& ByteArray) : ByteArray := Id.run do
  if raw.size >= 2 && byteAt raw 0 == 0x80 then
    let ln := (byteAt raw 1).toNat
    let take := if 2 + ln <= raw.size then ln else raw.size - 2
    return sliceBytes raw 2 take
  let mut endIdx := raw.size
  while endIdx > 0 do
    let c := byteAt raw (endIdx - 1)
    if c == 0xFF || c == 0x00 then endIdx := endIdx - 1
    else break
  return sliceBytes raw 0 endIdx

/-! ## 6. Exact Disassembled Exynos 5400 `AIMS` (`0x0Dxx`) & CP Audio (`0x0Axx`) PDUs (`aims_aoc_spec.md`) -/

/-- Parsed `0x0D05 SIT_IND_AIMS_REGISTRATION` summary (`aims_aoc_spec.md` §3.3). -/
structure AimsRegInd where
  regState    : UInt8  := 0 -- 1=VOLTE_NOT_REG, 2=VOLTE_REGISTERED, 3=VOLTE_LIMITED_REG
  feature     : UInt8  := 0 -- 1=VOLTE, 2=SMSIP, 3=RCS, 4=PSVT
  featureMask : UInt32 := 0 -- +0x02..+0x05 u32_le
  cpReason    : UInt16 := 0 -- +0x06..+0x07 u16_le (0=REGISTER_SUCCESS, 5=REGISTER_FAIL)
  deriving Inhabited, DecidableEq

/-- Parsed `0x0D01 SIT_IND_AIMS_CALL_RING` / `0x0D04 SIT_IND_AIMS_CALL_STATUS` summary. -/
structure AimsCallInd where
  callId      : UInt8  := 0
  callType    : UInt16 := 1 -- 1=AUDIO
  rawState    : UInt8  := 0 -- `aimsCall*` enum from `0x0D04` `+0x03`
  endCause    : UInt8  := 0 -- `0x0D04` `+0x07` (when single-party)
  peerBcd     : UInt64 := 0
  peerLen     : UInt64 := 0
  deriving Inhabited, DecidableEq

/-- Builds `0x0D39 SIT_AIMS_STACK_START_REQ` (`2 B`: `simStatus=2 LOADED, stackType=1 IMS`). -/
def buildAimsStackStartReq (simStatus : UInt8 := 2) (stackType : UInt8 := 1) : ByteArray :=
  ByteArray.mk #[simStatus, stackType]

/-- Builds `0x0D3A SIT_AIMS_STACK_STOP_REQ` (`2 B`: `simStatus=2 LOADED, stackType=1 IMS`). -/
def buildAimsStackStopReq (simStatus : UInt8 := 2) (stackType : UInt8 := 1) : ByteArray :=
  ByteArray.mk #[simStatus, stackType]

/-- `0x0D07` `HiddenMenuBuilder` item (`ShannonIms.apk`): NO per-item length field!
    - `byteItem`: `[tag:u16_le, val:u8]` (3 B)
    - `intItem`: `[tag:u16_le, val:u32_le]` (6 B)
    - `strItem`: `[tag:u16_le, bytes..., 0x23, 0x23]` (`##`-terminated) -/
inductive HiddenMenuItem where
  | byteItem (tag : UInt16) (val : UInt8)
  | intItem  (tag : UInt16) (val : UInt32)
  | strItem  (tag : UInt16) (val : ByteArray)
  deriving Nonempty

private def encodeHiddenMenuItems : List HiddenMenuItem → ByteArray → ByteArray
  | [], acc => acc
  | .byteItem tag v :: rest, acc =>
    encodeHiddenMenuItems rest ((pushLe16 acc tag).push v)
  | .intItem tag v :: rest, acc =>
    encodeHiddenMenuItems rest (pushLe32 (pushLe16 acc tag) v)
  | .strItem tag bs :: rest, acc =>
    let a1 := appendBytes (pushLe16 acc tag) bs bs.size
    encodeHiddenMenuItems rest ((a1.push 0x23).push 0x23) -- "##" terminator

/-- Builds `0x0D07 RILC_REQ_AIMS_HIDDEN_MENU`: `[moreExpected:u8, dataLen:u16_le, items...]`. -/
def buildAimsHiddenMenuReq (items : List HiddenMenuItem) (moreExpected : UInt8 := 0) : ByteArray :=
  let body := encodeHiddenMenuItems items ByteArray.empty
  let hdr := pushLe16 (ByteArray.empty.push moreExpected) body.size.toUInt16
  hdr ++ body

/-- Minimal OMA-DM enable `0x0D07` (`tag=0x0309`, `u32_le 1`, exact 9 B with no length field). -/
def buildDefaultAimsHiddenMenuReq : ByteArray :=
  buildAimsHiddenMenuReq [.intItem 0x0309 1] 0

/-- Google Fi / T-Mobile US (`MCC=310, MNC=240/260`) `0x0D07` Chunk 1 (`moreExpected=1`):
    core SIP timers (`0x020B..0x0215`), device identity (`0x0304..0x0308`), T-Mobile UA (`0x0207`),
    and geolocation/retry flags (`0x0414..0x043C`) extracted from `ShannonIms.apk`. -/
def buildFiHiddenMenuChunk1 : ByteArray :=
  buildAimsHiddenMenuReq [
    .intItem 0x020B 30,
    .intItem 0x020F 30,
    .intItem 0x0211 30,
    .intItem 0x0213 30,
    .intItem 0x0215 30,
    .strItem 0x0304 "Google".toUTF8,
    .strItem 0x0305 "Pixel 9 Pro XL".toUTF8,
    .strItem 0x0306 "AP4A.250105.002".toUTF8,
    .strItem 0x0307 "komodo".toUTF8,
    .strItem 0x0308 "15".toUTF8,
    .strItem 0x0207 "T-Mobile EPSFB-ePDG-IR94-RTT-ussd Google/Pixel 9 Pro XL AP4A.250105.002".toUTF8,
    .intItem 0x0414 1,
    .intItem 0x0415 1,
    .intItem 0x0438 0,
    .intItem 0x0439 0,
    .intItem 0x043A 0,
    .intItem 0x043C 0
  ] 1

/-- Google Fi / T-Mobile US `0x0D07` Chunk 2 (`moreExpected=0`):
    `CpImsConfiguration` (SIP port 5060, reg expiry 3600s, IPSec enc `NULL|AES_CBC|3DES` = 7,
    IPSec auth `HMAC_MD5|HMAC_SHA1` = 6, audio codecs = 7, T1/T2/T4, MTU 1436, SIP-over-IPSec = 1,
    GRUU = 1, reg-event = 1, UDP + MTU check = 1) + OMA-DM enable (`0x0309 = 1`). -/
def buildFiHiddenMenuChunk2 : ByteArray :=
  buildAimsHiddenMenuReq [
    .intItem 0x000A 5060,
    .intItem 0x000B 3600,
    .intItem 0x000F 7,
    .intItem 0x0010 6,
    .intItem 0x0014 30000,
    .intItem 0x0015 1800000,
    .intItem 0x0102 7,
    .intItem 0x0205 1800,
    .intItem 0x0216 500,
    .intItem 0x0217 4000,
    .intItem 0x0218 5000,
    .intItem 0x0402 0,
    .intItem 0x0403 90,
    .intItem 0x0404 1436,
    .intItem 0x0405 1436,
    .intItem 0x0406 1,
    .intItem 0x0407 1,
    .intItem 0x0416 1,
    .intItem 0x0417 1,
    .intItem 0x0418 3600,
    .intItem 0x0419 0,
    .intItem 0x043B 1,
    .intItem 0x0309 1
  ] 0

/-- Builds `0x091A SIT_SET_VOICE_OPERATION` (`4 B u32_le`: `3 = ON/voice-centric`, `0 = OFF/data-centric`). -/
def buildSetVoiceOperationReq (enable : Bool) : ByteArray :=
  pushLe32 ByteArray.empty (if enable then 3 else 0)

/-- Builds `0x092F SIT_SET_PREFERRED_CALL_CAPABILITY` (`4 B u32_le`: `3 = PS preferred`). -/
def buildSetPreferredCallCapaReq (mode : UInt32 := 3) : ByteArray :=
  pushLe32 ByteArray.empty mode

/-- Builds `0x0D27 SIT_AIMS_SET_SELF_CAPABILITY` (`19 B`: `ver=1, feature:u16_le, rcs:u32, extRcs:u32, delegate:u64`).
    Default `feature = 0x0023` (`VOLTE | SMSIP | MOBILE_DATA`). -/
def buildAimsSetSelfCapReq (feature : UInt16 := 0x0023) (version : UInt8 := 1) : ByteArray :=
  let b := ByteArray.empty.push version
  let b := pushLe16 b feature
  let b := pushLe32 b 0 -- rcsBitmask
  let b := pushLe32 b 0 -- extRcsBitmask
  pushLe64 b 0          -- delegateBitmask

/-- Builds `0x0D08 SIT_AIMS_ADD_PDN_INFO` (exact `ShannonIms.apk` layout; `695 B` for Cellular IPv6 w/ 2 P-CSCFs). -/
def buildAimsAddPdnInfoReq (info : @& ImsPdnInfo) (offeringType : UInt16 := 0x0023)
    (regStyle : UInt8 := 0) (pdnNew : UInt8 := 1) : ByteArray :=
  -- Collect non-zero IPv4 & IPv6 P-CSCF entries
  let v4s : List UInt32 :=
    (if info.pcscfV4_0 != 0 then [info.pcscfV4_0] else []) ++
    (if info.pcscfV4_1 != 0 then [info.pcscfV4_1] else []) ++
    (if info.pcscfV4_2 != 0 then [info.pcscfV4_2] else [])
  let v6s : List ByteArray :=
    (if hasNonZero info.pcscfV6_0 then [info.pcscfV6_0] else []) ++
    (if hasNonZero info.pcscfV6_1 then [info.pcscfV6_1] else []) ++
    (if hasNonZero info.pcscfV6_2 then [info.pcscfV6_2] else [])
  -- +0x00 pdnType=2 (APN_IMS), +0x01 ipType
  let b := (ByteArray.empty.push 2).push info.pdpType
  -- +0x02..+0x05 imsPdnIpv4 (4B BE), +0x06..+0x15 imsPdnIpv6 (16B BE)
  let b := pushBe32 b info.ueIpv4Be
  let b := appendBytes b info.ueIpv6 16
  -- +0x16 hdInternetEnabled=0x11, +0x17 operatorId=0, +0x18 regStyle, +0x19 pdnNew, +0x1A..+0x1B autoCfg=0
  let b := (((((b.push 0x11).push 0).push regStyle).push pdnNew).push 0).push 0
  -- +0x1C..+0x1D offeringType (u16_le)
  let b := pushLe16 b offeringType
  -- +0x1E regType=0 (VoLTE/IMS), +0x1F initType=0 (DEFAULT), +0x20 imsNetType=1 (Cellular)
  let b := ((b.push 0).push 0).push 1
  -- +0x21..+0x26 wifiMacAddress (6B zeros)
  let b := appendZeros b 6
  -- +0x27 pcscf4Num + 4*pcscf4Num
  let b := b.push v4s.length.toUInt8
  let b := v4s.foldl (fun acc ip => pushBe32 acc ip) b
  -- pcscf6Num + 16*pcscf6Num
  let b := b.push v6s.length.toUInt8
  let b := v6s.foldl (fun acc ip6 => appendBytes acc ip6 16) b
  -- dns (40B): priDns4(4B BE) + priDns6(16B) + secDns4(4B BE) + secDns6(16B)
  let b := pushBe32 b info.dnsV4_0
  let b := appendBytes b info.dnsV6_0 16
  let b := pushBe32 b info.dnsV4_1
  let b := appendBytes b info.dnsV6_1 16
  -- wifiLocInfo(23B) + remEmergRegTimer(4B) + wifiPlmnMtu(10B) + rcsCap(4B) + vendorCap(2B) + extRcsCap(4B) = 47B zeros
  let b := appendZeros b 47
  -- e911AidLen(1B=0) + e911Aid(32B zeros) = 33B zeros
  let b := appendZeros b 33
  -- additionalFieldLen(u16_le = 12) + fixed 500B buffer (12B TLV [01 00 08 00 <u64 0>] + 488B zeros)
  let b := pushLe16 b 12
  let b := pushLe16 (pushLe16 b 1) 8
  let b := pushLe64 b 0
  appendZeros b 488

/-- Builds `0x0D38 SIT_AIMS_DEL_PDN_INFO` (`3 B`: `imsNetType=1 Cellular, pdnType=2 APN_IMS, reason=0`). -/
def buildAimsDelPdnInfoReq (imsNetType : UInt8 := 1) (pdnType : UInt8 := 2) (reasonType : UInt8 := 0) : ByteArray :=
  ByteArray.mk #[imsNetType, pdnType, reasonType]

/-- Builds `0x0D71 SIT_AIMS_SET_PDN_EST_STATUS` (`1 B`: `0=SUCCESS, 1=NO_REG, 2=TMO, 3=NO_VOICE`). -/
def buildAimsSetPdnEstStatusReq (status : UInt8 := 0) : ByteArray :=
  ByteArray.mk #[status]

/-- Builds `0x0D00 SIT_AIMS_DIAL` (exact `679 B` (`0x2A7`) with empty USSD/URN per `aims_aoc_spec.md` §3.4). -/
def buildAimsDialReq (dialAscii : @& ByteArray) (callType : UInt16 := 1) (clirStatus : UInt8 := 0) : ByteArray :=
  let n := if dialAscii.size > 513 then 513 else dialAscii.size
  -- +0x00 callType(u16_le), +0x02 clirStatus(u8), +0x03 numLen(u16_le)
  let b := pushLe16 ((pushLe16 ByteArray.empty callType).push clirStatus) n.toUInt16
  -- +0x05..+0x205 fixed 513-byte zero-padded ASCII dial string
  let b := appendBytes b dialAscii n
  let b := appendZeros b (513 - n)
  -- +0x206..+0x2A6: callFlags(6) + ussdLen(1) + videoRtpPort(2) + dialogInfoId(2) +
  -- ecallHdr(3) + msdData(140) + ecallTail(3) + emergUrnLen(4) = 161 zero bytes -> total 679 B
  appendZeros b 161

/-- Builds `0x0D02 SIT_AIMS_ANSWER` (`6 B`: `callType=1:u16_le, mediaDir=1:u16_le, videoRtpPort=0:u16_le`). -/
def buildAimsAnswerReq (callType : UInt16 := 1) (mediaDir : UInt16 := 1) (videoRtpPort : UInt16 := 0) : ByteArray :=
  pushLe16 (pushLe16 (pushLe16 ByteArray.empty callType) mediaDir) videoRtpPort

/-- Builds `0x0D03 SIT_AIMS_HANGUP` (`3 B`: `callId:u8, callType=1:u8, relReason:u8`).
    `relReason`: `0=NORMAL`, `2=REJECT`, `6=BUSY`. -/
def buildAimsHangupReq (callId : UInt8) (callType : UInt8 := 1) (relReason : UInt8 := 0) : ByteArray :=
  ByteArray.mk #[callId, callType, relReason]

/-- Builds `0x0D0A SIT_AIMS_SEND_DTMF` (`3 B`: `callId:u8, dtmfType:u8 (0=SINGLE/START, 1=STOP), digit:u8`). -/
def buildAimsSendDtmfReq (callId digitAscii : UInt8) (dtmfType : UInt8 := 0) : ByteArray :=
  ByteArray.mk #[callId, dtmfType, digitAscii]

/-- Builds `0x0A05 SIT_SET_AUDIOPATH` (`4 B`: `u32_le audiopath`). -/
def buildSetAudioPathReq (path : UInt32) : ByteArray :=
  pushLe32 ByteArray.empty path

/-- Builds `0x0A09 SIT_SWITCH_VOICE_CALL_AUDIO` (`1 B`: `0=off, 1=on`). -/
def buildSwitchVoiceCallAudioReq (enable : Bool) : ByteArray :=
  ByteArray.mk #[if enable then 1 else 0]

/-- Builds `0x0A0A SIT_SET_AUDIO_CLK` (`1 B`: `0=off, 1=on`). -/
def buildSetAudioClkReq (enable : Bool) : ByteArray :=
  ByteArray.mk #[if enable then 1 else 0]

/-- Builds `0x0A0D SIT_SET_WB_CAPABILITY` (`4 B`: `u32_le wbAmrCap`, `0=NB, 1=WB, 2=SWB/EVS, 3=FB`). -/
def buildSetWbCapabilityReq (wbAmrCap : UInt32 := 2) : ByteArray :=
  pushLe32 ByteArray.empty wbAmrCap

/-- Total bounds-checked parser for `0x0D05 SIT_IND_AIMS_REGISTRATION` (`aims_aoc_spec.md` §3.3).
    Rejects truncated frames (`size < 12`) or out-of-bounds `uriLen`/`reasonLen`. -/
def parseAimsRegInd (p : @& ByteArray) : Option AimsRegInd :=
  if p.size < 12 then none
  else
    let regSt  := byteAt p 0
    let feat   := byteAt p 1
    let fmask  := readLe32 p 2
    let cpRsn  := readLe16 p 6
    let uriLen := (readLe16 p 8).toNat
    let rsnLen := (readLe16 p 10).toNat
    if uriLen > 1000 || rsnLen > 256 || 12 + uriLen + rsnLen > p.size then none
    else some { regState := regSt, feature := feat, featureMask := fmask, cpReason := cpRsn }

/-- Total bounds-checked parser for `0x0D01 SIT_IND_AIMS_CALL_RING` (`aims_aoc_spec.md` §3.4).
    Layout: `+0x00 callType(u16_le), +0x02 callId(u8), +0x03 numLen(u16_le), +0x05 num[numLen]`. -/
def parseAimsCallRingInd (p : @& ByteArray) : Option AimsCallInd :=
  if p.size < 5 then none
  else
    let ctype := readLe16 p 0
    let cid   := byteAt p 2
    let nlen  := (readLe16 p 3).toNat
    if nlen > 513 || 5 + nlen > p.size then none
    else
      let (bcd, blen) := asciiBytesToBcd (sliceBytes p 5 nlen)
      some {
        callId := cid, callType := ctype, rawState := aimsCallEstablishing,
        endCause := 0, peerBcd := bcd, peerLen := blen
      }

/-- Total bounds-checked parser for `0x0D04 SIT_IND_AIMS_CALL_STATUS` (`aims_aoc_spec.md` §3.4).
    Layout: `+0x00 callType(u16_le), +0x02 callId(u8), +0x03 callState(u8), +0x04 isMultiParty(u8),
    +0x05 userCount(u8)`, optional `+0x06 stateReason, +0x07 endCause, +0x08 eccCategory`. -/
def parseAimsCallStatusInd (p : @& ByteArray) : Option AimsCallInd :=
  if p.size < 6 then none
  else
    let ctype := readLe16 p 0
    let cid   := byteAt p 2
    let st    := byteAt p 3
    let multi := byteAt p 4
    let endC  := if multi == 0 && p.size >= 8 then byteAt p 7 else 0
    some { callId := cid, callType := ctype, rawState := st, endCause := endC, peerBcd := 0, peerLen := 0 }

/-! ## 7. Non-Blocking Async VoLTE State Machine -/

inductive AimsPhase where
  | idle
  | stackStarting
  | pdnAdded
  | registered
  | dialing
  | ringingOut
  | incoming
  | active
  | ending
  deriving Inhabited, DecidableEq

def phaseName : AimsPhase → String
  | .idle          => "idle"
  | .stackStarting => "stack_starting"
  | .pdnAdded      => "pdn_added"
  | .registered    => "registered"
  | .dialing       => "dialing"
  | .ringingOut    => "ringing_out"
  | .incoming      => "incoming"
  | .active        => "active"
  | .ending        => "ending"

def phaseToCallState : AimsPhase → UInt8
  | .dialing    => callStateDialing
  | .ringingOut => callStateRingingOut
  | .active     => callStateActive
  | .ending     => callStateEnding
  | .incoming   => callStateIncoming
  | _           => callStateIdle

structure AimsTxReq where
  ch      : UInt8     := 246
  msgId   : UInt16    := 0
  token   : UInt32    := 0
  payload : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

structure AimsState where
  phase          : AimsPhase := .idle
  fmtCh          : UInt8     := 246
  slotId         : UInt8     := 1
  imsPdnUp       : Bool      := false
  imsPdn         : ImsPdnInfo := {}
  aimsReg        : Bool      := false
  regStateRaw    : UInt8     := 0
  regFeatureMask : UInt32    := 0
  regCpReason    : UInt16    := 0
  featSuppVoice  : Bool      := false
  callId         : UInt8     := 0
  audioActive    : Bool      := false
  peerBcd        : UInt64    := 0
  peerLen        : UInt64    := 0
  callStartMs    : UInt64    := 0
  lastErr        : UInt8     := errNone
  lastStepMs     : UInt64    := 0
  nextToken      : UInt32    := 0x0D000100
  rxIndCount     : UInt32    := 0
  rxBadCount     : UInt32    := 0
  txQueue        : List AimsTxReq := []
  deriving Nonempty

initialize aimsStateRef : IO.Ref AimsState ← IO.mkRef {}

private def pushTx (st : AimsState) (msgId : UInt16) (pay : ByteArray) : AimsState :=
  let tok := st.nextToken
  let req : AimsTxReq := { ch := st.fmtCh, msgId := msgId, token := tok, payload := pay }
  -- Bound queue size to 16 to guarantee bounded EL2 memory under any modem stall
  let q := if st.txQueue.length >= 16 then st.txQueue else st.txQueue ++ [req]
  { st with nextToken := tok + 1, txQueue := q }

/-- Peeks the next queued outbound SIT request without removing it. -/
def peekTxReq : BaseIO (Option AimsTxReq) := do
  match (← aimsStateRef.get).txQueue with
  | [] => return none
  | req :: _ => return some req

/-- Drops the head outbound SIT request after successful non-blocking TX. -/
def dropTxReq : BaseIO Unit := do
  let st ← aimsStateRef.get
  match st.txQueue with
  | [] => return ()
  | _ :: rest => aimsStateRef.set { st with txQueue := rest }

/-- Pops the next queued outbound SIT request for `Modem.pollCanaryAndVolte` to send over `FMT_TXQ`. -/
def popTxReq : BaseIO (Option AimsTxReq) := do
  let st ← aimsStateRef.get
  match st.txQueue with
  | [] => return none
  | req :: rest =>
    aimsStateRef.set { st with txQueue := rest }
    return some req

/-- Resets all AIMS/VoLTE state when the modem powers off, crashes, or is canary hard-killed. -/
def onModemReset : BaseIO Unit :=
  aimsStateRef.set {}

/-- Called by `Modem.lean` once the secondary `"ims"` PDN (`cid=18`/`cid=2`) comes up with a
    valid parsed `292 B` `ImsPdnInfo`. Kicks off exact `ShannonIms` startup:
    `0x0D39` (`STACK_START`) -> on RSP: `0x0D07` (`HIDDEN_MENU`) -> `0x0D27` (`SELF_CAP`) ->
    `0x0D08` (`ADD_PDN_INFO`, 695 B) -> `0x0D71` (`SET_PDN_EST_STATUS=0`). -/
def onImsPdnUp (fmtCh slotId : UInt8) (info : ImsPdnInfo) : BaseIO Unit := do
  let now ← Hal.timeMs
  let st0 ← aimsStateRef.get
  let mut st : AimsState := {
    st0 with
    fmtCh := fmtCh,
    slotId := slotId,
    imsPdnUp := true,
    imsPdn := info,
    aimsReg := false,
    regStateRaw := 0,
    regCpReason := 0,
    audioActive := false,
    callId := 0,
    peerBcd := 0,
    peerLen := 0,
    lastErr := errNone,
    lastStepMs := now,
    phase := .stackStarting,
    txQueue := []
  }
  -- Exact `ShannonIms.apk` `RegistrationAdaptor.sendStackStartReq(slotId, simReady=1)`:
  -- byte[0]=simReady (1), byte[1]=stackType (slotId + 1: 1=Slot 0, 2=Slot 1 eSIM).
  st := pushTx st sitAimsStackStart (buildAimsStackStartReq 1 (slotId + 1))
  st := pushTx st sitSetWbCapability (buildSetWbCapabilityReq 2)
  aimsStateRef.set st

/-- Called by `Modem.lean` when the `"ims"` PDN drops (clean `0x0D38` -> `0x0D3A` teardown). -/
def onImsPdnDown : BaseIO Unit := do
  let st0 ← aimsStateRef.get
  let mut st := st0
  if st.imsPdnUp then
    st := pushTx st sitAimsDelPdnInfo (buildAimsDelPdnInfoReq 1 2 0)
    st := pushTx st sitAimsStackStop (buildAimsStackStopReq 1 (st.slotId + 1))
  aimsStateRef.set {
    st with
    imsPdnUp := false, aimsReg := false, audioActive := false,
    callId := 0, peerBcd := 0, peerLen := 0, phase := .idle
  }

/-- Queues `0x0D38` (`DEL_PDN_INFO`) + `0x0D3A` (`AIMS_STACK_STOP`) + `0x091A(3)` (`turnOnIms`)
    when running data/SMS-only (`ims=standby`) so Exynos 5400 CP keeps `0x091A=3` for Google Fi
    LTE IPv4 downlink without firing its 60s Voice-Centric EMM detach timer (`reg=20`). -/
def queueQuiesceUnusedIms (ch slotId : UInt8) : BaseIO Unit := do
  let now ← Hal.timeMs
  let st0 ← aimsStateRef.get
  let stBase := {
    st0 with
    fmtCh := ch, slotId := slotId,
    imsPdnUp := false, aimsReg := false, audioActive := false,
    callId := 0, peerBcd := 0, peerLen := 0, phase := .idle, lastStepMs := now
  }
  let st1 := pushTx stBase sitAimsDelPdnInfo (buildAimsDelPdnInfoReq 1 2 0)
  let st2 := pushTx st1 sitAimsStackStop (buildAimsStackStopReq 1 (slotId + 1))
  let st3 := pushTx st2 sitSetVoiceOperation (buildSetVoiceOperationReq true)
  aimsStateRef.set st3

/-- Queues CP voice audio activation (`0x0A0A clk=1` + `0x0A0D wb=2` + `0x0A05 path=1` + `0x0A09=1`). -/
private def queueVoiceAudioOn (st : AimsState) : AimsState :=
  let st1 := pushTx st sitSetAudioClk (buildSetAudioClkReq true)
  let st2 := pushTx st1 sitSetWbCapability (buildSetWbCapabilityReq 2)
  let st3 := pushTx st2 sitSetAudioPath (buildSetAudioPathReq 1)
  pushTx st3 sitSwitchVoiceCallAudio (buildSwitchVoiceCallAudioReq true)

/-- Queues CP voice audio deactivation (`0x0A09=0` + `0x0A0A clk=0`). -/
private def queueVoiceAudioOff (st : AimsState) : AimsState :=
  let st1 := pushTx st sitSwitchVoiceCallAudio (buildSwitchVoiceCallAudioReq false)
  pushTx st1 sitSetAudioClk (buildSetAudioClkReq false)

/-- Maps Exynos 5400 `0x0D04` `callState` (`aims_aoc_spec.md` §3.4) into our state machine phase:
    `0=IDLE, 1=INITIATED, 2=NEGOTIATING, 3=ESTABLISHING, 4=ESTABLISHED, 5=RENEGOTIATING,
     6=REESTABLISHING, 7=TERMINATING, 8=TERMINATED, 9=HOLDING, 10=HELD, 11=RESUMING`. -/
private def applyCallStatus (st : AimsState) (ci : AimsCallInd) (nowMs : UInt64) : AimsState :=
  let nextCid := if ci.callId != 0 then ci.callId else st.callId
  let nextBcd := if ci.peerLen > 0 then ci.peerBcd else st.peerBcd
  let nextLen := if ci.peerLen > 0 then ci.peerLen else st.peerLen
  match ci.rawState with
  | 1 | 2 => -- INITIATED / NEGOTIATING
    { st with phase := .dialing, callId := nextCid, peerBcd := nextBcd, peerLen := nextLen }
  | 3 => -- ESTABLISHING (ringing out on MO; keep incoming on MT)
    let p' := if st.phase == .incoming then .incoming else .ringingOut
    { st with phase := p', callId := nextCid, peerBcd := nextBcd, peerLen := nextLen }
  | 4 | 5 | 6 | 9 | 10 | 11 => -- ESTABLISHED / active media states
    let st1 := { st with
      phase := .active, callId := nextCid, peerBcd := nextBcd, peerLen := nextLen,
      audioActive := true, callStartMs := if st.callStartMs == 0 then nowMs else st.callStartMs,
      lastErr := errNone
    }
    if !st.audioActive then queueVoiceAudioOn st1 else st1
  | 7 => -- TERMINATING
    let st1 := { st with phase := .ending, audioActive := false, callStartMs := 0, lastStepMs := nowMs }
    if st.audioActive then queueVoiceAudioOff st1 else st1
  | 0 | 8 => -- IDLE / TERMINATED
    let st1 := { st with
      phase := if st.aimsReg then .registered else (if st.imsPdnUp then .pdnAdded else .idle),
      callId := 0, peerBcd := 0, peerLen := 0, audioActive := false, callStartMs := 0
    }
    if st.audioActive then queueVoiceAudioOff st1 else st1
  | _ => st

/-- Processes a single already-copied EL2 SIT response (`msgType=1`) or indication (`msgType=2`)
    for `0x0Dxx` / `0x0Axx` forwarded by `Modem.lean` AFTER `ModemCanary.inspectSitFrame` passes. -/
def handleSitFrame (msgType : UInt8) (msgId : UInt16) (err : UInt8) (payload : @& ByteArray) : BaseIO Unit := do
  let now ← Hal.timeMs
  let st ← aimsStateRef.get
  if msgType == sitMsgTypeRsp then
    if msgId == sitAimsStackStart then
      if err == 0 && st.imsPdnUp then
        -- Exact `ShannonIms` startup: `0x091A(3)` (`turnOnIms`; `0x091A=0` breaks Fi LTE DL) +
        -- `0x092F(3)` (IMS PS Voice Preferred) + 2-chunk `HiddenMenuBuilder` `0x0D07`
        -- (`more=1` core/UA + `more=0` CpIms/IPSec/OMA-DM) -> `0x0D27` (SELF_CAP) -> `0x0D08` -> `0x0D71`
        let st0 := pushTx { st with phase := .pdnAdded, lastStepMs := now, lastErr := errNone }
          sitSetVoiceOperation (buildSetVoiceOperationReq true)
        let st0b := pushTx st0 sitSetPreferredCallCapa (buildSetPreferredCallCapaReq 3)
        let st1 := pushTx st0b sitAimsHiddenMenu buildFiHiddenMenuChunk1
        let st1b := pushTx st1 sitAimsHiddenMenu buildFiHiddenMenuChunk2
        let st2 := pushTx st1b sitAimsSetSelfCapability (buildAimsSetSelfCapReq 0x0023 1)
        let st3 := pushTx st2 sitAimsAddPdnInfo (buildAimsAddPdnInfoReq st.imsPdn 0x0023 0 1)
        let st4 := pushTx st3 sitAimsSetPdnEstStatus (buildAimsSetPdnEstStatusReq 0)
        aimsStateRef.set st4
      else if err != 0 then
        aimsStateRef.set { st with phase := .idle, lastErr := errStackStartFail }
    else if msgId == sitAimsAddPdnInfo then
      if err != 0 then
        aimsStateRef.set { st with lastErr := errAddPdnFail }
      else
        aimsStateRef.set { st with phase := if st.aimsReg then .registered else .pdnAdded, lastStepMs := now }
    else if msgId == sitAimsDial then
      if err != 0 then
        aimsStateRef.set { st with
          phase := if st.aimsReg then .registered else .idle,
          callId := 0, peerBcd := 0, peerLen := 0, audioActive := false,
          lastErr := errDialFail
        }
      else
        let cid := if payload.size >= 1 && byteAt payload 0 != 0 then byteAt payload 0 else (if st.callId != 0 then st.callId else 1)
        aimsStateRef.set { st with callId := cid, lastErr := errNone }
    else if msgId == sitAimsAnswer then
      if err != 0 then
        aimsStateRef.set { st with lastErr := errAnswerFail }
      else
        let st1 := { st with phase := .active, audioActive := true, callStartMs := if st.callStartMs == 0 then now else st.callStartMs, lastErr := errNone }
        aimsStateRef.set (if !st.audioActive then queueVoiceAudioOn st1 else st1)
    else if msgId == sitAimsHangup then
      let st1 := { st with
        phase := if st.aimsReg then .registered else (if st.imsPdnUp then .pdnAdded else .idle),
        callId := 0, peerBcd := 0, peerLen := 0, audioActive := false, callStartMs := 0,
        lastErr := if err != 0 then errHangupFail else errNone
      }
      aimsStateRef.set (if st.audioActive then queueVoiceAudioOff st1 else st1)
    return ()

  if msgType != sitMsgTypeInd then return ()
  let stCount := { st with rxIndCount := st.rxIndCount + 1 }

  if msgId == sitIndAimsRegistration then
    match parseAimsRegInd payload with
    | none =>
      aimsStateRef.set { stCount with rxBadCount := stCount.rxBadCount + 1 }
    | some ri =>
      let isReg := ri.regState == aimsRegVolteRegistered
      let nextPhase : AimsPhase :=
        if isReg then
          match stCount.phase with
          | .idle | .stackStarting | .pdnAdded => .registered
          | other => other
        else
          match stCount.phase with
          | .registered => if stCount.imsPdnUp then .pdnAdded else .idle
          | other => other
      let stBase : AimsState := { stCount with
        aimsReg := isReg,
        regStateRaw := ri.regState,
        regFeatureMask := ri.featureMask,
        regCpReason := ri.cpReason,
        phase := nextPhase,
        lastErr := if isReg then errNone else (if ri.cpReason != 0 then errRegFailed else stCount.lastErr)
      }
      -- Anti-stall guard: on `IMS_SERVICE_REGISTER_FAIL` (`cpReason=5`), NEVER send `0x091A=0`
      -- (hardware-verified to disable IMS PDN and break Google Fi LTE IPv4 downlink). Instead,
      -- tear down the failed AIMS trial cleanly (`0x0D38` DEL_PDN_INFO + `0x0D3A` STACK_STOP)
      -- while keeping `0x091A=3` so CP stops repeating the 60s Voice-Centric EMM detach loop.
      let stFinal :=
        if !isReg && ri.cpReason == 5 then
          let stStop0 := { stBase with imsPdnUp := false, phase := .idle }
          let stStop1 := pushTx stStop0 sitAimsDelPdnInfo (buildAimsDelPdnInfoReq 1 2 0)
          let stStop2 := pushTx stStop1 sitAimsStackStop (buildAimsStackStopReq 1 (stBase.slotId + 1))
          pushTx stStop2 sitSetVoiceOperation (buildSetVoiceOperationReq true)
        else stBase
      aimsStateRef.set stFinal
  else if msgId == sitIndAimsFeatSupp then
    -- `0x0D75 RilIndFeatSupp` (`4 B`: `callId, featType=6 Voice, featLen=1, featVal=1`)
    let vOk := payload.size >= 4 && byteAt payload 1 == 6 && byteAt payload 3 != 0
    aimsStateRef.set { stCount with featSuppVoice := stCount.featSuppVoice || vOk }
  else if msgId == sitIndAimsCallRing then
    match parseAimsCallRingInd payload with
    | none =>
      aimsStateRef.set { stCount with rxBadCount := stCount.rxBadCount + 1 }
    | some ci =>
      if stCount.phase == .registered || stCount.phase == .pdnAdded || stCount.phase == .incoming then
        let cid := if ci.callId != 0 then ci.callId else 1
        aimsStateRef.set { stCount with
          phase := .incoming,
          callId := cid,
          peerBcd := if ci.peerLen > 0 then ci.peerBcd else stCount.peerBcd,
          peerLen := if ci.peerLen > 0 then ci.peerLen else stCount.peerLen,
          lastErr := errNone
        }
      else
        aimsStateRef.set stCount
  else if msgId == sitIndAimsCallStatus then
    match parseAimsCallStatusInd payload with
    | none =>
      aimsStateRef.set { stCount with rxBadCount := stCount.rxBadCount + 1 }
    | some ci =>
      aimsStateRef.set (applyCallStatus stCount ci now)
  else
    aimsStateRef.set stCount

/-- Periodic non-blocking tick called from `Modem.pollCanaryAndVolte`. -/
def stepTick (nowMs : UInt64) : BaseIO Unit := do
  let st ← aimsStateRef.get
  -- Recover cleanly if an Ending state didn't get a final `0x0D04 TERMINATED` within 3s
  if st.phase == .ending && st.lastStepMs != 0 && nowMs >= st.lastStepMs + 3000 then
    aimsStateRef.set { st with
      phase := if st.aimsReg then .registered else (if st.imsPdnUp then .pdnAdded else .idle),
      callId := 0, peerBcd := 0, peerLen := 0, audioActive := false, callStartMs := 0
    }

/-! ## 8. Public VoLTE Call Control & UI APIs -/

def isImsPdnUp : BaseIO Bool :=
  return (← aimsStateRef.get).imsPdnUp

def isRegistered : BaseIO Bool := do
  let st ← aimsStateRef.get
  return st.imsPdnUp && st.aimsReg

def isAudioActive : BaseIO Bool :=
  return (← aimsStateRef.get).audioActive

def getCallElapsedSec : BaseIO UInt32 := do
  let st ← aimsStateRef.get
  if st.phase != .active || st.callStartMs == 0 then return 0
  let now ← Hal.timeMs
  if now <= st.callStartMs then return 0
  return ((now - st.callStartMs) / 1000).toUInt32

/-- Returns `(imsPdnUp, aimsReg, callState, callId, audioActive, peerBcd, peerLen, lastErr)`. -/
def getVolteUiStatus : BaseIO (Bool × Bool × UInt8 × UInt8 × Bool × UInt64 × UInt64 × UInt8) := do
  let st ← aimsStateRef.get
  return (st.imsPdnUp, st.aimsReg, phaseToCallState st.phase, st.callId, st.audioActive,
          st.peerBcd, st.peerLen, st.lastErr)

def startOutgoingCall (dialBcd dialLen : UInt64) : BaseIO Bool := do
  let st ← aimsStateRef.get
  if !st.imsPdnUp || !st.aimsReg then
    aimsStateRef.set { st with lastErr := errNotRegistered }
    return false
  if st.phase != .registered then
    aimsStateRef.set { st with lastErr := errBusy }
    return false
  let ascii := bcdToAsciiBytes dialBcd dialLen
  if ascii.size == 0 then
    aimsStateRef.set { st with lastErr := errBadNumber }
    return false
  let now ← Hal.timeMs
  let st1 : AimsState := {
    st with
    phase := .dialing,
    callId := 1,
    peerBcd := dialBcd,
    peerLen := if dialLen > 15 then 15 else dialLen,
    callStartMs := 0,
    lastStepMs := now,
    lastErr := errNone
  }
  aimsStateRef.set (pushTx st1 sitAimsDial (buildAimsDialReq ascii 1 0))
  return true

def answerIncomingCall : BaseIO Bool := do
  let st ← aimsStateRef.get
  if st.phase != .incoming then
    aimsStateRef.set { st with lastErr := errAnswerFail }
    return false
  let cid := if st.callId != 0 then st.callId else 1
  let now ← Hal.timeMs
  let st1 : AimsState := {
    st with
    callId := cid,
    lastStepMs := now,
    lastErr := errNone
  }
  aimsStateRef.set (pushTx st1 sitAimsAnswer (buildAimsAnswerReq 1 1 0))
  return true

def hangupOrDecline : BaseIO Bool := do
  let st ← aimsStateRef.get
  match st.phase with
  | .dialing | .ringingOut | .incoming | .active =>
    let cid := if st.callId != 0 then st.callId else 1
    let relReason : UInt8 := if st.phase == .incoming then 2 else 0 -- 2=REJECT, 0=NORMAL
    let now ← Hal.timeMs
    let st1 : AimsState := {
      st with
      phase := .ending,
      audioActive := false,
      callStartMs := 0,
      lastStepMs := now,
      lastErr := errNone
    }
    let st2 := if st.audioActive then queueVoiceAudioOff st1 else st1
    aimsStateRef.set (pushTx st2 sitAimsHangup (buildAimsHangupReq cid 1 relReason))
    return true
  | _ => return false

def sendDtmf (digitAscii : UInt8) : BaseIO Bool := do
  let st ← aimsStateRef.get
  if st.phase != .active then return false
  let isDigit := (digitAscii >= 0x30 && digitAscii <= 0x39) || digitAscii == 0x2A || digitAscii == 0x23
  if !isDigit then return false
  let cid := if st.callId != 0 then st.callId else 1
  aimsStateRef.set (pushTx st sitAimsSendDtmf (buildAimsSendDtmfReq cid digitAscii 0))
  return true

/-- Strictly ZERO-PII status string (never prints peer numbers, IPs, P-Associated-URI, IMPI/IMPU, or IMSI). -/
def formatStatus : BaseIO String := do
  let st ← aimsStateRef.get
  return "AIMS: phase=" ++ phaseName st.phase ++
    " imsPdn=" ++ (if st.imsPdnUp then "1" else "0") ++
    " cid=" ++ Nat.repr st.imsPdn.cid.toNat ++
    " pdpT=" ++ Nat.repr st.imsPdn.pdpType.toNat ++
    " ueV6=" ++ (if st.imsPdn.hasUeIpv6 then "1" else "0") ++
    " pcscfV4=" ++ Nat.repr st.imsPdn.pcscfV4Count ++
    " pcscfV6=" ++ Nat.repr st.imsPdn.pcscfV6Count ++
    " mtu=" ++ Nat.repr st.imsPdn.mtu.toNat ++
    " reg=" ++ (if st.aimsReg then "1" else "0") ++
    " regSt=" ++ Nat.repr st.regStateRaw.toNat ++
    " cpRsn=" ++ Nat.repr st.regCpReason.toNat ++
    " vSupp=" ++ (if st.featSuppVoice then "1" else "0") ++
    " feat=" ++ Console.hex64Str st.regFeatureMask.toUInt64 ++
    " callSt=" ++ Nat.repr (phaseToCallState st.phase).toNat ++
    " callId=" ++ Nat.repr st.callId.toNat ++
    " aud=" ++ (if st.audioActive then "1" else "0") ++
    " err=" ++ Nat.repr st.lastErr.toNat ++
    " rxInd=" ++ Nat.repr st.rxIndCount.toNat ++
    " rxBad=" ++ Nat.repr st.rxBadCount.toNat ++ "\n"

/-! ## 9. Kernel-Checked `decide` Proofs on Exact `aims_aoc_spec.md` Encoders & Bounds-Checked Parsers -/

theorem parseSitImsDataCallRsp_rejects_short :
    (parseSitImsDataCallRsp (zeroBytes 67)).isNone = true := by
  decide

set_option maxRecDepth 2048 in
theorem parseSitImsDataCallRsp_valid_v6_pcscf :
    (let p0 := zeroBytes 292
     let p1 := setByteAt (setByteAt (setByteAt (setByteAt (setByteAt p0 2 18) 3 2) 4 2) 9 0x20) 10 0x01
     let p2 := setByteAt (setByteAt (setByteAt p1 0x42 2) 0x4F 0xFD) 0x50 0x00
     let p3 := setByteAt (setByteAt p2 0x5F 0xFD) 0x60 0x00
     let p4 := setByteAt (setByteAt p3 0x7F 0x9C) 0x80 0x05 -- MTU = 1436 (0x059C)
     match parseSitImsDataCallRsp p4 with
     | some info => info.cid == 18 && info.pdpType == 2 && info.pcscfType == 2 &&
                    info.pcscfV6Count == 2 && info.mtu == 1436
     | none => false) = true := by
  decide

theorem aims_stack_start_stop_2b :
    (let s := buildAimsStackStartReq 2 1
     let t := buildAimsStackStopReq 2 1
     s.size == 2 && byteAt s 0 == 2 && byteAt s 1 == 1 &&
     t.size == 2 && byteAt t 0 == 2 && byteAt t 1 == 1) = true := by
  decide

theorem aims_hidden_menu_default_9b :
    (let h := buildDefaultAimsHiddenMenuReq
     h.size == 9 && byteAt h 0 == 0 && readLe16 h 1 == 6 &&
     readLe16 h 3 == 0x0309 && readLe32 h 5 == 1) = true := by
  decide

theorem aims_hidden_menu_str_and_voice_op :
    (let hs := buildAimsHiddenMenuReq [.strItem 0x0304 (ByteArray.mk #[0x47, 0x6F])] 1
     let vo := buildSetVoiceOperationReq true
     let v0 := buildSetVoiceOperationReq false
     let pc := buildSetPreferredCallCapaReq 3
     hs.size == 9 && byteAt hs 0 == 1 && readLe16 hs 1 == 6 &&
     readLe16 hs 3 == 0x0304 && byteAt hs 7 == 0x23 && byteAt hs 8 == 0x23 &&
     vo.size == 4 && readLe32 vo 0 == 3 &&
     v0.size == 4 && readLe32 v0 0 == 0 &&
     pc.size == 4 && readLe32 pc 0 == 3) = true := by
  decide

set_option maxRecDepth 4096 in
theorem aims_hidden_menu_fi_chunk2_valid :
    (let h2 := buildFiHiddenMenuChunk2
     h2.size == 3 + 23 * 6 && byteAt h2 0 == 0 && readLe16 h2 1 == 23 * 6 &&
     readLe16 h2 3 == 0x000A && readLe32 h2 5 == 5060) = true := by
  decide

theorem aims_set_self_cap_19b :
    (let c := buildAimsSetSelfCapReq 0x0023 1
     c.size == 19 && byteAt c 0 == 1 && readLe16 c 1 == 0x0023) = true := by
  decide

set_option maxRecDepth 4096 in
theorem aims_add_pdn_info_695b_for_2_pcscf6 :
    (let v6a := setByteAt (zeroBytes 16) 0 0xFD
     let v6b := setByteAt (zeroBytes 16) 0 0xFD
     let info : ImsPdnInfo := {
       cid := 18, active := 2, pdpType := 2, ueIpv6 := setByteAt (zeroBytes 16) 0 0x20,
       pcscfType := 2, pcscfV6_0 := v6a, pcscfV6_1 := v6b, mtu := 1436
     }
     let req := buildAimsAddPdnInfoReq info 0x0023 0 1
     req.size == 695 && byteAt req 0 == 2 && byteAt req 1 == 2 &&
     byteAt req 0x16 == 0x11 && readLe16 req 0x1C == 0x0023 &&
     byteAt req 0x20 == 1 && byteAt req 0x27 == 0 && byteAt req 0x28 == 2 &&
     readLe16 req 193 == 12) = true := by
  decide

set_option maxRecDepth 4096 in
theorem aims_dial_679b :
    (let req := buildAimsDialReq (ByteArray.mk #[0x35, 0x35, 0x35]) 1 0
     req.size == 679 && readLe16 req 0 == 1 && byteAt req 2 == 0 &&
     readLe16 req 3 == 3 && byteAt req 5 == 0x35 && byteAt req 7 == 0x35) = true := by
  decide

theorem aims_answer_hangup_dtmf_audio_sizes :
    ((buildAimsAnswerReq 1 1 0).size == 6 &&
     (buildAimsHangupReq 1 1 0).size == 3 &&
     (buildAimsSendDtmfReq 1 0x35 0).size == 3 &&
     (buildAimsDelPdnInfoReq 1 2 0).size == 3 &&
     (buildAimsSetPdnEstStatusReq 0).size == 1 &&
     (buildSetAudioPathReq 1).size == 4 &&
     (buildSwitchVoiceCallAudioReq true).size == 1 &&
     (buildSetAudioClkReq true).size == 1 &&
     (buildSetWbCapabilityReq 2).size == 4) = true := by
  decide

theorem parseAimsRegInd_rejects_truncated_and_overflow :
    ((parseAimsRegInd (ByteArray.mk #[2, 1, 0, 0, 0, 0, 0, 0])).isNone &&
     (parseAimsRegInd (ByteArray.mk #[2, 1, 1, 0, 0, 0, 0, 0, 50, 0, 0, 0])).isNone) = true := by
  decide

theorem parseAimsRegInd_accepts_registered :
    (match parseAimsRegInd (ByteArray.mk #[2, 1, 0x23, 0, 0, 0, 0, 0, 0, 0, 0, 0]) with
     | some ri => ri.regState == 2 && ri.feature == 1 && ri.featureMask == 0x23 && ri.cpReason == 0
     | none => false) = true := by
  decide

theorem parseAimsCallRingInd_rejects_overflow_len :
    (parseAimsCallRingInd (ByteArray.mk #[1, 0, 1, 20, 0, 0x35, 0x35])).isNone = true := by
  decide

theorem parseAimsCallStatusInd_rejects_truncated :
    (parseAimsCallStatusInd (ByteArray.mk #[1, 0, 1, 4, 0])).isNone = true := by
  decide

theorem bcd_roundtrip_5550100 :
    (let asc := bcdToAsciiBytes 0x5550100 7
     let (bcd, len) := asciiBytesToBcd asc
     bcd == 0x5550100 && len == 7) = true := by
  decide

theorem isim_open_channel_roundtrip :
    (let aid := ByteArray.mk #[0xA0, 0x00, 0x00, 0x00, 0x87, 0x10, 0x04]
     let req := buildOpenSimChannelReq aid
     req.size == 17 && byteAt req 0 == 7 && byteAt req 1 == 0xA0 && byteAt req 7 == 0x04) = true := by
  decide

set_option maxRecDepth 2048 in
theorem data_profile_and_setup_ims_pcscf_req_2 :
    (let prof := buildSetDataProfileReqBytes (ByteArray.mk #[0x69, 0x6D, 0x73]) 2 2 2 0x40
     let call := buildSetupDataCallReqBytes 18 14 3 2 (ByteArray.mk #[0x69, 0x6D, 0x73]) 2
     prof.size == 234 && byteAt prof 0 == 2 && byteAt prof 222 == 0x40 &&
     call.size == 234 && byteAt call 0 == 18 && byteAt call 3 == 2 &&
     byteAt call 206 == 3 && byteAt call 207 == 2) = true := by
  decide

/-! ## 10. Deterministic QEMU Self-Test (`runSelfTest`) -/

private def drainAllTx : BaseIO (List AimsTxReq) := do
  let mut acc : List AimsTxReq := []
  for _ in [:32] do
    match ← popTxReq with
    | some r => acc := r :: acc
    | none => break
  return acc.reverse

/-- Deterministic QEMU self-test verifying:
    1) Dual-PDN `292 B` `"ims"` P-CSCF parsing (2 IPv6 P-CSCFs, MTU 1436) + `0x0D39` -> `0x0D07` ->
       `0x0D27` -> `0x0D08` (695 B) -> `0x0D71` -> `0x0D05` (`regState=2 VOLTE_REGISTERED`)
    2) Outbound call (`startOutgoingCall` -> `0x0D00` 679 B -> `0x0D04` establishing/established +
       CP audio `0x0A0A`/`0x0A05`/`0x0A09` -> `0x0D0A` DTMF -> `0x0D03` hangup)
    3) Inbound call (`0x0D01` ring -> `answerIncomingCall` -> `0x0D02` 6 B -> active + audio ->
       `0x0D04` `TERMINATED`)
    4) Malformed/truncated indication bounds rejection (zero crash, `rxBadCount` increments)
    Restores clean state at exit. -/
def runSelfTest : BaseIO Bool := do
  let saved ← aimsStateRef.get
  onModemReset
  -- 1. Build synthetic 292 B IMS PDN response (RFC 3849 test prefix 2001:db8::, 2 P-CSCF IPv6s, MTU 1436)
  let mut p := zeroBytes 292
  p := setByteAt (setByteAt (setByteAt p 2 18) 3 2) 4 2 -- cid=18, active=2, pdpType=2 (IPv6)
  p := setByteAt (setByteAt (setByteAt (setByteAt (setByteAt p 9 0x20) 10 0x01) 11 0x0D) 12 0xB8) 24 0x01
  p := setByteAt p 0x19 2
  p := setByteAt (setByteAt (setByteAt (setByteAt (setByteAt p 0x1E 0x20) 0x1F 0x01) 0x20 0x0D) 0x21 0xB8) 0x2D 0x53
  p := setByteAt p 0x42 2
  p := setByteAt (setByteAt (setByteAt (setByteAt (setByteAt p 0x4F 0x20) 0x50 0x01) 0x51 0x0D) 0x52 0xB8) 0x5E 0x10
  p := setByteAt (setByteAt (setByteAt (setByteAt (setByteAt p 0x5F 0x20) 0x60 0x01) 0x61 0x0D) 0x62 0xB8) 0x6E 0x11
  p := setLe32 p 0x7F 1436
  let some pdn := parseSitImsDataCallRsp p | do
    aimsStateRef.set saved
    return false
  let pdnOk := pdn.cid == 18 && pdn.hasUeIpv6 && pdn.pcscfV6Count == 2 && pdn.mtu == 1436

  -- 2. Exact ShannonIms startup sequence & 0x0D05 registration (`regState=2`)
  onImsPdnUp 246 1 pdn
  let txBoot ← drainAllTx
  let bootTxOk := txBoot.any (fun r => r.msgId == sitAimsStackStart && r.payload.size == 2)
  handleSitFrame sitMsgTypeRsp sitAimsStackStart 0 (ByteArray.emptyWithCapacity 0)
  let txPdn ← drainAllTx
  let pdnTxOk := txPdn.any (fun r => r.msgId == sitSetVoiceOperation && r.payload.size == 4) &&
                 txPdn.any (fun r => r.msgId == sitSetPreferredCallCapa && r.payload.size == 4) &&
                 txPdn.any (fun r => r.msgId == sitAimsHiddenMenu && byteAt r.payload 0 == 1 && r.payload.size > 100) &&
                 txPdn.any (fun r => r.msgId == sitAimsHiddenMenu && byteAt r.payload 0 == 0 && r.payload.size == 141) &&
                 txPdn.any (fun r => r.msgId == sitAimsSetSelfCapability && r.payload.size == 19) &&
                 txPdn.any (fun r => r.msgId == sitAimsAddPdnInfo && r.payload.size == 695) &&
                 txPdn.any (fun r => r.msgId == sitAimsSetPdnEstStatus && r.payload.size == 1)
  handleSitFrame sitMsgTypeInd sitIndAimsFeatSupp 0 (ByteArray.mk #[0, 6, 1, 1])
  handleSitFrame sitMsgTypeInd sitIndAimsRegistration 0
    (ByteArray.mk #[2, 1, 0x23, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  let regOk ← isRegistered

  -- 3. Outbound call lifecycle (RFC 555-0100 synthetic test digits)
  let dialOk ← startOutgoingCall 0x5550100 7
  let txDial ← drainAllTx
  let dialTxOk := txDial.any (fun r => r.msgId == sitAimsDial && r.payload.size == 679)
  handleSitFrame sitMsgTypeRsp sitAimsDial 0 (ByteArray.mk #[1])
  handleSitFrame sitMsgTypeInd sitIndAimsCallStatus 0 (ByteArray.mk #[1, 0, 1, 3, 0, 0, 0, 0, 0]) -- ESTABLISHING
  let (_, _, csRing, _, audRing, _, _, _) ← getVolteUiStatus
  let ringOutOk := csRing == callStateRingingOut && !audRing
  handleSitFrame sitMsgTypeInd sitIndAimsCallStatus 0 (ByteArray.mk #[1, 0, 1, 4, 0, 0, 0, 0, 0]) -- ESTABLISHED
  let txAudOn ← drainAllTx
  let (_, _, csAct, _, audAct, _, _, _) ← getVolteUiStatus
  let activeOk := csAct == callStateActive && audAct &&
                  txAudOn.any (fun r => r.msgId == sitSetAudioPath && r.payload.size == 4) &&
                  txAudOn.any (fun r => r.msgId == sitSwitchVoiceCallAudio && r.payload.size == 1)
  let dtmfOk ← sendDtmf 0x35 -- '5'
  let txDtmf ← drainAllTx
  let dtmfTxOk := txDtmf.any (fun r => r.msgId == sitAimsSendDtmf && r.payload.size == 3)
  let hupOk ← hangupOrDecline
  let txHup ← drainAllTx
  handleSitFrame sitMsgTypeRsp sitAimsHangup 0 (ByteArray.emptyWithCapacity 0)
  let (_, _, csIdle1, _, audOff1, _, _, _) ← getVolteUiStatus
  let outEndOk := hupOk && txHup.any (fun r => r.msgId == sitAimsHangup && r.payload.size == 3) &&
                  csIdle1 == callStateIdle && !audOff1

  -- 4. Inbound call lifecycle (`0x0D01`: callType:u16=1, callId=2, numLen:u16=7, "5550199")
  let ringPay := ByteArray.mk #[1, 0, 2, 7, 0, 0x35, 0x35, 0x35, 0x30, 0x31, 0x39, 0x39]
  handleSitFrame sitMsgTypeInd sitIndAimsCallRing 0 ringPay
  let (_, _, csInc, cidInc, _, bcdInc, lenInc, _) ← getVolteUiStatus
  let incOk := csInc == callStateIncoming && cidInc == 2 && bcdInc == 0x5550199 && lenInc == 7
  let ansOk ← answerIncomingCall
  let txAns ← drainAllTx
  handleSitFrame sitMsgTypeRsp sitAimsAnswer 0 (ByteArray.emptyWithCapacity 0)
  let _ ← drainAllTx
  let (_, _, csIncAct, _, audIncAct, _, _, _) ← getVolteUiStatus
  let incActOk := ansOk && txAns.any (fun r => r.msgId == sitAimsAnswer && r.payload.size == 6) &&
                  csIncAct == callStateActive && audIncAct
  handleSitFrame sitMsgTypeInd sitIndAimsCallStatus 0 (ByteArray.mk #[1, 0, 2, 8, 0, 0, 0, 16, 0]) -- TERMINATED
  let _ ← drainAllTx
  let (_, _, csIdle2, _, audOff2, _, _, _) ← getVolteUiStatus
  let incEndOk := csIdle2 == callStateIdle && !audOff2

  -- 5. Malformed / truncated indication bounds rejection
  let badBefore := (← aimsStateRef.get).rxBadCount
  handleSitFrame sitMsgTypeInd sitIndAimsRegistration 0 (ByteArray.mk #[2, 1, 0, 0])
  handleSitFrame sitMsgTypeInd sitIndAimsCallRing 0 (ByteArray.mk #[1, 0, 1, 50, 0, 0x31])
  handleSitFrame sitMsgTypeInd sitIndAimsCallStatus 0 (ByteArray.mk #[1, 0, 1, 4])
  let badAfter := (← aimsStateRef.get).rxBadCount
  let boundsOk := badAfter == badBefore + 3

  aimsStateRef.set saved
  return pdnOk && bootTxOk && pdnTxOk && regOk && dialOk && dialTxOk &&
         ringOutOk && activeOk && dtmfOk && dtmfTxOk && outEndOk &&
         incOk && incActOk && incEndOk && boundsOk

end ModemAims

end SiloEl2
