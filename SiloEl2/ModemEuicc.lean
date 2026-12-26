import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloEl2.ModemEuicc — Pure Lean 4 GSMA SGP.22 Read-Only `ISD-R` eUICC Driver

Pure-Lean GSMA SGP.22 eUICC read-only `ISD-R` inspection driver over Exynos 5400 SIT UICC
logical-channel APDUs (`0x020D` / `0x020E` / `0x020F`), including:
  1. Standard GSMA `ISD-R` Application Identifier (`A0 00 00 05 59 10 10 FF FF FF FF 89 00 00 01 00`)
     and total bounds-checked `LPA:1$` Activation Code parser (SGP.22 §4.1).
  2. Exynos 5400 SIT UICC logical-channel builders/parsers (`0x020D SIT_OPEN_LOGICAL_CHANNEL`,
     `0x020E SIT_CLOSE_LOGICAL_CHANNEL`, `0x020F SIT_TRANSMIT_APDU_LOGICAL`), ISO/IEC 7816-4
     logical-channel `CLA` encoder (`0..3` basic & `4..19` extended), SGP.22 Annex E `STORE DATA`
     (`INS=0xE2`, `P1=0x11`/`0x91`, `P2=blockSeq`) `<= 255` B segmenter, and bounded multi-part
     `61 xx` / `6C xx` `GET RESPONSE` (`INS=0xC0`) accumulator.
  3. Total, provably terminating ASN.1 BER-TLV / DER builders & readers with multi-byte tags
     (`BF 20`, `BF 2D`, `BF 2E`, `BF 3E`, `9F 70`, `5A`, `5C`, `A0`, `A9`, `AA`, `E3`, `80`, `81`,
     `82`, `90`, `91`, `92`, `95`) and definite lengths (`< 0x80`, `0x81 xx`, `0x82 xx yy`).
  4. Zero-PII SGP.22 ES10b/c response parsers (`GetEuiccData`, `GetEuiccInfo1`,
     `GetEuiccChallenge`, `ProfileInfoList`) + `euiccSummaryRef` + `formatStatus` + kernel-checked
     `decide` proofs + deterministic `runSelfTest`.

Design invariants:
  - Zero module cycles & zero C externs: imports ONLY `SiloEl2.Hal` and `SiloEl2.Console`.
  - Total bounds-checked parsers: all byte/TLV readers operate on immutable `@& ByteArray`
    snapshots with structural fuel bounds; malformed or truncated inputs never panic or loop.
  - Strictly ZERO PII / ZERO secrets: never stores or prints raw EID digits, ICCID, IMSI,
    MSISDN, profile nicknames, service provider strings, challenges, or SM-DP+ matching tokens
    in `EuiccSummary` or `formatStatus`.
-/

namespace SiloEl2

namespace ModemEuicc

/-! ## 1. Verified Exynos 5400 SIT UICC & GSMA SGP.22 / ISO 7816-4 Constants -/

/-- Exynos 5400 SIT UICC logical-channel opcodes (`ProtocolSimBuilder` / `komodo` live verified). -/
def sitOpenLogicalChannel    : UInt16 := 0x020D
def sitCloseLogicalChannel   : UInt16 := 0x020E
def sitTransmitApduLogical   : UInt16 := 0x020F

/-- Standard 16-byte GSMA SGP.22 `ISD-R` Application Identifier:
    `A0 00 00 05 59 10 10 FF FF FF FF 89 00 00 01 00`. -/
def gsmaIsdrAid : ByteArray :=
  ByteArray.mk #[
    0xA0, 0x00, 0x00, 0x05, 0x59, 0x10, 0x10, 0xFF,
    0xFF, 0xFF, 0xFF, 0x89, 0x00, 0x00, 0x01, 0x00
  ]

/-- ISO/IEC 7816-4 & GlobalPlatform / SGP.22 Annex E APDU constants. -/
def insSelect            : UInt8 := 0xA4
def insGetResponse       : UInt8 := 0xC0
def insStoreData         : UInt8 := 0xE2
def storeDataP1More      : UInt8 := 0x11
def storeDataP1Last      : UInt8 := 0x91
def storeDataMaxChunk    : Nat   := 255
def storeDataMaxBlocks   : Nat   := 256
def maxApduAccBytes      : Nat   := 8192
def maxGetResponseRounds : Nat   := 32

/-- GSMA SGP.22 ASN.1 BER-TLV tag constants (`UInt32` big-endian encoded tag octets). -/
def tagOctetString       : UInt32 := 0x04
def tagEidOrIccid        : UInt32 := 0x5A
def tagTagList           : UInt32 := 0x5C
def tagChallenge         : UInt32 := 0x80
def tagProfileListErr    : UInt32 := 0x81
def tagSvn               : UInt32 := 0x82
def tagProfileNickname   : UInt32 := 0x90
def tagServiceProvider   : UInt32 := 0x91
def tagProfileName       : UInt32 := 0x92
def tagProfileClass      : UInt32 := 0x95
def tagProfileListOk     : UInt32 := 0xA0
def tagCiVerifyList      : UInt32 := 0xA9
def tagCiSignList        : UInt32 := 0xAA
def tagProfileInfo       : UInt32 := 0xE3
def tagProfileState      : UInt32 := 0x9F70
def tagEuiccInfo1        : UInt32 := 0xBF20
def tagProfileInfoList   : UInt32 := 0xBF2D
def tagEuiccChallenge    : UInt32 := 0xBF2E
def tagGetEuiccData      : UInt32 := 0xBF3E

/-- Probe error codes recorded in `EuiccSummary.lastErr` (strictly non-PII). -/
def errNone              : UInt32 := 0
def errOpenChannel       : UInt32 := 1
def errGetEuiccData      : UInt32 := 2
def errGetEuiccInfo1     : UInt32 := 3
def errGetEuiccChallenge : UInt32 := 4
def errListProfileInfo   : UInt32 := 5

/-! ## 2. Total Bounds-Checked Byte Helpers (Kernel-Reducible for `decide`) -/

@[inline]
def byteAt (b : @& ByteArray) (off : Nat) : UInt8 :=
  if h : off < b.size then b[off] else 0

def readLe16 (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 <= b.size then
    (byteAt b off).toUInt16 ||| ((byteAt b (off + 1)).toUInt16 <<< 8)
  else 0

def readLe32 (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 <= b.size then
    (byteAt b off).toUInt32 |||
    ((byteAt b (off + 1)).toUInt32 <<< 8) |||
    ((byteAt b (off + 2)).toUInt32 <<< 16) |||
    ((byteAt b (off + 3)).toUInt32 <<< 24)
  else 0

def pushLe16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

def pushLe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

def sliceBytes (b : @& ByteArray) (off len : Nat) : ByteArray :=
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc => go rem (i + 1) (acc.push (byteAt b (off + i)))
  go len 0 ByteArray.empty

def bytesEq (a b : @& ByteArray) : Bool :=
  if a.size != b.size then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | rem + 1, i => if byteAt a i == byteAt b i then go rem (i + 1) else false
    go a.size 0

private def appendZeros (b : ByteArray) (count : Nat) : ByteArray :=
  let rec go : Nat → ByteArray → ByteArray
    | 0, acc => acc
    | rem + 1, acc => go rem (acc.push 0)
  go count b

/-! ## 3. GSMA SGP.22 §4.1 `LPA:1$` Activation Code Parser -/

/-- Parsed GSMA SGP.22 §4.1 Activation Code:
    `LPA:1$<smdpHost>$<matchingId>[$<oid>][$<confirmCodeReq>]`.
    Holds raw byte slices internally; callers MUST NOT print `matchingId` to logs/status. -/
structure ActivationCode where
  smdpHost       : ByteArray := ByteArray.empty
  matchingId     : ByteArray := ByteArray.empty
  oid            : ByteArray := ByteArray.empty
  confirmCodeReq : Bool      := false
  deriving Nonempty

@[inline]
private def isAsciiAlphaNum (c : UInt8) : Bool :=
  (c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A) || (c >= 0x30 && c <= 0x39)

@[inline]
private def isPrintableNonDollarAscii (c : UInt8) : Bool :=
  c >= 0x21 && c <= 0x7E && c != 0x24

/-- Validates a non-empty RFC 1123 ASCII FQDN / hostname (`1..128` B):
    only `[A-Za-z0-9.-]`, cannot start or end with `.` or `-`, and no consecutive `..`. -/
def isValidAsciiHost (host : @& ByteArray) : Bool :=
  if host.size == 0 || host.size > 128 then false
  else
    let first := byteAt host 0
    let last := byteAt host (host.size - 1)
    if first == 0x2E || first == 0x2D || last == 0x2E || last == 0x2D then false
    else
      let rec go : Nat → Nat → Bool → Bool
        | 0, _, _ => true
        | rem + 1, i, prevDot =>
          let c := byteAt host i
          if c == 0x2E then
            if prevDot then false else go rem (i + 1) true
          else if isAsciiAlphaNum c || c == 0x2D then
            go rem (i + 1) false
          else
            false
      go host.size 0 false

private def allPrintableToken (b : @& ByteArray) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
      if isPrintableNonDollarAscii (byteAt b i) then go rem (i + 1) else false
  go b.size 0

/-- Splits `raw[startOff .. raw.size)` on `'$'` (`0x24`) into slice descriptors `(off, len)`. -/
private def splitDollarFields (raw : @& ByteArray) (startOff : Nat) : List (Nat × Nat) :=
  if startOff > raw.size then []
  else
    let total := raw.size - startOff
    let rec go : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
      | 0, cur, segStart, acc => ((segStart, cur - segStart) :: acc).reverse
      | rem + 1, cur, segStart, acc =>
        if byteAt raw cur == 0x24 then
          go rem (cur + 1) (cur + 1) ((segStart, cur - segStart) :: acc)
        else
          go rem (cur + 1) segStart acc
    go total startOff startOff []

/-- Total bounds-checked parser for GSMA SGP.22 §4.1 Activation Codes:
    `LPA:1$<smdpHost>$<matchingId>[$<oid>][$<confirmCodeReq>]`.
    Validates exact `"LPA:1$"` prefix, non-empty ASCII `smdpHost` (`<= 128` B),
    non-empty `matchingId` (`<= 128` B), optional `oid` (`<= 128` B), and optional
    `confirmCodeReq` (`""`, `"0"`, or `"1"` -> `confirmCodeReq == true` iff `"1"`). -/
def parseActivationCode (raw : @& ByteArray) : Option ActivationCode :=
  -- Minimum valid code "LPA:1$a$b" is 9 bytes; prefix "LPA:1$" is 6 bytes.
  if raw.size < 9 || raw.size > 512 then none
  else if byteAt raw 0 != 0x4C || byteAt raw 1 != 0x50 || byteAt raw 2 != 0x41 ||
          byteAt raw 3 != 0x3A || byteAt raw 4 != 0x31 || byteAt raw 5 != 0x24 then
    none
  else
    let fields := splitDollarFields raw 6
    match fields with
    | (hOff, hLen) :: (mOff, mLen) :: rest =>
      if rest.length > 2 then none
      else
        let host := sliceBytes raw hOff hLen
        let mid := sliceBytes raw mOff mLen
        if !isValidAsciiHost host then none
        else if mid.size == 0 || mid.size > 128 || !allPrintableToken mid then none
        else
          match rest with
          | [] =>
            some { smdpHost := host, matchingId := mid, oid := ByteArray.empty, confirmCodeReq := false }
          | [(oOff, oLen)] =>
            let oid := sliceBytes raw oOff oLen
            if oid.size > 128 || !allPrintableToken oid then none
            else some { smdpHost := host, matchingId := mid, oid := oid, confirmCodeReq := false }
          | [(oOff, oLen), (cOff, cLen)] =>
            let oid := sliceBytes raw oOff oLen
            if oid.size > 128 || !allPrintableToken oid then none
            else if cLen == 0 then
              some { smdpHost := host, matchingId := mid, oid := oid, confirmCodeReq := false }
            else if cLen == 1 && byteAt raw cOff == 0x30 then
              some { smdpHost := host, matchingId := mid, oid := oid, confirmCodeReq := false }
            else if cLen == 1 && byteAt raw cOff == 0x31 then
              some { smdpHost := host, matchingId := mid, oid := oid, confirmCodeReq := true }
            else
              none
          | _ => none
    | _ => none

/-- Convenience `String` wrapper around `parseActivationCode`. -/
@[inline]
def parseActivationCodeStr (s : String) : Option ActivationCode :=
  parseActivationCode s.toUTF8

/-! ## 4. Exynos 5400 SIT UICC Logical-Channel & SGP.22 `STORE DATA` / `GET RESPONSE` Codec -/

/-- ISO/IEC 7816-4 short APDU command descriptor. -/
structure ApduCmd where
  cla  : UInt8     := 0
  ins  : UInt8     := 0
  p1   : UInt8     := 0
  p2   : UInt8     := 0
  p3   : UInt8     := 0
  data : ByteArray := ByteArray.empty
  deriving Nonempty

/-- ISO/IEC 7816-4 APDU response (`SW1`, `SW2`, response data). -/
structure ApduRsp where
  sw1  : UInt8     := 0
  sw2  : UInt8     := 0
  data : ByteArray := ByteArray.empty
  deriving Nonempty

/-- Computes ISO/IEC 7816-4 §5.4.1 logical-channel `CLA` byte for channel `sid` (`0..19`):
    - Proprietary class (`proprietary = true`, e.g. SGP.22 `STORE DATA` `0xE2`):
      `(0x80 | (sid & 0x03))` for `sid < 4`, `(0xC0 | ((sid - 4) & 0x0F))` for `sid >= 4`.
    - Standard interindustry class (`proprietary = false`, e.g. `GET RESPONSE` `0xC0`):
      `(0x00 | (sid & 0x03))` for `sid < 4`, `(0x40 | ((sid - 4) & 0x0F))` for `sid >= 4`. -/
@[inline]
def encodeLogicalCla (sid : UInt32) (proprietary : Bool := true) : UInt8 :=
  let base : UInt8 := if proprietary then 0x80 else 0x00
  if sid < 4 then
    base ||| (sid.toUInt8 &&& 0x03)
  else
    (base ||| 0x40) ||| ((sid - 4).toUInt8 &&& 0x0F)

@[inline]
def storeDataCla (sid : UInt32) : UInt8 :=
  encodeLogicalCla sid true

@[inline]
def getResponseCla (sid : UInt32) : UInt8 :=
  encodeLogicalCla sid false

/-- Serializes `ApduCmd` as raw ISO 7816-4 bytes (`[CLA, INS, P1, P2, P3] ++ data`). -/
def ApduCmd.toIsoBytes (cmd : @& ApduCmd) : ByteArray :=
  let hdr := ByteArray.mk #[cmd.cla, cmd.ins, cmd.p1, cmd.p2, cmd.p3]
  if cmd.data.size == 0 then hdr else hdr ++ cmd.data

/-- Builds exact Exynos 5400 `0x020D SIT_OPEN_LOGICAL_CHANNEL` request payload (`17 B`):
    `[aidLen : u8] ++ aid_padded_to_16B`. Returns `none` if `aid.size == 0 || aid.size > 16`. -/
def buildSitOpenLogicalChannelReq (aid : @& ByteArray) : Option ByteArray :=
  if aid.size == 0 || aid.size > 16 then none
  else
    let hdr := (ByteArray.empty.push aid.size.toUInt8) ++ aid
    some (appendZeros hdr (16 - aid.size))

/-- Builds exact 17-byte `0x020D SIT_OPEN_LOGICAL_CHANNEL` request for GSMA SGP.22 `ISD-R`. -/
def buildSitOpenIsdrReq : ByteArray :=
  (ByteArray.empty.push 16) ++ gsmaIsdrAid

/-- Parses Exynos 5400 `0x020D SIT_OPEN_LOGICAL_CHANNEL` response (`rsp.size >= 6`),
    extracting `<u32_le sessionId>` for valid supplementary logical channels `1..19`. -/
def parseSitOpenLogicalChannelRsp (rsp : @& ByteArray) : Option UInt32 :=
  if rsp.size < 6 then none
  else
    let sid := readLe32 rsp 0
    if sid == 0 || sid > 19 then none
    else some sid

/-- Builds exact Exynos 5400 `0x020E SIT_CLOSE_LOGICAL_CHANNEL` request payload (`4 B`):
    `<u32_le sessionId>`. -/
def buildSitCloseLogicalChannelReq (sessionId : UInt32) : ByteArray :=
  pushLe32 ByteArray.empty sessionId

/-- Builds exact Exynos 5400 `0x020F SIT_TRANSMIT_APDU_LOGICAL` request payload (`26 + data.size` B):
    `<u32_le sid, u32_le cla, u32_le ins, u32_le p1, u32_le p2, u32_le p3, u16_le dataLen> ++ data`. -/
def buildSitTransmitApduLogicalReq (sid : UInt32) (cla ins p1 p2 p3 : UInt8)
    (data : @& ByteArray := ByteArray.empty) : Option ByteArray :=
  if data.size > storeDataMaxChunk then none
  else
    let b := pushLe32 ByteArray.empty sid
    let b := pushLe32 b cla.toUInt32
    let b := pushLe32 b ins.toUInt32
    let b := pushLe32 b p1.toUInt32
    let b := pushLe32 b p2.toUInt32
    let b := pushLe32 b p3.toUInt32
    let b := pushLe16 b data.size.toUInt16
    some (if data.size == 0 then b else b ++ data)

/-- Converts an `ApduCmd` into an Exynos 5400 `0x020F SIT_TRANSMIT_APDU_LOGICAL` payload. -/
@[inline]
def ApduCmd.toSit020FReq (sid : UInt32) (cmd : @& ApduCmd) : Option ByteArray :=
  buildSitTransmitApduLogicalReq sid cmd.cla cmd.ins cmd.p1 cmd.p2 cmd.p3 cmd.data

/-- Parses Exynos 5400 `0x020F SIT_TRANSMIT_APDU_LOGICAL` response:
    `[sw1:u8, sw2:u8, len:u16_le, data[0..len)]`. Rejects truncated frames where `4 + len > rsp.size`. -/
def parseSitTransmitApduLogicalRsp (rsp : @& ByteArray) : Option ApduRsp :=
  if rsp.size < 4 then none
  else
    let sw1 := byteAt rsp 0
    let sw2 := byteAt rsp 1
    let ln := (readLe16 rsp 2).toNat
    if 4 + ln > rsp.size then none
    else
      some { sw1 := sw1, sw2 := sw2, data := sliceBytes rsp 4 ln }

/-- Builds an ISO/IEC 7816-4 `GET RESPONSE` (`INS=0xC0`) APDU on logical channel `sid`
    using standard interindustry class (`0x00..0x03` or `0x40..0x4F`). -/
@[inline]
def buildGetResponseCmd (sid : UInt32) (le : UInt8) : ApduCmd :=
  { cla := getResponseCla sid, ins := insGetResponse, p1 := 0x00, p2 := 0x00, p3 := le, data := ByteArray.empty }

/-- Segments a GSMA SGP.22 ES10a/b/c BER-TLV request into `<= 255` B `STORE DATA` (`INS=0xE2`)
    APDU blocks (`P1=0x11` more blocks / `P1=0x91` final block, `P2=blockSeq 0..N`).
    Returns `[]` if `berReq` is empty or exceeds `256 * 255` B (`65,280` B). -/
def segmentStoreData (sid : UInt32) (berReq : @& ByteArray) : List ApduCmd :=
  if berReq.size == 0 || berReq.size > storeDataMaxBlocks * storeDataMaxChunk then []
  else
    let cla := storeDataCla sid
    let numBlocks := (berReq.size + (storeDataMaxChunk - 1)) / storeDataMaxChunk
    let rec go : Nat → Nat → List ApduCmd → List ApduCmd
      | 0, _, acc => acc.reverse
      | rem + 1, blkIdx, acc =>
        let off := blkIdx * storeDataMaxChunk
        let avail := berReq.size - off
        let chunkLen := if avail > storeDataMaxChunk then storeDataMaxChunk else avail
        let isFinal := (blkIdx + 1 == numBlocks)
        let cmd : ApduCmd := {
          cla  := cla
          ins  := insStoreData
          p1   := if isFinal then storeDataP1Last else storeDataP1More
          p2   := blkIdx.toUInt8
          p3   := chunkLen.toUInt8
          data := sliceBytes berReq off chunkLen
        }
        go rem (blkIdx + 1) (cmd :: acc)
    go numBlocks 0 []

/-- Outcome of a single multi-part `61 xx` / `6C xx` `GET RESPONSE` accumulation step. -/
inductive ApduAccStep where
  | done (payload : ByteArray)
  | needGetResponse (nextCmd : ApduCmd) (acc : ByteArray)
  | error (sw1 : UInt8) (sw2 : UInt8)
  deriving Nonempty

/-- Pure, bounded `61 xx` / `6C xx` `GET RESPONSE` step function. -/
def stepGetResponseAcc (sid : UInt32) (acc : ByteArray) (rsp : @& ApduRsp)
    (maxBytes : Nat := maxApduAccBytes) : ApduAccStep :=
  if acc.size + rsp.data.size > maxBytes then
    .error 0x6F 0x00
  else
    let acc' := if rsp.data.size == 0 then acc else acc ++ rsp.data
    if rsp.sw1 == 0x90 && rsp.sw2 == 0x00 then
      .done acc'
    else if rsp.sw1 == 0x61 || rsp.sw1 == 0x6C then
      .needGetResponse (buildGetResponseCmd sid rsp.sw2) acc'
    else
      .error rsp.sw1 rsp.sw2

/-- Pure multi-part `61 xx` `GET RESPONSE` accumulator over a sequence of `ApduRsp` frames
    (starting from the final `STORE DATA` block's response), returning `(payload?, emittedGetRspCmds)`. -/
def accumulateGetResponseTrace (sid : UInt32) (rsps : List ApduRsp)
    (maxBytes : Nat := maxApduAccBytes) : Option ByteArray × List ApduCmd :=
  let rec go : Nat → ByteArray → List ApduRsp → List ApduCmd → Option ByteArray × List ApduCmd
    | 0, _, _, cmds => (none, cmds.reverse)
    | fuel + 1, acc, rest, cmds =>
      match rest with
      | [] => (none, cmds.reverse)
      | r :: tail =>
        match stepGetResponseAcc sid acc r maxBytes with
        | .done pay => (some pay, cmds.reverse)
        | .needGetResponse cmd acc' => go fuel acc' tail (cmd :: cmds)
        | .error _ _ => (none, cmds.reverse)
  go maxGetResponseRounds ByteArray.empty rsps []

/-- Executes a full SGP.22 `STORE DATA` (`INS=0xE2`) command + bounded `61 xx` `GET RESPONSE`
    (`INS=0xC0`) loop on logical channel `sid` using `xfer`. -/
def transceiveStoreData (sid : UInt32) (berReq : @& ByteArray)
    (xfer : ApduCmd → BaseIO (Option ApduRsp)) : BaseIO (Option ByteArray) := do
  let blocks := segmentStoreData sid berReq
  match blocks with
  | [] => return none
  | _ =>
    let mut finalRsp? : Option ApduRsp := none
    for cmd in blocks do
      match ← xfer cmd with
      | none => return none
      | some rsp =>
        if cmd.p1 == storeDataP1More then
          if rsp.sw1 != 0x90 || rsp.sw2 != 0x00 then
            return none
        else
          finalRsp? := some rsp
    let some firstRsp := finalRsp? | return none
    let mut curRsp := firstRsp
    let mut acc := ByteArray.empty
    for _ in [:maxGetResponseRounds] do
      match stepGetResponseAcc sid acc curRsp maxApduAccBytes with
      | .done pay => return some pay
      | .error _ _ => return none
      | .needGetResponse nextCmd acc' =>
        acc := acc'
        match ← xfer nextCmd with
        | none => return none
        | some nxt => curRsp := nxt
    return none

/-! ## 5. Total Bounds-Checked ASN.1 BER-TLV / DER Builders & Parsers -/

/-- Zero-copy slice view into a single decoded ASN.1 BER-TLV element inside an immutable buffer. -/
structure BerTlv where
  tag     : UInt32 := 0
  hdrOff  : Nat    := 0
  valOff  : Nat    := 0
  valLen  : Nat    := 0
  nextOff : Nat    := 0
  deriving BEq, DecidableEq, Inhabited

/-- Encodes a 1-, 2-, or 3-byte BER tag (`UInt32` big-endian octets) into a `ByteArray`. -/
def encodeBerTag (tag : UInt32) : Option ByteArray :=
  if tag == 0 || tag > 0xFFFFFF then none
  else if tag <= 0xFF then
    let b0 := tag.toUInt8
    if (b0 &&& 0x1F) == 0x1F then none else some (ByteArray.mk #[b0])
  else if tag <= 0xFFFF then
    let b0 := (tag >>> 8).toUInt8
    let b1 := tag.toUInt8
    if (b0 &&& 0x1F) != 0x1F || (b1 &&& 0x7F) == 0 || (b1 &&& 0x80) != 0 then none
    else some (ByteArray.mk #[b0, b1])
  else
    let b0 := (tag >>> 16).toUInt8
    let b1 := (tag >>> 8).toUInt8
    let b2 := tag.toUInt8
    if (b0 &&& 0x1F) != 0x1F || (b1 &&& 0x7F) == 0 || (b1 &&& 0x80) == 0 || (b2 &&& 0x80) != 0 then none
    else some (ByteArray.mk #[b0, b1, b2])

/-- Encodes a canonical DER definite length (`< 0x80`, `0x81 xx`, or `0x82 xx yy` up to `65535`). -/
def encodeDerLength (len : Nat) : Option ByteArray :=
  if len < 0x80 then
    some (ByteArray.mk #[len.toUInt8])
  else if len <= 0xFF then
    some (ByteArray.mk #[0x81, len.toUInt8])
  else if len <= 0xFFFF then
    some (ByteArray.mk #[0x82, (len >>> 8).toUInt8, len.toUInt8])
  else
    none

/-- Builds a canonical DER-TLV (`tag ++ definiteLength ++ val`). -/
def buildDerTlv (tag : UInt32) (val : @& ByteArray) : Option ByteArray :=
  match encodeBerTag tag, encodeDerLength val.size with
  | some tBytes, some lBytes =>
    some (if val.size == 0 then tBytes ++ lBytes else tBytes ++ lBytes ++ val)
  | _, _ => none

/-- Total bounds-checked ASN.1 BER-TLV reader at `[off, endOff)`.
    Supports 1-, 2-, and 3-byte BER tags (e.g. `5A`, `E3`, `BF20`, `BF2D`, `BF2E`, `BF3E`, `9F70`)
    and definite lengths (`< 0x80`, `0x81 xx`, `0x82 xx yy`). Rejects indefinite length `0x80`,
    non-minimal high-tag leading zero `0x80`, `> 65535` lengths, and any truncated tag/length/value. -/
def readBerTlvAt (buf : @& ByteArray) (off endOff : Nat) : Option BerTlv :=
  if endOff > buf.size || off >= endOff then none
  else
    let b0 := byteAt buf off
    let tagAndLenOff? : Option (UInt32 × Nat) :=
      if (b0 &&& 0x1F) != 0x1F then
        some (b0.toUInt32, off + 1)
      else if off + 1 >= endOff then
        none
      else
        let b1 := byteAt buf (off + 1)
        if (b1 &&& 0x7F) == 0 then
          none
        else if (b1 &&& 0x80) == 0 then
          some ((b0.toUInt32 <<< 8) ||| b1.toUInt32, off + 2)
        else if off + 2 >= endOff then
          none
        else
          let b2 := byteAt buf (off + 2)
          if (b2 &&& 0x80) != 0 then none
          else some ((b0.toUInt32 <<< 16) ||| (b1.toUInt32 <<< 8) ||| b2.toUInt32, off + 3)
    match tagAndLenOff? with
    | none => none
    | some (tag, lenOff) =>
      if lenOff >= endOff then none
      else
        let lb := byteAt buf lenOff
        let lenAndValOff? : Option (Nat × Nat) :=
          if lb < 0x80 then
            some (lb.toNat, lenOff + 1)
          else if lb == 0x81 then
            if lenOff + 1 >= endOff then none
            else some ((byteAt buf (lenOff + 1)).toNat, lenOff + 2)
          else if lb == 0x82 then
            if lenOff + 2 >= endOff then none
            else
              let hi := (byteAt buf (lenOff + 1)).toNat
              let lo := (byteAt buf (lenOff + 2)).toNat
              some ((hi <<< 8) ||| lo, lenOff + 3)
          else
            none
        match lenAndValOff? with
        | none => none
        | some (valLen, valOff) =>
          if valOff + valLen <= endOff then
            some { tag := tag, hdrOff := off, valOff := valOff, valLen := valLen, nextOff := valOff + valLen }
          else
            none

/-- Parses an exact sequence of sibling BER-TLVs spanning `[startOff, endOff)` using structural fuel.
    Fails closed (`none`) if any child TLV is malformed, truncated, or does not end cleanly at `endOff`. -/
def parseBerChildren (buf : @& ByteArray) (startOff endOff : Nat) : Option (List BerTlv) :=
  if endOff > buf.size || startOff > endOff then none
  else
    let rec go : Nat → Nat → List BerTlv → Option (List BerTlv)
      | 0, cur, acc => if cur == endOff then some acc.reverse else none
      | fuel + 1, cur, acc =>
        if cur == endOff then some acc.reverse
        else if cur > endOff then none
        else
          match readBerTlvAt buf cur endOff with
          | none => none
          | some tlv => go fuel tlv.nextOff (tlv :: acc)
    go (endOff - startOff + 1) startOff []

/-- Reads a single outer BER-TLV spanning `[0, buf.size)` with exact `expectedTag`. -/
def readExactOuterTlv (buf : @& ByteArray) (expectedTag : UInt32) : Option BerTlv :=
  match readBerTlvAt buf 0 buf.size with
  | some outer =>
    if outer.tag == expectedTag && outer.nextOff == buf.size then some outer else none
  | none => none

private def findChildTlv (children : List BerTlv) (targetTag : UInt32) : Option BerTlv :=
  match children with
  | [] => none
  | c :: rest => if c.tag == targetTag then some c else findChildTlv rest targetTag

/-! ## 6. GSMA SGP.22 ES10b/c Read-Only Request Builders & Zero-PII Response Parsers -/

/-- `ES10c.GetEuiccData` request (`BF 3E 03 5C 01 5A` -> requests EID tag `5A`). -/
def buildGetEuiccDataReq : ByteArray :=
  ByteArray.mk #[0xBF, 0x3E, 0x03, 0x5C, 0x01, 0x5A]

/-- `ES10b.GetEUICCInfo (1)` request (`BF 20 00`). -/
def buildGetEuiccInfo1Req : ByteArray :=
  ByteArray.mk #[0xBF, 0x20, 0x00]

/-- `ES10b.GetEUICCChallenge` request (`BF 2E 00`). -/
def buildGetEuiccChallengeReq : ByteArray :=
  ByteArray.mk #[0xBF, 0x2E, 0x00]

/-- `ES10c.GetProfilesInfo` (`ProfileInfoListRequest`) request (`BF 2D 00`). -/
def buildListProfileInfoReq : ByteArray :=
  ByteArray.mk #[0xBF, 0x2D, 0x00]

/-- Zero-PII summary of `EUICCInfo1` (`BF 20`). -/
structure EuiccInfo1Summary where
  svnMajor    : UInt8 := 0
  svnMinor    : UInt8 := 0
  svnPatch    : UInt8 := 0
  ciPkidCount : Nat   := 0
  deriving BEq, DecidableEq, Inhabited

/-- Zero-PII aggregate summary of `ProfileInfoListResponse` (`BF 2D` -> `A0` -> `E3`).
    Never stores ICCID (`5A`), nickname (`90`), service provider (`91`), or profile name (`92`). -/
structure ProfileListSummary where
  totalProfiles        : Nat := 0
  enabledProfiles      : Nat := 0
  operationalProfiles  : Nat := 0
  provisioningProfiles : Nat := 0
  testProfiles         : Nat := 0
  deriving BEq, DecidableEq, Inhabited

private def isAllBcdRange (buf : @& ByteArray) (off len : Nat) : Bool :=
  if off + len > buf.size then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | rem + 1, i =>
        let b := byteAt buf (off + i)
        if (b >>> 4) <= 9 && (b &&& 0x0F) <= 9 then go rem (i + 1) else false
    go len 0

/-- Parses `GetEuiccDataResponse` (`BF 3E`), verifying tag `5A` has `16` bytes (`32` BCD digits).
    Immediately drops raw EID digits, returning strictly `(eidValid, eidByteLen)`. -/
def parseGetEuiccDataEid (buf : @& ByteArray) : Bool × Nat :=
  match readExactOuterTlv buf tagGetEuiccData with
  | none => (false, 0)
  | some outer =>
    match parseBerChildren buf outer.valOff outer.nextOff with
    | none => (false, 0)
    | some children =>
      match findChildTlv children tagEidOrIccid with
      | none => (false, 0)
      | some eidTlv =>
        let valid := eidTlv.valLen == 16 && isAllBcdRange buf eidTlv.valOff 16
        (valid, eidTlv.valLen)

private def addUniqueSlices (buf : @& ByteArray) (tlvs : List BerTlv) (seen : List ByteArray) : List ByteArray :=
  match tlvs with
  | [] => seen
  | t :: rest =>
    let s := sliceBytes buf t.valOff t.valLen
    let already := seen.any (fun x => bytesEq x s)
    let seen' := if s.size > 0 && !already then s :: seen else seen
    addUniqueSlices buf rest seen'

/-- Parses `EUICCInfo1` (`BF 20`), extracting 3-byte SGP.22 SVN from tag `82` and counting
    unique CI Public Key Identifiers across `A9` (verification) and `AA` (signing) lists.
    Drops all SKI key bytes immediately and rejects truncated/malformed TLVs (`none`). -/
def parseEuiccInfo1 (buf : @& ByteArray) : Option EuiccInfo1Summary :=
  match readExactOuterTlv buf tagEuiccInfo1 with
  | none => none
  | some outer =>
    match parseBerChildren buf outer.valOff outer.nextOff with
    | none => none
    | some children =>
      match findChildTlv children tagSvn with
      | none => none
      | some svnTlv =>
        if svnTlv.valLen != 3 then none
        else
          let vList? : Option (List BerTlv) :=
            match findChildTlv children tagCiVerifyList with
            | none => some []
            | some t => parseBerChildren buf t.valOff t.nextOff
          let sList? : Option (List BerTlv) :=
            match findChildTlv children tagCiSignList with
            | none => some []
            | some t => parseBerChildren buf t.valOff t.nextOff
          match vList?, sList? with
          | some vTlvs, some sTlvs =>
            let uniq := addUniqueSlices buf sTlvs (addUniqueSlices buf vTlvs [])
            some {
              svnMajor    := byteAt buf svnTlv.valOff
              svnMinor    := byteAt buf (svnTlv.valOff + 1)
              svnPatch    := byteAt buf (svnTlv.valOff + 2)
              ciPkidCount := uniq.length
            }
          | _, _ => none

/-- Parses `GetEuiccChallengeResponse` (`BF 2E`), verifying child tag `80` (`16` B challenge)
    is present and well-formed while immediately discarding the challenge bytes. -/
def parseEuiccChallenge (buf : @& ByteArray) : Bool :=
  match readExactOuterTlv buf tagEuiccChallenge with
  | none => false
  | some outer =>
    match parseBerChildren buf outer.valOff outer.nextOff with
    | none => false
    | some children =>
      match findChildTlv children tagChallenge with
      | some chTlv => chTlv.valLen == 16
      | none => false

private def foldProfileEntries (buf : @& ByteArray) : List BerTlv → ProfileListSummary → Option ProfileListSummary
  | [], acc => some acc
  | entry :: rest, acc =>
    if entry.tag != tagProfileInfo then none
    else
      match parseBerChildren buf entry.valOff entry.nextOff with
      | none => none
      | some fields =>
        -- Check 9F70 ProfileState (0x01 = enabled, 0x00 or omitted = disabled)
        let enabledOk? : Option Bool :=
          match findChildTlv fields tagProfileState with
          | none => some false
          | some stTlv =>
            if stTlv.valLen != 1 then none
            else some (byteAt buf stTlv.valOff == 0x01)
        -- Check 95 ProfileClass (0 = test, 1 = provisioning, 2 or DER-omitted DEFAULT = operational)
        let clsCode? : Option UInt8 :=
          match findChildTlv fields tagProfileClass with
          | none => some 0x02
          | some clsTlv =>
            if clsTlv.valLen != 1 then none
            else some (byteAt buf clsTlv.valOff)
        -- Note: 5A (ICCID), 90 (nickname), 91 (serviceProviderName), 92 (profileName) are
        -- structurally bounds-verified by parseBerChildren above and strictly NEVER copied or stored!
        match enabledOk?, clsCode? with
        | some isEn, some cls =>
          let acc' : ProfileListSummary := {
            totalProfiles        := acc.totalProfiles + 1
            enabledProfiles      := if isEn then acc.enabledProfiles + 1 else acc.enabledProfiles
            operationalProfiles  := if cls == 0x02 then acc.operationalProfiles + 1 else acc.operationalProfiles
            provisioningProfiles := if cls == 0x01 then acc.provisioningProfiles + 1 else acc.provisioningProfiles
            testProfiles         := if cls == 0x00 then acc.testProfiles + 1 else acc.testProfiles
          }
          foldProfileEntries buf rest acc'
        | _, _ => none

/-- Parses `ProfileInfoListResponse` (`BF 2D` -> `A0` -> `SEQUENCE OF [PRIVATE 3] E3 ProfileInfo`).
    Returns `none` on `profileInfoListError` (`81`) or any truncated/malformed TLV.
    Strictly zero-PII: counts profile states/classes without ever storing `5A`/`90`/`91`/`92`. -/
def parseListProfileInfo (buf : @& ByteArray) : Option ProfileListSummary :=
  match readExactOuterTlv buf tagProfileInfoList with
  | none => none
  | some outer =>
    match parseBerChildren buf outer.valOff outer.nextOff with
    | none => none
    | some [listContainer] =>
      if listContainer.tag != tagProfileListOk then none
      else
        match parseBerChildren buf listContainer.valOff listContainer.nextOff with
        | none => none
        | some entries => foldProfileEntries buf entries {}
    | _ => none

/-! ## 7. Zero-PII `euiccSummaryRef`, `formatStatus` & Read-Only `ISD-R` Session Runner -/

/-- Zero-PII eUICC read-only probe state. Contains zero subscriber identifiers or tokens by type. -/
structure EuiccSummary where
  probed      : Bool               := false
  eidOk       : Bool               := false
  eidByteLen  : Nat                := 0
  challengeOk : Bool               := false
  info1       : EuiccInfo1Summary  := {}
  profiles    : ProfileListSummary := {}
  lastErr     : UInt32             := 0
  deriving BEq, DecidableEq, Inhabited

initialize euiccSummaryRef : IO.Ref EuiccSummary ← IO.mkRef {}

def getSummary : BaseIO EuiccSummary :=
  euiccSummaryRef.get

def resetSummary : BaseIO Unit :=
  euiccSummaryRef.set {}

/-- Pure summary assembler from the 4 SGP.22 ES10b/c BER-TLV response payloads. -/
def summarizeReadOnlyResponses (eidRsp info1Rsp chalRsp profRsp : @& ByteArray) : EuiccSummary :=
  let (eidValid, eidLen) := parseGetEuiccDataEid eidRsp
  let info1? := parseEuiccInfo1 info1Rsp
  let chalOk := parseEuiccChallenge chalRsp
  let prof? := parseListProfileInfo profRsp
  let err : UInt32 :=
    if !eidValid then errGetEuiccData
    else if info1?.isNone then errGetEuiccInfo1
    else if !chalOk then errGetEuiccChallenge
    else if prof?.isNone then errListProfileInfo
    else errNone
  {
    probed      := true
    eidOk       := eidValid
    eidByteLen  := eidLen
    challengeOk := chalOk
    info1       := match info1? with | some i => i | none => {}
    profiles    := match prof? with | some p => p | none => {}
    lastErr     := err
  }

/-- Executes a complete read-only GSMA SGP.22 `ISD-R` probe over Exynos 5400 SIT logical-channel
    callbacks (`0x020D` open -> 4 × `0x020F` `STORE DATA` + `GET RESPONSE` -> unconditional `0x020E` close)
    and updates `euiccSummaryRef`. -/
def probeReadOnlyViaSit (sitXfer : UInt16 → ByteArray → BaseIO (Option ByteArray)) : BaseIO Bool := do
  let some openRsp ← sitXfer sitOpenLogicalChannel buildSitOpenIsdrReq | do
    euiccSummaryRef.set { probed := true, lastErr := errOpenChannel }
    return false
  let some sid := parseSitOpenLogicalChannelRsp openRsp | do
    euiccSummaryRef.set { probed := true, lastErr := errOpenChannel }
    return false
  let xferCmd (cmd : ApduCmd) : BaseIO (Option ApduRsp) := do
    let some reqPay := cmd.toSit020FReq sid | return none
    let some rspPay ← sitXfer sitTransmitApduLogical reqPay | return none
    return parseSitTransmitApduLogicalRsp rspPay
  let eidRsp?  ← transceiveStoreData sid buildGetEuiccDataReq xferCmd
  let infoRsp? ←
    if eidRsp?.isSome then transceiveStoreData sid buildGetEuiccInfo1Req xferCmd else pure none
  let chalRsp? ←
    if infoRsp?.isSome then transceiveStoreData sid buildGetEuiccChallengeReq xferCmd else pure none
  let profRsp? ←
    if chalRsp?.isSome then transceiveStoreData sid buildListProfileInfoReq xferCmd else pure none
  -- Unconditionally close logical channel (`0x020E`) before updating summary or returning!
  let _ ← sitXfer sitCloseLogicalChannel (buildSitCloseLogicalChannelReq sid)
  match eidRsp?, infoRsp?, chalRsp?, profRsp? with
  | some eidRsp, some infoRsp, some chalRsp, some profRsp =>
    let sum := summarizeReadOnlyResponses eidRsp infoRsp chalRsp profRsp
    euiccSummaryRef.set sum
    return sum.lastErr == errNone
  | none, _, _, _ =>
    euiccSummaryRef.set { probed := true, lastErr := errGetEuiccData }
    return false
  | _, none, _, _ =>
    euiccSummaryRef.set { probed := true, lastErr := errGetEuiccInfo1 }
    return false
  | _, _, none, _ =>
    euiccSummaryRef.set { probed := true, lastErr := errGetEuiccChallenge }
    return false
  | _, _, _, none =>
    euiccSummaryRef.set { probed := true, lastErr := errListProfileInfo }
    return false

/-- Batch ISO-APDU read-only `ISD-R` probe helper (compatible with `Modem.transceiveLogicalApdu`,
    where open/GET-RESPONSE/close are managed by the transport callback). -/
def probeReadOnlyBatchIso
    (batchXfer : ByteArray → List ByteArray → BaseIO (Option (List (UInt8 × UInt8 × ByteArray))))
    (sidForCla : UInt32 := 0) : BaseIO Bool := do
  let reqs : List ByteArray := [
    buildGetEuiccDataReq,
    buildGetEuiccInfo1Req,
    buildGetEuiccChallengeReq,
    buildListProfileInfoReq
  ]
  let apdus := reqs.foldr (fun r acc => (segmentStoreData sidForCla r |>.map ApduCmd.toIsoBytes) ++ acc) []
  match ← batchXfer gsmaIsdrAid apdus with
  | some [(0x90, 0x00, eidRsp), (0x90, 0x00, infoRsp), (0x90, 0x00, chalRsp), (0x90, 0x00, profRsp)] =>
    let sum := summarizeReadOnlyResponses eidRsp infoRsp chalRsp profRsp
    euiccSummaryRef.set sum
    return sum.lastErr == errNone
  | some rsps =>
    let errCode : UInt32 :=
      match rsps with
      | [] => errOpenChannel
      | (s1, s2, _) :: rest =>
        if s1 != 0x90 || s2 != 0x00 then errGetEuiccData
        else match rest with
        | [] => errGetEuiccInfo1
        | (i1, i2, _) :: rest2 =>
          if i1 != 0x90 || i2 != 0x00 then errGetEuiccInfo1
          else match rest2 with
          | [] => errGetEuiccChallenge
          | (c1, c2, _) :: _ =>
            if c1 != 0x90 || c2 != 0x00 then errGetEuiccChallenge
            else errListProfileInfo
    euiccSummaryRef.set { probed := true, lastErr := errCode }
    return false
  | none =>
    euiccSummaryRef.set { probed := true, lastErr := errOpenChannel }
    return false

/-- Strictly ZERO-PII status string (never prints raw EID, ICCID, IMSI, MSISDN,
    profile nicknames, provider names, or SM-DP+ matching tokens). -/
def formatStatus : BaseIO String := do
  let st ← euiccSummaryRef.get
  return "EUICC: probed=" ++ (if st.probed then "1" else "0") ++
    " eidOk=" ++ (if st.eidOk then "1" else "0") ++
    " svn=" ++ Nat.repr st.info1.svnMajor.toNat ++ "." ++
      Nat.repr st.info1.svnMinor.toNat ++ "." ++
      Nat.repr st.info1.svnPatch.toNat ++
    " ciKeys=" ++ Nat.repr st.info1.ciPkidCount ++
    " profiles=" ++ Nat.repr st.profiles.totalProfiles ++
    " enabled=" ++ Nat.repr st.profiles.enabledProfiles ++
    " op=" ++ Nat.repr st.profiles.operationalProfiles ++
    " prov=" ++ Nat.repr st.profiles.provisioningProfiles ++
    " err=" ++ Nat.repr st.lastErr.toNat ++ "\n"

/-! ## 8. Synthetic Zero-PII SGP.22 Vectors & Kernel-Checked `decide` Proofs -/

/-- Synthetic zero-PII `BF 3E` response (`5A 10` + 16 BCD zero/index bytes `0x00..0x15` in decimal). -/
private def synthEuiccDataRspOk : ByteArray :=
  ByteArray.mk #[
    0xBF, 0x3E, 0x12,
    0x5A, 0x10,
    0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
    0x08, 0x09, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15
  ]

/-- Synthetic `BF 20` `EUICCInfo1` (`svn = 2.2.0` + 2 verification SKIs in `A9` + 2 matching SKIs in `AA`). -/
private def synthEuiccInfo1RspOk : ByteArray :=
  let ski1 := ByteArray.mk #[0x04, 0x04, 0xA1, 0xA2, 0xA3, 0xA4]
  let ski2 := ByteArray.mk #[0x04, 0x04, 0xB1, 0xB2, 0xB3, 0xB4]
  let svn  := ByteArray.mk #[0x82, 0x03, 0x02, 0x02, 0x00]
  let a9   := (ByteArray.mk #[0xA9, 0x0C]) ++ ski1 ++ ski2
  let aa   := (ByteArray.mk #[0xAA, 0x0C]) ++ ski1 ++ ski2
  let body := svn ++ a9 ++ aa
  (ByteArray.mk #[0xBF, 0x20, body.size.toUInt8]) ++ body

/-- Synthetic `BF 2E` `GetEuiccChallengeResponse` (`80 10` + 16 dummy bytes `0xAA`). -/
private def synthEuiccChallengeRspOk : ByteArray :=
  (ByteArray.mk #[0xBF, 0x2E, 0x12, 0x80, 0x10]) ++ ByteArray.mk (Array.replicate 16 0xAA)

/-- Synthetic `BF 2D` `ProfileInfoListResponse` using `0x81 xx` long-form definite length with
    2 `E3` entries (1 enabled operational with dummy `5A`/`90`/`91`/`92`/`9F70`/`95`,
    1 disabled provisioning with `9F70=00`/`95=01`). -/
private def synthProfileListRsp2 : ByteArray :=
  -- Entry 1: enabled (9F70=01), operational (95=02), synthetic dummy tags 5A/90/91/92
  let e1Body := ByteArray.mk #[
    0x5A, 0x02, 0x00, 0x00,
    0x9F, 0x70, 0x01, 0x01,
    0x90, 0x01, 0x50,
    0x91, 0x01, 0x53,
    0x92, 0x01, 0x4E,
    0x95, 0x01, 0x02
  ]
  let e1 := (ByteArray.mk #[0xE3, e1Body.size.toUInt8]) ++ e1Body
  -- Entry 2: disabled (9F70=00), provisioning (95=01)
  let e2Body := ByteArray.mk #[
    0x9F, 0x70, 0x01, 0x00,
    0x95, 0x01, 0x01
  ]
  let e2 := (ByteArray.mk #[0xE3, e2Body.size.toUInt8]) ++ e2Body
  let a0Body := e1 ++ e2
  let a0 := (ByteArray.mk #[0xA0, 0x81, a0Body.size.toUInt8]) ++ a0Body
  (ByteArray.mk #[0xBF, 0x2D, 0x81, a0.size.toUInt8]) ++ a0

set_option maxRecDepth 8192 in
theorem lpa_activation_code_valid_and_malformed :
    -- "LPA:1$smdp.example$MATCH-01"
    (let pfx := ByteArray.mk #[0x4C, 0x50, 0x41, 0x3A, 0x31, 0x24]
     let host := ByteArray.mk #[0x73, 0x6D, 0x64, 0x70, 0x2E, 0x65, 0x78, 0x61, 0x6D, 0x70, 0x6C, 0x65]
     let mid := ByteArray.mk #[0x4D, 0x41, 0x54, 0x43, 0x48, 0x2D, 0x30, 0x31]
     let oid := ByteArray.mk #[0x31, 0x2E, 0x32, 0x2E, 0x33]
     let dl := ByteArray.mk #[0x24]
     let acMin := pfx ++ host ++ dl ++ mid
     let acFull := pfx ++ host ++ dl ++ mid ++ dl ++ oid ++ dl ++ ByteArray.mk #[0x31]
     let acNoOid := pfx ++ host ++ dl ++ mid ++ dl ++ dl ++ ByteArray.mk #[0x30]
     let badPfx := (ByteArray.mk #[0x4C, 0x50, 0x41, 0x3A, 0x32, 0x24]) ++ host ++ dl ++ mid
     let badEmptyHost := pfx ++ dl ++ mid
     let badEmptyMid := pfx ++ host ++ dl
     let badHostSlash := pfx ++ (host.push 0x2F) ++ dl ++ mid
     let badHostDots := pfx ++ (ByteArray.mk #[0x61, 0x2E, 0x2E, 0x62]) ++ dl ++ mid
     let badLongHost := pfx ++ ByteArray.mk (Array.replicate 129 0x61) ++ dl ++ mid
     let badLongMid := pfx ++ host ++ dl ++ ByteArray.mk (Array.replicate 129 0x41)
     let badConfirm := pfx ++ host ++ dl ++ mid ++ dl ++ oid ++ dl ++ ByteArray.mk #[0x32]
     let badExtraField := acFull ++ dl ++ ByteArray.mk #[0x30]
     let okMin :=
       match parseActivationCode acMin with
       | some ac => bytesEq ac.smdpHost host && bytesEq ac.matchingId mid &&
                    ac.oid.size == 0 && !ac.confirmCodeReq
       | none => false
     let okFull :=
       match parseActivationCode acFull with
       | some ac => bytesEq ac.smdpHost host && bytesEq ac.matchingId mid &&
                    bytesEq ac.oid oid && ac.confirmCodeReq
       | none => false
     let okNoOid :=
       match parseActivationCode acNoOid with
       | some ac => ac.oid.size == 0 && !ac.confirmCodeReq
       | none => false
     okMin && okFull && okNoOid &&
     (parseActivationCode badPfx).isNone &&
     (parseActivationCode badEmptyHost).isNone &&
     (parseActivationCode badEmptyMid).isNone &&
     (parseActivationCode badHostSlash).isNone &&
     (parseActivationCode badHostDots).isNone &&
     (parseActivationCode badLongHost).isNone &&
     (parseActivationCode badLongMid).isNone &&
     (parseActivationCode badConfirm).isNone &&
     (parseActivationCode badExtraField).isNone) = true := by
  decide

set_option maxRecDepth 8192 in
theorem sit_logical_channel_and_cla_encoding :
    (let openIsdr := buildSitOpenIsdrReq
     let openShortAid := buildSitOpenLogicalChannelReq (ByteArray.mk #[0xA0, 0x00, 0x00, 0x00, 0x87])
     let close5 := buildSitCloseLogicalChannelReq 5
     let openRspOk := ByteArray.mk #[0x05, 0x00, 0x00, 0x00, 0x00, 0x90, 0x00]
     let openRspShort := ByteArray.mk #[0x05, 0x00, 0x00, 0x00, 0x00]
     let openRspZero := ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
     let openRspNeg := ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0x00, 0x00]
     -- Logical CLA checks for basic/supplementary channels 0..3 and extended channels 4..19
     let claOk :=
       storeDataCla 0 == 0x80 && storeDataCla 1 == 0x81 && storeDataCla 3 == 0x83 &&
       storeDataCla 4 == 0xC0 && storeDataCla 5 == 0xC1 && storeDataCla 19 == 0xCF &&
       getResponseCla 0 == 0x00 && getResponseCla 1 == 0x01 && getResponseCla 3 == 0x03 &&
       getResponseCla 4 == 0x40 && getResponseCla 5 == 0x41 && getResponseCla 19 == 0x4F
     -- Multi-part 61 xx GET RESPONSE accumulation on sid=5 (CLA=0x41, INS=0xC0)
     let r0 : ApduRsp := { sw1 := 0x61, sw2 := 0x04, data := ByteArray.empty }
     let r1 : ApduRsp := { sw1 := 0x61, sw2 := 0x03, data := ByteArray.mk #[0xBF, 0x20, 0x04, 0x82] }
     let r2 : ApduRsp := { sw1 := 0x90, sw2 := 0x00, data := ByteArray.mk #[0x02, 0x02, 0x00] }
     let (accPay?, getCmds) := accumulateGetResponseTrace 5 [r0, r1, r2]
     let accOk :=
       match accPay?, getCmds with
       | some p, [g0, g1] =>
         bytesEq p (ByteArray.mk #[0xBF, 0x20, 0x04, 0x82, 0x02, 0x02, 0x00]) &&
         g0.cla == 0x41 && g0.ins == 0xC0 && g0.p3 == 0x04 &&
         g1.cla == 0x41 && g1.ins == 0xC0 && g1.p3 == 0x03
       | _, _ => false
     -- SIT 0x020F RSP parser valid & truncated check
     let sitRspValid := parseSitTransmitApduLogicalRsp (ByteArray.mk #[0x90, 0x00, 0x02, 0x00, 0xAA, 0xBB])
     let sitRspTrunc := parseSitTransmitApduLogicalRsp (ByteArray.mk #[0x90, 0x00, 0x05, 0x00, 0xAA])
     gsmaIsdrAid.size == 16 &&
     openIsdr.size == 17 && byteAt openIsdr 0 == 16 &&
     (match openShortAid with | some r => r.size == 17 && byteAt r 0 == 5 && byteAt r 16 == 0 | none => false) &&
     (buildSitOpenLogicalChannelReq ByteArray.empty).isNone &&
     close5.size == 4 && readLe32 close5 0 == 5 &&
     parseSitOpenLogicalChannelRsp openRspOk == some 5 &&
     (parseSitOpenLogicalChannelRsp openRspShort).isNone &&
     (parseSitOpenLogicalChannelRsp openRspZero).isNone &&
     (parseSitOpenLogicalChannelRsp openRspNeg).isNone &&
     claOk && accOk &&
     sitRspValid.isSome && sitRspTrunc.isNone) = true := by
  decide

set_option maxRecDepth 8192 in
theorem store_data_single_and_multi_block_segmentation :
    -- 1-block (6 B) on sid=2 (CLA=0x82) and 2-block (260 B = 255 + 5 B) on sid=5 (CLA=0xC1)
    (let s1 := segmentStoreData 2 buildGetEuiccDataReq
     let oneOk :=
       match s1 with
       | [c] => c.cla == 0x82 && c.ins == 0xE2 && c.p1 == 0x91 && c.p2 == 0x00 &&
                c.p3 == 6 && bytesEq c.data buildGetEuiccDataReq
       | _ => false
     let pay260 := ByteArray.mk (Array.replicate 255 0x11 ++ Array.replicate 5 0x22)
     let s2 := segmentStoreData 5 pay260
     let twoOk :=
       match s2 with
       | [b0, b1] =>
         b0.cla == 0xC1 && b0.ins == 0xE2 && b0.p1 == 0x11 && b0.p2 == 0x00 && b0.p3 == 255 &&
         b0.data.size == 255 && byteAt b0.data 0 == 0x11 && byteAt b0.data 254 == 0x11 &&
         b1.cla == 0xC1 && b1.ins == 0xE2 && b1.p1 == 0x91 && b1.p2 == 0x01 && b1.p3 == 5 &&
         bytesEq b1.data (ByteArray.mk #[0x22, 0x22, 0x22, 0x22, 0x22]) &&
         (match b1.toSit020FReq 5 with
          | some sitReq => sitReq.size == 31 && readLe32 sitReq 0 == 5 &&
                           readLe32 sitReq 4 == 0xC1 && readLe32 sitReq 8 == 0xE2 &&
                           readLe32 sitReq 12 == 0x91 && readLe32 sitReq 16 == 0x01 &&
                           readLe16 sitReq 24 == 5
          | none => false)
       | _ => false
     oneOk && twoOk && (segmentStoreData 1 ByteArray.empty).isEmpty) = true := by
  decide

set_option maxRecDepth 8192 in
theorem sgp22_ber_tlv_decode_valid_summary :
    (let cmdBuildersOk :=
       bytesEq buildGetEuiccDataReq (ByteArray.mk #[0xBF, 0x3E, 0x03, 0x5C, 0x01, 0x5A]) &&
       bytesEq buildGetEuiccInfo1Req (ByteArray.mk #[0xBF, 0x20, 0x00]) &&
       bytesEq buildGetEuiccChallengeReq (ByteArray.mk #[0xBF, 0x2E, 0x00]) &&
       bytesEq buildListProfileInfoReq (ByteArray.mk #[0xBF, 0x2D, 0x00])
     let sum := summarizeReadOnlyResponses
       synthEuiccDataRspOk synthEuiccInfo1RspOk synthEuiccChallengeRspOk synthProfileListRsp2
     let validOk :=
       sum.probed && sum.eidOk && sum.eidByteLen == 16 && sum.challengeOk &&
       sum.info1 == { svnMajor := 2, svnMinor := 2, svnPatch := 0, ciPkidCount := 2 } &&
       sum.profiles == {
         totalProfiles := 2, enabledProfiles := 1,
         operationalProfiles := 1, provisioningProfiles := 1, testProfiles := 0
       } &&
       sum.lastErr == errNone
     -- 0x82 xx yy 2-byte definite-length encoding & BER reader check
     let chal82 := (ByteArray.mk #[0xBF, 0x2E, 0x82, 0x00, 0x12, 0x80, 0x10]) ++
       ByteArray.mk (Array.replicate 16 0x55)
     let derLenOk :=
       (match encodeDerLength 127 with | some b => bytesEq b (ByteArray.mk #[0x7F]) | none => false) &&
       (match encodeDerLength 200 with | some b => bytesEq b (ByteArray.mk #[0x81, 0xC8]) | none => false) &&
       (match encodeDerLength 300 with | some b => bytesEq b (ByteArray.mk #[0x82, 0x01, 0x2C]) | none => false) &&
       parseEuiccChallenge chal82
     cmdBuildersOk && validOk && derLenOk) = true := by
  decide

set_option maxRecDepth 8192 in
theorem sgp22_ber_tlv_truncation_and_bounds_rejection :
    (let nonBcdEid := (ByteArray.mk #[0xBF, 0x3E, 0x12, 0x5A, 0x10]) ++ ByteArray.mk (Array.replicate 16 0xAB)
     let shortEid  := (ByteArray.mk #[0xBF, 0x3E, 0x11, 0x5A, 0x0F]) ++ ByteArray.mk (Array.replicate 15 0x00)
     let profErr81 := ByteArray.mk #[0xBF, 0x2D, 0x03, 0x81, 0x01, 0x01]
     let truncEid   := sliceBytes synthEuiccDataRspOk 0 (synthEuiccDataRspOk.size - 1)
     let truncInfo1 := sliceBytes synthEuiccInfo1RspOk 0 (synthEuiccInfo1RspOk.size - 2)
     let truncChal  := sliceBytes synthEuiccChallengeRspOk 0 10
     let truncProf  := sliceBytes synthProfileListRsp2 0 (synthProfileListRsp2.size - 3)
     let truncTag   := ByteArray.mk #[0xBF]
     let badHighTag := ByteArray.mk #[0xBF, 0x80, 0x00]
     let indefLen   := ByteArray.mk #[0xBF, 0x20, 0x80, 0x00, 0x00]
     let truncLen81 := ByteArray.mk #[0xBF, 0x2D, 0x81]
     let truncLen82 := ByteArray.mk #[0xBF, 0x2D, 0x82, 0x01]
     let overLen83  := ByteArray.mk #[0xBF, 0x2D, 0x83, 0x01, 0x00, 0x00]
     let innerOverflow := ByteArray.mk #[0xBF, 0x3E, 0x03, 0x5A, 0x10, 0x00]
     parseGetEuiccDataEid nonBcdEid == (false, 16) &&
     parseGetEuiccDataEid shortEid == (false, 15) &&
     parseGetEuiccDataEid truncEid == (false, 0) &&
     parseGetEuiccDataEid innerOverflow == (false, 0) &&
     (parseEuiccInfo1 truncInfo1).isNone &&
     !parseEuiccChallenge truncChal &&
     (parseListProfileInfo truncProf).isNone &&
     (parseListProfileInfo profErr81).isNone &&
     (readBerTlvAt truncTag 0 truncTag.size).isNone &&
     (readBerTlvAt badHighTag 0 badHighTag.size).isNone &&
     (readBerTlvAt indefLen 0 indefLen.size).isNone &&
     (readBerTlvAt truncLen81 0 truncLen81.size).isNone &&
     (readBerTlvAt truncLen82 0 truncLen82.size).isNone &&
     (readBerTlvAt overLen83 0 overLen83.size).isNone) = true := by
  decide

/-! ## 9. Deterministic QEMU Self-Test (`runSelfTest`) -/

private def mkSitApduRspBytes (sw1 sw2 : UInt8) (data : @& ByteArray) : ByteArray :=
  let hdr := pushLe16 (ByteArray.mk #[sw1, sw2]) data.size.toUInt16
  if data.size == 0 then hdr else hdr ++ data

/-- Exercises the full synthetic Exynos 5400 SIT `0x020D` / `0x020F` (`STORE DATA` + multi-part
    `61 xx` `GET RESPONSE`) / `0x020E` read-only `ISD-R` session, verifies zero-PII `formatStatus`
    and unconditional channel close on APDU failure, and restores `euiccSummaryRef`. -/
def runSelfTest : BaseIO Bool := do
  let saved ← euiccSummaryRef.get
  euiccSummaryRef.set {}

  let openedSidRef ← IO.mkRef (0 : UInt32)
  let closedSidRef ← IO.mkRef (0 : UInt32)
  let pendingRspRef ← IO.mkRef ByteArray.empty

  -- 1. Happy-path synthetic SIT UICC session on extended channel sid=5 (CLA=0xC1 / 0x41)
  let mockSitOk (msgId : UInt16) (req : ByteArray) : BaseIO (Option ByteArray) := do
    if msgId == sitOpenLogicalChannel then
      if req.size == 17 && bytesEq req buildSitOpenIsdrReq then
        openedSidRef.set 5
        return some (ByteArray.mk #[0x05, 0x00, 0x00, 0x00, 0x00, 0x90, 0x00])
      else
        return none
    else if msgId == sitCloseLogicalChannel then
      if req.size == 4 then
        closedSidRef.set (readLe32 req 0)
        return some ByteArray.empty
      else
        return none
    else if msgId == sitTransmitApduLogical then
      if req.size < 26 || readLe32 req 0 != 5 then return none
      let cla := (readLe32 req 4).toUInt8
      let ins := (readLe32 req 8).toUInt8
      let p1  := (readLe32 req 12).toUInt8
      let p3  := (readLe32 req 20).toUInt8
      let dLen := (readLe16 req 24).toNat
      if 26 + dLen != req.size then return none
      let cmdData := sliceBytes req 26 dLen
      if ins == insStoreData && cla == 0xC1 && p1 == storeDataP1Last then
        let rspTlv? : Option ByteArray :=
          if bytesEq cmdData buildGetEuiccDataReq then some synthEuiccDataRspOk
          else if bytesEq cmdData buildGetEuiccInfo1Req then some synthEuiccInfo1RspOk
          else if bytesEq cmdData buildGetEuiccChallengeReq then some synthEuiccChallengeRspOk
          else if bytesEq cmdData buildListProfileInfoReq then some synthProfileListRsp2
          else none
        match rspTlv? with
        | none => return some (mkSitApduRspBytes 0x6A 0x88 ByteArray.empty)
        | some tlv =>
          pendingRspRef.set tlv
          -- Return 61 xx (chunked at 16 B to exercise multi-part GET RESPONSE on BF20 & BF2D!)
          let firstChunk := if tlv.size > 16 then 16 else tlv.size
          return some (mkSitApduRspBytes 0x61 firstChunk.toUInt8 ByteArray.empty)
      else if ins == insGetResponse && cla == 0x41 then
        let pend ← pendingRspRef.get
        let take := if p3.toNat < pend.size then p3.toNat else pend.size
        let chunk := sliceBytes pend 0 take
        let rem := sliceBytes pend take (pend.size - take)
        pendingRspRef.set rem
        if rem.size == 0 then
          return some (mkSitApduRspBytes 0x90 0x00 chunk)
        else
          let nxt := if rem.size > 16 then 16 else rem.size
          return some (mkSitApduRspBytes 0x61 nxt.toUInt8 chunk)
      else
        return none
    else
      return none

  let probeOk ← probeReadOnlyViaSit mockSitOk
  let statusStr ← formatStatus
  let expectedStatus :=
    "EUICC: probed=1 eidOk=1 svn=2.2.0 ciKeys=2 profiles=2 enabled=1 op=1 prov=1 err=0\n"
  let openCloseOk := (← openedSidRef.get) == 5 && (← closedSidRef.get) == 5

  -- 2. Failure-path test: APDU error 6A 88 still closes logical channel via 0x020E!
  closedSidRef.set 0
  let mockSitFail (msgId : UInt16) (req : ByteArray) : BaseIO (Option ByteArray) := do
    if msgId == sitOpenLogicalChannel then
      return some (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0x00, 0x90, 0x00])
    else if msgId == sitCloseLogicalChannel then
      if req.size == 4 then closedSidRef.set (readLe32 req 0)
      return some ByteArray.empty
    else if msgId == sitTransmitApduLogical then
      return some (mkSitApduRspBytes 0x6A 0x88 ByteArray.empty)
    else
      return none

  let failProbe ← probeReadOnlyViaSit mockSitFail
  let stFail ← euiccSummaryRef.get
  let failCleanOk := !failProbe && (← closedSidRef.get) == 2 && stFail.probed && stFail.lastErr == errGetEuiccData

  -- 3. Batch ISO-APDU helper round-trip
  let batchOk ← probeReadOnlyBatchIso (fun aid apdus => do
    if !bytesEq aid gsmaIsdrAid || apdus.length != 4 then return none
    return some [
      (0x90, 0x00, synthEuiccDataRspOk),
      (0x90, 0x00, synthEuiccInfo1RspOk),
      (0x90, 0x00, synthEuiccChallengeRspOk),
      (0x90, 0x00, synthProfileListRsp2)
    ]) 0

  -- Restore original euiccSummaryRef
  euiccSummaryRef.set saved
  return probeOk && statusStr == expectedStatus && openCloseOk && failCleanOk && batchOk

end ModemEuicc

end SiloEl2
