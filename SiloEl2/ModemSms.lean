import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloEl2.ModemSms — Pure Lean 4 Native 3GPP Cellular SMS Engine (Exynos 5400 SIT `0x01xx`)

Direct carrier 3GPP TS 23.040 / TS 23.038 SMS-SUBMIT & SMS-DELIVER over Exynos 5400 LTE SGs/NAS
(`0x0108 SIT_GET_SMSC_ADDR`, `0x0100 SIT_SEND_SMS`, `0x010C SIT_IND_NEW_SMS`, `0x0102 SIT_SMS_ACK`,
plus `0x0D1E SIT_IND_AIMS_NEW_SMS`). Works with Wi-Fi OFF and zero external bridge/relay.

Binary layouts verified verbatim against `komodo` `vendor.radio.protocol.sit.stream.so`:
  - `0x0108` `SIT_GET_SMSC_ADDR`: 0 B req; RSP `[0] smscLen (<=12), [1..smscLen] smscAddr (TS 24.011)`
  - `0x0100` `SIT_SEND_SMS`: 259 B payload (`[0] msgType=0, [1] smscLen, [2..13] smsc, [14] tpduLen, [15..258] tpdu`);
    RSP (`253 B`): `[0] msgRef, [4] ackPduLen, [5..] ackPdu, [0xF9..0xFC] u32_le smsRspErrorCode (0=ok)`
  - `0x0102` `SIT_SMS_ACK`: 9 B payload (`[0..3] u32_le result (1=ok, 0=fail), [4] failCause, [5..8] u32_le msgTpid`)
  - `0x010C` `SIT_IND_NEW_SMS`: `[0] msgType (0=3GPP), [1] pduLen, [2] smscLen, [3..2+smscLen] smsc, [3+smscLen..] TPDU`
  - `0x0D1E` `SIT_IND_AIMS_NEW_SMS`: `[0] msgTpid, [1] tpduLen (<=244), [2..2+tpduLen-1] TPDU`

Design invariants:
  - Zero module cycles: depends ONLY on `SiloEl2.Hal` and `SiloEl2.Console`.
  - Single-copy EL2 safety: all parsers operate strictly on already-copied EL2 `@& ByteArray`
    snapshots with total bounds checking AFTER `ModemCanary.inspectSitFrame` passes.
  - Strictly zero-PII telemetry: `formatStatus` NEVER prints phone numbers, SMSC digits, or message text.
-/

namespace SiloEl2

namespace ModemSms

/-! ## 1. Verified Exynos 5400 SIT SMS Opcodes -/

def sitSendSms        : UInt16 := 0x0100
def sitSmsAck         : UInt16 := 0x0102
def sitGetSmscAddr    : UInt16 := 0x0108
def sitIndNewSms      : UInt16 := 0x010C
def sitIndAimsNewSms  : UInt16 := 0x0D1E

def sitMsgTypeRsp     : UInt8  := 0x01
def sitMsgTypeInd     : UInt8  := 0x02

/-! ## 2. Total Bounds-Checked Byte Helpers (Kernel-Reducible for `decide`) -/

@[inline]
private def byteAt (b : @& ByteArray) (off : Nat) : UInt8 :=
  if h : off < b.size then b[off] else 0

@[inline]
private def setByteAt (b : ByteArray) (off : Nat) (v : UInt8) : ByteArray :=
  if h : off < b.size then b.set off v h else b

private def readLe32 (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 <= b.size then
    (byteAt b off).toUInt32 |||
    ((byteAt b (off + 1)).toUInt32 <<< 8) |||
    ((byteAt b (off + 2)).toUInt32 <<< 16) |||
    ((byteAt b (off + 3)).toUInt32 <<< 24)
  else 0

private def pushLe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def zeroBytes (len : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate len 0)

private def sliceBytes (b : @& ByteArray) (off len : Nat) : ByteArray :=
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc => go rem (i + 1) (acc.push (byteAt b (off + i)))
  go len 0 ByteArray.empty

private def copyInto (dst : ByteArray) (dstOff : Nat) (src : @& ByteArray) (maxLen : Nat) : ByteArray :=
  let lim := if src.size < maxLen then src.size else maxLen
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc => go rem (i + 1) (setByteAt acc (dstOff + i) (byteAt src i))
  go lim 0 dst

private def bytesEq (a b : @& ByteArray) : Bool :=
  if a.size != b.size then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | rem + 1, i => if byteAt a i == byteAt b i then go rem (i + 1) else false
    go a.size 0

/-! ## 3. 3GPP TS 23.038 GSM-7 Default Alphabet & 7-bit Packing / Unpacking -/

/-- Maps a printable ASCII byte to its exact 3GPP TS 23.038 GSM-7 default alphabet septet.
    Critical fixes vs raw ASCII: `@`=0x00, `$`=0x02, `_`=0x11 (not 0x5F which is `§`!). -/
@[inline]
def asciiByteToGsm7 (c : UInt8) : UInt8 :=
  if c == 0x40 then 0x00      -- '@'
  else if c == 0x24 then 0x02 -- '$'
  else if c == 0x5F then 0x11 -- '_'
  else if c == 0x0A then 0x0A -- LF
  else if c == 0x0D then 0x0D -- CR
  else if c >= 0x20 && c <= 0x5A then c -- space..'Z' (except '$'/'@' handled above)
  else if c >= 0x61 && c <= 0x7A then c -- 'a'..'z'
  else if c == 0x5B then 0x28 -- '[' -> '('
  else if c == 0x5D then 0x29 -- ']' -> ')'
  else if c == 0x7B then 0x28 -- '{' -> '('
  else if c == 0x7D then 0x29 -- '}' -> ')'
  else if c == 0x7C then 0x2F -- '|' -> '/'
  else if c == 0x7E then 0x2D -- '~' -> '-'
  else if c == 0x60 then 0x27 -- '`' -> '\''
  else 0x20

/-- Maps a 3GPP TS 23.038 GSM-7 default alphabet septet back to clean ASCII. -/
@[inline]
def gsm7SeptetToAscii (s : UInt8) : UInt8 :=
  let v := s &&& 0x7F
  if v == 0x00 then 0x40      -- '@'
  else if v == 0x02 then 0x24 -- '$'
  else if v == 0x11 then 0x5F -- '_'
  else if v == 0x0A || v == 0x0D then 0x20
  else if v >= 0x20 && v <= 0x5A then v
  else if v >= 0x61 && v <= 0x7A then v
  else 0x20

/-- Packs up to 160 ASCII bytes into 3GPP TS 23.038 7-bit packed octets.
    Returns `(septetCount, packedBytes)`. -/
def packGsm7 (ascii : @& ByteArray) : UInt8 × ByteArray :=
  let n := if ascii.size > 160 then 160 else ascii.size
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      let shift := i % 8
      if shift < 7 then
        let cur := (asciiByteToGsm7 (byteAt ascii i)) >>> shift.toUInt8
        let nxt :=
          if i + 1 < n then
            (asciiByteToGsm7 (byteAt ascii (i + 1))) <<< (7 - shift).toUInt8
          else 0
        go rem (i + 1) (acc.push (cur ||| nxt))
      else
        go rem (i + 1) acc
  (n.toUInt8, go n 0 ByteArray.empty)

/-- Unpacks `septetLen` 3GPP TS 23.038 7-bit septets from `data` starting at bit offset `skipSeptets * 7`. -/
def unpackGsm7 (data : @& ByteArray) (septetLen : Nat) (skipSeptets : Nat := 0) : ByteArray :=
  let lim := if septetLen > 160 then 160 else septetLen
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, idx, acc =>
      let bitPos := (idx + skipSeptets) * 7
      let byteIdx := bitPos / 8
      let bitOff := bitPos % 8
      if byteIdx >= data.size then acc
      else
        let b0 := byteAt data byteIdx
        let lo := b0 >>> bitOff.toUInt8
        let hi :=
          if bitOff > 1 && byteIdx + 1 < data.size then
            (byteAt data (byteIdx + 1)) <<< (8 - bitOff).toUInt8
          else 0
        go rem (idx + 1) (acc.push (gsm7SeptetToAscii ((lo ||| hi) &&& 0x7F)))
  go (if lim > skipSeptets then lim - skipSeptets else 0) 0 ByteArray.empty

/-- Decodes UCS-2 (UTF-16BE, `DCS=0x08`) bytes into clean printable ASCII. -/
def decodeUcs2ToAscii (data : @& ByteArray) (byteLen : Nat) : ByteArray :=
  let lim := if byteLen < data.size then byteLen else data.size
  let pairs := lim / 2
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      let hi := byteAt data (i * 2)
      let lo := byteAt data (i * 2 + 1)
      let ch : UInt8 := if hi == 0 && lo >= 0x20 && lo < 0x7F then lo else 0x3F -- '?'
      go rem (i + 1) (acc.push ch)
  go pairs 0 ByteArray.empty

/-! ## 4. 3GPP TS 23.040 Phone Number & Swapped-Nibble BCD Helpers -/

/-- Extracts ASCII digits (`0..9`, max 20) and whether a leading `'+'` was present. -/
def extractPhoneDigits (raw : @& ByteArray) : Bool × ByteArray :=
  let hasPlus := raw.size > 0 && byteAt raw 0 == 0x2B
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      if acc.size >= 20 then acc
      else
        let c := byteAt raw i
        if c >= 0x30 && c <= 0x39 then go rem (i + 1) (acc.push c)
        else go rem (i + 1) acc
  (hasPlus, go raw.size 0 ByteArray.empty)

/-- Returns `true` when `raw` looks like a dialable phone number (only digits/`+`/`-`/` `/`(`/`)`, 7..16 digits). -/
def isPhoneNumber (raw : @& ByteArray) : Bool :=
  let rec go : Nat → Nat → Nat → Bool
    | 0, _, digs => digs >= 7 && digs <= 16
    | rem + 1, i, digs =>
      let c := byteAt raw i
      if c >= 0x30 && c <= 0x39 then go rem (i + 1) (digs + 1)
      else if c == 0x2B || c == 0x2D || c == 0x20 || c == 0x28 || c == 0x29 || c == 0x2E then
        go rem (i + 1) digs
      else false
  go raw.size 0 0

/-- Normalizes a phone number into E.164 digit bytes (adds US country code `'1'` for 10-digit NANP numbers). -/
def normalizeDestDigits (raw : @& ByteArray) : Bool × ByteArray :=
  let (hasPlus, digs) := extractPhoneDigits raw
  if digs.size == 10 && !hasPlus then
    -- 10-digit US/NANP -> prepend '1' and mark international (TON=0x91)
    (true, (ByteArray.mk #[0x31]) ++ digs)
  else
    (hasPlus || digs.size >= 11, digs)

/-- Encodes ASCII digit bytes into 3GPP swapped-nibble semi-octet BCD (odd length padded with `0xF`). -/
def encodeSwappedBcd (digits : @& ByteArray) : ByteArray :=
  let pairs := (digits.size + 1) / 2
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, p, acc =>
      let i0 := p * 2
      let i1 := i0 + 1
      let lo := (byteAt digits i0 - 0x30) &&& 0x0F
      let hi := if i1 < digits.size then (byteAt digits i1 - 0x30) &&& 0x0F else 0x0F
      go rem (p + 1) (acc.push ((hi <<< 4) ||| lo))
  go pairs 0 ByteArray.empty

/-- Decodes 3GPP swapped-nibble semi-octet BCD (`oaBytes`) into ASCII digits (`0..9`). -/
def decodeSwappedBcd (data : @& ByteArray) (off oaBytes : Nat) : ByteArray :=
  let rec go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      let b := byteAt data (off + i)
      let lo := b &&& 0x0F
      let hi := (b >>> 4) &&& 0x0F
      let acc1 := if lo <= 9 then acc.push (0x30 + lo) else acc
      let acc2 := if hi <= 9 then acc1.push (0x30 + hi) else acc1
      go rem (i + 1) acc2
  go oaBytes 0 ByteArray.empty

/-! ## 5. Exact Disassembled Exynos 5400 SIT SMS Encoders & Parsers -/

/-- Builds a 3GPP TS 23.040 `SMS-SUBMIT` TPDU (`FO=0x11` VPF=10, `VP=0xAA` 4 days, GSM-7 `DCS=0x00`).
    Returns `none` if destination has `< 3` or `> 20` digits, or `text` is empty. -/
def buildSmsSubmitTpdu (destRaw textAscii : @& ByteArray) (msgRef : UInt8 := 0) : Option ByteArray :=
  let (isIntl, digs) := normalizeDestDigits destRaw
  if digs.size < 3 || digs.size > 20 || textAscii.size == 0 then none
  else
    let ton : UInt8 := if isIntl then 0x91 else 0x81
    let bcd := encodeSwappedBcd digs
    let (udl, ud) := packGsm7 textAscii
    -- FO=0x11 (MTI=SMS-SUBMIT, VPF=10 relative), MR, DA-len, DA-TON, DA-BCD, PID=0, DCS=0, VP=0xAA, UDL, UD
    let hdr := ByteArray.mk #[0x11, msgRef, digs.size.toUInt8, ton]
    let mid := ByteArray.mk #[0x00, 0x00, 0xAA, udl]
    some (hdr ++ bcd ++ mid ++ ud)

/-- Builds exact Exynos 5400 `0x0100 SIT_SEND_SMS` payload (`259 B`, verified `ProtocolSmsBuilder::BuildSendSms`):
    `[0] msgType=0, [1] smscLen, [2..13] smsc (12B), [14] tpduLen, [15..258] tpdu (244B)`.
    If `smscRaw` is empty or `> 12 B`, writes `[1, 0]` (SIM `EF_SMSP` default SMSC). -/
def buildSitSendSmsReq (tpdu : @& ByteArray) (smscRaw : @& ByteArray := ByteArray.empty)
    (smsDomain : UInt8 := 0) : Option ByteArray :=
  if tpdu.size == 0 || tpdu.size > 244 then none
  else
    let b0 := zeroBytes 259
    let b1 := setByteAt b0 0 smsDomain
    let b2 :=
      if smscRaw.size >= 1 && smscRaw.size <= 12 then
        copyInto (setByteAt b1 1 smscRaw.size.toUInt8) 2 smscRaw smscRaw.size
      else
        setByteAt (setByteAt b1 1 1) 2 0
    let b3 := setByteAt b2 14 tpdu.size.toUInt8
    some (copyInto b3 15 tpdu tpdu.size)

/-- Builds exact Exynos 5400 `0x0102 SIT_SMS_ACK` payload (`9 B`, verified `ProtocolSmsBuilder::BuildSmsAck`):
    `[0..3] u32_le result (1=ok, 0=fail), [4] failCause, [5..8] u32_le msgTpid`. -/
def buildSitSmsAckReq (ok : Bool := true) (failCause : UInt8 := 0) (msgTpid : UInt32 := 0) : ByteArray :=
  let b := pushLe32 ByteArray.empty (if ok then 1 else 0)
  let b := b.push failCause
  pushLe32 b msgTpid

/-- Parses `0x0108 SIT_GET_SMSC_ADDR` RSP (`[0] smscLen, [1..smscLen] smscAddr`). -/
def parseSitSmscAddrRsp (p : @& ByteArray) : Option ByteArray :=
  if p.size < 2 then none
  else
    let ln := (byteAt p 0).toNat
    if ln == 0 || ln > 12 || 1 + ln > p.size then none
    else some (sliceBytes p 1 ln)

/-- Parses `0x0100 SIT_SEND_SMS` RSP (`ProtocolSendSmsRespAdapter`: `[0] msgRef, [0xF9..0xFC] u32_le smsErr`). -/
def parseSitSendSmsRsp (p : @& ByteArray) : UInt8 × UInt32 :=
  let ref := if p.size >= 1 then byteAt p 0 else 0
  let serr := if p.size >= 0xFD then readLe32 p 0xF9 else 0
  (ref, serr)

/-- Decoded inbound 3GPP `SMS-DELIVER` message. -/
structure DecodedSms where
  senderDigits : ByteArray := ByteArray.empty -- digits or alphanumeric ASCII
  senderIntl   : Bool      := false
  text         : ByteArray := ByteArray.empty
  pid          : UInt8     := 0
  dcs          : UInt8     := 0
  deriving Nonempty

/-- Total bounds-checked 3GPP TS 23.040 `SMS-DELIVER` TPDU parser.
    Handles both GSM-7 (`DCS & 0x0C == 0x00`) and UCS-2 (`DCS & 0x0C == 0x08`), UDH header skip,
    BCD numeric senders, and GSM-7 alphanumeric senders (`(TON & 0x70) == 0x50`). -/
def parseSmsDeliverTpdu (buf : @& ByteArray) (tpduOff : Nat := 0) (endOff : Nat := buf.size) : Option DecodedSms :=
  let lim := if endOff <= buf.size then endOff else buf.size
  if tpduOff + 13 > lim then none
  else
    let fo := byteAt buf tpduOff
    if (fo &&& 0x03) != 0x00 then none -- must be SMS-DELIVER (MTI=00)
    else
      let udhi := (fo &&& 0x40) != 0
      let oaDigits := (byteAt buf (tpduOff + 1)).toNat
      let oaTon := byteAt buf (tpduOff + 2)
      let oaBytes := (oaDigits + 1) / 2
      let pidOff := tpduOff + 3 + oaBytes
      let udlOff := pidOff + 9 -- pid(1) + dcs(1) + scts(7)
      if udlOff >= lim then none
      else
        let pid := byteAt buf pidOff
        let dcs := byteAt buf (pidOff + 1)
        let udl := (byteAt buf udlOff).toNat
        let udOff := udlOff + 1
        let udAvail := lim - udOff
        let udSlice := sliceBytes buf udOff udAvail
        let isAlpha := (oaTon &&& 0x70) == 0x50
        let sender :=
          if isAlpha then
            let oaSlice := sliceBytes buf (tpduOff + 3) oaBytes
            unpackGsm7 oaSlice ((oaDigits * 4) / 7) 0
          else
            decodeSwappedBcd buf (tpduOff + 3) oaBytes
        let coding := dcs &&& 0x0C
        let text :=
          if coding == 0x08 then -- UCS-2 (UTF-16BE)
            let skipB := if udhi && udSlice.size >= 1 then (byteAt udSlice 0).toNat + 1 else 0
            let body := if skipB < udSlice.size then sliceBytes udSlice skipB (udSlice.size - skipB) else ByteArray.empty
            let takeB := if udl > skipB then udl - skipB else 0
            decodeUcs2ToAscii body takeB
          else -- GSM-7 default alphabet
            let skipSep :=
              if udhi && udSlice.size >= 1 then
                let udhBytes := (byteAt udSlice 0).toNat + 1
                ((udhBytes * 8) + 6) / 7
              else 0
            unpackGsm7 udSlice udl skipSep
        some {
          senderDigits := sender,
          senderIntl := (oaTon == 0x91),
          text := text,
          pid := pid,
          dcs := dcs
        }

/-- Parses exact Exynos 5400 `0x010C SIT_IND_NEW_SMS` or `0x0D1E SIT_IND_AIMS_NEW_SMS` indication payload. -/
def parseSitNewSmsInd (msgId : UInt16) (payload : @& ByteArray) : Option DecodedSms :=
  if msgId == sitIndNewSms then
    if payload.size < 16 || byteAt payload 0 != 0 then none
    else
      let pduLen := (byteAt payload 1).toNat
      let smscLen := (byteAt payload 2).toNat
      if smscLen > 32 then none
      else
        let tpduOff := 3 + smscLen
        let endOff := if 2 + pduLen <= payload.size && 2 + pduLen > tpduOff then 2 + pduLen else payload.size
        parseSmsDeliverTpdu payload tpduOff endOff
  else if msgId == sitIndAimsNewSms then
    if payload.size < 15 then none
    else
      let tpduLen := (byteAt payload 1).toNat
      if tpduLen < 13 || tpduLen > 244 || 2 + tpduLen > payload.size then none
      else parseSmsDeliverTpdu payload 2 (2 + tpduLen)
  else none

/-! ## 6. Non-Blocking Native Cellular SMS State Machine & Local Thread Store -/

structure SmsTxReq where
  ch      : UInt8     := 246
  msgId   : UInt16    := 0
  token   : UInt32    := 0
  payload : ByteArray := ByteArray.empty
  deriving Inhabited

structure LocalSmsMsg where
  sender   : ByteArray := ByteArray.empty
  text     : ByteArray := ByteArray.empty
  isSender : Bool      := false
  deriving Nonempty

structure LocalSmsThread where
  chatId  : ByteArray := ByteArray.empty -- "sms:<digits>"
  dest    : ByteArray := ByteArray.empty -- display/dial number
  preview : ByteArray := ByteArray.empty
  unread  : UInt8     := 0
  msgs    : List LocalSmsMsg := []
  deriving Nonempty

structure SmsState where
  ready             : Bool      := false
  fmtCh             : UInt8     := 246
  slotId            : UInt8     := 1
  smsc              : ByteArray := ByteArray.empty
  smscQueried       : Bool      := false
  inFlight          : Bool      := false
  inFlightStart     : UInt64    := 0
  nextMsgRef        : UInt8     := 1
  nextToken         : UInt32    := 0x01001000
  txOk              : UInt32    := 0
  txFail            : UInt32    := 0
  rxOk              : UInt32    := 0
  lastMoMs          : UInt32    := 0
  lastRef           : UInt8     := 0
  lastErr           : UInt32    := 0
  lastTxDest        : ByteArray := ByteArray.empty
  lastTxText        : ByteArray := ByteArray.empty
  retryAvail        : Bool      := false
  retryPending      : Bool      := false
  needsHealAndRetry : Bool      := false
  dirty             : Bool      := false
  notifPending      : Bool      := false
  notifTitle        : String    := ""
  notifPreview      : String    := ""
  txQueue           : List SmsTxReq := []
  threads           : List LocalSmsThread := []
  deriving Nonempty

initialize smsStateRef : IO.Ref SmsState ← IO.mkRef {}

private def pushTx (st : SmsState) (msgId : UInt16) (pay : ByteArray) : SmsState :=
  let tok := st.nextToken
  let req : SmsTxReq := { ch := st.fmtCh, msgId := msgId, token := tok, payload := pay }
  let q := if st.txQueue.length >= 16 then st.txQueue else st.txQueue ++ [req]
  { st with nextToken := tok + 1, txQueue := q }

private def mkSmsChatId (digits : @& ByteArray) : ByteArray :=
  "sms:".toUTF8 ++ digits

private def formatDestLabel (isIntl : Bool) (digits : @& ByteArray) : ByteArray :=
  if isIntl then (ByteArray.empty.push 0x2B) ++ digits else digits

private def listDrop {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | n + 1, _ :: xs => listDrop n xs

private def listTake {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: listTake n xs

private def keepLast8 (ms : List LocalSmsMsg) : List LocalSmsMsg :=
  if ms.length <= 8 then ms else listDrop (ms.length - 8) ms

private def upsertThread (threads : List LocalSmsThread) (chatId dest preview : ByteArray)
    (msg : LocalSmsMsg) (addUnread : Bool) : List LocalSmsThread :=
  let rec splitMatch : List LocalSmsThread → Option LocalSmsThread × List LocalSmsThread
    | [] => (none, [])
    | t :: rest =>
      if bytesEq t.chatId chatId then (some t, rest)
      else
        let (hit, tail) := splitMatch rest
        (hit, t :: tail)
  let (found?, others) := splitMatch threads
  let updated : LocalSmsThread :=
    match found? with
    | some old => {
        old with
        preview := preview,
        unread := if addUnread then (if old.unread < 99 then old.unread + 1 else 99) else old.unread,
        msgs := keepLast8 (old.msgs ++ [msg])
      }
    | none => {
        chatId := chatId,
        dest := dest,
        preview := preview,
        unread := if addUnread then 1 else 0,
        msgs := [msg]
      }
  -- Keep newest thread first, cap at 6 threads
  let all := updated :: others
  if all.length <= 6 then all else listTake 6 all

def isReady : BaseIO Bool :=
  return (← smsStateRef.get).ready

def peekTxReq : BaseIO (Option SmsTxReq) := do
  match (← smsStateRef.get).txQueue with
  | [] => return none
  | r :: _ => return some r

def dropTxReq : BaseIO Unit := do
  let st ← smsStateRef.get
  match st.txQueue with
  | [] => return ()
  | _ :: rest => smsStateRef.set { st with txQueue := rest }

def popTxReq : BaseIO (Option SmsTxReq) := do
  let st ← smsStateRef.get
  match st.txQueue with
  | [] => return none
  | r :: rest =>
    smsStateRef.set { st with txQueue := rest }
    return some r

/-- Atomically consumes a pending stale-SGs / bearer auto-heal request triggered by a transient
    `0x0100` failure (`err == 42 || serr == 42`) or `25_000 ms` `0xFF` timeout on a user send. -/
def takeHealRequest : BaseIO Bool := do
  let st ← smsStateRef.get
  if !st.needsHealAndRetry then return false
  smsStateRef.set { st with needsHealAndRetry := false }
  return true

/-- Enqueues the stashed one-shot `0x0100 SIT_SEND_SMS` retry without inserting a duplicate chat bubble. -/
private def queueStashedRetry (st : SmsState) (now : UInt64) : SmsState :=
  if !st.ready || !st.retryPending || st.inFlight || st.lastTxDest.size == 0 || st.lastTxText.size == 0 then
    st
  else
    let mr := st.nextMsgRef
    match buildSmsSubmitTpdu st.lastTxDest st.lastTxText mr with
    | none => { st with retryPending := false, retryAvail := false }
    | some tpdu =>
      match buildSitSendSmsReq tpdu st.smsc 0 with
      | none => { st with retryPending := false, retryAvail := false }
      | some reqPay =>
        let st1 : SmsState := {
          st with
          inFlight := true,
          inFlightStart := now,
          nextMsgRef := mr + 1,
          lastErr := 0,
          retryAvail := false,
          retryPending := false,
          dirty := true
        }
        pushTx st1 sitSendSms reqPay

/-- Called by `Modem.lean` once Google Fi LTE attaches or recovers PDN (`CS_REG=1`/`rmnet=up`).
    Pre-warms `0x0108 SIT_GET_SMSC_ADDR` and automatically transmits any stashed 1-shot `0x0100` retry. -/
def onModemAttached (fmtCh slotId : UInt8) : BaseIO Unit := do
  let now ← Hal.timeMs
  let st ← smsStateRef.get
  let hasSmscReq := st.txQueue.any (fun r => r.msgId == sitGetSmscAddr)
  let mut st1 : SmsState := {
    st with
    ready := true,
    fmtCh := fmtCh,
    slotId := slotId,
    inFlight := false,
    inFlightStart := 0,
    needsHealAndRetry := false,
    dirty := true
  }
  if !st1.smscQueried || !hasSmscReq then
    st1 := pushTx { st1 with smscQueried := true } sitGetSmscAddr ByteArray.empty
  if st1.retryPending && st1.smsc.size > 0 then
    st1 := queueStashedRetry st1 now
  smsStateRef.set st1

/-- Called when modem powers off, crashes, or is canary hard-killed. Preserves thread history. -/
def onModemReset : BaseIO Unit := do
  let st ← smsStateRef.get
  smsStateRef.set {
    st with
    ready := false, smscQueried := false, inFlight := false,
    inFlightStart := 0, lastTxDest := ByteArray.empty, lastTxText := ByteArray.empty,
    retryAvail := false, retryPending := false, needsHealAndRetry := false,
    txQueue := [], dirty := true
  }

/-- Queues an outbound native 3GPP cellular SMS (`0x0100 SIT_SEND_SMS`) asynchronously. -/
def queueSendSms (destRaw textBytes : @& ByteArray) : BaseIO Bool := do
  let st ← smsStateRef.get
  if !st.ready || st.inFlight then return false
  let mr := st.nextMsgRef
  let some tpdu := buildSmsSubmitTpdu destRaw textBytes mr | return false
  let some reqPay := buildSitSendSmsReq tpdu st.smsc 0 | return false
  let now ← Hal.timeMs
  let (isIntl, digs) := normalizeDestDigits destRaw
  let cid := mkSmsChatId digs
  let lbl := formatDestLabel isIntl digs
  let msg : LocalSmsMsg := { sender := "Me".toUTF8, text := textBytes, isSender := true }
  let th' := upsertThread st.threads cid lbl textBytes msg false
  let st1 : SmsState := {
    st with
    inFlight := true,
    inFlightStart := now,
    nextMsgRef := mr + 1,
    lastErr := 0,
    lastTxDest := sliceBytes destRaw 0 destRaw.size,
    lastTxText := sliceBytes textBytes 0 textBytes.size,
    retryAvail := true,
    retryPending := false,
    needsHealAndRetry := false,
    dirty := true,
    threads := th'
  }
  smsStateRef.set (pushTx st1 sitSendSms reqPay)
  return true

/-- Processes a single already-copied EL2 SIT response (`0x0108`/`0x0100`) or indication
    (`0x010C`/`0x0D1E`) forwarded by `Modem.lean` AFTER `ModemCanary.inspectSitFrame` passes. -/
def handleSitFrame (msgType : UInt8) (msgId : UInt16) (err : UInt8) (payload : @& ByteArray) : BaseIO Unit := do
  let now ← Hal.timeMs
  let st ← smsStateRef.get
  if msgType == sitMsgTypeRsp then
    if msgId == sitGetSmscAddr then
      let mut st1 := st
      if err == 0 then
        if let some smsc := parseSitSmscAddrRsp payload then
          st1 := { st1 with smsc := smsc }
      if st1.ready && st1.retryPending && !st1.inFlight then
        st1 := queueStashedRetry st1 now
      smsStateRef.set st1
    else if msgId == sitSendSms then
      let (ref, serr) := parseSitSendSmsRsp payload
      let moMs : UInt32 :=
        if st.inFlightStart != 0 && now >= st.inFlightStart then (now - st.inFlightStart).toUInt32 else 0
      let ok := err == 0 && serr == 0
      let transientStale := !ok && (err == 42 || serr == 42)
      let armRetry := transientStale && st.retryAvail
      smsStateRef.set {
        st with
        inFlight := false,
        inFlightStart := 0,
        txOk := if ok then st.txOk + 1 else st.txOk,
        txFail := if ok then st.txFail else st.txFail + 1,
        lastMoMs := moMs,
        lastRef := ref,
        lastErr := if err != 0 then err.toUInt32 else serr,
        retryAvail := false,
        retryPending := if ok || !transientStale then false else (st.retryPending || armRetry),
        needsHealAndRetry := if ok || !transientStale then false else (st.needsHealAndRetry || armRetry),
        dirty := true
      }
    return ()
  if msgType == sitMsgTypeInd && (msgId == sitIndNewSms || msgId == sitIndAimsNewSms) then
    match parseSitNewSmsInd msgId payload with
    | none => return ()
    | some sms =>
      let cid := mkSmsChatId sms.senderDigits
      let lbl := formatDestLabel sms.senderIntl sms.senderDigits
      let msg : LocalSmsMsg := { sender := lbl, text := sms.text, isSender := false }
      let th' := upsertThread st.threads cid lbl sms.text msg true
      let titleS := match String.fromUTF8? lbl with | some s => s | none => "SMS"
      let prevS := match String.fromUTF8? sms.text with | some s => s | none => "New SMS"
      let st1 : SmsState := {
        st with
        rxOk := st.rxOk + 1,
        dirty := true,
        notifPending := true,
        notifTitle := titleS,
        notifPreview := prevS,
        threads := th'
      }
      -- Immediately ACK incoming SMS (`0x0102`) so carrier SMSC never retransmits!
      let st2 := if msgId == sitIndNewSms then pushTx st1 sitSmsAck (buildSitSmsAckReq true 0 0) else st1
      smsStateRef.set st2

/-- Periodic cooperative tick: recovers if an outbound `0x0100` never gets an RSP within 25s. -/
def stepTick (nowMs : UInt64) : BaseIO Unit := do
  let st ← smsStateRef.get
  if st.inFlight && st.inFlightStart != 0 && nowMs >= st.inFlightStart + 25000 then
    let armRetry := st.retryAvail
    smsStateRef.set {
      st with
      inFlight := false, inFlightStart := 0,
      txFail := st.txFail + 1, lastErr := 0xFF,
      retryAvail := false,
      retryPending := st.retryPending || armRetry,
      needsHealAndRetry := st.needsHealAndRetry || armRetry,
      dirty := true
    }

def getThreads : BaseIO (List LocalSmsThread) :=
  return (← smsStateRef.get).threads

def getThreadByChatId (chatId : @& ByteArray) : BaseIO (Option LocalSmsThread) := do
  let ths ← getThreads
  for t in ths do
    if bytesEq t.chatId chatId then return some t
  return none

def clearThreadUnread (chatId : @& ByteArray) : BaseIO Unit := do
  let st ← smsStateRef.get
  let th' := st.threads.map fun t => if bytesEq t.chatId chatId then { t with unread := 0 } else t
  smsStateRef.set { st with threads := th', dirty := true }

def takeDirty : BaseIO Bool := do
  let st ← smsStateRef.get
  if !st.dirty then return false
  smsStateRef.set { st with dirty := false }
  return true

def takeNotif : BaseIO (Option (String × String × UInt8)) := do
  let st ← smsStateRef.get
  if !st.notifPending then return none
  let mut totU : Nat := 0
  for t in st.threads do totU := totU + t.unread.toNat
  smsStateRef.set { st with notifPending := false }
  return some (st.notifTitle, st.notifPreview, (if totU > 99 then 99 else totU).toUInt8)

/-- Strictly ZERO-PII status string (never prints phone numbers, SMSC digits, or message text). -/
def formatStatus : BaseIO String := do
  let st ← smsStateRef.get
  return "SMS: ready=" ++ (if st.ready then "1" else "0") ++
    " smsc=" ++ Nat.repr st.smsc.size ++
    " txOk=" ++ Nat.repr st.txOk.toNat ++
    " txFail=" ++ Nat.repr st.txFail.toNat ++
    " rxOk=" ++ Nat.repr st.rxOk.toNat ++
    " inFlight=" ++ (if st.inFlight then "1" else "0") ++
    " lastMs=" ++ Nat.repr st.lastMoMs.toNat ++
    " ref=" ++ Nat.repr st.lastRef.toNat ++
    " err=" ++ Nat.repr st.lastErr.toNat ++
    " chats=" ++ Nat.repr st.threads.length ++ "\n"

/-! ## 7. Kernel-Checked `decide` Proofs -/

set_option maxRecDepth 4096 in
theorem gsm7_roundtrip_with_underscore_at_dollar :
    (let s := ByteArray.mk #[0x53, 0x49, 0x4C, 0x4F, 0x5F, 0x40, 0x24, 0x31, 0x32, 0x33] -- "SILO_@$123"
     let (septets, packed) := packGsm7 s
     let unpacked := unpackGsm7 packed septets.toNat 0
     septets == 10 && packed.size == 9 && bytesEq unpacked s) = true := by
  decide

theorem bcd_swapped_roundtrip_11_digits :
    (let d := ByteArray.mk #[0x31, 0x35, 0x35, 0x35, 0x30, 0x31, 0x30, 0x30, 0x31, 0x32, 0x33]
     let b := encodeSwappedBcd d
     let out := decodeSwappedBcd b 0 b.size
     b.size == 6 && byteAt b 0 == 0x51 && byteAt b 5 == 0xF3 && bytesEq out d) = true := by
  decide

set_option maxRecDepth 4096 in
theorem sit_send_sms_259b_and_ack_9b :
    (let dest := ByteArray.mk #[0x31, 0x35, 0x35, 0x35, 0x30, 0x31, 0x39, 0x39, 0x31, 0x32, 0x33]
     let txt := ByteArray.mk #[0x48, 0x69, 0x5F, 0x31] -- "Hi_1"
     let smsc := ByteArray.mk #[0x07, 0x91, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
     let ack := buildSitSmsAckReq true 0 7
     match buildSmsSubmitTpdu dest txt 42 with
     | some tpdu =>
       match buildSitSendSmsReq tpdu smsc 0 with
       | some req =>
         req.size == 259 && byteAt req 0 == 0 && byteAt req 1 == 8 &&
         byteAt req 2 == 0x07 && byteAt req 14 == tpdu.size.toUInt8 &&
         byteAt req 15 == 0x11 && byteAt req 16 == 42 &&
         ack.size == 9 && readLe32 ack 0 == 1 && byteAt ack 4 == 0 && readLe32 ack 5 == 7
       | none => false
     | none => false) = true := by
  decide

set_option maxRecDepth 4096 in
theorem parse_sit_new_sms_010c_valid_and_bounds :
    -- Synthetic 0x010C SMS-DELIVER: smscLen=0, OA="5550100" (7 digits, TON=0x81), PID=0, DCS=0, SCTS=7x0, UDL=4, "Hi_1"
    (let (_, packed) := packGsm7 (ByteArray.mk #[0x48, 0x69, 0x5F, 0x31])
     let tpdu := ByteArray.mk #[0x04, 0x07, 0x81, 0x55, 0x05, 0x01, 0xF0, 0x00, 0x00,
                                0, 0, 0, 0, 0, 0, 0, 0x04] ++ packed
     let ind := ByteArray.mk #[0x00, (tpdu.size + 1).toUInt8, 0x00] ++ tpdu
     let bad := ByteArray.mk #[0x00, 0x05, 0x00, 0x04]
     (parseSitNewSmsInd sitIndNewSms bad).isNone &&
     (match parseSitNewSmsInd sitIndNewSms ind with
      | some sms =>
        bytesEq sms.senderDigits (ByteArray.mk #[0x35, 0x35, 0x35, 0x30, 0x31, 0x30, 0x30]) &&
        bytesEq sms.text (ByteArray.mk #[0x48, 0x69, 0x5F, 0x31])
      | none => false)) = true := by
  decide

/-! ## 8. Deterministic QEMU Self-Test (`runSelfTest`) -/

private def drainAllTx : BaseIO (List SmsTxReq) := do
  let mut acc : List SmsTxReq := []
  for _ in [:16] do
    match ← popTxReq with
    | some r => acc := r :: acc
    | none => break
  return acc.reverse

def runSelfTest : BaseIO Bool := do
  let saved ← smsStateRef.get
  smsStateRef.set {}
  -- 1. Attach pre-warms 0x0108 GET_SMSC_ADDR
  onModemAttached 246 1
  let tx0 ← drainAllTx
  let smscReqOk := tx0.any (fun r => r.msgId == sitGetSmscAddr && r.payload.size == 0)
  handleSitFrame sitMsgTypeRsp sitGetSmscAddr 0 (ByteArray.mk #[8, 0x07, 0x91, 0, 0, 0, 0, 0, 0])
  let smscOk := (← smsStateRef.get).smsc.size == 8

  -- 2. Outbound native SMS (`0x0100` 259 B) + RSP (`smsErr=0`)
  let moQueued ← queueSendSms "5550100123".toUTF8 "SILO_TEST_OK".toUTF8
  let tx1 ← drainAllTx
  let moTxOk := moQueued && tx1.any (fun r => r.msgId == sitSendSms && r.payload.size == 259 && byteAt r.payload 1 == 8)
  let mut rspPay := zeroBytes 253
  rspPay := setByteAt rspPay 0 7 -- msgRef=7, smsErr=0
  handleSitFrame sitMsgTypeRsp sitSendSms 0 rspPay
  let stMo ← smsStateRef.get
  let moDoneOk := !stMo.inFlight && stMo.txOk == 1 && stMo.lastRef == 7 && stMo.lastErr == 0

  -- 3. Inbound native SMS (`0x010C`) -> automatic `0x0102 SIT_SMS_ACK` + thread upsert + notification
  let (_, packed) := packGsm7 "REPLY_OK".toUTF8
  let tpdu := ByteArray.mk #[0x04, 0x0B, 0x91, 0x51, 0x55, 0x10, 0x00, 0x21, 0xF3, 0x00, 0x00,
                             0, 0, 0, 0, 0, 0, 0, 8] ++ packed
  let ind := ByteArray.mk #[0x00, (tpdu.size + 1).toUInt8, 0x00] ++ tpdu
  handleSitFrame sitMsgTypeInd sitIndNewSms 0 ind
  let tx2 ← drainAllTx
  let ackTxOk := tx2.any (fun r => r.msgId == sitSmsAck && r.payload.size == 9 && readLe32 r.payload 0 == 1)
  let notif? ← takeNotif
  let stMt ← smsStateRef.get
  let mtOk := ackTxOk && stMt.rxOk == 1 && notif?.isSome && stMt.threads.length == 1

  -- 4. Stale SGs `0x0100` failure (`err=42`) -> `takeHealRequest == true` -> `onModemAttached`
  --    -> automatic 1-shot `0x0100` re-queue -> `RSP ok` (`txOk` increments, zero duplicate thread/msg)
  let retryQueued ← queueSendSms "5550100123".toUTF8 "SILO_RETRY_OK".toUTF8
  let txPreFail ← drainAllTx
  let preMsgCount := match (← smsStateRef.get).threads with | t :: _ => t.msgs.length | [] => 0
  let preFailSendOk := retryQueued && preMsgCount == 3 &&
    txPreFail.any (fun r => r.msgId == sitSendSms && r.payload.size == 259)
  handleSitFrame sitMsgTypeRsp sitSendSms 42 (zeroBytes 253)
  let heal1 ← takeHealRequest
  let heal2 ← takeHealRequest
  onModemAttached 246 1
  let txRetry ← drainAllTx
  let stDuringRetry ← smsStateRef.get
  let retryMsgCount := match stDuringRetry.threads with | t :: _ => t.msgs.length | [] => 0
  let retryRequeuedOk := heal1 && !heal2 && stDuringRetry.inFlight &&
    stDuringRetry.threads.length == 1 && retryMsgCount == 3 &&
    txRetry.any (fun r => r.msgId == sitSendSms && r.payload.size == 259 && byteAt r.payload 1 == 8)
  let mut retryOkPay := zeroBytes 253
  retryOkPay := setByteAt retryOkPay 0 9
  handleSitFrame sitMsgTypeRsp sitSendSms 0 retryOkPay
  let stAfterRetry ← smsStateRef.get
  let afterMsgCount := match stAfterRetry.threads with | t :: _ => t.msgs.length | [] => 0
  let retryDoneOk := !stAfterRetry.inFlight && stAfterRetry.txOk == 2 && stAfterRetry.txFail == 1 &&
    stAfterRetry.lastRef == 9 && stAfterRetry.lastErr == 0 &&
    stAfterRetry.threads.length == 1 && afterMsgCount == 3 && !(← takeHealRequest)

  -- 5. Strict 1-shot bound: if the 1-shot retry itself also fails with `err=42`, it never loops
  let onceQueued ← queueSendSms "5550100123".toUTF8 "SILO_ONCE".toUTF8
  let _ ← drainAllTx
  let mut serr42Pay := zeroBytes 253
  serr42Pay := setByteAt serr42Pay 0xF9 42
  handleSitFrame sitMsgTypeRsp sitSendSms 0 serr42Pay
  let healOnce1 ← takeHealRequest
  onModemAttached 246 1
  let txOnceRetry ← drainAllTx
  handleSitFrame sitMsgTypeRsp sitSendSms 42 (zeroBytes 253)
  let healOnce2 ← takeHealRequest
  onModemAttached 246 1
  let txAfterSecondFail ← drainAllTx
  let oneShotBoundOk := onceQueued && healOnce1 && !healOnce2 &&
    txOnceRetry.any (fun r => r.msgId == sitSendSms) &&
    !(txAfterSecondFail.any (fun r => r.msgId == sitSendSms))

  smsStateRef.set saved
  return smscReqOk && smscOk && moTxOk && moDoneOk && mtOk &&
    preFailSendOk && retryRequeuedOk && retryDoneOk && oneShotBoundOk

end ModemSms

end SiloEl2
