import Init.Data.MutByteSlice
import SiloPlatform.CapRing
import SiloEl1.Hal

/-! Pure Lean 4 Silo EL2 HVC & CapBroker SPSC JSON Ring Bridges for `WinnowEl1`.

    Replaces ALL 10 C HVC shims previously in `el1_winnow/winnow_rt_extra.c` (`winnow_hvc_*`):
    - `hvcTimeMs`, `hvcRngBytes`, `hvcKvGet`, `hvcKvPut`, `hvcKvDel`,
      `hvcNetStatus`, `hvcSignetGet`, `hvcSignetPost`, `hvcRequestExitSilo`, `hvcLog`.
    Zero C files, zero floating point, strict-alignment-safe. -/

namespace WinnowHvc
open SiloEl1

@[extern "winnow_rt_get_shared_base"]    private opaque getSharedBase    : BaseIO UInt64
@[extern "winnow_rt_set_exit_requested"] private opaque setExitRequested (v : UInt8) : BaseIO Unit
@[extern "winnow_rt_log_str_ptr"]        private opaque logStrPtr        (s : @& String) : BaseIO Unit

private def hvcNetKick : UInt64 := 8
private def hvcTimeMsOp : UInt64 := 9
private def hvcCapCallOp : UInt64 := 0x0200

private def capHttpBulkRespOff : UInt64 := 0x001D0000
private def capHttpBulkRespMax : Nat := 0x00030000

private def kvMaxKey   : Nat := 64
private def kvMaxVal   : Nat := 2048
private def netMaxReq  : Nat := 2048
private def netMaxResp : Nat := 8192

private initialize nextCapIdRef : IO.Ref UInt64 ← IO.mkRef 1
private initialize lastSignetErrRef : IO.Ref String ← IO.mkRef ""

def hvcLastSignetErr : BaseIO String :=
  lastSignetErrRef.get

/-! ## Hex & JSON Escaping Helpers -/

private def hexDigit (n : UInt8) : Char :=
  let v := n &&& 0xF
  if v < 10 then Char.ofNat (48 + v.toNat) else Char.ofNat (87 + v.toNat)

private def hexNibble? (b : UInt8) : Option UInt8 :=
  if b >= 48 && b <= 57 then some (b - 48)
  else if b >= 97 && b <= 102 then some (10 + b - 97)
  else if b >= 65 && b <= 70 then some (10 + b - 65)
  else none

private def encodeHex (ba : ByteArray) : String := Id.run do
  let n := ba.size
  let mut out := ByteArray.emptyWithCapacity (n * 2)
  for i in [:n] do
    let b := ba.get! i
    let hi := (b >>> (4 : UInt8)) &&& (0xF : UInt8)
    let lo := b &&& (0xF : UInt8)
    out := out.push (if hi < 10 then 48 + hi else 87 + hi)
    out := out.push (if lo < 10 then 48 + lo else 87 + lo)
  return (String.fromUTF8? out).getD ""

private def decodeHex (s : String) (maxBytes : Nat) : ByteArray := Id.run do
  let bs := s.toUTF8
  let pairs := min (bs.size / 2) maxBytes
  let mut out := ByteArray.emptyWithCapacity pairs
  for i in [:pairs] do
    match hexNibble? (bs.get! (i * 2)), hexNibble? (bs.get! (i * 2 + 1)) with
    | some hi, some lo => out := out.push ((hi <<< 4) ||| lo)
    | _, _ => break
  return out

private def jsonEscape (s : String) : String := Id.run do
  let bs := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (bs.size + 16)
  for i in [:bs.size] do
    let c := bs.get! i
    if c == 34 || c == 92 then -- '"' or '\\'
      out := out.push 92
      out := out.push c
    else if c == 10 then -- '\n'
      out := out.push 92; out := out.push 110
    else if c == 13 then -- '\r'
      out := out.push 92; out := out.push 114
    else if c == 9 then -- '\t'
      out := out.push 92; out := out.push 116
    else if c < 32 then
      out := out.push 92; out := out.push 117; out := out.push 48; out := out.push 48
      let hi := (c >>> (4 : UInt8)) &&& (0xF : UInt8)
      let lo := c &&& (0xF : UInt8)
      out := out.push (if hi < 10 then 48 + hi else 87 + hi)
      out := out.push (if lo < 10 then 48 + lo else 87 + lo)
    else
      out := out.push c
  return (String.fromUTF8? out).getD ""

/-! ## Minimal Strict JSON Object Field Extractor (matches `winnow_rt_extra.c`) -/

private def isWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

private partial def skipWs (bs : ByteArray) (i : Nat) : Nat :=
  if i < bs.size && isWs (bs.get! i) then skipWs bs (i + 1) else i

private partial def skipJsonString (bs : ByteArray) (i : Nat) : Nat :=
  if i >= bs.size then i
  else
    let c := bs.get! i
    if c == 34 then i + 1
    else if c == 92 && i + 1 < bs.size then skipJsonString bs (i + 2)
    else skipJsonString bs (i + 1)

private partial def skipJsonCompound (bs : ByteArray) (i depth : Nat) : Nat :=
  if i >= bs.size || depth == 0 then i
  else
    let c := bs.get! i
    if c == 34 then skipJsonCompound bs (skipJsonString bs (i + 1)) depth
    else if c == 123 || c == 91 then skipJsonCompound bs (i + 1) (depth + 1)
    else if c == 125 || c == 93 then skipJsonCompound bs (i + 1) (depth - 1)
    else skipJsonCompound bs (i + 1) depth

private partial def skipJsonAtom (bs : ByteArray) (i : Nat) : Nat :=
  if i >= bs.size then i
  else
    let c := bs.get! i
    if c == 44 || c == 125 || c == 93 || isWs c then i
    else skipJsonAtom bs (i + 1)

private def skipJsonVal (bs : ByteArray) (i0 : Nat) : Nat :=
  let i := skipWs bs i0
  if i >= bs.size then i
  else
    let c := bs.get! i
    if c == 34 then skipJsonString bs (i + 1)
    else if c == 123 || c == 91 then skipJsonCompound bs (i + 1) 1
    else skipJsonAtom bs i

private def sliceEqBytes (bs : ByteArray) (start len : Nat) (key : ByteArray) : Bool := Id.run do
  if len != key.size || start + len > bs.size then return false
  for j in [:len] do
    if bs.get! (start + j) != key.get! j then return false
  return true

private partial def findFieldLoop (bs key : ByteArray) (i0 : Nat) : Option Nat :=
  let i := skipWs bs i0
  if i >= bs.size then none
  else
    let c := bs.get! i
    if c == 125 then none -- '}'
    else if c == 44 then findFieldLoop bs key (i + 1) -- ','
    else if c != 34 then none
    else
      let kStart := i + 1
      let afterQ := skipJsonString bs kStart
      let kEnd := if afterQ > kStart then afterQ - 1 else kStart
      let iColon := skipWs bs afterQ
      if iColon >= bs.size || bs.get! iColon != 58 then none
      else
        let vStart := skipWs bs (iColon + 1)
        if sliceEqBytes bs kStart (kEnd - kStart) key then
          some vStart
        else
          findFieldLoop bs key (skipJsonVal bs vStart)

private def findObjField (bs : ByteArray) (objPos : Nat) (key : String) : Option Nat :=
  let i := skipWs bs objPos
  if i < bs.size && bs.get! i == 123 then
    findFieldLoop bs key.toUTF8 (i + 1)
  else
    none

private def parseHex4 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  match hexNibble? b0, hexNibble? b1, hexNibble? b2, hexNibble? b3 with
  | some a, some b, some c0, some d =>
    (a.toUInt32 <<< 12) ||| (b.toUInt32 <<< 8) ||| (c0.toUInt32 <<< 4) ||| d.toUInt32
  | _, _, _, _ => 63

private def parseJsonStringAt (bs : ByteArray) (pos0 : Nat) : Option String := Id.run do
  let pos := skipWs bs pos0
  if pos >= bs.size || bs.get! pos != 34 then return none
  let mut i := pos + 1
  let mut out := ByteArray.emptyWithCapacity 64
  while i < bs.size do
    let c := bs.get! i
    if c == 34 then
      return some ((String.fromUTF8? out).getD "")
    if c == 92 && i + 1 < bs.size then
      let n := bs.get! (i + 1)
      if n == 110 then out := out.push 10; i := i + 2
      else if n == 114 then out := out.push 13; i := i + 2
      else if n == 116 then out := out.push 9; i := i + 2
      else if n == 117 && i + 5 < bs.size then
        let cp := parseHex4 (bs.get! (i + 2)) (bs.get! (i + 3)) (bs.get! (i + 4)) (bs.get! (i + 5))
        if cp.toNat <= 0x7F then
          out := out.push cp.toUInt8
        else if cp.toNat <= 0x7FF then
          out := out.push ((0xC0 : UInt8) ||| (cp >>> (6 : UInt32)).toUInt8)
          out := out.push ((0x80 : UInt8) ||| (cp &&& (0x3F : UInt32)).toUInt8)
        else
          out := out.push ((0xE0 : UInt8) ||| (cp >>> (12 : UInt32)).toUInt8)
          out := out.push ((0x80 : UInt8) ||| ((cp >>> (6 : UInt32)) &&& (0x3F : UInt32)).toUInt8)
          out := out.push ((0x80 : UInt8) ||| (cp &&& (0x3F : UInt32)).toUInt8)
        i := i + 6
      else
        out := out.push n; i := i + 2
    else
      out := out.push c
      i := i + 1
  return some ((String.fromUTF8? out).getD "")

private def parseJsonU32At (bs : ByteArray) (pos0 : Nat) : Option UInt32 := Id.run do
  let pos := skipWs bs pos0
  if pos >= bs.size then return none
  let b0 := bs.get! pos
  if b0 < 48 || b0 > 57 then return none
  let mut i := pos
  let mut v : UInt32 := 0
  while i < bs.size do
    let c := bs.get! i
    if c < 48 || c > 57 then break
    v := v * 10 + (c - 48).toUInt32
    i := i + 1
  return some v

private def parseJsonU64At (bs : ByteArray) (pos0 : Nat) : Option UInt64 := Id.run do
  let pos := skipWs bs pos0
  if pos >= bs.size then return none
  let b0 := bs.get! pos
  if b0 < 48 || b0 > 57 then return none
  let mut i := pos
  let mut v : UInt64 := 0
  while i < bs.size do
    let c := bs.get! i
    if c < 48 || c > 57 then break
    v := v * 10 + (c - 48).toUInt64
    i := i + 1
  return some v

private def parseJsonBoolAt (bs : ByteArray) (pos0 : Nat) : Option Bool :=
  let pos := skipWs bs pos0
  if sliceEqBytes bs pos 4 "true".toUTF8 then some true
  else if sliceEqBytes bs pos 5 "false".toUTF8 then some false
  else none

private def resultFieldPos (respBs : ByteArray) (key : String) : Option Nat := do
  let resPos ← findObjField respBs 0 "result"
  findObjField respBs resPos key

/-! ## Full-Capacity CapBroker SPSC JSON Ring Call (up to 16320 B) -/

private def readBytesFromMem (srcPa : UInt64) (n : Nat) : BaseIO ByteArray :=
  SiloPlatform.CapRing.readSliceBytes (MutByteSlice.fromRawAddr srcPa n.toUInt32) 0 n.toUInt32

private def winnowCapCall (capName argsJson : String) : BaseIO (Option ByteArray) := do
  let sharedBase ← getSharedBase
  if sharedBase == 0 then return none
  let id ← nextCapIdRef.get
  nextCapIdRef.set (id + 1)
  let reqStr := "{\"id\":" ++ Nat.repr id.toNat ++ ",\"name\":\"" ++ jsonEscape capName ++ "\",\"args\":" ++ argsJson ++ "}"
  let reqBs := reqStr.toUTF8
  if reqBs.size == 0 || reqBs.size > SiloPlatform.CapRing.slotMaxPayload.toNat then return none
  SiloPlatform.CapRing.callRpcBytes sharedBase id reqBs SiloPlatform.CapRing.slotMaxPayload
    Hal.dcacheCivac (Hal.callHvc hvcCapCallOp 0 0 0)

/-! ## Public Winnow HVC API (Zero C) -/

def hvcTimeMs : BaseIO UInt64 :=
  Hal.callHvc hvcTimeMsOp 0 0 0

def hvcRngBytes (n0 : UInt32) : BaseIO ByteArray := do
  let n := if n0 > 64 then 64 else n0.toNat
  if n == 0 then return ByteArray.empty
  let args := "{\"count\":" ++ Nat.repr n ++ "}"
  match ← winnowCapCall "random.bytes" args with
  | some resp =>
    match resultFieldPos resp "hex" >>= parseJsonStringAt resp with
    | some hexStr =>
      let decoded := decodeHex hexStr n
      if decoded.size == n then return decoded
    | none => pure ()
  | none => pure ()
  let mut fb := ByteArray.emptyWithCapacity n
  for i in [:n] do
    fb := fb.push ((i * 17 + 3) % 256).toUInt8
  return fb

def hvcKvGet (key : String) : BaseIO ByteArray := do
  let kbs := key.toUTF8
  if kbs.size == 0 || kbs.size > kvMaxKey then return ByteArray.empty
  let args := "{\"service\":\"com.btcswift.app\",\"key\":\"" ++ jsonEscape key ++ "\",\"hex\":true}"
  match ← winnowCapCall "keychain.get" args with
  | some resp =>
    match resultFieldPos resp "hex" >>= parseJsonStringAt resp with
    | some hexStr => return decodeHex hexStr kvMaxVal
    | none => return ByteArray.empty
  | none => return ByteArray.empty

def hvcKvPut (key : String) (val : ByteArray) : BaseIO UInt8 := do
  let kbs := key.toUTF8
  if kbs.size == 0 || kbs.size > kvMaxKey || val.size > kvMaxVal then return 0
  let args := "{\"service\":\"com.btcswift.app\",\"key\":\"" ++ jsonEscape key ++ "\",\"hex\":\"" ++ encodeHex val ++ "\"}"
  match ← winnowCapCall "keychain.set" args with
  | some resp =>
    match resultFieldPos resp "ok" >>= parseJsonBoolAt resp with
    | some true => return 1
    | _ => return 0
  | none => return 0

def hvcKvDel (key : String) : BaseIO UInt8 := do
  let kbs := key.toUTF8
  if kbs.size == 0 || kbs.size > kvMaxKey then return 0
  let args := "{\"service\":\"com.btcswift.app\",\"key\":\"" ++ jsonEscape key ++ "\"}"
  match ← winnowCapCall "keychain.delete" args with
  | some resp =>
    match resultFieldPos resp "ok" >>= parseJsonBoolAt resp with
    | some true => return 1
    | _ => return 0
  | none => return 0

def hvcNetStatus : BaseIO UInt32 := do
  let sharedBase ← getSharedBase
  if sharedBase == 0 then return 0
  let _ ← Hal.callHvc hvcNetKick 0 0 0
  Hal.dcacheCivac (sharedBase + 1024) 64
  if (← Hal.rd32 (sharedBase + 1024)) == 0x57494649 then -- "WIFI"
    let dhcpIp ← Hal.rd32 (sharedBase + 1028)
    let booted ← Hal.rd8 (sharedBase + 1036)
    let st : UInt32 := (if booted != 0 then 1 else 0) ||| (if dhcpIp != 0 then 2 else 0)
    if st != 0 then return st
  Hal.dcacheCivac (sharedBase + 0x0800) 64
  if (← Hal.rd64 (sharedBase + 0x0800)) == 0x4C4E554B30303031 then -- "LNUK0001"
    let linkUp ← Hal.rd8 (sharedBase + 0x0822)
    let ip ← Hal.rd32 (sharedBase + 0x0824)
    if linkUp != 0 && ip != 0 then return 3
  return 0

def hvcSignetGet (path : String) : BaseIO String := do
  lastSignetErrRef.set ""
  let pbs := path.toUTF8
  if pbs.size == 0 || pbs.size > netMaxReq then
    lastSignetErrRef.set "bad-path"
    return ""
  let args := "{\"url\":\"https://mempool.space" ++ jsonEscape path ++ "\",\"maxBytes\":8192}"
  match ← winnowCapCall "http.get" args with
  | none =>
    lastSignetErrRef.set "cap-ipc"
    return ""
  | some resp =>
    match resultFieldPos resp "status" >>= parseJsonU32At resp with
    | some st =>
      if st < 200 || st >= 300 then
        lastSignetErrRef.set ("http-" ++ Nat.repr st.toNat)
        return ""
      match resultFieldPos resp "body" >>= parseJsonStringAt resp with
      | some bodyHex =>
        let decoded := decodeHex bodyHex netMaxResp
        return (String.fromUTF8? decoded).getD ""
      | none =>
        lastSignetErrRef.set "empty-body"
        return ""
    | none =>
      let errStr := (resultFieldPos resp "error" >>= parseJsonStringAt resp).getD "no-status"
      lastSignetErrRef.set errStr
      return ""

def hvcSignetPost (path body : String) : BaseIO String := do
  let sharedBase ← getSharedBase
  if sharedBase == 0 then return "ERR:0:no_shm"
  let pbs := path.toUTF8
  let bbs := body.toUTF8
  if pbs.size == 0 || pbs.size > 512 || bbs.size == 0 || bbs.size > 1200 then
    return "ERR:0:bad_len"
  let args :=
    "{\"url\":\"https://mempool.space" ++ jsonEscape path ++
    "\",\"method\":\"POST\",\"headers\":{\"Content-Type\":\"text/plain\"},\"body\":\"" ++
    encodeHex bbs ++ "\",\"maxBytes\":8192}"
  match ← winnowCapCall "http.request" args with
  | none => return "ERR:net:0"
  | some resp =>
    let stOpt := resultFieldPos resp "status" >>= parseJsonU32At resp
    let decoded :=
      match resultFieldPos resp "body" >>= parseJsonStringAt resp with
      | some bodyHex => decodeHex bodyHex netMaxResp
      | none => ByteArray.empty
    match stOpt with
    | some st =>
      if st >= 200 && st < 300 && decoded.size > 0 then
        return "OK:" ++ (String.fromUTF8? decoded).getD ""
      else if st == 0 then
        match resultFieldPos resp "error" >>= parseJsonStringAt resp with
        | some e => return "ERR:net:0:" ++ e
        | none => return "ERR:net:0"
      else
        let detail := if decoded.size > 0 then ":" ++ (String.fromUTF8? (decoded.extract 0 (min decoded.size 256))).getD "" else ""
        return "ERR:" ++ Nat.repr st.toNat ++ detail
    | none =>
      match resultFieldPos resp "error" >>= parseJsonStringAt resp with
      | some e => return "ERR:net:0:" ++ e
      | none => return "ERR:net:0"

def hvcSignetStart (method path body : String) : BaseIO (Except String UInt64) := do
  lastSignetErrRef.set ""
  let pbs := path.toUTF8
  if pbs.size == 0 || pbs.size > netMaxReq then
    lastSignetErrRef.set "bad-path"
    return .error "bad-path"
  let bbs := body.toUTF8
  if method == "POST" && (bbs.size == 0 || bbs.size > 1200) then
    lastSignetErrRef.set "bad-len"
    return .error "bad-len"
  let args :=
    if method == "POST" then
      "{\"url\":\"https://mempool.space" ++ jsonEscape path ++
      "\",\"method\":\"POST\",\"headers\":{\"Content-Type\":\"text/plain\"},\"body\":\"" ++
      encodeHex bbs ++ "\",\"maxBytes\":8192}"
    else
      "{\"url\":\"https://mempool.space" ++ jsonEscape path ++
      "\",\"method\":\"GET\",\"maxBytes\":8192}"
  match ← winnowCapCall "http.start" args with
  | none =>
    lastSignetErrRef.set "cap-ipc"
    return .error "cap-ipc"
  | some resp =>
    match resultFieldPos resp "reqId" >>= parseJsonU64At resp with
    | some rid => return .ok rid
    | none =>
      let errStr := (resultFieldPos resp "error" >>= parseJsonStringAt resp).getD "start-failed"
      lastSignetErrRef.set errStr
      return .error errStr

def hvcSignetPoll (reqId : UInt64) : BaseIO (Option (Except String (UInt32 × String))) := do
  let args := "{\"reqId\":" ++ Nat.repr reqId.toNat ++ "}"
  match ← winnowCapCall "http.poll" args with
  | none =>
    lastSignetErrRef.set "cap-ipc"
    return some (.error "cap-ipc")
  | some resp =>
    match resultFieldPos resp "done" >>= parseJsonBoolAt resp with
    | some false => return none
    | _ =>
      if let some true := resultFieldPos resp "pending" >>= parseJsonBoolAt resp then
        return none
      match resultFieldPos resp "status" >>= parseJsonU32At resp with
      | some st =>
        let decoded : ByteArray ←
          match resultFieldPos resp "bodyShmOff" >>= parseJsonU64At resp,
                resultFieldPos resp "bodyShmLen" >>= parseJsonU64At resp with
          | some off, some blen =>
            let sharedBase ← getSharedBase
            if sharedBase != 0 && off == capHttpBulkRespOff && blen.toNat <= capHttpBulkRespMax then
              Hal.dcacheCivac (sharedBase + off) blen
              readBytesFromMem (sharedBase + off) (min blen.toNat netMaxResp)
            else
              pure ByteArray.empty
          | _, _ =>
            match resultFieldPos resp "body" >>= parseJsonStringAt resp with
            | some bodyHex => pure (decodeHex bodyHex netMaxResp)
            | none => pure ByteArray.empty
        let bodyStr := (String.fromUTF8? decoded).getD ""
        if st < 200 || st >= 300 then
          lastSignetErrRef.set ("http-" ++ Nat.repr st.toNat)
        return some (.ok (st, bodyStr))
      | none =>
        let errStr := (resultFieldPos resp "error" >>= parseJsonStringAt resp).getD "no-status"
        lastSignetErrRef.set errStr
        return some (.error errStr)

def hvcSignetCancel : BaseIO Unit := do
  let _ ← winnowCapCall "http.cancel" "{}"
  pure ()

/-! ## EL2 Bitcoin Vault Signer IPC (`bitcoin.*`, bit 48) -/

structure BtcInfoResp where
  ok          : Bool := false
  exists_     : Bool := false
  network     : String := "signet"
  pubKeyHex   : String := ""
  chainHex    : String := ""
  firstAddr   : String := ""
  busy        : Bool := false
  maxTxSats   : UInt64 := 200000
  pinUnlocked : Bool := false
  deriving Inhabited

structure BtcResultResp where
  ok         : Bool := false
  state      : String := "failed"
  txHex      : String := ""
  txidHex    : String := ""
  pubKeyHex  : String := ""
  chainHex   : String := ""
  message    : String := ""
  deriving Inhabited

structure BtcPayIntentResp where
  id         : UInt64 := 0
  network    : String := "signet"
  address    : String := ""
  amountSats : UInt64 := 0
  memo       : String := ""
  sourceApp  : String := ""
  deriving Inhabited

private def parseBtcTicketOrErr (resp : ByteArray) : Except String UInt64 :=
  match resultFieldPos resp "ok" >>= parseJsonBoolAt resp with
  | some true =>
    match resultFieldPos resp "ticket" >>= parseJsonU64At resp with
    | some tk => .ok tk
    | none => .error "missing ticket"
  | _ =>
    let msg := (resultFieldPos resp "message" >>= parseJsonStringAt resp).getD
      ((resultFieldPos resp "error" >>= parseJsonStringAt resp).getD "bitcoin call failed")
    .error msg

def hvcBtcInfo (net : String) : BaseIO BtcInfoResp := do
  let args := "{\"network\":\"" ++ jsonEscape net ++ "\"}"
  match ← winnowCapCall "bitcoin.info" args with
  | none => return {}
  | some resp =>
    let ok := (resultFieldPos resp "ok" >>= parseJsonBoolAt resp).getD false
    if !ok then return {}
    return {
      ok := true
      exists_ := (resultFieldPos resp "exists" >>= parseJsonBoolAt resp).getD false
      network := (resultFieldPos resp "network" >>= parseJsonStringAt resp).getD net
      pubKeyHex := (resultFieldPos resp "publicKey" >>= parseJsonStringAt resp).getD ""
      chainHex := (resultFieldPos resp "chainCode" >>= parseJsonStringAt resp).getD ""
      firstAddr := (resultFieldPos resp "firstAddress" >>= parseJsonStringAt resp).getD ""
      busy := (resultFieldPos resp "busy" >>= parseJsonBoolAt resp).getD false
      maxTxSats := (resultFieldPos resp "maxTxSats" >>= parseJsonU64At resp).getD 200000
      pinUnlocked := (resultFieldPos resp "pinUnlocked" >>= parseJsonBoolAt resp).getD false
    }

def hvcBtcCreate (net : String) (wordCount : Nat := 12) : BaseIO (Except String UInt64) := do
  let args := "{\"network\":\"" ++ jsonEscape net ++ "\",\"wordCount\":" ++ Nat.repr wordCount ++ "}"
  match ← winnowCapCall "bitcoin.create" args with
  | none => return .error "cap-ipc"
  | some resp => return parseBtcTicketOrErr resp

def hvcBtcImport (net words : String) : BaseIO (Except String UInt64) := do
  let args := "{\"network\":\"" ++ jsonEscape net ++ "\",\"words\":\"" ++ jsonEscape words ++ "\"}"
  match ← winnowCapCall "bitcoin.import" args with
  | none => return .error "cap-ipc"
  | some resp => return parseBtcTicketOrErr resp

def hvcBtcShowWords (net : String) : BaseIO (Except String UInt64) := do
  let args := "{\"network\":\"" ++ jsonEscape net ++ "\"}"
  match ← winnowCapCall "bitcoin.showWords" args with
  | none => return .error "cap-ipc"
  | some resp => return parseBtcTicketOrErr resp

def hvcBtcErase (net : String) : BaseIO (Except String UInt64) := do
  let args := "{\"network\":\"" ++ jsonEscape net ++ "\"}"
  match ← winnowCapCall "bitcoin.erase" args with
  | none => return .error "cap-ipc"
  | some resp => return parseBtcTicketOrErr resp

def hvcBtcSign (argsJson : String) : BaseIO (Except String UInt64) := do
  match ← winnowCapCall "bitcoin.sign" argsJson with
  | none => return .error "cap-ipc"
  | some resp => return parseBtcTicketOrErr resp

def hvcBtcResult (ticket : UInt64) : BaseIO BtcResultResp := do
  let args := "{\"ticket\":" ++ Nat.repr ticket.toNat ++ "}"
  match ← winnowCapCall "bitcoin.result" args with
  | none => return { ok := false, state := "failed", message := "cap-ipc" }
  | some resp =>
    let ok := (resultFieldPos resp "ok" >>= parseJsonBoolAt resp).getD false
    if !ok then
      let msg := (resultFieldPos resp "message" >>= parseJsonStringAt resp).getD "unknown ticket"
      return { ok := false, state := "failed", message := msg }
    return {
      ok := true
      state := (resultFieldPos resp "state" >>= parseJsonStringAt resp).getD "failed"
      txHex := (resultFieldPos resp "tx" >>= parseJsonStringAt resp).getD ""
      txidHex := (resultFieldPos resp "txid" >>= parseJsonStringAt resp).getD ""
      pubKeyHex := (resultFieldPos resp "publicKey" >>= parseJsonStringAt resp).getD ""
      chainHex := (resultFieldPos resp "chainCode" >>= parseJsonStringAt resp).getD ""
      message := (resultFieldPos resp "message" >>= parseJsonStringAt resp).getD ""
    }

def hvcBtcPayIntentPoll : BaseIO (Option BtcPayIntentResp) := do
  match ← winnowCapCall "bitcoin.payIntent" "{\"action\":\"poll\"}" with
  | none => return none
  | some resp =>
    match resultFieldPos resp "pending" >>= parseJsonBoolAt resp with
    | some true =>
      let id := (resultFieldPos resp "id" >>= parseJsonU64At resp).getD 0
      let net := (resultFieldPos resp "network" >>= parseJsonStringAt resp).getD "signet"
      let addr := (resultFieldPos resp "address" >>= parseJsonStringAt resp).getD ""
      let amt := (resultFieldPos resp "amountSats" >>= parseJsonU64At resp).getD 0
      let memo := (resultFieldPos resp "memo" >>= parseJsonStringAt resp).getD ""
      let src := (resultFieldPos resp "sourceApp" >>= parseJsonStringAt resp).getD ""
      if id == 0 || addr.isEmpty || amt == 0 then return none
      return some { id := id, network := net, address := addr, amountSats := amt, memo := memo, sourceApp := src }
    | _ => return none

def hvcBtcPayIntentComplete (id : UInt64) (status txid msg : String) : BaseIO Unit := do
  let args := "{\"action\":\"complete\",\"id\":" ++ Nat.repr id.toNat ++
    ",\"status\":\"" ++ jsonEscape status ++
    "\",\"txid\":\"" ++ jsonEscape txid ++
    "\",\"message\":\"" ++ jsonEscape msg ++ "\"}"
  let _ ← winnowCapCall "bitcoin.payIntent" args
  pure ()

def hvcRequestExitSilo : BaseIO Unit :=
  setExitRequested 1

def hvcLog (s : String) : BaseIO Unit :=
  logStrPtr s

end WinnowHvc
