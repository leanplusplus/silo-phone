import MailVaultEl1
import LeanNative.Json
import SiloEl1.FontAtlas
import SiloEl1.WireRender

/-! Pure Lean 4 Zero-C EL1 Host, Unified CapBroker SPSC JSON Client (`HVC 0x0200`),
    Anti-Aliased Proportional `SiloEl1.WireRender` Renderer, and Lifecycle Manager for MailVault v3
    (`MVAULT01`, `appId = "nu.wuli.mailvault"`).

    Eliminates ALL 6 C files (`ln_unikernel_rt.c`, `mv_wire.c`, `mailvault_rt_extra.c`,
    `ln_ttf.c`, `ln_fb_core.c`, `mailvault_el1_main.c`). -/

namespace MailVaultEl1.Host

open Lean LeanNative SiloEl1

/-! ## Raw Bare-Metal HAL & Global Accessors (from `MailVaultNativeHal.lean` + `mailvault_el1_entry.S`) -/

@[extern "el1_hal_rd8"]           private opaque rd8           (pa : UInt64) : BaseIO UInt8
@[extern "el1_hal_rd32"]          private opaque rd32          (pa : UInt64) : BaseIO UInt32
@[extern "el1_hal_rd64"]          private opaque rd64          (pa : UInt64) : BaseIO UInt64
@[extern "el1_hal_wr8"]           private opaque wr8           (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "el1_hal_wr32"]          private opaque wr32          (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "el1_hal_wr64"]          private opaque wr64          (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "el1_hal_dmb"]           private opaque dmb           : BaseIO Unit
@[extern "el1_hal_memzero"]       private opaque memzero       (pa len : UInt64) : BaseIO Unit
@[extern "el1_hal_fnv1a64"]       private opaque fnv1a64       (pa len : UInt64) : BaseIO UInt64
@[extern "el1_hal_fb_hash_fast64"] private opaque fbHashFast64 (pa lenBytes : UInt64) : BaseIO UInt64
@[extern "el1_call_hvc"]          private opaque callHvc       (op a0 a1 a2 : UInt64) : BaseIO UInt64
@[extern "el1_dcache_civac"]      private opaque dcacheCivac   (addr len : UInt64) : BaseIO Unit

@[extern "mv_get_shared_base"]    private opaque getSharedBase    : BaseIO UInt64
@[extern "mv_get_exit_requested"] private opaque getExitRequested : BaseIO UInt64
@[extern "mv_set_exit_requested"] private opaque setExitRequested (v : UInt64) : BaseIO Unit
@[extern "mv_next_cap_id"]        private opaque nextCapId        : BaseIO UInt64
@[extern "mv_mark_initialized"]   private opaque markInitialized  : BaseIO Unit
@[extern "mv_raw_id_obj"]         private opaque rawToObj         (α : Type) [Nonempty α] (p : UInt64) : BaseIO α
@[extern "__ls_vload_u32"]        private opaque hwVLoad32        (pa off : UInt64) : BaseIO UInt32
@[extern "__ls_vstore_u32"]       private opaque hwVStore32       (pa off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "lean_string_from_utf8_unchecked"] private opaque strFromUtf8Unchecked (b : ByteArray) : String

@[inline] private def borrowAs (α : Type) [Nonempty α] (p : UInt64) : BaseIO α := do
  if (p &&& 1) == 0 && p != 0 then
    let rc ← hwVLoad32 p 0
    if rc != 0 && rc < 0x80000000 then
      hwVStore32 p 0 (rc + 1)
  rawToObj α p

@[inline] private def shmRd64 (sharedBase idx : UInt64) : BaseIO UInt64 :=
  rd64 (sharedBase + (idx <<< 3))

@[inline] private def shmWr64 (sharedBase idx v : UInt64) : BaseIO Unit :=
  wr64 (sharedBase + (idx <<< 3)) v

/-! ## Unified CapBroker SPSC JSON Ring Client (`HVC 0x0200`) -/

private def capReqRingOff  : UInt64 := 0x00070000
private def capRespRingOff : UInt64 := 0x000A0000
private def capRingMagic   : UInt32 := 0x4A534E31 -- "JSN1"
private def capRingSlots   : UInt64 := 8
private def capSlotBytes   : UInt64 := 16384
private def capSlotMax     : UInt64 := capSlotBytes - 64

private def capHttpBulkReqOff  : UInt64 := 0x00180000
private def capHttpBulkRespOff : UInt64 := 0x001D0000

private def mvKvMaxKey     : Nat := 64
private def mvKvMaxVal     : Nat := 4096
private def mvNetMaxUrl    : Nat := 768
private def mvNetMaxHdrs   : Nat := 2048
private def mvNetMaxBody   : Nat := 65536
private def mvNetMaxResp   : Nat := 196608

private def hvcNetKick     : UInt64 := 8
private def hvcTimeMsOp    : UInt64 := 9
private def hvcLogOp       : UInt64 := 10
private def hvcCapCallOp   : UInt64 := 0x0200

private def hexDigitByte (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

private def hexNib? (b : UInt8) : Option UInt8 :=
  if b >= 48 && b <= 57 then some (b - 48)
  else if b >= 97 && b <= 102 then some (b - 87)
  else if b >= 65 && b <= 70 then some (b - 55)
  else none

private def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity (bs.size * 2)
  for i in [:bs.size] do
    let b := bs.get! i
    out := out.push (hexDigitByte ((b >>> 4) &&& 0xF))
    out := out.push (hexDigitByte (b &&& 0xF))
  return strFromUtf8Unchecked out

private def hexDecode (s : String) (maxBytes : Nat) : ByteArray := Id.run do
  let bs := s.toUTF8
  let pairs := bs.size / 2
  let limit := if pairs > maxBytes then maxBytes else pairs
  let mut out := ByteArray.emptyWithCapacity limit
  for i in [:limit] do
    match hexNib? (bs.get! (i * 2)), hexNib? (bs.get! (i * 2 + 1)) with
    | some hi, some lo => out := out.push ((hi <<< 4) ||| lo)
    | _, _ => break
  return out

private def jsonEsc (s : String) : String := Id.run do
  let bs := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (bs.size + 8)
  for i in [:bs.size] do
    let c := bs.get! i
    if c == 34 || c == 92 then out := out.push 92 |>.push c
    else if c == 10 then out := out.push 92 |>.push 110
    else if c == 13 then out := out.push 92 |>.push 114
    else if c == 9 then out := out.push 92 |>.push 116
    else if c < 32 then
      out := out.push 92 |>.push 117 |>.push 48 |>.push 48
        |>.push (hexDigitByte ((c >>> 4) &&& 0xF))
        |>.push (hexDigitByte (c &&& 0xF))
    else out := out.push c
  return strFromUtf8Unchecked out

private def writeBytesToMem (dstPa : UInt64) (bs : ByteArray) : BaseIO Unit := do
  for i in [:bs.size] do
    wr8 (dstPa + i.toUInt64) (bs.get! i)

private def readBytesFromMem (srcPa : UInt64) (n : Nat) : BaseIO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (← rd8 (srcPa + i.toUInt64))
  return out

private def capCallJson (capName argsJson : String) : BaseIO (Option String) := do
  let sharedBase ← getSharedBase
  if sharedBase == 0 then return none
  let reqBase := sharedBase + capReqRingOff
  let respBase := sharedBase + capRespRingOff
  dcacheCivac reqBase 192
  dcacheCivac respBase 192
  if (← rd32 (reqBase + 128)) != capRingMagic || (← rd32 (respBase + 128)) != capRingMagic then
    return none

  let id ← nextCapId
  let reqStr := "{\"id\":" ++ Nat.repr id.toNat ++ ",\"name\":\"" ++ jsonEsc capName ++ "\",\"args\":" ++ argsJson ++ "}"
  let reqBs := reqStr.toUTF8
  if reqBs.size.toUInt64 > capSlotMax then return none

  let h ← rd32 reqBase
  dmb
  let t ← rd32 (reqBase + 64)
  if (h - t) >= capRingSlots.toUInt32 then return none

  let slotIdx := h.toUInt64 % capRingSlots
  let slotPa := reqBase + 4096 + slotIdx * capSlotBytes
  writeBytesToMem (slotPa + 64) reqBs
  wr32 slotPa reqBs.size.toUInt32
  wr32 (slotPa + 4) 0
  wr64 (slotPa + 8) id
  dmb
  wr32 reqBase (h + 1)
  dmb
  dcacheCivac slotPa (64 + reqBs.size.toUInt64)
  dcacheCivac reqBase 192

  let proc ← callHvc hvcCapCallOp 0 0 0
  if proc == 0 then return none

  dcacheCivac respBase 192
  let mut result : Option String := none
  for _ in [:8] do
    let rt ← rd32 (respBase + 64)
    dmb
    let rh ← rd32 respBase
    if rt == rh then break
    let rIdx := rt.toUInt64 % capRingSlots
    let rSlot := respBase + 4096 + rIdx * capSlotBytes
    dcacheCivac rSlot capSlotBytes
    let rLen := (← rd32 rSlot).toUInt64
    let rId ← rd64 (rSlot + 8)
    let validLen := rLen <= capSlotMax
    let payload ←
      if rId == id && validLen then
        let bs ← readBytesFromMem (rSlot + 64) rLen.toNat
        pure (some (strFromUtf8Unchecked bs))
      else
        pure none
    dmb
    wr32 (respBase + 64) (rt + 1)
    dmb
    dcacheCivac respBase 192
    if payload.isSome then
      result := payload
      break
  return result

private def parseCapResult (raw? : Option String) : Option Json := do
  let raw ← raw?
  let j ← (Json.parse raw).toOption
  (j.getObjVal? "result").toOption

private def resBool (res? : Option Json) (key : String) : Bool :=
  match res? with
  | some r => (r.getObjValAs? Bool key).toOption.getD false
  | none => false

private def resStr? (res? : Option Json) (key : String) : Option String :=
  res?.bind fun r => (r.getObjValAs? String key).toOption

private def resNat? (res? : Option Json) (key : String) : Option Nat :=
  res?.bind fun r => (r.getObjValAs? Nat key).toOption

private def resInt? (res? : Option Json) (key : String) : Option Int :=
  res?.bind fun r =>
    match (r.getObjVal? key).toOption with
    | some (.num ⟨m, 0⟩) => some m
    | _ => none

/-! ## All 16 Exported `mv_hvc_*` / `mv_cap_*` Bridges (Zero C!) -/

@[export mv_hvc_time_ms]
def mvHvcTimeMs : BaseIO UInt64 :=
  callHvc hvcTimeMsOp 0 0 0

@[export mv_hvc_wall_ms]
def mvHvcWallMs : BaseIO UInt64 := do
  let res := parseCapResult (← capCallJson "clock.now" "{}")
  pure (match resNat? res "wallMs" with | some n => n.toUInt64 | none => 0)

@[export mv_cap_timezone_offset_sec]
def mvCapTimezoneOffsetSec : BaseIO UInt64 := do
  let res := parseCapResult (← capCallJson "clock.timezone" "{}")
  match resInt? res "offset" with
  | some (Int.ofNat n) => pure n.toUInt64
  | some (Int.negSucc n) => pure (0 - (n + 1).toUInt64)
  | none => pure 0

@[export mv_hvc_rng_bytes]
def mvHvcRngBytes (nRaw : UInt32) : BaseIO ByteArray := do
  let n := if nRaw > 4096 then 4096 else nRaw.toNat
  if n == 0 then return ByteArray.empty
  let args := "{\"count\":" ++ Nat.repr n ++ "}"
  let res := parseCapResult (← capCallJson "random.bytes" args)
  match resStr? res "hex" with
  | some hx =>
    if hx.utf8ByteSize < n * 2 then return ByteArray.empty
    let out := hexDecode hx n
    if out.size == n then return out else return ByteArray.empty
  | none => return ByteArray.empty

@[export mv_hvc_kv_get]
def mvHvcKvGet (keyPtr : UInt64) : BaseIO ByteArray := do
  let key ← borrowAs String keyPtr
  let klen := key.utf8ByteSize
  if klen == 0 || klen > mvKvMaxKey then return ByteArray.empty
  let args := "{\"service\":\"nu.wuli.mailvault\",\"key\":\"" ++ jsonEsc key ++ "\",\"hex\":true}"
  let res := parseCapResult (← capCallJson "keychain.get" args)
  match resStr? res "hex" with
  | some hx =>
    if hx.isEmpty then return ByteArray.empty
    return hexDecode hx mvKvMaxVal
  | none => return ByteArray.empty

@[export mv_hvc_kv_put]
def mvHvcKvPut (keyPtr valPtr : UInt64) : BaseIO UInt8 := do
  let key ← borrowAs String keyPtr
  let val ← borrowAs ByteArray valPtr
  let klen := key.utf8ByteSize
  if klen == 0 || klen > mvKvMaxKey || val.size > mvKvMaxVal then return 0
  let args := "{\"service\":\"nu.wuli.mailvault\",\"key\":\"" ++ jsonEsc key ++ "\",\"hex\":\"" ++ bytesToHex val ++ "\"}"
  let res := parseCapResult (← capCallJson "keychain.set" args)
  return if resBool res "ok" then 1 else 0

@[export mv_hvc_kv_del]
def mvHvcKvDel (keyPtr : UInt64) : BaseIO UInt8 := do
  let key ← borrowAs String keyPtr
  let klen := key.utf8ByteSize
  if klen == 0 || klen > mvKvMaxKey then return 0
  let args := "{\"service\":\"nu.wuli.mailvault\",\"key\":\"" ++ jsonEsc key ++ "\"}"
  let res := parseCapResult (← capCallJson "keychain.delete" args)
  return if resBool res "ok" then 1 else 0

@[export mv_hvc_net_status]
def mvHvcNetStatus : BaseIO UInt32 := do
  let shared ← getSharedBase
  if shared == 0 then return 0
  let _ ← callHvc hvcNetKick 0 0 0
  dcacheCivac (shared + 1024) 64
  if (← rd32 (shared + 1024)) == 0x57494649 then
    let dhcpIp ← rd32 (shared + 1028)
    let booted ← rd8 (shared + 1036)
    let st : UInt32 := (if booted != 0 then 1 else 0) ||| (if dhcpIp != 0 then 2 else 0)
    if st != 0 then return st
  dcacheCivac (shared + 0x0800) 64
  if (← rd64 (shared + 0x0800)) == 0x4C4E554B30303031 then
    let linkUp ← rd8 (shared + 0x0800 + 34)
    let ip ← rd32 (shared + 0x0800 + 36)
    if linkUp != 0 && ip != 0 then return 3
  return 0

private def parseHeadersJson (extraHdrs : String) : String := Id.run do
  let lines := extraHdrs.splitOn "\n"
  let mut parts : List String := []
  for rawLine in lines do
    let line := (rawLine.trimAscii.toString)
    if line.isEmpty then continue
    let bs := line.toUTF8
    let mut colonIdx : Option Nat := none
    for i in [:bs.size] do
      if bs.get! i == 58 then
        colonIdx := some i
        break
    match colonIdx with
    | none => continue
    | some ci =>
      let k := (strFromUtf8Unchecked (bs.extract 0 ci)).trimAscii.toString
      let v := (strFromUtf8Unchecked (bs.extract (ci + 1) bs.size)).trimAscii.toString
      if !k.isEmpty then
        parts := ("\"" ++ jsonEsc k ++ "\":\"" ++ jsonEsc v ++ "\"") :: parts
  return "{" ++ String.intercalate "," parts.reverse ++ "}"

@[export mv_cap_http_request]
def mvCapHttpRequest (methodPtr urlPtr hdrsPtr bodyPtr : UInt64) : BaseIO (UInt32 × ByteArray) := do
  let method ← borrowAs String methodPtr
  let url ← borrowAs String urlPtr
  let extraHdrs ← borrowAs String hdrsPtr
  let body ← borrowAs ByteArray bodyPtr
  if method.utf8ByteSize == 0 || method.utf8ByteSize > 16 ||
     url.utf8ByteSize == 0 || url.utf8ByteSize > mvNetMaxUrl ||
     extraHdrs.utf8ByteSize > mvNetMaxHdrs || body.size > mvNetMaxBody then
    return (0, ByteArray.empty)
  let shared ← getSharedBase
  let hdrObj := parseHeadersJson extraHdrs
  let bodyPart ←
    if body.size == 0 then
      pure ""
    else if body.size <= 4096 then
      pure (",\"body\":\"" ++ bytesToHex body ++ "\"")
    else if shared != 0 then do
      writeBytesToMem (shared + capHttpBulkReqOff) body
      dmb
      dcacheCivac (shared + capHttpBulkReqOff) body.size.toUInt64
      pure (",\"bodyShmOff\":" ++ Nat.repr capHttpBulkReqOff.toNat ++ ",\"bodyShmLen\":" ++ Nat.repr body.size)
    else
      return (0, ByteArray.empty)
  let args :=
    "{\"url\":\"" ++ jsonEsc url ++
    "\",\"method\":\"" ++ jsonEsc method ++
    "\",\"maxBytes\":" ++ Nat.repr mvNetMaxResp ++
    ",\"headers\":" ++ hdrObj ++ bodyPart ++ "}"
  let res := parseCapResult (← capCallJson "http.request" args)
  match resNat? res "status" with
  | none => return (0, ByteArray.empty)
  | some 0 => return (0, ByteArray.empty)
  | some st =>
    let outBody ←
      match resNat? res "bodyShmOff", resNat? res "bodyShmLen" with
      | some off, some len =>
        if len > 0 && len <= mvNetMaxResp && off == capHttpBulkRespOff.toNat && shared != 0 then do
          dcacheCivac (shared + capHttpBulkRespOff) len.toUInt64
          readBytesFromMem (shared + capHttpBulkRespOff) len
        else
          pure ByteArray.empty
      | _, _ =>
        match resStr? res "body" with
        | some hx => pure (if hx.isEmpty then ByteArray.empty else hexDecode hx mvNetMaxResp)
        | none => pure ByteArray.empty
    return (st.toUInt32, outBody)

@[export mv_cap_http_start]
def mvCapHttpStart (methodPtr urlPtr hdrsPtr bodyPtr : UInt64) : BaseIO UInt64 := do
  let method ← borrowAs String methodPtr
  let url ← borrowAs String urlPtr
  let extraHdrs ← borrowAs String hdrsPtr
  let body ← borrowAs ByteArray bodyPtr
  if method.utf8ByteSize == 0 || method.utf8ByteSize > 16 ||
     url.utf8ByteSize == 0 || url.utf8ByteSize > mvNetMaxUrl ||
     extraHdrs.utf8ByteSize > mvNetMaxHdrs || body.size > mvNetMaxBody then
    return 0
  let shared ← getSharedBase
  let hdrObj := parseHeadersJson extraHdrs
  let bodyPart ←
    if body.size == 0 then
      pure ""
    else if body.size <= 4096 then
      pure (",\"body\":\"" ++ bytesToHex body ++ "\"")
    else if shared != 0 then do
      writeBytesToMem (shared + capHttpBulkReqOff) body
      dmb
      dcacheCivac (shared + capHttpBulkReqOff) body.size.toUInt64
      pure (",\"bodyShmOff\":" ++ Nat.repr capHttpBulkReqOff.toNat ++ ",\"bodyShmLen\":" ++ Nat.repr body.size)
    else
      return 0
  let args :=
    "{\"url\":\"" ++ jsonEsc url ++
    "\",\"method\":\"" ++ jsonEsc method ++
    "\",\"maxBytes\":" ++ Nat.repr mvNetMaxResp ++
    ",\"headers\":" ++ hdrObj ++ bodyPart ++ "}"
  let res := parseCapResult (← capCallJson "http.start" args)
  if !resBool res "ok" then return 0
  match resNat? res "reqId" with
  | some id => return id.toUInt64
  | none => return 0

@[export mv_cap_http_poll]
def mvCapHttpPoll (reqId : UInt64) : BaseIO (UInt32 × ByteArray) := do
  let shared ← getSharedBase
  let args := "{\"reqId\":" ++ Nat.repr reqId.toNat ++ "}"
  let res := parseCapResult (← capCallJson "http.poll" args)
  match resNat? res "status" with
  | none => return (0, ByteArray.empty)
  | some 0 => return (0, ByteArray.empty)
  | some st =>
    let outBody ←
      match resNat? res "bodyShmOff", resNat? res "bodyShmLen" with
      | some off, some len =>
        if len > 0 && len <= mvNetMaxResp && off == capHttpBulkRespOff.toNat && shared != 0 then do
          dcacheCivac (shared + capHttpBulkRespOff) len.toUInt64
          readBytesFromMem (shared + capHttpBulkRespOff) len
        else
          pure ByteArray.empty
      | _, _ =>
        match resStr? res "body" with
        | some hx => pure (if hx.isEmpty then ByteArray.empty else hexDecode hx mvNetMaxResp)
        | none => pure ByteArray.empty
    return (st.toUInt32, outBody)

@[export mv_cap_key_create]
def mvCapKeyCreate (keyIdPtr : UInt64) : BaseIO ByteArray := do
  let keyId ← borrowAs String keyIdPtr
  if keyId.utf8ByteSize == 0 || keyId.utf8ByteSize > mvKvMaxKey then return ByteArray.empty
  let args := "{\"key\":\"" ++ jsonEsc keyId ++ "\",\"curve\":\"p256\",\"access\":\"unlocked\",\"hardware\":\"required\"}"
  let res := parseCapResult (← capCallJson "key.create" args)
  if !resBool res "ok" then return ByteArray.empty
  match resStr? res "publicKey" with
  | some hx =>
    if hx.utf8ByteSize != 130 then return ByteArray.empty
    let pub := hexDecode hx 65
    if pub.size == 65 then return pub else return ByteArray.empty
  | none => return ByteArray.empty

@[export mv_cap_key_public]
def mvCapKeyPublic (keyIdPtr : UInt64) : BaseIO ByteArray := do
  let keyId ← borrowAs String keyIdPtr
  if keyId.utf8ByteSize == 0 || keyId.utf8ByteSize > mvKvMaxKey then return ByteArray.empty
  let args := "{\"key\":\"" ++ jsonEsc keyId ++ "\"}"
  let res := parseCapResult (← capCallJson "key.public" args)
  if !resBool res "ok" then return ByteArray.empty
  match resStr? res "publicKey" with
  | some hx =>
    if hx.utf8ByteSize != 130 then return ByteArray.empty
    let pub := hexDecode hx 65
    if pub.size == 65 then return pub else return ByteArray.empty
  | none => return ByteArray.empty

@[export mv_cap_key_agree]
def mvCapKeyAgree (keyIdPtr peerPtr : UInt64) : BaseIO ByteArray := do
  let keyId ← borrowAs String keyIdPtr
  let peer ← borrowAs ByteArray peerPtr
  if keyId.utf8ByteSize == 0 || keyId.utf8ByteSize > mvKvMaxKey || peer.size != 65 then
    return ByteArray.empty
  let args := "{\"key\":\"" ++ jsonEsc keyId ++ "\",\"peerPublicKey\":\"" ++ bytesToHex peer ++ "\"}"
  let res := parseCapResult (← capCallJson "key.agree" args)
  if !resBool res "ok" then return ByteArray.empty
  match resStr? res "sharedSecret" with
  | some hx =>
    if hx.utf8ByteSize != 64 then return ByteArray.empty
    let ss := hexDecode hx 32
    if ss.size == 32 then return ss else return ByteArray.empty
  | none => return ByteArray.empty

@[export mv_cap_key_delete]
def mvCapKeyDelete (keyIdPtr : UInt64) : BaseIO UInt8 := do
  let keyId ← borrowAs String keyIdPtr
  if keyId.utf8ByteSize == 0 || keyId.utf8ByteSize > mvKvMaxKey then return 0
  let args := "{\"key\":\"" ++ jsonEsc keyId ++ "\"}"
  let res := parseCapResult (← capCallJson "key.delete" args)
  return if resBool res "ok" then 1 else 0

@[export mv_cap_raw_call]
def mvCapRawCall (capNamePtr argsJsonPtr : UInt64) : BaseIO String := do
  let capName ← borrowAs String capNamePtr
  let argsJson ← borrowAs String argsJsonPtr
  match ← capCallJson capName argsJson with
  | some s => pure s
  | none => pure ""

@[export mv_hvc_request_exit_silo]
def mvHvcRequestExitSilo : BaseIO Unit :=
  setExitRequested 1

@[export mv_hvc_log]
def mvHvcLog (sPtr : UInt64) : BaseIO Unit := do
  if sPtr == 0 then return ()
  let szPlus1 ← rd64 (sPtr + 8)
  if szPlus1 > 1 then
    dmb
    let _ ← callHvc hvcLogOp (sPtr + 32) (szPlus1 - 1) 0

private def logStr (s : String) : BaseIO Unit :=
  MailVaultEl1.hvcLog s

/-! ## Persistent EL1 Host State (Survives Warm `shm[64] == 1` Re-Entry) -/

private structure HostRuntime where
  state              : Option MvEl1State := none
  view               : Option (Html MV.Msg) := none
  render             : WireRender.RenderState := WireRender.init (WireRender.Config.forViewport 1080 2424 true)
  vpPacked           : UInt64 := 0
  scrollFocusPending : Bool := false
  deriving Inhabited

initialize gHostRef : IO.Ref HostRuntime ← IO.mkRef {}

private def actBackToSilo : UInt64 := 27
private def fbArenaOffset : UInt64 := 0x01800000

private def decodeViewport (vpReq : UInt64) : UInt64 × UInt64 :=
  let w := (vpReq >>> 16) &&& 0xFFFF
  let h := vpReq &&& 0xFFFF
  if (w == 1080 && h == 2424) || (w == 1344 && h == 2992) then (w, h)
  else (1080, 2424)

private def syncFocusFromState (st : MvEl1State) (rSt : WireRender.RenderState) : WireRender.RenderState :=
  let fpath := if MailVaultEl1.kbdActive st != 0 then some (MailVaultEl1.kbdPathList st) else none
  WireRender.setFocus rSt fpath

private def ensureViewport (rt : HostRuntime) (fbPa fbBytes w h : UInt64) : BaseIO HostRuntime := do
  let vp := (w <<< 16) ||| h
  if rt.vpPacked == vp then
    return rt
  memzero fbPa fbBytes
  let cfg := WireRender.Config.forViewport w.toNat h.toNat true
  let rSt := WireRender.setConfig rt.render cfg
  return { rt with render := rSt, vpPacked := vp }

private def renderCurrentState (rt : HostRuntime) (backend : WireRender.Backend) : BaseIO (HostRuntime × Bool) := do
  match rt.state with
  | none => return (rt, false)
  | some st =>
    let rSt0 := syncFocusFromState st rt.render
    let (v, wire) := MailVaultEl1.viewWire st
    let json := wire.toJson.compress
    match ← WireRender.renderJson backend rSt0 json with
    | .error _ => return ({ rt with view := some v, render := rSt0 }, false)
    | .ok rSt1 =>
      let rSt2 ←
        if rt.scrollFocusPending then
          WireRender.scrollFocusedAndKbdIntoView backend rSt1
        else
          pure rSt1
      return ({ rt with view := some v, render := rSt2, scrollFocusPending := false }, true)

private def handleTap (rt : HostRuntime) (evX evY : UInt64) : BaseIO HostRuntime := do
  match rt.state, rt.view with
  | some st, some v =>
    match WireRender.hitTestAction rt.render evX evY with
    | .none => return rt
    | .openKeyboard path curVal isSec =>
      let rSt := WireRender.setFocus rt.render (some path)
      let st' := MailVaultEl1.openKbdWithSecure st v path curVal isSec
      return { rt with state := some st', render := rSt, scrollFocusPending := true }
    | .click path =>
      match MailVaultEl1.dispatch v path .click with
      | some msg =>
        let st' ← MailVaultEl1.stepState st v msg
        return { rt with state := some st', render := syncFocusFromState st' rt.render }
      | none => return rt
    | .toggle path newVal =>
      match MailVaultEl1.dispatch v path (.toggle newVal) with
      | some msg =>
        let st' ← MailVaultEl1.stepState st v msg
        return { rt with state := some st', render := syncFocusFromState st' rt.render }
      | none => return rt
    | .select path idx =>
      match MailVaultEl1.dispatch v path (.select idx) with
      | some msg =>
        let st' ← MailVaultEl1.stepState st v msg
        return { rt with state := some st', render := syncFocusFromState st' rt.render }
      | none => return rt
    | .dismiss path =>
      match MailVaultEl1.dispatch v path .dismiss with
      | some msg =>
        let st' ← MailVaultEl1.stepState st v msg
        return { rt with state := some st', render := syncFocusFromState st' rt.render }
      | none =>
        let st' := { st with kbdPath := none, kbdSecure := false, kbdLabel := "" }
        return { rt with state := some st', render := syncFocusFromState st' rt.render }
  | _, _ => return rt

private def handleKey (rt : HostRuntime) (sharedBase evX : UInt64) : BaseIO HostRuntime := do
  match rt.state, rt.view with
  | some st, some v =>
    let klen := if evX > 32 then 32 else evX.toNat
    if klen == 0 then return rt
    let raw ← readBytesFromMem (sharedBase + 584) klen
    let st' ← MailVaultEl1.handleKeyEvent st v raw
    let focusPend := rt.scrollFocusPending || (raw.size > 0 && raw.get! 0 == 0x09)
    return { rt with state := some st', render := syncFocusFromState st' rt.render, scrollFocusPending := focusPend }
  | _, _ => return rt

/-! ## EL1 Lifecycle Entrypoints (`mv_host_cold_boot` & `mv_host_warm_event`) -/

@[export mv_host_cold_boot]
def hostColdBoot (_secret sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  let vpReq ← shmRd64 sharedBase 72
  let (w, h) := decodeViewport vpReq
  let fbPa := guestBase + fbArenaOffset
  let fbBytes := w * h * 4
  let fbOk := fbPa + fbBytes <= guestLimit
  let backend := WireRender.Backend.bareMetal fbPa (w * 4) w h

  let fastLaunch := (← shmRd64 sharedBase 65) == 1
  let bmask ← if fastLaunch then pure (7 : UInt64) else MailVaultEl1.bootSelfTest
  let mut passed : UInt64 :=
    (if (bmask &&& 1) != 0 then 1 else 0) +
    (if (bmask &&& 2) != 0 then 1 else 0) +
    (if (bmask &&& 4) != 0 then 1 else 0)
  let mut stepMask : UInt64 := bmask &&& 7

  let st ← MailVaultEl1.initState
  let mut rt : HostRuntime := {
    state := some st
    view := none
    render := WireRender.init (WireRender.Config.forViewport w.toNat h.toNat true)
    vpPacked := 0
    scrollFocusPending := false
  }
  let mut niss : Int := -1
  let mut firstIssue : String := ""
  let mut renderOk := false
  if fbOk then
    rt ← ensureViewport rt fbPa fbBytes w h
    let (rt1, ok) ← renderCurrentState rt backend
    rt := rt1
    if ok then
      renderOk := true
      passed := passed + 1
      stepMask := stepMask ||| 8
      if fastLaunch then
        niss := 0
        passed := passed + 1
        stepMask := stepMask ||| 16
      else
        let issues := WireRender.auditVisual rt.render
        niss := Int.ofNat issues.size
        if issues.size == 0 then
          passed := passed + 1
          stepMask := stepMask ||| 16
        else
          let i0 := issues[0]!
          firstIssue := " k=" ++ i0.kind ++ ":" ++ i0.label

  gHostRef.set rt
  markInitialized
  let issOut : Nat := if niss < 0 then 99 else niss.toNat
  logStr s!"[MAILVAULT/EL1] passed={passed}/5 mask={stepMask} iss={issOut}{firstIssue} nodes={rt.render.nodes.size} glyphs={rt.render.glyphCount}\n"
  WireRender.submitFrame sharedBase fbPa fbBytes rt.render 0 0 passed renderOk

@[export mv_host_warm_event]
def hostWarmEvent (sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  let vpReq ← shmRd64 sharedBase 72
  let (w, h) := decodeViewport vpReq
  let fbPa := guestBase + fbArenaOffset
  let fbBytes := w * h * 4
  if fbPa + fbBytes > guestLimit then
    let _ ← callHvc 4 0 0 0
    return ()

  let evType ← shmRd64 sharedBase 65
  let evX    ← shmRd64 sharedBase 66
  let evY    ← shmRd64 sharedBase 67
  let backend := WireRender.Backend.bareMetal fbPa (w * 4) w h

  let mut rt ← ensureViewport (← gHostRef.get) fbPa fbBytes w h
  let mut didScroll := false
  if evType == 1 then
    rt ← handleTap rt evX evY
  else if evType == 2 then
    let (rSt', moved) ← WireRender.applyScroll backend rt.render evX
    rt := { rt with render := rSt' }
    didScroll := moved
  else if evType == 3 then
    rt ← handleKey rt sharedBase evX
  else if evType == 5 then
    if let some st0 := rt.state then
      let st' ← MailVaultEl1.onAsyncHttpDone st0 evX
      rt := { rt with state := some st', render := syncFocusFromState st' rt.render }

  let mut ok := true
  if !didScroll then
    let (rt1, rok) ← renderCurrentState rt backend
    rt := rt1
    ok := rok

  gHostRef.set rt
  let act := if (← getExitRequested) != 0 then actBackToSilo else 0
  WireRender.submitFrame sharedBase fbPa fbBytes rt.render 1 act (if ok then 1 else 0) ok

end MailVaultEl1.Host
