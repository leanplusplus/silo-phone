import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console

/-! Pure-Lean 4 BCM4390 IPC v9 MsgBuf Control & WPA2-PSK Stack (`lean4-stack-v4`).

    - Builds/parses 40-byte `MSG_TYPE_IOCTLPTR_REQ (0x09)` descriptors and 24-byte
      D2H control completions (`MSG_TYPE_IOCTL_CMPLT = 0x0C`, `0x0A`, `0x0B`, `0x0E`).
    - Parses Broadcom `wl_bss_info_t` (v109..v116) + 802.11 Beacon/ProbeRsp IE TLVs
      and selects the strongest saved AP by signed `int8_t` RSSI.
    - Stages WPA2-PSK passphrases (`WLC_SET_WSEC_PMK = 268`) exclusively through a
      local `@* SecretBuffer` (`alloc`/`uset`/`declassify%`/`wipe`) and scrubs DMA
      buffers via `Hal.memzero`.
    - Zero hardcoded SSIDs, PSKs, or private IPs; zero `@[secret]` declarations. -/

namespace SiloEl2

namespace WifiWpa

/-! ## 1. BCM4390 IPC v9 MsgBuf & WLC IOCTL Constants -/

def msgTypeIoctlPtrReq  : UInt8  := 0x09
def msgTypeIoctlPtrAck  : UInt8  := 0x0A
def msgTypeIoctlRespPost : UInt8 := 0x0B
def msgTypeIoctlCmplt   : UInt8  := 0x0C
def msgTypeEventBufPost : UInt8  := 0x0D
def msgTypeWlEvent      : UInt8  := 0x0E

def ioctlReqMsgLen      : Nat    := 32
def ioctlCtrlSubItemLen : Nat    := 40
def ioctlCtrlCplItemLen : Nat    := 24

def wlcUp               : UInt32 := 2
def wlcSetInfra         : UInt32 := 20
def wlcSetAuth          : UInt32 := 22
def wlcSetSsid          : UInt32 := 26
def wlcScan             : UInt32 := 50
def wlcSetWsec          : UInt32 := 134
def wlcSetWpaAuth       : UInt32 := 165
def wlcGetVar           : UInt32 := 262
def wlcSetVar           : UInt32 := 263
def wlcSetWsecPmk       : UInt32 := 268
def wlcEEscanResult     : UInt32 := 69

def aesEnabled          : UInt32 := 0x04
def wpa2AuthPsk         : UInt32 := 0x80
def wpa3AuthSaePsk      : UInt32 := 0x40000
def wlAuthOpen          : UInt32 := 0
def wlAuthSae           : UInt32 := 3
def wsecPassphraseFlag  : UInt16 := 1
def wsecMinPskLen       : Nat    := 8
def wsecMaxPskLen       : Nat    := 64
def wsecPmkPayloadLen   : Nat    := 264
def wlcSsidPayloadLen   : Nat    := 36
def escanReqVerV1       : UInt32 := 1
def wlScanActionStart   : UInt16 := 1
def dot11BssTypeAny     : UInt8  := 2
def wlEscanV1StructLen  : Nat    := 72

def varTagVer           : UInt32 := 0
def varTagCurEtherAddr  : UInt32 := 1
def varTagEscan         : UInt32 := 2
def varTagWlcUp         : UInt32 := 3
def varTagSupWpa        : UInt32 := 4
def varTagSetInfra      : UInt32 := 5
def varTagSetAuth       : UInt32 := 6
def varTagSetWsec       : UInt32 := 7
def varTagSetWpaAuth    : UInt32 := 8

def wlBssVer109         : UInt32 := 109
def wlBssVer116         : UInt32 := 116
def wlBssMinLen         : Nat    := 0x7C
def wlBssOffSsidLen     : Nat    := 0x12
def wlBssOffSsid        : Nat    := 0x13
def wlBssOffChanspec    : Nat    := 0x48
def wlBssOffRssi        : Nat    := 0x4E
def wlBssOffCtlCh       : Nat    := 0x58
def wlBssOffIeOffset    : Nat    := 0x74
def wlBssOffIeLength    : Nat    := 0x78

def ieTagSsid           : UInt8  := 0x00
def ieTagDsParam        : UInt8  := 0x03
def ieTagRsn            : UInt8  := 0x30

/-! ## 2. Structured Results -/

structure IoctlResp where
  msgType : UInt8
  status  : UInt16
  transId : UInt16
  respLen : UInt16
  ok      : Bool
  deriving Repr, BEq

structure EscanBss where
  ssid     : ByteArray
  channel  : UInt8
  rssiI8   : UInt8
  rsnFlags : UInt8

structure SavedApMatch where
  savedIdx : Nat
  apIdx    : Nat
  rssiI8   : UInt8
  deriving Repr, BEq

/-! ## 3. Bounds-Safe ByteArray Helpers -/

@[inline] def byteAt (b : @& ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

@[inline] def readU16Le (b : @& ByteArray) (off : Nat) : UInt16 :=
  (byteAt b off).toUInt16 ||| ((byteAt b (off + 1)).toUInt16 <<< 8)

@[inline] def readU32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  (byteAt b off).toUInt32 |||
  ((byteAt b (off + 1)).toUInt32 <<< 8) |||
  ((byteAt b (off + 2)).toUInt32 <<< 16) |||
  ((byteAt b (off + 3)).toUInt32 <<< 24)

@[inline] def pushLe16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

@[inline] def pushLe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

@[inline] def pushLe64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushLe32 (pushLe32 b v.toUInt32) (v >>> 32).toUInt32

def pushZeros (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := b
  for _ in [:n] do
    out := out.push 0
  return out

def appendBytes (dst src : ByteArray) : ByteArray := Id.run do
  let mut out := dst
  for i in [:src.size] do
    out := out.push (byteAt src i)
  return out

def sliceBytes (b : @& ByteArray) (start len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [:len] do
    out := out.push (byteAt b (start + i))
  return out

def bytesEq (a b : @& ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [:a.size] do
    if byteAt a i != byteAt b i then return false
  return true

/-! ## 4. Pure MsgBuf Descriptor Word Helpers & ByteArray Builders/Parsers -/

/-- Pure 64-bit word 0 of 40-byte `ioctl_req_msg_t` (`msg_type=0x09` at `[7:0]`, `req_id` at `[63:32]`). -/
@[inline] def ioctlReqWord0 (reqId : UInt32) : UInt64 :=
  msgTypeIoctlPtrReq.toUInt64 ||| (reqId.toUInt64 <<< 32)

/-- Pure 64-bit word 1 of `ioctl_req_msg_t` (`cmd` `[31:0]`, `trans_id` `[47:32]`, `input_buf_len` `[63:48]`). -/
@[inline] def ioctlReqWord1 (cmd : UInt32) (transId inLen : UInt16) : UInt64 :=
  cmd.toUInt64 ||| (transId.toUInt64 <<< 32) ||| (inLen.toUInt64 <<< 48)

/-- Pure 64-bit word 2 of `ioctl_req_msg_t` (`output_buf_len` `[15:0]`, `rsvd[3]=0`). -/
@[inline] def ioctlReqWord2 (outLen : UInt16) : UInt64 :=
  outLen.toUInt64

/-- Pure 64-bit word 3 of `ioctl_req_msg_t` (`host_input_buf_addr`). -/
@[inline] def ioctlReqWord3 (ioctlBufPa : UInt64) : UInt64 :=
  ioctlBufPa

/-- Pure metadata `(cmd, inLen, outLen)` for `buildIoctlGetVar` (`varTag ∈ 0..8`). -/
def getvarMeta (varTag : UInt32) : Option (UInt32 × UInt16 × UInt16) :=
  if varTag == varTagVer then some (wlcGetVar, 4, 256)
  else if varTag == varTagCurEtherAddr then some (wlcGetVar, 14, 64)
  else if varTag == varTagEscan then some (wlcSetVar, 78, 78)
  else if varTag == varTagWlcUp then some (wlcUp, 4, 4)
  else if varTag == varTagSupWpa then some (wlcSetVar, 12, 12)
  else if varTag == varTagSetInfra then some (wlcSetInfra, 4, 4)
  else if varTag == varTagSetAuth then some (wlcSetAuth, 4, 4)
  else if varTag == varTagSetWsec then some (wlcSetWsec, 4, 4)
  else if varTag == varTagSetWpaAuth then some (wlcSetWpaAuth, 4, 4)
  else none

/-- Pure 40-byte `MSG_TYPE_IOCTLPTR_REQ (0x09)` H2D control descriptor (`bcmmsgbuf.h:423`). -/
def encodeIoctlDesc40 (cmd reqId transId : UInt32) (inLen outLen : UInt16) (ioctlBufPa : UInt64) : ByteArray :=
  let b := ByteArray.emptyWithCapacity ioctlCtrlSubItemLen
  let b := pushLe64 b (ioctlReqWord0 reqId)
  let b := pushLe64 b (ioctlReqWord1 cmd transId.toUInt16 inLen)
  let b := pushLe64 b (ioctlReqWord2 outLen)
  let b := pushLe64 b (ioctlReqWord3 ioctlBufPa)
  pushLe64 b 0

/-- Build 40-byte `MSG_TYPE_IOCTLPTR_REQ (0x09)` descriptor followed by `payload` as a `ByteArray`. -/
def buildIoctlSetReq (cmd reqId transId : UInt32) (payload : @& ByteArray) (outLen : UInt16)
    (ioctlBufPa : UInt64) : ByteArray :=
  let desc := encodeIoctlDesc40 cmd reqId transId payload.size.toUInt16 outLen ioctlBufPa
  appendBytes desc payload

/-- Build 40-byte `MSG_TYPE_IOCTLPTR_REQ (0x09)` descriptor + Broadcom IOCTL/IOVAR payload for `varTag`:
    - `0`: `WLC_GET_VAR` `"ver\0"` (4B in, 256B out)
    - `1`: `WLC_GET_VAR` `"cur_etheraddr\0"` (14B in, 64B out)
    - `2`: `WLC_SET_VAR` `"escan\0"` + 72B `wl_escan_params_v1_t` (78B)
    - `3`: `WLC_UP` (4B zero)
    - `4`: `WLC_SET_VAR` `"sup_wpa\0"` + `uint32(1)` (12B)
    - `5`: `WLC_SET_INFRA` = 1 (4B)
    - `6`: `WLC_SET_AUTH` = 0 (4B)
    - `7`: `WLC_SET_WSEC` = `AES_ENABLED (4)` (4B)
    - `8`: `WLC_SET_WPA_AUTH` = `WPA2_AUTH_PSK (0x80)` (4B) -/
def buildIoctlGetVar (varTag reqId transId : UInt32) (ioctlBufPa : UInt64) : Option ByteArray :=
  if varTag == varTagVer then
    let pay := (((ByteArray.emptyWithCapacity 4).push 0x76).push 0x65).push 0x72 |>.push 0x00
    some (buildIoctlSetReq wlcGetVar reqId transId pay 256 ioctlBufPa)
  else if varTag == varTagCurEtherAddr then
    let pay := "cur_etheraddr".toUTF8.push 0
    some (buildIoctlSetReq wlcGetVar reqId transId pay 64 ioctlBufPa)
  else if varTag == varTagEscan then
    let hdr := "escan".toUTF8.push 0
    let b := hdr
    let b := pushLe32 b escanReqVerV1
    let b := pushLe16 b wlScanActionStart
    let b := pushLe16 b transId.toUInt16
    -- wl_scan_params_t (64 B): ssid(36 B zero), bssid(6 B FF), bss_type(2), scan_type(0), 4x-1, channel_num(0)
    let b := pushZeros b 36
    let b := (((((b.push 0xFF).push 0xFF).push 0xFF).push 0xFF).push 0xFF).push 0xFF
    let b := (b.push dot11BssTypeAny).push 0
    let b := pushLe32 b 0xFFFFFFFF
    let b := pushLe32 b 0xFFFFFFFF
    let b := pushLe32 b 0xFFFFFFFF
    let b := pushLe32 b 0xFFFFFFFF
    let b := pushLe32 b 0
    some (buildIoctlSetReq wlcSetVar reqId transId b 78 ioctlBufPa)
  else if varTag == varTagWlcUp then
    let pay := pushLe32 (ByteArray.emptyWithCapacity 4) 0
    some (buildIoctlSetReq wlcUp reqId transId pay 4 ioctlBufPa)
  else if varTag == varTagSupWpa then
    let pay := pushLe32 ("sup_wpa".toUTF8.push 0) 1
    some (buildIoctlSetReq wlcSetVar reqId transId pay 12 ioctlBufPa)
  else if varTag == varTagSetInfra then
    let pay := pushLe32 (ByteArray.emptyWithCapacity 4) 1
    some (buildIoctlSetReq wlcSetInfra reqId transId pay 4 ioctlBufPa)
  else if varTag == varTagSetAuth then
    let pay := pushLe32 (ByteArray.emptyWithCapacity 4) 0
    some (buildIoctlSetReq wlcSetAuth reqId transId pay 4 ioctlBufPa)
  else if varTag == varTagSetWsec then
    let pay := pushLe32 (ByteArray.emptyWithCapacity 4) aesEnabled
    some (buildIoctlSetReq wlcSetWsec reqId transId pay 4 ioctlBufPa)
  else if varTag == varTagSetWpaAuth then
    let pay := pushLe32 (ByteArray.emptyWithCapacity 4) wpa2AuthPsk
    some (buildIoctlSetReq wlcSetWpaAuth reqId transId pay 4 ioctlBufPa)
  else
    none

/-- Pure D2H control completion decoder from header words `(mt, status, respLen, transId)`. -/
def decodeIoctlRespFields (mt : UInt8) (status respLen transId : UInt16) : Option IoctlResp :=
  let known := mt == msgTypeIoctlCmplt || mt == msgTypeIoctlPtrAck ||
               mt == msgTypeIoctlRespPost || mt == msgTypeWlEvent
  if !known then none
  else some { msgType := mt, status, transId, respLen, ok := status == 0 }

/-- Parse a 24-byte Broadcom D2H control completion (`MSG_TYPE_IOCTL_CMPLT = 0x0C`,
    `0x0A`, `0x0B`, or `0x0E`) from `buf`. -/
def parseIoctlResp (buf : @& ByteArray) : Option IoctlResp :=
  if buf.size < ioctlCtrlCplItemLen then none
  else
    decodeIoctlRespFields
      (byteAt buf 0)
      (readU16Le buf 8)
      (readU16Le buf 12)
      (readU16Le buf 14)

private def parseRsnAkmFlags (buf : @& ByteArray) (start stop : Nat) : UInt8 := Id.run do
  -- Full 802.11 RSN IE body: version(2) + groupCipher(4) + pairwiseCount(2) + pairwise[4*n] + akmCount(2) + akm[4*m]
  -- (Strictly inspects only AKM suites so trailing BIP-CMAC-128 group management cipher 00-0F-AC:06 never false-matches PSK.)
  if start + 10 > stop then
    if stop >= start + 4 then
      for pos in [start : stop - 3] do
        if byteAt buf pos == 0x00 && byteAt buf (pos + 1) == 0x0F &&
           byteAt buf (pos + 2) == 0xAC && byteAt buf (pos + 3) == 0x08 then
          return 0x02
    return 0x01
  let pwCnt := (readU16Le buf (start + 6)).toNat
  let akmCntOff := start + 8 + pwCnt * 4
  if akmCntOff + 2 > stop then return 0x01
  let akmCnt := (readU16Le buf akmCntOff).toNat
  let akmBase := akmCntOff + 2
  let mut hasPsk := false
  let mut hasSae := false
  let lim := if akmCnt <= 8 then akmCnt else 8
  for i in [:lim] do
    let pos := akmBase + i * 4
    if pos + 4 > stop then break
    if byteAt buf pos == 0x00 && byteAt buf (pos + 1) == 0x0F && byteAt buf (pos + 2) == 0xAC then
      let t := byteAt buf (pos + 3)
      if t == 0x02 || t == 0x06 then hasPsk := true
      if t == 0x08 then hasSae := true
  let mut flg : UInt8 := 0
  if hasSae then flg := flg ||| 0x02
  if hasPsk || !hasSae then flg := flg ||| 0x01
  return flg

/-- Parse Broadcom `wl_bss_info_t` (v109..v116) + 802.11 Beacon/ProbeRsp IE TLVs. -/
def parseEscanBss (buf : @& ByteArray) : Option EscanBss := Id.run do
  if buf.size < wlBssMinLen then return none
  let ver := readU32Le buf 0
  let recLen := (readU32Le buf 4).toNat
  if ver < wlBssVer109 || ver > wlBssVer116 || recLen < wlBssMinLen then
    return none

  let rawSsidLen := (byteAt buf wlBssOffSsidLen).toNat
  let ssidLen0 := if rawSsidLen <= 32 then rawSsidLen else 32
  let mut ssid := if ssidLen0 > 0 then sliceBytes buf wlBssOffSsid ssidLen0 else ByteArray.emptyWithCapacity 0

  let chanspec := readU16Le buf wlBssOffChanspec
  let ctlCh := byteAt buf wlBssOffCtlCh
  let mut ch : UInt8 := if ctlCh != 0 then ctlCh else (chanspec &&& 0xFF).toUInt8
  let rssiI8 := (readU16Le buf wlBssOffRssi &&& 0xFF).toUInt8

  let ieOffRel := (readU16Le buf wlBssOffIeOffset).toNat
  let ieLen := (readU32Le buf wlBssOffIeLength).toNat
  let effLen := if recLen <= buf.size then recLen else buf.size
  let mut rsnFlags : UInt8 := 0

  if ieOffRel >= wlBssMinLen && ieOffRel <= effLen then
    let ieStop := if ieOffRel + ieLen <= effLen then ieOffRel + ieLen else effLen
    let mut pos := ieOffRel
    for _ in [:64] do
      if pos + 2 > ieStop then break
      let tag := byteAt buf pos
      let len := (byteAt buf (pos + 1)).toNat
      let dataOff := pos + 2
      let nextPos := dataOff + len
      if nextPos > ieStop then break
      if tag == ieTagSsid && ssid.size == 0 && len > 0 && len <= 32 then
        ssid := sliceBytes buf dataOff len
      if tag == ieTagDsParam && ch == 0 && len >= 1 then
        ch := byteAt buf dataOff
      if tag == ieTagRsn then
        rsnFlags := rsnFlags ||| parseRsnAkmFlags buf dataOff nextPos
      pos := nextPos

  return some { ssid := ssid, channel := ch, rssiI8 := rssiI8, rsnFlags := rsnFlags }

/-- Order-preserving unsigned rank for signed `int8_t` RSSI dBm (`-128 -> 0`, `-1 -> 127`). -/
@[inline] def rssiSignedRank (rssiI8 : UInt8) : UInt8 :=
  rssiI8 ^^^ 0x80

/-- Select the scanned AP with the strongest signed `int8_t` RSSI matching one of `savedSsids`.
    Strict `>` preserves the earlier match on ties. -/
def selectBestSavedAp (savedSsids : @& Array ByteArray) (scannedAps : @& Array EscanBss) : Option SavedApMatch := Id.run do
  let mut best : Option SavedApMatch := none
  for apIdx in [:scannedAps.size] do
    if hAp : apIdx < scannedAps.size then
      let ap := scannedAps[apIdx]
      if ap.ssid.size >= 1 && ap.ssid.size <= 32 then
        for sIdx in [:savedSsids.size] do
          if hSav : sIdx < savedSsids.size then
            let saved := savedSsids[sIdx]
            if saved.size >= 1 && saved.size <= 32 && bytesEq ap.ssid saved then
              let takeIt := match best with
                | none => true
                | some cur => rssiSignedRank ap.rssiI8 > rssiSignedRank cur.rssiI8
              if takeIt then
                best := some { savedIdx := sIdx, apIdx := apIdx, rssiI8 := ap.rssiI8 }
  return best

/-! ## 5. Physical RAM / DMA Staging & WPA2-PSK `SecretBuffer` Handling -/

/-- Write a 40-byte `MSG_TYPE_IOCTLPTR_REQ (0x09)` descriptor to physical RAM at `descPa`. -/
def writeIoctlDesc40Ram (descPa : UInt64) (cmd reqId transId : UInt32)
    (inLen outLen : UInt16) (ioctlBufPa : UInt64) : BaseIO Unit := do
  Hal.memzero descPa ioctlCtrlSubItemLen.toUInt64
  Hal.wr8 descPa msgTypeIoctlPtrReq
  Hal.wr32LeMem (descPa + 4) reqId
  Hal.wr32LeMem (descPa + 8) cmd
  Hal.wr16LeMem (descPa + 12) transId.toUInt16
  Hal.wr16LeMem (descPa + 14) inLen
  Hal.wr16LeMem (descPa + 16) outLen
  Hal.wr32LeMem (descPa + 24) ioctlBufPa.toUInt32
  Hal.wr32LeMem (descPa + 28) (ioctlBufPa >>> 32).toUInt32

/-- Stage an arbitrary IOCTL request descriptor (`ioctlDescPa`) + payload (`ioctlBufPa`) in RAM. -/
def stageIoctlSetReq (ioctlDescPa ioctlBufPa : UInt64) (cmd reqId transId : UInt32)
    (payload : @& ByteArray) (outLen : UInt16) : BaseIO Bool := do
  if ioctlDescPa == 0 || ioctlBufPa == 0 then return false
  if payload.size > 0 then
    Hal.writeBytes ioctlBufPa payload 0 payload.size.toUInt32
  writeIoctlDesc40Ram ioctlDescPa cmd reqId transId payload.size.toUInt16 outLen ioctlBufPa
  return true

/-- Stage one of the standard `buildIoctlGetVar` requests into `ioctlDescPa` and `ioctlBufPa`. -/
def stageIoctlGetVar (ioctlDescPa ioctlBufPa : UInt64) (varTag reqId transId : UInt32) : BaseIO Bool := do
  if ioctlDescPa == 0 || ioctlBufPa == 0 then return false
  match buildIoctlGetVar varTag reqId transId ioctlBufPa with
  | none => return false
  | some frame =>
    let payLen := frame.size - ioctlCtrlSubItemLen
    Hal.writeBytes ioctlDescPa frame 0 ioctlCtrlSubItemLen.toUInt32
    if payLen > 0 then
      Hal.writeBytes ioctlBufPa frame ioctlCtrlSubItemLen.toUInt32 payLen.toUInt32
    return true

/-- Read and parse a 24-byte D2H control completion from physical RAM at `respPa`. -/
def parseIoctlRespRam (respPa : UInt64) (len : UInt32) : BaseIO (Option IoctlResp) := do
  if respPa == 0 || len.toNat < ioctlCtrlCplItemLen then return none
  let bytes ← Hal.readBytes respPa len
  return parseIoctlResp bytes

/-- Zeroize the 264-byte `wsec_pmk_t` DMA payload buffer via `Hal.memzero`. -/
def scrubPmkDma (ioctlBufPa : UInt64) : BaseIO Unit := do
  if ioctlBufPa != 0 then
    Hal.memzero ioctlBufPa wsecPmkPayloadLen.toUInt64
    Hal.dmb

/-- Stage `WLC_SET_WSEC_PMK (268)` (`wsec_pmk_t`, 264 B) + 40-byte `MSG_TYPE_IOCTLPTR_REQ (0x09)`
    into `ioctlBufPa` and `ioctlDescPa`. Passphrase bytes are staged exclusively through a local
    `@* SecretBuffer` (`alloc`, `uset`, `declassify%`, `wipe`) without crossing function boundaries. -/
def stageWsecPmkAndScrub (ioctlDescPa ioctlBufPa : UInt64) (pskBytes : @& ByteArray)
    (reqId transId : UInt32) : BaseIO Bool := do
  let plen := pskBytes.size
  if ioctlDescPa == 0 || ioctlBufPa == 0 then return false
  if plen < wsecMinPskLen || plen > wsecMaxPskLen then return false

  Hal.memzero ioctlBufPa wsecPmkPayloadLen.toUInt64
  Hal.wr16LeMem ioctlBufPa plen.toUInt16
  Hal.wr16LeMem (ioctlBufPa + 2) wsecPassphraseFlag

  -- Local @* SecretBuffer: never passed across function boundaries.
  let mut sbuf := SecretBuffer.alloc plen.toUSize
  for i in [:plen] do
    let b := byteAt pskBytes i
    sbuf := SecretBuffer.uset sbuf i.toUSize b
  for i in [:plen] do
    let b := declassify% "wsec pmk byte" (SecretBuffer.uget sbuf i.toUSize)
    Hal.wr8 (ioctlBufPa + 4 + i.toUInt64) b
  let wiped := SecretBuffer.wipe sbuf
  let wipeOk := SecretBuffer.size wiped == plen.toUSize

  writeIoctlDesc40Ram ioctlDescPa wlcSetWsecPmk reqId transId
    wsecPmkPayloadLen.toUInt16 wsecPmkPayloadLen.toUInt16 ioctlBufPa
  Hal.dmb
  return wipeOk

/-- Stage Broadcom `"sae_password\0" ++ wsec_sae_pwd_t` (`13 + 2 + 128 = 143 B`) via `WLC_SET_VAR (263)`
    using a local `@* SecretBuffer` (wiped before returning). Used for WPA3-SAE APs. -/
def stageSaePasswordAndScrub (ioctlDescPa ioctlBufPa : UInt64) (pskBytes : @& ByteArray)
    (reqId transId : UInt32) : BaseIO Bool := do
  let plen := pskBytes.size
  if ioctlDescPa == 0 || ioctlBufPa == 0 then return false
  if plen < 1 || plen > wsecMaxPskLen then return false
  let iovarName := "sae_password".toUTF8.push 0 -- 13 bytes
  let totLen : Nat := iovarName.size + 2 + 128 -- 143 bytes
  Hal.memzero ioctlBufPa 256
  Hal.writeBytes ioctlBufPa iovarName 0 iovarName.size.toUInt32
  Hal.wr16LeMem (ioctlBufPa + iovarName.size.toUInt64) plen.toUInt16
  let mut sbuf := SecretBuffer.alloc plen.toUSize
  for i in [:plen] do
    sbuf := SecretBuffer.uset sbuf i.toUSize (byteAt pskBytes i)
  for i in [:plen] do
    let b := declassify% "sae pwd byte" (SecretBuffer.uget sbuf i.toUSize)
    Hal.wr8 (ioctlBufPa + iovarName.size.toUInt64 + 2 + i.toUInt64) b
  let wiped := SecretBuffer.wipe sbuf
  let wipeOk := SecretBuffer.size wiped == plen.toUSize
  writeIoctlDesc40Ram ioctlDescPa wlcSetVar reqId transId
    totLen.toUInt16 totLen.toUInt16 ioctlBufPa
  Hal.dmb
  return wipeOk

/-- Stage `WLC_SET_SSID (26)` (`wlc_ssid_t`, 36 B) at `ssidBufPa` and 40-byte
    `MSG_TYPE_IOCTLPTR_REQ (0x09)` descriptor at `ioctlDescPa`. -/
def buildSetSsidDesc (ioctlDescPa ssidBufPa : UInt64) (ssidBytes : @& ByteArray)
    (reqId transId : UInt32) : BaseIO Bool := do
  let slen := ssidBytes.size
  if ioctlDescPa == 0 || ssidBufPa == 0 then return false
  if slen == 0 || slen > 32 then return false

  Hal.memzero ssidBufPa wlcSsidPayloadLen.toUInt64
  Hal.wr32LeMem ssidBufPa slen.toUInt32
  for i in [:slen] do
    Hal.wr8 (ssidBufPa + 4 + i.toUInt64) (byteAt ssidBytes i)

  writeIoctlDesc40Ram ioctlDescPa wlcSetSsid reqId transId
    wlcSsidPayloadLen.toUInt16 wlcSsidPayloadLen.toUInt16 ssidBufPa
  Hal.dmb
  return true

/-! ## 6. Compile-Time `decide` Theorems on MsgBuf / IOCTL / EScan Helpers -/

theorem msgbuf_ioctl_desc_and_getvar_valid :
    let w0 := ioctlReqWord0 0x1234
    let w1 := ioctlReqWord1 wlcSetWsecPmk 0x0042 264
    let w2 := ioctlReqWord2 264
    let w3 := ioctlReqWord3 0x90207000
    (w0 &&& 0xFF) == 0x09 &&
    ((w0 >>> 32) &&& 0xFFFFFFFF) == 0x1234 &&
    (w1 &&& 0xFFFFFFFF) == 268 &&
    ((w1 >>> 32) &&& 0xFFFF) == 0x0042 &&
    ((w1 >>> 48) &&& 0xFFFF) == 264 &&
    w2 == 264 &&
    w3 == 0x90207000 &&
    getvarMeta varTagVer == some (wlcGetVar, 4, 256) &&
    getvarMeta varTagCurEtherAddr == some (wlcGetVar, 14, 64) &&
    getvarMeta varTagEscan == some (wlcSetVar, 78, 78) &&
    getvarMeta varTagSupWpa == some (wlcSetVar, 12, 12) &&
    getvarMeta varTagSetWsec == some (wlcSetWsec, 4, 4) &&
    getvarMeta varTagSetWpaAuth == some (wlcSetWpaAuth, 4, 4) &&
    (getvarMeta 99).isNone := by
  decide

theorem msgbuf_ioctl_resp_escan_and_rssi_valid :
    let rOk := decodeIoctlRespFields msgTypeIoctlCmplt 0 64 0x0042
    let rErr := decodeIoctlRespFields msgTypeIoctlCmplt 0xFFFE 0 0x0042
    let rBad := decodeIoctlRespFields 0x7F 0 0 0
    wlBssOffSsid == wlBssOffSsidLen + 1 &&
    wlBssOffIeOffset == 0x74 &&
    wlBssOffIeLength == 0x78 &&
    wlBssMinLen == 0x7C &&
    wsecPmkPayloadLen == 264 &&
    wlcSsidPayloadLen == 36 &&
    rssiSignedRank 0xDD > rssiSignedRank 0xC9 &&
    rssiSignedRank 0xC9 > rssiSignedRank 0xB8 &&
    rssiSignedRank 0xB8 > rssiSignedRank 0x80 &&
    rOk == some { msgType := msgTypeIoctlCmplt, status := 0, transId := 0x0042, respLen := 64, ok := true } &&
    (match rErr with | some r => !r.ok && r.status == 0xFFFE | none => false) &&
    rBad.isNone := by
  decide

end WifiWpa

end SiloEl2
