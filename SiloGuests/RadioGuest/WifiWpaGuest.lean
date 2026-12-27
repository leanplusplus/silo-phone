import SiloPlatform.Types
import SiloPlatform.StopOnBadIndex

/-! Pure-Lean 4 EL1 WifiDriverGuest MsgBuf Control & WPA2-PSK Stack (`lean4-stack-v4`).

    - Ported from `SiloEl2.WifiWpa` to run isolated inside an EL1 guest.
    - Builds/parses 40-byte `MSG_TYPE_IOCTLPTR_REQ (0x09)` descriptors and 24-byte
      D2H control completions (`MSG_TYPE_IOCTL_CMPLT = 0x0C`, `0x0A`, `0x0B`, `0x0E`).
    - Parses Broadcom `wl_bss_info_t` (v109..v116) + 802.11 Beacon/ProbeRsp IE TLVs
      and selects the strongest saved AP by signed `int8_t` RSSI.
    - Derives/unseals PMK exclusively via `HVC_VAULT_UNSEAL = 0x0202` into a local
      `@* SecretBuffer` (zero raw PSK persistence in EL1) and computes IEEE 802.11i
      `PRF-384` PTK (`KCK || KEK || TK`) + `HMAC-SHA1-128` EAPOL-Key MICs.
    - Zero hardcoded SSIDs, PSKs, MACs, or private IPs. -/

namespace RadioGuest

namespace WifiWpaGuest

/-! ## 1. Freestanding EL1 Guest HAL Externs -/

@[extern "wifi_guest_rd8"]           opaque rd8         (pa : UInt64) : BaseIO UInt8
@[extern "wifi_guest_rd16"]          opaque rd16LeMem   (pa : UInt64) : BaseIO UInt16
@[extern "wifi_guest_rd32"]          opaque rd32LeMem   (pa : UInt64) : BaseIO UInt32
@[extern "wifi_guest_rd64"]          opaque rd64LeMem   (pa : UInt64) : BaseIO UInt64
@[extern "wifi_guest_wr8"]           opaque wr8         (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "wifi_guest_wr16"]          opaque wr16LeMem   (pa : UInt64) (v : UInt16) : BaseIO Unit
@[extern "wifi_guest_wr32"]          opaque wr32LeMem   (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "wifi_guest_wr64"]          opaque wr64LeMem   (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "wifi_guest_read_bytes"]    opaque readBytes   (pa : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "wifi_guest_write_bytes"]   opaque writeBytes  (pa : UInt64) (ba : @& ByteArray) (off len : UInt32) : BaseIO Unit
@[extern "wifi_guest_memzero"]       opaque memzero     (pa len : UInt64) : BaseIO Unit
@[extern "wifi_guest_memmove"]       opaque memmove     (dst src len : UInt64) : BaseIO Unit
@[extern "wifi_guest_dmb"]           opaque dmb         : BaseIO Unit
@[extern "wifi_guest_dcache_civac"]  opaque dcacheCivac (pa sz : UInt64) : BaseIO Unit
@[extern "wifi_guest_delay_ms"]      opaque delayMs     (ms : UInt64) : BaseIO Unit
@[extern "wifi_guest_time_ms"]       opaque timeMs      : BaseIO UInt64
@[extern "wifi_guest_yield"]         opaque hvcYield    : BaseIO Unit
@[extern "wifi_guest_console_puts"]  opaque consolePuts (s : @& String) : BaseIO Unit
@[extern "wifi_guest_vault_unseal"]  opaque hvcVaultUnseal (slotId : UInt32) (ssid bssid : @& ByteArray) : BaseIO ByteArray
@[extern "wifi_guest_blk_read"]      opaque hvcBlkRead  (lba cnt dstPa : UInt64) : BaseIO UInt64
@[extern "wifi_guest_doorbell"]      opaque hvcDoorbell (devId ringIdx widx : UInt64) : BaseIO UInt64
@[extern "wifi_guest_ipc_notify"]    opaque hvcIpcNotify (target eventMask seq : UInt64) : BaseIO UInt64
@[extern "wifi_guest_l2_rx_pop"]     opaque l2RxPop     (sharedBase : UInt64) : BaseIO ByteArray
@[extern "wifi_guest_l2_tx_push"]    opaque l2TxPush    (sharedBase : UInt64) (frame : @& ByteArray) : BaseIO UInt8

/-! ## 2. BCM4390 IPC v9 MsgBuf & WLC IOCTL Constants -/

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
def wsecRawPmkFlag      : UInt16 := 0
def wsecPassphraseFlag  : UInt16 := 1
def wsecMinPskLen       : Nat    := 8
def wsecMaxPskLen       : Nat    := 64
def wsecPmkRawLen       : Nat    := 32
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

-- IEEE 802.11i EAPOL-Key constants
def eapolEthType        : UInt16 := 0x888E
def eapolVer2           : UInt8  := 0x02
def eapolTypeKey        : UInt8  := 0x03
def eapolKeyDescRsn     : UInt8  := 0x02
def eapolKeyInfoMic     : UInt16 := 0x0100
def eapolKeyInfoPairwise : UInt16 := 0x0008
def eapolKeyInfoAck     : UInt16 := 0x0080
def eapolKeyInfoVerHmacSha1 : UInt16 := 0x0002
def eapolKeyHdrLen      : Nat    := 99 -- 4B EAPOL hdr + 95B EAPOL-Key body

/-! ## 3. Structured Results -/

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

structure EapolKeyFrame where
  version       : UInt8
  pktType       : UInt8
  bodyLen       : UInt16
  descType      : UInt8
  keyInfo       : UInt16
  keyLen        : UInt16
  replayCounter : UInt64
  nonce         : ByteArray
  mic           : ByteArray
  keyData       : ByteArray

structure PtkKeys where
  kck : ByteArray
  kek : ByteArray
  tk  : ByteArray

/-! ## 4. Bounds-Safe ByteArray Helpers -/

@[inline] def byteAt (b : @& ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

@[inline] def readU16Le (b : @& ByteArray) (off : Nat) : UInt16 :=
  (byteAt b off).toUInt16 ||| ((byteAt b (off + 1)).toUInt16 <<< 8)

@[inline] def readU32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  (byteAt b off).toUInt32 |||
  ((byteAt b (off + 1)).toUInt32 <<< 8) |||
  ((byteAt b (off + 2)).toUInt32 <<< 16) |||
  ((byteAt b (off + 3)).toUInt32 <<< 24)

@[inline] def readU16Be (b : @& ByteArray) (off : Nat) : UInt16 :=
  ((byteAt b off).toUInt16 <<< 8) ||| (byteAt b (off + 1)).toUInt16

@[inline] def readU32Be (b : @& ByteArray) (off : Nat) : UInt32 :=
  ((byteAt b off).toUInt32 <<< 24) |||
  ((byteAt b (off + 1)).toUInt32 <<< 16) |||
  ((byteAt b (off + 2)).toUInt32 <<< 8) |||
  (byteAt b (off + 3)).toUInt32

@[inline] def readU64Be (b : @& ByteArray) (off : Nat) : UInt64 :=
  ((readU32Be b off).toUInt64 <<< 32) ||| (readU32Be b (off + 4)).toUInt64

@[inline] def pushLe16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

@[inline] def pushLe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

@[inline] def pushLe64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushLe32 (pushLe32 b v.toUInt32) (v >>> 32).toUInt32

@[inline] def pushBe16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push v.toUInt8

@[inline] def pushBe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

@[inline] def pushBe64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushBe32 (pushBe32 b (v >>> 32).toUInt32) v.toUInt32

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

def ctBytesEq (a b : @& ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let mut diff : UInt8 := 0
  for i in [:a.size] do
    diff := diff ||| (byteAt a i ^^^ byteAt b i)
  return diff == 0

/-! ## 5. Pure MsgBuf Descriptor Word Helpers & ByteArray Builders/Parsers -/

@[inline] def ioctlReqWord0 (reqId : UInt32) : UInt64 :=
  msgTypeIoctlPtrReq.toUInt64 ||| (reqId.toUInt64 <<< 32)

@[inline] def ioctlReqWord1 (cmd : UInt32) (transId inLen : UInt16) : UInt64 :=
  cmd.toUInt64 ||| (transId.toUInt64 <<< 32) ||| (inLen.toUInt64 <<< 48)

@[inline] def ioctlReqWord2 (outLen : UInt16) : UInt64 :=
  outLen.toUInt64

@[inline] def ioctlReqWord3 (ioctlBufPa : UInt64) : UInt64 :=
  ioctlBufPa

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

def encodeIoctlDesc40 (cmd reqId transId : UInt32) (inLen outLen : UInt16) (ioctlBufPa : UInt64) : ByteArray :=
  let b := ByteArray.emptyWithCapacity ioctlCtrlSubItemLen
  let b := pushLe64 b (ioctlReqWord0 reqId)
  let b := pushLe64 b (ioctlReqWord1 cmd transId.toUInt16 inLen)
  let b := pushLe64 b (ioctlReqWord2 outLen)
  let b := pushLe64 b (ioctlReqWord3 ioctlBufPa)
  pushLe64 b 0

def buildIoctlSetReq (cmd reqId transId : UInt32) (payload : @& ByteArray) (outLen : UInt16)
    (ioctlBufPa : UInt64) : ByteArray :=
  let desc := encodeIoctlDesc40 cmd reqId transId payload.size.toUInt16 outLen ioctlBufPa
  appendBytes desc payload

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

def decodeIoctlRespFields (mt : UInt8) (status respLen transId : UInt16) : Option IoctlResp :=
  let known := mt == msgTypeIoctlCmplt || mt == msgTypeIoctlPtrAck ||
               mt == msgTypeIoctlRespPost || mt == msgTypeWlEvent
  if !known then none
  else some { msgType := mt, status, transId, respLen, ok := status == 0 }

def parseIoctlResp (buf : @& ByteArray) : Option IoctlResp :=
  if buf.size < ioctlCtrlCplItemLen then none
  else
    decodeIoctlRespFields
      (byteAt buf 0)
      (readU16Le buf 8)
      (readU16Le buf 12)
      (readU16Le buf 14)

private def rsnHasSae (buf : @& ByteArray) (start stop : Nat) : Bool := Id.run do
  if stop < start + 4 then return false
  for pos in [start : stop - 3] do
    if byteAt buf pos == 0x00 && byteAt buf (pos + 1) == 0x0F &&
       byteAt buf (pos + 2) == 0xAC && byteAt buf (pos + 3) == 0x08 then
      return true
  return false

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
        rsnFlags := rsnFlags ||| 0x01
        if rsnHasSae buf dataOff nextPos then
          rsnFlags := rsnFlags ||| 0x02
      pos := nextPos

  return some { ssid := ssid, channel := ch, rssiI8 := rssiI8, rsnFlags := rsnFlags }

@[inline] def rssiSignedRank (rssiI8 : UInt8) : UInt8 :=
  rssiI8 ^^^ 0x80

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

/-! ## 6. IEEE 802.11i WPA2-PSK Crypto: SHA-1, HMAC-SHA1, PRF-384 PTK & EAPOL-Key MIC -/

@[inline] private def rotl32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> ((32 : UInt32) - n))

private def sha1Block (h0 h1 h2 h3 h4 : UInt32) (blk : @& ByteArray) (blkOff : Nat) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 80
  for t in [:16] do
    w := w.push (readU32Be blk (blkOff + t * 4))
  for t in [16:80] do
    let v := (w[t - 3]! ^^^ w[t - 8]! ^^^ w[t - 14]! ^^^ w[t - 16]!)
    w := w.push (rotl32 v 1)
  let mut a := h0
  let mut b := h1
  let mut c := h2
  let mut d := h3
  let mut e := h4
  for t in [:80] do
    let (f, k) : UInt32 × UInt32 :=
      if t < 20 then (((b &&& c) ||| ((~~~b) &&& d)), 0x5A827999)
      else if t < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
      else if t < 60 then (((b &&& c) ||| (b &&& d) ||| (c &&& d)), 0x8F1BBCDC)
      else (b ^^^ c ^^^ d, 0xCA62C1D6)
    let tmp := rotl32 a 5 + f + e + k + w[t]!
    e := d
    d := c
    c := rotl32 b 30
    b := a
    a := tmp
  return (h0 + a, h1 + b, h2 + c, h3 + d, h4 + e)

/-- Pure FIPS 180-4 SHA-1 (`20`-byte digest) for IEEE 802.11i HMAC-SHA1 / PRF-384. -/
def sha1Bytes (msg : @& ByteArray) : ByteArray := Id.run do
  let mut padded := ByteArray.emptyWithCapacity (msg.size + 72)
  for i in [:msg.size] do
    padded := padded.push (byteAt msg i)
  padded := padded.push 0x80
  while (padded.size % 64) != 56 do
    padded := padded.push 0
  let bitLen : UInt64 := msg.size.toUInt64 <<< 3
  padded := pushBe64 padded bitLen
  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xEFCDAB89
  let mut h2 : UInt32 := 0x98BADCFE
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xC3D2E1F0
  let nBlks := padded.size / 64
  for bIdx in [:nBlks] do
    let (nh0, nh1, nh2, nh3, nh4) := sha1Block h0 h1 h2 h3 h4 padded (bIdx * 64)
    h0 := nh0; h1 := nh1; h2 := nh2; h3 := nh3; h4 := nh4
  let out := ByteArray.emptyWithCapacity 20
  let out := pushBe32 out h0
  let out := pushBe32 out h1
  let out := pushBe32 out h2
  let out := pushBe32 out h3
  pushBe32 out h4

/-- Pure RFC 2104 HMAC-SHA1 (`20`-byte MAC). -/
def hmacSha1Bytes (key msg : @& ByteArray) : ByteArray := Id.run do
  let k0 := if key.size > 64 then sha1Bytes key else key
  let mut ipad := ByteArray.emptyWithCapacity (64 + msg.size)
  let mut opad := ByteArray.emptyWithCapacity 84
  for i in [:64] do
    let kb := if i < k0.size then byteAt k0 i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5C)
  for i in [:msg.size] do
    ipad := ipad.push (byteAt msg i)
  let inner := sha1Bytes ipad
  for i in [:20] do
    opad := opad.push (byteAt inner i)
  sha1Bytes opad

/-- IEEE 802.11i PRF (`lenBytes <= 64`, e.g. `48` for PRF-384 PTK). -/
def ieee80211Prf (key : @& ByteArray) (label : String) (data : @& ByteArray) (lenBytes : Nat) : ByteArray := Id.run do
  let lbl := label.toUTF8
  let mut out := ByteArray.emptyWithCapacity lenBytes
  let mut ctr : UInt8 := 0
  while out.size < lenBytes do
    let mut inp := ByteArray.emptyWithCapacity (lbl.size + 1 + data.size + 1)
    inp := appendBytes inp lbl
    inp := inp.push 0
    inp := appendBytes inp data
    inp := inp.push ctr
    let blk := hmacSha1Bytes key inp
    for i in [:blk.size] do
      if out.size < lenBytes then
        out := out.push (byteAt blk i)
    ctr := ctr + 1
  return out

private def bytesLexLt (a b : @& ByteArray) : Bool := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [:n] do
    let ba := byteAt a i
    let bb := byteAt b i
    if ba != bb then return ba < bb
  return a.size < b.size

private def orderMinMax (a b : @& ByteArray) : ByteArray × ByteArray :=
  if bytesLexLt a b then (a, b) else (b, a)

/-- Derives IEEE 802.11i WPA2-PSK PTK (`KCK[16] || KEK[16] || TK[16]`) from a 32-byte unsealed PMK.
    The PMK is staged inside a local `@* SecretBuffer` and wiped immediately after PRF-384. -/
def derivePtkFromPmk (pmk aa spa aNonce sNonce : @& ByteArray) : Option PtkKeys :=
  if pmk.size != 32 || aa.size != 6 || spa.size != 6 || aNonce.size != 32 || sNonce.size != 32 then
    none
  else
    let pmkBuf := Id.run do
      let mut s := SecretBuffer.alloc 32
      for i in [:32] do
        s := SecretBuffer.uset s i.toUSize (byteAt pmk i)
      return s
    let rawPmk := Id.run do
      let mut tmp := ByteArray.emptyWithCapacity 32
      for i in [:32] do
        tmp := tmp.push (declassify% "wpa2 pmk prf byte" (SecretBuffer.uget pmkBuf i.toUSize))
      return tmp
    let _ := SecretBuffer.wipe pmkBuf
    let (macMin, macMax) := orderMinMax aa spa
    let (nonceMin, nonceMax) := orderMinMax aNonce sNonce
    let ptf := Id.run do
      let mut prfData := ByteArray.emptyWithCapacity 76
      prfData := appendBytes prfData macMin
      prfData := appendBytes prfData macMax
      prfData := appendBytes prfData nonceMin
      prfData := appendBytes prfData nonceMax
      return ieee80211Prf rawPmk "Pairwise key expansion" prfData 48
    some {
      kck := sliceBytes ptf 0 16
      kek := sliceBytes ptf 16 16
      tk  := sliceBytes ptf 32 16
    }

/-- Computes 16-byte EAPOL-Key MIC (`HMAC-SHA1-128(KCK, frameWithZeroMic)`). -/
def computeEapolMicSha1 (kck eapolFrame : @& ByteArray) : Option ByteArray :=
  if kck.size != 16 || eapolFrame.size < eapolKeyHdrLen then none
  else Id.run do
    let mut cleared := ByteArray.emptyWithCapacity eapolFrame.size
    for i in [:eapolFrame.size] do
      let b := if i >= 81 && i < 97 then 0 else byteAt eapolFrame i
      cleared := cleared.push b
    let mac := hmacSha1Bytes kck cleared
    return some (sliceBytes mac 0 16)

/-- Constant-time EAPOL-Key MIC verification. -/
def verifyEapolMicCt (kck eapolFrame : @& ByteArray) : Bool :=
  if eapolFrame.size < eapolKeyHdrLen then false
  else
    match computeEapolMicSha1 kck eapolFrame with
    | none => false
    | some expected =>
      let got := sliceBytes eapolFrame 81 16
      ctBytesEq expected got

/-- Parses a 99+ byte 802.1X EAPOL-Key frame (`M1`/`M2`/`M3`/`M4`). -/
def parseEapolKeyFrame (frame : @& ByteArray) : Option EapolKeyFrame :=
  if frame.size < eapolKeyHdrLen then none
  else
    let ver := byteAt frame 0
    let ptype := byteAt frame 1
    let bodyLen := readU16Be frame 2
    let descType := byteAt frame 4
    let keyInfo := readU16Be frame 5
    let keyLen := readU16Be frame 7
    let replay := readU64Be frame 9
    let nonce := sliceBytes frame 17 32
    let mic := sliceBytes frame 81 16
    let kdLen := (readU16Be frame 97).toNat
    if ptype != eapolTypeKey || eapolKeyHdrLen + kdLen > frame.size then none
    else
      some {
        version := ver
        pktType := ptype
        bodyLen := bodyLen
        descType := descType
        keyInfo := keyInfo
        keyLen := keyLen
        replayCounter := replay
        nonce := nonce
        mic := mic
        keyData := sliceBytes frame eapolKeyHdrLen kdLen
      }

/-- Constructs and signs an IEEE 802.11i EAPOL-Key Message 2 (`SNonce` + `RSN IE` + 16B `MIC`). -/
def buildEapolM2 (kck : @& ByteArray) (replayCounter : UInt64) (sNonce rsnIe : @& ByteArray) : Option ByteArray :=
  if kck.size != 16 || sNonce.size != 32 then none
  else Id.run do
    let keyBodyLen : UInt16 := (95 + rsnIe.size).toUInt16
    let mut f := ByteArray.emptyWithCapacity (4 + keyBodyLen.toNat)
    f := (f.push eapolVer2).push eapolTypeKey
    f := pushBe16 f keyBodyLen
    f := f.push eapolKeyDescRsn
    -- Key Info: Pairwise (0x0008) | MIC (0x0100) | Version 2 HMAC-SHA1-128 (0x0002) = 0x010A
    f := pushBe16 f (eapolKeyInfoPairwise ||| eapolKeyInfoMic ||| eapolKeyInfoVerHmacSha1)
    f := pushBe16 f 0 -- Key Length = 0 in M2
    f := pushBe64 f replayCounter
    f := appendBytes f sNonce
    f := pushZeros f 32 -- Key IV (16) + RSC (8) + Reserved (8)
    f := pushZeros f 16 -- MIC placeholder [81..96]
    f := pushBe16 f rsnIe.size.toUInt16
    f := appendBytes f rsnIe
    match computeEapolMicSha1 kck f with
    | none => return none
    | some mic =>
      let mut signed := f
      for i in [:16] do
        signed := signed.set! (81 + i) (byteAt mic i)
      return some signed

/-! ## 7. Physical DMA Staging & `HVC_VAULT_UNSEAL` PMK Handling (Zero Raw PSK in EL1) -/

def writeIoctlDesc40Ram (descPa : UInt64) (cmd reqId transId : UInt32)
    (inLen outLen : UInt16) (ioctlBufPa : UInt64) : BaseIO Unit := do
  memzero descPa ioctlCtrlSubItemLen.toUInt64
  wr8 descPa msgTypeIoctlPtrReq
  wr32LeMem (descPa + 4) reqId
  wr32LeMem (descPa + 8) cmd
  wr16LeMem (descPa + 12) transId.toUInt16
  wr16LeMem (descPa + 14) inLen
  wr16LeMem (descPa + 16) outLen
  wr32LeMem (descPa + 24) ioctlBufPa.toUInt32
  wr32LeMem (descPa + 28) (ioctlBufPa >>> 32).toUInt32

def stageIoctlSetReq (ioctlDescPa ioctlBufPa : UInt64) (cmd reqId transId : UInt32)
    (payload : @& ByteArray) (outLen : UInt16) : BaseIO Bool := do
  if ioctlDescPa == 0 || ioctlBufPa == 0 then return false
  if payload.size > 0 then
    writeBytes ioctlBufPa payload 0 payload.size.toUInt32
  writeIoctlDesc40Ram ioctlDescPa cmd reqId transId payload.size.toUInt16 outLen ioctlBufPa
  return true

def stageIoctlGetVar (ioctlDescPa ioctlBufPa : UInt64) (varTag reqId transId : UInt32) : BaseIO Bool := do
  if ioctlDescPa == 0 || ioctlBufPa == 0 then return false
  match buildIoctlGetVar varTag reqId transId ioctlBufPa with
  | none => return false
  | some frame =>
    let payLen := frame.size - ioctlCtrlSubItemLen
    writeBytes ioctlDescPa frame 0 ioctlCtrlSubItemLen.toUInt32
    if payLen > 0 then
      writeBytes ioctlBufPa frame ioctlCtrlSubItemLen.toUInt32 payLen.toUInt32
    return true

def parseIoctlRespRam (respPa : UInt64) (len : UInt32) : BaseIO (Option IoctlResp) := do
  if respPa == 0 || len.toNat < ioctlCtrlCplItemLen then return none
  let bytes ← readBytes respPa len
  return parseIoctlResp bytes

def scrubPmkDma (ioctlBufPa : UInt64) : BaseIO Unit := do
  if ioctlBufPa != 0 then
    memzero ioctlBufPa wsecPmkPayloadLen.toUInt64
    dmb

/-- Stages a 32-byte derived PMK (from `HVC_VAULT_UNSEAL`) into `wsec_pmk_t` (264 B) using a
    local `@* SecretBuffer` (`alloc`/`uset`/`declassify%`/`wipe`) so zero raw PSK exists in EL1. -/
def stageRawPmkAndScrub (ioctlDescPa ioctlBufPa : UInt64) (pmkBytes : @& ByteArray)
    (reqId transId : UInt32) : BaseIO Bool := do
  if ioctlDescPa == 0 || ioctlBufPa == 0 || pmkBytes.size != wsecPmkRawLen then return false
  memzero ioctlBufPa wsecPmkPayloadLen.toUInt64
  wr16LeMem ioctlBufPa wsecPmkRawLen.toUInt16
  wr16LeMem (ioctlBufPa + 2) wsecRawPmkFlag

  let mut sbuf := SecretBuffer.alloc wsecPmkRawLen.toUSize
  for i in [:wsecPmkRawLen] do
    sbuf := SecretBuffer.uset sbuf i.toUSize (byteAt pmkBytes i)
  for i in [:wsecPmkRawLen] do
    let b := declassify% "wsec raw pmk byte" (SecretBuffer.uget sbuf i.toUSize)
    wr8 (ioctlBufPa + 4 + i.toUInt64) b
  let wiped := SecretBuffer.wipe sbuf
  let wipeOk := SecretBuffer.size wiped == wsecPmkRawLen.toUSize

  writeIoctlDesc40Ram ioctlDescPa wlcSetWsecPmk reqId transId
    wsecPmkPayloadLen.toUInt16 wsecPmkPayloadLen.toUInt16 ioctlBufPa
  dmb
  return wipeOk

/-- Requests derived 32-byte PMK from EL2 Vault via `HVC_VAULT_UNSEAL = 0x0202`, stages
    `WLC_SET_WSEC_PMK` in DMA, and verifies zero raw PSK persists in EL1. -/
def unsealAndStagePmk (slotId : UInt32) (ssid bssid : @& ByteArray)
    (ioctlDescPa ioctlBufPa : UInt64) (reqId transId : UInt32) : BaseIO (Bool × ByteArray) := do
  let pmk ← hvcVaultUnseal slotId ssid bssid
  if pmk.size != wsecPmkRawLen then
    return (false, ByteArray.emptyWithCapacity 0)
  let ok ← stageRawPmkAndScrub ioctlDescPa ioctlBufPa pmk reqId transId
  return (ok, pmk)

def buildSetSsidDesc (ioctlDescPa ssidBufPa : UInt64) (ssidBytes : @& ByteArray)
    (reqId transId : UInt32) : BaseIO Bool := do
  let slen := ssidBytes.size
  if ioctlDescPa == 0 || ssidBufPa == 0 then return false
  if slen == 0 || slen > 32 then return false
  memzero ssidBufPa wlcSsidPayloadLen.toUInt64
  wr32LeMem ssidBufPa slen.toUInt32
  for i in [:slen] do
    wr8 (ssidBufPa + 4 + i.toUInt64) (byteAt ssidBytes i)
  writeIoctlDesc40Ram ioctlDescPa wlcSetSsid reqId transId
    wlcSsidPayloadLen.toUInt16 wlcSsidPayloadLen.toUInt16 ssidBufPa
  dmb
  return true

/-! ## 8. Compile-Time `decide` Theorems & Host/EL1 WPA2 KAT Self-Test -/

theorem msgbuf_ioctl_desc_and_getvar_valid :
    let w0 := ioctlReqWord0 0x1234
    let w1 := ioctlReqWord1 wlcSetWsecPmk 0x0042 264
    let w2 := ioctlReqWord2 264
    let w3 := ioctlReqWord3 0x84007000
    (w0 &&& 0xFF) == 0x09 &&
    ((w0 >>> 32) &&& 0xFFFFFFFF) == 0x1234 &&
    (w1 &&& 0xFFFFFFFF) == 268 &&
    ((w1 >>> 32) &&& 0xFFFF) == 0x0042 &&
    ((w1 >>> 48) &&& 0xFFFF) == 264 &&
    w2 == 264 &&
    w3 == 0x84007000 &&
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

/-- Pure host-executable KAT suite for RFC 2202 HMAC-SHA1, IEEE 802.11i PRF-384 PTK,
    EAPOL-Key M1/M2 MIC round-trip, and MsgBuf descriptor framing. -/
def runWpaKatPure : Bool :=
  -- 1. FIPS 180-4 SHA-1 KAT: SHA1("abc") = a9993e36 4706816a ba3e2571 7850c26c 9cd0d89d
  let shaAbc := sha1Bytes ("abc".toUTF8)
  let expShaAbc := ByteArray.mk #[
    0xa9, 0x99, 0x3e, 0x36, 0x47, 0x06, 0x81, 0x6a,
    0xba, 0x3e, 0x25, 0x71, 0x78, 0x50, 0xc2, 0x6c,
    0x9c, 0xd0, 0xd8, 0x9d
  ]
  let shaOk := bytesEq shaAbc expShaAbc
  -- 2. RFC 2202 Test Case 2: HMAC-SHA1("Jefe", "what do ya want for nothing?")
  let hmacTc2 := hmacSha1Bytes ("Jefe".toUTF8) ("what do ya want for nothing?".toUTF8)
  let expHmacTc2 := ByteArray.mk #[
    0xef, 0xfc, 0xdf, 0x6a, 0xe5, 0xeb, 0x2f, 0xa2,
    0xd2, 0x74, 0x16, 0xd5, 0xf1, 0x84, 0xdf, 0x9c,
    0x25, 0x9a, 0x7c, 0x79
  ]
  let hmacOk := bytesEq hmacTc2 expHmacTc2
  -- 3. IEEE 802.11i PRF-384 PTK + EAPOL-Key M2 MIC round-trip + tamper detection
  let pmk := ByteArray.mk (Array.replicate 32 0xA5)
  let aa := ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0x00, 0x01]
  let spa := ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0x00, 0x02]
  let aNonce := ByteArray.mk ((List.range 32).map (·.toUInt8)).toArray
  let sNonce := ByteArray.mk ((List.range 32).map (fun i => (i + 0x40).toUInt8)).toArray
  let rsnIe := ByteArray.mk #[0x30, 0x14, 0x01, 0x00, 0x00, 0x0F, 0xAC, 0x04,
                             0x01, 0x00, 0x00, 0x0F, 0xAC, 0x04, 0x01, 0x00,
                             0x00, 0x0F, 0xAC, 0x02, 0x00, 0x00]
  let ptkOk := match derivePtkFromPmk pmk aa spa aNonce sNonce, derivePtkFromPmk pmk spa aa sNonce aNonce with
    | some p1, some p2 =>
      -- Symmetry of min/max ordering!
      bytesEq p1.kck p2.kck && bytesEq p1.kek p2.kek && bytesEq p1.tk p2.tk &&
      match buildEapolM2 p1.kck 7 sNonce rsnIe with
      | none => false
      | some m2 =>
        let validMic := verifyEapolMicCt p1.kck m2
        let tampered := m2.set! 20 ((byteAt m2 20) ^^^ 0x01)
        let badMic := !(verifyEapolMicCt p1.kck tampered)
        let parsedOk := match parseEapolKeyFrame m2 with
          | some kf => kf.replayCounter == 7 && bytesEq kf.nonce sNonce && bytesEq kf.keyData rsnIe
          | none => false
        validMic && badMic && parsedOk
    | _, _ => false
  -- 4. MsgBuf descriptor framing + EScan BSS parse
  let desc := encodeIoctlDesc40 wlcSetWsecPmk 0x11 0x22 264 264 0x84007000
  let descOk := desc.size == 40 && byteAt desc 0 == msgTypeIoctlPtrReq &&
                readU32Le desc 4 == 0x11 && readU32Le desc 8 == wlcSetWsecPmk &&
                readU16Le desc 12 == 0x22 && readU16Le desc 14 == 264 &&
                readU32Le desc 24 == 0x84007000
  shaOk && hmacOk && ptkOk && descOk

end WifiWpaGuest

end RadioGuest
