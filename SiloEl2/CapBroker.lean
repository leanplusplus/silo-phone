import SiloPlatform.Types
import SiloPlatform.CapRing
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Stage2
import SiloEl2.Oled
import SiloEl2.Vault
import SiloEl2.Drbg
import SiloEl2.VaultStore
import SiloEl2.SecElem
import SiloEl2.KeyBackend
import SiloEl2.Tls13
import SiloEl2.WifiKexec
import SiloEl2.WifiBoot
import SiloEl2.ModemPcie
import SiloEl2.Beeper
import SiloEl2.Bluetooth
import SiloEl2.Aoc
import SiloEl2.Audio
import SiloEl2.AudioRing
import SiloEl2.CameraHw
import SiloEl2.Camera
import SiloEl2.CameraCsis
import SiloEl2.CameraRing
import SiloEl2.SipPhone
import SiloEl2.CapJson
import SiloEl2.ServiceHvcs
import SiloEl2.Btc.Tx
import SiloEl2.Btc.Signer

/-! # SiloEl2.CapBroker — Stage-2 Capability Broker, `SILO_MANIFEST` TLV & 8-Family Router

Implements the freestanding EL2 side of `framework/native/unikernel/ln_cap_abi.h`:
  - `SILO_MANIFEST` TLV parser (`magic = "SLMN0001"`, `version = 1`, `capMask64`, `appId`, `uses`)
    covered by `SILOEL1F` FNV-1a64 integrity hash and intersected with EL2 per-`appId` policy.
  - `HVC_CAP_CALL = 0x0200` over Stage-2 SPSC JSON control rings (`cap_req_ring` at `0x00070000`,
    `cap_resp_ring` at `0x000A0000`, `8 x 16 KiB` slots, `dmb ish` + D-cache clean/invalidate).
  - Routes all 8 capability families with strict manifest gating + per-`appId` isolation:
      1. `key.{create,public,agree,sign,delete,info}` -> `KeyBackend`
      2. `keychain.{get,set,add,delete,clear,protect,attributes}` -> `VaultStore`
      3. `http.{get,request}` -> hardened `Tls13` + origin/SPKI pin + EL2 `CF-Access` injection
      4. `random.bytes` -> unified `Drbg` (`SecElem` TRNG / `Vault` / `cntpct`)
      5. `clock.now` / `clock.timezone` / `timezone` -> `cntpct` monotonic + RFC 7231 HTTP `Date:` anchor
      6. `ble.{state,scan,connect,subscribe,write,read,close}` -> `Bluetooth`
      7. `audio.{open,setRoute,setGain,close}` -> `AudioRing` + `Aoc` / `Audio` (`AudioHwHooks`)
      8. `camera.{list,open,acquireFrame,releaseFrame,captureStill,close}` -> `CameraRing` + `Camera` / `Oled` (`CameraHwHooks`)
-/

namespace SiloEl2

namespace CapBroker

open CapJson

/-! ## 1. `ln_cap_abi.h` Stage-2 Ring & `SILO_MANIFEST` Constants -/

def hvcCapCall : UInt64 := 0x0200
def hvcFbFlip  : UInt64 := 0x0201

def capReqRingOff  : UInt64 := SiloPlatform.CapRing.capReqRingOff
def capRespRingOff : UInt64 := SiloPlatform.CapRing.capRespRingOff
def capHttpBulkShmBase  : UInt64 := 0x00180000
def capHttpBulkShmSize  : UInt64 := 0x00080000 -- 512 KiB total (0x00180000..0x00200000)
def capHttpBulkReqOff   : UInt64 := 0x00180000
def capHttpBulkReqMax   : Nat    := 0x00010000 -- 64 KiB EL1 -> EL2 bulk request body
def capHttpRxScratchOff : UInt64 := 0x00190000
def capHttpRxScratchCap : Nat    := 0x00040000 -- 256 KiB EL2 HTTPS RX scratch
def capHttpBulkRespOff  : UInt64 := 0x001D0000
def capHttpBulkRespMax  : Nat    := 0x00030000 -- 192 KiB EL2 -> EL1 bulk response body
def jsonRingSlots  : UInt32 := SiloPlatform.CapRing.ringSlots
def jsonSlotBytes  : UInt32 := SiloPlatform.CapRing.slotBytes
def jsonSlotMax    : UInt32 := SiloPlatform.CapRing.slotMaxPayload
def jsonRingMagic  : UInt32 := SiloPlatform.CapRing.ringMagic
def jsonHdrBytes   : UInt64 := SiloPlatform.CapRing.hdrBytes
def jsonRingTotalBytes : UInt64 := SiloPlatform.CapRing.ringTotalBytes

def winnowTagMagic    : UInt64 := 0x3130574F4E4E4957 -- "WINNOW01" LE
def mailvaultTagMagic : UInt64 := 0x3130544C5541564D -- "MVAULT01" LE
def phoneTagMagic     : UInt64 := 0x3130454E4F485053 -- "SPHONE01" LE
def beeperTagMagic    : UInt64 := 0x3130524550454542 -- "BEEPER01" LE
def vaultTagMagic     : UInt64 := 0x3130544C55415653 -- "SVAULT01" LE
def settingsTagMagic  : UInt64 := 0x3130305454455353 -- "SSETT001" LE
def winnowEl1SpOff    : UInt64 := 0x01800000
def mvEl1SpOff        : UInt64 := 0x01800000
def silophoneEl1SpOff : UInt64 := 0x00300000
def winnowEl1Max      : UInt64 := 0x00C00000
def mvEl1Max          : UInt64 := 0x00C00000

def el2PolicyAppId    : String := "__el2_policy__"
def mailvaultAppId    : String := "nu.wuli.mailvault"

def defaultMempoolHost : String := "mempool.space"

/-- Default leaf SPKI SHA-256 pin for `mempool.space:443`. -/
def defaultMempoolSpkiPin : ByteArray := ByteArray.mk #[
  0xc1, 0x5e, 0xe6, 0x89, 0xc3, 0x8c, 0xfc, 0xf2,
  0x6d, 0x23, 0x13, 0xe9, 0x69, 0x90, 0x53, 0x75,
  0x01, 0x74, 0x26, 0x77, 0xc8, 0x1d, 0x74, 0x86,
  0xce, 0xbb, 0xec, 0xbb, 0xb7, 0xf3, 0x0d, 0xd4
]

def manifestVersion : UInt32 := 1
def tlvTypeAppId    : UInt16 := 0x0001
def tlvTypeUses     : UInt16 := 0x0002

private def manifestMagicBytes : ByteArray := "SLMN0001".toUTF8

/-! ## 2. Canonical `capBit?` & `SILO_MANIFEST` TLV Codec (`LeanNativeShell.Silo`) -/

private def pushBytes (dst : ByteArray) (src : @& ByteArray) : ByteArray := Id.run do
  let mut out := dst
  for i in [:src.size] do
    out := out.push (src.get! i)
  return out

private def bytesSlice (b : @& ByteArray) (s e : Nat) : ByteArray := Id.run do
  let stop := if e < b.size then e else b.size
  if s >= stop then return ByteArray.emptyWithCapacity 0
  let mut out := ByteArray.emptyWithCapacity (stop - s)
  for i in [s:stop] do
    out := out.push (b.get! i)
  return out

private def strSlice (b : @& ByteArray) (s e : Nat) : String :=
  String.fromUTF8? (bytesSlice b s e) |>.getD ""

private def hasPrefixStr (s pfx : String) : Bool :=
  let sb := s.toUTF8
  let pb := pfx.toUTF8
  if sb.size < pb.size then false
  else Id.run do
    for i in [:pb.size] do
      if sb.get! i != pb.get! i then return false
    return true

private def hasSuffixStr (s sfx : String) : Bool :=
  let sb := s.toUTF8
  let pb := sfx.toUTF8
  if sb.size < pb.size then false
  else Id.run do
    let base := sb.size - pb.size
    for i in [:pb.size] do
      if sb.get! (base + i) != pb.get! i then return false
    return true

private def findByteFrom (b : @& ByteArray) (needle : UInt8) (start : Nat := 0) : Option Nat := Id.run do
  for i in [start:b.size] do
    if b.get! i == needle then return some i
  return none

private def trimAsciiStr (s : String) : String := Id.run do
  let b := s.toUTF8
  let isSp (c : UInt8) := c == 0x20 || c == 0x09 || c == 0x0D || c == 0x0A
  let mut lo := 0
  while lo < b.size && isSp (b.get! lo) do
    lo := lo + 1
  let mut hi := b.size
  while hi > lo && isSp (b.get! (hi - 1)) do
    hi := hi - 1
  return strSlice b lo hi

private def parseNatBytes? (b : @& ByteArray) : Option Nat := Id.run do
  if b.size == 0 then return none
  let mut acc : Nat := 0
  for i in [:b.size] do
    let c := b.get! i
    if c < 0x30 || c > 0x39 then return none
    acc := acc * 10 + (c - 0x30).toNat
  return some acc

def capFamily (capName : String) : String :=
  let b := capName.toUTF8
  match findByteFrom b 0x2E 0 with
  | some idx => strSlice b 0 idx
  | none => capName

def capBit? : String → Option Nat
  | "auth"                => some 0
  | "auth.end"            => some 0
  | "webauth"             => some 1
  | "keychain"            => some 2
  | "key"                 => some 3
  | "http.get"            => some 4
  | "http.request"        => some 5
  | "http.start"          => some 5
  | "http.poll"           => some 5
  | "http.cancel"         => some 5
  | "ble"                 => some 6
  | "random"              => some 7
  | "clock"               => some 8
  | "timezone"            => some 9
  | "audio"               => some 10
  | "camera"              => some 11
  | "fb.flip"             => some 12
  | "device"              => some 13
  | "conditions"          => some 14
  | "appearance"          => some 15
  | "build"               => some 16
  | "clipboard"           => some 17
  | "document"            => some 18
  | "mac"                 => some 19
  | "pick"                => some 20
  | "calendar"            => some 21
  | "documents"           => some 22
  | "paths"               => some 23
  | "exclude-from-backup" => some 24
  | "app"                 => some 25
  | "open"                => some 26
  | "bgtask"              => some 27
  | "cloudkit"            => some 28
  | "push"                => some 29
  | "enclave"             => some 30
  | "bitcoin"             => some 48
  | _                     => none

def bitOfCapability? (capName : String) : Option Nat :=
  capBit? capName <|> capBit? (capFamily capName)

def coversUse (use cap : String) : Bool :=
  use == cap ||
  (hasSuffixStr use ".*" && capFamily use == capFamily cap) ||
  (use == "auth" && cap == "auth.end")

def capMaskFromUses (uses : List String) : UInt64 := Id.run do
  let mut mask : UInt64 := 0
  for u in uses do
    let ub := u.toUTF8
    let base := if hasSuffixStr u ".*" then strSlice ub 0 (ub.size - 2) else u
    if let some b := bitOfCapability? base then
      if b < 64 then
        mask := mask ||| ((1 : UInt64) <<< b.toUInt64)
    if base == "http" then
      mask := mask ||| ((1 : UInt64) <<< 4) ||| ((1 : UInt64) <<< 5)
  return mask

structure DecodedManifest where
  version    : UInt32
  totalLen   : UInt32
  capMask64  : UInt64
  usesFlags  : UInt32
  appId      : String
  uses       : List String
  deriving Inhabited

private def pushU16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8

private def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8).push
    ((v >>> 16) &&& 0xFF).toUInt8).push ((v >>> 24) &&& 0xFF).toUInt8

private def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for i in [0:8] do
    out := out.push ((v >>> (i * 8).toUInt64) &&& 0xFF).toUInt8
  return out

private def pushTlv (b : ByteArray) (ty : UInt16) (payload : @& ByteArray) : ByteArray :=
  let hdr := pushU16Le (pushU16Le b ty) payload.size.toUInt16
  pushBytes hdr payload

def encodeManifest (appId : String) (uses : List String) (overrideMask? : Option UInt64 := none) : ByteArray := Id.run do
  let appIdBytes := appId.toUTF8
  let mut tlvPayload := pushTlv (ByteArray.emptyWithCapacity 64) tlvTypeAppId appIdBytes
  let mut tlvCount : Nat := 1
  for u in uses do
    tlvPayload := pushTlv tlvPayload tlvTypeUses u.toUTF8
    tlvCount := tlvCount + 1
  let totalLen : UInt32 := (32 + tlvPayload.size).toUInt32
  let mask := overrideMask?.getD (capMaskFromUses uses)
  let flags := mask.toUInt32
  let mut hdr := ByteArray.emptyWithCapacity totalLen.toNat
  hdr := pushBytes hdr manifestMagicBytes
  hdr := pushU32Le hdr manifestVersion
  hdr := pushU32Le hdr totalLen
  hdr := pushU64Le hdr mask
  hdr := pushU32Le hdr flags
  hdr := pushU16Le hdr appIdBytes.size.toUInt16
  hdr := pushU16Le hdr tlvCount.toUInt16
  return pushBytes hdr tlvPayload

def decodeManifest (b : @& ByteArray) : Option DecodedManifest := do
  if b.size < 32 then none
  if bytesSlice b 0 8 != manifestMagicBytes then none
  let version := SiloPlatform.read32Le b 8
  if version != manifestVersion then none
  let totalLen := SiloPlatform.read32Le b 12
  if totalLen.toNat != b.size then none
  let mask := SiloPlatform.read64Le b 16
  let flags := SiloPlatform.read32Le b 24
  let appIdLen := (SiloPlatform.read16Le b 28).toNat
  let tlvCount := (SiloPlatform.read16Le b 30).toNat
  let mut pos : Nat := 32
  let mut appId? : Option String := none
  let mut usesRev : List String := []
  for _ in [:tlvCount] do
    if pos + 4 > b.size then none
    let ty := SiloPlatform.read16Le b pos
    let len := (SiloPlatform.read16Le b (pos + 2)).toNat
    pos := pos + 4
    if pos + len > b.size then none
    let slice := bytesSlice b pos (pos + len)
    pos := pos + len
    let str ← String.fromUTF8? slice
    if ty == tlvTypeAppId then
      if slice.size != appIdLen || appId?.isSome || str.isEmpty || hasPrefixStr str "__el2_" then
        none
      appId? := some str
    else if ty == tlvTypeUses then
      usesRev := str :: usesRev
  if pos != b.size then none
  let appId ← appId?
  -- Never allow header capMask64 to claim bits not backed by declared `uses` TLVs
  let uses := usesRev.reverse
  let recomputed := capMaskFromUses uses
  let verifiedMask := mask &&& recomputed
  some {
    version := version
    totalLen := totalLen
    capMask64 := verifiedMask
    usesFlags := flags
    appId := appId
    uses := uses
  }

/-! ## 3. EL2 Per-`appId` Security Policy & `VaultStore` Isolation -/

structure HttpOriginPolicy where
  scheme         : String
  host           : String
  port           : UInt16
  spkiPinSha256  : ByteArray := ByteArray.emptyWithCapacity 0
  injectCfAccess : Bool := false
  overrideIp     : UInt32 := 0
  deriving Inhabited

structure AppPolicy where
  appId            : String
  allowedCapMask64 : UInt64
  httpOrigins      : List HttpOriginPolicy := []
  deriving Inhabited

private def allBrokerMask64 : UInt64 :=
  ((1 : UInt64) <<< 2) |||  -- keychain
  ((1 : UInt64) <<< 3) |||  -- key
  ((1 : UInt64) <<< 4) |||  -- http.get
  ((1 : UInt64) <<< 5) |||  -- http.request
  ((1 : UInt64) <<< 6) |||  -- ble
  ((1 : UInt64) <<< 7) |||  -- random
  ((1 : UInt64) <<< 8) |||  -- clock
  ((1 : UInt64) <<< 9) |||  -- timezone
  ((1 : UInt64) <<< 10) ||| -- audio
  ((1 : UInt64) <<< 11) ||| -- camera
  ((1 : UInt64) <<< 12) ||| -- fb.flip
  ((1 : UInt64) <<< 28) ||| -- cloudkit
  ((1 : UInt64) <<< 30)     -- enclave

private def defaultLocalPolicyMask64 : UInt64 :=
  ((1 : UInt64) <<< 0) |||  -- auth
  ((1 : UInt64) <<< 2) |||  -- keychain
  ((1 : UInt64) <<< 3) |||  -- key
  ((1 : UInt64) <<< 6) |||  -- ble
  ((1 : UInt64) <<< 7) |||  -- random
  ((1 : UInt64) <<< 8) |||  -- clock
  ((1 : UInt64) <<< 9) |||  -- timezone
  ((1 : UInt64) <<< 10) ||| -- audio
  ((1 : UInt64) <<< 11) ||| -- camera
  ((1 : UInt64) <<< 12)     -- fb.flip

private def builtinPolicies : List AppPolicy :=
  [ { appId := "com.btcswift.app"
      allowedCapMask64 := allBrokerMask64 ||| ((1 : UInt64) <<< 48)
      httpOrigins :=
        [ { scheme := "https"
            host := defaultMempoolHost
            port := 443
            spkiPinSha256 := defaultMempoolSpkiPin
            injectCfAccess := false } ] }
  , { appId := "nu.wuli.mailvault"
      allowedCapMask64 :=
        ((1 : UInt64) <<< 2) ||| ((1 : UInt64) <<< 3) |||
        ((1 : UInt64) <<< 4) ||| ((1 : UInt64) <<< 5) |||
        ((1 : UInt64) <<< 7) ||| ((1 : UInt64) <<< 8) |||
        ((1 : UInt64) <<< 9) ||| ((1 : UInt64) <<< 12) |||
        ((1 : UInt64) <<< 30)
      httpOrigins := [] }
  , { appId := "dev.silo.launcher"
      allowedCapMask64 :=
        ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 9) ||| ((1 : UInt64) <<< 12)
      httpOrigins := [] }
  , { appId := "dev.silo.phone"
      allowedCapMask64 :=
        ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 9) |||
        ((1 : UInt64) <<< 10) ||| ((1 : UInt64) <<< 12)
      httpOrigins := [] }
  , { appId := "dev.silo.beeper"
      allowedCapMask64 :=
        ((1 : UInt64) <<< 2) ||| ((1 : UInt64) <<< 4) ||| ((1 : UInt64) <<< 5) |||
        ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 9) ||| ((1 : UInt64) <<< 12)
      httpOrigins := [] }
  , { appId := "dev.silo.vault"
      allowedCapMask64 :=
        ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 9) ||| ((1 : UInt64) <<< 12)
      httpOrigins := [] }
  , { appId := "dev.silo.settings"
      allowedCapMask64 :=
        ((1 : UInt64) <<< 6) ||| ((1 : UInt64) <<< 8) |||
        ((1 : UInt64) <<< 9) ||| ((1 : UInt64) <<< 12)
      httpOrigins := [] }
  , { appId := "dev.silo.netguest"
      allowedCapMask64 := ((1 : UInt64) <<< 7) ||| ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 9)
      httpOrigins := [] }
  , { appId := "dev.silo.voiceguest"
      allowedCapMask64 := ((1 : UInt64) <<< 7) ||| ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 9) ||| ((1 : UInt64) <<< 10)
      httpOrigins := [] }
  , { appId := "dev.silo.driver.wifi"
      allowedCapMask64 := ((1 : UInt64) <<< 3) ||| ((1 : UInt64) <<< 7) ||| ((1 : UInt64) <<< 8)
      httpOrigins := [] }
  , { appId := "dev.silo.driver.modem"
      allowedCapMask64 := ((1 : UInt64) <<< 7) ||| ((1 : UInt64) <<< 8)
      httpOrigins := [] }
  , { appId := "dev.silo.media"
      allowedCapMask64 := ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 11) ||| ((1 : UInt64) <<< 12)
      httpOrigins := [] }
  , { appId := "test.silo.capbroker"
      allowedCapMask64 := allBrokerMask64 ||| ((1 : UInt64) <<< 0)
      httpOrigins := [] }
  , { appId := "test.silo.alpha"
      allowedCapMask64 := allBrokerMask64
      httpOrigins := [] }
  , { appId := "test.silo.beta"
      allowedCapMask64 := allBrokerMask64
      httpOrigins := [] } ]

structure ClockAnchor where
  anchored   : Bool := false
  wallMs     : UInt64 := 0
  monoMs     : UInt64 := 0
  source     : String := "none"
  tzId       : String := "UTC"
  tzNeg      : Bool := false
  tzMag      : UInt64 := 0
  deriving Inhabited

structure MockHttpReq where
  scheme  : String
  host    : String
  port    : UInt16
  path    : String
  headers : List (String × String)
  body    : ByteArray

abbrev MockHttpFn :=
  MockHttpReq → BaseIO (Option (UInt16 × List (String × String) × ByteArray))

structure BrokerState where
  sharedBase    : UInt64 := 0
  guestBase     : UInt64 := 0
  scratchBase   : UInt64 := 0
  isQemuVirt    : Bool := true
  isStallion    : Bool := false
  storeRef?     : Option (IO.Ref VaultStore.Store) := none
  drbgCtrRef?   : Option (IO.Ref UInt64) := none
  wRef?         : Option (IO.Ref WifiKexec.WdevState) := none
  manifest?     : Option DecodedManifest := none
  effectiveMask : UInt64 := 0
  vmidManifests : List (UInt64 × DecodedManifest × UInt64) := []
  policies      : List AppPolicy := builtinPolicies
  clockAnchor   : ClockAnchor := {}
  mockHttpFn?   : Option MockHttpFn := none
  audioHooks    : AudioRing.AudioHwHooks := {}
  cameraHooks   : CameraRing.CameraHwHooks := {}
  audioStagingPa : UInt64 := 0
  fbFlipCount   : UInt64 := 0
  lastFlipSeq    : UInt64 := 0
  lastFlipOff    : UInt64 := 0
  winnowDirty    : Bool := false
  mailvaultDirty : Bool := false
  rngSeeded      : Bool := false
  deriving Inhabited

initialize brokerRef : IO.Ref BrokerState ← IO.mkRef {}
initialize httpProxyPumpHookRef : IO.Ref (Option (BaseIO Unit)) ← IO.mkRef none
initialize useSvcHttpProxyRef : IO.Ref Bool ← IO.mkRef false
initialize qemuHttpBridgeRef  : IO.Ref Bool ← IO.mkRef false
initialize qemuHttpScratchRef : IO.Ref UInt64 ← IO.mkRef 0

def setQemuHttpBridge (en : Bool) (scratchBase : UInt64) : BaseIO Unit := do
  qemuHttpBridgeRef.set en
  qemuHttpScratchRef.set (if en then scratchBase else 0)

private def callQemuHttpBridge (scratchBase sharedBase : UInt64) (method scheme host path : String)
    (port : UInt16) (headers : List (String × String)) (body : ByteArray) :
    BaseIO (Option (UInt16 × List (String × String) × ByteArray)) := do
  if scratchBase == 0 || sharedBase == 0 then return none
  let hdrObj : JVal := .obj (headers.map fun (k, v) => (k, .str v))
  let reqJson : JVal := .obj [
    ("method", .str method),
    ("scheme", .str scheme),
    ("host", .str host),
    ("port", .num false port.toUInt64),
    ("path", .str path),
    ("headers", hdrObj),
    ("bodyHex", .str (bytesToHex body))
  ]
  let reqBs := renderBytes reqJson
  let len : UInt32 := reqBs.size.toUInt32
  let mut frame := ByteArray.emptyWithCapacity 11
  frame := frame.push 0x1B |>.push 0x51 |>.push 0x48 |>.push 0x54 |>.push 0x54 |>.push 0x50 |>.push 0x31 -- "\x1bQHTTP1"
  frame := frame.push (len &&& 0xFF).toUInt8
    |>.push ((len >>> 8) &&& 0xFF).toUInt8
    |>.push ((len >>> 16) &&& 0xFF).toUInt8
    |>.push ((len >>> 24) &&& 0xFF).toUInt8
  Console.uartTxBytesRaw scratchBase frame
  Console.uartTxBytesRaw scratchBase reqBs
  let hdrPa := scratchBase + 0x5A00
  if !(← Console.uartRxExactToMem scratchBase hdrPa 10 20000) then
    return none
  let mag ← Hal.rd32LeMem hdrPa
  if mag != 0x50534851 then -- "QHSP" LE
    return none
  let stCode ← Hal.rd16LeMem (hdrPa + 4)
  let bodyLen ← Hal.rd32LeMem (hdrPa + 6)
  if bodyLen.toNat > capHttpBulkRespMax then
    return none
  let dstPa := sharedBase + capHttpRxScratchOff
  if bodyLen > 0 then
    if !(← Console.uartRxExactToMem scratchBase dstPa bodyLen.toUInt64 20000) then
      return none
  let respBs ← if bodyLen > 0 then Hal.readBytes dstPa bodyLen else pure (ByteArray.emptyWithCapacity 0)
  return some (stCode, [("Date", "Thu, 24 Dec 2026 22:00:00 GMT")], respBs)
initialize nextProxyReqIdRef : IO.Ref UInt64 ← IO.mkRef 1

def setHttpProxyPumpHook (fn? : Option (BaseIO Unit)) : BaseIO Unit :=
  httpProxyPumpHookRef.set fn?

def setUseSvcHttpProxy (en : Bool) : BaseIO Unit :=
  useSvcHttpProxyRef.set en

private def findPolicy (policies : List AppPolicy) (appId : String) : AppPolicy :=
  match policies.find? fun p => p.appId == appId with
  | some p => p
  | none => { appId := appId, allowedCapMask64 := defaultLocalPolicyMask64, httpOrigins := [] }

private def upsertPolicy (policies : List AppPolicy) (pol : AppPolicy) : List AppPolicy :=
  match policies with
  | [] => [pol]
  | p :: rest => if p.appId == pol.appId then pol :: rest else p :: upsertPolicy rest pol

def setAppOriginPolicy (appId : String) (origin : HttpOriginPolicy) (replaceAll : Bool := false) : BaseIO Unit := do
  let st ← brokerRef.get
  let cur := findPolicy st.policies appId
  let origins' :=
    if replaceAll then [origin]
    else
      let filtered := cur.httpOrigins.filter fun o => !(o.scheme == origin.scheme && o.host == origin.host && o.port == origin.port)
      filtered ++ [origin]
  let cur' := { cur with httpOrigins := origins' }
  brokerRef.set { st with policies := upsertPolicy st.policies cur' }

def setAppCfAccessCreds (appId clientId clientSecret : String) : BaseIO Bool := do
  let st ← brokerRef.get
  let some storeRef := st.storeRef? | return false
  let ns := "cf_access:" ++ appId
  let r1 ← VaultStore.put storeRef el2PolicyAppId ns "client_id" .keychain clientId.toUTF8
  let r2 ← VaultStore.put storeRef el2PolicyAppId ns "client_secret" .keychain clientSecret.toUTF8
  match r1, r2 with
  | .ok (), .ok () => return true
  | _, _ => return false

private def getAppCfAccessCreds (appId : String) : BaseIO (Option (String × String)) := do
  let st ← brokerRef.get
  let some storeRef := st.storeRef? | return none
  let ns := "cf_access:" ++ appId
  let r1 ← VaultStore.get storeRef el2PolicyAppId ns "client_id" (some .keychain)
  let r2 ← VaultStore.get storeRef el2PolicyAppId ns "client_secret" (some .keychain)
  match r1, r2 with
  | .ok e1, .ok e2 =>
    match String.fromUTF8? e1.value, String.fromUTF8? e2.value with
    | some cid, some csec => return some (cid, csec)
    | _, _ => return none
  | _, _ => return none

def setClockTimezone (tzId : String) (neg : Bool) (offsetSecMag : UInt64) : BaseIO Unit := do
  let st ← brokerRef.get
  brokerRef.set {
    st with
    clockAnchor := {
      st.clockAnchor with
      tzId := if tzId.isEmpty then "UTC" else tzId
      tzNeg := neg && offsetSecMag > 0
      tzMag := offsetSecMag
    }
  }

/-! ### MailVault v3 `SMVC` Provisioning into Unified `CapBroker` Policy + `VaultStore` -/

private def smvcMagic   : UInt32 := 0x43564D53 -- "SMVC" LE
private def smvcVersion : UInt16 := 1

private def takeSmvcBytesU16 (b : @& ByteArray) (off maxLen : Nat) : Option (ByteArray × Nat) :=
  if off + 2 > b.size then none
  else
    let n := (SiloPlatform.read16Le b off).toNat
    if n > maxLen || off + 2 + n > b.size then none
    else some (bytesSlice b (off + 2) (off + 2 + n), off + 2 + n)

private def parseOriginHostPort? (origin : String) : Option (String × String × UInt16) := do
  let ub := origin.toUTF8
  let (scheme, defPort, restOff) ←
    if hasPrefixStr origin "https://" then some ("https", (443 : UInt16), 8)
    else if hasPrefixStr origin "http://" then some ("http", (80 : UInt16), 7)
    else none
  if restOff >= ub.size then none
  let restB := bytesSlice ub restOff ub.size
  let authB := match findByteFrom restB 0x2F 0 with
    | some sl => bytesSlice restB 0 sl
    | none => restB
  if authB.size == 0 then none
  match findByteFrom authB 0x3A 0 with
  | some col =>
    let h := strSlice authB 0 col
    let pNat ← parseNatBytes? (bytesSlice authB (col + 1) authB.size)
    if h.isEmpty || pNat == 0 || pNat > 65535 then none
    some (scheme, h, pNat.toUInt16)
  | none =>
    let h ← String.fromUTF8? authB
    if h.isEmpty then none
    some (scheme, h, defPort)

private structure SmvcCfg where
  originB  : ByteArray
  spkiPin  : ByteArray
  cfIdB    : ByteArray
  cfSecB   : ByteArray
  devIdB   : ByteArray
  devSecB  : ByteArray
  devKeyB  : ByteArray
  devNameB : ByteArray
  httpIp   : UInt32
  httpPort : UInt16
  zoneOff  : UInt32

private def decodeSmvcCfg (blob : @& ByteArray) : Option SmvcCfg := do
  if blob.size < 16 || SiloPlatform.read32Le blob 0 != smvcMagic || SiloPlatform.read16Le blob 4 != smvcVersion then
    none
  let httpPort := SiloPlatform.read16Le blob 6
  let httpIp   := SiloPlatform.read32Le blob 8
  let zoneOff  := SiloPlatform.read32Le blob 12
  let (originB, o1)  ← takeSmvcBytesU16 blob 16 128
  let (spkiPin, o2)  ← takeSmvcBytesU16 blob o1 32
  let (cfIdB, o3)    ← takeSmvcBytesU16 blob o2 128
  let (cfSecB, o4)   ← takeSmvcBytesU16 blob o3 128
  let (devIdB, o5)   ← takeSmvcBytesU16 blob o4 64
  let (devSecB, o6)  ← takeSmvcBytesU16 blob o5 32
  let (devKeyB, o7)  ← takeSmvcBytesU16 blob o6 32
  let (devNameB, _)  ← takeSmvcBytesU16 blob o7 64
  some { originB, spkiPin, cfIdB, cfSecB, devIdB, devSecB, devKeyB, devNameB, httpIp, httpPort, zoneOff }

private def putOrDelKeychain (sr : IO.Ref VaultStore.Store) (app key : String) (val : @& ByteArray) : BaseIO Unit := do
  if val.size > 0 then
    let _ ← VaultStore.putKeychain sr app app key (bytesSlice val 0 val.size)
  else
    let _ ← VaultStore.deleteKeychain sr app app key

private def encodeU32Le4 (v : UInt32) : ByteArray :=
  ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- Provisions `nu.wuli.mailvault` from an `SMVC` binary payload (`'GM'` USB command) directly
    into EL2 `CapBroker` origin/SPKI policy, EL2-only `CF-Access` `VaultStore` secrets,
    timezone anchor, and `nu.wuli.mailvault`-namespaced `VaultStore` keychain entries. -/
def provisionMailVaultSmvc (blob : ByteArray) : BaseIO String := do
  match decodeSmvcCfg blob with
  | none => return "MV CFG: ERR bad SMVC payload\n"
  | some cfg =>
    let st ← brokerRef.get
    match st.storeRef? with
    | none => return "MV CFG: ERR no_vaultstore\n"
    | some sr =>
      let app : String := "nu.wuli.mailvault"
      putOrDelKeychain sr app "mv_origin" cfg.originB
      putOrDelKeychain sr app "mv_device_id" cfg.devIdB
      putOrDelKeychain sr app "mv_device_secret" cfg.devSecB
      putOrDelKeychain sr app "mv_device_key" cfg.devKeyB
      putOrDelKeychain sr app "mv_device_name" cfg.devNameB
      putOrDelKeychain sr app "mv_zone_sec" (encodeU32Le4 cfg.zoneOff)
      let tzNeg := (cfg.zoneOff &&& 0x80000000) != 0
      let tzMag : UInt64 := if tzNeg then ((0 : UInt32) - cfg.zoneOff).toUInt64 else cfg.zoneOff.toUInt64
      setClockTimezone "UTC" tzNeg tzMag
      let originStr := String.fromUTF8? cfg.originB |>.getD ""
      let cfId := String.fromUTF8? cfg.cfIdB |>.getD ""
      let cfSec := String.fromUTF8? cfg.cfSecB |>.getD ""
      let hasCf := !cfId.isEmpty && !cfSec.isEmpty
      let hasPin := cfg.spkiPin.size == 32
      if hasCf then
        let _ ← setAppCfAccessCreds app cfId cfSec
      match parseOriginHostPort? originStr with
      | some (scheme, host, port) =>
        let effScheme := if cfg.httpIp != 0 && !hasPin then "http" else scheme
        let effPort := if cfg.httpIp != 0 && cfg.httpPort != 0 then cfg.httpPort else port
        setAppOriginPolicy app {
          scheme := effScheme
          host := host
          port := effPort
          spkiPinSha256 := cfg.spkiPin
          injectCfAccess := hasCf
          overrideIp := cfg.httpIp
        } true
      | none => pure ()
      return "MV CFG: OK app=" ++ app ++ " origin=" ++ originStr ++
        " pin=" ++ (if hasPin then "1" else "0") ++
        " cf=" ++ (if hasCf then "1" else "0") ++ "\n"

/-! ## 4. Hardware Hook Builders (`AudioHwHooks` & `CameraHwHooks`) -/

def mkAudioHwHooks (isQemuVirt isStallion : Bool) : AudioRing.AudioHwHooks :=
  if isQemuVirt then
    {}
  else
    { onPrepare := fun dir _sampleRate => do
        let prep ← Aoc.prepareVoipAudio
        if !prep then return false
        if dir != .capture then
          let r ← Audio.setVoicePlaybackEnable isStallion true
          return (r >>> 32) == 1
        return true
      onTeardown := do
        let _ ← Audio.setVoicePlaybackEnable isStallion false
        Aoc.teardownVoipAudio
      onSetRoute := fun _route => do
        pure true
      onSetGain := fun cs35Vol tasVol => do
        if isStallion then
          let r ← Audio.tas25xxSetPlaybackEnable 1 tasVol
          return (r >>> 32) == 1
        else
          let r0 ← Audio.audioSetPlaybackEnable 0 1 cs35Vol
          let r1 ← Audio.audioSetPlaybackEnable 1 1 cs35Vol
          return (r0 >>> 32) == 1 || (r1 >>> 32) == 1
      onReadUplink := fun dstPa maxBytes => do
        let nSamples := maxBytes >>> 1
        let rd ← Aoc.readVoipUplinkFrame nSamples
        if (rd >>> 63) == 0 then return 0
        let gotSamples := rd &&& 0xFFFF
        if gotSamples == 0 then return 0
        let gotBytes := (gotSamples <<< 1).toUInt32
        let rxBase ← SipPhone.rxBufBaseRef.get
        if rxBase == 0 then return 0
        Hal.memmove dstPa rxBase gotBytes.toUInt64
        return gotBytes
      onWriteDownlink := fun srcPa lenBytes => do
        let txBase ← SipPhone.txBufBaseRef.get
        if txBase == 0 || lenBytes == 0 || (lenBytes &&& 1) != 0 then return false
        Hal.memmove txBase srcPa lenBytes.toUInt64
        let nSamples := lenBytes >>> 1
        let wr ← Aoc.writeVoipDownlinkFrame nSamples
        return (wr >>> 63) == 1 }

def mkCameraHwHooks (isQemuVirt isStallion : Bool) : CameraRing.CameraHwHooks :=
  if isQemuVirt then
    { onPrivacyChanged := fun active _sel => Oled.setCameraPrivacyBadge active }
  else
    { onStart := fun sel _w _h b0Pa _b1Pa => do
        let summary ← Camera.startPipeline isStallion sel 0xB0
        let port := if sel == 1 then 6 else if sel == 2 then 1 else 0
        let _ ← CameraCsis.camCsisWdmaArm port 1920 1080 b0Pa
        return hasPrefixStr summary "CAM UP:"
      onStop := Camera.stopPipeline
      onPollFrame := fun wdmaIdx => do
        let (sensorSel, dmaBase, buf0Off, buf1Off, _, _) ← CameraRing.getActiveWdmaParams
        let port := if sensorSel == 1 then 6 else if sensorSel == 2 then 1 else 0
        let nextPa := dmaBase + (if wdmaIdx == 0 then buf1Off else buf0Off)
        let wd ← CameraCsis.camCsisWdmaFlipPoll port nextPa
        let done := ((wd >>> 56) &&& 0x18) != 0
        if done then
          let now ← Hal.timeMs
          return some (wdmaIdx, now)
        return none
      onRearmWdma := fun _nextIdx nextPa => do
        let (sensorSel, _, _, _, width, height) ← CameraRing.getActiveWdmaParams
        let port := if sensorSel == 1 then 6 else if sensorSel == 2 then 1 else 0
        let r ← CameraCsis.camCsisWdmaArm port width height nextPa
        return r != 0
      onPrivacyChanged := fun active _sel => Oled.setCameraPrivacyBadge active }

/-! ## 5. Stage-2 JSON SPSC Control Rings (`ln_cap_abi.h`) -/

private def initOneJsonRing (ringPa : UInt64) : BaseIO Unit := do
  if ringPa == 0 then return ()
  Hal.memzero ringPa jsonHdrBytes
  SiloPlatform.CapRing.initHeader ringPa Hal.dcacheCivac

def initOneSvcRing (ringPa : UInt64) (magic slots slotBytes : UInt32) : BaseIO Unit := do
  if ringPa == 0 then return ()
  Hal.memzero ringPa 4096
  Hal.wr32 (ringPa + 0x00) 0
  Hal.wr32 (ringPa + 0x40) 0
  Hal.wr32 (ringPa + 0x80) magic
  Hal.wr32 (ringPa + 0x84) slots
  Hal.wr32 (ringPa + 0x88) slotBytes
  Hal.wr32 (ringPa + 0x8C) 0
  Hal.dmb
  Hal.dcacheCivac ringPa 4096

def initControlRings (sharedBase : UInt64) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  AudioRing.initRings sharedBase
  Hal.memzero (sharedBase + CameraRing.camMetaOff) CameraRing.camMetaRegionSize
  Hal.dcacheCivac (sharedBase + CameraRing.camMetaOff) CameraRing.camMetaRegionSize
  initOneJsonRing (sharedBase + capReqRingOff)
  initOneJsonRing (sharedBase + capRespRingOff)
  initOneSvcRing (sharedBase + 0x000D0000) 0x4E505251 8 4096  -- "NPRQ"
  initOneSvcRing (sharedBase + 0x000E0000) 0x4E505253 8 4096  -- "NPRS"
  initOneSvcRing (sharedBase + 0x000F0000) 0x4E534B54 16 2048 -- "NSKT"
  initOneSvcRing (sharedBase + 0x00100000) 0x4E534B52 16 2048 -- "NSKR"

def popJsonSlot (ringPa : UInt64) : BaseIO (Option (UInt64 × UInt32 × ByteArray)) :=
  SiloPlatform.CapRing.popBytes ringPa jsonSlotMax Hal.dcacheCivac

def pushJsonSlot (ringPa : UInt64) (capId : UInt64) (flags : UInt32) (json : @& ByteArray) : BaseIO Bool :=
  SiloPlatform.CapRing.pushBytes ringPa capId flags json true Hal.dcacheClean Hal.dcacheCivac

/-! ## 6. Broker Initialization & Manifest Loading -/

def clearActiveManifest : BaseIO Unit := do
  let st ← brokerRef.get
  brokerRef.set { st with manifest? := none, effectiveMask := 0 }

def wipeTransientShm (sharedBase : UInt64) : BaseIO Unit := do
  clearActiveManifest
  Oled.setCameraPrivacyBadge false
  if sharedBase == 0 then return ()
  Hal.memzero (sharedBase + 512) 512
  Hal.dcacheCivac sharedBase 1024
  -- Scrub Wi-Fi AP/PSK SHM (1024..1792) while preserving 0x0800 ("LNUK0001") & 0x1000 (Touch ring)
  Hal.memzero (sharedBase + 1024) 768
  Hal.dcacheCivac (sharedBase + 1024) 768
  -- Scrub Beeper chat/message SHM & compose request (0x2000..0x4000)
  Hal.memzero (sharedBase + 0x2000) 0x2000
  Hal.dcacheCivac (sharedBase + 0x2000) 0x2000
  Hal.memzero (sharedBase + capReqRingOff) jsonRingTotalBytes
  Hal.dcacheCivac (sharedBase + capReqRingOff) jsonRingTotalBytes
  Hal.memzero (sharedBase + capRespRingOff) jsonRingTotalBytes
  Hal.dcacheCivac (sharedBase + capRespRingOff) jsonRingTotalBytes
  Hal.memzero (sharedBase + capHttpBulkShmBase) capHttpBulkShmSize
  Hal.dcacheCivac (sharedBase + capHttpBulkShmBase) capHttpBulkShmSize
  initControlRings sharedBase

def installDecodedManifest (m : DecodedManifest) : BaseIO UInt64 := do
  let st ← brokerRef.get
  let pol := findPolicy st.policies m.appId
  let eff := m.capMask64 &&& pol.allowedCapMask64
  brokerRef.set { st with manifest? := some m, effectiveMask := eff }
  return eff

def installManifestBytes (b : @& ByteArray) : BaseIO (Option DecodedManifest) := do
  match decodeManifest b with
  | none =>
    clearActiveManifest
    return none
  | some m =>
    let _ ← installDecodedManifest m
    return some m

def installManifestFromMem (basePa off len : UInt64) : BaseIO (Option DecodedManifest) := do
  if basePa == 0 || len < 32 || len > 16384 then
    clearActiveManifest
    return none
  let ba ← Hal.readBytes (basePa + off) len.toUInt32
  installManifestBytes ba

def installManifestIfPresent (basePa manOff manLen : UInt64) : BaseIO Bool := do
  if manLen == 0 then
    clearActiveManifest
    return true
  return (← installManifestFromMem basePa manOff manLen).isSome

def installManifestForVmid (vmid basePa manOff manLen : UInt64) : BaseIO (Option DecodedManifest) := do
  if basePa == 0 || manLen < 32 || manLen > 16384 then return none
  let ba ← Hal.readBytes (basePa + manOff) manLen.toUInt32
  match decodeManifest ba with
  | none => return none
  | some m =>
    let st ← brokerRef.get
    let pol := findPolicy st.policies m.appId
    let eff := m.capMask64 &&& pol.allowedCapMask64
    let rest := st.vmidManifests.filter fun (v, _, _) => v != vmid
    brokerRef.set { st with vmidManifests := (vmid, m, eff) :: rest }
    return some m

def clearVmidManifests : BaseIO Unit := do
  brokerRef.modify fun st => { st with vmidManifests := [] }

def getStoreAndDrbg : BaseIO (Option (IO.Ref VaultStore.Store × IO.Ref UInt64)) := do
  let st ← brokerRef.get
  match st.storeRef?, st.drbgCtrRef? with
  | some sr, some cr => return some (sr, cr)
  | _, _ => return none

def initContext (sharedBase guestBase scratchBase : UInt64) (isQemuVirt isStallion : Bool)
    (storeRef? : Option (IO.Ref VaultStore.Store) := none)
    (wRef? : Option (IO.Ref WifiKexec.WdevState) := none) : BaseIO Unit := do
  let ctrRef : IO.Ref UInt64 ← IO.mkRef 1
  let sr ← match storeRef? with
    | some r => pure r
    | none =>
      let (be, _) ← VaultStore.mkRamBackend
      let r ← VaultStore.init be
      if isQemuVirt then
        let _ ← VaultStore.unlock r 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
      else
        let t ← Hal.cntpct
        let _ ← VaultStore.unlock r (t ^^^ 0x53494C4F) ((t >>> 32) ^^^ 0x454C3231)
          (t ^^^ 0x9E3779B97F4A7C15) (t ^^^ 0xBF58476D1CE4E5B9)
      pure r
  Btc.Signer.setStoreRef sr
  let audioStg := if scratchBase != 0 then scratchBase + 0x7400 else 0
  brokerRef.set {
    sharedBase := sharedBase
    guestBase := guestBase
    scratchBase := scratchBase
    isQemuVirt := isQemuVirt
    isStallion := isStallion
    storeRef? := some sr
    drbgCtrRef? := some ctrRef
    wRef? := wRef?
    manifest? := none
    effectiveMask := 0
    policies := builtinPolicies
    clockAnchor := {}
    mockHttpFn? := none
    audioHooks := mkAudioHwHooks isQemuVirt isStallion
    cameraHooks := mkCameraHwHooks isQemuVirt isStallion
    audioStagingPa := audioStg
  }
  initControlRings sharedBase
  WifiKexec.manifestInstallHookRef.set installManifestIfPresent

def getActiveAppId : BaseIO String := do
  let st ← brokerRef.get
  let curVmid := ((← Hal.rdVttbr) >>> 48) &&& 0xFF
  if curVmid != 0 then
    if let some (_, m, _) := st.vmidManifests.find? fun (v, _, _) => v == curVmid then
      return m.appId
  match st.manifest? with
  | some m => return m.appId
  | none => return ""

def isCapabilityAllowed (capName : String) : BaseIO Bool := do
  let st ← brokerRef.get
  let curVmid := ((← Hal.rdVttbr) >>> 48) &&& 0xFF
  let (m?, effMask) :=
    if curVmid != 0 then
      match st.vmidManifests.find? fun (v, _, _) => v == curVmid with
      | some (_, m, eff) => (some m, eff)
      | none => (st.manifest?, st.effectiveMask)
    else
      (st.manifest?, st.effectiveMask)
  let some m := m? | return false
  let some bit := bitOfCapability? capName | return false
  if bit >= 64 then return false
  if ((effMask >>> bit.toUInt64) &&& 1) == 0 then return false
  return m.uses.any fun u => coversUse u capName

/-! ## 7. Capability Family Handlers -/

private def errJson (name kind : String) (detail : String := "") (code? : Option (Bool × UInt64) := none) : JVal :=
  let base : List (String × JVal) :=
    [("ok", .bool false), ("error", .str name), ("kind", .str kind)] ++
    (if detail.isEmpty then [] else [("detail", .str detail)])
  let withCode := match code? with
    | some (neg, mag) => base ++ [("code", .num neg mag)]
    | none => base
  .obj withCode

private def mkKeyBackendConfig (st : BrokerState) : Option KeyBackend.BackendConfig :=
  match st.storeRef?, st.drbgCtrRef? with
  | some sr, some cr =>
    some {
      isQemuVirt := st.isQemuVirt
      useTrusty := !st.isQemuVirt
      drbgCtrRef := cr
      storeRef := sr
    }
  | _, _ => none

private def backedName : KeyBackend.Backed → String
  | .secureEnclave => "secureEnclave"
  | .strongbox     => "strongbox"
  | .keymint       => "keymint"
  | .el2Vault      => "el2Vault"
  | .software      => "software"

private def keyAccessName : KeyBackend.Access → String
  | .unlocked     => "unlocked"
  | .userPresence => "userPresence"

private def mapKeyErr : KeyBackend.KeyErr → JVal
  | .locked        => errJson "authFailed" "denied" "vault locked" (some (true, 25293))
  | .notFound      => errJson "notFound" "failed" "key not found"
  | .alreadyExists => errJson "alreadyExists" "failed" "key already exists"
  | .invalidInput  => errJson "invalidInput" "malformed" "invalid key argument"
  | .unsupported   => errJson "unsupported" "unsupported" "unsupported key operation"
  | .backendError  => errJson "backendError" "failed" "key backend error"
  | .cryptoError   => errJson "cryptoError" "failed" "P-256 cryptographic error"

private def scopedKeyId (args : JVal) : Option String :=
  match args.fieldStr? "key" with
  | none => none
  | some k =>
    if k.isEmpty then none
    else match args.fieldStr? "service" with
      | some svc => if svc.isEmpty then some k else some (svc ++ ":" ++ k)
      | none => some k

private def handleKeyCap (appId cap : String) (args : JVal) : BaseIO JVal := do
  let st ← brokerRef.get
  if !st.isQemuVirt && appId == mailvaultAppId && !(← Btc.Signer.isPinUnlocked) then
    return errJson "userNotAuthenticated" "denied" "MailVault requires a Boot PIN (Settings -> Security -> Set Boot PIN)"
  let some cfg := mkKeyBackendConfig st | return errJson "backendError" "failed" "key backend uninitialized"
  match cap with
  | "key.create" =>
    let some kid := scopedKeyId args | return errJson "invalidInput" "malformed" "missing key"
    let alg := (args.fieldStr? "alg").getD ((args.fieldStr? "curve").getD "p256")
    if alg != "p256" then return errJson "unsupported" "unsupported" "only p256 supported"
    let access : KeyBackend.Access :=
      match args.fieldStr? "access" with
      | some "userPresence" => .userPresence
      | _ => .unlocked
    let hw : KeyBackend.Hardware :=
      match args.fieldStr? "hardware" with
      | some "preferred" => .preferred
      | _ => .required
    let purpose : KeyBackend.KeyPurpose :=
      match args.fieldStr? "purpose" with
      | some "agree" => .agree
      | some "sign"  => .sign
      | _            => .agreeAndSign
    match ← KeyBackend.create cfg appId kid access hw purpose with
    | .error e => return mapKeyErr e
    | .ok inf =>
      if appId == mailvaultAppId then
        let sNow ← brokerRef.get
        brokerRef.set { sNow with mailvaultDirty := true }
      return .obj [
        ("ok", .bool true),
        ("alg", .str "p256"),
        ("curve", .str "p256"),
        ("publicKey", .str (bytesToHex inf.pub65)),
        ("backed", .str (backedName inf.backed)),
        ("access", .str (keyAccessName inf.access))
      ]
  | "key.publicKey" | "key.public" =>
    let some kid := scopedKeyId args | return errJson "invalidInput" "malformed" "missing key"
    match ← KeyBackend.publicKey cfg appId kid with
    | .error e => return mapKeyErr e
    | .ok pub65 => return .obj [("ok", .bool true), ("alg", .str "p256"), ("publicKey", .str (bytesToHex pub65))]
  | "key.agree" =>
    let some kid := scopedKeyId args | return errJson "invalidInput" "malformed" "missing key"
    let some peerHex := args.fieldStr? "peerPublicKey" | return errJson "invalidInput" "malformed" "missing peerPublicKey"
    let some peer65 := hexToBytes? peerHex | return errJson "invalidInput" "malformed" "bad peerPublicKey hex"
    match ← KeyBackend.agree cfg appId kid peer65 with
    | .error e => return mapKeyErr e
    | .ok ss32 => return .obj [("ok", .bool true), ("alg", .str "p256"), ("sharedSecret", .str (bytesToHex ss32))]
  | "key.sign" =>
    let some kid := scopedKeyId args | return errJson "invalidInput" "malformed" "missing key"
    let inp? : Option KeyBackend.SignInput :=
      match args.fieldStr? "digest32" with
      | some dHex => (hexToBytes? dHex).map KeyBackend.SignInput.digest32
      | none =>
        match args.fieldStr? "message" with
        | some mHex => (hexToBytes? mHex).map KeyBackend.SignInput.message
        | none => none
    let some inp := inp? | return errJson "invalidInput" "malformed" "missing message or digest32"
    match ← KeyBackend.sign cfg appId kid inp with
    | .error e => return mapKeyErr e
    | .ok sig64 => return .obj [("ok", .bool true), ("alg", .str "p256"), ("signature", .str (bytesToHex sig64))]
  | "key.delete" =>
    let some kid := scopedKeyId args | return errJson "invalidInput" "malformed" "missing key"
    match ← KeyBackend.delete cfg appId kid with
    | .error e => return mapKeyErr e
    | .ok _ =>
      if appId == mailvaultAppId then
        let sNow ← brokerRef.get
        brokerRef.set { sNow with mailvaultDirty := true }
      return .obj [("ok", .bool true)]
  | "key.info" =>
    let some kid := scopedKeyId args | return errJson "invalidInput" "malformed" "missing key"
    match ← KeyBackend.info cfg appId kid with
    | .error .notFound => return .obj [("ok", .bool true), ("exists", .bool false)]
    | .error e => return mapKeyErr e
    | .ok inf =>
      return .obj [
        ("ok", .bool true),
        ("exists", .bool true),
        ("alg", .str "p256"),
        ("curve", .str "p256"),
        ("publicKey", .str (bytesToHex inf.pub65)),
        ("backed", .str (backedName inf.backed)),
        ("access", .str (keyAccessName inf.access))
      ]
  | _ => return errJson "unknown capability" "unsupported" cap

/-! ### Hardware-Bound Enclave Sealing (`enclave.seal` / `enclave.unseal`, ≤ 16 KiB) -/

private def handleEnclaveCap (appId cap : String) (args : JVal) : BaseIO JVal := do
  let st ← brokerRef.get
  let some storeRef := st.storeRef? | return errJson "backendError" "failed" "vault uninitialized"
  let some key := args.fieldStr? "key" | return errJson "badArgs" "failed" "missing key"
  if key.isEmpty then return errJson "badArgs" "failed" "missing key"
  let svc := match args.fieldStr? "service" with
    | some s => if s.isEmpty then appId else s
    | none => appId
  let aad : ByteArray ← match args.fieldStr? "aad" with
    | none => pure (ByteArray.emptyWithCapacity 0)
    | some h =>
      match hexToBytes? h with
      | some bs => pure bs
      | none => return errJson "badArgs" "failed" "invalid aad"
  match cap with
  | "enclave.seal" =>
    let some ptHex := args.fieldStr? "plaintext" | return errJson "badArgs" "failed" "missing plaintext"
    let some pt := hexToBytes? ptHex | return errJson "badArgs" "failed" "invalid plaintext hex"
    if pt.size > VaultStore.enclaveMaxPlaintext then
      return errJson "badArgs" "failed" "plaintext exceeds 16384 bytes"
    let access := (args.fieldStr? "access").getD "unlocked"
    if access != "unlocked" && access != "userPresence" then
      return errJson "badArgs" "failed" "invalid access"
    let hardware := (args.fieldStr? "hardware").getD "required"
    if hardware != "required" && hardware != "preferred" then
      return errJson "badArgs" "failed" "invalid hardware"
    let t ← Hal.cntpct
    let appHash := Hal.fnv1a64Bytes (appId ++ ":" ++ svc ++ ":" ++ key).toUTF8
    let newKey32 ← Drbg.fillBytes 32 appHash t
    match ← VaultStore.sealEnclaveBlob storeRef appId svc key aad pt newKey32 with
    | .ok blob =>
      return .obj [
        ("ok", .bool true),
        ("blob", .str (bytesToHex blob)),
        ("backed", .str "el2Vault")
      ]
    | .error .locked => return errJson "locked" "denied" "vault locked"
    | .error _ => return errJson "failed" "failed" "enclave seal failed"
  | "enclave.unseal" =>
    let some blobHex := args.fieldStr? "blob" | return errJson "badArgs" "failed" "missing blob"
    let some blob := hexToBytes? blobHex | return errJson "badArgs" "failed" "invalid blob hex"
    if blob.size == 0 then return errJson "badArgs" "failed" "empty blob"
    match ← VaultStore.openEnclaveBlob storeRef appId svc key aad blob with
    | .ok pt =>
      return .obj [
        ("ok", .bool true),
        ("plaintext", .str (bytesToHex pt)),
        ("backed", .str "el2Vault")
      ]
    | .error .notFound => return errJson "notFound" "failed" "enclave key not found"
    | .error .corrupt => return errJson "corrupt" "failed" "authentication or aad mismatch"
    | .error .locked => return errJson "locked" "denied" "vault locked"
    | .error _ => return errJson "failed" "failed" "enclave unseal failed"
  | _ => return errJson "unknown capability" "unsupported" cap

/-! ### Bitcoin Vault Signer (`bitcoin.*`, bit 48, strictly `com.btcswift.app`) -/

private def parseBtcInputJson (j : JVal) : Option Btc.Input := do
  let txidHex ← j.fieldStr? "txid"
  let txid ← hexToBytes? txidHex
  let vout ← j.fieldUInt64? "vout"
  let sats ← j.fieldUInt64? "sats"
  let change ← j.fieldBool? "change"
  let index ← j.fieldUInt64? "index"
  some { txid := txid, vout := vout.toUInt32, sats := sats, change := change, index := index.toUInt32 }

private def parseBtcOutputJson (j : JVal) : Option Btc.Output := do
  let sats ← j.fieldUInt64? "sats"
  match j.fieldUInt64? "changeIndex" with
  | some cIdx => some { dest := .change cIdx.toUInt32, sats := sats }
  | none =>
    let spkHex ← j.fieldStr? "script"
    let spk ← hexToBytes? spkHex
    some { dest := .script spk, sats := sats }

private def btcErrJson (code msg : String) : JVal :=
  .obj [("ok", .bool false), ("code", .str code), ("message", .str msg), ("error", .str code), ("kind", .str "failed")]

private def handleBitcoinCap (appId cap : String) (args : JVal) : BaseIO JVal := do
  if appId != "com.btcswift.app" then
    return errJson "denied" "denied" "bitcoin capability restricted to com.btcswift.app"
  let st ← brokerRef.get
  let some sr := st.storeRef? | return btcErrJson "vault_unavailable" "vault uninitialized"
  Btc.Signer.setStoreRef sr
  let netStr := (args.fieldStr? "network").getD "signet"
  let some net := Btc.Signer.networkOfStr? netStr
    | return btcErrJson "bad_network" "network must be mainnet or signet"
  match cap with
  | "bitcoin.info" =>
    let busy ← Btc.Signer.isBusy
    let pinOk := st.isQemuVirt || (← Btc.Signer.isPinUnlocked)
    match ← Btc.Signer.getPublicInfo sr net with
    | none =>
      return .obj [
        ("ok", .bool true),
        ("exists", .bool false),
        ("network", .str net.name),
        ("busy", .bool busy),
        ("maxTxSats", .num false Btc.Signer.defaultMainnetMaxTxSats),
        ("pinUnlocked", .bool pinOk)
      ]
    | some (pk33, chain32, addr0) =>
      return .obj [
        ("ok", .bool true),
        ("exists", .bool true),
        ("network", .str net.name),
        ("publicKey", .str (bytesToHex pk33)),
        ("chainCode", .str (bytesToHex chain32)),
        ("firstAddress", .str addr0),
        ("busy", .bool busy),
        ("maxTxSats", .num false Btc.Signer.defaultMainnetMaxTxSats),
        ("pinUnlocked", .bool pinOk)
      ]
  | "bitcoin.create" =>
    let wordCount := (args.fieldUInt64? "wordCount").getD 12
    match ← Btc.Signer.enqueueCreate sr st.isQemuVirt net wordCount.toNat with
    | .ok tk => return .obj [("ok", .bool true), ("ticket", .num false tk)]
    | .error (code, msg) => return btcErrJson code msg
  | "bitcoin.import" =>
    let some words := args.fieldStr? "words" | return btcErrJson "badArgs" "missing words"
    match ← Btc.Signer.enqueueImport sr st.isQemuVirt net words with
    | .ok tk => return .obj [("ok", .bool true), ("ticket", .num false tk)]
    | .error (code, msg) => return btcErrJson code msg
  | "bitcoin.showWords" =>
    match ← Btc.Signer.enqueueShowWords sr st.isQemuVirt net with
    | .ok tk => return .obj [("ok", .bool true), ("ticket", .num false tk)]
    | .error (code, msg) => return btcErrJson code msg
  | "bitcoin.erase" =>
    match ← Btc.Signer.enqueueErase sr st.isQemuVirt net with
    | .ok tk => return .obj [("ok", .bool true), ("ticket", .num false tk)]
    | .error (code, msg) => return btcErrJson code msg
  | "bitcoin.sign" =>
    let some inArr := args.fieldArr? "inputs" | return btcErrJson "badArgs" "missing inputs"
    let some outArr := args.fieldArr? "outputs" | return btcErrJson "badArgs" "missing outputs"
    let lockTime := ((args.fieldUInt64? "lockTime").getD 0).toUInt32
    let inputs? := inArr.mapM parseBtcInputJson
    let outputs? := outArr.mapM parseBtcOutputJson
    match inputs?, outputs? with
    | some ins, some outs =>
      match ← Btc.Signer.enqueueSign sr st.isQemuVirt net { inputs := ins, outputs := outs, lockTime := lockTime } with
      | .ok tk => return .obj [("ok", .bool true), ("ticket", .num false tk)]
      | .error (code, msg) => return btcErrJson code msg
    | _, _ => return btcErrJson "badArgs" "malformed inputs or outputs"
  | "bitcoin.result" =>
    let some tk := args.fieldUInt64? "ticket" | return btcErrJson "badArgs" "missing ticket"
    match ← Btc.Signer.pollResult tk with
    | none => return btcErrJson "unknown_ticket" "ticket not found"
    | some (stateStr, outcome) =>
      let mut fields : List (String × JVal) := [("ok", .bool true), ("state", .str stateStr)]
      match outcome with
      | .approved tx? txid? pk? cc? =>
        if let some t := tx? then fields := fields ++ [("tx", .str t)]
        if let some tid := txid? then fields := fields ++ [("txid", .str tid)]
        if let some p := pk? then fields := fields ++ [("publicKey", .str p)]
        if let some c := cc? then fields := fields ++ [("chainCode", .str c)]
      | .declined msg =>
        if !msg.isEmpty then fields := fields ++ [("message", .str msg)]
      | .failed msg =>
        if !msg.isEmpty then fields := fields ++ [("message", .str msg)]
      return .obj fields
  | "bitcoin.payIntent" =>
    let action := (args.fieldStr? "action").getD "poll"
    if action == "poll" then
      match ← Btc.Signer.takePendingPayIntent with
      | none => return .obj [("ok", .bool true), ("pending", .bool false)]
      | some pi =>
        return .obj [
          ("ok", .bool true),
          ("pending", .bool true),
          ("id", .num false pi.id),
          ("network", .str pi.network.name),
          ("address", .str pi.address),
          ("amountSats", .num false pi.amountSats),
          ("memo", .str pi.memo),
          ("sourceApp", .str pi.sourceApp)
        ]
    else if action == "complete" then
      let some id := args.fieldUInt64? "id" | return btcErrJson "badArgs" "missing id"
      let statusStr := (args.fieldStr? "status").getD "failed"
      let txid := (args.fieldStr? "txid").getD ""
      let msg := (args.fieldStr? "message").getD ""
      let ok ← Btc.Signer.reportPayIntentResult id statusStr txid msg
      return .obj [("ok", .bool ok)]
    else
      return btcErrJson "badArgs" "unknown payIntent action"
  | _ => return btcErrJson "unknown" cap

/-! ### Keychain -> `VaultStore` (`appId`, `service`, `key`) -/

private def kcStatusJson (ok : Bool) (statusNeg : Bool) (statusMag : UInt64) (extra : List (String × JVal) := []) : JVal :=
  .obj ([("ok", .bool ok), ("status", .num statusNeg statusMag)] ++ extra)

private def isUserPresenceItem (storeRef : IO.Ref VaultStore.Store) (appId svc key : String) : BaseIO Bool := do
  match ← VaultStore.get storeRef appId ("kcm:" ++ svc) key (some .keychain) with
  | .ok e => return e.value.size > 0 && e.value.get! 0 == 1
  | .error _ => return false

private def markUserPresenceItem (storeRef : IO.Ref VaultStore.Store) (appId svc key : String) (up : Bool) : BaseIO Unit := do
  if up then
    let _ ← VaultStore.put storeRef appId ("kcm:" ++ svc) key .keychain (ByteArray.mk #[1])
  else
    let _ ← VaultStore.delete storeRef appId ("kcm:" ++ svc) key

private def handleKeychainCap (appId cap : String) (args : JVal) : BaseIO JVal := do
  let st ← brokerRef.get
  if !st.isQemuVirt && appId == mailvaultAppId && !(← Btc.Signer.isPinUnlocked) then
    return kcStatusJson false true 25308
  let some storeRef := st.storeRef? | return kcStatusJson false true 25308
  let svc := match args.fieldStr? "service" with
    | some s => if s.isEmpty then appId else s
    | none => appId
  let sync := (args.fieldBool? "synchronizable").getD false
  let accessStr := (args.fieldStr? "access").getD "unlocked"
  let markWinnowDirty := do
    if appId == "com.btcswift.app" then
      let sNow ← brokerRef.get
      brokerRef.set { sNow with winnowDirty := true }
    else if appId == mailvaultAppId then
      let sNow ← brokerRef.get
      brokerRef.set { sNow with mailvaultDirty := true }
  let isBlockedBtcMnemonic := fun (k : String) =>
    appId == "com.btcswift.app" && k == "signet_mnemonic"
  match cap with
  | "keychain.get" =>
    let useHex := (args.fieldBool? "hex").getD false
    let fieldName := if useHex then "hex" else "value"
    let some key := args.fieldStr? "key" | return .obj [(fieldName, .null), ("status", .num true 50)]
    if key.isEmpty then return .obj [(fieldName, .null), ("status", .num true 50)]
    if isBlockedBtcMnemonic key then return .obj [(fieldName, .null), ("status", .num true 25300)]
    match ← VaultStore.getKeychain storeRef appId svc key with
    | .error .notFound => return .obj [(fieldName, .null), ("status", .num true 25300)]
    | .error .locked => return .obj [(fieldName, .null), ("status", .num true 25308)]
    | .error _ => return .obj [(fieldName, .null), ("status", .num true 25308)]
    | .ok bytes =>
      if useHex then
        return .obj [("hex", .str (bytesToHex bytes)), ("status", .num false 0)]
      else
        match String.fromUTF8? bytes with
        | some txt => return .obj [("value", .str txt), ("status", .num false 0)]
        | none => return .obj [("value", .null), ("status", .num false 0)]
  | "keychain.set" =>
    let some key := args.fieldStr? "key" | return kcStatusJson false true 50
    if key.isEmpty || isBlockedBtcMnemonic key then return kcStatusJson false true 50
    if accessStr == "userPresence" then return kcStatusJson false true 50
    if accessStr != "unlocked" then return kcStatusJson false true 50
    if ← isUserPresenceItem storeRef appId svc key then
      return kcStatusJson false true 25308
    let payload? : Option ByteArray :=
      match args.fieldStr? "hex" with
      | some h => hexToBytes? h
      | none => (args.fieldStr? "value").map String.toUTF8
    let some payload := payload? | return kcStatusJson false true 50
    match ← VaultStore.putKeychain storeRef appId svc key payload with
    | .ok () =>
      markWinnowDirty
      return kcStatusJson true false 0
    | .error .locked => return kcStatusJson false true 25308
    | .error .badArg => return kcStatusJson false true 50
    | .error _ => return kcStatusJson false true 25308
  | "keychain.add" =>
    let some key := args.fieldStr? "key" | return kcStatusJson false true 50 [("exists", .bool false)]
    if key.isEmpty || isBlockedBtcMnemonic key then return kcStatusJson false true 50 [("exists", .bool false)]
    if accessStr != "unlocked" && accessStr != "userPresence" then
      return kcStatusJson false true 50 [("exists", .bool false)]
    if accessStr == "userPresence" && sync then
      return kcStatusJson false true 50 [("exists", .bool false)]
    let payload? : Option ByteArray :=
      match args.fieldStr? "hex" with
      | some h => hexToBytes? h
      | none => (args.fieldStr? "value").map String.toUTF8
    let some payload := payload? | return kcStatusJson false true 50 [("exists", .bool false)]
    match ← VaultStore.getKeychain storeRef appId svc key with
    | .ok _ => return kcStatusJson false true 25299 [("exists", .bool true)]
    | .error .locked => return kcStatusJson false true 25308 [("exists", .bool false)]
    | .error .notFound =>
      match ← VaultStore.putKeychain storeRef appId svc key payload with
      | .ok () =>
        markUserPresenceItem storeRef appId svc key (accessStr == "userPresence")
        markWinnowDirty
        return kcStatusJson true false 0 [("exists", .bool false), ("access", .str accessStr)]
      | .error .locked => return kcStatusJson false true 25308 [("exists", .bool false)]
      | .error _ => return kcStatusJson false true 50 [("exists", .bool false)]
    | .error _ => return kcStatusJson false true 25308 [("exists", .bool false)]
  | "keychain.delete" =>
    let some key := args.fieldStr? "key" | return kcStatusJson false true 50
    if key.isEmpty || isBlockedBtcMnemonic key then return kcStatusJson false true 50
    match ← VaultStore.deleteKeychain storeRef appId svc key with
    | .ok _ =>
      markUserPresenceItem storeRef appId svc key false
      markWinnowDirty
      return kcStatusJson true false 0
    | .error .locked => return kcStatusJson false true 25308
    | .error _ => return kcStatusJson false true 25308
  | "keychain.clear" =>
    let some clearSvc := args.fieldStr? "service" | return kcStatusJson false true 50
    if clearSvc.isEmpty then return kcStatusJson false true 50
    match ← VaultStore.listKeys storeRef appId ("kc:" ++ clearSvc) (some .keychain) with
    | .error .locked => return kcStatusJson false true 25308
    | .error _ => return kcStatusJson false true 25308
    | .ok keys =>
      for k in keys do
        let _ ← VaultStore.deleteKeychain storeRef appId clearSvc k
        markUserPresenceItem storeRef appId clearSvc k false
      markWinnowDirty
      return kcStatusJson true false 0
  | "keychain.protect" =>
    let some key := args.fieldStr? "key" | return kcStatusJson false true 50 [("changed", .bool false)]
    if key.isEmpty || isBlockedBtcMnemonic key then return kcStatusJson false true 50 [("changed", .bool false)]
    if sync then return kcStatusJson false true 50 [("changed", .bool false)]
    match ← VaultStore.getKeychain storeRef appId svc key with
    | .error .notFound => return kcStatusJson false true 25300 [("changed", .bool false)]
    | .error _ => return kcStatusJson false true 25308 [("changed", .bool false)]
    | .ok _ =>
      if ← isUserPresenceItem storeRef appId svc key then
        return kcStatusJson true false 0 [("changed", .bool false)]
      markUserPresenceItem storeRef appId svc key true
      return kcStatusJson true false 0 [("changed", .bool true)]
  | "keychain.attributes" =>
    let some key := args.fieldStr? "key" | return .obj [("status", .num true 50)]
    if key.isEmpty || isBlockedBtcMnemonic key then return .obj [("status", .num true 50)]
    match ← VaultStore.getKeychain storeRef appId svc key with
    | .error .notFound => return .obj [("status", .num true 25300)]
    | .error _ => return .obj [("status", .num true 25308)]
    | .ok _ =>
      let up ← isUserPresenceItem storeRef appId svc key
      return .obj [
        ("status", .num false 0),
        ("accessible", .str "whenUnlockedThisDeviceOnly"),
        ("userPresence", .bool up),
        ("synchronizable", .bool false)
      ]
  | _ => return errJson "unknown capability" "unsupported" cap

/-! ### Random (`Drbg` + `SecElem` TRNG / `cntpct`) -/

private def handleRandomCap (appId cap : String) (args : JVal) : BaseIO JVal := do
  if cap != "random.bytes" then
    return errJson "unknown capability" "unsupported" cap
  let some cnt := args.fieldUInt64? "count"
    | return errJson "invalidInput" "malformed" "missing count"
  if cnt > 4096 then
    return errJson "invalidInput" "malformed" "count exceeds 4096"
  let st ← brokerRef.get
  let appHash := Hal.fnv1a64Bytes appId.toUTF8
  if !st.rngSeeded then
    let (_, seed32) ← SecElem.seedBlake3Drbg st.isQemuVirt appHash
    if seed32.size < 32 then
      return errJson "failed" "failed" "entropy source unavailable"
    let allZero := Id.run do
      let mut z := true
      for i in [:32] do
        if seed32.get! i != 0 then z := false
      return z
    if !st.isQemuVirt && allZero then
      return errJson "unsupported" "unsupported" "hardware entropy unavailable"
    Drbg.reseed
      (SiloPlatform.read64Le seed32 0)
      (SiloPlatform.read64Le seed32 8)
      (SiloPlatform.read64Le seed32 16)
      (SiloPlatform.read64Le seed32 24)
    brokerRef.set { st with rngSeeded := true }
  let t ← Hal.cntpct
  let bytes ← Drbg.fillBytes cnt.toNat appHash t
  return .obj [("ok", .bool true), ("hex", .str (bytesToHex bytes))]

/-! ### Clock (`cntpct` monotonic + RFC 7231 HTTP `Date:` wall anchor) -/

def anchorWallClockFromHttpDate (dateHeader : String) : BaseIO Bool := do
  match parseHttpDateToEpochMs? dateHeader with
  | none => return false
  | some wallMs =>
    let monoMs ← Hal.timeMs
    let st ← brokerRef.get
    brokerRef.set {
      st with
      clockAnchor := {
        st.clockAnchor with
        anchored := true
        wallMs := wallMs
        monoMs := monoMs
        source := "http"
      }
    }
    return true

private def handleClockCap (cap : String) : BaseIO JVal := do
  let st ← brokerRef.get
  match cap with
  | "clock.now" =>
    let mono ← Hal.timeMs
    let a := st.clockAnchor
    if a.anchored && mono >= a.monoMs then
      let wall := a.wallMs + (mono - a.monoMs)
      let tzMinMag : UInt64 := a.tzMag / 60
      return .obj [
        ("monoMs", .num false mono),
        ("wallMs", .num false wall),
        ("wallSource", .str a.source),
        ("tzOffsetMin", .num (a.tzNeg && tzMinMag > 0) tzMinMag)
      ]
    else
      return .obj [
        ("monoMs", .num false mono),
        ("wallSource", .str "none")
      ]
  | "clock.timezone" | "timezone" =>
    let a := st.clockAnchor
    return .obj [("id", .str a.tzId), ("offset", .num (a.tzNeg && a.tzMag > 0) a.tzMag)]
  | _ => return errJson "unknown capability" "unsupported" cap

/-! ### HTTP (`Tls13` + Per-`appId` Origin/SPKI Pin + EL2 `CF-Access` Injection + `Date:` Anchor) -/

private structure ParsedHttpUrl where
  scheme : String
  host   : String
  port   : UInt16
  path   : String

private def asciiLowerStr (s : String) : String := Id.run do
  let utf := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity utf.size
  for i in [:utf.size] do
    let b := utf.get! i
    out := out.push (if b >= 0x41 && b <= 0x5A then b + 32 else b)
  return String.fromUTF8? out |>.getD s

private def hasByte (b : @& ByteArray) (needle : UInt8) : Bool :=
  (findByteFrom b needle 0).isSome

private def hasSubstr (hay needle : String) : Bool := Id.run do
  let hb := hay.toUTF8
  let nb := needle.toUTF8
  if nb.size == 0 then return true
  if hb.size < nb.size then return false
  for i in [:hb.size - nb.size + 1] do
    let mut ok := true
    for j in [:nb.size] do
      if hb.get! (i + j) != nb.get! j then
        ok := false
        break
    if ok then return true
  return false

private def hasCtrlNewline (s : String) : Bool :=
  let b := s.toUTF8
  hasByte b 0x0D || hasByte b 0x0A

private def parseHttpUrl? (url : String) : Option ParsedHttpUrl := do
  let ub := url.toUTF8
  let (scheme, defPort, restOff) ←
    if hasPrefixStr url "https://" then some ("https", (443 : UInt16), 8)
    else if hasPrefixStr url "http://" then some ("http", (80 : UInt16), 7)
    else none
  if restOff >= ub.size then none
  let restB := bytesSlice ub restOff ub.size
  let (authorityB, path) :=
    match findByteFrom restB 0x2F 0 with
    | some sl => (bytesSlice restB 0 sl, strSlice restB sl restB.size)
    | none => (restB, "/")
  if authorityB.size == 0 then none
  let (host, port) ←
    match findByteFrom authorityB 0x3A 0 with
    | some col =>
      let h := strSlice authorityB 0 col
      let pNat ← parseNatBytes? (bytesSlice authorityB (col + 1) authorityB.size)
      if h.isEmpty || pNat == 0 || pNat > 65535 then none
      some (asciiLowerStr h, pNat.toUInt16)
    | none =>
      let h ← String.fromUTF8? authorityB
      some (asciiLowerStr h, defPort)
  let hb := host.toUTF8
  let pb := path.toUTF8
  if hasByte hb 0x20 || hasByte hb 0x0D || hasByte hb 0x0A then none
  if hasByte pb 0x20 || hasByte pb 0x0D || hasByte pb 0x0A then none
  some { scheme, host, port, path }

private def matchOriginPolicy (pol : AppPolicy) (u : ParsedHttpUrl) : Option HttpOriginPolicy :=
  pol.httpOrigins.find? fun o =>
    asciiLowerStr o.scheme == u.scheme && asciiLowerStr o.host == u.host && o.port == u.port

private def parseRespHeaders (raw : String) : List (String × String) := Id.run do
  let b := raw.toUTF8
  let mut out : List (String × String) := []
  let mut pos : Nat := 0
  let mut first := true
  while pos < b.size do
    let mut eol := pos
    while eol < b.size && b.get! eol != 0x0A do
      eol := eol + 1
    let lineEnd := if eol > pos && b.get! (eol - 1) == 0x0D then eol - 1 else eol
    if first then
      first := false
    else
      if lineEnd == pos then break
      let ln := bytesSlice b pos lineEnd
      if let some col := findByteFrom ln 0x3A 0 then
        let k := trimAsciiStr (strSlice ln 0 col)
        let v := trimAsciiStr (strSlice ln (col + 1) ln.size)
        if !k.isEmpty then
          out := out ++ [(k, v)]
    pos := if eol < b.size then eol + 1 else b.size
  return out

private def serializeHttpRequestEx (method path host : String) (headers : List (String × String))
    (body : ByteArray) (keepAlive : Bool) : ByteArray := Id.run do
  let proto := if keepAlive then " HTTP/1.1\r\nHost: " else " HTTP/1.0\r\nHost: "
  let mut hdr := method ++ " " ++ path ++ proto ++ host ++ "\r\n"
  let mut hasUa := false
  let mut hasConn := false
  let mut hasAe := false
  for (k, v) in headers do
    let kl := asciiLowerStr k
    if kl != "host" && kl != "content-length" then
      if kl == "user-agent" then hasUa := true
      if kl == "connection" then hasConn := true
      if kl == "accept-encoding" then hasAe := true
      hdr := hdr ++ k ++ ": " ++ v ++ "\r\n"
  if !hasUa then hdr := hdr ++ "User-Agent: SiloCapBroker/1.0\r\n"
  if !hasAe && keepAlive then hdr := hdr ++ "Accept-Encoding: identity\r\n"
  if !hasConn then hdr := hdr ++ (if keepAlive then "Connection: keep-alive\r\n" else "Connection: close\r\n")
  if body.size > 0 then
    hdr := hdr ++ "Content-Length: " ++ Nat.repr body.size ++ "\r\n"
  hdr := hdr ++ "\r\n"
  let hb := hdr.toUTF8
  let mut out := ByteArray.emptyWithCapacity (hb.size + body.size)
  for i in [:hb.size] do out := out.push (hb.get! i)
  for i in [:body.size] do out := out.push (body.get! i)
  return out

private def serializeHttpRequest (method path host : String) (headers : List (String × String))
    (body : ByteArray) : ByteArray :=
  serializeHttpRequestEx method path host headers body false

private def parseKeyValHdrLines (raw : String) : List (String × String) := Id.run do
  let b := raw.toUTF8
  let mut out : List (String × String) := []
  let mut pos : Nat := 0
  while pos < b.size do
    let mut eol := pos
    while eol < b.size && b.get! eol != 0x0A do
      eol := eol + 1
    let lineEnd := if eol > pos && b.get! (eol - 1) == 0x0D then eol - 1 else eol
    if lineEnd > pos then
      let ln := bytesSlice b pos lineEnd
      if let some col := findByteFrom ln 0x3A 0 then
        let k := trimAsciiStr (strSlice ln 0 col)
        let v := trimAsciiStr (strSlice ln (col + 1) ln.size)
        if !k.isEmpty then
          out := out ++ [(k, v)]
    pos := if eol < b.size then eol + 1 else b.size
  return out

private def httpMethodCode : String → UInt16
  | "GET"    => 1
  | "POST"   => 2
  | "PUT"    => 3
  | "PATCH"  => 4
  | "DELETE" => 5
  | _        => 0

private def proxyHttpViaSvcRing (sharedBase : UInt64) (appId method : String) (uEff : ParsedHttpUrl)
    (flags : UInt32) (headers : List (String × String)) (body : ByteArray) :
    BaseIO (Option (UInt16 × List (String × String) × ByteArray)) := do
  if sharedBase == 0 then return none
  let reqRing := sharedBase + 0x000D0000
  let respRing := sharedBase + 0x000E0000
  Hal.dcacheCivac reqRing 256
  Hal.dcacheCivac respRing 256
  if (← Hal.rd32 (reqRing + 0x80)) != 0x4E505251 || (← Hal.rd32 (respRing + 0x80)) != 0x4E505253 then
    return none

  let aidB := appId.toUTF8
  let fullUrl := uEff.scheme ++ "://" ++ uEff.host ++ ":" ++ Nat.repr uEff.port.toNat ++ uEff.path
  let urlB := fullUrl.toUTF8
  let mut hdrStr := ""
  for (k, v) in headers do
    hdrStr := hdrStr ++ k ++ ": " ++ v ++ "\n"
  let hdrB := hdrStr.toUTF8
  let totalData := aidB.size + urlB.size + hdrB.size + body.size
  if totalData > 4064 then return none

  let h ← Hal.rd32 (reqRing + 0x00)
  Hal.dmb
  let t ← Hal.rd32 (reqRing + 0x40)
  if h - t >= 8 then return none

  let reqId ← nextProxyReqIdRef.get
  nextProxyReqIdRef.set (reqId + 1)
  let sPa := reqRing + 4096 + (h % 8).toUInt64 * 4096
  Hal.memzero sPa 4096
  Hal.wr64 (sPa + 0) reqId
  Hal.wr32 (sPa + 8) flags
  Hal.wr16 (sPa + 12) (httpMethodCode method)
  Hal.wr16 (sPa + 14) aidB.size.toUInt16
  Hal.wr16 (sPa + 16) urlB.size.toUInt16
  Hal.wr16 (sPa + 18) hdrB.size.toUInt16
  Hal.wr32 (sPa + 20) body.size.toUInt32
  Hal.wr32 (sPa + 24) 0
  Hal.wr32 (sPa + 28) 0
  let mut off : UInt64 := 32
  if aidB.size > 0 then Hal.writeBytes (sPa + off) aidB 0 aidB.size.toUInt32; off := off + aidB.size.toUInt64
  if urlB.size > 0 then Hal.writeBytes (sPa + off) urlB 0 urlB.size.toUInt32; off := off + urlB.size.toUInt64
  if hdrB.size > 0 then Hal.writeBytes (sPa + off) hdrB 0 hdrB.size.toUInt32; off := off + hdrB.size.toUInt64
  if body.size > 0 then Hal.writeBytes (sPa + off) body 0 body.size.toUInt32
  Hal.dcacheClean sPa 4096
  Hal.dmb
  Hal.wr32 (reqRing + 0x00) (h + 1)
  Hal.dmb
  Hal.dcacheCivac (reqRing + 0x00) 64

  -- Wake NetTls (VMID 2) and run synchronous pump iterations if registered
  let _ ← ServiceHvcs.onIpcNotifyHvc 0 2 1 reqId 0
  for _ in [:24] do
    Hal.pumpUsbKeepAlive
    if let some pumpFn ← httpProxyPumpHookRef.get then
      pumpFn
    Hal.dcacheCivac respRing 256
    let rh ← Hal.rd32 (respRing + 0x00)
    Hal.dmb
    let rt ← Hal.rd32 (respRing + 0x40)
    if rh != rt && rh - rt <= 8 then
      let rPa := respRing + 4096 + (rt % 8).toUInt64 * 4096
      Hal.dcacheCivac rPa 4096
      let outId ← Hal.rd64 (rPa + 0)
      let status16 ← Hal.rd16 (rPa + 12)
      let hdrLen := (← Hal.rd16 (rPa + 18)).toNat
      let bodyLen := (← Hal.rd32 (rPa + 20)).toNat
      let errCode ← Hal.rd32 (rPa + 24)
      Hal.dmb
      Hal.wr32 (respRing + 0x40) (rt + 1)
      Hal.dmb
      Hal.dcacheCivac (respRing + 0x40) 64
      if outId == reqId && errCode == 0 && 32 + hdrLen + bodyLen <= 4096 then
        let rHdrB ← if hdrLen > 0 then Hal.readBytes (rPa + 32) hdrLen.toUInt32
          else pure (ByteArray.emptyWithCapacity 0)
        let rBodyB ← if bodyLen > 0 then Hal.readBytes (rPa + 32 + hdrLen.toUInt64) bodyLen.toUInt32
          else pure (ByteArray.emptyWithCapacity 0)
        let rHdrs := parseKeyValHdrLines (String.fromUTF8? rHdrB |>.getD "")
        return some (status16, rHdrs, rBodyB)
      else
        return none
  return none

initialize capDnsRotRef : IO.Ref Nat ← IO.mkRef 0

private def parseHexChunkLen (b : @& ByteArray) (start stop : Nat) : Option Nat := Id.run do
  let mut p := start
  while p < stop && (b.get! p == 0x20 || b.get! p == 0x09) do
    p := p + 1
  let mut val : Nat := 0
  let mut digits : Nat := 0
  while p < stop do
    let c := b.get! p
    if c >= 0x30 && c <= 0x39 then
      val := val * 16 + (c - 0x30).toNat
      digits := digits + 1
      p := p + 1
    else if c >= 0x61 && c <= 0x66 then
      val := val * 16 + (c - 0x57).toNat
      digits := digits + 1
      p := p + 1
    else if c >= 0x41 && c <= 0x46 then
      val := val * 16 + (c - 0x37).toNat
      digits := digits + 1
      p := p + 1
    else if c == 0x3B || c == 0x20 || c == 0x09 then
      break
    else
      return none
  if digits == 0 then none else some val

private def decodeHttpChunked? (b : @& ByteArray) : Option ByteArray := Id.run do
  let mut pos : Nat := 0
  let mut out := ByteArray.emptyWithCapacity b.size
  while pos < b.size do
    let mut crlf : Option Nat := none
    for i in [pos:b.size] do
      if i + 1 < b.size && b.get! i == 13 && b.get! (i + 1) == 10 then
        crlf := some i
        break
    let some lineEnd := crlf | return none
    let some cLen := parseHexChunkLen b pos lineEnd | return none
    pos := lineEnd + 2
    if cLen == 0 then
      return some out
    if pos + cLen > b.size then
      return none
    for i in [:cLen] do
      out := out.push (b.get! (pos + i))
    pos := pos + cLen
    if pos + 2 <= b.size && b.get! pos == 13 && b.get! (pos + 1) == 10 then
      pos := pos + 2
  return some out

private def ensureLiveWifiOrFailoverLte (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  let w ← wRef.get
  if !w.active || w.dhcpIp == 0 then return false
  if ← WifiPcie.isAspmL1Enabled then
    let _ ← WifiPcie.setAspmL1 false
  if ← WifiBoot.checkAssocAlive wRef then
    return true
  WifiBoot.dropLinkForLteFailover sharedBase wRef
  Modem.bumpRouteEpoch
  return false

/-! ### Non-Blocking Keep-Alive Async HTTP/TLS 1.3 Engine (`http.start` / `http.poll` / `http.cancel`) -/

private def capTlsArenaPa : UInt64 := 0x84EA0000
private def capTlsRxPa    : UInt64 := 0x84EB0000
private def capTlsTxPa    : UInt64 := 0x84EB0800

/-- Phases:
    0 = idle (no socket)
    1 = dns
    2 = arp
    3 = tcp syn
    4 = plain http rx
    5 = tls 1.3 handshake + rx
    6 = warm idle keep-alive socket (ready for instant reuse within 30s)
    7 = qemu async pending (serviced on next loop tick) -/
private structure AsyncHttpJob where
  phase         : UInt8 := 0
  reqId         : UInt64 := 0
  appId         : String := ""
  method        : String := "GET"
  scheme        : String := "https"
  host          : String := ""
  path          : String := "/"
  port          : UInt16 := 443
  maxBytes      : Nat := 1_000_000
  headers       : List (String × String) := []
  bodyBytes     : ByteArray := ByteArray.emptyWithCapacity 0
  reqBytes      : ByteArray := ByteArray.emptyWithCapacity 0
  spkiPin       : ByteArray := ByteArray.emptyWithCapacity 0
  overrideIp    : UInt32 := 0
  dstIp         : UInt32 := 0
  dstMacHi      : UInt32 := 0
  dstMacLo      : UInt32 := 0
  myIp          : UInt32 := 0
  arpTgtIp      : UInt32 := 0
  dnsIp         : UInt32 := 0
  dnsTxId       : UInt16 := 0
  dnsPickIdx    : Nat := 0
  sport         : UInt16 := 0
  mySeq         : UInt32 := 0
  deadlineMs    : UInt64 := 0
  nextTxMs      : UInt64 := 0
  lastRxMs      : UInt64 := 0
  idleUntilMs   : UInt64 := 0
  routeEpoch    : UInt32 := 0
  usedWarm      : Bool := false
  retriedFresh  : Bool := false
  tlsRetryCnt   : UInt8 := 0
  startMs       : UInt64 := 0
  deriving Nonempty

private structure AsyncHttpDone where
  ready         : Bool := false
  notified      : Bool := false
  reqId         : UInt64 := 0
  appId         : String := ""
  ok            : Bool := false
  status        : UInt16 := 0
  headers       : List (String × String) := []
  body          : ByteArray := ByteArray.emptyWithCapacity 0
  errMsg        : String := ""
  maxBytes      : Nat := 1_000_000
  deriving Nonempty

private structure CachedDnsEntry where
  host       : String := ""
  ip         : UInt32 := 0
  routeEpoch : UInt32 := 0
  expiresMs  : UInt64 := 0
  deriving Nonempty

initialize asyncHttpJobRef     : IO.Ref AsyncHttpJob ← IO.mkRef {}
initialize asyncHttpDoneRef    : IO.Ref AsyncHttpDone ← IO.mkRef {}
initialize asyncHttpTlsAccRef  : IO.Ref Beeper.TlsRxAcc ← IO.mkRef { mySeq := 0, srvSeq := 0 }
initialize asyncHttpTcpAccRef  : IO.Ref Beeper.TcpRxAcc ← IO.mkRef { srvSeq := 0 }
initialize asyncHttpNextIdRef  : IO.Ref UInt64 ← IO.mkRef 1
initialize asyncHttpDnsCacheRef : IO.Ref CachedDnsEntry ← IO.mkRef {}
initialize asyncHttpWarmHitsRef : IO.Ref UInt32 ← IO.mkRef 0
initialize asyncHttpColdHitsRef : IO.Ref UInt32 ← IO.mkRef 0

def isAsyncHttpActive : BaseIO Bool := do
  let ph := (← asyncHttpJobRef.get).phase
  return ph != 0 && ph != 6

def asyncHttpReuseStats : BaseIO (UInt32 × UInt32) := do
  return (← asyncHttpWarmHitsRef.get, ← asyncHttpColdHitsRef.get)

private def wipeCapTlsSession : BaseIO Unit := do
  Tls13.setBufBases capTlsArenaPa capTlsRxPa capTlsTxPa
  let _ ← Tls13.tlsWipe
  Tls13.zeroRx 1536
  Tls13.zeroTx 1536
  Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase

private def closeAsyncSocket (sendFin : Bool) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  if sendFin && (j.phase == 4 || j.phase == 5 || j.phase == 6) && j.dstIp != 0 then
    if let some wRef := (← brokerRef.get).wRef? then
      if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
        let (mySeq, srvSeq) :=
          if j.scheme == "https" then
            let a := Id.run (pure ())
            let _ := a
            (j.mySeq, (0 : UInt32))
          else (j.mySeq, (0 : UInt32))
        let _ := (mySeq, srvSeq)
        let (sMy, sSrv) ←
          if j.scheme == "https" then do
            let a ← asyncHttpTlsAccRef.get
            pure (a.mySeq, a.srvSeq)
          else do
            let a ← asyncHttpTcpAccRef.get
            pure (j.mySeq, a.srvSeq)
        if sMy != 0 && sSrv != 0 then
          let finFrm := Beeper.buildIpv4TcpFrame j.dstMacHi j.dstMacLo myMacHi myMacLo myIp j.dstIp
            j.sport j.port sMy sSrv 0x11 32768 (ByteArray.emptyWithCapacity 0)
          let _ ← Modem.netTxEth wRef finFrm
  if j.scheme == "https" && (j.phase == 5 || j.phase == 6) then
    wipeCapTlsSession
  asyncHttpJobRef.set {}
  asyncHttpTlsAccRef.set { mySeq := 0, srvSeq := 0 }
  asyncHttpTcpAccRef.set { srvSeq := 0 }

/-- Cancels any in-flight async HTTP job and closes keep-alive socket on EL1 guest switch. -/
def resetAsyncHttpForGuestSwitch : BaseIO Unit := do
  closeAsyncSocket true
  asyncHttpDoneRef.set {}

private def formatHttpResultJVal (sharedBase : UInt64) (maxBytes : Nat)
    (httpSt : UInt16) (respHeaders : List (String × String)) (respBody : ByteArray)
    (withDoneFlag : Bool := false) : BaseIO JVal := do
  let donePair : List (String × JVal) := if withDoneFlag then [("done", .bool true)] else []
  if respBody.size > maxBytes then
    return .obj (donePair ++ [("error", .str "tooLarge")])
  for (hk, hv) in respHeaders do
    if asciiLowerStr hk == "date" then
      let _ ← anchorWallClockFromHttpDate hv
  let hdrObj := JVal.obj (respHeaders.map fun (k, v) => (k, JVal.str v))
  if respBody.size <= 4096 then
    let respObj := JVal.obj (donePair ++ [
      ("status", .num false httpSt.toUInt64),
      ("body", .str (bytesToHex respBody)),
      ("headers", hdrObj)
    ])
    if (renderBytes respObj).size + 64 > jsonSlotMax.toNat then
      return .obj (donePair ++ [("error", .str "tooLarge")])
    return respObj
  else if sharedBase != 0 && respBody.size <= capHttpBulkRespMax then
    let dstPa := sharedBase + capHttpBulkRespOff
    Hal.writeBytes dstPa respBody 0 respBody.size.toUInt32
    Hal.dcacheCivac dstPa respBody.size.toUInt64
    let respObj := JVal.obj (donePair ++ [
      ("status", .num false httpSt.toUInt64),
      ("body", .str ""),
      ("bodyShmOff", .num false capHttpBulkRespOff),
      ("bodyShmLen", .num false respBody.size.toUInt64),
      ("headers", hdrObj)
    ])
    if (renderBytes respObj).size + 64 > jsonSlotMax.toNat then
      return .obj (donePair ++ [("error", .str "tooLarge")])
    return respObj
  else
    return .obj (donePair ++ [("error", .str "tooLarge")])

private def completeAsyncHttpErr (reqId : UInt64) (appId errMsg : String) : BaseIO Unit := do
  closeAsyncSocket false
  asyncHttpDoneRef.set {
    ready := true, notified := false, reqId := reqId, appId := appId,
    ok := false, errMsg := errMsg }

private def launchAsyncHttpSyn (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo : UInt32) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | do
    completeAsyncHttpErr j.reqId j.appId "net-down"; return ()
  let sport ← Beeper.nextEphemPort
  let iss ← Drbg.nextUInt32 0x43415048 j.port.toUInt64
  let synFrm := Beeper.buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp j.dstIp
    sport j.port iss 0 0x02 32768 (ByteArray.emptyWithCapacity 0)
  let _ ← Modem.netTxEth wRef synFrm
  let now ← Hal.timeMs
  asyncHttpJobRef.set { j with
    phase := 3, dstMacHi := dstMacHi, dstMacLo := dstMacLo, myIp := myIp,
    sport := sport, mySeq := iss + 1, deadlineMs := now + 4000, nextTxMs := now + 750 }

private def launchAsyncHttpArpOrSyn (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let some (myIp, myMacHi, myMacLo, mask, _) ← Modem.netCfg wRef | do
    completeAsyncHttpErr j.reqId j.appId "net-down"; return ()
  let w0 ← wRef.get
  if !(w0.active && w0.dhcpIp != 0) then
    launchAsyncHttpSyn wRef 0x0200 0x00000001
    return ()
  let nextHop := if (j.dstIp &&& mask) == (myIp &&& mask) then j.dstIp else w0.gwIp
  if nextHop == w0.gwIp && (w0.gwMacHi != 0 || w0.gwMacLo != 0) then
    launchAsyncHttpSyn wRef w0.gwMacHi w0.gwMacLo
    return ()
  let arpFrm := Beeper.buildArpRequestFrame myMacHi myMacLo myIp nextHop
  let _ ← Modem.netTxEth wRef arpFrm
  let now ← Hal.timeMs
  asyncHttpJobRef.set { j with phase := 2, arpTgtIp := nextHop, deadlineMs := now + 2000, nextTxMs := now + 350 }

private def launchAsyncHttpDnsOrConnect (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  if j.overrideIp != 0 then
    asyncHttpJobRef.set { j with dstIp := j.overrideIp }
    launchAsyncHttpArpOrSyn wRef
    return ()
  let hostBytes := j.host.toUTF8
  if let some litIp := Beeper.parseIpv4Literal? hostBytes then
    asyncHttpJobRef.set { j with dstIp := litIp }
    launchAsyncHttpArpOrSyn wRef
    return ()
  let now ← Hal.timeMs
  let dc ← asyncHttpDnsCacheRef.get
  if dc.host == j.host && dc.ip != 0 && dc.routeEpoch == j.routeEpoch && now < dc.expiresMs && j.tlsRetryCnt == 0 then
    asyncHttpJobRef.set { j with dstIp := dc.ip }
    launchAsyncHttpArpOrSyn wRef
    return ()
  let some (myIp, myMacHi, myMacLo, _, dnsIp) ← Modem.netCfg wRef | do
    completeAsyncHttpErr j.reqId j.appId "net-down"; return ()
  let w0 ← wRef.get
  let effDns := if dnsIp != 0 then dnsIp else 0x01010101
  let (dMacHi, dMacLo) :=
    if !(w0.active && w0.dhcpIp != 0) then (0x0200, 0x00000001)
    else if w0.gwMacHi != 0 || w0.gwMacLo != 0 then (w0.gwMacHi, w0.gwMacLo)
    else (0xFFFF, 0xFFFFFFFF)
  let sport ← Beeper.nextEphemPort
  let txId : UInt16 := sport ^^^ 0x4348
  match Beeper.buildDnsQueryA txId hostBytes with
  | none => completeAsyncHttpErr j.reqId j.appId "dns"
  | some qPay =>
    let frm := Beeper.buildIpv4UdpFrame dMacHi dMacLo myMacHi myMacLo myIp effDns sport 53 qPay
    let _ ← Modem.netTxEth wRef frm
    asyncHttpJobRef.set { j with
      phase := 1, dnsTxId := txId, sport := sport, dnsIp := effDns,
      deadlineMs := now + 3800, nextTxMs := now + 750 }

private def retryFreshAsyncHttp (wRef : IO.Ref WifiKexec.WdevState) (jPrev : AsyncHttpJob) : BaseIO Unit := do
  if jPrev.scheme == "https" then
    wipeCapTlsSession
  let rot0 ← capDnsRotRef.get
  capDnsRotRef.set ((rot0 + 1) % 8)
  let nextPick := (jPrev.dnsPickIdx + 1) % 4
  asyncHttpTlsAccRef.set { mySeq := 0, srvSeq := 0 }
  asyncHttpTcpAccRef.set { srvSeq := 0 }
  asyncHttpJobRef.set { jPrev with
    phase := 0, dstIp := 0, sport := 0, mySeq := 0, usedWarm := false,
    retriedFresh := true, tlsRetryCnt := jPrev.tlsRetryCnt + 1, dnsPickIdx := nextPick }
  launchAsyncHttpDnsOrConnect wRef

private def logAsyncHttpDiag (reqId : UInt64) (usedWarm : Bool) (retryCnt : UInt8)
    (status : UInt16) (dtMs : UInt64) (ka chk : Bool) (rx : Nat) (err : String) : BaseIO Unit := do
  let st ← brokerRef.get
  if !st.isQemuVirt && st.scratchBase != 0 then
    Console.println st.scratchBase ("[EL2/HTTP] id=" ++ Nat.repr reqId.toNat ++
      " warm=" ++ (if usedWarm then "1" else "0") ++
      " r=" ++ Nat.repr retryCnt.toNat ++
      " st=" ++ Nat.repr status.toNat ++
      " ms=" ++ Nat.repr dtMs.toNat ++
      " ka=" ++ (if ka then "1" else "0") ++
      " chk=" ++ (if chk then "1" else "0") ++
      " rx=" ++ Nat.repr rx ++
      (if err != "" then " err=" ++ err else ""))

private def finishAsyncHttpResponse (wRef : IO.Ref WifiKexec.WdevState) (status : UInt16)
    (hdrEnd rxLen : Nat) (keepAliveOk : Bool) (errReason : String) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let now ← Hal.timeMs
  let dtMs := if j.startMs != 0 && now >= j.startMs then now - j.startMs else 0
  if status == 0 then
    logAsyncHttpDiag j.reqId j.usedWarm j.tlsRetryCnt 0 dtMs false false 0 errReason
    if (j.usedWarm && !j.retriedFresh) || (j.scheme == "https" && j.tlsRetryCnt < 2 && errReason != "tls-91") then
      let jCur ← asyncHttpJobRef.get
      retryFreshAsyncHttp wRef jCur
      return ()
    completeAsyncHttpErr j.reqId j.appId errReason
    return ()
  let st ← brokerRef.get
  let rxBufPa : UInt64 := if st.sharedBase != 0 then st.sharedBase + capHttpRxScratchOff else Beeper.hwRxBufPa
  let hdrBytes ← if hdrEnd > 0 then Hal.readBytes rxBufPa hdrEnd.toUInt32
    else pure (ByteArray.emptyWithCapacity 0)
  let hdrStr := String.fromUTF8? hdrBytes |>.getD ""
  let hdrs := parseRespHeaders hdrStr
  let isChunked := hdrs.any fun (hk, hv) =>
    asciiLowerStr hk == "transfer-encoding" && hasSubstr (asciiLowerStr hv) "chunked"
  let bodyLen := if hdrEnd > 0 && rxLen > hdrEnd then rxLen - hdrEnd else 0
  let takeRaw := if isChunked then bodyLen else (if bodyLen <= j.maxBytes then bodyLen else j.maxBytes + 1)
  let rawBody ← if takeRaw > 0 then Hal.readBytes (rxBufPa + hdrEnd.toUInt64) takeRaw.toUInt32
    else pure (ByteArray.emptyWithCapacity 0)
  let bBytes := if isChunked then (decodeHttpChunked? rawBody).getD rawBody else rawBody
  logAsyncHttpDiag j.reqId j.usedWarm j.tlsRetryCnt status dtMs keepAliveOk isChunked bBytes.size ""
  if keepAliveOk then
    asyncHttpJobRef.modify fun cur => { cur with phase := 6, idleUntilMs := now + 30000, lastRxMs := now }
  else
    closeAsyncSocket false
  asyncHttpDoneRef.set {
    ready := true, notified := false, reqId := j.reqId, appId := j.appId,
    ok := true, status := status, headers := hdrs, body := bBytes, maxBytes := j.maxBytes }

private def onRxEthIdle (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let some seg := Beeper.parseTcpSegmentMeta eth j.dstIp j.myIp j.port j.sport | return ()
  if seg.len > 0 && j.scheme == "https" then
    -- Consume post-handshake TLS 1.3 NewSessionTicket / close_notify alerts while idle so
    -- TCP srvSeq and TLS 1.3 record sequence counters stay 100% synchronized for warm reuse!
    Tls13.setBufBases capTlsArenaPa capTlsRxPa capTlsTxPa
    let acc0 ← asyncHttpTlsAccRef.get
    let accPre := { acc0 with rxLen := 0, hdrEnd := 0, status := 0, done := false, tlsErr := 0 }
    let (_, acc') ← Beeper.handleTlsRxSegment wRef j.dstMacHi j.dstMacLo j.dstIp j.sport j.port
      (ByteArray.emptyWithCapacity 0) Beeper.hwRxBufPa 0 accPre seg eth
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    asyncHttpTlsAccRef.set acc'
    if acc'.peerFin || acc'.tlsErr != 0 then
      closeAsyncSocket false
    return ()
  if (seg.flags &&& 0x05) != 0 then
    if (seg.flags &&& 0x01) != 0 then
      if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
        let (sMy, sSrv) ←
          if j.scheme == "https" then do
            let a ← asyncHttpTlsAccRef.get
            pure (a.mySeq, a.srvSeq)
          else do
            let a ← asyncHttpTcpAccRef.get
            pure (j.mySeq, a.srvSeq)
        let finAck := Beeper.buildIpv4TcpFrame j.dstMacHi j.dstMacLo myMacHi myMacLo myIp j.dstIp
          j.sport j.port sMy (sSrv + 1) 0x11 32768 (ByteArray.emptyWithCapacity 0)
        let _ ← Modem.netTxEth wRef finAck
    closeAsyncSocket false

private def onRxEthDns (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) (now : UInt64) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let some (myIp, _, _, _, _) ← Modem.netCfg wRef | return ()
  if let some ip := Beeper.parseUdpDnsReplyFor eth j.dnsIp myIp j.sport j.dnsTxId j.dnsPickIdx then
    asyncHttpDnsCacheRef.set { host := j.host, ip := ip, routeEpoch := j.routeEpoch, expiresMs := now + 120000 }
    asyncHttpJobRef.modify fun cur => { cur with dstIp := ip }
    launchAsyncHttpArpOrSyn wRef

private def onRxEthArp (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  if let some (mHi, mLo) := Beeper.parseArpReplyFor eth j.arpTgtIp then
    launchAsyncHttpSyn wRef mHi mLo

private def onRxEthSyn (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) (now : UInt64) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let some seg := Beeper.parseTcpSegmentMeta eth j.dstIp j.myIp j.port j.sport | return ()
  if (seg.flags &&& 0x04) != 0 then
    finishAsyncHttpResponse wRef 0 0 0 false "tcp-rst"
    return ()
  if (seg.flags &&& 0x12) != 0x12 || seg.ack != j.mySeq then return ()
  let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return ()
  let srvSeq0 := seg.seq + 1
  let ackFrm := Beeper.buildIpv4TcpFrame j.dstMacHi j.dstMacLo myMacHi myMacLo j.myIp j.dstIp
    j.sport j.port j.mySeq srvSeq0 0x10 32768 (ByteArray.emptyWithCapacity 0)
  let _ ← Modem.netTxEth wRef ackFrm
  let st ← brokerRef.get
  let rxBufPa : UInt64 := if st.sharedBase != 0 then st.sharedBase + capHttpRxScratchOff else Beeper.hwRxBufPa
  Hal.memzero rxBufPa 4096
  if j.scheme == "https" then
    Tls13.setBufBases capTlsArenaPa capTlsRxPa capTlsTxPa
    let _ ← Tls13.tlsInit 0
    Tls13.writeRxBytes 0 j.spkiPin
    let sp ← Tls13.tlsSetPinRx
    Tls13.zeroRx 64
    if sp == 0 then
      wipeCapTlsSession
      completeAsyncHttpErr j.reqId j.appId "tls-91"
      return ()
    let hostB := j.host.toUTF8
    Tls13.zeroRx 192
    Tls13.writeRxBytes 0 hostB
    let w1 ← wRef.get
    Beeper.fillTlsEntropy j.sport.toUInt32 (j.mySeq - 1) w1.devKey
    let chLen := (← Tls13.tlsBuildClientHelloRx hostB.size.toUInt32).toNat
    Tls13.zeroRx 192
    if chLen == 0 then
      wipeCapTlsSession
      completeAsyncHttpErr j.reqId j.appId "tls-92"
      return ()
    let chBytes ← Tls13.readTxBytes chLen
    Tls13.zeroTx chLen
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    let mySeq1 ← Beeper.sendTcpDataChunked wRef j.dstMacHi j.dstMacLo myMacHi myMacLo j.myIp j.dstIp
      j.sport j.port j.mySeq srvSeq0 chBytes
    asyncHttpTlsAccRef.set { mySeq := mySeq1, srvSeq := srvSeq0 }
    asyncHttpJobRef.modify fun cur => { cur with phase := 5, mySeq := mySeq1, deadlineMs := now + 14000, lastRxMs := now }
  else
    let mySeq1 ← Beeper.sendTcpDataChunked wRef j.dstMacHi j.dstMacLo myMacHi myMacLo j.myIp j.dstIp
      j.sport j.port j.mySeq srvSeq0 j.reqBytes
    asyncHttpTcpAccRef.set { srvSeq := srvSeq0 }
    asyncHttpJobRef.modify fun cur => { cur with phase := 4, mySeq := mySeq1, deadlineMs := now + 8000, lastRxMs := now }

private def onRxEthHttp (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) (now : UInt64) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let some seg := Beeper.parseTcpSegmentMeta eth j.dstIp j.myIp j.port j.sport | return ()
  let st ← brokerRef.get
  let rxBufPa : UInt64 := if st.sharedBase != 0 then st.sharedBase + capHttpRxScratchOff else Beeper.hwRxBufPa
  let rxBufCap : Nat := if st.sharedBase != 0 then capHttpRxScratchCap else Beeper.hwRxBufCap
  let acc0 ← asyncHttpTcpAccRef.get
  let (rxOk, acc') ← Beeper.handleHttpRxSegment wRef j.dstMacHi j.dstMacLo j.dstIp j.sport j.port j.mySeq rxBufPa rxBufCap acc0 seg eth
  asyncHttpTcpAccRef.set acc'
  if acc'.done then
    let kaOk := !acc'.peerFin && !acc'.connClose && (acc'.hasCl || acc'.isChunked || acc'.status == 204 || acc'.status == 304)
    finishAsyncHttpResponse wRef acc'.status acc'.hdrEnd acc'.rxLen kaOk "http-0"
  else if rxOk then
    asyncHttpJobRef.modify fun cur => { cur with lastRxMs := now }

private def onRxEthTls (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) (now : UInt64) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let some seg := Beeper.parseTcpSegmentMeta eth j.dstIp j.myIp j.port j.sport | return ()
  let st ← brokerRef.get
  let rxBufPa : UInt64 := if st.sharedBase != 0 then st.sharedBase + capHttpRxScratchOff else Beeper.hwRxBufPa
  let rxBufCap : Nat := if st.sharedBase != 0 then capHttpRxScratchCap else Beeper.hwRxBufCap
  Tls13.setBufBases capTlsArenaPa capTlsRxPa capTlsTxPa
  let acc0 ← asyncHttpTlsAccRef.get
  let (rxOk, acc') ← Beeper.handleTlsRxSegment wRef j.dstMacHi j.dstMacLo j.dstIp j.sport j.port j.reqBytes rxBufPa rxBufCap acc0 seg eth
  Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
  asyncHttpTlsAccRef.set acc'
  if acc'.done then
    let kaOk := acc'.tlsErr == 0 && !acc'.peerFin && !acc'.connClose &&
      (acc'.hasCl || acc'.isChunked || acc'.status == 204 || acc'.status == 304)
    let errStr := "tls-" ++ Nat.repr acc'.tlsErr.toNat
    finishAsyncHttpResponse wRef (if acc'.tlsErr == 0 then acc'.status else 0) acc'.hdrEnd acc'.rxLen kaOk errStr
  else if rxOk then
    asyncHttpJobRef.modify fun cur => { cur with lastRxMs := now }

/-- Feeds received Ethernet frames (Wi-Fi or LTE `rmnet0`) into `CapBroker`'s non-blocking async HTTP/TLS engine. -/
def onRxEth (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Unit := do
  let phase := (← asyncHttpJobRef.get).phase
  if phase == 0 || phase == 7 then return ()
  let now ← Hal.timeMs
  if phase == 6 then onRxEthIdle wRef eth
  else if phase == 1 then onRxEthDns wRef eth now
  else if phase == 2 then onRxEthArp wRef eth
  else if phase == 3 then onRxEthSyn wRef eth now
  else if phase == 4 then onRxEthHttp wRef eth now
  else if phase == 5 then onRxEthTls wRef eth now

private def tickAsyncQemuPending : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let st ← brokerRef.get
  let resp? : Option (UInt16 × List (String × String) × ByteArray) ←
    match st.mockHttpFn? with
    | some mockFn => mockFn {
        scheme := j.scheme, host := j.host, port := j.port, path := j.path,
        headers := j.headers, body := j.bodyBytes }
    | none =>
      let bridgeOn ← qemuHttpBridgeRef.get
      let bridgeSc ← qemuHttpScratchRef.get
      if bridgeOn && bridgeSc != 0 then
        callQemuHttpBridge bridgeSc st.sharedBase j.method j.scheme j.host j.path j.port j.headers j.bodyBytes
      else
        let hdrs := [("Date", "Fri, 18 Dec 2026 12:30:00 GMT")]
        if hasSubstr j.path "/fees/recommended" then
          pure (some (200, hdrs, "{\"fastestFee\":2,\"halfHourFee\":1,\"hourFee\":1,\"economyFee\":1,\"minimumFee\":1}".toUTF8))
        else if hasSubstr j.path "/blocks/tip/height" then
          pure (some (200, hdrs, "210000".toUTF8))
        else if hasSubstr j.path "/utxo" then
          pure (some (200, hdrs, "[]".toUTF8))
        else if hasSubstr j.path "/address/" then
          pure (some (200, hdrs, "{\"chain_stats\":{\"funded_txo_count\":0,\"funded_txo_sum\":0,\"spent_txo_count\":0,\"spent_txo_sum\":0},\"mempool_stats\":{\"funded_txo_count\":0,\"funded_txo_sum\":0,\"spent_txo_count\":0,\"spent_txo_sum\":0}}".toUTF8))
        else
          pure (some (200, hdrs, "{\"ok\":true,\"qemuSim\":true}".toUTF8))
  let reqId := j.reqId
  let appId := j.appId
  let maxBytes := j.maxBytes
  asyncHttpJobRef.set {}
  match resp? with
  | some (hst, rhdrs, rbody) =>
    asyncHttpDoneRef.set {
      ready := true, notified := false, reqId := reqId, appId := appId,
      ok := true, status := hst, headers := rhdrs, body := rbody, maxBytes := maxBytes }
  | none =>
    asyncHttpDoneRef.set {
      ready := true, notified := false, reqId := reqId, appId := appId,
      ok := false, errMsg := "response" }

private def tickAsyncDns (wRef : IO.Ref WifiKexec.WdevState) (nowMs : UInt64) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  if nowMs >= j.deadlineMs then
    completeAsyncHttpErr j.reqId j.appId "dns"
  else if nowMs >= j.nextTxMs then
    if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
      let w0 ← wRef.get
      let (dMacHi, dMacLo) :=
        if !(w0.active && w0.dhcpIp != 0) then (0x0200, 0x00000001)
        else if w0.gwMacHi != 0 || w0.gwMacLo != 0 then (w0.gwMacHi, w0.gwMacLo)
        else (0xFFFF, 0xFFFFFFFF)
      if let some qPay := Beeper.buildDnsQueryA j.dnsTxId j.host.toUTF8 then
        let frm := Beeper.buildIpv4UdpFrame dMacHi dMacLo myMacHi myMacLo myIp j.dnsIp j.sport 53 qPay
        let _ ← Modem.netTxEth wRef frm
    asyncHttpJobRef.modify fun cur => { cur with nextTxMs := nowMs + 750 }

private def tickAsyncArp (wRef : IO.Ref WifiKexec.WdevState) (nowMs : UInt64) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  if nowMs >= j.deadlineMs then
    completeAsyncHttpErr j.reqId j.appId "arp"
  else if nowMs >= j.nextTxMs then
    if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
      let arpFrm := Beeper.buildArpRequestFrame myMacHi myMacLo myIp j.arpTgtIp
      let _ ← Modem.netTxEth wRef arpFrm
    asyncHttpJobRef.modify fun cur => { cur with nextTxMs := nowMs + 350 }

private def tickAsyncSyn (wRef : IO.Ref WifiKexec.WdevState) (nowMs : UInt64) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  if nowMs >= j.deadlineMs then
    finishAsyncHttpResponse wRef 0 0 0 false "syn-tmo"
  else if nowMs >= j.nextTxMs then
    if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
      let synFrm := Beeper.buildIpv4TcpFrame j.dstMacHi j.dstMacLo myMacHi myMacLo myIp j.dstIp
        j.sport j.port (j.mySeq - 1) 0 0x02 32768 (ByteArray.emptyWithCapacity 0)
      let _ ← Modem.netTxEth wRef synFrm
    asyncHttpJobRef.modify fun cur => { cur with nextTxMs := nowMs + 750 }

private def tickAsyncTls (wRef : IO.Ref WifiKexec.WdevState) (nowMs : UInt64) : BaseIO Unit := do
  let j ← asyncHttpJobRef.get
  let acc ← asyncHttpTlsAccRef.get
  let needRetx := acc.unackedData.size > 0 && acc.lastTxMs != 0 && nowMs >= acc.lastTxMs + 700 && acc.retxCnt < 5
  if needRetx then
    let uSeq := acc.unackedSeq
    let sSeq := acc.srvSeq
    let uData := acc.unackedData
    if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
      let _ ← Beeper.sendTcpDataChunked wRef j.dstMacHi j.dstMacLo myMacHi myMacLo myIp j.dstIp
        j.sport j.port uSeq sSeq uData
    asyncHttpTlsAccRef.modify fun cur => { cur with lastTxMs := nowMs, retxCnt := cur.retxCnt + 1 }
  let acc2 ← asyncHttpTlsAccRef.get
  if nowMs >= j.deadlineMs || (acc2.hdrEnd > 0 && acc2.rxLen > acc2.hdrEnd && nowMs >= j.lastRxMs + 2500) then
    finishAsyncHttpResponse wRef (if acc2.tlsErr == 0 then acc2.status else 0) acc2.hdrEnd acc2.rxLen false "tls-tmo"

private def tickAsyncHw (wRef : IO.Ref WifiKexec.WdevState) (nowMs : UInt64) : BaseIO Unit := do
  let curEpoch ← Modem.refreshRouteEpoch wRef
  let j ← asyncHttpJobRef.get
  let phase := j.phase
  if phase == 6 then
    if nowMs >= j.idleUntilMs || curEpoch != j.routeEpoch then
      closeAsyncSocket (curEpoch == j.routeEpoch)
  else if phase >= 1 && phase <= 5 then
    if curEpoch != j.routeEpoch then
      let jCur ← asyncHttpJobRef.get
      retryFreshAsyncHttp wRef { jCur with routeEpoch := curEpoch }
    else if phase == 1 then tickAsyncDns wRef nowMs
    else if phase == 2 then tickAsyncArp wRef nowMs
    else if phase == 3 then tickAsyncSyn wRef nowMs
    else if phase == 4 then
      let acc ← asyncHttpTcpAccRef.get
      if nowMs >= j.deadlineMs || (acc.rxLen > 0 && nowMs >= j.lastRxMs + 1500) then
        finishAsyncHttpResponse wRef acc.status acc.hdrEnd acc.rxLen false "http-tmo"
    else if phase == 5 then tickAsyncTls wRef nowMs

/-- Steps async HTTP/TLS timers, keep-alive expiry, route-change invalidation, and QEMU bridge dispatch.
    Returns `some reqId` once when a response is ready for EL1 `evType = 5` notification. -/
def tickAsyncHttp (wRef? : Option (IO.Ref WifiKexec.WdevState)) (nowMs : UInt64) : BaseIO (Option UInt64) := do
  let phase := (← asyncHttpJobRef.get).phase
  if phase == 7 then
    tickAsyncQemuPending
  else if let some wRef := wRef? then
    tickAsyncHw wRef nowMs
  let d ← asyncHttpDoneRef.get
  if d.ready && !d.notified then
    asyncHttpDoneRef.modify fun cur => { cur with notified := true }
    return some d.reqId
  return none

private def handleHttpPollCap (appId : String) (args : JVal) : BaseIO JVal := do
  let reqId := (args.fieldUInt64? "reqId").getD 0
  let d ← asyncHttpDoneRef.get
  if d.ready && d.appId == appId && (reqId == 0 || d.reqId == reqId) then
    asyncHttpDoneRef.set {}
    if !d.ok then
      return .obj [("done", .bool true), ("reqId", .num false d.reqId), ("error", .str d.errMsg)]
    let st ← brokerRef.get
    return ← formatHttpResultJVal st.sharedBase d.maxBytes d.status d.headers d.body true
  let j ← asyncHttpJobRef.get
  if j.phase != 0 && j.phase != 6 && j.appId == appId && (reqId == 0 || j.reqId == reqId) then
    return .obj [("done", .bool false), ("pending", .bool true), ("reqId", .num false j.reqId)]
  return .obj [("done", .bool true), ("error", .str "not-found")]

private def handleHttpCancelCap (appId : String) : BaseIO JVal := do
  let j ← asyncHttpJobRef.get
  if j.appId == appId || j.phase != 0 then
    closeAsyncSocket true
  let d ← asyncHttpDoneRef.get
  if d.appId == appId then
    asyncHttpDoneRef.set {}
  return .obj [("ok", .bool true)]

private def tryReuseWarmAsyncSocket (wRef : IO.Ref WifiKexec.WdevState) (sharedBase reqId : UInt64)
    (curEpoch : UInt32) (now : UInt64)
    (appId method : String) (uEff : ParsedHttpUrl) (maxBytes : Nat)
    (finalHeaders : List (String × String)) (bodyBytes reqBytes : ByteArray) : BaseIO Bool := do
  let prev ← asyncHttpJobRef.get
  if !(prev.phase == 6 && prev.appId == appId && prev.scheme == uEff.scheme &&
       prev.host == uEff.host && prev.port == uEff.port && prev.routeEpoch == curEpoch &&
       now < prev.idleUntilMs && prev.dstIp != 0) then
    return false
  let rxBufPa : UInt64 := if sharedBase != 0 then sharedBase + capHttpRxScratchOff else Beeper.hwRxBufPa
  Hal.memzero rxBufPa 4096
  if uEff.scheme == "https" then
    Tls13.setBufBases capTlsArenaPa capTlsRxPa capTlsTxPa
    let acc0 ← asyncHttpTlsAccRef.get
    let (sentOk, acc1) ← Beeper.sendTlsAppDataKeepAlive wRef prev.dstMacHi prev.dstMacLo prev.dstIp
      prev.sport prev.port reqBytes acc0
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    if !sentOk then return false
    asyncHttpTlsAccRef.set acc1
    asyncHttpJobRef.modify fun cur => { cur with
      phase := 5, reqId := reqId, method := method, path := uEff.path,
      maxBytes := maxBytes, headers := finalHeaders, bodyBytes := bodyBytes,
      reqBytes := reqBytes, mySeq := acc1.mySeq, startMs := now,
      deadlineMs := now + 12000, lastRxMs := now, usedWarm := true, retriedFresh := false, tlsRetryCnt := 0 }
    asyncHttpWarmHitsRef.set ((← asyncHttpWarmHitsRef.get) + 1)
    return true
  else
    let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return false
    let acc0 ← asyncHttpTcpAccRef.get
    let mySeq1 ← Beeper.sendTcpDataChunked wRef prev.dstMacHi prev.dstMacLo myMacHi myMacLo myIp prev.dstIp
      prev.sport prev.port prev.mySeq acc0.srvSeq reqBytes
    asyncHttpTcpAccRef.set { srvSeq := acc0.srvSeq }
    asyncHttpJobRef.modify fun cur => { cur with
      phase := 4, reqId := reqId, method := method, path := uEff.path,
      maxBytes := maxBytes, headers := finalHeaders, bodyBytes := bodyBytes,
      reqBytes := reqBytes, mySeq := mySeq1,
      deadlineMs := now + 8000, lastRxMs := now, usedWarm := true, retriedFresh := false, tlsRetryCnt := 0 }
    asyncHttpWarmHitsRef.set ((← asyncHttpWarmHitsRef.get) + 1)
    return true

private def startColdAsyncSocket (wRef : IO.Ref WifiKexec.WdevState) (reqId : UInt64) (curEpoch : UInt32)
    (appId method : String) (uEff : ParsedHttpUrl) (maxBytes : Nat)
    (finalHeaders : List (String × String)) (bodyBytes reqBytes spkiPin : ByteArray)
    (overrideIp : UInt32) : BaseIO JVal := do
  if (← asyncHttpJobRef.get).phase != 0 then
    closeAsyncSocket true
  asyncHttpColdHitsRef.set ((← asyncHttpColdHitsRef.get) + 1)
  let rot0 ← capDnsRotRef.get
  capDnsRotRef.set ((rot0 + 1) % 8)
  let nowStart ← Hal.timeMs
  asyncHttpJobRef.set {
    phase := 0, reqId := reqId, appId := appId, method := method,
    scheme := uEff.scheme, host := uEff.host, path := uEff.path, port := uEff.port,
    maxBytes := maxBytes, headers := finalHeaders, bodyBytes := bodyBytes,
    reqBytes := reqBytes, spkiPin := spkiPin, overrideIp := overrideIp,
    routeEpoch := curEpoch, dnsPickIdx := rot0 % 4, usedWarm := false, retriedFresh := false, tlsRetryCnt := 0, startMs := nowStart }
  launchAsyncHttpDnsOrConnect wRef
  if (← asyncHttpJobRef.get).phase == 0 then
    let d ← asyncHttpDoneRef.get
    return .obj [("error", .str (if d.errMsg != "" then d.errMsg else "start-failed"))]
  return .obj [("ok", .bool true), ("reqId", .num false reqId), ("warm", .bool false)]

private def handleHttpStartCap (appId : String) (args : JVal) : BaseIO JVal := do
  let some url := args.fieldStr? "url" | return .obj [("error", .str "bad-url")]
  let some u := parseHttpUrl? url | return .obj [("error", .str "bad-url")]
  let maxBytes : Nat := match args.fieldSigned? "maxBytes" with
    | some (true, _) => 0
    | some (false, m) => if m.toNat == 0 then 1_000_000 else m.toNat
    | none => 1_000_000
  if maxBytes == 0 then return .obj [("error", .str "bad-size")]
  let method : String := (args.fieldStr? "method").getD "GET"
  if !(method == "GET" || method == "POST" || method == "PUT" || method == "PATCH" || method == "DELETE") then
    return .obj [("error", .str "bad-method")]
  let rawHeaders : List (String × String) ← match args.field? "headers" with
    | none | some .null => pure []
    | some (.obj kv) => do
      let mut hs : List (String × String) := []
      for (k, v) in kv do
        match v.asStr? with
        | some sv =>
          if hasCtrlNewline k || hasCtrlNewline sv then
            return .obj [("error", .str "bad-headers")]
          hs := hs ++ [(k, sv)]
        | none => return .obj [("error", .str "bad-headers")]
      pure hs
    | some _ => return .obj [("error", .str "bad-headers")]
  let st ← brokerRef.get
  let bodyBytes : ByteArray ← match args.fieldSigned? "bodyShmLen" with
    | some (false, shmLenU) =>
      if shmLenU == 0 then pure (ByteArray.emptyWithCapacity 0)
      else if args.fieldSigned? "bodyShmOff" == some (false, capHttpBulkReqOff) &&
              shmLenU.toNat <= capHttpBulkReqMax && st.sharedBase != 0 then
        Hal.dcacheCivac (st.sharedBase + capHttpBulkReqOff) shmLenU
        Hal.readBytes (st.sharedBase + capHttpBulkReqOff) shmLenU.toUInt32
      else return .obj [("error", .str "bad-body")]
    | some (true, _) => return .obj [("error", .str "bad-body")]
    | none =>
      match args.field? "body" with
      | none | some .null => pure (ByteArray.emptyWithCapacity 0)
      | some (.str bHex) =>
        match hexToBytes? bHex with
        | some bs =>
          if bs.size > 1_048_576 then return .obj [("error", .str "bad-body")]
          pure bs
        | none => return .obj [("error", .str "bad-body")]
      | some _ => return .obj [("error", .str "bad-body")]
  let pol := findPolicy st.policies appId
  let uEff : ParsedHttpUrl :=
    if appId == "com.btcswift.app" && u.host == defaultMempoolHost then
      match pol.httpOrigins.find? (fun o => asciiLowerStr o.host != defaultMempoolHost && o.spkiPinSha256.size == 32) with
      | some custom => { u with scheme := custom.scheme, host := asciiLowerStr custom.host, port := custom.port }
      | none => u
    else u
  let some origPol := matchOriginPolicy pol uEff
    | return errJson "origin-denied" "denied" s!"origin {uEff.scheme}://{uEff.host}:{uEff.port} not pinned for {appId}"
  if uEff.scheme == "https" && origPol.spkiPinSha256.size != 32 then
    return errJson "origin-denied" "denied" "missing 32-byte SPKI pin"
  let sanitizedHeaders := rawHeaders.filter fun (k, _) =>
    let kl := asciiLowerStr k
    kl != "cf-access-client-id" && kl != "cf-access-client-secret"
  let mut finalHeaders := sanitizedHeaders
  if origPol.injectCfAccess then
    match ← getAppCfAccessCreds appId with
    | some (cid, csec) =>
      finalHeaders := finalHeaders ++ [("CF-Access-Client-Id", cid), ("CF-Access-Client-Secret", csec)]
    | none =>
      return errJson "cf-access-missing" "denied" s!"EL2 CF-Access credentials not provisioned for {appId}"

  let reqId ← asyncHttpNextIdRef.get
  asyncHttpNextIdRef.set (reqId + 1)
  asyncHttpDoneRef.set {}

  if st.isQemuVirt || st.mockHttpFn?.isSome then
    asyncHttpJobRef.set {
      phase := 7, reqId := reqId, appId := appId, method := method,
      scheme := uEff.scheme, host := uEff.host, path := uEff.path, port := uEff.port,
      maxBytes := maxBytes, headers := finalHeaders, bodyBytes := bodyBytes }
    return .obj [("ok", .bool true), ("reqId", .num false reqId), ("warm", .bool false)]

  let some wRef := st.wRef? | return .obj [("error", .str "no-net")]
  if !(← Modem.isNetReady wRef) then
    return .obj [("error", .str "net-down")]
  let reqBytes := serializeHttpRequestEx method uEff.path uEff.host finalHeaders bodyBytes true
  if reqBytes.size == 0 || reqBytes.size > 65536 then
    return .obj [("error", .str "req-size")]

  let wCur ← wRef.get
  if wCur.active && wCur.dhcpIp != 0 then
    if (← WifiBoot.getPowerSaveMode) != 0 then
      let _ ← WifiBoot.setPowerSave wRef 0
  else if ← Modem.isRmnetReady then
    if ← ModemPcie.isAspmL1Enabled then
      let _ ← ModemPcie.setAspmL1 false

  let curEpoch ← Modem.refreshRouteEpoch wRef
  let now ← Hal.timeMs
  if ← tryReuseWarmAsyncSocket wRef st.sharedBase reqId curEpoch now appId method uEff maxBytes finalHeaders bodyBytes reqBytes then
    return .obj [("ok", .bool true), ("reqId", .num false reqId), ("warm", .bool true)]
  startColdAsyncSocket wRef reqId curEpoch appId method uEff maxBytes finalHeaders bodyBytes reqBytes origPol.spkiPinSha256 origPol.overrideIp

private def handleHttpCap (appId cap : String) (args : JVal) : BaseIO JVal := do
  if cap == "http.start" then return ← handleHttpStartCap appId args
  if cap == "http.poll" then return ← handleHttpPollCap appId args
  if cap == "http.cancel" then return ← handleHttpCancelCap appId
  let some url := args.fieldStr? "url" | return .obj [("error", .str "bad-url")]
  let some u := parseHttpUrl? url | return .obj [("error", .str "bad-url")]
  let maxBytes : Nat := match args.fieldSigned? "maxBytes" with
    | some (true, _) => 0
    | some (false, m) => if m.toNat == 0 then 1_000_000 else m.toNat
    | none => 1_000_000
  if maxBytes == 0 then return .obj [("error", .str "bad-size")]
  let method : String :=
    if cap == "http.get" then "GET"
    else (args.fieldStr? "method").getD "GET"
  if !(method == "GET" || method == "POST" || method == "PUT" || method == "PATCH" || method == "DELETE") then
    return .obj [("error", .str "bad-method")]
  let rawHeaders : List (String × String) ← match args.field? "headers" with
    | none | some .null => pure []
    | some (.obj kv) => do
      let mut hs : List (String × String) := []
      for (k, v) in kv do
        match v.asStr? with
        | some sv =>
          if hasCtrlNewline k || hasCtrlNewline sv then
            return .obj [("error", .str "bad-headers")]
          hs := hs ++ [(k, sv)]
        | none => return .obj [("error", .str "bad-headers")]
      pure hs
    | some _ => return .obj [("error", .str "bad-headers")]
  let st ← brokerRef.get
  let bodyBytes : ByteArray ← match args.fieldSigned? "bodyShmLen" with
    | some (false, shmLenU) =>
      if shmLenU == 0 then
        pure (ByteArray.emptyWithCapacity 0)
      else if args.fieldSigned? "bodyShmOff" == some (false, capHttpBulkReqOff) &&
              shmLenU.toNat <= capHttpBulkReqMax && st.sharedBase != 0 then
        Hal.dcacheCivac (st.sharedBase + capHttpBulkReqOff) shmLenU
        Hal.readBytes (st.sharedBase + capHttpBulkReqOff) shmLenU.toUInt32
      else
        return .obj [("error", .str "bad-body")]
    | some (true, _) => return .obj [("error", .str "bad-body")]
    | none =>
      match args.field? "body" with
      | none | some .null => pure (ByteArray.emptyWithCapacity 0)
      | some (.str bHex) =>
        match hexToBytes? bHex with
        | some bs =>
          if bs.size > 1_048_576 then return .obj [("error", .str "bad-body")]
          pure bs
        | none => return .obj [("error", .str "bad-body")]
      | some _ => return .obj [("error", .str "bad-body")]
  let pol := findPolicy st.policies appId
  let uEff : ParsedHttpUrl :=
    if appId == "com.btcswift.app" && u.host == defaultMempoolHost then
      match pol.httpOrigins.find? (fun o => asciiLowerStr o.host != defaultMempoolHost && o.spkiPinSha256.size == 32) with
      | some custom => { u with scheme := custom.scheme, host := asciiLowerStr custom.host, port := custom.port }
      | none => u
    else u
  let some origPol := matchOriginPolicy pol uEff
    | return errJson "origin-denied" "denied" s!"origin {uEff.scheme}://{uEff.host}:{uEff.port} not pinned for {appId}"
  if uEff.scheme == "https" && origPol.spkiPinSha256.size != 32 then
    return errJson "origin-denied" "denied" "missing 32-byte SPKI pin"

  -- Strip caller-spoofed CF-Access headers and inject EL2 VaultStore secrets when enabled
  let sanitizedHeaders := rawHeaders.filter fun (k, _) =>
    let kl := asciiLowerStr k
    kl != "cf-access-client-id" && kl != "cf-access-client-secret"
  let mut finalHeaders := sanitizedHeaders
  if origPol.injectCfAccess then
    match ← getAppCfAccessCreds appId with
    | some (cid, csec) =>
      finalHeaders := finalHeaders ++ [("CF-Access-Client-Id", cid), ("CF-Access-Client-Secret", csec)]
    | none =>
      return errJson "cf-access-missing" "denied" s!"EL2 CF-Access credentials not provisioned for {appId}"

  -- Use mock HTTP transport when installed (unit tests), else NetTls VMID 2 proxy (when cutover enabled) or BCM4390/Modem + Tls13
  Hal.pumpUsbKeepAlive
  let mut failReason := "response"
  let resp? : Option (UInt16 × List (String × String) × ByteArray) ←
    match st.mockHttpFn? with
    | some mockFn => mockFn {
        scheme := uEff.scheme
        host := uEff.host
        port := uEff.port
        path := uEff.path
        headers := finalHeaders
        body := bodyBytes
      }
    | none =>
      if st.isQemuVirt then
        let bridgeOn ← qemuHttpBridgeRef.get
        let bridgeSc ← qemuHttpScratchRef.get
        if bridgeOn && bridgeSc != 0 then
          callQemuHttpBridge bridgeSc st.sharedBase method uEff.scheme uEff.host uEff.path uEff.port finalHeaders bodyBytes
        else
          let hdrs := [("Date", "Fri, 18 Dec 2026 12:30:00 GMT")]
          let p := uEff.path
          if hasSubstr p "/fees/recommended" then
            pure (some (200, hdrs, "{\"fastestFee\":2,\"halfHourFee\":1,\"hourFee\":1,\"economyFee\":1,\"minimumFee\":1}".toUTF8))
          else if hasSubstr p "/blocks/tip/height" then
            pure (some (200, hdrs, "210000".toUTF8))
          else if hasSubstr p "/utxo" then
            pure (some (200, hdrs, "[]".toUTF8))
          else if hasSubstr p "/address/" then
            pure (some (200, hdrs, "{\"chain_stats\":{\"funded_txo_count\":0,\"funded_txo_sum\":0,\"spent_txo_count\":0,\"spent_txo_sum\":0},\"mempool_stats\":{\"funded_txo_count\":0,\"funded_txo_sum\":0,\"spent_txo_count\":0,\"spent_txo_sum\":0}}".toUTF8))
          else
            pure (some (200, hdrs, "{\"ok\":true,\"qemuSim\":true}".toUTF8))
      else if (← useSvcHttpProxyRef.get) then
        let pFlags : UInt32 :=
          (if uEff.scheme == "https" then 1 else 0) |||
          (if origPol.injectCfAccess then 4 else 0)
        failReason := "proxy"
        proxyHttpViaSvcRing st.sharedBase appId method uEff pFlags finalHeaders bodyBytes
      else
        match st.wRef? with
        | none =>
          failReason := "no-net"
          pure none
        | some wRef => do
          if !(← Modem.isNetReady wRef) then
            failReason := "net-down"
            pure none
          else
            let reqBytes := serializeHttpRequest method uEff.path uEff.host finalHeaders bodyBytes
            if reqBytes.size == 0 || reqBytes.size > 65536 then
              failReason := "req-size"
              pure none
            else
              Hal.pumpUsbKeepAlive
              let mut wifiActive ← ensureLiveWifiOrFailoverLte st.sharedBase wRef
              let modemWasAspm ← ModemPcie.isAspmL1Enabled
              if !wifiActive && !(← Modem.isRmnetReady) then
                failReason := "net-down"
                pure none
              else do
                if wifiActive then
                  if (← WifiBoot.getPowerSaveMode) != 0 then
                    let _ ← WifiBoot.setPowerSave wRef 0
                    Hal.delayMs 50 -- let AP ACK 802.11 PM=0 Null-Data before SYN burst
                else if modemWasAspm && (← Modem.isRmnetReady) then
                  let _ ← ModemPcie.setAspmL1 false
                let hostBytes := uEff.host.toUTF8
                let rot0 ← capDnsRotRef.get
                capDnsRotRef.set ((rot0 + 1) % 8)
                let mut dstIpOpt ←
                  if origPol.overrideIp != 0 then pure (some origPol.overrideIp)
                  else Beeper.resolveDnsAAt wRef hostBytes (rot0 % 4)
                if dstIpOpt.isNone && wifiActive then
                  if !(← ensureLiveWifiOrFailoverLte st.sharedBase wRef) then
                    wifiActive := false
                    if ← Modem.isRmnetReady then
                      if ← ModemPcie.isAspmL1Enabled then
                        let _ ← ModemPcie.setAspmL1 false
                      dstIpOpt ←
                        if origPol.overrideIp != 0 then pure (some origPol.overrideIp)
                        else Beeper.resolveDnsAAt wRef hostBytes (rot0 % 4)
                Hal.pumpUsbKeepAlive
                let res ← match dstIpOpt with
                  | none =>
                    failReason := "dns"
                    pure none
                  | some dstIp => do
                    let rxBufPa : UInt64 := if st.sharedBase != 0 then st.sharedBase + capHttpRxScratchOff else Beeper.hwRxBufPa
                    let rxBufCap : Nat := if st.sharedBase != 0 then capHttpRxScratchCap else Beeper.hwRxBufCap
                    let (httpSt0, hdrEnd0, bodyLen0) ←
                      if uEff.scheme == "https" then
                        Beeper.httpsRequestToPhysBufOnce wRef dstIp uEff.port hostBytes origPol.spkiPinSha256
                          reqBytes rxBufPa rxBufCap
                      else
                        Beeper.httpRequestToPhysBuf wRef dstIp uEff.port reqBytes rxBufPa rxBufCap
                    let mut canRetry := true
                    if httpSt0 == 0 && uEff.scheme == "https" && wifiActive then
                      let te0 ← Beeper.getLastTlsErr
                      let lteUp ← Modem.isRmnetReady
                      let wifiStill ← ensureLiveWifiOrFailoverLte st.sharedBase wRef
                      if !wifiStill || (te0 == 91 && lteUp) then
                        if wifiStill then
                          WifiBoot.dropLinkForLteFailover st.sharedBase wRef
                          Modem.bumpRouteEpoch
                        wifiActive := false
                        if lteUp then
                          if ← ModemPcie.isAspmL1Enabled then
                            let _ ← ModemPcie.setAspmL1 false
                        else
                          canRetry := false
                    let (httpSt1, hdrEnd1, bodyLen1) ←
                      if httpSt0 != 0 || uEff.scheme != "https" || !canRetry then
                        pure (httpSt0, hdrEnd0, bodyLen0)
                      else do
                        Hal.delayMs 80
                        let dstIp2 ←
                          if origPol.overrideIp != 0 then pure origPol.overrideIp
                          else do
                            let ip2Opt ← Beeper.resolveDnsAAt wRef hostBytes ((rot0 + 1) % 4)
                            pure (ip2Opt.getD dstIp)
                        Beeper.httpsRequestToPhysBufOnce wRef dstIp2 uEff.port hostBytes origPol.spkiPinSha256
                          reqBytes rxBufPa rxBufCap
                    let (httpSt2, hdrEnd2, bodyLen2) ←
                      if httpSt1 != 0 || uEff.scheme != "https" || !canRetry then
                        pure (httpSt1, hdrEnd1, bodyLen1)
                      else do
                        Hal.delayMs 80
                        let dstIp3 ←
                          if origPol.overrideIp != 0 then pure origPol.overrideIp
                          else do
                            let ip3Opt ← Beeper.resolveDnsAAt wRef hostBytes ((rot0 + 2) % 4)
                            pure (ip3Opt.getD dstIp)
                        Beeper.httpsRequestToPhysBufOnce wRef dstIp3 uEff.port hostBytes origPol.spkiPinSha256
                          reqBytes rxBufPa rxBufCap
                    let (httpSt, hdrEnd, bodyLen) ←
                      if httpSt2 != 0 || uEff.scheme != "https" || !canRetry then
                        pure (httpSt2, hdrEnd2, bodyLen2)
                      else do
                        Hal.delayMs 80
                        let dstIp4 ←
                          if origPol.overrideIp != 0 then pure origPol.overrideIp
                          else do
                            let ip4Opt ← Beeper.resolveDnsAAt wRef hostBytes ((rot0 + 3) % 4)
                            pure (ip4Opt.getD dstIp)
                        Beeper.httpsRequestToPhysBufOnce wRef dstIp4 uEff.port hostBytes origPol.spkiPinSha256
                          reqBytes rxBufPa rxBufCap
                    Hal.pumpUsbKeepAlive
                    if httpSt == 0 then
                      if uEff.scheme == "https" then
                        let te ← Beeper.getLastTlsErr
                        let dg ← Beeper.getLastTlsDiag
                        failReason := "tls-" ++ Nat.repr te.toNat ++ (if dg != "" then ":" ++ dg else "")
                      else
                        failReason := "http-0"
                      pure none
                    else
                      let hdrBytes ← if hdrEnd > 0 then Hal.readBytes rxBufPa hdrEnd.toUInt32
                        else pure (ByteArray.emptyWithCapacity 0)
                      let hdrStr := String.fromUTF8? hdrBytes |>.getD ""
                      let hdrs := parseRespHeaders hdrStr
                      let isChunked := hdrs.any fun (hk, hv) =>
                        asciiLowerStr hk == "transfer-encoding" && hasSubstr (asciiLowerStr hv) "chunked"
                      let takeRaw := if isChunked then bodyLen else (if bodyLen <= maxBytes then bodyLen else maxBytes + 1)
                      let rawBody ← if takeRaw > 0 then Hal.readBytes (rxBufPa + hdrEnd.toUInt64) takeRaw.toUInt32
                        else pure (ByteArray.emptyWithCapacity 0)
                      let bBytes := if isChunked then (decodeHttpChunked? rawBody).getD rawBody else rawBody
                      pure (some (httpSt, hdrs, bBytes))
                if wifiActive then
                  let _ ← WifiBoot.setPowerSave wRef 2
                pure res

  Hal.pumpUsbKeepAlive
  match resp? with
  | none => return .obj [("error", .str failReason)]
  | some (httpSt, respHeaders, respBody) =>
    if respBody.size > maxBytes then
      return .obj [("error", .str "tooLarge")]
    -- Anchor EL2 wall clock from RFC 7231 HTTP `Date:` header when present
    for (hk, hv) in respHeaders do
      if asciiLowerStr hk == "date" then
        let _ ← anchorWallClockFromHttpDate hv
    let hdrObj := JVal.obj (respHeaders.map fun (k, v) => (k, JVal.str v))
    if respBody.size <= 4096 then
      let respObj := JVal.obj [
        ("status", .num false httpSt.toUInt64),
        ("body", .str (bytesToHex respBody)),
        ("headers", hdrObj)
      ]
      if (renderBytes respObj).size + 64 > jsonSlotMax.toNat then
        return .obj [("error", .str "tooLarge")]
      return respObj
    else if st.sharedBase != 0 && respBody.size <= capHttpBulkRespMax then
      let dstPa := st.sharedBase + capHttpBulkRespOff
      Hal.writeBytes dstPa respBody 0 respBody.size.toUInt32
      Hal.dcacheCivac dstPa respBody.size.toUInt64
      let respObj := JVal.obj [
        ("status", .num false httpSt.toUInt64),
        ("body", .str ""),
        ("bodyShmOff", .num false capHttpBulkRespOff),
        ("bodyShmLen", .num false respBody.size.toUInt64),
        ("headers", hdrObj)
      ]
      if (renderBytes respObj).size + 64 > jsonSlotMax.toNat then
        return .obj [("error", .str "tooLarge")]
      return respObj
    else
      return .obj [("error", .str "tooLarge")]

/-! ### Bluetooth (`SiloEl2.Bluetooth`) -/

private def bleStateName : Bluetooth.BleState → String
  | .poweredOn    => "poweredOn"
  | .poweredOff   => "poweredOff"
  | .unauthorized => "unauthorized"
  | .unsupported  => "unsupported"
  | .resetting    => "resetting"
  | .unknown      => "unknown"

private def advToJVal (a : Bluetooth.Advertisement) : JVal :=
  let nameField := match a.name with | some n => [("name", .str n)] | none => []
  let rssiField := match a.rssi with
    | some r =>
      let isNeg := (r.raw &&& 0x80000000) != 0
      let mag : UInt64 := if isNeg then ((0 : UInt32) - r.raw).toUInt64 else r.raw.toUInt64
      [("rssi", .num isNeg mag)]
    | none => []
  .obj ([("id", .str a.id)] ++ nameField ++ rssiField)

private def handleBleCap (cap : String) (args : JVal) : BaseIO JVal := do
  let st ← brokerRef.get
  match cap with
  | "ble.state" =>
    let bs ← Bluetooth.bleState st.isQemuVirt
    return .obj [("state", .str (bleStateName bs))]
  | "ble.scan" =>
    let services : List String := match args.fieldArr? "services" with
      | some xs => xs.filterMap JVal.asStr?
      | none => []
    let secs := (args.fieldUInt64? "seconds").map UInt64.toNat
    match ← Bluetooth.bleScan st.isQemuVirt services secs with
    | .ok devs => return .obj [("ok", .bool true), ("devices", .arr (devs.toList.map advToJVal))]
    | .error e => return .obj [("ok", .bool false), ("error", .str e.name)]
  | "ble.connect" =>
    match ← Bluetooth.bleConnect [] none with
    | .ok c => return .obj [("ok", .bool true), ("id", .str c.id)]
    | .error e => return .obj [("ok", .bool false), ("error", .str e.name)]
  | "ble.subscribe" =>
    match ← Bluetooth.bleSubscribe "" "" none with
    | .ok () => return .obj [("ok", .bool true)]
    | .error e => return .obj [("ok", .bool false), ("error", .str e.name)]
  | "ble.write" =>
    match ← Bluetooth.bleWrite "" "" (ByteArray.emptyWithCapacity 0) true none with
    | .ok () => return .obj [("ok", .bool true)]
    | .error e => return .obj [("ok", .bool false), ("error", .str e.name)]
  | "ble.read" =>
    match ← Bluetooth.bleRead "" "" none with
    | .ok bs => return .obj [("hex", .str (bytesToHex bs))]
    | .error e => return .obj [("error", .str e.name)]
  | "ble.close" =>
    match ← Bluetooth.bleClose "" with
    | .ok () => return .obj [("ok", .bool true)]
    | .error e => return .obj [("ok", .bool false), ("error", .str e.name)]
  | _ => return errJson "unknown capability" "unsupported" cap

/-! ### Audio (`SiloEl2.AudioRing` + `AudioHwHooks`) -/

private def parseAudioDir? : String → Option AudioRing.AudioDirection
  | "playback" => some .playback
  | "capture"  => some .capture
  | "duplex"   => some .duplex
  | _ => none

private def parseAudioRoute? : String → Option AudioRing.AudioRoute
  | "earpiece"     => some .earpiece
  | "speaker"      => some .speaker
  | "wiredHeadset" => some .headset
  | "headset"      => some .headset
  | "bluetooth"    => some .bluetooth
  | "auto"         => some .earpiece
  | _ => none

private def gainQ8ToMb (neg : Bool) (mag : UInt64) : AudioRing.S32 :=
  let clampedMag : UInt64 := if mag > 100000 then 100000 else mag
  let mb : UInt32 := ((clampedMag * 1000) / 256).toUInt32
  if neg then AudioRing.S32.ofNeg mb else AudioRing.S32.ofPos mb

private def handleAudioCap (cap : String) (args : JVal) : BaseIO JVal := do
  let st ← brokerRef.get
  match cap with
  | "audio.open" =>
    let some dirStr := args.fieldStr? "direction" | return errJson "invalidArg" "malformed" "missing direction"
    let some dir := parseAudioDir? dirStr | return errJson "invalidArg" "malformed" "invalid direction"
    let sr := (args.fieldUInt64? "sampleRate").getD 8000 |>.toUInt32
    let ch := (args.fieldUInt64? "channels").getD 1 |>.toUInt32
    let fs := (args.fieldUInt64? "frameSamples").getD 160 |>.toUInt32
    match ← AudioRing.openStream st.sharedBase dir sr ch fs st.audioHooks with
    | .ok h =>
      return .obj [
        ("ok", .bool true),
        ("handle", .num false h.handle.toUInt64),
        ("ringOff", .num false h.ringOff),
        ("slotBytes", .num false h.slotBytes.toUInt64),
        ("slots", .num false h.slots.toUInt64)
      ]
    | .error e => return errJson e.msg "failed" e.msg
  | "audio.setRoute" =>
    let some h := args.fieldUInt64? "handle" | return errJson "invalidArg" "malformed" "missing handle"
    let some rStr := args.fieldStr? "route" | return errJson "invalidArg" "malformed" "missing route"
    let some rt := parseAudioRoute? rStr | return errJson "invalidArg" "malformed" "invalid route"
    match ← AudioRing.setRoute st.sharedBase h.toUInt32 rt st.audioHooks with
    | .ok () => return .obj [("ok", .bool true)]
    | .error e => return errJson e.msg "failed" e.msg
  | "audio.setGain" =>
    let some h := args.fieldUInt64? "handle" | return errJson "invalidArg" "malformed" "missing handle"
    let some (neg, mag) := args.fieldSigned? "gainQ8" | return errJson "invalidArg" "malformed" "missing gainQ8"
    let gMb := gainQ8ToMb neg mag
    match ← AudioRing.setGain st.sharedBase h.toUInt32 gMb st.audioHooks with
    | .ok _ => return .obj [("ok", .bool true)]
    | .error e => return errJson e.msg "failed" e.msg
  | "audio.close" =>
    let some h := args.fieldUInt64? "handle" | return errJson "invalidArg" "malformed" "missing handle"
    match ← AudioRing.closeStream st.sharedBase h.toUInt32 st.audioHooks with
    | .ok () => return .obj [("ok", .bool true)]
    | .error e => return errJson e.msg "failed" e.msg
  | _ => return errJson "unknown capability" "unsupported" cap

/-! ### Camera (`SiloEl2.CameraRing` + `CameraHwHooks` + EL2 Privacy Indicator `y < 152`) -/

private def sensorIdStrFromArg (args : JVal) : Option String :=
  match args.field? "sensorId" with
  | some (.num false 0) => some "rear-main"
  | some (.num false 1) => some "front"
  | some (.num false 2) => some "rear-uw"
  | some (.str s) => some s
  | _ => none

private def sensorToJVal (s : CameraRing.SensorInfo) : JVal :=
  .obj [
    ("sensorId", .num false s.sel.toUInt64),
    ("name", .str s.name),
    ("width", .num false s.maxWidth.toUInt64),
    ("height", .num false s.maxHeight.toUInt64),
    ("format", .str s.format),
    ("facing", .str s.facing)
  ]

private def handleCameraCap (cap : String) (args : JVal) : BaseIO JVal := do
  let st ← brokerRef.get
  match cap with
  | "camera.list" =>
    let sensors := CameraRing.listSensors st.isStallion
    return .obj [("ok", .bool true), ("sensors", .arr (sensors.map sensorToJVal))]
  | "camera.open" =>
    let some sid := sensorIdStrFromArg args | return errJson "invalidArg" "malformed" "missing sensorId"
    let w := (args.fieldUInt64? "width").getD 1920 |>.toUInt32
    let h := (args.fieldUInt64? "height").getD 1080 |>.toUInt32
    let fmt := (args.fieldStr? "format").getD "raw10"
    match ← CameraRing.openStream st.sharedBase st.isStallion sid w h fmt
        CameraRing.camDmaBaseDefault CameraRing.camDmaSizeDefault st.cameraHooks with
    | .ok ch =>
      return .obj [
        ("ok", .bool true),
        ("handle", .num false ch.handle.toUInt64),
        ("buf0Off", .num false ch.buf0Off),
        ("buf1Off", .num false ch.buf1Off),
        ("stride", .num false ch.stride.toUInt64),
        ("bytesPerFrame", .num false ch.bytesPerFrame.toUInt64)
      ]
    | .error e => return errJson e.msg "failed" e.msg
  | "camera.acquireFrame" =>
    let some h := args.fieldUInt64? "handle" | return errJson "invalidArg" "malformed" "missing handle"
    match ← CameraRing.acquireFrame st.sharedBase h.toUInt32 st.cameraHooks with
    | .ok f =>
      return .obj [
        ("ok", .bool true),
        ("bufIdx", .num false f.bufIdx.toUInt64),
        ("seq", .num false f.seq),
        ("tsMs", .num false f.tsMs)
      ]
    | .error e => return errJson e.msg "failed" e.msg
  | "camera.releaseFrame" =>
    let some h := args.fieldUInt64? "handle" | return errJson "invalidArg" "malformed" "missing handle"
    let some bIdx := args.fieldUInt64? "bufIdx" | return errJson "invalidArg" "malformed" "missing bufIdx"
    match ← CameraRing.releaseFrame st.sharedBase h.toUInt32 bIdx.toUInt32 st.cameraHooks with
    | .ok () => return .obj [("ok", .bool true)]
    | .error e => return errJson e.msg "failed" e.msg
  | "camera.captureStill" =>
    match args.fieldUInt64? "handle" with
    | some h =>
      match ← CameraRing.captureStill st.sharedBase h.toUInt32 st.cameraHooks with
      | .ok sf =>
        let capBytes := if sf.bytes > 4096 then 4096 else sf.bytes.toNat
        let preview ← if sf.dataPa != 0 && capBytes > 0 then Hal.readBytes sf.dataPa capBytes.toUInt32
          else pure (ByteArray.emptyWithCapacity 0)
        return .obj [
          ("ok", .bool true),
          ("width", .num false sf.width.toUInt64),
          ("height", .num false sf.height.toUInt64),
          ("format", .str sf.format),
          ("hex", .str (bytesToHex preview))
        ]
      | .error e => return errJson e.msg "failed" e.msg
    | none =>
      let some sid := sensorIdStrFromArg args | return errJson "invalidArg" "malformed" "missing sensorId or handle"
      let w := (args.fieldUInt64? "width").getD 640 |>.toUInt32
      let h := (args.fieldUInt64? "height").getD 480 |>.toUInt32
      let fmt := (args.fieldStr? "format").getD "raw10"
      match ← CameraRing.openStream st.sharedBase st.isStallion sid w h fmt
          CameraRing.camDmaBaseDefault CameraRing.camDmaSizeDefault st.cameraHooks with
      | .error e => return errJson e.msg "failed" e.msg
      | .ok ch =>
        let _ ← CameraRing.notifyWdmaFrameReady st.sharedBase 0 (← Hal.timeMs)
        let capRes ← CameraRing.captureStill st.sharedBase ch.handle st.cameraHooks
        let _ ← CameraRing.closeStream st.sharedBase ch.handle st.cameraHooks
        match capRes with
        | .ok sf =>
          let capBytes := if sf.bytes > 4096 then 4096 else sf.bytes.toNat
          let preview ← if sf.dataPa != 0 && capBytes > 0 then Hal.readBytes sf.dataPa capBytes.toUInt32
            else pure (ByteArray.emptyWithCapacity 0)
          return .obj [
            ("ok", .bool true),
            ("width", .num false sf.width.toUInt64),
            ("height", .num false sf.height.toUInt64),
            ("format", .str sf.format),
            ("hex", .str (bytesToHex preview))
          ]
        | .error e => return errJson e.msg "failed" e.msg
  | "camera.close" =>
    let some h := args.fieldUInt64? "handle" | return errJson "invalidArg" "malformed" "missing handle"
    match ← CameraRing.closeStream st.sharedBase h.toUInt32 st.cameraHooks with
    | .ok () => return .obj [("ok", .bool true)]
    | .error e => return errJson e.msg "failed" e.msg
  | _ => return errJson "unknown capability" "unsupported" cap

/-! ### Cloud Backup (`cloudkit.*` bit 28 -> blind Cloudflare Worker `silo-backup`) -/

structure CloudBackupPersistCfg where
  configured : Bool := false
  https      : Bool := true
  overrideIp : UInt32 := 0
  port       : UInt16 := 443
  host       : ByteArray := ByteArray.emptyWithCapacity 0
  spkiPin    : ByteArray := ByteArray.emptyWithCapacity 0
  deviceId   : ByteArray := ByteArray.emptyWithCapacity 0
  hwKeyRec   : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

def cloudKeyId : String := "silo_cloud_p256"

initialize cloudCfgRef : IO.Ref CloudBackupPersistCfg ← IO.mkRef {}

private def isSafeCloudIdent (s : String) : Bool := Id.run do
  let b := s.toUTF8
  if b.size == 0 || b.size > 128 then return false
  for i in [:b.size] do
    let c := b.get! i
    let ok :=
      (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x5A) ||
      (c >= 0x61 && c <= 0x7A) || c == 0x2E || c == 0x5F ||
      c == 0x3A || c == 0x40 || c == 0x2D
    if !ok then return false
  if hasSubstr s ".." then return false
  return true

private def ensureCloudKeyBackend : BaseIO (Option (KeyBackend.BackendConfig × IO.Ref VaultStore.Store)) := do
  let st ← brokerRef.get
  let sr ← match st.storeRef? with
    | some r => pure r
    | none =>
      let (be, _) ← VaultStore.mkRamBackend
      let r ← VaultStore.init be
      let _ ← VaultStore.unlock r 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
      brokerRef.set { st with storeRef? := some r }
      pure r
  let cr ← match st.drbgCtrRef? with
    | some c => pure c
    | none =>
      let c ← IO.mkRef (1 : UInt64)
      let st2 ← brokerRef.get
      brokerRef.set { st2 with drbgCtrRef? := some c }
      pure c
  let stNow ← brokerRef.get
  return some ({
    isQemuVirt := stNow.isQemuVirt
    useTrusty := !stNow.isQemuVirt
    drbgCtrRef := cr
    storeRef := sr
  }, sr)

/-- Ensures the per-device EL2 NIST P-256 cloud signing key exists and returns its 65-byte uncompressed pubkey. -/
def ensureCloudDevicePubkey : BaseIO (Option ByteArray) := do
  let some (kcfg, _) ← ensureCloudKeyBackend | return none
  match ← KeyBackend.publicKey kcfg el2PolicyAppId cloudKeyId with
  | .ok pub65 => return some pub65
  | .error _ =>
    match ← KeyBackend.create kcfg el2PolicyAppId cloudKeyId .unlocked .preferred .sign with
    | .ok inf => return some inf.pub65
    | .error _ => return none

private def currentCloudTimestampSec : BaseIO UInt64 := do
  let st ← brokerRef.get
  let nowMono ← Hal.timeMs
  if st.clockAnchor.anchored then
    let dt := if nowMono >= st.clockAnchor.monoMs then nowMono - st.clockAnchor.monoMs else 0
    return (st.clockAnchor.wallMs + dt) / 1000
  return 1798127000 + (nowMono / 1000)

private def signCloudRequestHeaders (devId method pathAndQuery : String) (body : @& ByteArray) :
    BaseIO (Option (List (String × String))) := do
  let some (kcfg, _) ← ensureCloudKeyBackend | return none
  let _ ← ensureCloudDevicePubkey
  let tsSec ← currentCloudTimestampSec
  let tsStr := Nat.repr tsSec.toNat
  let bodyShaHex := bytesToHex (KeyBackend.sha256 body)
  let canonical := "SILO-BACKUP-V1\n" ++ method ++ "\n" ++ pathAndQuery ++ "\n" ++ tsStr ++ "\n" ++ bodyShaHex
  match ← KeyBackend.sign kcfg el2PolicyAppId cloudKeyId (.message canonical.toUTF8) with
  | .error _ => return none
  | .ok sig64 =>
    return some [
      ("X-Silo-Device", devId),
      ("X-Silo-Timestamp", tsStr),
      ("X-Silo-Signature", bytesToHex sig64),
      ("X-Silo-Body-Sha256", bodyShaHex)
    ]

private def sendCloudHttp (method pathAndQuery : String) (extraHeaders : List (String × String))
    (body : @& ByteArray) (maxBytes : Nat := 1_048_576) :
    BaseIO (Except String (UInt16 × List (String × String) × ByteArray)) := do
  let cfg ← cloudCfgRef.get
  if !cfg.configured then return .error "noAccount"
  let hostStr := String.fromUTF8? cfg.host |>.getD ""
  let devIdStr := String.fromUTF8? cfg.deviceId |>.getD ""
  if hostStr.isEmpty || devIdStr.isEmpty then return .error "badConfig"
  if cfg.https && cfg.spkiPin.size != 32 then return .error "missingPin"
  let some authHdrs ← signCloudRequestHeaders devIdStr method pathAndQuery body
    | return .error "signFailed"
  let allHeaders := authHdrs ++ extraHeaders
  let scheme := if cfg.https then "https" else "http"
  let uEff : ParsedHttpUrl := { scheme := scheme, host := hostStr, port := cfg.port, path := pathAndQuery }
  let st ← brokerRef.get
  Hal.pumpUsbKeepAlive
  let resp? : Option (UInt16 × List (String × String) × ByteArray) ←
    match st.mockHttpFn? with
    | some mockFn => mockFn {
        scheme := scheme
        host := hostStr
        port := cfg.port
        path := pathAndQuery
        headers := allHeaders
        body := body
      }
    | none =>
      if st.isQemuVirt then
        let hdrs := [("Date", "Thu, 24 Dec 2026 16:00:00 GMT")]
        if pathAndQuery == "/v1/account" then
          pure (some (200, hdrs, ("{\"status\":\"available\",\"user\":\"" ++ devIdStr ++ "\"}").toUTF8))
        else if pathAndQuery == "/v1/query" then
          pure (some (200, hdrs, "{\"ok\":true,\"records\":[]}".toUTF8))
        else
          pure (some (200, hdrs, "{\"ok\":true,\"etag\":\"qemu0000000000000000000000000001\",\"sizeBytes\":0}".toUTF8))
      else if (← useSvcHttpProxyRef.get) then
        let pFlags : UInt32 := if cfg.https then 1 else 0
        proxyHttpViaSvcRing st.sharedBase el2PolicyAppId method uEff pFlags allHeaders body
      else
        match st.wRef? with
        | none => pure none
        | some wRef => do
          let _ ← ensureLiveWifiOrFailoverLte st.sharedBase wRef
          if !(← Modem.isNetReady wRef) then pure none
          else
            let reqBytes := serializeHttpRequest method pathAndQuery hostStr allHeaders body
            if reqBytes.size == 0 || reqBytes.size > 65536 then pure none
            else
              Hal.pumpUsbKeepAlive
              let rxBufPa : UInt64 := if st.sharedBase != 0 then st.sharedBase + capHttpRxScratchOff else Beeper.hwRxBufPa
              let rxBufCap : Nat := if st.sharedBase != 0 then capHttpRxScratchCap else Beeper.hwRxBufCap
              let hostBytes := hostStr.toUTF8
              let dstIpOpt ←
                if cfg.overrideIp != 0 then pure (some cfg.overrideIp)
                else Beeper.resolveDnsAAt wRef hostBytes 0
              match dstIpOpt with
              | none => pure none
              | some dstIp => do
                let (httpSt, hdrEnd, bodyLen) ←
                  if cfg.https then
                    Beeper.httpsRequestToPhysBufOnce wRef dstIp cfg.port hostBytes cfg.spkiPin
                      reqBytes rxBufPa rxBufCap
                  else
                    Beeper.httpRequestToPhysBuf wRef dstIp cfg.port reqBytes rxBufPa rxBufCap
                Hal.pumpUsbKeepAlive
                if httpSt == 0 then pure none
                else
                  let hdrBytes ← if hdrEnd > 0 then Hal.readBytes rxBufPa hdrEnd.toUInt32
                    else pure (ByteArray.emptyWithCapacity 0)
                  let hdrs := parseRespHeaders (String.fromUTF8? hdrBytes |>.getD "")
                  let takeBody := if bodyLen <= maxBytes then bodyLen else maxBytes + 1
                  let bBytes ← if takeBody > 0 then Hal.readBytes (rxBufPa + hdrEnd.toUInt64) takeBody.toUInt32
                    else pure (ByteArray.emptyWithCapacity 0)
                  pure (some (httpSt, hdrs, bBytes))
  match resp? with
  | none => return .error "network"
  | some (httpSt, respHeaders, respBody) =>
    if respBody.size > maxBytes then return .error "tooLarge"
    for (hk, hv) in respHeaders do
      if asciiLowerStr hk == "date" then
        let _ ← anchorWallClockFromHttpDate hv
    return .ok (httpSt, respHeaders, respBody)

private def scopedCloudContainer (appId : String) (args : JVal) : String :=
  match args.fieldStr? "container" with
  | some c =>
    if isSafeCloudIdent c && (c == appId || hasPrefixStr c (appId ++ ".")) then c
    else appId
  | none => appId

private def buildQueryPayload (container rType : String) (args : JVal) : ByteArray :=
  let base : List (String × JVal) := [("container", .str container), ("type", .str rType)]
  let f1 := match args.field? "equals" with | some eq => [("equals", eq)] | none => []
  let f2 := match args.fieldStr? "sortBy" with | some sb => [("sortBy", .str sb)] | none => []
  let f3 := match args.fieldBool? "ascending" with | some asc => [("ascending", .bool asc)] | none => []
  let f4 := match args.field? "keys" with | some ks => [("keys", ks)] | none => []
  let f5 := match args.fieldUInt64? "limit" with | some lim => [("limit", .num false lim)] | none => []
  renderBytes (.obj (base ++ f1 ++ f2 ++ f3 ++ f4 ++ f5))

private def buildSavePayload (args : JVal) : ByteArray :=
  let f1 := match args.field? "fields" with | some f => [("fields", f)] | none => []
  let f2 := match args.fieldStr? "asset" with | some a => [("assetHex", .str a)] | none => []
  renderBytes (.obj (f1 ++ f2))

private def handleCloudKitAccount : BaseIO JVal := do
  match ← sendCloudHttp "GET" "/v1/account" [] (ByteArray.emptyWithCapacity 0) 65536 with
  | .error e => pure (.obj [("status", .str "temporarilyUnavailable"), ("error", .str e)])
  | .ok (st, _, body) =>
    if st == 200 then
      match parseBytes? body with
      | some j => pure j
      | none =>
        let devIdStr := String.fromUTF8? (← cloudCfgRef.get).deviceId |>.getD ""
        pure (.obj [("status", .str "available"), ("user", .str devIdStr)])
    else
      pure (.obj [("status", .str "temporarilyUnavailable"), ("http", .num false st.toUInt64)])

private def handleCloudKitQuery (appId : String) (args : JVal) : BaseIO JVal := do
  match args.fieldStr? "type" with
  | none => pure (errJson "invalidArg" "malformed" "missing type")
  | some rType =>
    if !isSafeCloudIdent rType then pure (errJson "invalidArg" "malformed" "invalid type")
    else
      let container := scopedCloudContainer appId args
      let reqBody := buildQueryPayload container rType args
      match ← sendCloudHttp "POST" "/v1/query" [("Content-Type", "application/json")] reqBody 262144 with
      | .error e => pure (errJson e "failed" e)
      | .ok (st, _, body) =>
        match parseBytes? body with
        | some j =>
          if st == 200 then pure j
          else pure (errJson ((j.fieldStr? "error").getD "queryFailed") "failed" ("http=" ++ Nat.repr st.toNat))
        | none => pure (errJson "badResponse" "failed" ("http=" ++ Nat.repr st.toNat))

private def handleCloudKitSave (appId : String) (args : JVal) : BaseIO JVal := do
  match args.fieldStr? "type", args.fieldStr? "name" with
  | some rType, some rName =>
    if !isSafeCloudIdent rType || !isSafeCloudIdent rName then
      pure (errJson "invalidArg" "malformed" "invalid record type or name")
    else
      let container := scopedCloudContainer appId args
      let reqBody := buildSavePayload args
      let ifMatchHdr : List (String × String) :=
        match args.fieldStr? "ifMatch" <|> args.fieldStr? "etag" with
        | some im => if !im.isEmpty && !hasCtrlNewline im then [("If-Match", im)] else []
        | none => []
      let hdrs : List (String × String) := [("Content-Type", "application/json")] ++ ifMatchHdr
      let path := "/v1/records/" ++ rType ++ "/" ++ rName ++ "?container=" ++ container
      match ← sendCloudHttp "PUT" path hdrs reqBody 65536 with
      | .error e => pure (errJson e "failed" e)
      | .ok (st, _, body) =>
        if st == 409 then
          let curEtag := (parseBytes? body).bind (·.fieldStr? "currentEtag") |>.getD ""
          pure (.obj [("ok", .bool false), ("error", .str "serverRecordChanged"), ("currentEtag", .str curEtag)])
        else
          match parseBytes? body with
          | some j =>
            if st == 200 then pure j
            else pure (errJson ((j.fieldStr? "error").getD "saveFailed") "failed" ("http=" ++ Nat.repr st.toNat))
          | none => pure (errJson "badResponse" "failed" ("http=" ++ Nat.repr st.toNat))
  | _, _ => pure (errJson "invalidArg" "malformed" "missing type or name")

private def formatCloudLoadResp (rName rType : String) (j : JVal) : JVal :=
  let assetStr := (j.fieldStr? "assetHex").getD ""
  let fVal := match j.field? "fields" with | some v => v | none => .obj []
  let etagStr := (j.fieldStr? "etag").getD ""
  let sz := (j.fieldUInt64? "sizeBytes").getD 0
  .obj [
    ("ok", .bool true),
    ("name", .str rName),
    ("type", .str rType),
    ("etag", .str etagStr),
    ("sizeBytes", .num false sz),
    ("fields", fVal),
    ("asset", .str assetStr)
  ]

private def handleCloudKitLoad (appId : String) (args : JVal) : BaseIO JVal := do
  match args.fieldStr? "name" with
  | none => pure (errJson "invalidArg" "malformed" "missing name")
  | some rName =>
    let rType := (args.fieldStr? "type").getD "Record"
    if !isSafeCloudIdent rType || !isSafeCloudIdent rName then
      pure (errJson "invalidArg" "malformed" "invalid record type or name")
    else
      let container := scopedCloudContainer appId args
      let maxBytes : Nat := match args.fieldUInt64? "maxBytes" with
        | some m => if m.toNat > 0 && m.toNat <= 1_048_576 then m.toNat else 1_048_576
        | none => 1_048_576
      let path := "/v1/records/" ++ rType ++ "/" ++ rName ++ "?container=" ++ container ++ "&format=json&maxBytes=" ++ Nat.repr maxBytes
      match ← sendCloudHttp "GET" path [] (ByteArray.emptyWithCapacity 0) maxBytes with
      | .error e => pure (errJson e "failed" e)
      | .ok (st, _, body) =>
        if st == 404 then pure (errJson "notFound" "notFound" "record not found")
        else
          match parseBytes? body with
          | some j =>
            if st == 200 then pure (formatCloudLoadResp rName rType j)
            else pure (errJson ((j.fieldStr? "error").getD "loadFailed") "failed" ("http=" ++ Nat.repr st.toNat))
          | none => pure (errJson "badResponse" "failed" ("http=" ++ Nat.repr st.toNat))

private def handleCloudKitDelete (appId : String) (args : JVal) : BaseIO JVal := do
  match args.fieldStr? "name" with
  | none => pure (errJson "invalidArg" "malformed" "missing name")
  | some rName =>
    let rType := (args.fieldStr? "type").getD "Record"
    if !isSafeCloudIdent rType || !isSafeCloudIdent rName then
      pure (errJson "invalidArg" "malformed" "invalid record type or name")
    else
      let container := scopedCloudContainer appId args
      let path := "/v1/records/" ++ rType ++ "/" ++ rName ++ "?container=" ++ container
      match ← sendCloudHttp "DELETE" path [] (ByteArray.emptyWithCapacity 0) 65536 with
      | .error e => pure (errJson e "failed" e)
      | .ok (st, _, body) =>
        match parseBytes? body with
        | some j =>
          if st == 200 then pure j
          else pure (errJson ((j.fieldStr? "error").getD "deleteFailed") "failed" ("http=" ++ Nat.repr st.toNat))
        | none => pure (errJson "badResponse" "failed" ("http=" ++ Nat.repr st.toNat))

private def handleCloudKitCap (appId cap : String) (args : JVal) : BaseIO JVal := do
  if !(← cloudCfgRef.get).configured then
    if cap == "cloudkit.account" then
      pure (.obj [("status", .str "noAccount"), ("user", .null)])
    else
      pure (errJson "noAccount" "unavailable" "cloud backup not configured")
  else
    match cap with
    | "cloudkit.account" => handleCloudKitAccount
    | "cloudkit.query"   => handleCloudKitQuery appId args
    | "cloudkit.save"    => handleCloudKitSave appId args
    | "cloudkit.load"    => handleCloudKitLoad appId args
    | "cloudkit.delete"  => handleCloudKitDelete appId args
    | _                  => pure (errJson "unknown capability" "unsupported" cap)

def cloudBackupStatusLine : BaseIO String := do
  let pubHex := match ← ensureCloudDevicePubkey with
    | some p => bytesToHex p
    | none => ""
  let cfg ← cloudCfgRef.get
  let hostStr := String.fromUTF8? cfg.host |>.getD "-"
  let devStr := String.fromUTF8? cfg.deviceId |>.getD "-"
  return "CLOUD STATUS: cfg=" ++ (if cfg.configured then "1" else "0") ++
    " dev=" ++ devStr ++
    " host=" ++ hostStr ++
    " port=" ++ Nat.repr cfg.port.toNat ++
    " https=" ++ (if cfg.https then "1" else "0") ++
    " pin=" ++ (if cfg.spkiPin.size == 32 then "1" else "0") ++
    " pub=" ++ pubHex ++ "\n"

/-- Binary payload for USB-C `'GY'\x02`:
    `<u8 flags(bit0=https)><u32_le overrideIp><u16_le port><u8 hostLen><u8 devIdLen><u8 pinLen><host><devId><pin>` -/
def provisionCloudBackupBlob (blob : @& ByteArray) : BaseIO String := do
  if blob.size < 10 then return "CLOUD CFG: ERR short\n"
  let flags := blob.get! 0
  let useHttps := (flags &&& 1) != 0
  let overrideIp := SiloPlatform.read32Le blob 1
  let port := SiloPlatform.read16Le blob 5
  let hostLen := (blob.get! 7).toNat
  let devLen := (blob.get! 8).toNat
  let pinLen := (blob.get! 9).toNat
  if hostLen == 0 || hostLen > 64 || devLen == 0 || devLen > 64 || (pinLen != 0 && pinLen != 32) then
    return "CLOUD CFG: ERR field_len\n"
  if useHttps && pinLen != 32 then
    return "CLOUD CFG: ERR missing_pin\n"
  if 10 + hostLen + devLen + pinLen != blob.size then
    return "CLOUD CFG: ERR total_len\n"
  let hostB := bytesSlice blob 10 (10 + hostLen)
  let devB := bytesSlice blob (10 + hostLen) (10 + hostLen + devLen)
  let pinB := bytesSlice blob (10 + hostLen + devLen) blob.size
  let hostStr := String.fromUTF8? hostB |>.getD ""
  let devStr := String.fromUTF8? devB |>.getD ""
  if hostStr.isEmpty || !isSafeCloudIdent devStr || port == 0 then
    return "CLOUD CFG: ERR bad_fields\n"
  let _ ← ensureCloudDevicePubkey
  let prev ← cloudCfgRef.get
  cloudCfgRef.set {
    prev with
    configured := true
    https := useHttps
    overrideIp := overrideIp
    port := port
    host := hostB
    spkiPin := pinB
    deviceId := devB
  }
  return "CLOUD CFG: OK dev=" ++ devStr ++ " host=" ++ hostStr ++
    " port=" ++ Nat.repr port.toNat ++ " https=" ++ (if useHttps then "1" else "0") ++
    " pin=" ++ (if pinLen == 32 then "1" else "0") ++ "\n"

def clearCloudBackupCfg : BaseIO String := do
  cloudCfgRef.set {}
  return "CLOUD CFG: CLEARED\n"

def exportCloudBackupPersistCfg : BaseIO CloudBackupPersistCfg := do
  let cfg ← cloudCfgRef.get
  let st ← brokerRef.get
  let hwKeyRec ← match st.storeRef? with
    | some sr =>
      match ← VaultStore.getWrappedKey sr el2PolicyAppId cloudKeyId with
      | .ok b => pure (if b.size >= 73 && b.size <= 128 then b else ByteArray.emptyWithCapacity 0)
      | .error _ => pure (ByteArray.emptyWithCapacity 0)
    | none => pure (ByteArray.emptyWithCapacity 0)
  return { cfg with hwKeyRec := hwKeyRec }

def importCloudBackupPersistCfg (c : CloudBackupPersistCfg) : BaseIO Unit := do
  cloudCfgRef.set c
  if c.hwKeyRec.size >= 73 && c.hwKeyRec.size <= 128 then
    if let some (_, sr) ← ensureCloudKeyBackend then
      let _ ← VaultStore.putWrappedKey sr el2PolicyAppId cloudKeyId c.hwKeyRec

/-! ## 8. Top-Level Request Dispatch, `HVC_CAP_CALL` (`0x0200`) & `HVC_FB_FLIP` (`0x0201`) -/

def dispatchCapability (capName : String) (args : JVal) : BaseIO (Bool × JVal) := do
  if !(← isCapabilityAllowed capName) then
    return (false, errJson "denied" "denied" s!"capability {capName} denied by SILO_MANIFEST or EL2 policy")
  let appId ← getActiveAppId
  let fam := capFamily capName
  let res ←
    if fam == "key" then handleKeyCap appId capName args
    else if fam == "enclave" then handleEnclaveCap appId capName args
    else if fam == "bitcoin" then handleBitcoinCap appId capName args
    else if fam == "keychain" then handleKeychainCap appId capName args
    else if fam == "http" then handleHttpCap appId capName args
    else if fam == "random" then handleRandomCap appId capName args
    else if fam == "clock" || capName == "timezone" then handleClockCap capName
    else if fam == "ble" then handleBleCap capName args
    else if fam == "audio" then handleAudioCap capName args
    else if fam == "camera" then handleCameraCap capName args
    else if fam == "cloudkit" then handleCloudKitCap appId capName args
    else pure (errJson "unknown capability" "unsupported" capName)
  return (true, res)

def processJsonRequestBytes (reqBytes : @& ByteArray) : BaseIO (Bool × UInt64 × ByteArray) := do
  match parseBytes? reqBytes with
  | none =>
    let resp := JVal.obj [("id", .num false 0), ("result", errJson "badJson" "malformed" "invalid capability JSON")]
    return (false, 0, renderBytes resp)
  | some j =>
    let reqId := (j.fieldUInt64? "id").getD 0
    let some capName := j.fieldStr? "name" | do
      let resp := JVal.obj [("id", .num false reqId), ("result", errJson "badRequest" "malformed" "missing name")]
      return (false, reqId, renderBytes resp)
    let args := (j.field? "args").getD (.obj [])
    let (allowed, result) ← dispatchCapability capName args
    let resp := JVal.obj [("id", .num false reqId), ("result", result)]
    return (allowed, reqId, renderBytes resp)

/-- Drains up to 8 pending requests from `cap_req_ring` (`0x00070000`) and writes responses to
    `cap_resp_ring` (`0x000A0000`). Returns `(processedCount, allowedCount, deniedCount)`. -/
def handleHvcCapCall (_reqOff _flags : UInt64) : BaseIO (UInt64 × UInt64 × UInt64) := do
  let st ← brokerRef.get
  if st.sharedBase == 0 then
    return (0xFFFFFFFFFFFFFFFF, 0, 1)
  let reqRingPa := st.sharedBase + capReqRingOff
  let respRingPa := st.sharedBase + capRespRingOff
  let rec drain (rem : Nat) (processed allowedCnt deniedCnt : UInt64) :
      BaseIO (UInt64 × UInt64 × UInt64) := do
    match rem with
    | 0 => return (processed, allowedCnt, deniedCnt)
    | rem' + 1 =>
      match ← popJsonSlot reqRingPa with
      | none => return (processed, allowedCnt, deniedCnt)
      | some (slotCapId, slotFlags, reqBytes) =>
        let (allowed, jsonId, respBytes) ← processJsonRequestBytes reqBytes
        let outId := if slotCapId != 0 then slotCapId else jsonId
        let _ ← pushJsonSlot respRingPa outId slotFlags respBytes
        let nextAllowed := if allowed then allowedCnt + 1 else allowedCnt
        let nextDenied := if allowed then deniedCnt else deniedCnt + 1
        drain rem' (processed + 1) nextAllowed nextDenied
  drain jsonRingSlots.toNat 0 0 0

/-- Validated bounds/dirty-rect stub for `HVC_FB_FLIP = 0x0201` (Phase 1 zero-copy scanout ready).
    `fbOff`: byte offset inside `guestBase`; `seq`: monotonic flip sequence;
    optional dirty rect `[sharedBase + 368 .. +384)` if non-zero (`x, y, w, h` packed u32). -/
def handleHvcFbFlip (guestBase sharedBase fbOff seq : UInt64) : BaseIO Bool := do
  if !(← isCapabilityAllowed "fb.flip") then return false
  if guestBase == 0 || (fbOff &&& 15) != 0 then return false
  let (vpW, vpH) ← match ← Oled.activeSurfaceRef.get with
    | some s => pure (s.width, s.height)
    | none => pure ((1080 : UInt32), (2424 : UInt32))
  if vpW == 0 || vpH <= Oled.trustedTopY then return false
  let frameBytes : UInt64 := vpW.toUInt64 * vpH.toUInt64 * 4
  if fbOff + frameBytes < fbOff || fbOff + frameBytes > Stage2.guestSize then return false
  if sharedBase != 0 then
    Hal.dcacheCivac (sharedBase + 432) 32
    let flipMagic ← Hal.rd64 (sharedBase + 432)
    if flipMagic == 0x464C4950 then -- "FLIP"
      let dirtyXY ← Hal.rd64 (sharedBase + 440)
      let dirtyWH ← Hal.rd64 (sharedBase + 448)
      let dx := (dirtyXY &&& 0xFFFFFFFF).toUInt32
      let dy := ((dirtyXY >>> 32) &&& 0xFFFFFFFF).toUInt32
      let dw := (dirtyWH &&& 0xFFFFFFFF).toUInt32
      let dh := ((dirtyWH >>> 32) &&& 0xFFFFFFFF).toUInt32
      if !Oled.isSplitTrustBandAllowed dy.toUInt64 then return false
      if dw == 0 || dh == 0 || dx + dw > vpW || dy + dh > vpH then return false
  let st ← brokerRef.get
  brokerRef.set { st with fbFlipCount := st.fbFlipCount + 1, lastFlipSeq := seq, lastFlipOff := fbOff }
  return true

/-- Pumps active `AudioRing` UL/DL PCM frames on hardware when a stream is open. -/
def pumpAudioIfActive : BaseIO Unit := do
  let st ← brokerRef.get
  if st.sharedBase == 0 || st.audioStagingPa == 0 then return ()
  let _ ← AudioRing.pumpDownlink st.sharedBase st.audioStagingPa st.audioHooks 2
  let _ ← AudioRing.pumpUplink st.sharedBase st.audioStagingPa st.audioHooks 2

/-! ## 9. Winnow `SILO_NV1` Persistence Compatibility (`NvConfig.lean` Bridge) -/

def takeWinnowKvDirty : BaseIO Bool := do
  let st ← brokerRef.get
  if st.winnowDirty then
    brokerRef.set { st with winnowDirty := false }
    return true
  return false

def takeMailVaultKvDirty : BaseIO Bool := do
  let st ← brokerRef.get
  if st.mailvaultDirty then
    brokerRef.set { st with mailvaultDirty := false }
    return true
  return false

structure MailVaultPersistCfg where
  zoneOff  : UInt32 := 0
  httpIp   : UInt32 := 0
  httpPort : UInt16 := 0
  origin   : ByteArray := ByteArray.emptyWithCapacity 0
  spkiPin  : ByteArray := ByteArray.emptyWithCapacity 0
  cfId     : ByteArray := ByteArray.emptyWithCapacity 0
  cfSec    : ByteArray := ByteArray.emptyWithCapacity 0
  devId    : ByteArray := ByteArray.emptyWithCapacity 0
  devSec   : ByteArray := ByteArray.emptyWithCapacity 0
  devKey   : ByteArray := ByteArray.emptyWithCapacity 0
  devName  : ByteArray := ByteArray.emptyWithCapacity 0
  hwKeyRec : ByteArray := ByteArray.emptyWithCapacity 0
  keysJson : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

def exportMailVaultPersistCfg : BaseIO MailVaultPersistCfg := do
  let st ← brokerRef.get
  let emptyB := ByteArray.emptyWithCapacity 0
  let some sr := st.storeRef? | return {}
  let app := mailvaultAppId
  let getKc (k : String) (maxLen : Nat) : BaseIO ByteArray := do
    match ← VaultStore.getKeychain sr app app k with
    | .ok b => return if b.size <= maxLen then b else emptyB
    | .error _ => return emptyB
  let origin ← getKc "mv_origin" 128
  let devId  ← getKc "mv_device_id" 64
  let devSec ←
    match ← VaultStore.getKeychain sr app app "mv_device_secret" with
    | .ok b => pure (if b.size == 32 then b else emptyB)
    | .error _ => pure emptyB
  let devKey ←
    match ← VaultStore.getKeychain sr app app "mv_device_key" with
    | .ok b => pure (if b.size == 32 then b else emptyB)
    | .error _ => pure emptyB
  let devName  ← getKc "mv_device_name" 64
  let keysJson ← getKc "mv_keys_json" 1024
  let zoneOff : UInt32 ←
    match ← VaultStore.getKeychain sr app app "mv_zone_sec" with
    | .ok b => pure (if b.size == 4 then SiloPlatform.read32Le b 0 else 0)
    | .error _ => pure 0
  let hwKeyRec ←
    match ← VaultStore.getWrappedKey sr app "mv_device_hw_key" with
    | .ok b => pure (if b.size >= 73 && b.size <= 128 then b else emptyB)
    | .error _ => pure emptyB
  let (cfId, cfSec) ←
    match ← getAppCfAccessCreds app with
    | some (cid, csec) =>
      let b1 := cid.toUTF8
      let b2 := csec.toUTF8
      pure (if b1.size <= 128 then b1 else emptyB, if b2.size <= 128 then b2 else emptyB)
    | none => pure (emptyB, emptyB)
  let pol := findPolicy st.policies app
  let (spkiPin, httpIp, httpPort) :=
    match pol.httpOrigins with
    | o :: _ =>
      let pin := if o.spkiPinSha256.size == 32 then o.spkiPinSha256 else emptyB
      let hp : UInt16 := if o.overrideIp != 0 then o.port else 0
      (pin, o.overrideIp, hp)
    | [] => (emptyB, 0, 0)
  return {
    zoneOff := zoneOff
    httpIp := httpIp
    httpPort := httpPort
    origin := origin
    spkiPin := spkiPin
    cfId := cfId
    cfSec := cfSec
    devId := devId
    devSec := devSec
    devKey := devKey
    devName := devName
    hwKeyRec := hwKeyRec
    keysJson := keysJson
  }

def importMailVaultPersistCfg (c : MailVaultPersistCfg) : BaseIO Unit := do
  let st ← brokerRef.get
  let sr ← match st.storeRef? with
    | some r => pure r
    | none =>
      let (be, _) ← VaultStore.mkRamBackend
      let r ← VaultStore.init be
      let _ ← VaultStore.unlock r 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
      brokerRef.set { st with storeRef? := some r }
      pure r
  let app := mailvaultAppId
  putOrDelKeychain sr app "mv_origin" c.origin
  putOrDelKeychain sr app "mv_device_id" c.devId
  putOrDelKeychain sr app "mv_device_secret" c.devSec
  putOrDelKeychain sr app "mv_device_key" c.devKey
  putOrDelKeychain sr app "mv_device_name" c.devName
  putOrDelKeychain sr app "mv_keys_json" c.keysJson
  if c.zoneOff != 0 || c.origin.size > 0 then
    putOrDelKeychain sr app "mv_zone_sec" (encodeU32Le4 c.zoneOff)
    let tzNeg := (c.zoneOff &&& 0x80000000) != 0
    let tzMag : UInt64 := if tzNeg then ((0 : UInt32) - c.zoneOff).toUInt64 else c.zoneOff.toUInt64
    setClockTimezone "UTC" tzNeg tzMag
  else
    let _ ← VaultStore.deleteKeychain sr app app "mv_zone_sec"
  if c.hwKeyRec.size >= 73 && c.hwKeyRec.size <= 128 then
    let _ ← VaultStore.putWrappedKey sr app "mv_device_hw_key" c.hwKeyRec
    let _ ← VaultStore.putKeychain sr app app "mv_device_key_id" "mv_device_hw_key".toUTF8
  else
    let _ ← VaultStore.deleteWrappedKey sr app "mv_device_hw_key"
    let _ ← VaultStore.deleteKeychain sr app app "mv_device_key_id"
  let cfIdStr := String.fromUTF8? c.cfId |>.getD ""
  let cfSecStr := String.fromUTF8? c.cfSec |>.getD ""
  let hasCf := !cfIdStr.isEmpty && !cfSecStr.isEmpty
  if hasCf then
    let _ ← setAppCfAccessCreds app cfIdStr cfSecStr
  else
    let ns := "cf_access:" ++ app
    let _ ← VaultStore.delete sr el2PolicyAppId ns "client_id"
    let _ ← VaultStore.delete sr el2PolicyAppId ns "client_secret"
  let originStr := String.fromUTF8? c.origin |>.getD ""
  let hasPin := c.spkiPin.size == 32
  match parseOriginHostPort? originStr with
  | some (scheme, host, port) =>
    let effScheme := if c.httpIp != 0 && !hasPin then "http" else scheme
    let effPort := if c.httpIp != 0 && c.httpPort != 0 then c.httpPort else port
    setAppOriginPolicy app {
      scheme := effScheme
      host := host
      port := effPort
      spkiPinSha256 := c.spkiPin
      injectCfAccess := hasCf
      overrideIp := c.httpIp
    } true
  | none =>
    let stP ← brokerRef.get
    let cur := findPolicy stP.policies app
    brokerRef.set { stP with policies := upsertPolicy stP.policies { cur with httpOrigins := [] } }
  let stNow ← brokerRef.get
  brokerRef.set { stNow with mailvaultDirty := false }

def exportWinnowPersistCfg : BaseIO (ByteArray × UInt32 × ByteArray × ByteArray) := do
  let st ← brokerRef.get
  let emptyB := ByteArray.emptyWithCapacity 0
  let some sr := st.storeRef?
    | return (emptyB, 0, emptyB, emptyB)
  let app := "com.btcswift.app"
  let mn := match ← VaultStore.getKeychain sr app app "signet_mnemonic" with
    | .ok b => if b.size <= 512 then b else emptyB
    | .error _ => emptyB
  let recvIdx : UInt32 := match ← VaultStore.getKeychain sr app app "signet_recv_idx" with
    | .ok b => (parseNatBytes? b |>.getD 0).toUInt32
    | .error _ => 0
  let host := match ← VaultStore.getKeychain sr el2PolicyAppId "winnow_nv" "signet_host" with
    | .ok b => if b.size <= 64 then b else emptyB
    | .error _ => emptyB
  let spki := match ← VaultStore.getKeychain sr el2PolicyAppId "winnow_nv" "signet_spki" with
    | .ok b => if b.size == 32 then b else emptyB
    | .error _ => emptyB
  return (mn, recvIdx, host, spki)

def importWinnowPersistCfg (mnemonic : @& ByteArray) (recvIdx : UInt32) (host spki : @& ByteArray) : BaseIO Unit := do
  let st ← brokerRef.get
  let sr ← match st.storeRef? with
    | some r => pure r
    | none =>
      let (be, _) ← VaultStore.mkRamBackend
      let r ← VaultStore.init be
      let _ ← VaultStore.unlock r 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
      brokerRef.set { st with storeRef? := some r }
      pure r
  let app := "com.btcswift.app"
  if mnemonic.size > 0 && mnemonic.size <= 512 then
    let _ ← VaultStore.putKeychain sr app app "signet_mnemonic" mnemonic
    let _ ← Btc.Signer.migrateLegacyKeychainMnemonic sr
  else
    let _ ← VaultStore.deleteKeychain sr app app "signet_mnemonic"
  if mnemonic.size > 0 || recvIdx > 0 then
    let _ ← VaultStore.putKeychain sr app app "signet_recv_idx" (Nat.repr recvIdx.toNat).toUTF8
  else
    let _ ← VaultStore.deleteKeychain sr app app "signet_recv_idx"
  if host.size > 0 && host.size <= 64 then
    let _ ← VaultStore.putKeychain sr el2PolicyAppId "winnow_nv" "signet_host" host
  else
    let _ ← VaultStore.deleteKeychain sr el2PolicyAppId "winnow_nv" "signet_host"
  if spki.size == 32 then
    let _ ← VaultStore.putKeychain sr el2PolicyAppId "winnow_nv" "signet_spki" spki
  else
    let _ ← VaultStore.deleteKeychain sr el2PolicyAppId "winnow_nv" "signet_spki"
  if host.size > 0 && spki.size == 32 then
    if let some hostStr := String.fromUTF8? host then
      setAppOriginPolicy app {
        scheme := "https"
        host := hostStr
        port := 443
        spkiPinSha256 := spki
        injectCfAccess := false
      }
  let stNow ← brokerRef.get
  brokerRef.set { stNow with winnowDirty := false }

/-! ## 10. End-to-End QEMU CapBroker Self-Test Suite -/

private def callRing (sharedBase : UInt64) (capId : UInt64) (capName : String) (args : JVal) : BaseIO (Option JVal) := do
  let req := JVal.obj [("id", .num false capId), ("name", .str capName), ("args", args)]
  let pushed ← pushJsonSlot (sharedBase + capReqRingOff) capId 0 (renderBytes req)
  if !pushed then return none
  let (proc, _, _) ← handleHvcCapCall 0 0
  if proc == 0 then return none
  match ← popJsonSlot (sharedBase + capRespRingOff) with
  | none => return none
  | some (outId, _, respBytes) =>
    if outId != capId then return none
    match parseBytes? respBytes with
    | none => return none
    | some j => return j.field? "result"

def exportBtcVaultEntropies : BaseIO (ByteArray × ByteArray) := do
  let st ← brokerRef.get
  let empty := ByteArray.emptyWithCapacity 0
  let some sr := st.storeRef? | return (empty, empty)
  Btc.Signer.exportPersistEntropies sr

def importBtcVaultEntropies (mainnetEnt signetEnt legacySignetMnemonic : @& ByteArray) : BaseIO Bool := do
  let st ← brokerRef.get
  let some sr := st.storeRef? | return false
  Btc.Signer.setStoreRef sr
  Btc.Signer.importPersistEntropies sr mainnetEnt signetEnt legacySignetMnemonic

private def testManifestKeysAndVault (sharedBase : UInt64) (mGood : @& ByteArray) : BaseIO Bool := do
  let mut ok := true
  let mDecOk := match decodeManifest mGood with
    | some d => d.appId == "test.silo.alpha" && ((d.capMask64 >>> 3) &&& 1) == 1 && ((d.capMask64 >>> 4) &&& 1) == 0
    | none => false
  let mForged := encodeManifest "test.silo.alpha" ["random.bytes"] (some 0xFFFFFFFFFFFFFFFF)
  let mForgeClamped := match decodeManifest mForged with
    | some d => d.capMask64 == ((1 : UInt64) <<< 7)
    | none => false
  let mReserved := encodeManifest "__el2_policy__" ["keychain.*"]
  let mReservedRej := (decodeManifest mReserved).isNone
  ok := ok && mDecOk && mForgeClamped && mReservedRej

  let instA ← installManifestBytes mGood
  ok := ok && instA.isSome
  let httpDenied ← callRing sharedBase 1 "http.get" (.obj [("url", .str "https://example.org/")])
  ok := ok && match httpDenied with
    | some r => r.fieldStr? "kind" == some "denied"
    | none => false

  let msgBytes := "hello cap broker".toUTF8
  let c1 ← callRing sharedBase 2 "key.create" (.obj [("key", .str "kA"), ("access", .str "unlocked"), ("hardware", .str "required")])
  let pubA? := c1.bind (·.fieldStr? "publicKey")
  let backedOk := c1.bind (·.fieldStr? "backed") == some "el2Vault"
  let p1 ← callRing sharedBase 3 "key.public" (.obj [("key", .str "kA")])
  let inf1 ← callRing sharedBase 4 "key.info" (.obj [("key", .str "kA")])
  let sig1 ← callRing sharedBase 5 "key.sign" (.obj [("key", .str "kA"), ("message", .str (bytesToHex msgBytes))])
  let sigHex? := sig1.bind (·.fieldStr? "signature")
  let sigValid := match pubA?.bind hexToBytes?, sigHex?.bind hexToBytes? with
    | some pub65, some sig64 =>
      KeyBackend.p256VerifyDigest pub65 (KeyBackend.sha256 msgBytes) sig64
    | _, _ => false
  ok := ok && backedOk && (p1.bind (·.fieldStr? "publicKey") == pubA?) &&
    (inf1.bind (·.fieldBool? "exists") == some true) && sigValid

  let kcAdd ← callRing sharedBase 6 "keychain.add" (.obj [("key", .str "tok"), ("value", .str "alpha_secret")])
  let kcDup ← callRing sharedBase 7 "keychain.add" (.obj [("key", .str "tok"), ("value", .str "overwrite")])
  let kcGet ← callRing sharedBase 8 "keychain.get" (.obj [("key", .str "tok")])
  let kcProt ← callRing sharedBase 9 "keychain.protect" (.obj [("key", .str "tok")])
  let kcAttr ← callRing sharedBase 10 "keychain.attributes" (.obj [("key", .str "tok")])
  ok := ok &&
    (kcAdd.bind (·.fieldBool? "ok") == some true) &&
    (kcDup.bind (·.fieldBool? "exists") == some true) &&
    (kcGet.bind (·.fieldStr? "value") == some "alpha_secret") &&
    (kcProt.bind (·.fieldBool? "changed") == some true) &&
    (kcAttr.bind (·.fieldBool? "userPresence") == some true)

  let mBeta := encodeManifest "test.silo.beta" ["key.*", "keychain.*"]
  let _ ← installManifestBytes mBeta
  let crossKc ← callRing sharedBase 11 "keychain.get" (.obj [("key", .str "tok")])
  let crossKey ← callRing sharedBase 12 "key.public" (.obj [("key", .str "kA")])
  let c2 ← callRing sharedBase 13 "key.create" (.obj [("key", .str "kB")])
  let pubB? := c2.bind (·.fieldStr? "publicKey")
  let dhB ← match pubA? with
    | some pa => callRing sharedBase 14 "key.agree" (.obj [("key", .str "kB"), ("peerPublicKey", .str pa)])
    | none => pure none
  let _ ← installManifestBytes mGood
  let dhA ← match pubB? with
    | some pb => callRing sharedBase 15 "key.agree" (.obj [("key", .str "kA"), ("peerPublicKey", .str pb)])
    | none => pure none
  let dhMatch := match dhA.bind (·.fieldStr? "sharedSecret"), dhB.bind (·.fieldStr? "sharedSecret") with
    | some a, some b => a == b && a.length == 64
    | _, _ => false
  ok := ok &&
    (crossKc.bind (·.fieldSigned? "status") == some (true, 25300)) &&
    (crossKey.bind (·.fieldStr? "error") == some "notFound") &&
    dhMatch

  let kDel ← callRing sharedBase 16 "key.delete" (.obj [("key", .str "kA")])
  let kGone ← callRing sharedBase 17 "key.info" (.obj [("key", .str "kA")])
  -- Verify #178 key.publicKey + alg:"p256" + enclave.seal/unseal + AAD + tamper + cross-app + >16KiB
  let mEncA := encodeManifest "test.silo.alpha" ["key.*", "enclave.*", "keychain.*"]
  let _ ← installManifestBytes mEncA
  let c178 ← callRing sharedBase 101 "key.create" (.obj [("key", .str "k178"), ("alg", .str "p256"), ("hardware", .str "required")])
  let p178 ← callRing sharedBase 102 "key.publicKey" (.obj [("key", .str "k178")])
  let ptBytes := "silo-enclave-secret-178".toUTF8
  let aadBytes := "ctx-aad-v1".toUTF8
  let aadBad := "ctx-aad-v2".toUTF8
  let sealedR ← callRing sharedBase 103 "enclave.seal" (.obj [
    ("key", .str "encK"), ("plaintext", .str (bytesToHex ptBytes)), ("aad", .str (bytesToHex aadBytes))
  ])
  let blobHex? := sealedR.bind (·.fieldStr? "blob")
  let unsealOk ← match blobHex? with
    | some bh =>
      let r ← callRing sharedBase 104 "enclave.unseal" (.obj [
        ("key", .str "encK"), ("blob", .str bh), ("aad", .str (bytesToHex aadBytes))
      ])
      pure (r.bind (·.fieldStr? "plaintext") == some (bytesToHex ptBytes) &&
            r.bind (·.fieldStr? "backed") == some "el2Vault")
    | none => pure false
  let aadFail ← match blobHex? with
    | some bh =>
      let r ← callRing sharedBase 105 "enclave.unseal" (.obj [
        ("key", .str "encK"), ("blob", .str bh), ("aad", .str (bytesToHex aadBad))
      ])
      pure (r.bind (·.fieldBool? "ok") == some false)
    | none => pure false
  let tamperFail ← match blobHex?.bind hexToBytes? with
    | some bs =>
      let flipped := bs.set! (bs.size - 1) (bs.get! (bs.size - 1) ^^^ 0x01)
      let r ← callRing sharedBase 106 "enclave.unseal" (.obj [
        ("key", .str "encK"), ("blob", .str (bytesToHex flipped)), ("aad", .str (bytesToHex aadBytes))
      ])
      pure (r.bind (·.fieldBool? "ok") == some false)
    | none => pure false
  let bigPt := ByteArray.mk (Array.replicate 16385 0x41)
  let _ ← installManifestBytes mEncA
  let (_, bigFailRes) ← dispatchCapability "enclave.seal" (.obj [
    ("key", .str "encK"), ("plaintext", .str (bytesToHex bigPt))
  ])
  let mEncB := encodeManifest "test.silo.beta" ["enclave.*"]
  let _ ← installManifestBytes mEncB
  let crossUnseal ← match blobHex? with
    | some bh =>
      let r ← callRing sharedBase 108 "enclave.unseal" (.obj [
        ("key", .str "encK"), ("blob", .str bh), ("aad", .str (bytesToHex aadBytes))
      ])
      pure (r.bind (·.fieldBool? "ok") == some false)
    | none => pure false
  let encOk :=
    (c178.bind (·.fieldStr? "alg") == some "p256") &&
    (p178.bind (·.fieldStr? "alg") == some "p256") &&
    (p178.bind (·.fieldStr? "publicKey") == c178.bind (·.fieldStr? "publicKey")) &&
    unsealOk && aadFail && tamperFail && crossUnseal &&
    (bigFailRes.fieldBool? "ok" == some false)
  let _ ← installManifestBytes mGood
  let retOk := ok && (kDel.bind (·.fieldBool? "ok") == some true) && (kGone.bind (·.fieldBool? "exists") == some false) && encOk
  return retOk

private def mkTestPin32 (b : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for _ in [:32] do
    out := out.push b
  return out

private def mkTestSmvcBlob : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 256
  b := pushU32Le b smvcMagic
  b := pushU16Le b smvcVersion
  b := pushU16Le b 0
  b := pushU32Le b 0
  b := pushU32Le b 0xFFFFC7C0 -- -14400 sec
  let pushU16B (dst : ByteArray) (src : @& ByteArray) : ByteArray :=
    pushBytes (pushU16Le dst src.size.toUInt16) src
  b := pushU16B b "https://mail.example.invalid".toUTF8
  b := pushU16B b (mkTestPin32 0x77)
  b := pushU16B b "smvc_cid".toUTF8
  b := pushU16B b "smvc_csec".toUTF8
  b := pushU16B b "dev0123456789abcdef".toUTF8
  b := pushU16B b (mkTestPin32 0x11)
  b := pushU16B b (ByteArray.emptyWithCapacity 0)
  b := pushU16B b "Silo Phone".toUTF8
  return b

private def testHttpClockAndPolicy (sharedBase : UInt64) : BaseIO Bool := do
  let mut ok := true
  let rngR ← callRing sharedBase 18 "random.bytes" (.obj [("count", .num false 32)])
  let rngOk := match rngR.bind (·.fieldStr? "hex") |>.bind hexToBytes? with
    | some bs => bs.size == 32
    | none => false
  let clkPre ← callRing sharedBase 19 "clock.now" (.obj [])
  let clkPreOk := clkPre.bind (·.fieldStr? "wallSource") == some "none"
  let dateVecOk :=
    parseHttpDateToEpochMs? "Thu, 01 Jan 1970 00:00:00 GMT" == some 0 &&
    parseHttpDateToEpochMs? "Thu, 17 Dec 2026 18:30:00 GMT" == some 1797532200000 &&
    parseHttpDateToEpochMs? "Wed, 21 Oct 2015 07:28:00 GMT" == some 1445412480000 &&
    parseHttpDateToEpochMs? "Fri, 29 Feb 2024 12:00:00 GMT" == some 1709208000000 &&
    parseHttpDateToEpochMs? "Sat, 29 Feb 2025 12:00:00 GMT" == none

  let mvManifest := encodeManifest "nu.wuli.mailvault" ["key.*", "keychain.*", "http.*", "random.bytes", "clock.*", "timezone"]
  let _ ← installManifestBytes mvManifest
  let mvPin := mkTestPin32 0x42
  setAppOriginPolicy "nu.wuli.mailvault" {
    scheme := "https"
    host := "mail.example.invalid"
    port := 443
    spkiPinSha256 := mvPin
    injectCfAccess := true
  }
  let cfSet ← setAppCfAccessCreds "nu.wuli.mailvault" "cid_el2_secret" "csec_el2_secret"
  let seenHeadersRef : IO.Ref (List (String × String)) ← IO.mkRef []
  let stNow ← brokerRef.get
  brokerRef.set {
    stNow with
    mockHttpFn? := some fun req => do
      seenHeadersRef.set req.headers
      return some (200, [("Date", "Thu, 17 Dec 2026 18:30:00 GMT")], "{\"ok\":true}".toUTF8)
  }
  let httpBadOrigin ← callRing sharedBase 20 "http.get" (.obj [("url", .str "https://evil.example.invalid/steal")])
  let httpGoodOrigin ← callRing sharedBase 21 "http.request" (.obj [
    ("url", .str "https://mail.example.invalid/api/v1/inbox"),
    ("method", .str "POST"),
    ("headers", .obj [("CF-Access-Client-Id", .str "spoofed")]),
    ("body", .str (bytesToHex "ping".toUTF8))
  ])
  let seenHdrs ← seenHeadersRef.get
  let cfInjectedOk :=
    seenHdrs.any (fun (k, v) => k == "CF-Access-Client-Id" && v == "cid_el2_secret") &&
    seenHdrs.any (fun (k, v) => k == "CF-Access-Client-Secret" && v == "csec_el2_secret") &&
    !(seenHdrs.any (fun (_, v) => v == "spoofed"))
  let clkPost ← callRing sharedBase 22 "clock.now" (.obj [])
  let clkAnchoredOk :=
    clkPost.bind (·.fieldStr? "wallSource") == some "http" &&
    match clkPost.bind (·.fieldUInt64? "wallMs") with
    | some w => w >= 1797532200000
    | none => false
  let tzR ← callRing sharedBase 23 "clock.timezone" (.obj [])
  let tzOk := tzR.bind (·.fieldStr? "id") == some "UTC"
  -- Verify cross-app isolation: Winnow (`com.btcswift.app`) vs MailVault (`nu.wuli.mailvault`)
  let winManifest := encodeManifest "com.btcswift.app" ["key.*", "keychain.*", "http.*", "random.bytes", "clock.now", "timezone", "fb.flip"]
  let _ ← installManifestBytes winManifest
  let winBlockedMn ← callRing sharedBase 35 "keychain.set" (.obj [("service", .str "com.btcswift.app"), ("key", .str "signet_mnemonic"), ("value", .str "blocked")])
  let winKcSet ← callRing sharedBase 36 "keychain.set" (.obj [("service", .str "com.btcswift.app"), ("key", .str "winnow_pref"), ("value", .str "winnow_secret_pref")])
  let winKeyCr ← callRing sharedBase 37 "key.create" (.obj [("key", .str "winnow_hw_k")])
  let _ ← installManifestBytes mvManifest
  let mvReadWinKc ← callRing sharedBase 38 "keychain.get" (.obj [("service", .str "com.btcswift.app"), ("key", .str "winnow_pref")])
  let mvReadWinKey ← callRing sharedBase 39 "key.public" (.obj [("key", .str "winnow_hw_k")])
  let mvDenyCam ← callRing sharedBase 40 "camera.list" (.obj [])
  let mvDenyAud ← callRing sharedBase 41 "audio.open" (.obj [("direction", .str "duplex")])
  let mvDenyBle ← callRing sharedBase 42 "ble.state" (.obj [])
  let mvIsoOk :=
    (winBlockedMn.bind (·.fieldBool? "ok") == some false) &&
    (winKcSet.bind (·.fieldBool? "ok") == some true) &&
    (winKeyCr.bind (·.fieldBool? "ok") == some true) &&
    (mvReadWinKc.bind (·.fieldSigned? "status") == some (true, 25300)) &&
    (mvReadWinKey.bind (·.fieldStr? "error") == some "notFound") &&
    (mvDenyCam.bind (·.fieldStr? "kind") == some "denied") &&
    (mvDenyAud.bind (·.fieldStr? "kind") == some "denied") &&
    (mvDenyBle.bind (·.fieldStr? "kind") == some "denied")
  -- Verify SMVC provisioning through CapBroker (origin + SPKI + CF-Access + VaultStore + timezone)
  let smvcMsg ← provisionMailVaultSmvc mkTestSmvcBlob
  let mvSmvcOrigin ← callRing sharedBase 43 "keychain.get" (.obj [("service", .str mailvaultAppId), ("key", .str "mv_origin")])
  let mvSmvcTz ← callRing sharedBase 44 "clock.timezone" (.obj [])
  let smvcOk :=
    hasPrefixStr smvcMsg "MV CFG: OK" &&
    (mvSmvcOrigin.bind (·.fieldStr? "value") == some "https://mail.example.invalid") &&
    (mvSmvcTz.bind (·.fieldSigned? "offset") == some (true, 14400))
  let stClearMock ← brokerRef.get
  brokerRef.set { stClearMock with mockHttpFn? := none }
  ok := ok && rngOk && clkPreOk && dateVecOk && cfSet &&
    (httpBadOrigin.bind (·.fieldStr? "error") == some "origin-denied") &&
    (httpGoodOrigin.bind (·.fieldUInt64? "status") == some 200) &&
    cfInjectedOk && clkAnchoredOk && tzOk && mvIsoOk && smvcOk
  return ok

private def testMediaBleAndFlip (sharedBase guestBase : UInt64) (mGood : @& ByteArray) : BaseIO Bool := do
  let mut ok := true
  let _ ← installManifestBytes mGood
  let audOpen ← callRing sharedBase 24 "audio.open" (.obj [("direction", .str "duplex"), ("sampleRate", .num false 8000), ("channels", .num false 1), ("frameSamples", .num false 160)])
  let audH? := audOpen.bind (·.fieldUInt64? "handle")
  let audRt ← match audH? with
    | some h => callRing sharedBase 25 "audio.setRoute" (.obj [("handle", .num false h), ("route", .str "speaker")])
    | none => pure none
  let audGn ← match audH? with
    | some h => callRing sharedBase 26 "audio.setGain" (.obj [("handle", .num false h), ("gainQ8", .num true 3072)])
    | none => pure none
  let audCls ← match audH? with
    | some h => callRing sharedBase 27 "audio.close" (.obj [("handle", .num false h)])
    | none => pure none
  ok := ok &&
    (audOpen.bind (·.fieldUInt64? "ringOff") == some AudioRing.audioUlRingOff) &&
    (audRt.bind (·.fieldBool? "ok") == some true) &&
    (audGn.bind (·.fieldBool? "ok") == some true) &&
    (audCls.bind (·.fieldBool? "ok") == some true)

  let camList ← callRing sharedBase 28 "camera.list" (.obj [])
  let camOpen ← callRing sharedBase 29 "camera.open" (.obj [("sensorId", .num false 2), ("width", .num false 1920), ("height", .num false 1080), ("format", .str "raw10")])
  let camH? := camOpen.bind (·.fieldUInt64? "handle")
  let privOn ← CameraRing.isCameraPrivacyActive
  let _ ← CameraRing.notifyWdmaFrameReady sharedBase 0 1234
  let camAcq ← match camH? with
    | some h => callRing sharedBase 30 "camera.acquireFrame" (.obj [("handle", .num false h)])
    | none => pure none
  let camRel ← match camH?, camAcq.bind (·.fieldUInt64? "bufIdx") with
    | some h, some bi => callRing sharedBase 31 "camera.releaseFrame" (.obj [("handle", .num false h), ("bufIdx", .num false bi)])
    | _, _ => pure none
  let camCls ← match camH? with
    | some h => callRing sharedBase 32 "camera.close" (.obj [("handle", .num false h)])
    | none => pure none
  let privOff ← CameraRing.isCameraPrivacyActive
  ok := ok &&
    (camList.bind (·.fieldBool? "ok") == some true) &&
    (camOpen.bind (·.fieldUInt64? "buf1Off") == some CameraRing.camBuf1DefaultOff) &&
    privOn &&
    (camAcq.bind (·.fieldUInt64? "bufIdx") == some 0) &&
    (camRel.bind (·.fieldBool? "ok") == some true) &&
    (camCls.bind (·.fieldBool? "ok") == some true) &&
    !privOff

  let bleSt ← callRing sharedBase 33 "ble.state" (.obj [])
  let bleSc ← callRing sharedBase 34 "ble.scan" (.obj [("services", .arr [])])
  let bleConn ← callRing sharedBase 35 "ble.connect" (.obj [("services", .arr [])])
  ok := ok &&
    (bleSt.bind (·.fieldStr? "state") == some "unsupported") &&
    (bleSc.bind (·.fieldStr? "error") == some "unsupported") &&
    (bleConn.bind (·.fieldStr? "error") == some "unsupported")

  Hal.wr64 (sharedBase + 432) 0
  Hal.wr64 (sharedBase + 440) 0
  Hal.wr64 (sharedBase + 448) 0
  Hal.dcacheCivac (sharedBase + 432) 32
  let flipGood ← handleHvcFbFlip guestBase sharedBase 0x00500000 1
  let flipUnaligned ← handleHvcFbFlip guestBase sharedBase 0x00500004 2
  let flipOob ← handleHvcFbFlip guestBase sharedBase 0x03F00000 3
  Hal.wr64 (sharedBase + 432) 0x464C4950
  Hal.wr64 (sharedBase + 440) ((40 : UInt64) <<< 32)
  Hal.wr64 (sharedBase + 448) (((100 : UInt64) <<< 32) ||| 100)
  Hal.dcacheCivac (sharedBase + 432) 32
  let flipBadRect ← handleHvcFbFlip guestBase sharedBase 0x00500000 4
  Hal.wr64 (sharedBase + 432) 0
  Hal.wr64 (sharedBase + 440) 0
  Hal.wr64 (sharedBase + 448) 0
  Hal.dcacheCivac (sharedBase + 432) 32
  return ok && flipGood && !flipUnaligned && !flipOob && !flipBadRect

private def mkTestCloudCfgBlob (pin32 : @& ByteArray) : ByteArray := Id.run do
  let host := "backup.example.invalid".toUTF8
  let dev := "komodo-qemu".toUTF8
  let mut b := ByteArray.emptyWithCapacity (10 + host.size + dev.size + pin32.size)
  b := b.push 1 -- https=1
  b := pushU32Le b 0
  b := pushU16Le b 443
  b := b.push host.size.toUInt8
  b := b.push dev.size.toUInt8
  b := b.push pin32.size.toUInt8
  b := pushBytes b host
  b := pushBytes b dev
  b := pushBytes b pin32
  return b

private def testCloudKitBackup (sharedBase : UInt64) : BaseIO Bool := do
  let mCloud := encodeManifest "test.silo.alpha" ["cloudkit.*"]
  let _ ← installManifestBytes mCloud
  let _ ← clearCloudBackupCfg
  let noAcct ← callRing sharedBase 60 "cloudkit.account" (.obj [])
  let noAcctOk := noAcct.bind (·.fieldStr? "status") == some "noAccount"

  let pin := mkTestPin32 0x77
  let provMsg ← provisionCloudBackupBlob (mkTestCloudCfgBlob pin)
  let provOk := hasPrefixStr provMsg "CLOUD CFG: OK"
  let pubOpt ← ensureCloudDevicePubkey
  let sigOkRef ← IO.mkRef true
  let stPre ← brokerRef.get
  brokerRef.set {
    stPre with
    mockHttpFn? := some fun req => do
      let getHdr (k : String) : String :=
        match req.headers.find? (fun p => asciiLowerStr p.1 == asciiLowerStr k) with
        | some (_, v) => v
        | none => ""
      let ts := getHdr "X-Silo-Timestamp"
      let sigHex := getHdr "X-Silo-Signature"
      let shaHex := getHdr "X-Silo-Body-Sha256"
      let dev := getHdr "X-Silo-Device"
      let method :=
        if req.path == "/v1/account" then "GET"
        else if req.path == "/v1/query" then "POST"
        else if hasSubstr req.path "format=json" then "GET"
        else if req.body.size == 0 then "DELETE"
        else "PUT"
      let actualSha := bytesToHex (KeyBackend.sha256 req.body)
      let canonical := "SILO-BACKUP-V1\n" ++ method ++ "\n" ++ req.path ++ "\n" ++ ts ++ "\n" ++ shaHex
      let verified := match pubOpt, hexToBytes? sigHex with
        | some pub65, some sig64 =>
          dev == "komodo-qemu" && shaHex == actualSha &&
          KeyBackend.p256VerifyDigest pub65 (KeyBackend.sha256 canonical.toUTF8) sig64
        | _, _ => false
      if !verified then sigOkRef.set false
      let hdrs := [("Date", "Thu, 24 Dec 2026 16:00:00 GMT")]
      if req.path == "/v1/account" then
        return some (200, hdrs, "{\"status\":\"available\",\"user\":\"komodo-qemu\"}".toUTF8)
      else if req.path == "/v1/query" then
        return some (200, hdrs, "{\"ok\":true,\"records\":[{\"name\":\"r1\",\"type\":\"Wallet\",\"etag\":\"e1\",\"fields\":{\"v\":3}}]}".toUTF8)
      else if hasSubstr req.path "conflict" then
        return some (409, hdrs, "{\"ok\":false,\"error\":\"serverRecordChanged\",\"currentEtag\":\"e9\"}".toUTF8)
      else if hasSubstr req.path "format=json" then
        return some (200, hdrs, "{\"ok\":true,\"name\":\"r1\",\"type\":\"Wallet\",\"etag\":\"e1\",\"sizeBytes\":2,\"fields\":{\"v\":3},\"assetHex\":\"beef\"}".toUTF8)
      else if req.body.size == 0 then
        return some (200, hdrs, "{\"ok\":true,\"deleted\":true}".toUTF8)
      else
        return some (200, hdrs, "{\"ok\":true,\"etag\":\"e1\",\"sizeBytes\":2}".toUTF8)
  }

  let acct ← callRing sharedBase 61 "cloudkit.account" (.obj [])
  let saved ← callRing sharedBase 62 "cloudkit.save" (.obj [
    ("type", .str "Wallet"), ("name", .str "r1"), ("fields", .obj [("v", .num false 3)]), ("asset", .str "beef")
  ])
  let conf ← callRing sharedBase 63 "cloudkit.save" (.obj [
    ("type", .str "Wallet"), ("name", .str "conflict"), ("ifMatch", .str "stale"), ("asset", .str "beef")
  ])
  let qry ← callRing sharedBase 64 "cloudkit.query" (.obj [("type", .str "Wallet")])
  let loaded ← callRing sharedBase 65 "cloudkit.load" (.obj [("type", .str "Wallet"), ("name", .str "r1")])
  let del ← callRing sharedBase 66 "cloudkit.delete" (.obj [("type", .str "Wallet"), ("name", .str "r1")])

  let stClr ← brokerRef.get
  brokerRef.set { stClr with mockHttpFn? := none }
  let _ ← clearCloudBackupCfg
  let allSigsValid ← sigOkRef.get
  return noAcctOk && provOk && allSigsValid &&
    (acct.bind (·.fieldStr? "status") == some "available") &&
    (saved.bind (·.fieldBool? "ok") == some true) &&
    (conf.bind (·.fieldStr? "error") == some "serverRecordChanged") &&
    (qry.bind (·.fieldBool? "ok") == some true) &&
    (loaded.bind (·.fieldStr? "asset") == some "beef") &&
    (del.bind (·.fieldBool? "deleted") == some true)

def selfTestCapBroker (sharedBase guestBase scratchBase : UInt64) : BaseIO Bool := do
  if sharedBase == 0 || guestBase == 0 then return false
  let stPre ← brokerRef.get
  initContext sharedBase guestBase scratchBase true stPre.isStallion none stPre.wRef?
  let mGood := encodeManifest "test.silo.alpha" ["key.*", "keychain.*", "random.bytes", "clock.*", "audio.*", "camera.*", "ble.*", "fb.flip"]
  let ok1 ← testManifestKeysAndVault sharedBase mGood
  let ok2 ← testHttpClockAndPolicy sharedBase
  let ok3 ← testMediaBleAndFlip sharedBase guestBase mGood
  let ok4 ← testCloudKitBackup sharedBase
  let ok := ok1 && ok2 && ok3 && ok4
  let stAfter ← brokerRef.get
  initContext sharedBase guestBase scratchBase true stAfter.isStallion none stAfter.wRef?

  Console.puts scratchBase "QEMU CapBroker  : "
  Console.println scratchBase (if ok then "PASS (TLV/9-caps/Key/Vault/CloudKit/Date/Flip)" else "FAIL")
  return ok

end CapBroker

end SiloEl2
