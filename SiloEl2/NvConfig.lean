import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Ufs
import SiloEl2.Vault
import SiloEl2.AeadKdf
import SiloEl2.WifiS2mpu
import SiloEl2.WifiPcie
import SiloEl2.WifiBoot
import SiloEl2.Beeper
import SiloEl2.VoiceCall
import SiloEl2.ServiceHvcs
import SiloEl2.CapBroker
import SiloEl2.TwoSlots

/-! Cold-Reboot Encrypted Configuration Manager (`SILO_NV2` on LUN0 `klog` tail A/B slots,
    protected by RFC 5869 HKDF-SHA256 + RFC 8439 ChaCha20-Poly1305 AEAD). -/

namespace SiloEl2

namespace NvConfig

def nvPartName : String := "klog"
private def snvcMagic : UInt32 := 0x43564E53 -- "SNVC" LE
private def snvcVersion : UInt16 := 1

structure NvCfg where
  wifiAutoJoin : Bool := false
  wifiDevKey   : UInt64 := 0
  wifiSsid     : ByteArray := ByteArray.emptyWithCapacity 0
  wifiPsk      : ByteArray := ByteArray.emptyWithCapacity 0

  beeperCfg     : Bool := false
  beeperTls     : Bool := false
  beeperHostIp  : UInt32 := 0
  beeperWanIp   : UInt32 := 0
  beeperPort    : UInt16 := 23373
  beeperPubHost : ByteArray := ByteArray.emptyWithCapacity 0
  beeperSpkiPin : ByteArray := ByteArray.emptyWithCapacity 0
  beeperToken   : ByteArray := ByteArray.emptyWithCapacity 0

  sipCfg     : Bool := false
  sipMode    : UInt8 := 0
  sipGwIp    : UInt32 := 0
  sipGwPort  : UInt16 := 5060
  sipHost    : ByteArray := ByteArray.emptyWithCapacity 0
  sipDomain  : ByteArray := ByteArray.emptyWithCapacity 0
  sipUser    : ByteArray := ByteArray.emptyWithCapacity 0
  sipPass    : ByteArray := ByteArray.emptyWithCapacity 0
  sipSpkiPin : ByteArray := ByteArray.emptyWithCapacity 0

  vaultPinLo    : UInt32 := 0
  vaultPinHi    : UInt32 := 0
  vaultAttempts : UInt32 := 5
  vaultLocked   : Bool := false

  lockdown : Bool := true
  airplane : Bool := false
  wifiEn   : Bool := true
  autoModem : Bool := false

  signetRecvIdx  : UInt32 := 0
  signetMnemonic : ByteArray := ByteArray.emptyWithCapacity 0
  signetHost     : ByteArray := ByteArray.emptyWithCapacity 0
  signetSpki     : ByteArray := ByteArray.emptyWithCapacity 0

  mvCfg          : CapBroker.MailVaultPersistCfg := {}
  deriving Inhabited

initialize loadedOkRef  : IO.Ref Bool   ← IO.mkRef false
/-- The hash of the snapshot that both slots hold under the PIN in use, to see whether anything changed; `none` if
    that is not known. Not the snapshot itself: it holds the recovery words, and would keep them in memory after they
    are erased. -/
initialize lastSavedHashRef : IO.Ref (Option ByteArray) ← IO.mkRef none

private def bytesEq (a b : @& ByteArray) : Bool := a == b
/-- The slots were looked at, and hold no settings that the first save would destroy. -/
initialize slotsFreeRef : IO.Ref Bool   ← IO.mkRef false
/-- When a write to the flash last failed. Until one works, the flash does not hold what is in memory. -/
initialize failedAtRef  : IO.Ref (Option UInt64) ← IO.mkRef none
initialize lastSeqRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize lastSlotRef  : IO.Ref UInt64 ← IO.mkRef 1
initialize lastLbaRef   : IO.Ref UInt64 ← IO.mkRef 0
initialize lastWrResRef : IO.Ref UInt64 ← IO.mkRef 0
initialize lastErrRef   : IO.Ref String ← IO.mkRef "uninitialized"
initialize qemuSimRef   : IO.Ref Bool   ← IO.mkRef false
initialize autoModemRef : IO.Ref Bool   ← IO.mkRef false
initialize rootIkmRef   : IO.Ref (Option ByteArray) ← IO.mkRef none
initialize nonceCtrRef  : IO.Ref UInt64 ← IO.mkRef 1

/-- Provisions 256-bit (32-byte) root key material (IKM) for HKDF-SHA256 config encryption.
    Must be supplied from a hardware/Vault secret source (never derived solely from public GUID). -/
def setRootSecret (ikm32 : @& ByteArray) : BaseIO Bool := do
  if ikm32.size != 32 then return false
  let mut copy := ByteArray.emptyWithCapacity 32
  for i in [:32] do copy := copy.push (ikm32.get! i)
  rootIkmRef.set (some copy)
  -- What is on the flash is sealed under another key, so the next save has to write even if nothing changed.
  lastSavedHashRef.set none
  return true

def clearRootSecret : BaseIO Unit :=
  rootIkmRef.set none

def isRootSecretSet : BaseIO Bool :=
  return (← rootIkmRef.get).isSome

def isLoaded : BaseIO Bool :=
  loadedOkRef.get

/-- Iteration count for PBKDF2-HMAC-SHA256 boot PIN stretching (bound to UFS DiskGUID). -/
def pinKdfRounds : Nat := 4096

def isValidPinDigits (pinDigits : @& ByteArray) : Bool := Id.run do
  if pinDigits.size < 4 || pinDigits.size > 12 then return false
  for i in [:pinDigits.size] do
    let b := pinDigits.get! i
    if b < 0x30 || b > 0x39 then return false
  return true

private def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32Le (pushU32Le b v.toUInt32) (v >>> 32).toUInt32

/-- Derives a 256-bit `SILO_NV2` root IKM from a user boot PIN + per-device UFS DiskGUID
    via PBKDF2-HMAC-SHA256 (zero key material stored in flash or `boot_b`). -/
def derivePinRootSecretBytes (pinDigits : @& ByteArray) (g0 g1 : UInt64)
    (rounds : Nat := pinKdfRounds) : Option ByteArray :=
  if !isValidPinDigits pinDigits || rounds == 0 then none
  else
    let salt := pushU64Le (pushU64Le "SILO_NV2_PIN_PBKDF2_V1".toUTF8 g0) g1
    let dk := AeadKdf.pbkdf2HmacSha256 pinDigits salt rounds
    if dk.size == 32 then some dk else none

def getAutoModem : BaseIO Bool := autoModemRef.get
def setAutoModem (v : Bool) : BaseIO Unit := autoModemRef.set v

def setQemuSim (v : Bool) : BaseIO Unit :=
  qemuSimRef.set v

private def pushU16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

private def pushBytesU16 (b : ByteArray) (xs : @& ByteArray) (maxLen : Nat) : ByteArray := Id.run do
  let n := if xs.size <= maxLen then xs.size else maxLen
  let mut out := pushU16Le b n.toUInt16
  for i in [:n] do
    out := out.push (xs.get! i)
  return out

private def takeBytesU16 (b : @& ByteArray) (off maxLen : Nat) : Option (ByteArray × Nat) :=
  if off + 2 > b.size then none
  else
    let n := (SiloPlatform.read16Le b off).toNat
    if n > maxLen || off + 2 + n > b.size then none
    else
      let out := Id.run do
        let mut a := ByteArray.emptyWithCapacity n
        for i in [:n] do
          a := a.push (b.get! (off + 2 + i))
        return a
      some (out, off + 2 + n)

def encodeNvCfg (c : NvCfg) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 512
  b := pushU32Le b snvcMagic
  b := pushU16Le b snvcVersion
  let flags : UInt16 :=
    (if c.wifiAutoJoin then (1 : UInt16) else 0) |||
    (if c.beeperCfg then (2 : UInt16) else 0) |||
    (if c.beeperTls then (4 : UInt16) else 0) |||
    (if c.sipCfg then (8 : UInt16) else 0) |||
    (if c.vaultLocked then (16 : UInt16) else 0) |||
    (if c.lockdown then (32 : UInt16) else 0) |||
    (if c.airplane then (64 : UInt16) else 0) |||
    (if c.wifiEn then (128 : UInt16) else 0) |||
    (if c.autoModem then (256 : UInt16) else 0)
  b := pushU16Le b flags
  b := pushU64Le b c.wifiDevKey
  b := pushU32Le b c.beeperHostIp
  b := pushU32Le b c.beeperWanIp
  b := pushU16Le b c.beeperPort
  b := b.push c.sipMode
  b := b.push 0
  b := pushU32Le b c.sipGwIp
  b := pushU16Le b c.sipGwPort
  b := pushU16Le b 0
  b := pushU32Le b c.vaultPinLo
  b := pushU32Le b c.vaultPinHi
  b := pushU32Le b c.vaultAttempts
  b := pushBytesU16 b c.wifiSsid 32
  b := pushBytesU16 b c.wifiPsk 64
  b := pushBytesU16 b c.beeperPubHost 64
  b := pushBytesU16 b c.beeperSpkiPin 32
  b := pushBytesU16 b c.beeperToken 128
  b := pushBytesU16 b c.sipHost 64
  b := pushBytesU16 b c.sipDomain 64
  b := pushBytesU16 b c.sipUser 64
  b := pushBytesU16 b c.sipPass 96
  b := pushBytesU16 b c.sipSpkiPin 32
  b := pushU32Le b c.signetRecvIdx
  b := pushBytesU16 b c.signetMnemonic 512
  b := pushBytesU16 b c.signetHost 64
  b := pushBytesU16 b c.signetSpki 32
  b := pushU32Le b c.mvCfg.zoneOff
  b := pushU32Le b c.mvCfg.httpIp
  b := pushU16Le b c.mvCfg.httpPort
  b := pushBytesU16 b c.mvCfg.origin 128
  b := pushBytesU16 b c.mvCfg.spkiPin 32
  b := pushBytesU16 b c.mvCfg.cfId 128
  b := pushBytesU16 b c.mvCfg.cfSec 128
  b := pushBytesU16 b c.mvCfg.devId 64
  b := pushBytesU16 b c.mvCfg.devSec 32
  b := pushBytesU16 b c.mvCfg.devKey 32
  b := pushBytesU16 b c.mvCfg.devName 64
  b := pushBytesU16 b c.mvCfg.hwKeyRec 128
  b := pushBytesU16 b c.mvCfg.keysJson 1024
  return b

def decodeNvCfg (b : @& ByteArray) : Option NvCfg := do
  if b.size < 40 then none
  if SiloPlatform.read32Le b 0 != snvcMagic then none
  let ver := SiloPlatform.read16Le b 4
  if ver != snvcVersion && ver != 2 then none
  let flags := SiloPlatform.read16Le b 6
  let wifiDevKey := SiloPlatform.read64Le b 8
  let beeperHostIp := SiloPlatform.read32Le b 16
  let beeperWanIp := SiloPlatform.read32Le b 20
  let beeperPort := SiloPlatform.read16Le b 24
  let sipMode := b.get! 26
  let sipGwIp := SiloPlatform.read32Le b 28
  let sipGwPort := SiloPlatform.read16Le b 32
  let vaultPinLo := SiloPlatform.read32Le b 36
  let vaultPinHi := SiloPlatform.read32Le b 40
  let vaultAttempts := SiloPlatform.read32Le b 44
  let (wifiSsid, o1) ← takeBytesU16 b 48 32
  let (wifiPsk, o2) ← takeBytesU16 b o1 64
  let (beeperPubHost, o3) ← takeBytesU16 b o2 64
  let (beeperSpkiPin, o4) ← takeBytesU16 b o3 32
  let (beeperToken, o5) ← takeBytesU16 b o4 128
  let (sipHost, o6) ← takeBytesU16 b o5 64
  let (sipDomain, o7) ← takeBytesU16 b o6 64
  let (sipUser, o8) ← takeBytesU16 b o7 64
  let (sipPass, o9) ← takeBytesU16 b o8 96
  let (sipSpkiPin, o10) ← takeBytesU16 b o9 32
  -- Backwards-compatible with v1 snapshots that end right after sipSpkiPin,
  -- and v2 Winnow snapshots that end right after signetSpki
  let (signetRecvIdx, signetMnemonic, signetHost, signetSpki, oAfterWinnow) ←
    if o10 == b.size then
      some ((0 : UInt32), ByteArray.emptyWithCapacity 0, ByteArray.emptyWithCapacity 0, ByteArray.emptyWithCapacity 0, o10)
    else if o10 + 4 <= b.size then do
      let sIdx := SiloPlatform.read32Le b o10
      let (sMn, o11) ← takeBytesU16 b (o10 + 4) 512
      let (sHost, o12) ← takeBytesU16 b o11 64
      let (sSpki, o13) ← takeBytesU16 b o12 32
      some (sIdx, sMn, sHost, sSpki, o13)
    else
      none
  let mvCfg : CapBroker.MailVaultPersistCfg ←
    if oAfterWinnow == b.size then
      some {}
    else if oAfterWinnow + 10 <= b.size then do
      let mvZone := SiloPlatform.read32Le b oAfterWinnow
      let mvIp   := SiloPlatform.read32Le b (oAfterWinnow + 4)
      let mvPort := SiloPlatform.read16Le b (oAfterWinnow + 8)
      let (mvOrig, m1) ← takeBytesU16 b (oAfterWinnow + 10) 128
      let (mvPin,  m2) ← takeBytesU16 b m1 32
      let (mvCid,  m3) ← takeBytesU16 b m2 128
      let (mvCsec, m4) ← takeBytesU16 b m3 128
      let (mvDid,  m5) ← takeBytesU16 b m4 64
      let (mvDsec, m6) ← takeBytesU16 b m5 32
      let (mvDkey, m7) ← takeBytesU16 b m6 32
      let (mvDnam, m8) ← takeBytesU16 b m7 64
      let (mvHwk,  m9) ← takeBytesU16 b m8 128
      let (mvKj,   _)  ← takeBytesU16 b m9 1024
      some {
        zoneOff := mvZone
        httpIp := mvIp
        httpPort := mvPort
        origin := mvOrig
        spkiPin := mvPin
        cfId := mvCid
        cfSec := mvCsec
        devId := mvDid
        devSec := mvDsec
        devKey := mvDkey
        devName := mvDnam
        hwKeyRec := mvHwk
        keysJson := mvKj
      }
    else
      none
  some {
    wifiAutoJoin := (flags &&& 1) != 0
    wifiDevKey := wifiDevKey
    wifiSsid := wifiSsid
    wifiPsk := wifiPsk
    beeperCfg := (flags &&& 2) != 0
    beeperTls := (flags &&& 4) != 0
    beeperHostIp := beeperHostIp
    beeperWanIp := beeperWanIp
    beeperPort := beeperPort
    beeperPubHost := beeperPubHost
    beeperSpkiPin := beeperSpkiPin
    beeperToken := beeperToken
    sipCfg := (flags &&& 8) != 0
    sipMode := sipMode
    sipGwIp := sipGwIp
    sipGwPort := sipGwPort
    sipHost := sipHost
    sipDomain := sipDomain
    sipUser := sipUser
    sipPass := sipPass
    sipSpkiPin := sipSpkiPin
    vaultPinLo := vaultPinLo
    vaultPinHi := vaultPinHi
    vaultAttempts := vaultAttempts
    vaultLocked := (flags &&& 16) != 0
    lockdown := (flags &&& 32) != 0
    airplane := (flags &&& 64) != 0
    wifiEn := (flags &&& 128) != 0
    autoModem := (flags &&& 256) != 0
    signetRecvIdx := signetRecvIdx
    signetMnemonic := signetMnemonic
    signetHost := signetHost
    signetSpki := signetSpki
    mvCfg := mvCfg
  }

def nv2BlockBytes : Nat := 4096
def nv2HdrBytes   : Nat := 32
def nv2TagBytes   : Nat := 16
def nv2TagOff     : Nat := nv2BlockBytes - nv2TagBytes
def nv2MaxPtBytes : Nat := nv2BlockBytes - nv2HdrBytes - nv2TagBytes -- 4048 B
def nv2FormatVer  : UInt32 := 2
private def nv2KdfInfo : ByteArray := "SILO_NV2_CHACHA20_POLY1305_V1".toUTF8

/-- Derives a 256-bit `ChaCha20-Poly1305` config encryption key strictly via RFC 5869 HKDF-SHA256:
    `salt = DiskGUID (16 B)` (public per-device domain binding), `IKM = secret 256-bit root key`,
    `info = "SILO_NV2_CHACHA20_POLY1305_V1"`. Returns key inside `@* SecretBuffer`. -/
def deriveNvAeadKey (rootIkm : @& SecretBuffer) (g0 g1 : UInt64) : Option (@* SecretBuffer) :=
  if (SecretBuffer.size rootIkm).toNat != 32 then none
  else
    let salt := pushU64Le (pushU64Le (ByteArray.emptyWithCapacity 16) g0) g1
    AeadKdf.hkdfSha256Secret salt rootIkm nv2KdfInfo 32

private def mkFreshNonce12 (seq : UInt32) : BaseIO ByteArray := do
  let ticks ← Hal.cntpct
  let ctr ← nonceCtrRef.get
  nonceCtrRef.set (ctr + 1)
  let seed := pushU32Le (pushU64Le (pushU64Le "SILO_NV2_NONCE".toUTF8 ticks) ctr) seq
  let h := AeadKdf.sha256 seed
  let mut n12 := ByteArray.emptyWithCapacity 12
  n12 := pushU32Le n12 seq
  for i in [:8] do
    n12 := n12.push (h.get! i)
  return n12

/-- Seals `pt` (`<= 4048` B) into a 4096-byte `SILO_NV2` RFC 8439 ChaCha20-Poly1305 AEAD block.
    Header `[0..32)` (`magic || version || seq || nonce12 || ptLen`) is authenticated as AAD. -/
def sealNv2Block (key32 : @& SecretBuffer) (nonce12 : @& ByteArray) (seq : UInt32) (pt : @& ByteArray) :
    Option ByteArray := do
  if pt.size > nv2MaxPtBytes || nonce12.size != 12 then none
  let hdr := Id.run do
    let mut h := ByteArray.emptyWithCapacity nv2HdrBytes
    h := pushU64Le h Ufs.siloNv2Magic
    h := pushU32Le h nv2FormatVer
    h := pushU32Le h seq
    for i in [:12] do h := h.push (nonce12.get! i)
    h := pushU32Le h pt.size.toUInt32
    return h
  let (ct, tag16) ← AeadKdf.chacha20Poly1305Seal key32 nonce12 hdr pt
  if ct.size != pt.size || tag16.size != nv2TagBytes then none
  let blk := Id.run do
    let mut b := ByteArray.emptyWithCapacity nv2BlockBytes
    for i in [:nv2HdrBytes] do b := b.push (hdr.get! i)
    for i in [:ct.size] do b := b.push (ct.get! i)
    let padLen := nv2TagOff - nv2HdrBytes - ct.size
    for _ in [:padLen] do b := b.push 0
    for i in [:nv2TagBytes] do b := b.push (tag16.get! i)
    return b
  some blk

/-- Verifies `SILO_NV2` header AAD and constant-time Poly1305 tag before decrypting. -/
def openNv2Block (key32 : @& SecretBuffer) (blk : @& ByteArray) : Option (UInt32 × ByteArray) := do
  if blk.size != nv2BlockBytes then none
  if SiloPlatform.read64Le blk 0 != Ufs.siloNv2Magic then none
  if SiloPlatform.read32Le blk 8 != nv2FormatVer then none
  let seq := SiloPlatform.read32Le blk 12
  let ptLen := (SiloPlatform.read32Le blk 28).toNat
  if ptLen > nv2MaxPtBytes then none
  let hdr := Id.run do
    let mut h := ByteArray.emptyWithCapacity nv2HdrBytes
    for i in [:nv2HdrBytes] do h := h.push (blk.get! i)
    return h
  let nonce12 := Id.run do
    let mut n := ByteArray.emptyWithCapacity 12
    for i in [:12] do n := n.push (blk.get! (16 + i))
    return n
  let ct := Id.run do
    let mut c := ByteArray.emptyWithCapacity ptLen
    for i in [:ptLen] do c := c.push (blk.get! (nv2HdrBytes + i))
    return c
  let tag16 := Id.run do
    let mut t := ByteArray.emptyWithCapacity nv2TagBytes
    for i in [:nv2TagBytes] do t := t.push (blk.get! (nv2TagOff + i))
    return t
  let pt ← AeadKdf.chacha20Poly1305Open key32 nonce12 hdr ct tag16
  some (seq, pt)

private def pickNewestValid (key32 : @& SecretBuffer)
    (b0 b1 : Option (UInt64 × ByteArray)) : Option (UInt64 × UInt32 × UInt64 × NvCfg) :=
  let openSlot := fun (slot : UInt64) (ob : Option (UInt64 × ByteArray)) =>
    match ob with
    | none => none
    | some (lba, blk) =>
      match openNv2Block key32 blk with
      | none => none
      | some (seq, pt) =>
        match decodeNvCfg pt with
        | none => none
        | some cfg => some (slot, seq, lba, cfg)
  match openSlot 0 b0, openSlot 1 b1 with
  | some r0, some r1 => if r1.2.1 > r0.2.1 then some r1 else some r0
  | some r0, none => some r0
  | none, some r1 => some r1
  | none, none => none

/-- The other slot, next to the block that opened. -/
private inductive Beside where
  /-- It holds the same block. -/
  | same
  /-- Nothing in it is needed any more: an older state, or none. -/
  | stale
  /-- Something newer, which this PIN does not open: a PIN change that was cut short, or a write. -/
  | newer
  | unreadable

private def lookBeside (arena : @& Hal.UfsDmaArena) (slot : UInt64) (seq : UInt32) (blk : @& ByteArray) :
    BaseIO Beside := do
  let some (_, other) ← Ufs.readNvSlotRaw false arena nvPartName slot | return .unreadable
  if bytesEq other blk then return .same
  let isNv2 := SiloPlatform.read64Le other 0 == Ufs.siloNv2Magic
  return if isNv2 && SiloPlatform.read32Le other 12 > seq then .newer else .stale

private def initUfsArena (_scratchBase : UInt64) : BaseIO (Option Hal.UfsDmaArena) := do
  let _ ← WifiPcie.setAspmL1 false
  if (← Hal.probeRd32 0x13200000) == 0xDEADFA17 then
    lastErrRef.set "no_ufs_mmio"
    return none
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let alreadyUp ← Ufs.tryReuseAblLink false ufsArena
  if !alreadyUp then
    let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
      (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
    let wake ← Ufs.ufsWakeAndLinkup false
    if (wake >>> 32) != 1 then
      lastErrRef.set ("ufs_wake=" ++ Console.hex64Str wake)
      return none
    let _ ← Ufs.nopPing false ufsArena
    let _ ← Ufs.deviceInit false ufsArena
  return some ufsArena

/-- Whether the slots hold saved settings, so that a PIN has to be asked for. If one cannot be read, they may, and the
    answer is yes: a phone is never taken for a new one because of a bad read. -/
def hasSavedBlockOnUfs (scratchBase : UInt64) : BaseIO Bool := do
  if ← qemuSimRef.get then return false
  let some arena ← initUfsArena scratchBase | return false
  for slot in [0, 1] do
    match ← Ufs.readNvSlotRaw false arena nvPartName slot with
    | none => return true
    | some (_, blk) => if SiloPlatform.read64Le blk 0 == Ufs.siloNv2Magic then return true
  return false

/-- Stretches a 4..12-digit boot PIN with the live UFS DiskGUID salt via PBKDF2-HMAC-SHA256
    and installs the resulting 256-bit IKM into `rootIkmRef`. -/
def setRootSecretFromPin (scratchBase : UInt64) (pinDigits : @& ByteArray) : BaseIO Bool := do
  if !isValidPinDigits pinDigits then
    lastErrRef.set "bad_pin_format"
    return false
  let (g0, g1) ←
    if ← qemuSimRef.get then
      pure (0x51454D5553494C4F, 0x3030303030303031)
    else
      let some arena ← initUfsArena scratchBase | return false
      match ← Ufs.readGptDiskGuid false arena with
      | some gs => pure gs
      | none =>
        lastErrRef.set "no_gpt_guid"
        return false
  let rounds := if ← qemuSimRef.get then 64 else pinKdfRounds
  match derivePinRootSecretBytes pinDigits g0 g1 rounds with
  | some ikm32 => setRootSecret ikm32
  | none =>
    lastErrRef.set "pin_kdf_fail"
    return false

private def writeSlot (arena : @& Hal.UfsDmaArena) (blk : @& ByteArray) (slot : UInt64) : BaseIO Bool := do
  let wr ← Ufs.writeNv1BlockGuarded false arena nvPartName slot blk
  lastWrResRef.set wr
  return Ufs.nvWriteOk wr

/-- What came of opening the saved settings with the key in use. -/
inductive Opened where
  | settings (cfg : NvCfg)
  /-- Older settings open, but there is something newer that does not; or, if not `isNewer`, a slot that cannot be
  read. Nothing was changed. -/
  | doubt (isNewer : Bool)
  /-- Nothing opens, and a slot could not be read: it may be the right key. -/
  | unreadable
  | closed

/-- Opens the newest settings and puts them into the other slot too, where a power failure may have left an older state.
    `anyway`: also over something newer that does not open, and over what cannot be read. -/
def openSaved (scratchBase : UInt64) (anyway : Bool) : BaseIO Opened := do
  if ← qemuSimRef.get then
    lastErrRef.set "qemu_sim"
    return .closed
  let some rootIkmBytes ← rootIkmRef.get
    | do
      lastErrRef.set "no_root_secret"
      return .closed
  let some arena ← initUfsArena scratchBase | return .unreadable
  let some (g0, g1) ← Ufs.readGptDiskGuid false arena
    | do
      lastErrRef.set "no_gpt_guid"
      return .unreadable
  let rootIkm := AeadKdf.secretBufOfBytes rootIkmBytes
  let key? := deriveNvAeadKey rootIkm g0 g1
  let _ := SecretBuffer.wipe rootIkm
  let some key32 := key?
    | do
      lastErrRef.set "kdf_fail"
      return .closed
  let b0 ← Ufs.readNvSlotRaw false arena nvPartName 0
  let b1 ← Ufs.readNvSlotRaw false arena nvPartName 1
  let best := pickNewestValid key32 b0 b1
  let _ := SecretBuffer.wipe key32
  match best, if best.any (·.1 == 1) then b1 else b0 with
  | some (slot, seq, lba, cfg), some (_, blk) =>
    let beside ← lookBeside arena (1 - slot) seq blk
    if !anyway then
      match beside with
      | .newer => lastErrRef.set "newer_block_does_not_open"; return .doubt true
      | .unreadable => lastErrRef.set "slot_unreadable"; return .doubt false
      | _ => pure ()
    let good ← match beside with
      | .same => pure true
      | _ => writeSlot arena blk (1 - slot)
    loadedOkRef.set true
    lastSlotRef.set slot
    lastSeqRef.set seq
    lastLbaRef.set lba
    if good then
      lastSavedHashRef.set (some (KeyBackend.sha256 (encodeNvCfg cfg)))
      lastErrRef.set "loaded"
    else
      lastSavedHashRef.set none
      failedAtRef.set (some (← Hal.timeMs))
      lastErrRef.set ("loaded WARN old block still in slot " ++ Nat.repr (1 - slot).toNat)
    return .settings cfg
  | _, _ =>
    let d0 ← Ufs.diagNv1Slot false arena nvPartName 0
    let d1 ← Ufs.diagNv1Slot false arena nvPartName 1
    let blank (d : String) : Bool := d == "zero" || d == "ones"
    lastErrRef.set (if blank d0 && blank d1 then "empty_or_uninit" else "open_or_dec_fail(" ++ d0 ++ "," ++ d1 ++ ")")
    return if b0.isNone || b1.isNone then .unreadable else .closed

/-- `openSaved` for callers that want the settings or nothing. -/
def loadFromUfs (scratchBase : UInt64) : BaseIO (Option NvCfg) := do
  match ← openSaved scratchBase false with
  | .settings cfg => return some cfg
  | _ => return none

def statusString : BaseIO String := do
  let ok ← loadedOkRef.get
  let pinSet ← isRootSecretSet
  let seq ← lastSeqRef.get
  let slot ← lastSlotRef.get
  let lba ← lastLbaRef.get
  let wr ← lastWrResRef.get
  let err ← lastErrRef.get
  return "NV1 STATUS: part=" ++ nvPartName ++
    " loaded=" ++ (if ok then "1" else "0") ++
    " pin=" ++ (if pinSet then "1" else "0") ++
    " slot=" ++ Nat.repr slot.toNat ++
    " lba=" ++ Nat.repr lba.toNat ++
    " seq=" ++ Nat.repr seq.toNat ++
    " autoModem=" ++ (if (← autoModemRef.get) then "1" else "0") ++
    " wr=" ++ Console.hex64Str wr ++
    " msg=" ++ err ++ "\n"

/-! ## Boot PIN try limit

    One counter for every way to enter the PIN (touch, USB, Wi-Fi), kept in turn in the first two of
    `klog` tail slots 4 to 19 that are blank or ours, so that a power loss while writing spoils only one
    copy. A try is counted on flash before the PIN is tested, and a right PIN sets the count back to 0.
    Nothing is ever wiped or locked for good: a damaged counter, or one that cannot be saved, only means
    a wait. -/

def pinFreeTries     : UInt32 := 5
private def pinMaxFails : UInt32 := 1000
private def pinLongestFails : UInt32 := 12
/-- Wait before each try while the count cannot be saved: a reset forgets the misses, so over USB and
    Wi-Fi, where a program can type, it is as long as the wait gets. -/
def pinUnsavedWaitMs (remote : Bool) : UInt64 := if remote then 3600000 else 60000

/-- Wait after `fails` misses in a row: none for the first four, then 30 s, doubled up to an hour -/
def pinWaitMs (fails : UInt32) : UInt64 :=
  if fails < pinFreeTries then 0
  else if fails >= pinLongestFails then 3600000
  else (30000 : UInt64) <<< (fails - pinFreeTries).toUInt64

private def nextFails (fails : UInt32) : UInt32 :=
  if fails < pinMaxFails then fails + 1 else pinMaxFails

inductive PinSlot where
  | blank
  | count (seq fails : UInt32)
  | torn    -- ours, but damaged
  | other   -- somebody else's data, or unreadable

def encodePinCount (seq fails : UInt32) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity nv2BlockBytes
  b := pushU64Le b Ufs.siloPinMagic
  b := pushU32Le (pushU32Le b 1) seq
  b := pushU32Le (pushU32Le b fails) 0
  b := pushU64Le b (Hal.fnv1a64Bytes b 24)
  for _ in [b.size:nv2BlockBytes] do b := b.push 0
  return b

def decodePinSlot (blk : @& ByteArray) : PinSlot := Id.run do
  if blk.size != nv2BlockBytes then return .other
  if SiloPlatform.read64Le blk 0 == Ufs.siloPinMagic then
    if SiloPlatform.read32Le blk 8 != 1 || SiloPlatform.read64Le blk 24 != Hal.fnv1a64Bytes blk 24 then
      return .torn
    return .count (SiloPlatform.read32Le blk 12) (SiloPlatform.read32Le blk 16)
  let b0 := blk.get! 0
  if b0 != 0 && b0 != 0xFF then return .other
  for i in [:nv2BlockBytes] do if blk.get! i != b0 then return .other
  return .blank

/-- `(seq, fails, the newest copy is the second one)` from both copies; `whole` = every slot before
    them could be read and is ours. A copy that is damaged or missing may have held one more miss than
    the good one. With no good copy at all, start with a wait: the longest one if the damaged copy was
    the only one, because then nothing tells how many misses it held. -/
def pickPinCount (a b : PinSlot) (whole : Bool := true) : UInt32 × UInt32 × Bool :=
  let missing := fun (f : UInt32) => if whole then f else nextFails f
  match a, b with
  | .count s f, .count t g => if t > s then (t, g, true) else (s, f, false)
  | .count s f, .blank => (s, missing f, false)
  | .blank, .count t g => (t, missing g, true)
  | .count s f, _ => (s, nextFails f, false)
  | _, .count t g => (t, nextFails g, true)
  | .blank, .blank => (0, if whole then 0 else pinFreeTries, true)
  | .torn, .blank | .blank, .torn => (0, if whole then pinFreeTries else pinLongestFails, true)
  | .torn, _ | _, .torn => (0, pinLongestFails, true)
  | _, _ => (0, pinFreeTries, true)

private structure PinCount where
  seq     : UInt32
  fails   : UInt32
  slot    : Option UInt64  -- the newest copy; `none` = nowhere to keep the count
  older   : Option UInt64
  sinceMs : UInt64       -- the wait runs from here: the last try, or this boot's first look
  saved   : Bool := true

initialize pinCountRef : IO.Ref (Option PinCount) ← IO.mkRef none

private def readPinSlot (arena : @& Hal.UfsDmaArena) (slot : UInt64) : BaseIO PinSlot := do
  match ← Ufs.readNvSlotRaw false arena nvPartName slot with
  | some (_, blk) => return decodePinSlot blk
  | none => return .other

/-- The first two counter slots that are blank or ours, and whether no slot before them was skipped -/
private def findPinSlots (arena : @& Hal.UfsDmaArena) : BaseIO (Array (UInt64 × PinSlot) × Bool) := do
  let mut found := #[]
  let mut whole := true
  let mut slot := VaultStore.firstPinSlot
  while slot < VaultStore.firstDataSlot && found.size < 2 do
    match ← readPinSlot arena slot with
    | .other => whole := false
    | s => found := found.push (slot, s)
    slot := slot + 1
  return (found, whole)

private def getPinCount (scratchBase : UInt64) : BaseIO PinCount := do
  if let some c ← pinCountRef.get then return c
  let (found, whole) ←
    match ← initUfsArena scratchBase with
    | some arena => findPinSlots arena
    | none => pure (#[], false)
  let copy := fun (i : Nat) => match found[i]? with | some (_, s) => s | none => PinSlot.other
  let place := fun (i : Nat) => found[i]?.map (·.1)
  let (seq, fails, second) := pickPinCount (copy 0) (copy 1) whole
  let (slot, older) := if second && found.size > 1 then (place 1, place 0) else (place 0, place 1)
  let c : PinCount := { seq, fails, slot, older, sinceMs := ← Hal.timeMs }
  pinCountRef.set (some c)
  return c

/-- Writes the count to the older slot, or over the newer one if that fails. -/
private def savePinCount (scratchBase : UInt64) (c : PinCount) (fails : UInt32) : BaseIO Bool := do
  let some arena ← initUfsArena scratchBase | return false
  for (to, other) in [(c.older, c.slot), (c.slot, c.older)] do
    let some slot := to | continue
    let mine ← match ← readPinSlot arena slot with
      | .other => pure false
      | _ => pure true
    if mine then
      let wr ← Ufs.writeNv1BlockGuarded false arena nvPartName slot (encodePinCount (c.seq + 1) fails)
      if Ufs.nvWriteOk wr then
        pinCountRef.set (some { seq := c.seq + 1, fails, slot := some slot, older := other, sinceMs := ← Hal.timeMs })
        return true
  return false

/-- Milliseconds until the next PIN try is allowed; 0 = now. `remote` = over USB or Wi-Fi. -/
def pinWaitLeftMs (scratchBase : UInt64) (remote : Bool := false) : BaseIO UInt64 := do
  let c ← getPinCount scratchBase
  let byCount := pinWaitMs c.fails
  let need := if c.saved then byCount else max byCount (pinUnsavedWaitMs remote)
  let now ← Hal.timeMs
  let past := if now > c.sinceMs then now - c.sinceMs else 0
  return if past >= need then 0 else need - past

/-- Tries left before the first wait -/
def pinTriesLeft (scratchBase : UInt64) : BaseIO UInt32 := do
  let c ← getPinCount scratchBase
  return if c.fails < pinFreeTries then pinFreeTries - c.fails else 0

inductive PinTry where
  | opened (cfg : NvCfg)
  /-- The phone is open, and this is its PIN. -/
  | right
  | wrong
  /-- The PIN opens only the older of the two saved states, as `Opened.doubt`. -/
  | doubt (isNewer : Bool)
  | failed             -- flash trouble, see `statusString`
  | wait (ms : UInt64)

/-- The key that opened older settings only. Its PIN, typed on the glass once more, says: use them all the same. -/
initialize doubtedRef : IO.Ref (Option ByteArray) ← IO.mkRef none

/-- Before a PIN is tested: checks the wait and counts the try on the flash. Returns the wait, or 0. -/
private def countTry (scratchBase : UInt64) (remote : Bool) : BaseIO UInt64 := do
  let left ← pinWaitLeftMs scratchBase remote
  if left > 0 then return left
  let c ← getPinCount scratchBase
  if !(← savePinCount scratchBase c (nextFails c.fails)) then
    pinCountRef.set (some { c with saved := false })
    let left ← pinWaitLeftMs scratchBase remote
    if left > 0 then return left
    pinCountRef.set (some { c with saved := false, fails := nextFails c.fails, sinceMs := ← Hal.timeMs })
  return 0

private def forgetMisses (scratchBase : UInt64) : BaseIO Unit := do
  let _ ← savePinCount scratchBase (← getPinCount scratchBase) 0

/-- Tests a PIN against the saved settings and opens them. If it does not open them, the key in use stays as it was.
    Where a newer state does not open, or a slot cannot be read, going on would destroy what is there, perhaps a
    wallet. So that takes the same PIN once more, typed on the glass. -/
def tryPin (scratchBase : UInt64) (pinDigits : @& ByteArray) (remote : Bool := false) : BaseIO PinTry := do
  let left ← countTry scratchBase remote
  if left > 0 then return .wait left
  let keyBefore ← rootIkmRef.get
  if !(← setRootSecretFromPin scratchBase pinDigits) then
    return .failed
  let key ← rootIkmRef.get
  let anyway := !remote && (← doubtedRef.get).isSome && (← doubtedRef.get) == key
  doubtedRef.set none
  match ← openSaved scratchBase anyway with
  | .settings cfg =>
    forgetMisses scratchBase
    return .opened cfg
  | .doubt isNewer =>
    forgetMisses scratchBase
    if !remote then doubtedRef.set key
    rootIkmRef.set keyBefore
    return .doubt isNewer
  | .unreadable =>
    rootIkmRef.set keyBefore
    return .failed
  | .closed =>
    rootIkmRef.set keyBefore
    return .wrong

/-- Tests a PIN on an open phone, against the key in use. This leaves the flash alone, except for the counter: what is
    in memory may be newer. -/
def checkPin (scratchBase : UInt64) (pinDigits : @& ByteArray) : BaseIO PinTry := do
  let left ← countTry scratchBase true
  if left > 0 then return .wait left
  let some inUse ← rootIkmRef.get | return .failed
  let hashBefore ← lastSavedHashRef.get
  if !(← setRootSecretFromPin scratchBase pinDigits) then return .failed
  let same := (← rootIkmRef.get).any (Ufs.ctEq32 inUse ·)
  rootIkmRef.set (some inUse)
  lastSavedHashRef.set hashBefore
  if !same then return .wrong
  forgetMisses scratchBase
  return .right

def pinTryErrorText : PinTry → BaseIO String
  | .wait ms => return "PIN UNLOCK: ERR wait " ++ Nat.repr ((ms + 999) / 1000).toNat ++ "s\n"
  | .wrong => return "PIN UNLOCK: ERR wrong_pin " ++ (← statusString)
  | .doubt true => return "PIN UNLOCK: ERR older_settings_only: a newer state does not open with this PIN. " ++
      "Use the newer PIN, or type this one twice on the phone to give that state up.\n"
  | .doubt false => return "PIN UNLOCK: ERR slot_unreadable: a part of the storage cannot be read. " ++
      "Restart, or type this PIN twice on the phone to give that part up.\n"
  | _ => return "PIN UNLOCK: ERR " ++ (← statusString)

/-- Writes the state (Wi-Fi, Beeper, SIP, apps, the vault's wallet) as a sealed block into both `klog` slots, one
    after the other. `.ok`: both hold what is in memory now, and nothing else is left there. Both cases carry the
    line for the console. After a failed write `retry` tries again. -/
def writeSnapshot (scratchBase : UInt64) (lockdown airplane wifiEn : Bool) (gate : Vault.VaultRevealGate) :
    BaseIO (Except String String) := do
  if ← qemuSimRef.get then
    lastErrRef.set "qemu_sim"
    return .ok "NV1 SAVE: SKIP qemu_sim\n"
  let (wAuto, wKey, wSsid, wPsk) ← WifiBoot.getSavedCreds
  let (bCfg, bTls, bHostIp, bWanIp, bPort, bPubHost, bPin, bTok) ← Beeper.exportPersistCfg
  let (sMode, sGwIp, sGwPort, sHost, sDom, sUser, sPass, sPin) ← VoiceCall.exportPersistCfg
  let some (sigMn, sigIdx, sigHost, sigSpki) ← CapBroker.exportWinnowPersistCfg
    | do
      lastErrRef.set "wallet_unreadable"
      return .error "NV2 SAVE: ERR wallet_unreadable, nothing written\n"
  let mvCfg ← CapBroker.exportMailVaultPersistCfg
  let cfg : NvCfg := {
    wifiAutoJoin := wAuto
    wifiDevKey := wKey
    wifiSsid := wSsid
    wifiPsk := wPsk
    beeperCfg := bCfg
    beeperTls := bTls
    beeperHostIp := bHostIp
    beeperWanIp := bWanIp
    beeperPort := bPort
    beeperPubHost := bPubHost
    beeperSpkiPin := bPin
    beeperToken := bTok
    sipCfg := (sGwIp != 0) || (sHost.size > 0)
    sipMode := sMode
    sipGwIp := sGwIp
    sipGwPort := sGwPort
    sipHost := sHost
    sipDomain := sDom
    sipUser := sUser
    sipPass := sPass
    sipSpkiPin := sPin
    vaultPinLo := 0
    vaultPinHi := 0
    vaultAttempts := gate.attemptsRemaining
    vaultLocked := gate.lockedOut
    lockdown := lockdown
    airplane := airplane
    wifiEn := wifiEn
    autoModem := (← autoModemRef.get)
    signetRecvIdx := sigIdx
    signetMnemonic := sigMn
    signetHost := sigHost
    signetSpki := sigSpki
    mvCfg := mvCfg
  }
  let pt := encodeNvCfg cfg
  if pt.size > nv2MaxPtBytes then
    lastErrRef.set "payload_too_big"
    return .error "NV2 SAVE: ERR payload_too_big\n"
  let ptHash := KeyBackend.sha256 pt
  let curSeqPre ← lastSeqRef.get
  if curSeqPre > 0 && (← lastSavedHashRef.get) == some ptHash then
    return .ok ("NV1 SAVE: SKIP unchanged seq=" ++ Nat.repr curSeqPre.toNat ++ "\n")
  let some rootIkmBytes ← rootIkmRef.get
    | do
      lastErrRef.set "no_root_secret"
      return .error "NV2 SAVE: ERR no_root_secret\n"
  let some arena ← initUfsArena scratchBase
    | return .error ("NV2 SAVE: ERR " ++ (← lastErrRef.get) ++ "\n")
  let some (g0, g1) ← Ufs.readGptDiskGuid false arena
    | do
      lastErrRef.set "no_gpt_guid"
      return .error "NV2 SAVE: ERR no_gpt_guid\n"
  let rootIkm := AeadKdf.secretBufOfBytes rootIkmBytes
  let key? := deriveNvAeadKey rootIkm g0 g1
  let _ := SecretBuffer.wipe rootIkm
  let some key32 := key?
    | do
      lastErrRef.set "kdf_fail"
      return .error "NV2 SAVE: ERR kdf_fail\n"
  if !(← loadedOkRef.get) && !(← slotsFreeRef.get) then
    -- The first save of a new phone. If settings turn up now, they were not seen at the start and must not be lost.
    for slot in [0, 1] do
      let why ← match ← Ufs.readNvSlotRaw false arena nvPartName slot with
        | none => pure ("WARN cannot read slot " ++ Nat.repr slot.toNat)
        | some (_, blk) => pure (if SiloPlatform.read64Le blk 0 == Ufs.siloNv2Magic then "saved settings are not open" else "")
      if why != "" then
        let _ := SecretBuffer.wipe key32
        lastErrRef.set "slots_not_free"
        return .error ("NV2 SAVE: ERR " ++ why ++ ", nothing written\n")
    slotsFreeRef.set true
  let nextSeq : UInt32 := (← lastSeqRef.get) + 1
  let newer ← lastSlotRef.get
  let older := 1 - newer
  let nonce12 ← mkFreshNonce12 nextSeq
  let blk? := sealNv2Block key32 nonce12 nextSeq pt
  let _ := SecretBuffer.wipe key32
  let some blk := blk?
    | return .error "NV2 SAVE: ERR seal\n"
  let saved ← TwoSlots.save (writeSlot arena blk) older newer
  -- Whatever went wrong, the flash may now hold something else than the last time.
  lastSavedHashRef.set none
  failedAtRef.set (some (← Hal.timeMs))
  let wr ← lastWrResRef.get
  if let .unsure := saved then
    lastErrRef.set ("write_err=" ++ Console.hex64Str wr)
    return .error ("NV1 SAVE: ERR wr=" ++ Console.hex64Str wr ++ "\n")
  loadedOkRef.set true
  lastSeqRef.set nextSeq
  lastSlotRef.set older
  lastErrRef.set "saved"
  let line := "NV1 SAVE: OK part=" ++ nvPartName ++ " slot=" ++ Nat.repr older.toNat ++
    " seq=" ++ Nat.repr nextSeq.toNat ++ " pt=" ++ Nat.repr pt.size ++ "B"
  if let .one := saved then
    return .error (line ++ " WARN old block still in slot " ++ Nat.repr newer.toNat ++ " wr=" ++ Console.hex64Str wr ++ "\n")
  lastLbaRef.set (wr &&& 0xFFFFFFFFFFFF)
  lastSavedHashRef.set (some ptHash)
  failedAtRef.set none
  return .ok (line ++ "\n")

/-- Called on every turn of the main loop: if the last write failed, tries again every half a minute, for as long as the
    flash may hold something else than the phone says. -/
def retry (scratchBase : UInt64) (save : BaseIO (Except String String)) : BaseIO Unit := do
  let some failedAt ← failedAtRef.get | return ()
  let now ← Hal.timeMs
  if now < failedAt + 30000 then return ()
  failedAtRef.set (some now)
  match ← save with
  | .ok line => Console.puts scratchBase line
  | .error line => Console.puts scratchBase line

/-- `writeSnapshot` for callers that only show the line. -/
def saveSnapshot (scratchBase : UInt64)
    (lockdown airplane wifiEn : Bool) (gate : Vault.VaultRevealGate) : BaseIO String := do
  match ← writeSnapshot scratchBase lockdown airplane wifiEn gate with
  | .ok line => return line
  | .error line => return line

/-- Whether both slots hold the state as it is now. -/
def isSaved (save : BaseIO (Except String String)) : BaseIO Bool := do
  match ← save with
  | .ok _ => return true
  | .error _ => return false

/-- Puts a new PIN in place of the one just checked. It counts only if both slots are sealed under it, for otherwise the
    old PIN would still open one. If that fails the old PIN comes back, in both slots. -/
def changePin (scratchBase : UInt64) (newPin : @& ByteArray) (save : BaseIO (Except String String)) : BaseIO String := do
  let keyBefore ← rootIkmRef.get
  if !(← setRootSecretFromPin scratchBase newPin) then
    return "PIN CHANGE: ERR " ++ (← statusString)
  match ← save with
  | .ok line => return "PIN CHANGE: OK " ++ line
  | .error line =>
    rootIkmRef.set keyBefore
    lastSavedHashRef.set none
    if ← isSaved save then return "PIN CHANGE: ERR nothing was changed, the old PIN stays. " ++ line
    return "PIN CHANGE: ERR the flash fails. At the next start it may be the old PIN or the new one. " ++ line

/-- The first PIN of a new phone. The settings are saved at once, so that from here on it takes this PIN to set
    another. -/
def firstPin (scratchBase : UInt64) (pin : @& ByteArray) (save : BaseIO (Except String String)) : BaseIO String := do
  if !(← setRootSecretFromPin scratchBase pin) then
    return "PIN UNLOCK: ERR " ++ (← statusString)
  match ← save with
  | .ok line => return "PIN UNLOCK: OK initialized " ++ line
  | .error line =>
    if ← loadedOkRef.get then return "PIN UNLOCK: OK initialized " ++ line
    clearRootSecret
    failedAtRef.set none
    return "PIN UNLOCK: ERR " ++ line

/-- Restores loaded `NvCfg` into `WifiBoot`, `Beeper`, `VoiceCall`, `ServiceHvcs` kill-switches, and Winnow KV store, auto-joining Wi-Fi if configured. -/
def applyToRuntime (scratchBase sharedBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState)
    (cfg : NvCfg) : BaseIO (Bool × Bool × Bool × Vault.VaultRevealGate) := do
  ServiceHvcs.setKillSwitches cfg.airplane cfg.lockdown
  Beeper.importPersistCfg sharedBase cfg.beeperCfg cfg.beeperTls cfg.beeperHostIp cfg.beeperWanIp
    cfg.beeperPort cfg.beeperPubHost cfg.beeperSpkiPin cfg.beeperToken
  if cfg.sipCfg then
    VoiceCall.importPersistCfg cfg.sipMode cfg.sipGwIp cfg.sipGwPort
      cfg.sipHost cfg.sipDomain cfg.sipUser cfg.sipPass cfg.sipSpkiPin
  let words ← CapBroker.importWinnowPersistCfg cfg.signetMnemonic cfg.signetRecvIdx cfg.signetHost cfg.signetSpki
  if words != .nothing then
    Console.println scratchBase ("VAULT WALLET      : " ++ words.message)
  CapBroker.importMailVaultPersistCfg cfg.mvCfg
  autoModemRef.set cfg.autoModem
  WifiBoot.setSavedCreds cfg.wifiAutoJoin cfg.wifiDevKey cfg.wifiSsid cfg.wifiPsk
  if cfg.wifiAutoJoin && cfg.wifiSsid.size > 0 && cfg.wifiEn && !cfg.airplane then
    let joinMsg ← WifiBoot.joinWifiAndDhcp scratchBase isStallion wRef stRef cfg.wifiDevKey cfg.wifiSsid cfg.wifiPsk sharedBase
    Console.puts scratchBase "HW NV1 WIFI JOIN  : "
    Console.puts scratchBase joinMsg
  let gate : Vault.VaultRevealGate := {
    attemptsRemaining := cfg.vaultAttempts
    lockedOut := cfg.vaultLocked
    unlocked := false
  }
  return (cfg.lockdown, cfg.airplane, cfg.wifiEn, gate)

def selfTestNvConfig (scratchBase : UInt64) : BaseIO Bool := do
  let testMnemonic := "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about".toUTF8
  let testPin : ByteArray := ByteArray.mk (Array.replicate 32 0xA5)
  let testMvPin : ByteArray := ByteArray.mk (Array.replicate 32 0x5A)
  let testMvSec : ByteArray := ByteArray.mk (Array.replicate 32 0x3C)
  -- Mint a genuine EL2 P-256 `mv_device_hw_key` record via KeyBackend so persistence round-trips real crypto
  let (tmpBe, _) ← VaultStore.mkRamBackend
  let tmpSr ← VaultStore.init tmpBe
  let _ ← VaultStore.unlock tmpSr 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
  let tmpCtr ← IO.mkRef (1 : UInt64)
  let tmpKeyCfg : KeyBackend.BackendConfig := {
    isQemuVirt := true, useTrusty := false, drbgCtrRef := tmpCtr, storeRef := tmpSr
  }
  let mvHwRec : ByteArray ← do
    match ← KeyBackend.create tmpKeyCfg CapBroker.mailvaultAppId "mv_device_hw_key" .unlocked .required .agreeAndSign with
    | .ok _ =>
      match ← VaultStore.getWrappedKey tmpSr CapBroker.mailvaultAppId "mv_device_hw_key" with
      | .ok blob => pure blob
      | .error _ => pure (ByteArray.emptyWithCapacity 0)
    | .error _ => pure (ByteArray.emptyWithCapacity 0)
  let mvCfgIn : CapBroker.MailVaultPersistCfg := {
    zoneOff := 0xFFFFC7C0
    httpIp := 0
    httpPort := 0
    origin := "https://v3.example.invalid".toUTF8
    spkiPin := testMvPin
    cfId := "cf_cid_test".toUTF8
    cfSec := "cf_csec_test".toUTF8
    devId := "mv_dev_0123456789".toUTF8
    devSec := testMvSec
    devKey := ByteArray.emptyWithCapacity 0
    devName := "Silo Phone".toUTF8
    hwKeyRec := mvHwRec
    keysJson := "{\"keys\":[]}".toUTF8
  }
  let cfg : NvCfg := {
    wifiAutoJoin := true
    wifiDevKey := 0x1122334455667788
    wifiSsid := "TestSsid".toUTF8
    wifiPsk := "TestPassphrase123".toUTF8
    beeperCfg := true
    beeperTls := true
    beeperHostIp := 0xC0A80201
    beeperWanIp := 0x68151DC0
    beeperPort := 443
    beeperPubHost := "example.org".toUTF8
    beeperSpkiPin := ByteArray.emptyWithCapacity 0
    beeperToken := "tok_test_value".toUTF8
    sipCfg := true
    sipMode := 2
    sipGwIp := 0x0A000001
    sipGwPort := 5061
    sipHost := "sip.example.org".toUTF8
    sipDomain := "example.org".toUTF8
    sipUser := "1001".toUTF8
    sipPass := "pw".toUTF8
    sipSpkiPin := ByteArray.emptyWithCapacity 0
    vaultAttempts := 4
    lockdown := true
    airplane := false
    wifiEn := true
    signetRecvIdx := 7
    signetMnemonic := testMnemonic
    signetHost := "mempool.space".toUTF8
    signetSpki := testPin
    mvCfg := mvCfgIn
  }
  let pt := encodeNvCfg cfg
  let mvSuffixSize :=
    10 +
    (2 + mvCfgIn.origin.size) + (2 + mvCfgIn.spkiPin.size) +
    (2 + mvCfgIn.cfId.size) + (2 + mvCfgIn.cfSec.size) +
    (2 + mvCfgIn.devId.size) + (2 + mvCfgIn.devSec.size) +
    (2 + mvCfgIn.devKey.size) + (2 + mvCfgIn.devName.size) +
    (2 + mvCfgIn.hwKeyRec.size) + (2 + mvCfgIn.keysJson.size)
  let v2WinnowOnlySize := pt.size - mvSuffixSize
  let v1OnlySize := v2WinnowOnlySize - (4 + 2 + testMnemonic.size + 2 + "mempool.space".toUTF8.size + 2 + testPin.size)
  let slicePrefix (n : Nat) : ByteArray := Id.run do
    let mut s := ByteArray.emptyWithCapacity n
    for i in [:n] do s := s.push (pt.get! i)
    return s
  let v1CompatOk := match decodeNvCfg (slicePrefix v1OnlySize) with
    | some v1 =>
      bytesEq v1.wifiSsid cfg.wifiSsid &&
      v1.signetMnemonic.size == 0 && v1.signetRecvIdx == 0 &&
      v1.signetHost.size == 0 && v1.signetSpki.size == 0 &&
      v1.mvCfg.origin.size == 0 && v1.mvCfg.hwKeyRec.size == 0
    | none => false
  let v2WinnowCompatOk := match decodeNvCfg (slicePrefix v2WinnowOnlySize) with
    | some v2 =>
      bytesEq v2.wifiSsid cfg.wifiSsid &&
      v2.signetRecvIdx == 7 && bytesEq v2.signetMnemonic cfg.signetMnemonic &&
      bytesEq v2.signetHost cfg.signetHost && bytesEq v2.signetSpki cfg.signetSpki &&
      v2.mvCfg.origin.size == 0 && v2.mvCfg.hwKeyRec.size == 0
    | none => false
  let rfcOk := AeadKdf.verifyRfcVectors
  let mkSeqBytes (base : Nat) : ByteArray := Id.run do
    let mut b := ByteArray.emptyWithCapacity 32
    for i in [:32] do
      b := b.push (base + i).toUInt8
    return b
  let testIkm := AeadKdf.secretBufOfBytes (mkSeqBytes 0xA0)
  let otherIkm := AeadKdf.secretBufOfBytes (mkSeqBytes 0xB0)
  let key? := deriveNvAeadKey testIkm 0x0102030405060708 0x1112131415161718
  let wrongKey? := deriveNvAeadKey otherIkm 0x0102030405060708 0x1112131415161718
  let wrongSaltKey? := deriveNvAeadKey testIkm 0x0102030405060709 0x1112131415161718
  let _ := SecretBuffer.wipe testIkm
  let _ := SecretBuffer.wipe otherIkm
  let n11 := ByteArray.mk #[11,0,0,0, 1,2,3,4, 5,6,7,8]
  let n12 := ByteArray.mk #[12,0,0,0, 9,10,11,12, 13,14,15,16]
  let ok ←
    match key?, wrongKey?, wrongSaltKey? with
    | some k, some wk, some wsk =>
      let res ←
        match sealNv2Block k n11 11 pt, sealNv2Block k n12 12 pt with
        | some b11, some b12 =>
          match pickNewestValid k (some (36869, b11)) (some (36868, b12)) with
          | some (slot, seq, _, dec) =>
            let fieldsOk :=
              slot == 1 && seq == 12 &&
              bytesEq dec.wifiSsid cfg.wifiSsid &&
              bytesEq dec.beeperPubHost cfg.beeperPubHost &&
              bytesEq dec.sipHost cfg.sipHost &&
              dec.sipMode == 2 && dec.sipGwPort == 5061 && dec.vaultAttempts == 4 &&
              dec.signetRecvIdx == 7 &&
              bytesEq dec.signetMnemonic cfg.signetMnemonic &&
              bytesEq dec.signetHost cfg.signetHost &&
              bytesEq dec.signetSpki cfg.signetSpki &&
              dec.mvCfg.zoneOff == mvCfgIn.zoneOff &&
              bytesEq dec.mvCfg.origin mvCfgIn.origin &&
              bytesEq dec.mvCfg.spkiPin mvCfgIn.spkiPin &&
              bytesEq dec.mvCfg.cfId mvCfgIn.cfId &&
              bytesEq dec.mvCfg.cfSec mvCfgIn.cfSec &&
              bytesEq dec.mvCfg.devId mvCfgIn.devId &&
              bytesEq dec.mvCfg.devSec mvCfgIn.devSec &&
              bytesEq dec.mvCfg.devName mvCfgIn.devName &&
              bytesEq dec.mvCfg.hwKeyRec mvCfgIn.hwKeyRec &&
              bytesEq dec.mvCfg.keysJson mvCfgIn.keysJson
            -- As at start-up: the signer comes first, for the wallet of the snapshot goes to it.
            Btc.Signer.init { store := tmpSr, isQemuVirt := true, canSave := pure true, save := pure true }
            let outcome ← CapBroker.importWinnowPersistCfg dec.signetMnemonic dec.signetRecvIdx dec.signetHost dec.signetSpki
            let (exMn, exIdx, exHost, exSpki) := (← CapBroker.exportWinnowPersistCfg).getD default
            CapBroker.importMailVaultPersistCfg dec.mvCfg
            let exMv ← CapBroker.exportMailVaultPersistCfg
            let mvSignOk ← do
              let (vBe, _) ← VaultStore.mkRamBackend
              let vSr ← VaultStore.init vBe
              let _ ← VaultStore.unlock vSr 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
              let _ ← VaultStore.putWrappedKey vSr CapBroker.mailvaultAppId "mv_device_hw_key" exMv.hwKeyRec
              let vCtr ← IO.mkRef (1 : UInt64)
              let vCfg : KeyBackend.BackendConfig := {
                isQemuVirt := true, useTrusty := false, drbgCtrRef := vCtr, storeRef := vSr
              }
              let msg := "nv2-mv-hwkey-roundtrip".toUTF8
              match ← KeyBackend.publicKey vCfg CapBroker.mailvaultAppId "mv_device_hw_key",
                    ← KeyBackend.sign vCfg CapBroker.mailvaultAppId "mv_device_hw_key" (.message msg) with
              | .ok pub65, .ok sig64 => pure (KeyBackend.p256VerifyDigest pub65 (KeyBackend.sha256 msg) sig64)
              | _, _ => pure false
            let kvRtOk :=
              outcome == .moved && bytesEq exMn cfg.signetMnemonic &&
              exIdx == 7 &&
              bytesEq exHost cfg.signetHost &&
              bytesEq exSpki cfg.signetSpki &&
              CapBroker.defaultMempoolSpkiPin.size == 32 &&
              exMv.zoneOff == mvCfgIn.zoneOff &&
              bytesEq exMv.origin mvCfgIn.origin &&
              bytesEq exMv.spkiPin mvCfgIn.spkiPin &&
              bytesEq exMv.cfId mvCfgIn.cfId &&
              bytesEq exMv.cfSec mvCfgIn.cfSec &&
              bytesEq exMv.devId mvCfgIn.devId &&
              bytesEq exMv.devSec mvCfgIn.devSec &&
              bytesEq exMv.devName mvCfgIn.devName &&
              exMv.hwKeyRec.size >= 73 &&
              bytesEq exMv.hwKeyRec mvCfgIn.hwKeyRec &&
              bytesEq exMv.keysJson mvCfgIn.keysJson &&
              mvSignOk
            let empty := ByteArray.emptyWithCapacity 0
            -- A second wallet cannot take the place of the first, and then no snapshot is made: one would be lost.
            let other := "legal winner thank year wave sausage worth useful legal winner thank yellow".toUTF8
            let kept ← CapBroker.importWinnowPersistCfg other 0 empty empty
            let sim ← qemuSimRef.get
            qemuSimRef.set false -- which would skip the snapshot; it is refused before the flash is touched
            let refused := match ← writeSnapshot scratchBase true false true {} with | .ok _ => false | .error _ => true
            qemuSimRef.set sim
            let twoOk := kept == .otherWallet && (← CapBroker.exportWinnowPersistCfg).isNone &&
              refused && (← lastErrRef.get) == "wallet_unreadable"
            lastErrRef.set ""
            let _ ← CapBroker.importWinnowPersistCfg empty 0 empty empty
            CapBroker.importMailVaultPersistCfg {}
            let tamperedCt := b12.set! 64 ((b12.get! 64) ^^^ 0xFF)
            let tamperedAad := b12.set! 12 ((b12.get! 12) ^^^ 1)
            let tamperedTag := b12.set! (nv2TagOff + 3) ((b12.get! (nv2TagOff + 3)) ^^^ 1)
            let negOk :=
              (openNv2Block wk b12).isNone &&
              (openNv2Block wsk b12).isNone &&
              (openNv2Block k tamperedAad).isNone &&
              (openNv2Block k tamperedTag).isNone
            let fallbackOk :=
              match pickNewestValid k (some (36869, b11)) (some (36868, tamperedCt)) with
              | some (slotF, seqF, _, _) => slotF == 0 && seqF == 11
              | none => false
            pure (rfcOk && fieldsOk && v1CompatOk && v2WinnowCompatOk && kvRtOk && twoOk && negOk && fallbackOk)
          | none => pure false
        | _, _ => pure false
      let _ := SecretBuffer.wipe k
      let _ := SecretBuffer.wipe wk
      let _ := SecretBuffer.wipe wsk
      pure res
    | _, _, _ => pure false
  let pinGood := "123456".toUTF8
  let pinBad  := "123457".toUTF8
  let pinShort := "123".toUTF8
  let pinAlpha := "12ab56".toUTF8
  let pinFmtOk :=
    isValidPinDigits pinGood && !isValidPinDigits pinShort && !isValidPinDigits pinAlpha &&
    (derivePinRootSecretBytes pinShort 0x0102030405060708 0x1112131415161718 16).isNone
  let pinKdfOk :=
    match derivePinRootSecretBytes pinGood 0x0102030405060708 0x1112131415161718 64,
          derivePinRootSecretBytes pinGood 0x0102030405060708 0x1112131415161718 64,
          derivePinRootSecretBytes pinBad  0x0102030405060708 0x1112131415161718 64,
          derivePinRootSecretBytes pinGood 0x0102030405060709 0x1112131415161718 64 with
    | some dk1, some dk2, some dkBad, some dkGuid =>
      let detOk := bytesEq dk1 dk2 && !bytesEq dk1 dkBad && !bytesEq dk1 dkGuid
      let sGood := AeadKdf.secretBufOfBytes dk1
      let sBad  := AeadKdf.secretBufOfBytes dkBad
      let rtOk :=
        match deriveNvAeadKey sGood 0x0102030405060708 0x1112131415161718,
              deriveNvAeadKey sBad  0x0102030405060708 0x1112131415161718 with
        | some kG, some kB =>
          let ok2 :=
            match sealNv2Block kG n11 1 pt with
            | some blk =>
              (openNv2Block kG blk).isSome && (openNv2Block kB blk).isNone
            | none => false
          let _ := SecretBuffer.wipe kG
          let _ := SecretBuffer.wipe kB
          ok2
        | _, _ => false
      let _ := SecretBuffer.wipe sGood
      let _ := SecretBuffer.wipe sBad
      pinFmtOk && detOk && rtOk
    | _, _, _, _ => false
  let ok := ok && pinKdfOk
  Console.puts scratchBase "QEMU NvConfig   : "
  Console.println scratchBase (if ok then "PASS (PBKDF2+HKDF-SHA256 + ChaCha20-Poly1305 AEAD)" else "FAIL")
  return ok

end NvConfig

end SiloEl2
