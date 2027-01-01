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
import SiloEl2.ModemCanary
import SiloEl2.Power

/-! Cold-Reboot Encrypted Configuration Manager (`SILO_NV2` on LUN0 `klog` tail A/B slots,
    protected by RFC 5869 HKDF-SHA256 + RFC 8439 ChaCha20-Poly1305 AEAD). -/

namespace SiloEl2

namespace NvConfig

def nvPartName : String := "klog"
private def snvcMagic : UInt32 := 0x43564E53 -- "SNVC" LE
private def snvcVersion : UInt16 := 1
private def canaryTrailerMagic : UInt32 := 0x59524E43 -- "CNRY" LE
private def btcTrailerMagic    : UInt32 := 0x57435442 -- "BTCW" LE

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
  lockOnSleep : Bool := false
  batterySaver : Bool := false
  chargeLimit80 : Bool := false

  signetRecvIdx  : UInt32 := 0
  signetMnemonic : ByteArray := ByteArray.emptyWithCapacity 0
  signetHost     : ByteArray := ByteArray.emptyWithCapacity 0
  signetSpki     : ByteArray := ByteArray.emptyWithCapacity 0

  mvCfg          : CapBroker.MailVaultPersistCfg := {}
  cloudCfg       : CapBroker.CloudBackupPersistCfg := {}

  canaryStrictKill : Bool := true
  canaryEvents     : ByteArray := ByteArray.emptyWithCapacity 0
  btcMainnetEnt    : ByteArray := ByteArray.emptyWithCapacity 0
  btcSignetEnt     : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

initialize loadedOkRef  : IO.Ref Bool   ← IO.mkRef false
initialize persistedCfgRef : IO.Ref NvCfg ← IO.mkRef {}
initialize lastSavedPtRef : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)

private def bytesEq (a b : @& ByteArray) : Bool := a == b
initialize scannedRef   : IO.Ref Bool   ← IO.mkRef false
initialize lastSeqRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize lastSlotRef  : IO.Ref UInt64 ← IO.mkRef 1
initialize lastLbaRef   : IO.Ref UInt64 ← IO.mkRef 0
initialize lastWrResRef : IO.Ref UInt64 ← IO.mkRef 0
initialize lastErrRef   : IO.Ref String ← IO.mkRef "uninitialized"
initialize qemuSimRef   : IO.Ref Bool   ← IO.mkRef false
initialize autoModemRef : IO.Ref Bool   ← IO.mkRef false
initialize pinProtectedRef : IO.Ref Bool ← IO.mkRef false
initialize lockOnSleepRef  : IO.Ref Bool ← IO.mkRef false
initialize canPersistRef   : IO.Ref Bool ← IO.mkRef true
initialize rootIkmRef   : IO.Ref (Option ByteArray) ← IO.mkRef none
initialize nonceCtrRef  : IO.Ref UInt64 ← IO.mkRef 1

/-- Provisions 256-bit (32-byte) root key material (IKM) for HKDF-SHA256 config encryption
    from a verified Boot PIN. Enables `pinProtected` and `Btc.Signer` mainnet unlock. -/
def setRootSecret (ikm32 : @& ByteArray) : BaseIO Bool := do
  if ikm32.size != 32 then return false
  let mut copy := ByteArray.emptyWithCapacity 32
  for i in [:32] do copy := copy.push (ikm32.get! i)
  rootIkmRef.set (some copy)
  pinProtectedRef.set true
  canPersistRef.set true
  Btc.Signer.setPinUnlocked true
  return true

def clearRootSecret : BaseIO Unit := do
  rootIkmRef.set none
  pinProtectedRef.set false
  Btc.Signer.setPinUnlocked false

def isRootSecretSet : BaseIO Bool :=
  return (← rootIkmRef.get).isSome

def isPinProtected : BaseIO Bool := do
  return (← pinProtectedRef.get) && (← rootIkmRef.get).isSome

def canPersistSnapshot : BaseIO Bool :=
  canPersistRef.get

def getLockOnSleep : BaseIO Bool :=
  lockOnSleepRef.get

def setLockOnSleep (v : Bool) : BaseIO Unit :=
  lockOnSleepRef.set v

def isLoaded : BaseIO Bool :=
  loadedOkRef.get

/-- Constant-time 32-byte equality check for verifying a candidate PIN's derived IKM against `rootIkmRef`. -/
def ctEq32 (a b : @& ByteArray) : Bool := Id.run do
  if a.size != 32 || b.size != 32 then return false
  let mut diff : UInt8 := 0
  for i in [:32] do
    diff := diff ||| ((a.get! i) ^^^ (b.get! i))
  return diff == 0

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

def getCanaryPersist : BaseIO (Bool × ByteArray) := do
  let sk ← ModemCanary.getStrictKill
  let ev ← ModemCanary.packRingBytes
  return (sk, ev)

def applyCanaryPersist (strictKill : Bool) (events : @& ByteArray) : BaseIO Unit := do
  ModemCanary.setStrictKillFromNv strictKill
  ModemCanary.loadRingBytes events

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
    (if c.autoModem then (256 : UInt16) else 0) |||
    (if c.lockOnSleep then (512 : UInt16) else 0) |||
    (if c.batterySaver then (1024 : UInt16) else 0) |||
    (if c.chargeLimit80 then (2048 : UInt16) else 0)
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
  let cloudFlags : UInt8 :=
    (if c.cloudCfg.configured then (1 : UInt8) else 0) |||
    (if c.cloudCfg.https then (2 : UInt8) else 0)
  b := b.push cloudFlags
  b := pushU32Le b c.cloudCfg.overrideIp
  b := pushU16Le b c.cloudCfg.port
  b := pushBytesU16 b c.cloudCfg.host 64
  b := pushBytesU16 b c.cloudCfg.spkiPin 32
  b := pushBytesU16 b c.cloudCfg.deviceId 64
  b := pushBytesU16 b c.cloudCfg.hwKeyRec 128
  b := pushU32Le b canaryTrailerMagic
  b := b.push (if c.canaryStrictKill then (1 : UInt8) else 0)
  b := pushBytesU16 b c.canaryEvents 192
  b := pushU32Le b btcTrailerMagic
  b := pushBytesU16 b c.btcMainnetEnt 32
  b := pushBytesU16 b c.btcSignetEnt 32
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
  let (mvCfg, oAfterMv) : (CapBroker.MailVaultPersistCfg × Nat) ←
    if oAfterWinnow == b.size then
      some ({}, oAfterWinnow)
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
      let (mvKj,  m10) ← takeBytesU16 b m9 1024
      some ({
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
      }, m10)
    else
      none
  let (cloudCfg, oAfterCloud) : (CapBroker.CloudBackupPersistCfg × Nat) ←
    if oAfterMv == b.size then
      some ({}, oAfterMv)
    else if oAfterMv + 7 <= b.size then do
      let cFlags := b.get! oAfterMv
      let cIp := SiloPlatform.read32Le b (oAfterMv + 1)
      let cPort := SiloPlatform.read16Le b (oAfterMv + 5)
      let (cHost, c1) ← takeBytesU16 b (oAfterMv + 7) 64
      let (cPin,  c2) ← takeBytesU16 b c1 32
      let (cDev,  c3) ← takeBytesU16 b c2 64
      let (cHwk,  c4) ← takeBytesU16 b c3 128
      some ({
        configured := (cFlags &&& 1) != 0
        https := (cFlags &&& 2) != 0
        overrideIp := cIp
        port := cPort
        host := cHost
        spkiPin := cPin
        deviceId := cDev
        hwKeyRec := cHwk
      }, c4)
    else
      none
  -- Optional backward-compatible "CNRY" trailer: older flashed SILO_NV2 blobs that end
  -- before "CNRY" decode cleanly with canaryStrictKill=true and empty canaryEvents!
  let (canaryStrictKill, canaryEvents, oAfterCanary) : (Bool × ByteArray × Nat) ←
    if oAfterCloud == b.size then
      some (true, ByteArray.emptyWithCapacity 0, oAfterCloud)
    else if oAfterCloud + 5 <= b.size && SiloPlatform.read32Le b oAfterCloud == canaryTrailerMagic then do
      let sk := b.get! (oAfterCloud + 4) != 0
      let (ev, o14) ← takeBytesU16 b (oAfterCloud + 5) 192
      some (sk, ev, o14)
    else
      none
  -- Optional backward-compatible "BTCW" trailer: sealed per-network BIP-39 entropies (≤ 32 B each).
  let (btcMainnetEnt, btcSignetEnt) : (ByteArray × ByteArray) ←
    if oAfterCanary == b.size then
      some (ByteArray.emptyWithCapacity 0, ByteArray.emptyWithCapacity 0)
    else if oAfterCanary + 4 <= b.size && SiloPlatform.read32Le b oAfterCanary == btcTrailerMagic then do
      let (mEnt, o15) ← takeBytesU16 b (oAfterCanary + 4) 32
      let (sEnt, _) ← takeBytesU16 b o15 32
      some (mEnt, sEnt)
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
    lockOnSleep := (flags &&& 512) != 0
    batterySaver := (flags &&& 1024) != 0
    chargeLimit80 := (flags &&& 2048) != 0
    signetRecvIdx := signetRecvIdx
    signetMnemonic := signetMnemonic
    signetHost := signetHost
    signetSpki := signetSpki
    mvCfg := mvCfg
    cloudCfg := cloudCfg
    canaryStrictKill := canaryStrictKill
    canaryEvents := canaryEvents
    btcMainnetEnt := btcMainnetEnt
    btcSignetEnt := btcSignetEnt
  }

def nv2BlockBytes : Nat := 4096
def nv2HdrBytes   : Nat := 32
def nv2TagBytes   : Nat := 16
def nv2TagOff     : Nat := nv2BlockBytes - nv2TagBytes
def nv2MaxPtBytes : Nat := nv2BlockBytes - nv2HdrBytes - nv2TagBytes -- 4048 B
def nv2FormatVer      : UInt32 := 2 -- PIN-protected (PBKDF2(PIN, DiskGUID) -> strict BFU lock)
def nv2FormatVerNoPin : UInt32 := 3 -- Device-bound no-PIN auto-boot (basic settings/Wi-Fi only; wallet/MailVault gated)
private def nv2KdfInfo : ByteArray := "SILO_NV2_CHACHA20_POLY1305_V1".toUTF8

/-- Derives the device-bound 32-byte key material for no-PIN (`ver=3`) non-wallet persistence.
    High-value secrets (Bitcoin mainnet entropy, MailVault keys, Cloud backup secrets) are
    explicitly stripped before sealing with `nv2FormatVerNoPin`. -/
def deriveNoPinRootSecretBytes (g0 g1 : UInt64) : ByteArray :=
  AeadKdf.sha256 (pushU64Le (pushU64Le "SILO_NV2_NOPIN_DEVICE_KEY_V1".toUTF8 g0) g1)

/-- Strips high-value PIN-gated secrets (Bitcoin mainnet entropy, MailVault keys/tokens,
    Cloud backup credentials, and `lockOnSleep`) so no-PIN (`ver=3`) blocks only persist
    basic device settings, Wi-Fi, Beeper/SIP, and Modem Canary policy. -/
def stripPinOnlySecrets (cfg : NvCfg) : NvCfg :=
  { cfg with
    lockOnSleep := false
    mvCfg := {}
    cloudCfg := {}
    btcMainnetEnt := ByteArray.emptyWithCapacity 0 }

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

/-- Seals `pt` (`<= 4048` B) into a 4096-byte `SILO_NV2` RFC 8439 ChaCha20-Poly1305 AEAD block
    with explicit format version `ver` (`nv2FormatVer=2` PIN or `nv2FormatVerNoPin=3` no-PIN).
    Header `[0..32)` (`magic || version || seq || nonce12 || ptLen`) is authenticated as AAD. -/
def sealNv2BlockWithVer (ver : UInt32) (key32 : @& SecretBuffer) (nonce12 : @& ByteArray) (seq : UInt32) (pt : @& ByteArray) :
    Option ByteArray := do
  if (ver != nv2FormatVer && ver != nv2FormatVerNoPin) || pt.size > nv2MaxPtBytes || nonce12.size != 12 then none
  let hdr := Id.run do
    let mut h := ByteArray.emptyWithCapacity nv2HdrBytes
    h := pushU64Le h Ufs.siloNv2Magic
    h := pushU32Le h ver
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

def sealNv2Block (key32 : @& SecretBuffer) (nonce12 : @& ByteArray) (seq : UInt32) (pt : @& ByteArray) :
    Option ByteArray :=
  sealNv2BlockWithVer nv2FormatVer key32 nonce12 seq pt

/-- Verifies `SILO_NV2` header AAD (including exact `expectedVer`) and constant-time Poly1305 tag before decrypting. -/
def openNv2BlockWithVer (expectedVer : UInt32) (key32 : @& SecretBuffer) (blk : @& ByteArray) : Option (UInt32 × ByteArray) := do
  if blk.size != nv2BlockBytes then none
  if SiloPlatform.read64Le blk 0 != Ufs.siloNv2Magic then none
  if SiloPlatform.read32Le blk 8 != expectedVer then none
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

def openNv2Block (key32 : @& SecretBuffer) (blk : @& ByteArray) : Option (UInt32 × ByteArray) :=
  openNv2BlockWithVer nv2FormatVer key32 blk

/-- Reads `(ver, seq)` from a raw `SILO_NV2` slot block without decrypting it. -/
def inspectNv2SlotHeader (ob : Option (UInt64 × ByteArray)) : Option (UInt32 × UInt32) :=
  match ob with
  | none => none
  | some (_, blk) =>
    if blk.size == nv2BlockBytes && SiloPlatform.read64Le blk 0 == Ufs.siloNv2Magic then
      let ver := SiloPlatform.read32Le blk 8
      if ver == nv2FormatVer || ver == nv2FormatVerNoPin then
        some (ver, SiloPlatform.read32Le blk 12)
      else
        none
    else
      none

/-- Classifies `klog` A/B slots into boot mode:
    `0` = empty (auto-boot), `1` = no-PIN `ver=3` (auto-load + auto-boot), `2` = PIN `ver=2` (strict BFU lock).
    On equal sequence numbers, fails closed toward PIN-protected (`2`). -/
def classifyNv2Mode (b0 b1 : Option (UInt64 × ByteArray)) : UInt8 :=
  match inspectNv2SlotHeader b0, inspectNv2SlotHeader b1 with
  | none, none => 0
  | some (v0, _), none => if v0 == nv2FormatVerNoPin then 1 else 2
  | none, some (v1, _) => if v1 == nv2FormatVerNoPin then 1 else 2
  | some (v0, s0), some (v1, s1) =>
    if s0 > s1 then (if v0 == nv2FormatVerNoPin then 1 else 2)
    else if s1 > s0 then (if v1 == nv2FormatVerNoPin then 1 else 2)
    else if v0 == nv2FormatVer || v1 == nv2FormatVer then 2 else 1

private def pickNewestValidWithVer (expectedVer : UInt32) (key32 : @& SecretBuffer)
    (b0 b1 : Option (UInt64 × ByteArray)) : Option (UInt64 × UInt32 × UInt64 × NvCfg) :=
  let openSlot := fun (slot : UInt64) (ob : Option (UInt64 × ByteArray)) =>
    match ob with
    | none => none
    | some (lba, blk) =>
      match openNv2BlockWithVer expectedVer key32 blk with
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

private def pickNewestValid (key32 : @& SecretBuffer)
    (b0 b1 : Option (UInt64 × ByteArray)) : Option (UInt64 × UInt32 × UInt64 × NvCfg) :=
  pickNewestValidWithVer nv2FormatVer key32 b0 b1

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

/-- Probes `klog` tail slots `(0, 1)` on LUN0 and classifies boot mode:
    `0` = empty (auto-boot), `1` = no-PIN `ver=3` (auto-load + auto-boot), `2` = PIN `ver=2` (strict BFU lock).
    Locks `canPersistRef := false` whenever mode is `2` until unlocked or wiped. -/
def probeUfsNv2Mode (scratchBase : UInt64) : BaseIO UInt8 := do
  if ← qemuSimRef.get then
    canPersistRef.set true
    return 0
  let some arena ← initUfsArena scratchBase | return 0
  let b0 ← Ufs.readNv1Block false arena nvPartName 0
  let b1 ← Ufs.readNv1Block false arena nvPartName 1
  let mode := classifyNv2Mode b0 b1
  canPersistRef.set (mode != 2)
  return mode

/-- Legacy helper: true iff `klog` requires a Boot PIN (`probeUfsNv2Mode == 2`). -/
def hasSavedBlockOnUfs (scratchBase : UInt64) : BaseIO Bool := do
  return (← probeUfsNv2Mode scratchBase) == 2

/-- Constant-time verification of a candidate Boot PIN against the currently unlocked `rootIkmRef`. -/
def verifyCurrentPin (scratchBase : UInt64) (pinDigits : @& ByteArray) : BaseIO Bool := do
  if !isValidPinDigits pinDigits then return false
  if !(← isPinProtected) then return false
  let some curIkm ← rootIkmRef.get | return false
  let (g0, g1) ←
    if ← qemuSimRef.get then
      pure (0x51454D5553494C4F, 0x3030303030303031)
    else
      let some arena ← initUfsArena scratchBase | return false
      match ← Ufs.readGptDiskGuid false arena with
      | some gs => pure gs
      | none => return false
  let rounds := if ← qemuSimRef.get then 64 else pinKdfRounds
  match derivePinRootSecretBytes pinDigits g0 g1 rounds with
  | some cand => return ctEq32 curIkm cand
  | none => return false

/-- Loads a device-bound no-PIN (`ver=3`) `SILO_NV2` snapshot without prompting for a Boot PIN.
    Explicitly keeps `pinProtected = false` and `Btc.Signer.setPinUnlocked false` and strips
    any PIN-only secrets defensively. -/
def loadNoPinFromUfs (scratchBase : UInt64) : BaseIO (Option NvCfg) := do
  if ← qemuSimRef.get then
    lastErrRef.set "qemu_sim"
    return none
  let some arena ← initUfsArena scratchBase | return none
  let some (g0, g1) ← Ufs.readGptDiskGuid false arena
    | do
      lastErrRef.set "no_gpt_guid"
      return none
  let noPinIkm := AeadKdf.secretBufOfBytes (deriveNoPinRootSecretBytes g0 g1)
  let key? := deriveNvAeadKey noPinIkm g0 g1
  let _ := SecretBuffer.wipe noPinIkm
  let some key32 := key?
    | do
      lastErrRef.set "kdf_fail"
      return none
  let b0 ← Ufs.readNv1Block false arena nvPartName 0
  let b1 ← Ufs.readNv1Block false arena nvPartName 1
  scannedRef.set true
  let res := pickNewestValidWithVer nv2FormatVerNoPin key32 b0 b1
  let _ := SecretBuffer.wipe key32
  match res with
  | none =>
    lastErrRef.set "nopin_open_fail"
    return none
  | some (slot, seq, lba, rawCfg) =>
    let cfg := stripPinOnlySecrets rawCfg
    rootIkmRef.set none
    pinProtectedRef.set false
    lockOnSleepRef.set false
    canPersistRef.set true
    Btc.Signer.setPinUnlocked false
    loadedOkRef.set true
    lastSlotRef.set slot
    lastSeqRef.set seq
    lastLbaRef.set lba
    lastSavedPtRef.set (encodeNvCfg cfg)
    lastErrRef.set "loaded_nopin"
    return some cfg

/-- Permanently wipes BOTH `SILO_NV2` slots `(0, 1)` on `klog` and resets all in-memory
    secrets & credentials, returning the phone to a fresh no-PIN auto-boot state. -/
def wipeAllSlotsOnUfs (scratchBase : UInt64) : BaseIO Bool := do
  let mut diskOk := true
  if !(← qemuSimRef.get) then
    match ← initUfsArena scratchBase with
    | none => diskOk := false
    | some arena =>
      let w0 ← Ufs.wipeNv1BlockGuarded false arena nvPartName 0
      let w1 ← Ufs.wipeNv1BlockGuarded false arena nvPartName 1
      lastWrResRef.set (if (w1 >>> 63) == 1 then w1 else w0)
      diskOk := (w0 >>> 63) == 1 && (w1 >>> 63) == 1
  rootIkmRef.set none
  pinProtectedRef.set false
  lockOnSleepRef.set false
  canPersistRef.set true
  Btc.Signer.setPinUnlocked false
  loadedOkRef.set false
  scannedRef.set true
  lastSeqRef.set 0
  lastSlotRef.set 1
  lastLbaRef.set 0
  lastSavedPtRef.set (ByteArray.emptyWithCapacity 0)
  persistedCfgRef.set {}
  autoModemRef.set false
  WifiBoot.setSavedCreds false 0 (ByteArray.emptyWithCapacity 0) (ByteArray.emptyWithCapacity 0)
  CapBroker.importWinnowPersistCfg (ByteArray.emptyWithCapacity 0) 0 (ByteArray.emptyWithCapacity 0) (ByteArray.emptyWithCapacity 0)
  let _ ← CapBroker.importBtcVaultEntropies (ByteArray.emptyWithCapacity 0) (ByteArray.emptyWithCapacity 0) (ByteArray.emptyWithCapacity 0)
  CapBroker.importMailVaultPersistCfg {}
  CapBroker.importCloudBackupPersistCfg {}
  lastErrRef.set (if diskOk then "wiped" else "wipe_err")
  return diskOk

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

/-- Scans `klog` tail slots `(0, 1)` on LUN0 and decrypts the newest valid `SILO_NV2` AEAD snapshot. -/
def loadFromUfs (scratchBase : UInt64) : BaseIO (Option NvCfg) := do
  if ← qemuSimRef.get then
    lastErrRef.set "qemu_sim"
    return none
  let some rootIkmBytes ← rootIkmRef.get
    | do
      lastErrRef.set "no_root_secret"
      return none
  let some arena ← initUfsArena scratchBase | return none
  let some (g0, g1) ← Ufs.readGptDiskGuid false arena
    | do
      lastErrRef.set "no_gpt_guid"
      return none
  let rootIkm := AeadKdf.secretBufOfBytes rootIkmBytes
  let key? := deriveNvAeadKey rootIkm g0 g1
  let _ := SecretBuffer.wipe rootIkm
  let some key32 := key?
    | do
      lastErrRef.set "kdf_fail"
      return none
  let b0 ← Ufs.readNv1Block false arena nvPartName 0
  let b1 ← Ufs.readNv1Block false arena nvPartName 1
  scannedRef.set true
  let res := pickNewestValid key32 b0 b1
  let _ := SecretBuffer.wipe key32
  match res with
  | none =>
    let d0 ← Ufs.diagNv1Slot false arena nvPartName 0
    let d1 ← Ufs.diagNv1Slot false arena nvPartName 1
    let tag :=
      match b0, b1 with
      | some _, _ | _, some _ => "open_or_dec_fail(" ++ d0 ++ "," ++ d1 ++ ")"
      | none, none =>
        if (d0 == "zero" || d0 == "ones") && (d1 == "zero" || d1 == "ones") then "empty_or_uninit"
        else "s0=" ++ d0 ++ ",s1=" ++ d1
    lastErrRef.set tag
    return none
  | some (slot, seq, lba, cfg) =>
    loadedOkRef.set true
    lastSlotRef.set slot
    lastSeqRef.set seq
    lastLbaRef.set lba
    lastSavedPtRef.set (encodeNvCfg cfg)
    lastErrRef.set "loaded"
    return some cfg

/-- Snapshots current Wi-Fi, Beeper, SIP, and Vault/device state and writes an A/B `SILO_NV1` block to `klog`. -/
def saveSnapshot (scratchBase : UInt64)
    (lockdown airplane wifiEn : Bool) (gate : Vault.VaultRevealGate) : BaseIO String := do
  if ← qemuSimRef.get then
    lastErrRef.set "qemu_sim"
    return "NV1 SAVE: SKIP qemu_sim\n"
  let (wAuto, wKey, wSsid, wPsk) ← WifiBoot.getSavedCreds
  let (bCfg, bTls, bHostIp, bWanIp, bPort, bPubHost, bPin, bTok) ← Beeper.exportPersistCfg
  let (sMode, sGwIp, sGwPort, sHost, sDom, sUser, sPass, sPin) ← VoiceCall.exportPersistCfg
  let (sigMn, sigIdx, sigHost, sigSpki) ← CapBroker.exportWinnowPersistCfg
  let (btcMEnt, btcSEnt) ← CapBroker.exportBtcVaultEntropies
  let mvCfg ← CapBroker.exportMailVaultPersistCfg
  let cloudCfg ← CapBroker.exportCloudBackupPersistCfg
  let (canaryStrict, canaryEv) ← getCanaryPersist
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
    lockOnSleep := (← lockOnSleepRef.get)
    batterySaver := (← Power.getBatterySaverManual)
    chargeLimit80 := (← Power.getChargeLimit80)
    signetRecvIdx := sigIdx
    signetMnemonic := sigMn
    signetHost := sigHost
    signetSpki := sigSpki
    mvCfg := mvCfg
    cloudCfg := cloudCfg
    canaryStrictKill := canaryStrict
    canaryEvents := canaryEv
    btcMainnetEnt := btcMEnt
    btcSignetEnt := btcSEnt
  }
  if !(← canPersistRef.get) then
    lastErrRef.set "pin_locked"
    return "NV2 SAVE: ERR pin_locked\n"
  let usePin ← isPinProtected
  let effCfg := if usePin then cfg else stripPinOnlySecrets cfg
  let effVer := if usePin then nv2FormatVer else nv2FormatVerNoPin
  persistedCfgRef.set effCfg
  let pt := encodeNvCfg effCfg
  if pt.size > nv2MaxPtBytes then
    lastErrRef.set "payload_too_big"
    return "NV2 SAVE: ERR payload_too_big\n"
  let prevPt ← lastSavedPtRef.get
  let curSeqPre ← lastSeqRef.get
  if curSeqPre > 0 && prevPt.size > 0 && bytesEq pt prevPt then
    return "NV1 SAVE: SKIP unchanged seq=" ++ Nat.repr curSeqPre.toNat ++ "\n"
  let some arena ← initUfsArena scratchBase
    | return "NV2 SAVE: ERR " ++ (← lastErrRef.get) ++ "\n"
  let some (g0, g1) ← Ufs.readGptDiskGuid false arena
    | do
      lastErrRef.set "no_gpt_guid"
      return "NV2 SAVE: ERR no_gpt_guid\n"
  let key? : Option (@* SecretBuffer) ←
    if usePin then
      match ← rootIkmRef.get with
      | none => pure none
      | some rootIkmBytes =>
        let rootIkm := AeadKdf.secretBufOfBytes rootIkmBytes
        let k := deriveNvAeadKey rootIkm g0 g1
        let _ := SecretBuffer.wipe rootIkm
        pure k
    else
      let noPinIkm := AeadKdf.secretBufOfBytes (deriveNoPinRootSecretBytes g0 g1)
      let k := deriveNvAeadKey noPinIkm g0 g1
      let _ := SecretBuffer.wipe noPinIkm
      pure k
  let some key32 := key?
    | do
      lastErrRef.set "kdf_fail"
      return "NV2 SAVE: ERR kdf_fail\n"
  if !(← scannedRef.get) then
    let b0 ← Ufs.readNv1Block false arena nvPartName 0
    let b1 ← Ufs.readNv1Block false arena nvPartName 1
    scannedRef.set true
    match pickNewestValidWithVer effVer key32 b0 b1 with
    | some (s, q, l, _) =>
      lastSlotRef.set s
      lastSeqRef.set q
      lastLbaRef.set l
    | none => pure ()
  let curSeq ← lastSeqRef.get
  let curSlot ← lastSlotRef.get
  let nextSeq : UInt32 := curSeq + 1
  let targetSlot : UInt64 := if curSlot == 0 then 1 else 0
  let nonce12 ← mkFreshNonce12 nextSeq
  let blk? := sealNv2BlockWithVer effVer key32 nonce12 nextSeq pt
  let _ := SecretBuffer.wipe key32
  let some blk := blk?
    | return "NV2 SAVE: ERR seal\n"
  let wr ← Ufs.writeNv1BlockGuarded false arena nvPartName targetSlot blk
  lastWrResRef.set wr
  if (wr >>> 63) == 1 then
    let lba := wr &&& 0xFFFFFFFFFFFF
    lastSeqRef.set nextSeq
    lastSlotRef.set targetSlot
    lastLbaRef.set lba
    lastSavedPtRef.set pt
    lastErrRef.set (if usePin then "saved" else "saved_nopin")
    return "NV1 SAVE: OK part=" ++ nvPartName ++ " mode=" ++ (if usePin then "pin" else "nopin") ++
      " slot=" ++ Nat.repr targetSlot.toNat ++
      " lba=" ++ Nat.repr lba.toNat ++ " seq=" ++ Nat.repr nextSeq.toNat ++
      " pt=" ++ Nat.repr pt.size ++ "B\n"
  else
    lastErrRef.set ("write_err=" ++ Console.hex64Str wr)
    return "NV1 SAVE: ERR wr=" ++ Console.hex64Str wr ++ "\n"

/-- Sets a new Boot PIN (or changes an existing Boot PIN), re-encrypting `SILO_NV2` in `ver=2`
    PIN-protected mode and wiping any stale `ver=3` slot so strict BFU lock is enforced immediately. -/
def setOrChangeBootPin (scratchBase : UInt64) (newPin : @& ByteArray)
    (lockdown airplane wifiEn : Bool) : BaseIO (Bool × String) := do
  if !isValidPinDigits newPin then
    return (false, "PIN: ERR bad_pin_format\n")
  let ok ← setRootSecretFromPin scratchBase newPin
  if !ok then
    return (false, "PIN: ERR " ++ (← lastErrRef.get) ++ "\n")
  if !(← qemuSimRef.get) then
    match ← initUfsArena scratchBase with
    | some arena =>
      let _ ← Ufs.wipeNv1BlockGuarded false arena nvPartName 0
      let _ ← Ufs.wipeNv1BlockGuarded false arena nvPartName 1
    | none => pure ()
  lastSavedPtRef.set (ByteArray.emptyWithCapacity 0)
  let sv ← saveSnapshot scratchBase lockdown airplane wifiEn {}
  loadedOkRef.set true
  return (sv.startsWith "NV1 SAVE: OK" || sv.startsWith "NV1 SAVE: SKIP", sv)

/-- Removes the Boot PIN: wipes old `ver=2` PIN-protected slots on `klog`, clears in-memory
    PIN-gated secrets (Bitcoin mainnet & MailVault), disables `lockOnSleep`, and writes a fresh
    `ver=3` no-PIN snapshot preserving Wi-Fi and basic settings for auto-boot. -/
def removeBootPin (scratchBase : UInt64) (lockdown airplane wifiEn : Bool) : BaseIO (Bool × String) := do
  if !(← qemuSimRef.get) then
    match ← initUfsArena scratchBase with
    | some arena =>
      let _ ← Ufs.wipeNv1BlockGuarded false arena nvPartName 0
      let _ ← Ufs.wipeNv1BlockGuarded false arena nvPartName 1
    | none => pure ()
  rootIkmRef.set none
  pinProtectedRef.set false
  lockOnSleepRef.set false
  canPersistRef.set true
  Btc.Signer.setPinUnlocked false
  let (_, btcS) ← CapBroker.exportBtcVaultEntropies
  let _ ← CapBroker.importBtcVaultEntropies (ByteArray.emptyWithCapacity 0) btcS (ByteArray.emptyWithCapacity 0)
  CapBroker.importMailVaultPersistCfg {}
  CapBroker.importCloudBackupPersistCfg {}
  lastSavedPtRef.set (ByteArray.emptyWithCapacity 0)
  let sv ← saveSnapshot scratchBase lockdown airplane wifiEn {}
  return (sv.startsWith "NV1 SAVE: OK" || sv.startsWith "NV1 SAVE: SKIP", sv)

/-- Restores loaded `NvCfg` into `WifiBoot`, `Beeper`, `VoiceCall`, `ServiceHvcs` kill-switches, and Winnow KV store, auto-joining Wi-Fi if configured. -/
def applyToRuntime (scratchBase sharedBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState)
    (cfg : NvCfg) : BaseIO (Bool × Bool × Bool × Vault.VaultRevealGate) := do
  persistedCfgRef.set cfg
  ServiceHvcs.setKillSwitches cfg.airplane cfg.lockdown
  Beeper.importPersistCfg sharedBase cfg.beeperCfg cfg.beeperTls cfg.beeperHostIp cfg.beeperWanIp
    cfg.beeperPort cfg.beeperPubHost cfg.beeperSpkiPin cfg.beeperToken
  if cfg.sipCfg then
    VoiceCall.importPersistCfg cfg.sipMode cfg.sipGwIp cfg.sipGwPort
      cfg.sipHost cfg.sipDomain cfg.sipUser cfg.sipPass cfg.sipSpkiPin
  CapBroker.importWinnowPersistCfg cfg.signetMnemonic cfg.signetRecvIdx cfg.signetHost cfg.signetSpki
  let _ ← CapBroker.importBtcVaultEntropies cfg.btcMainnetEnt cfg.btcSignetEnt cfg.signetMnemonic
  CapBroker.importMailVaultPersistCfg cfg.mvCfg
  CapBroker.importCloudBackupPersistCfg cfg.cloudCfg
  applyCanaryPersist cfg.canaryStrictKill cfg.canaryEvents
  autoModemRef.set cfg.autoModem
  lockOnSleepRef.set (cfg.lockOnSleep && (← isPinProtected))
  Power.setBatterySaverManual cfg.batterySaver
  let _ ← Power.setChargeLimit80 false cfg.chargeLimit80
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

def statusString : BaseIO String := do
  let ok ← loadedOkRef.get
  let pinSet ← isPinProtected
  let sleepLk ← lockOnSleepRef.get
  let seq ← lastSeqRef.get
  let slot ← lastSlotRef.get
  let lba ← lastLbaRef.get
  let wr ← lastWrResRef.get
  let err ← lastErrRef.get
  return "NV1 STATUS: part=" ++ nvPartName ++
    " loaded=" ++ (if ok then "1" else "0") ++
    " pin=" ++ (if pinSet then "1" else "0") ++
    " mode=" ++ (if pinSet then "pin" else "nopin") ++
    " sleepLock=" ++ (if sleepLk then "1" else "0") ++
    " slot=" ++ Nat.repr slot.toNat ++
    " lba=" ++ Nat.repr lba.toNat ++
    " seq=" ++ Nat.repr seq.toNat ++
    " autoModem=" ++ (if (← autoModemRef.get) then "1" else "0") ++
    " wr=" ++ Console.hex64Str wr ++
    " msg=" ++ err ++ "\n"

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
    cloudCfg := {
      configured := true
      https := true
      overrideIp := 0
      port := 443
      host := "backup.example.invalid".toUTF8
      spkiPin := testPin
      deviceId := "komodo-nv-test".toUTF8
      hwKeyRec := ByteArray.emptyWithCapacity 0
    }
    canaryStrictKill := false
    canaryEvents := ModemCanary.encodeEvent
      (ModemCanary.encodeEvent (ByteArray.emptyWithCapacity 48) {
        bootSeq := 3, monoSec := 19, kind := ModemCanary.kindSilentSmsType0,
        action := ModemCanary.actionDropAndAlert, chOrVid := 246, msgIdOrInfo := 0x010C, addrOrMeta := 0x4000
      }) {
        bootSeq := 4, monoSec := 25, kind := ModemCanary.kindS2mpuDmaFault,
        action := ModemCanary.actionHardKill, chOrVid := 0, msgIdOrInfo := 0x00200001, addrOrMeta := 0x80080000
      }
    btcMainnetEnt := ByteArray.mk (Array.replicate 16 0x33)
    btcSignetEnt := ByteArray.emptyWithCapacity 0
  }
  let pt := encodeNvCfg cfg
  let btcSuffixSize := 4 + (2 + cfg.btcMainnetEnt.size) + (2 + cfg.btcSignetEnt.size)
  let canarySuffixSize := 4 + 1 + 2 + cfg.canaryEvents.size
  let cloudSuffixSize :=
    7 +
    (2 + cfg.cloudCfg.host.size) + (2 + cfg.cloudCfg.spkiPin.size) +
    (2 + cfg.cloudCfg.deviceId.size) + (2 + cfg.cloudCfg.hwKeyRec.size)
  let mvSuffixSize :=
    10 +
    (2 + mvCfgIn.origin.size) + (2 + mvCfgIn.spkiPin.size) +
    (2 + mvCfgIn.cfId.size) + (2 + mvCfgIn.cfSec.size) +
    (2 + mvCfgIn.devId.size) + (2 + mvCfgIn.devSec.size) +
    (2 + mvCfgIn.devKey.size) + (2 + mvCfgIn.devName.size) +
    (2 + mvCfgIn.hwKeyRec.size) + (2 + mvCfgIn.keysJson.size)
  let v5CanaryOnlySize := pt.size - btcSuffixSize
  let v4CloudOnlySize := v5CanaryOnlySize - canarySuffixSize
  let v3MvOnlySize := v4CloudOnlySize - cloudSuffixSize
  let v2WinnowOnlySize := v3MvOnlySize - mvSuffixSize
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
      v1.mvCfg.origin.size == 0 && v1.mvCfg.hwKeyRec.size == 0 &&
      !v1.cloudCfg.configured &&
      v1.canaryStrictKill && v1.canaryEvents.size == 0
    | none => false
  let v2WinnowCompatOk := match decodeNvCfg (slicePrefix v2WinnowOnlySize) with
    | some v2 =>
      bytesEq v2.wifiSsid cfg.wifiSsid &&
      v2.signetRecvIdx == 7 && bytesEq v2.signetMnemonic cfg.signetMnemonic &&
      bytesEq v2.signetHost cfg.signetHost && bytesEq v2.signetSpki cfg.signetSpki &&
      v2.mvCfg.origin.size == 0 && v2.mvCfg.hwKeyRec.size == 0 &&
      !v2.cloudCfg.configured &&
      v2.canaryStrictKill && v2.canaryEvents.size == 0
    | none => false
  let v3MvCompatOk := match decodeNvCfg (slicePrefix v3MvOnlySize) with
    | some v3 =>
      bytesEq v3.mvCfg.origin mvCfgIn.origin && !v3.cloudCfg.configured &&
      v3.canaryStrictKill && v3.canaryEvents.size == 0
    | none => false
  let v4CloudCompatOk := match decodeNvCfg (slicePrefix v4CloudOnlySize) with
    | some v4 =>
      v4.cloudCfg.configured && bytesEq v4.cloudCfg.host cfg.cloudCfg.host &&
      v4.canaryStrictKill && v4.canaryEvents.size == 0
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
              bytesEq dec.mvCfg.keysJson mvCfgIn.keysJson &&
              dec.cloudCfg.configured && dec.cloudCfg.https && dec.cloudCfg.port == 443 &&
              bytesEq dec.cloudCfg.host cfg.cloudCfg.host &&
              bytesEq dec.cloudCfg.spkiPin cfg.cloudCfg.spkiPin &&
              bytesEq dec.cloudCfg.deviceId cfg.cloudCfg.deviceId &&
              dec.canaryStrictKill == false &&
              bytesEq dec.canaryEvents cfg.canaryEvents &&
              bytesEq dec.btcMainnetEnt cfg.btcMainnetEnt
            CapBroker.importWinnowPersistCfg dec.signetMnemonic dec.signetRecvIdx dec.signetHost dec.signetSpki
            let (exMn, exIdx, exHost, exSpki) ← CapBroker.exportWinnowPersistCfg
            let migratedLegacy ← CapBroker.importBtcVaultEntropies dec.btcMainnetEnt dec.btcSignetEnt dec.signetMnemonic
            let (exBtcM, exBtcS) ← CapBroker.exportBtcVaultEntropies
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
              exMn.size == 0 &&
              bytesEq exBtcM cfg.btcMainnetEnt &&
              exBtcS.size == 16 &&
              migratedLegacy &&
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
            CapBroker.importWinnowPersistCfg (ByteArray.emptyWithCapacity 0) 0 (ByteArray.emptyWithCapacity 0) (ByteArray.emptyWithCapacity 0)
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
            pure (rfcOk && fieldsOk && v1CompatOk && v2WinnowCompatOk && v3MvCompatOk && v4CloudCompatOk && kvRtOk && negOk && fallbackOk)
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
  let twoModeOk :=
    let noPinIkm := AeadKdf.secretBufOfBytes (deriveNoPinRootSecretBytes 0x0102030405060708 0x1112131415161718)
    let npKey? := deriveNvAeadKey noPinIkm 0x0102030405060708 0x1112131415161718
    let _ := SecretBuffer.wipe noPinIkm
    let cfgSlp : NvCfg := { cfg with lockOnSleep := true }
    let slpRtOk := match decodeNvCfg (encodeNvCfg cfgSlp) with
      | some d => d.lockOnSleep
      | none => false
    let stripped := stripPinOnlySecrets cfgSlp
    let stripOk :=
      !stripped.lockOnSleep &&
      stripped.btcMainnetEnt.size == 0 &&
      stripped.mvCfg.origin.size == 0 &&
      !stripped.cloudCfg.configured &&
      bytesEq stripped.wifiSsid cfg.wifiSsid
    let ctOk :=
      let a32 := deriveNoPinRootSecretBytes 1 2
      let b32 := deriveNoPinRootSecretBytes 1 3
      ctEq32 a32 a32 && !ctEq32 a32 b32
    let verOk :=
      match npKey? with
      | some nk =>
        let r :=
          match sealNv2BlockWithVer nv2FormatVerNoPin nk n11 5 (encodeNvCfg stripped),
                sealNv2BlockWithVer nv2FormatVer nk n12 5 pt with
          | some bNp, some bPin =>
            let openOk :=
              (openNv2BlockWithVer nv2FormatVerNoPin nk bNp).isSome &&
              (openNv2Block nk bNp).isNone &&
              (openNv2BlockWithVer nv2FormatVerNoPin nk bPin).isNone
            let modeOk :=
              classifyNv2Mode none none == 0 &&
              classifyNv2Mode (some (1, bNp)) none == 1 &&
              classifyNv2Mode (some (1, bPin)) none == 2 &&
              classifyNv2Mode (some (1, bNp)) (some (2, bPin)) == 2
            openOk && modeOk
          | _, _ => false
        let _ := SecretBuffer.wipe nk
        r
      | none => false
    slpRtOk && stripOk && ctOk && verOk
  let ok := ok && pinKdfOk && twoModeOk
  Console.puts scratchBase "QEMU NvConfig   : "
  Console.println scratchBase (if ok then "PASS (PBKDF2+HKDF-SHA256 + 2-Mode AEAD)" else "FAIL")
  return ok

end NvConfig

end SiloEl2
