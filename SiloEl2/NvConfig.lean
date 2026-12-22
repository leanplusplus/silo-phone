import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Ufs
import SiloEl2.Vault
import SiloEl2.WifiS2mpu
import SiloEl2.WifiBoot
import SiloEl2.Beeper
import SiloEl2.VoiceCall
import SiloEl2.ServiceHvcs
import SiloEl2.CapBroker

/-! Cold-Reboot Encrypted Configuration Manager (`SILO_NV1` on LUN0 `klog` tail A/B slots). -/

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
  deriving Inhabited

initialize loadedOkRef  : IO.Ref Bool   ← IO.mkRef false
initialize persistedCfgRef : IO.Ref NvCfg ← IO.mkRef {}

private def bytesEq (a b : @& ByteArray) : Bool := a == b
initialize scannedRef   : IO.Ref Bool   ← IO.mkRef false
initialize lastSeqRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize lastSlotRef  : IO.Ref UInt64 ← IO.mkRef 1
initialize lastLbaRef   : IO.Ref UInt64 ← IO.mkRef 0
initialize lastWrResRef : IO.Ref UInt64 ← IO.mkRef 0
initialize lastErrRef   : IO.Ref String ← IO.mkRef "uninitialized"
initialize qemuSimRef   : IO.Ref Bool   ← IO.mkRef false
initialize autoModemRef : IO.Ref Bool   ← IO.mkRef false

def getAutoModem : BaseIO Bool := autoModemRef.get
def setAutoModem (v : Bool) : BaseIO Unit := autoModemRef.set v

def setQemuSim (v : Bool) : BaseIO Unit :=
  qemuSimRef.set v

private def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32Le (pushU32Le b v.toUInt32) (v >>> 32).toUInt32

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
  -- Backwards-compatible with v1 snapshots that end right after sipSpkiPin
  let (signetRecvIdx, signetMnemonic, signetHost, signetSpki) ←
    if o10 == b.size then
      some ((0 : UInt32), ByteArray.emptyWithCapacity 0, ByteArray.emptyWithCapacity 0, ByteArray.emptyWithCapacity 0)
    else if o10 + 4 <= b.size then do
      let sIdx := SiloPlatform.read32Le b o10
      let (sMn, o11) ← takeBytesU16 b (o10 + 4) 512
      let (sHost, o12) ← takeBytesU16 b o11 64
      let (sSpki, _) ← takeBytesU16 b o12 32
      some (sIdx, sMn, sHost, sSpki)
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
  }

/-- Derives a deterministic 64-bit `SILO_NV1` device key from the LUN0 GPT DiskGUID. -/
def deriveNvKey (g0 g1 : UInt64) : UInt64 :=
  let inp := pushU64Le (pushU64Le "SILO_NV1_KDF_V1!".toUTF8 g0) g1
  let h := Vault.b3HashPublicBytes inp inp.size
  (h.w0 ^^^ h.w2) ||| 1

private def pickNewestValid (key : UInt64)
    (b0 b1 : Option (UInt64 × ByteArray)) : Option (UInt64 × UInt32 × UInt64 × NvCfg) :=
  let openSlot := fun (slot : UInt64) (ob : Option (UInt64 × ByteArray)) =>
    match ob with
    | none => none
    | some (lba, blk) =>
      match Vault.openNv1Block key blk with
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

private def initUfsArena (_scratchBase : UInt64) : BaseIO (Option Hal.UfsDmaArena) := do
  if (← Hal.probeRd32 0x13200000) == 0xDEADFA17 then
    lastErrRef.set "no_ufs_mmio"
    return none
  let ufsArena := Hal.mkUfsDmaArena 0x84400000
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

/-- Scans `klog` tail slots `(0, 1)` on LUN0 and decrypts the newest valid `SILO_NV1` snapshot. -/
def loadFromUfs (scratchBase : UInt64) : BaseIO (Option NvCfg) := do
  if ← qemuSimRef.get then
    lastErrRef.set "qemu_sim"
    return none
  let some arena ← initUfsArena scratchBase | return none
  let some (g0, g1) ← Ufs.readGptDiskGuid false arena
    | do
      lastErrRef.set "no_gpt_guid"
      return none
  let key := deriveNvKey g0 g1
  let b0 ← Ufs.readNv1Block false arena nvPartName 0
  let b1 ← Ufs.readNv1Block false arena nvPartName 1
  scannedRef.set true
  match pickNewestValid key b0 b1 with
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
  }
  persistedCfgRef.set cfg
  let pt := encodeNvCfg cfg
  if pt.size > Vault.nv1MaxPtBytes then
    lastErrRef.set "payload_too_big"
    return "NV1 SAVE: ERR payload_too_big\n"
  let some arena ← initUfsArena scratchBase
    | return "NV1 SAVE: ERR " ++ (← lastErrRef.get) ++ "\n"
  let some (g0, g1) ← Ufs.readGptDiskGuid false arena
    | do
      lastErrRef.set "no_gpt_guid"
      return "NV1 SAVE: ERR no_gpt_guid\n"
  let key := deriveNvKey g0 g1
  if !(← scannedRef.get) then
    let b0 ← Ufs.readNv1Block false arena nvPartName 0
    let b1 ← Ufs.readNv1Block false arena nvPartName 1
    scannedRef.set true
    match pickNewestValid key b0 b1 with
    | some (s, q, l, _) =>
      lastSlotRef.set s
      lastSeqRef.set q
      lastLbaRef.set l
    | none => pure ()
  let curSeq ← lastSeqRef.get
  let curSlot ← lastSlotRef.get
  let nextSeq : UInt32 := curSeq + 1
  let targetSlot : UInt64 := if curSlot == 0 then 1 else 0
  let nonce := (← Hal.cntpct) ^^^ (nextSeq.toUInt64 <<< 32) ^^^ 0x4E56314346475631
  let some blk := Vault.sealNv1Block key nonce nextSeq pt
    | return "NV1 SAVE: ERR seal\n"
  let wr ← Ufs.writeNv1BlockGuarded false arena nvPartName targetSlot blk
  lastWrResRef.set wr
  if (wr >>> 63) == 1 then
    let lba := wr &&& 0xFFFFFFFFFFFF
    lastSeqRef.set nextSeq
    lastSlotRef.set targetSlot
    lastLbaRef.set lba
    lastErrRef.set "saved"
    return "NV1 SAVE: OK part=" ++ nvPartName ++ " slot=" ++ Nat.repr targetSlot.toNat ++
      " lba=" ++ Nat.repr lba.toNat ++ " seq=" ++ Nat.repr nextSeq.toNat ++
      " pt=" ++ Nat.repr pt.size ++ "B\n"
  else
    lastErrRef.set ("write_err=" ++ Console.hex64Str wr)
    return "NV1 SAVE: ERR wr=" ++ Console.hex64Str wr ++ "\n"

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

def statusString : BaseIO String := do
  let ok ← loadedOkRef.get
  let seq ← lastSeqRef.get
  let slot ← lastSlotRef.get
  let lba ← lastLbaRef.get
  let wr ← lastWrResRef.get
  let err ← lastErrRef.get
  return "NV1 STATUS: part=" ++ nvPartName ++
    " loaded=" ++ (if ok then "1" else "0") ++
    " slot=" ++ Nat.repr slot.toNat ++
    " lba=" ++ Nat.repr lba.toNat ++
    " seq=" ++ Nat.repr seq.toNat ++
    " autoModem=" ++ (if (← autoModemRef.get) then "1" else "0") ++
    " wr=" ++ Console.hex64Str wr ++
    " msg=" ++ err ++ "\n"

def selfTestNvConfig (scratchBase : UInt64) : BaseIO Bool := do
  let testMnemonic := "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about".toUTF8
  let testPin : ByteArray := ByteArray.mk (Array.replicate 32 0xA5)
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
  }
  let pt := encodeNvCfg cfg
  -- Verify backwards-compatibility with v1 snapshots truncated right after sipSpkiPin (no Winnow suffix)
  let v1OnlySize := pt.size - (4 + 2 + testMnemonic.size + 2 + "mempool.space".toUTF8.size + 2 + testPin.size)
  let v1Slice := Id.run do
    let mut s := ByteArray.emptyWithCapacity v1OnlySize
    for i in [:v1OnlySize] do
      s := s.push (pt.get! i)
    return s
  let v1CompatOk := match decodeNvCfg v1Slice with
    | some v1 =>
      bytesEq v1.wifiSsid cfg.wifiSsid &&
      v1.signetMnemonic.size == 0 && v1.signetRecvIdx == 0 &&
      v1.signetHost.size == 0 && v1.signetSpki.size == 0
    | none => false
  let k := deriveNvKey 0x0102030405060708 0x1112131415161718
  let ok ←
    match Vault.sealNv1Block k 0xAA01 11 pt, Vault.sealNv1Block k 0xAA02 12 pt with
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
          bytesEq dec.signetSpki cfg.signetSpki
        CapBroker.importWinnowPersistCfg dec.signetMnemonic dec.signetRecvIdx dec.signetHost dec.signetSpki
        let (exMn, exIdx, exHost, exSpki) ← CapBroker.exportWinnowPersistCfg
        let kvRtOk :=
          bytesEq exMn cfg.signetMnemonic &&
          exIdx == 7 &&
          bytesEq exHost cfg.signetHost &&
          bytesEq exSpki cfg.signetSpki &&
          CapBroker.defaultMempoolSpkiPin.size == 32
        -- Clean up QEMU test KV store before boot
        CapBroker.importWinnowPersistCfg (ByteArray.emptyWithCapacity 0) 0 (ByteArray.emptyWithCapacity 0) (ByteArray.emptyWithCapacity 0)
        let tampered := b12.set! 64 ((b12.get! 64) ^^^ 0xFF)
        let fallbackOk :=
          match pickNewestValid k (some (36869, b11)) (some (36868, tampered)) with
          | some (slotF, seqF, _, _) => slotF == 0 && seqF == 11
          | none => false
        pure (fieldsOk && v1CompatOk && kvRtOk && fallbackOk)
      | none => pure false
    | _, _ => pure false
  Console.puts scratchBase "QEMU NvConfig   : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end NvConfig

end SiloEl2
