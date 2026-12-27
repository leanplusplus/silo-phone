import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Stage2
import SiloEl2.Scheduler
import SiloEl2.Vault
import SiloEl2.VaultStore
import SiloEl2.SecElem
import SiloEl2.KeyBackend
import SiloEl2.Ufs
import SiloEl2.WifiPcie
import SiloEl2.WifiS2mpu
import SiloEl2.ModemPcie
import SiloEl2.CameraHw

/-! # SiloEl2.ServiceHvcs — Wave 5 Least-Privilege EL2 Hardware Proxy HVCs (`0x0202..0x0206`)

Wires `Stage2.ServiceHvcCallbacks` into the minimal EL2 TCB so isolated EL1 driver/protocol
guests (`NetGuest`, `VoiceGuest`, `WifiDriverGuest`, `ModemDriverGuest`, `MediaGuest`) can
exercise hardware without touching sensitive MMIO, UFS, S2MPU, PMIC, or raw Vault keys:

  - `0x0202` `HVC_VAULT_SIGN` / `HVC_VAULT_UNSEAL`:
    * `VSVC` (`0x00110000`): per-VMID/appId-gated P-256 transcript digest signing (`KeyBackend.sign`,
      never exposing long-lived private keys to EL1) and origin-scoped secret unsealing (`VaultStore`).
    * `VLTU` / `VLTR` (`0x00114000` / `0x00115000`): SSID/BSSID-scoped 32-byte derived PMK unsealing
      for the isolated Wi-Fi driver guest (never exposes raw passphrase or master key).
  - `0x0203` `HVC_BLK_READ`:
    * UFS VID 0 S2MPU-caged read-only partition slice read (`modem_a` / `vendor_a` allowlisted LBAs).
    * Strictly rejects writes, LBA `< 34`, `klog`, out-of-slice LBAs, and unaligned/out-of-range `dst_pa`.
  - `0x0204` `HVC_DOORBELL`:
    * Narrow PCIe0 (modem) / PCIe1 (Wi-Fi) doorbell gated on RC link + S2MPU armed +
      Airplane/Lockdown kill-switches.
  - `0x0205` `HVC_I2C_CAM`:
    * Allowlisted `hsi2c_2/3/4/5` camera sensor addresses only (PMIC/MCLK/unknown bus/addr fail closed).
  - `0x0206` `HVC_IPC_NOTIFY`:
    * Wakes/notifies target service VMID via `SiloEl2.Scheduler.wakeVmid`.
-/

namespace SiloEl2

namespace ServiceHvcs

-- Shared-memory layout constants matching `SiloGuests/Common/ln_service_abi.h` and `el1_guests/silo_guest_abi.h`
def vsvcShmOff       : UInt64 := 0x00110000
def vsvcMagic        : UInt32 := 0x56535643 -- "VSVC" (matches LN_SVC_VAULT_MAGIC)
def vsvcOpSign       : UInt32 := 0
def vsvcOpUnseal     : UInt32 := 1
def vsvcOpAttest     : UInt32 := 2

def vltuReqOff       : UInt64 := 0x00114000
def vltrRespOff      : UInt64 := 0x00115000
def vltuMagic        : UInt32 := 0x564C5455 -- "VLTU"
def vltrMagic        : UInt32 := 0x564C5452 -- "VLTR"
def vltuOpUnsealPmk  : UInt32 := 1
def vltuOpUnsealKey  : UInt32 := 2

def shmWindowSize    : UInt64 := 0x00200000
def el2RamBase       : UInt64 := 0x80000000
def el2RamEnd        : UInt64 := 0x82000000
def oledFbBase       : UInt64 := 0xFA000000
def oledFbEnd        : UInt64 := 0xFC000000

def dbDevModemPcie0  : UInt64 := 0
def dbDevWifiPcie1   : UInt64 := 1

/-- Check `[pa, pa + bytes)` overlap against protected EL2 RAM or OLED splash framebuffer. -/
def isProtectedOverlap (pa bytes : UInt64) : Bool :=
  if bytes == 0 || pa + bytes < pa then true
  else
    let paEnd := pa + bytes
    let hitEl2 := pa < el2RamEnd && paEnd > el2RamBase
    let hitFb  := pa < oledFbEnd && paEnd > oledFbBase
    hitEl2 || hitFb

def sliceContains (slices : List (UInt64 × UInt64)) (start cnt : UInt64) : Bool :=
  if cnt == 0 || start + cnt < start then false
  else
    let reqEnd := start + cnt
    slices.any fun (lo, hi) => lo < hi && start >= lo && reqEnd <= hi

def sliceOverlaps (lo hi start cnt : UInt64) : Bool :=
  if lo >= hi || cnt == 0 || start + cnt < start then false
  else
    let reqEnd := start + cnt
    start < hi && reqEnd > lo

structure ServiceState where
  isQemuVirt         : Bool := true
  isStallion         : Bool := true
  sharedBase         : UInt64 := 0
  storeRef?          : Option (IO.Ref VaultStore.Store) := none
  drbgCtrRef?        : Option (IO.Ref UInt64) := none
  ufsArenaBase       : UInt64 := WifiS2mpu.defaultUfsDmaBase
  ufsGptLoaded       : Bool := false
  hwCutoverMask      : UInt8 := 0x1F
  airplaneKillSwitch : Bool := false
  lockdownKillSwitch : Bool := false
  vmidSharedBases    : List (UInt64 × UInt64) := []
  vmidRamRanges      : List (UInt64 × UInt64 × UInt64) := []
  vmidAllowedApps    : List (UInt64 × List String) := []
  wifiVmidMask       : UInt64 := 0xFF
  modemVmidMask      : UInt64 := 0xFF
  mediaVmidMask      : UInt64 := 0xFF
  ufsAllowSlices     : List (UInt64 × UInt64) := [(34, 4096)]
  klogDenySlice      : UInt64 × UInt64 := (0xFFFFFF00, 0xFFFFFFFF)
  qemuMockBlks       : List (UInt64 × ByteArray) := []
  qemuLoopbackSlices : List (UInt64 × UInt64 × UInt64) := []
  pendingIpcMask     : UInt64 := 0
  l2KickHook?        : Option (BaseIO Unit) := none
  l2TxFrames         : UInt64 := 0
  l2RxFrames         : UInt64 := 0
  blkReadCount       : UInt64 := 0
  blkDenyCount       : UInt64 := 0
  doorbellAllowCount : UInt64 := 0
  doorbellDenyCount  : UInt64 := 0
  vaultSignCount     : UInt64 := 0
  vaultUnsealCount   : UInt64 := 0
  vaultDenyCount     : UInt64 := 0
  i2cAllowCount      : UInt64 := 0
  i2cDenyCount       : UInt64 := 0
  ipcNotifyCount     : UInt64 := 0
  deriving Inhabited

initialize svcStateRef : IO.Ref ServiceState ← IO.mkRef {}

private def vmidBitAllowed (mask vmid : UInt64) : Bool :=
  vmid < 64 && ((mask >>> vmid) &&& 1) != 0

private def sharedBaseForVmid (st : ServiceState) (vmid : UInt64) : UInt64 :=
  match st.vmidSharedBases.find? fun (v, _) => v == vmid with
  | some (_, base) => base
  | none => st.sharedBase

private def isVmidDstPaAllowed (st : ServiceState) (vmid dstPa bytes : UInt64) : Bool :=
  if bytes == 0 || (dstPa &&& 0xFFF) != 0 || dstPa + bytes < dstPa then false
  else if isProtectedOverlap dstPa bytes then false
  else
    let dstEnd := dstPa + bytes
    let sh := sharedBaseForVmid st vmid
    -- Below this are rings and mailboxes. A disk read must not be a way to write into them.
    let inShm := sh != 0 && dstPa >= sh + 0x00180000 && dstEnd <= sh + shmWindowSize
    let matchingRanges := st.vmidRamRanges.filter fun (v, _, _) => v == vmid
    if matchingRanges.isEmpty then
      -- Fallback when no explicit multi-VMID table was installed: allow non-protected RAM >= 0x42000000
      dstPa >= 0x42000000 || inShm
    else
      inShm || matchingRanges.any fun (_, lo, hi) => lo < hi && dstPa >= lo && dstEnd <= hi

/-- EL2 keeps its own data (the policy, the Bitcoin wallet) under ids that begin with `__el2_`. -/
private def isEl2AppId (appId : String) : Bool :=
  let own := "__el2_".toUTF8
  let id := appId.toUTF8
  id.size >= own.size && (id.extract 0 own.size).data == own.data

/-- No guest may name an id of EL2's own, not even one without a profile or with `*`. -/
private def isAppIdAllowedForVmid (st : ServiceState) (vmid : UInt64) (appId : String) : Bool :=
  if appId.isEmpty || isEl2AppId appId then false
  else
    match st.vmidAllowedApps.find? fun (v, _) => v == vmid with
    | none => true
    | some (_, apps) => apps.contains "*" || apps.contains appId

private def readCBytes (pa maxLen : UInt64) : BaseIO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity maxLen.toNat
  for i in [:maxLen.toNat] do
    out := out.push (← Hal.rd8 (pa + i.toUInt64))
  return out

private def readAsciiField (pa len maxLen : UInt64) : BaseIO String := do
  if len == 0 || len > maxLen then return ""
  let ba ← readCBytes pa len
  return (String.fromUTF8? ba |>.getD "")

private def writeBytesZeroPad (pa : UInt64) (totalLen : UInt64) (src : @& ByteArray) : BaseIO Unit := do
  let n := if src.size.toUInt64 > totalLen then totalLen.toNat else src.size
  for i in [:n] do
    Hal.wr8 (pa + i.toUInt64) (src.get! i)
  for i in [n:totalLen.toNat] do
    Hal.wr8 (pa + i.toUInt64) 0

private def ensureStoreAndCtr (st : ServiceState) : BaseIO (IO.Ref VaultStore.Store × IO.Ref UInt64) := do
  let ctrRef ← match st.drbgCtrRef? with
    | some r => pure r
    | none =>
      let r ← IO.mkRef 1
      let st' ← svcStateRef.get
      svcStateRef.set { st' with drbgCtrRef? := some r }
      pure r
  let sr ← match st.storeRef? with
    | some r => pure r
    | none =>
      let (be, _) ← VaultStore.mkRamBackend
      let r ← VaultStore.init be
      if st.isQemuVirt then
        let _ ← VaultStore.unlock r 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
      else
        let (_, seed32) ← SecElem.seedBlake3Drbg false (← Hal.cntpct)
        let w0 := (SiloPlatform.read32Le seed32 0).toUInt64
        let w1 := (SiloPlatform.read32Le seed32 4).toUInt64
        let g0 := SiloPlatform.read64Le seed32 8
        let g1 := SiloPlatform.read64Le seed32 16
        let _ ← VaultStore.unlock r w0 w1 g0 g1
      let st' ← svcStateRef.get
      svcStateRef.set { st' with storeRef? := some r }
      pure r
  return (sr, ctrRef)

/-- Computes domain-separated 32-byte derived PMK inside EL2 without exposing raw PSK or master key. -/
private def deriveWifiPmk (storeRef : IO.Ref VaultStore.Store) (slotId : UInt32)
    (ssid bssid : @& ByteArray) : BaseIO (Option ByteArray) := do
  let slotKey := s!"wifi_slot_{slotId}"
  let hdr := "SILO-PMK-V1:".toUTF8
  let mut msg := ByteArray.emptyWithCapacity (hdr.size + ssid.size + bssid.size)
  for i in [:hdr.size] do msg := msg.push (hdr.get! i)
  for i in [:ssid.size] do msg := msg.push (ssid.get! i)
  for i in [:bssid.size] do msg := msg.push (bssid.get! i)
  match ← VaultStore.getKeychain storeRef "silo.wifi" "wifi" slotKey with
  | .ok pskSeed =>
    return some (KeyBackend.hmacSha256 pskSeed msg)
  | .error _ =>
    let st ← svcStateRef.get
    if !st.isQemuVirt then
      return none
    -- QEMU integration mode: derive deterministically from Vault key + slot/SSID binding
    let seed := s!"qemu-pmk-slot-{slotId}".toUTF8
    return some (KeyBackend.hmacSha256 seed msg)

private def handleVaultVsvc (st : ServiceState) (vmid shmPa : UInt64) : BaseIO UInt64 := do
  Hal.dcacheCivac shmPa 1024
  let magic ← Hal.rd32 shmPa
  if magic != vsvcMagic then
    let st' ← svcStateRef.get
    svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
    return 0
  let op        ← Hal.rd32 (shmPa + 4)
  let appIdLen  := (← Hal.rd32 (shmPa + 12)).toUInt64
  let originLen := (← Hal.rd32 (shmPa + 16)).toUInt64
  let keyIdLen  := (← Hal.rd32 (shmPa + 20)).toUInt64
  let inLen     := (← Hal.rd32 (shmPa + 24)).toUInt64

  let appId  ← readAsciiField (shmPa + 32)  appIdLen  64
  let origin ← readAsciiField (shmPa + 96)  originLen 128
  let keyId  ← readAsciiField (shmPa + 224) keyIdLen  64

  if !isAppIdAllowedForVmid st vmid appId || (op != vsvcOpUnseal && keyId.isEmpty) then
    Hal.wr32 (shmPa + 8) 2
    Hal.wr32 (shmPa + 28) 0
    Hal.memzero (shmPa + 352) 512
    Hal.dcacheCivac shmPa 1024
    let st' ← svcStateRef.get
    svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
    return 0

  let (sr, ctrRef) ← ensureStoreAndCtr st
  let trustyAvail ←
    if st.isQemuVirt then pure false
    else do
      let trVer ← Hal.smc4Allowlisted false 0xBC00000B 5 0 0
      pure (trVer != 0 && trVer != 0xFFFFFFFFFFFFFFFF)
  let kbCfg : KeyBackend.BackendConfig := {
    isQemuVirt := st.isQemuVirt
    useTrusty := trustyAvail
    useStrongbox := false
    drbgCtrRef := ctrRef
    storeRef := sr
  }

  if op == vsvcOpSign then
    if inLen != 32 then
      Hal.wr32 (shmPa + 8) 2
      Hal.wr32 (shmPa + 28) 0
      Hal.memzero (shmPa + 352) 512
      Hal.dcacheCivac shmPa 1024
      let st' ← svcStateRef.get
      svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
      return 0
    let dig ← readCBytes (shmPa + 288) 32
    -- Ensure scoped P-256 SIGN key exists in EL2 VaultStore / KeyMint without ever returning its private scalar
    match ← KeyBackend.info kbCfg appId keyId with
    | .error .notFound =>
      let _ ← KeyBackend.create kbCfg appId keyId .unlocked .preferred .sign
    | _ => pure ()
    match ← KeyBackend.sign kbCfg appId keyId (.digest32 dig) with
    | .ok sig64 =>
      writeBytesZeroPad (shmPa + 352) 512 sig64
      Hal.wr32 (shmPa + 28) sig64.size.toUInt32
      Hal.wr32 (shmPa + 8) 1
      Hal.dcacheCivac shmPa 1024
      let st' ← svcStateRef.get
      svcStateRef.set { st' with vaultSignCount := st'.vaultSignCount + 1 }
      return 1
    | .error _ =>
      Hal.wr32 (shmPa + 8) 3
      Hal.wr32 (shmPa + 28) 0
      Hal.memzero (shmPa + 352) 512
      Hal.dcacheCivac shmPa 1024
      let st' ← svcStateRef.get
      svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
      return 0
  else if op == vsvcOpUnseal then
    if origin.isEmpty || inLen == 0 || inLen > 64 then
      Hal.wr32 (shmPa + 8) 2
      Hal.wr32 (shmPa + 28) 0
      Hal.memzero (shmPa + 352) 512
      Hal.dcacheCivac shmPa 1024
      let st' ← svcStateRef.get
      svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
      return 0
    let secretKey ← readAsciiField (shmPa + 288) inLen 64
    let ns := s!"origin:{origin}"
    match ← VaultStore.getKeychain sr appId ns secretKey with
    | .ok secretVal =>
      if secretVal.size > 512 then
        Hal.wr32 (shmPa + 8) 4
        Hal.wr32 (shmPa + 28) 0
        Hal.memzero (shmPa + 352) 512
        Hal.dcacheCivac shmPa 1024
        return 0
      writeBytesZeroPad (shmPa + 352) 512 secretVal
      Hal.wr32 (shmPa + 28) secretVal.size.toUInt32
      Hal.wr32 (shmPa + 8) 1
      Hal.dcacheCivac shmPa 1024
      let st' ← svcStateRef.get
      svcStateRef.set { st' with vaultUnsealCount := st'.vaultUnsealCount + 1 }
      return 1
    | .error _ =>
      -- Fallback to explicit origin namespace if secret name stored directly under origin
      match ← VaultStore.getKeychain sr appId origin secretKey with
      | .ok secretVal =>
        if secretVal.size <= 512 then
          writeBytesZeroPad (shmPa + 352) 512 secretVal
          Hal.wr32 (shmPa + 28) secretVal.size.toUInt32
          Hal.wr32 (shmPa + 8) 1
          Hal.dcacheCivac shmPa 1024
          let st' ← svcStateRef.get
          svcStateRef.set { st' with vaultUnsealCount := st'.vaultUnsealCount + 1 }
          return 1
      | .error _ => pure ()
      Hal.wr32 (shmPa + 8) 2
      Hal.wr32 (shmPa + 28) 0
      Hal.memzero (shmPa + 352) 512
      Hal.dcacheCivac shmPa 1024
      let st' ← svcStateRef.get
      svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
      return 0
  else if op == vsvcOpAttest then
    -- Return public key (65 bytes) of (appId, keyId) — never private key!
    match ← KeyBackend.info kbCfg appId keyId with
    | .error .notFound =>
      let _ ← KeyBackend.create kbCfg appId keyId .unlocked .preferred .sign
    | _ => pure ()
    match ← KeyBackend.info kbCfg appId keyId with
    | .ok ki =>
      writeBytesZeroPad (shmPa + 352) 512 ki.pub65
      Hal.wr32 (shmPa + 28) ki.pub65.size.toUInt32
      Hal.wr32 (shmPa + 8) 1
      Hal.dcacheCivac shmPa 1024
      return 1
    | .error _ =>
      Hal.wr32 (shmPa + 8) 3
      Hal.wr32 (shmPa + 28) 0
      Hal.dcacheCivac shmPa 1024
      return 0
  else
    Hal.wr32 (shmPa + 8) 2
    Hal.wr32 (shmPa + 28) 0
    Hal.dcacheCivac shmPa 1024
    return 0

private def handleVaultVltu (st : ServiceState) (vmid reqPa respPa : UInt64) : BaseIO UInt64 := do
  Hal.dcacheCivac reqPa 64
  let magic  ← Hal.rd32 reqPa
  let op     ← Hal.rd32 (reqPa + 4)
  let slotId ← Hal.rd32 (reqPa + 8)
  let ssidLen := (← Hal.rd32 (reqPa + 12)).toUInt64
  if !vmidBitAllowed st.wifiVmidMask vmid || magic != vltuMagic ||
     (op != vltuOpUnsealPmk && op != vltuOpUnsealKey) ||
     ssidLen == 0 || ssidLen > 32 then
    Hal.memzero respPa 80
    Hal.wr32 respPa vltrMagic
    Hal.wr32 (respPa + 4) 2
    Hal.dcacheCivac respPa 80
    let st' ← svcStateRef.get
    svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
    return 0
  let ssid  ← readCBytes (reqPa + 16) ssidLen
  let bssid ← readCBytes (reqPa + 48) 6
  let (sr, _) ← ensureStoreAndCtr st
  let pmk? ← deriveWifiPmk sr slotId ssid bssid
  -- Always scrub request page right after reading
  Hal.memzero reqPa 64
  Hal.dcacheCivac reqPa 64
  match pmk? with
  | none =>
    Hal.memzero respPa 80
    Hal.wr32 respPa vltrMagic
    Hal.wr32 (respPa + 4) 2
    Hal.dcacheCivac respPa 80
    let st' ← svcStateRef.get
    svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
    return 0
  | some pmk32 =>
    Hal.memzero respPa 80
    Hal.wr32 respPa vltrMagic
    Hal.wr32 (respPa + 4) 0 -- 0 = OK per `silo_vault_unseal_resp`
    Hal.wr32 (respPa + 8) 32
    writeBytesZeroPad (respPa + 16) 64 pmk32
    Hal.dcacheCivac respPa 80
    let st' ← svcStateRef.get
    svcStateRef.set { st' with vaultUnsealCount := st'.vaultUnsealCount + 1 }
    return 1

/-- `0x0202` `HVC_VAULT_SIGN` / `HVC_VAULT_UNSEAL`. -/
def onVaultHvc (vmid a0 a1 _a2 _a3 : UInt64) : BaseIO UInt64 := do
  let st ← svcStateRef.get
  if st.lockdownKillSwitch then
    let st' ← svcStateRef.get
    svcStateRef.set { st' with vaultDenyCount := st'.vaultDenyCount + 1 }
    return 0
  let sh := sharedBaseForVmid st vmid
  if sh == 0 then return 0
  if a0 == vltuReqOff && a1 == vltrRespOff then
    return ← handleVaultVltu st vmid (sh + vltuReqOff) (sh + vltrRespOff)
  if a0 <= 2 && a1 == vsvcShmOff then
    let shmPa := sh + vsvcShmOff
    if (← Hal.rd32 shmPa) == vsvcMagic then
      return ← handleVaultVsvc st vmid shmPa
  if a0 == vsvcShmOff || (a0 < shmWindowSize - 1024 && (a0 &&& 0xFFF) == 0) then
    let shmPa := sh + a0
    let magic ← Hal.rd32 shmPa
    if magic == vsvcMagic then
      return ← handleVaultVsvc st vmid shmPa
    if magic == vltuMagic && a1 >= vltuReqOff && a1 + 128 <= shmWindowSize then
      return ← handleVaultVltu st vmid shmPa (sh + a1)
  return 0

def clearUfsAllowSlices : BaseIO Unit :=
  svcStateRef.modify fun st => { st with ufsAllowSlices := [], ufsGptLoaded := false }

/-- Lazily populates real Pixel hardware UFS RO allow slices (`modem_a`, `vendor_a`) and `klog`
    deny slice from GPT once UFS link is up (`linkState == 3`). Fail-closed if UFS is offline. -/
def loadHwUfsSlicesFromGpt : BaseIO (Bool × UInt64 × UInt64) := do
  let st ← svcStateRef.get
  if st.isQemuVirt then return (true, 34, 2000)
  let arena := Hal.mintHwUfsDmaArena ()
  let linkUp ←
    if (← Ufs.linkState false) == 3 then pure true
    else Ufs.tryReuseAblLink false arena
  if !linkUp then return (false, 34, 2000)
  let mut klogSlice := st.klogDenySlice
  if let some (kLo, kHi) ← Ufs.findGptPartition false arena "klog" then
    if kHi > kLo then klogSlice := (kLo, kHi + 1)
  let mut allow : List (UInt64 × UInt64) := []
  let mut mLba : UInt64 := 2000
  let mut vLba : UInt64 := 34
  if let some (mLo, mHi) ← Ufs.findGptPartition false arena "modem_a" then
    if mHi > mLo && mLo >= 34 then
      allow := allow ++ [(mLo, mHi + 1)]
      mLba := mLo
  if let some (sLo, sHi) ← Ufs.findGptPartition false arena "super" then
    if let some (vaLo, vaHi) ← Ufs.lpFindPartition false arena sLo "vendor_a" then
      if vaHi > vaLo && vaLo >= 34 then
        allow := allow ++ [(vaLo, vaHi + 1)]
        vLba := vaLo
    else if sHi > sLo && sLo >= 34 then
      allow := allow ++ [(sLo, sHi + 1)]
      vLba := sLo
  svcStateRef.modify fun cur => {
    cur with
    klogDenySlice := klogSlice
    ufsAllowSlices := allow
    ufsGptLoaded := !allow.isEmpty
  }
  return (!allow.isEmpty, vLba, mLba)

/-- `0x0203` `HVC_BLK_READ`: read-only UFS VID 0 allowlisted slice (`modem_a` / `vendor_a`), denying `klog`. -/
def onBlkReadHvc (vmid lba cnt dstPa _a3 : UInt64) : BaseIO UInt64 := do
  let st0 ← svcStateRef.get
  if !st0.isQemuVirt && !st0.ufsGptLoaded then
    let _ ← loadHwUfsSlicesFromGpt
  let st ← svcStateRef.get
  if st.lockdownKillSwitch || lba < 34 || cnt == 0 || cnt > 16 then
    svcStateRef.set { st with blkDenyCount := st.blkDenyCount + 1 }
    return 0
  let (kLo, kHi) := st.klogDenySlice
  if sliceOverlaps kLo kHi lba cnt then
    svcStateRef.set { st with blkDenyCount := st.blkDenyCount + 1 }
    return 0
  if !sliceContains st.ufsAllowSlices lba cnt then
    svcStateRef.set { st with blkDenyCount := st.blkDenyCount + 1 }
    return 0
  let bytes := cnt * Ufs.ufsBlockSize
  if !isVmidDstPaAllowed st vmid dstPa bytes then
    svcStateRef.set { st with blkDenyCount := st.blkDenyCount + 1 }
    return 0

  if st.isQemuVirt then
    for i in [:cnt.toNat] do
      let curLba := lba + i.toUInt64
      let pagePa := dstPa + i.toUInt64 * Ufs.ufsBlockSize
      match st.qemuMockBlks.find? fun (bLba, _) => bLba == curLba with
      | some (_, ba) =>
        Hal.memzero pagePa Ufs.ufsBlockSize
        let copyLen := if ba.size.toUInt64 > Ufs.ufsBlockSize then Ufs.ufsBlockSize.toUInt32 else ba.size.toUInt32
        if copyLen > 0 then Hal.writeBytes pagePa ba 0 copyLen
      | none =>
        match st.qemuLoopbackSlices.find? fun (sLba, sCnt, _) => curLba >= sLba && curLba < sLba + sCnt with
        | some (sLba, _, srcBasePa) =>
          let srcPage := srcBasePa + (curLba - sLba) * Ufs.ufsBlockSize
          Hal.dcacheCivac srcPage Ufs.ufsBlockSize
          if pagePa != srcPage then Hal.memmove pagePa srcPage Ufs.ufsBlockSize
        | none =>
          Hal.memzero pagePa Ufs.ufsBlockSize
      Hal.dcacheCivac pagePa Ufs.ufsBlockSize
    let st' ← svcStateRef.get
    svcStateRef.set { st' with blkReadCount := st'.blkReadCount + cnt }
    return cnt
  else
    if (← Ufs.linkState false) != 3 then
      let st' ← svcStateRef.get
      svcStateRef.set { st' with blkDenyCount := st'.blkDenyCount + 1 }
      return 0
    let arena := Hal.mintHwUfsDmaArena ()
    let dataPa := Ufs.arenaDataPa arena
    for i in [:cnt.toNat] do
      let rc ← Ufs.readBlock false arena 0 (lba + i.toUInt64)
      let okBit := (rc >>> 32) == 1
      let stat := (rc >>> 8) &&& 0xFF
      if !okBit || stat != 0 then
        let st' ← svcStateRef.get
        svcStateRef.set { st' with blkDenyCount := st'.blkDenyCount + 1 }
        return 0
      Hal.dcacheCivac dataPa Ufs.ufsBlockSize
      let pagePa := dstPa + i.toUInt64 * Ufs.ufsBlockSize
      Hal.memmove pagePa dataPa Ufs.ufsBlockSize
      Hal.dcacheCivac pagePa Ufs.ufsBlockSize
    let st' ← svcStateRef.get
    svcStateRef.set { st' with blkReadCount := st'.blkReadCount + cnt }
    return cnt

/-- `0x0204` `HVC_DOORBELL`: narrow PCIe0/1 doorbell gated on RC link + S2MPU armed + kill-switches. -/
def onDoorbellHvc (vmid devId a1 a2 _a3 : UInt64) : BaseIO UInt64 := do
  let st ← svcStateRef.get
  if st.airplaneKillSwitch || st.lockdownKillSwitch then
    svcStateRef.set { st with doorbellDenyCount := st.doorbellDenyCount + 1 }
    return 0
  if devId == dbDevModemPcie0 then
    if !vmidBitAllowed st.modemVmidMask vmid then
      svcStateRef.set { st with doorbellDenyCount := st.doorbellDenyCount + 1 }
      return 0
    -- Support both `(devId=0, dbVal, 0)` and `(devId=0, ringIdx=0, dbVal)` calling forms
    let dbVal := if a1 != 0 then a1.toUInt32 else a2.toUInt32
    let rc ← ModemPcie.ringAp2CpDoorbell st.isQemuVirt dbVal
    let st' ← svcStateRef.get
    if rc != 0 then
      if !st.isQemuVirt then
        Hal.fastDbArmModem 1 ModemPcie.pcie0Bar0Default
      svcStateRef.set { st' with doorbellAllowCount := st'.doorbellAllowCount + 1 }
    else
      if !st.isQemuVirt then
        Hal.fastDbArmModem 0 0
      svcStateRef.set { st' with doorbellDenyCount := st'.doorbellDenyCount + 1 }
    return rc
  else if devId == dbDevWifiPcie1 then
    if !vmidBitAllowed st.wifiVmidMask vmid then
      svcStateRef.set { st with doorbellDenyCount := st.doorbellDenyCount + 1 }
      return 0
    let rc ← WifiPcie.ringDoorbellFromService st.isQemuVirt a1.toUInt32 a2.toUInt32
    let st' ← svcStateRef.get
    if rc != 0 then
      svcStateRef.set { st' with doorbellAllowCount := st'.doorbellAllowCount + 1 }
    else
      svcStateRef.set { st' with doorbellDenyCount := st'.doorbellDenyCount + 1 }
    return rc
  else
    svcStateRef.set { st with doorbellDenyCount := st.doorbellDenyCount + 1 }
    return 0

/-- `0x0205` `HVC_I2C_CAM`: allowlisted `hsi2c_2/3/4/5` camera sensor addresses only (rejects PMIC/MCLK fail-closed). -/
def onI2cCamHvc (vmid metaWord reg16 val _a3 : UInt64) : BaseIO UInt64 := do
  let st ← svcStateRef.get
  if st.lockdownKillSwitch || !vmidBitAllowed st.mediaVmidMask vmid then
    svcStateRef.set { st with i2cDenyCount := st.i2cDenyCount + 1 }
    return 0
  let busId      := (metaWord >>> 32) &&& 0xFFFF
  let addr7      := (metaWord >>> 16) &&& 0x7F
  let isRead     := (metaWord >>> 8) &&& 1
  let widthBytes := metaWord &&& 0xFF
  let rc ← CameraHw.sensorI2cOp st.isQemuVirt busId addr7 isRead widthBytes (reg16 &&& 0xFFFF) (val &&& 0xFFFF)
  let st' ← svcStateRef.get
  if rc != 0 then
    svcStateRef.set { st' with i2cAllowCount := st'.i2cAllowCount + 1 }
  else
    svcStateRef.set { st' with i2cDenyCount := st'.i2cDenyCount + 1 }
  return rc

/-- `0x0206` `HVC_IPC_NOTIFY`: records pending cooperative IPC target bit, wakes target VMID
    via `Scheduler.wakeVmid` (batch) or `Scheduler.kickServiceVcpu` (Live SMP), and triggers
    optional SPSC L2 bridge kick hook. -/
def onIpcNotifyHvc (_vmid target _flags _reason _a3 : UInt64) : BaseIO UInt64 := do
  let st ← svcStateRef.get
  let nextMask :=
    if target > 0 && target < Stage2.maxVmids.toUInt64 then
      st.pendingIpcMask ||| ((1 : UInt64) <<< target)
    else st.pendingIpcMask
  svcStateRef.set { st with ipcNotifyCount := st.ipcNotifyCount + 1, pendingIpcMask := nextMask }
  if target == 0 || target >= Stage2.maxVmids.toUInt64 then
    return 0
  let woken ← Scheduler.wakeVmid target
  let mut kicked := false
  if ← Scheduler.isLiveSmpActive then
    -- Support both guest `ipcTarget*` (`1..5` -> VMID `2..6`) and direct VMID (`2..6`) targets
    let kickVmid : UInt64 := if target == 1 then 2 else target
    if kickVmid >= 2 && kickVmid < Stage2.maxVmids.toUInt64 then
      kicked ← Scheduler.kickServiceVcpu kickVmid
  if !st.isQemuVirt && (target == 1 || target == 2 || target == 3) then
    if let some kickFn := st.l2KickHook? then
      kickFn
  return if woken > 0 || kicked then 1 else 0

def setHwCutoverMask (mask : UInt8) : BaseIO Unit := do
  let m := mask &&& 0x1F
  svcStateRef.modify fun st => { st with hwCutoverMask := m }
  Hal.fastSetSvcMask m.toUInt64

def getHwCutoverMask : BaseIO UInt8 :=
  return (← svcStateRef.get).hwCutoverMask

def setVaultBackend (sr : IO.Ref VaultStore.Store) (ctrRef : IO.Ref UInt64) : BaseIO Unit :=
  svcStateRef.modify fun st => { st with storeRef? := some sr, drbgCtrRef? := some ctrRef }

def setL2KickHook (fn? : Option (BaseIO Unit)) : BaseIO Unit :=
  svcStateRef.modify fun st => { st with l2KickHook? := fn? }

def takePendingIpcMask : BaseIO UInt64 := do
  let st ← svcStateRef.get
  let m := st.pendingIpcMask
  if m != 0 then svcStateRef.set { st with pendingIpcMask := 0 }
  return m

def recordL2BridgeStats (txInc rxInc : UInt64) : BaseIO Unit :=
  if txInc == 0 && rxInc == 0 then pure ()
  else svcStateRef.modify fun st => {
    st with l2TxFrames := st.l2TxFrames + txInc, l2RxFrames := st.l2RxFrames + rxInc
  }

def getL2BridgeStats : BaseIO (UInt64 × UInt64) := do
  let st ← svcStateRef.get
  return (st.l2TxFrames, st.l2RxFrames)

def setKillSwitches (airplane lockdown : Bool) : BaseIO Unit := do
  let st ← svcStateRef.get
  svcStateRef.set { st with airplaneKillSwitch := airplane, lockdownKillSwitch := lockdown }
  Hal.fastDbSetKillSwitch (if airplane || lockdown then 1 else 0)

def setVmidMasks (wifiMask modemMask mediaMask : UInt64) : BaseIO Unit := do
  let st ← svcStateRef.get
  svcStateRef.set { st with wifiVmidMask := wifiMask, modemVmidMask := modemMask, mediaVmidMask := mediaMask }
  Hal.fastDbSetVmidMasks wifiMask modemMask

def addUfsAllowSlice (startLba blkCount : UInt64) : BaseIO Unit := do
  if blkCount == 0 || startLba < 34 then return ()
  let st ← svcStateRef.get
  svcStateRef.set { st with ufsAllowSlices := st.ufsAllowSlices ++ [(startLba, startLba + blkCount)] }

def addQemuUfsMirror (startLba blkCount srcBasePa : UInt64) : BaseIO Unit := do
  if blkCount == 0 || startLba < 34 || isProtectedOverlap srcBasePa (blkCount * Ufs.ufsBlockSize) then return ()
  let st ← svcStateRef.get
  svcStateRef.set { st with qemuLoopbackSlices := st.qemuLoopbackSlices ++ [(startLba, blkCount, srcBasePa)] }

def getCounters : BaseIO (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let st ← svcStateRef.get
  return (st.blkReadCount, st.blkDenyCount, st.doorbellAllowCount, st.doorbellDenyCount,
          st.vaultSignCount + st.vaultUnsealCount, st.vaultDenyCount, st.i2cAllowCount, st.i2cDenyCount)

def setKlogDenySlice (startLba blkCount : UInt64) : BaseIO Unit := do
  let st ← svcStateRef.get
  svcStateRef.set { st with klogDenySlice := (startLba, startLba + blkCount) }

def setVmidAccessProfile (vmid sharedBase ramBase ramLimit : UInt64) (allowedApps : List String) : BaseIO Unit := do
  let st ← svcStateRef.get
  let sh' := (vmid, sharedBase) :: st.vmidSharedBases.filter fun (v, _) => v != vmid
  let rm' := (vmid, ramBase, ramLimit) :: st.vmidRamRanges.filter fun (v, _, _) => v != vmid
  let ap' := (vmid, allowedApps) :: st.vmidAllowedApps.filter fun (v, _) => v != vmid
  svcStateRef.set { st with vmidSharedBases := sh', vmidRamRanges := rm', vmidAllowedApps := ap' }

def addVmidRamRange (vmid lo hi : UInt64) : BaseIO Unit := do
  if lo >= hi then return ()
  svcStateRef.modify fun st => { st with vmidRamRanges := (vmid, lo, hi) :: st.vmidRamRanges }

def installCallbacks (isQemuVirt isStallion : Bool) (sharedBase : UInt64)
    (storeRef? : Option (IO.Ref VaultStore.Store) := none)
    (drbgCtrRef? : Option (IO.Ref UInt64) := none) : BaseIO Unit := do
  let cur ← svcStateRef.get
  svcStateRef.set {
    cur with
    isQemuVirt := isQemuVirt
    isStallion := isStallion
    sharedBase := sharedBase
    storeRef? := storeRef?.orElse (fun _ => cur.storeRef?)
    drbgCtrRef? := drbgCtrRef?.orElse (fun _ => cur.drbgCtrRef?)
  }
  Hal.fastSetSvcMask (cur.hwCutoverMask &&& 0x1F).toUInt64
  Hal.fastDbSetKillSwitch (if cur.airplaneKillSwitch || cur.lockdownKillSwitch then 1 else 0)
  Hal.fastDbSetVmidMasks cur.wifiVmidMask cur.modemVmidMask
  if isQemuVirt then Hal.fastDbArmModem 0 0
  Stage2.setServiceCallbacks {
    onVaultSign  := onVaultHvc
    onBlkRead    := onBlkReadHvc
    onDoorbell   := onDoorbellHvc
    onI2cCam     := onI2cCamHvc
    onIpcNotify  := onIpcNotifyHvc
  }

def selfTestServiceHvcs (scratchBase : UInt64) : BaseIO Bool := do
  let saved ← svcStateRef.get
  let savedCbs ← Stage2.getServiceCallbacks
  let stg := scratchBase + 0xA000
  Hal.memzero stg 0x4000
  let testPage := scratchBase + 0xE000
  Hal.memzero testPage 4096

  let (be, _) ← VaultStore.mkRamBackend
  let sr ← VaultStore.init be
  let _ ← VaultStore.unlock sr 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
  let _ ← VaultStore.putKeychain sr "beeper" "origin:api.example.invalid" "token" "tok-ok".toUTF8
  let _ ← VaultStore.putKeychain sr "silo.wifi" "wifi" "wifi_slot_0" "psk-seed-material".toUTF8
  let ctrRef ← IO.mkRef 1

  svcStateRef.set {
    isQemuVirt := true
    isStallion := true
    sharedBase := 0 -- use standalone staging test checks below via synthetic shared region when needed
    storeRef? := some sr
    drbgCtrRef? := some ctrRef
    ufsAllowSlices := [(100, 128), (1000, 1020)]
    klogDenySlice := (500, 900)
    qemuMockBlks := [(100, "MODEM-SLICE-OK".toUTF8)]
    wifiVmidMask := ((1 : UInt64) <<< 3) ||| 1
    modemVmidMask := ((1 : UInt64) <<< 4) ||| 1
    mediaVmidMask := ((1 : UInt64) <<< 5) ||| 1
  }
  setVmidAccessProfile 0 (scratchBase + 0x40000) scratchBase (scratchBase + 0x80000) ["beeper"]
  -- Test using VSVC / VLTU within synthetic shared window `[scratchBase + 0x40000, ...)`
  -- Use direct staging page only inside valid range
  let mockShm := stg
  svcStateRef.modify fun s => { s with sharedBase := mockShm, vmidSharedBases := [(0, mockShm)] }

  -- 1. VSVC sign & origin-scoped unseal + cross-appId deny
  -- Map `sharedBase := mockShm - vsvcShmOff` so `sharedBase + vsvcShmOff == mockShm`!
  let virtShm := stg - vsvcShmOff
  svcStateRef.modify fun s => { s with
    sharedBase := virtShm
    vmidSharedBases := [(0, virtShm), (1, virtShm)]
  }
  Hal.memzero stg 1024
  Hal.wr32 stg vsvcMagic
  Hal.wr32 (stg + 4) vsvcOpSign
  Hal.wr32 (stg + 12) 6  -- "beeper"
  Hal.wr32 (stg + 16) 19 -- "api.example.invalid"
  Hal.wr32 (stg + 20) 4  -- "key0"
  Hal.wr32 (stg + 24) 32
  Hal.writeBytes (stg + 32) "beeper".toUTF8 0 6
  Hal.writeBytes (stg + 96) "api.example.invalid".toUTF8 0 19
  Hal.writeBytes (stg + 224) "key0".toUTF8 0 4
  Hal.writeBytes (stg + 288) (ByteArray.mk (Array.replicate 32 0x42)) 0 32
  let signOk := (← onVaultHvc 0 vsvcShmOff 0 0 0) == 1 &&
                (← Hal.rd32 (stg + 8)) == 1 &&
                (← Hal.rd32 (stg + 28)) == 64

  -- Cross-appId deny check ("evil" on VMID 0)
  Hal.wr32 (stg + 12) 4
  Hal.writeBytes (stg + 32) "evil".toUTF8 0 4
  let crossAppDenied := (← onVaultHvc 0 vsvcShmOff 0 0 0) == 0

  -- An id of EL2's own is refused even to a VMID without a profile (1), which may use any other
  let anyId := (← onVaultHvc 1 vsvcShmOff 0 0 0) == 1
  Hal.wr32 (stg + 12) 11
  Hal.writeBytes (stg + 32) "__el2_btc__".toUTF8 0 11
  let el2IdDenied := anyId && (← onVaultHvc 1 vsvcShmOff 0 0 0) == 0

  -- Unseal origin-scoped check
  Hal.wr32 (stg + 4) vsvcOpUnseal
  Hal.wr32 (stg + 12) 6
  Hal.writeBytes (stg + 32) "beeper".toUTF8 0 6
  Hal.wr32 (stg + 24) 5 -- "token"
  Hal.writeBytes (stg + 288) "token".toUTF8 0 5
  let unsealOk := (← onVaultHvc 0 vsvcShmOff 0 0 0) == 1 &&
                  (← Hal.rd32 (stg + 28)) == 6

  -- 2. UFS RO allowlist vs klog deny vs EL2 RAM protect
  let blkAllowOk := (← onBlkReadHvc 0 100 1 testPage 0) == 1
  let klogDenyOk := (← onBlkReadHvc 0 510 1 testPage 0) == 0
  let el2DenyOk  := (← onBlkReadHvc 0 100 1 0x80001000 0) == 0
  let gptDenyOk  := (← onBlkReadHvc 0 2 1 testPage 0) == 0

  -- 3. Doorbell kill-switch deny vs allow (S2MPU QEMU probe returns ARMED)
  let dbAllowOk ← do
    setKillSwitches false false
    let rModem ← onDoorbellHvc 4 dbDevModemPcie0 1 0 0
    let rWifi  ← onDoorbellHvc 3 dbDevWifiPcie1 0 1 0
    let rWrongVmid ← onDoorbellHvc 2 dbDevWifiPcie1 0 1 0
    setKillSwitches true false
    let rAirplane ← onDoorbellHvc 3 dbDevWifiPcie1 0 1 0
    setKillSwitches false false
    pure (rModem == 1 && rWifi == 1 && rWrongVmid == 0 && rAirplane == 0)

  -- 4. Camera I2C sensor allow vs PMIC deny
  let metaSensor : UInt64 := ((3 : UInt64) <<< 32) ||| ((0x1A : UInt64) <<< 16) ||| ((1 : UInt64) <<< 8) ||| 2
  let metaPmic   : UInt64 := ((3 : UInt64) <<< 32) ||| ((0x75 : UInt64) <<< 16) ||| ((1 : UInt64) <<< 8) ||| 2
  let camAllowOk := (← onI2cCamHvc 5 metaSensor 0x0016 0 0) != 0
  let pmicDenyOk := (← onI2cCamHvc 5 metaPmic 0x0000 0 0) == 0

  -- 5. Stage2.setServiceCallbacks + IPC notify safe out-of-range check
  let ipcRejectZero := (← onIpcNotifyHvc 1 99 0 0 0) == 0

  svcStateRef.set saved
  Stage2.setServiceCallbacks savedCbs

  let allOk := signOk && crossAppDenied && el2IdDenied && unsealOk &&
               blkAllowOk && klogDenyOk && el2DenyOk && gptDenyOk &&
               dbAllowOk && camAllowOk && pmicDenyOk && ipcRejectZero
  Console.puts scratchBase "QEMU ServiceHvcs: "
  if allOk then Console.println scratchBase "PASS (Vault/BlkRO/DB-KillSw/CamI2C/IPC)"
  else do
    Console.puts scratchBase "FAIL sign="; Console.putDec scratchBase (if signOk then 1 else 0)
    Console.puts scratchBase " xapp="; Console.putDec scratchBase (if crossAppDenied then 1 else 0)
    Console.puts scratchBase " el2id="; Console.putDec scratchBase (if el2IdDenied then 1 else 0)
    Console.puts scratchBase " unseal="; Console.putDec scratchBase (if unsealOk then 1 else 0)
    Console.puts scratchBase " blk="; Console.putDec scratchBase (if blkAllowOk then 1 else 0)
    Console.puts scratchBase " klog="; Console.putDec scratchBase (if klogDenyOk then 1 else 0)
    Console.puts scratchBase " el2="; Console.putDec scratchBase (if el2DenyOk then 1 else 0)
    Console.puts scratchBase " gpt="; Console.putDec scratchBase (if gptDenyOk then 1 else 0)
    Console.puts scratchBase " db="; Console.putDec scratchBase (if dbAllowOk then 1 else 0)
    Console.puts scratchBase " cam="; Console.putDec scratchBase (if camAllowOk then 1 else 0)
    Console.puts scratchBase " pmic="; Console.putDec scratchBase (if pmicDenyOk then 1 else 0)
    Console.puts scratchBase " ipc="; Console.putDec scratchBase (if ipcRejectZero then 1 else 0)
    Console.println scratchBase ""
  return allOk

end ServiceHvcs

end SiloEl2
