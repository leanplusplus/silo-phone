import SiloPlatform.Types
import SiloPlatform.CapRing

/-! # Common.ServiceAbi — Phase 2 Stage-2 Service ABI, SPSC Ring Codecs & Layout Proofs

Matches `SiloGuests/Common/ln_service_abi.h` and `el1_fb/ln_cap_abi.h` / `ln_unikernel_abi.h`.
All protocol logic in `NetGuest` and `VoiceGuest` runs over the abstract `MemBus`, `CapRpc`,
`VaultSvc`, and `L2Transport` interfaces defined here, enabling identical execution on:
  1. Freestanding ARM64 EL1 guests (`guest_net_tls.img`, `guest_voice.img`)
  2. Host Lean unit tests (`silo-guests-test`) over in-memory Stage-2 byte buffers!
-/

namespace Common

namespace ServiceAbi

/-! ## 1. Hypervisor HVC Opcodes & Manifest Flags -/

def hvcExit         : UInt64 := 4
def hvcYield        : UInt64 := 7
def hvcNetKick      : UInt64 := 8
def hvcTimeMs       : UInt64 := 9
def hvcConsoleWrite : UInt64 := 10

def hvcCapCall      : UInt64 := 0x0200
def hvcFbFlip       : UInt64 := 0x0201
def hvcVaultSign    : UInt64 := 0x0202
def hvcVaultUnseal  : UInt64 := 0x0202
def hvcBlkRead      : UInt64 := 0x0203
def hvcDoorbell     : UInt64 := 0x0204
def hvcI2cCam       : UInt64 := 0x0205
def hvcIpcNotify    : UInt64 := 0x0206

def manifestFlagWX   : UInt32 := 1
def manifestFlagNeon : UInt32 := 2

def vaultOpSign     : UInt32 := 0
def vaultOpUnseal   : UInt32 := 1
def vaultOpAttest   : UInt32 := 2

/-! ## 2. Stage-2 Shared-Memory Layout Constants -/

def sharedRegionSize   : UInt64 := 0x00200000 -- 2 MiB

-- Existing Stage-2 regions (`ln_unikernel_abi.h` + `ln_cap_abi.h`)
def ukCtrlOff          : UInt64 := 0x00000800
def l2RxRingOff        : UInt64 := 0x00008000
def l2TxRingOff        : UInt64 := 0x00018000
def l2RingSize         : UInt64 := 0x00010000 -- 64 KiB
def l2RingSlots        : UInt32 := 32
def l2SlotBytes        : UInt32 := 2048
def l2MaxFrame         : UInt32 := 1536

def audioUlRingOff     : UInt64 := 0x00060000
def audioDlRingOff     : UInt64 := 0x00062000
def audioCtrlOff       : UInt64 := 0x00064000
def audioRingSize      : UInt64 := 0x00002000 -- 8 KiB
def audioCtrlSize      : UInt64 := 0x00001000 -- 4 KiB
def audioRingMagic     : UInt32 := 0x41554431 -- "AUD1"
def audioCtrlMagic     : UInt32 := 0x4143544C -- "ACTL"
def audioRingSlots     : UInt32 := 16
def audioSlotBytes     : UInt32 := 320        -- 160 * Int16 LE (20 ms @ 8 kHz)
def audioFrameSamples  : UInt32 := 160

def capReqRingOff      : UInt64 := SiloPlatform.CapRing.capReqRingOff
def capRespRingOff     : UInt64 := SiloPlatform.CapRing.capRespRingOff
def capRingSize        : UInt64 := SiloPlatform.CapRing.ringTotalBytes
def capRingMagic       : UInt32 := SiloPlatform.CapRing.ringMagic
def capRingSlots       : UInt32 := SiloPlatform.CapRing.ringSlots
def capSlotBytes       : UInt32 := SiloPlatform.CapRing.slotBytes
def capSlotMax         : UInt32 := SiloPlatform.CapRing.slotMaxPayload

-- Phase 2 SPSC Service Rings & Staging Blocks (4 KiB page-aligned, disjoint)
def proxyReqRingOff    : UInt64 := 0x000D0000
def proxyRespRingOff   : UInt64 := 0x000E0000
def proxyRingSize      : UInt64 := 0x00010000 -- 64 KiB (4 KiB hdr + 8 * 4 KiB = 36 KiB <= 64 KiB)
def proxySlots         : UInt32 := 8
def proxySlotBytes     : UInt32 := 4096
def proxyHdrBytes      : UInt64 := 4096
def proxyMaxPayload    : UInt32 := 4064       -- 4096 - 32
def proxyReqMagic      : UInt32 := 0x4E505251 -- "NPRQ"
def proxyRespMagic     : UInt32 := 0x4E505253 -- "NPRS"

def sockTxRingOff      : UInt64 := 0x000F0000
def sockRxRingOff      : UInt64 := 0x00100000
def sockRingSize       : UInt64 := 0x00010000 -- 64 KiB (4 KiB hdr + 16 * 2048 B = 36 KiB <= 64 KiB)
def sockSlots          : UInt32 := 16
def sockSlotBytes      : UInt32 := 2048
def sockHdrBytes       : UInt64 := 4096
def sockMaxPayload     : UInt32 := 2016       -- 2048 - 32
def sockTxMagic        : UInt32 := 0x4E534B54 -- "NSKT"
def sockRxMagic        : UInt32 := 0x4E534B52 -- "NSKR"

def vaultSvcShmOff     : UInt64 := 0x00110000
def vaultSvcShmSize    : UInt64 := 0x00002000 -- 8 KiB
def vaultSvcMagic      : UInt32 := 0x56535643 -- "VSVC"

def netStatusOff       : UInt64 := 0x00112000
def netStatusMagic     : UInt32 := 0x4E535453 -- "NSTS"

def voiceStatusOff     : UInt64 := 0x00113000
def voiceStatusMagic   : UInt32 := 0x56535453 -- "VSTS"

def vaultReqShmOff     : UInt64 := 0x00114000 -- "VLTU" (WifiDriverGuest PMK unseal req)
def vaultRespShmOff    : UInt64 := 0x00115000 -- "VLTR" (WifiDriverGuest PMK unseal resp)
def vaultReqMagic      : UInt32 := 0x564C5455 -- "VLTU"
def vaultRespMagic     : UInt32 := 0x564C5452 -- "VLTR"

-- Disjoint 4 KiB EL2 -> Service Guest command mailboxes + structured "MRSP" response slots
def ncmdShmOff         : UInt64 := 0x00116000 -- "NCMD" (NetGuest)
def vcmdShmOff         : UInt64 := 0x00117000 -- "VCMD" (VoiceGuest)
def wcmdShmOff         : UInt64 := 0x00118000 -- "WCMD" (WifiDriverGuest)
def mcmdShmOff         : UInt64 := 0x00119000 -- "MCMD" (ModemDriverGuest)
def ccmdShmOff         : UInt64 := 0x0011A000 -- "CCMD" (MediaGuest)
def ncmdMagic          : UInt32 := 0x444D434E -- "NCMD"
def vcmdMagic          : UInt32 := 0x444D4356 -- "VCMD"
def wcmdMagic          : UInt32 := 0x444D4357 -- "WCMD"
def mcmdMagic          : UInt32 := 0x444D434D -- "MCMD"
def ccmdMagic          : UInt32 := 0x444D4343 -- "CCMD"
def mrspMagic          : UInt32 := 0x5053524D -- "MRSP"
def mrspOff            : UInt64 := 0x00000200

-- SPSC header field offsets (64B cache-line separated)
def ringHeadOff        : UInt64 := 0x00
def ringTailOff        : UInt64 := 0x40
def ringMagicOff       : UInt64 := 0x80
def ringSlotsOff       : UInt64 := 0x84
def ringSlotBytesOff   : UInt64 := 0x88
def ringDropsOff       : UInt64 := 0x8C

def audioDataOff       : UInt64 := 0xC0

def sockProtoUdp       : UInt16 := 17
def sockProtoTcp       : UInt16 := 6
def sockProtoTls       : UInt16 := 66

def httpMethodGet      : UInt16 := 1
def httpMethodPost     : UInt16 := 2
def httpMethodPut      : UInt16 := 3
def httpMethodPatch    : UInt16 := 4
def httpMethodDelete   : UInt16 := 5

def proxyFlagTls          : UInt32 := (1 : UInt32) <<< 0
def proxyFlagInjectBearer : UInt32 := (1 : UInt32) <<< 1
def proxyFlagInjectCfAcc  : UInt32 := (1 : UInt32) <<< 2
def proxyFlagMtlsSign     : UInt32 := (1 : UInt32) <<< 3

def ipcTargetNetTls    : UInt64 := 1
def ipcTargetVoice     : UInt64 := 2
def ipcTargetWifi      : UInt64 := 3
def ipcTargetModem     : UInt64 := 4
def ipcTargetMedia     : UInt64 := 5

/-! ## 3. Kernel-Checked Layout & Alignment Theorems -/

theorem phase2_stage2_layout_disjoint_and_aligned :
    l2RxRingOff + l2RingSize == l2TxRingOff &&
    l2TxRingOff + l2RingSize == 0x00028000 &&
    audioUlRingOff + audioRingSize == audioDlRingOff &&
    audioDlRingOff + audioRingSize == audioCtrlOff &&
    audioCtrlOff + audioCtrlSize == 0x00065000 &&
    capRespRingOff + capRingSize < proxyReqRingOff &&
    proxyReqRingOff + proxyRingSize == proxyRespRingOff &&
    proxyRespRingOff + proxyRingSize == sockTxRingOff &&
    sockTxRingOff + sockRingSize == sockRxRingOff &&
    sockRxRingOff + sockRingSize == vaultSvcShmOff &&
    vaultSvcShmOff + vaultSvcShmSize == netStatusOff &&
    netStatusOff + 0x1000 == voiceStatusOff &&
    voiceStatusOff + 0x1000 == vaultReqShmOff &&
    vaultReqShmOff + 0x1000 == vaultRespShmOff &&
    vaultRespShmOff + 0x1000 <= sharedRegionSize &&
    (proxyReqRingOff &&& 0xFFF) == 0 &&
    (proxyRespRingOff &&& 0xFFF) == 0 &&
    (sockTxRingOff &&& 0xFFF) == 0 &&
    (sockRxRingOff &&& 0xFFF) == 0 &&
    (vaultSvcShmOff &&& 0xFFF) == 0 &&
    (vaultReqShmOff &&& 0xFFF) == 0 &&
    (vaultRespShmOff &&& 0xFFF) == 0 &&
    proxyHdrBytes + proxySlots.toUInt64 * proxySlotBytes.toUInt64 <= proxyRingSize &&
    sockHdrBytes + sockSlots.toUInt64 * sockSlotBytes.toUInt64 <= sockRingSize &&
    ringTailOff == 64 && ringMagicOff == 128 := by
  decide

/-! ## 4. Abstract Guest Platform & Memory Interfaces -/

/-- Byte/word memory bus (guest-private arena or Stage-2 shared memory). -/
structure MemBus where
  rd8        : UInt64 → BaseIO UInt8
  wr8        : UInt64 → UInt8 → BaseIO Unit
  rd32       : UInt64 → BaseIO UInt32
  wr32       : UInt64 → UInt32 → BaseIO Unit
  rd64       : UInt64 → BaseIO UInt64
  wr64       : UInt64 → UInt64 → BaseIO Unit
  readBytes  : UInt64 → UInt32 → BaseIO ByteArray
  writeBytes : UInt64 → (@& ByteArray) → UInt32 → UInt32 → BaseIO Unit
  memzero    : UInt64 → UInt64 → BaseIO Unit
  memmove    : UInt64 → UInt64 → UInt64 → BaseIO Unit
  dmb        : BaseIO Unit
  dcacheCivac : UInt64 → UInt64 → BaseIO Unit

/-- Guest environment abstraction (`console`, `clock`, `randomBytes` via `HVC_CAP_CALL`, `vault`, `ipc`). -/
structure GuestSys where
  consoleWrite : String → BaseIO Unit
  nowMs        : BaseIO UInt64
  yieldTick    : BaseIO Unit
  netKick      : BaseIO Unit
  randomBytes  : Nat → BaseIO ByteArray
  vaultUnseal  : String → String → String → BaseIO (Option ByteArray)
  vaultSign    : String → String → String → ByteArray → BaseIO (Option ByteArray)
  ipcNotify    : UInt64 → UInt64 → BaseIO Unit

/-- Parameterized L2 Ethernet transport (Stage-2 SPSC rings `0x08000`/`0x18000` or custom/loopback). -/
structure L2Transport where
  netConfig : BaseIO SiloPlatform.NetConfig
  pollRx    : BaseIO (Option ByteArray)
  sendTx    : (@& ByteArray) → BaseIO Bool

/-! ## 5. Stage-2 SPSC Ring Helpers over `MemBus` -/

@[inline] def ringUsed (head tail : UInt32) : UInt32 := head - tail

def initAudioRing (shm : MemBus) (base : UInt64) : BaseIO Unit := do
  shm.memzero base audioRingSize
  shm.wr32 (base + 0x80) audioRingMagic
  shm.wr32 (base + 0x84) audioRingSlots
  shm.wr32 (base + 0x88) audioSlotBytes
  shm.wr32 (base + 0x8C) 0
  shm.dmb
  shm.dcacheCivac base 192

def audioRingPush (shm : MemBus) (base : UInt64) (pcm320 : @& ByteArray) : BaseIO Bool := do
  if pcm320.size != audioSlotBytes.toNat then return false
  shm.dcacheCivac base 192
  let h ← shm.rd32 (base + ringHeadOff)
  shm.dmb
  let t ← shm.rd32 (base + ringTailOff)
  if ringUsed h t >= audioRingSlots then
    let d ← shm.rd32 (base + 0x8C)
    shm.wr32 (base + 0x8C) (d + 1)
    shm.dcacheCivac (base + 0x80) 64
    return false
  let slotIdx := h % audioRingSlots
  let slotOff := base + audioDataOff + slotIdx.toUInt64 * audioSlotBytes.toUInt64
  shm.writeBytes slotOff pcm320 0 audioSlotBytes
  shm.dcacheCivac slotOff audioSlotBytes.toUInt64
  shm.dmb
  shm.wr32 (base + ringHeadOff) (h + 1)
  shm.dmb
  shm.dcacheCivac base 64
  return true

def audioRingPop (shm : MemBus) (base : UInt64) : BaseIO (Option ByteArray) := do
  shm.dcacheCivac base 192
  let t ← shm.rd32 (base + ringTailOff)
  shm.dmb
  let h ← shm.rd32 (base + ringHeadOff)
  if h == t then return none
  if ringUsed h t > audioRingSlots then return none
  let slotIdx := t % audioRingSlots
  let slotOff := base + audioDataOff + slotIdx.toUInt64 * audioSlotBytes.toUInt64
  shm.dcacheCivac slotOff audioSlotBytes.toUInt64
  let pcm ← shm.readBytes slotOff audioSlotBytes
  shm.dmb
  shm.wr32 (base + ringTailOff) (t + 1)
  shm.dmb
  shm.dcacheCivac (base + ringTailOff) 64
  return some pcm

/-! ### Shared Zero-Copy `"JSN1"` CapBroker Ring Delegation (`SiloPlatform.CapRing`) -/

@[inline] def capRingInitRaw (ringPa : UInt64)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ()) : BaseIO Unit :=
  SiloPlatform.CapRing.initHeader ringPa dcacheSync

@[inline] def capRingPushRaw (ringPa capId : UInt64) (flags : UInt32) (payload : @& ByteArray)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ()) : BaseIO Bool :=
  SiloPlatform.CapRing.pushBytes ringPa capId flags payload true dcacheSync dcacheSync

@[inline] def capRingPopRaw (ringPa : UInt64) (maxLen : UInt32 := capSlotMax)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ()) :
    BaseIO (Option (UInt64 × UInt32 × ByteArray)) :=
  SiloPlatform.CapRing.popBytes ringPa maxLen dcacheSync

@[inline] def capRingCallRaw (sharedBase id : UInt64) (reqBytes : @& ByteArray)
    (maxRespLen : UInt32 := capSlotMax)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ())
    (kickHvc : BaseIO UInt64) : BaseIO (Option ByteArray) :=
  SiloPlatform.CapRing.callRpcBytes sharedBase id reqBytes maxRespLen dcacheSync kickHvc

/-! ### Socket SPSC Ring (`0x000F0000` TX / `0x00100000` RX, `16 x 2048 B`) -/

structure SockMsg where
  connId  : UInt64 := 0
  srcIpBe : UInt32 := 0
  dstIpBe : UInt32 := 0
  srcPort : UInt16 := 0
  dstPort : UInt16 := 0
  proto   : UInt16 := sockProtoUdp
  flags   : UInt32 := 0
  payload : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

def initSockRing (shm : MemBus) (base : UInt64) (magic : UInt32) : BaseIO Unit := do
  shm.memzero base sockRingSize
  shm.wr32 (base + ringMagicOff) magic
  shm.wr32 (base + ringSlotsOff) sockSlots
  shm.wr32 (base + ringSlotBytesOff) sockSlotBytes
  shm.wr32 (base + ringDropsOff) 0
  shm.dmb
  shm.dcacheCivac base 192

def sockRingPush (shm : MemBus) (base : UInt64) (m : SockMsg) : BaseIO Bool := do
  if m.payload.size > sockMaxPayload.toNat then return false
  shm.dcacheCivac base 192
  let h ← shm.rd32 (base + ringHeadOff)
  shm.dmb
  let t ← shm.rd32 (base + ringTailOff)
  if ringUsed h t >= sockSlots then
    let d ← shm.rd32 (base + ringDropsOff)
    shm.wr32 (base + ringDropsOff) (d + 1)
    shm.dcacheCivac (base + 0x80) 64
    return false
  let slotIdx := h % sockSlots
  let slotOff := base + sockHdrBytes + slotIdx.toUInt64 * sockSlotBytes.toUInt64
  shm.wr64 slotOff m.connId
  shm.wr32 (slotOff + 8) m.srcIpBe
  shm.wr32 (slotOff + 12) m.dstIpBe
  shm.wr32 (slotOff + 16) (m.srcPort.toUInt32 ||| (m.dstPort.toUInt32 <<< 16))
  shm.wr32 (slotOff + 20) (m.proto.toUInt32 ||| (m.payload.size.toUInt32 <<< 16))
  shm.wr32 (slotOff + 24) m.flags
  shm.wr32 (slotOff + 28) 0
  if m.payload.size > 0 then
    shm.writeBytes (slotOff + 32) m.payload 0 m.payload.size.toUInt32
  shm.dcacheCivac slotOff (32 + m.payload.size.toUInt64)
  shm.dmb
  shm.wr32 (base + ringHeadOff) (h + 1)
  shm.dmb
  shm.dcacheCivac base 64
  return true

def sockRingPop (shm : MemBus) (base : UInt64) : BaseIO (Option SockMsg) := do
  shm.dcacheCivac base 192
  let t ← shm.rd32 (base + ringTailOff)
  shm.dmb
  let h ← shm.rd32 (base + ringHeadOff)
  if h == t then return none
  if ringUsed h t > sockSlots then return none
  let slotIdx := t % sockSlots
  let slotOff := base + sockHdrBytes + slotIdx.toUInt64 * sockSlotBytes.toUInt64
  shm.dcacheCivac slotOff sockSlotBytes.toUInt64
  let connId ← shm.rd64 slotOff
  let srcIpBe ← shm.rd32 (slotOff + 8)
  let dstIpBe ← shm.rd32 (slotOff + 12)
  let ports ← shm.rd32 (slotOff + 16)
  let protoLen ← shm.rd32 (slotOff + 20)
  let flags ← shm.rd32 (slotOff + 24)
  let srcPort := (ports &&& 0xFFFF).toUInt16
  let dstPort := ((ports >>> 16) &&& 0xFFFF).toUInt16
  let proto := (protoLen &&& 0xFFFF).toUInt16
  let pLen0 := ((protoLen >>> 16) &&& 0xFFFF)
  let pLen := if pLen0 <= sockMaxPayload then pLen0 else sockMaxPayload
  let payload ← if pLen > 0 then shm.readBytes (slotOff + 32) pLen else pure (ByteArray.emptyWithCapacity 0)
  shm.dmb
  shm.wr32 (base + ringTailOff) (t + 1)
  shm.dmb
  shm.dcacheCivac (base + ringTailOff) 64
  return some { connId, srcIpBe, dstIpBe, srcPort, dstPort, proto, flags, payload }

/-! ### HTTP Proxy SPSC Ring (`0x000D0000` REQ / `0x000E0000` RESP, `8 x 4096 B`) -/

structure ProxyRingSlotData where
  reqId          : UInt64 := 0
  flags          : UInt32 := 0
  methodOrStatus : UInt16 := 0
  errCode        : UInt32 := 0
  appId          : String := ""
  url            : String := ""
  hdrsRaw        : String := ""
  body           : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

def initProxyRing (shm : MemBus) (base : UInt64) (magic : UInt32) : BaseIO Unit := do
  shm.memzero base proxyRingSize
  shm.wr32 (base + ringMagicOff) magic
  shm.wr32 (base + ringSlotsOff) proxySlots
  shm.wr32 (base + ringSlotBytesOff) proxySlotBytes
  shm.wr32 (base + ringDropsOff) 0
  shm.dmb
  shm.dcacheCivac base 192

private def appendBytesTo (dst : ByteArray) (src : @& ByteArray) : ByteArray := Id.run do
  let mut out := dst
  for i in [:src.size] do
    out := out.push (src.get! i)
  return out

private def sliceBytesLocal (src : @& ByteArray) (off len : Nat) : ByteArray := Id.run do
  let stop := if off + len <= src.size then off + len else src.size
  if off >= stop then return ByteArray.emptyWithCapacity 0
  let mut out := ByteArray.emptyWithCapacity (stop - off)
  for i in [off:stop] do
    out := out.push (src.get! i)
  return out

def proxyRingPush (shm : MemBus) (base : UInt64) (s : ProxyRingSlotData) : BaseIO Bool := do
  let appB := s.appId.toUTF8
  let urlB := s.url.toUTF8
  let hdrB := s.hdrsRaw.toUTF8
  let tot := appB.size + urlB.size + hdrB.size + s.body.size
  if tot > proxyMaxPayload.toNat then return false
  shm.dcacheCivac base 192
  let h ← shm.rd32 (base + ringHeadOff)
  shm.dmb
  let t ← shm.rd32 (base + ringTailOff)
  if ringUsed h t >= proxySlots then
    let d ← shm.rd32 (base + ringDropsOff)
    shm.wr32 (base + ringDropsOff) (d + 1)
    shm.dcacheCivac (base + 0x80) 64
    return false
  let slotIdx := h % proxySlots
  let slotOff := base + proxyHdrBytes + slotIdx.toUInt64 * proxySlotBytes.toUInt64
  shm.wr64 slotOff s.reqId
  shm.wr32 (slotOff + 8) s.flags
  shm.wr32 (slotOff + 12) (s.methodOrStatus.toUInt32 ||| (appB.size.toUInt32 <<< 16))
  shm.wr32 (slotOff + 16) (urlB.size.toUInt32 ||| (hdrB.size.toUInt32 <<< 16))
  shm.wr32 (slotOff + 20) s.body.size.toUInt32
  shm.wr32 (slotOff + 24) s.errCode
  shm.wr32 (slotOff + 28) 0
  let mut pay := ByteArray.emptyWithCapacity tot
  pay := appendBytesTo pay appB
  pay := appendBytesTo pay urlB
  pay := appendBytesTo pay hdrB
  pay := appendBytesTo pay s.body
  if pay.size > 0 then
    shm.writeBytes (slotOff + 32) pay 0 pay.size.toUInt32
  shm.dcacheCivac slotOff (32 + pay.size.toUInt64)
  shm.dmb
  shm.wr32 (base + ringHeadOff) (h + 1)
  shm.dmb
  shm.dcacheCivac base 64
  return true

def proxyRingPop (shm : MemBus) (base : UInt64) : BaseIO (Option ProxyRingSlotData) := do
  shm.dcacheCivac base 192
  let t ← shm.rd32 (base + ringTailOff)
  shm.dmb
  let h ← shm.rd32 (base + ringHeadOff)
  if h == t then return none
  if ringUsed h t > proxySlots then return none
  let slotIdx := t % proxySlots
  let slotOff := base + proxyHdrBytes + slotIdx.toUInt64 * proxySlotBytes.toUInt64
  shm.dcacheCivac slotOff proxySlotBytes.toUInt64
  let reqId ← shm.rd64 slotOff
  let flags ← shm.rd32 (slotOff + 8)
  let msApp ← shm.rd32 (slotOff + 12)
  let urlHdr ← shm.rd32 (slotOff + 16)
  let bodyLen ← shm.rd32 (slotOff + 20)
  let errCode ← shm.rd32 (slotOff + 24)
  let methodOrStatus := (msApp &&& 0xFFFF).toUInt16
  let appLen := ((msApp >>> 16) &&& 0xFFFF).toNat
  let urlLen := (urlHdr &&& 0xFFFF).toNat
  let hdrLen := ((urlHdr >>> 16) &&& 0xFFFF).toNat
  let bLen := bodyLen.toNat
  let tot := appLen + urlLen + hdrLen + bLen
  let clampedTot := if tot <= proxyMaxPayload.toNat then tot else proxyMaxPayload.toNat
  let pay ← if clampedTot > 0 then shm.readBytes (slotOff + 32) clampedTot.toUInt32
    else pure (ByteArray.emptyWithCapacity 0)
  shm.dmb
  shm.wr32 (base + ringTailOff) (t + 1)
  shm.dmb
  shm.dcacheCivac (base + ringTailOff) 64
  let appB := sliceBytesLocal pay 0 appLen
  let urlB := sliceBytesLocal pay appLen urlLen
  let hdrB := sliceBytesLocal pay (appLen + urlLen) hdrLen
  let bodyB := sliceBytesLocal pay (appLen + urlLen + hdrLen) bLen
  return some {
    reqId := reqId
    flags := flags
    methodOrStatus := methodOrStatus
    errCode := errCode
    appId := String.fromUTF8? appB |>.getD ""
    url := String.fromUTF8? urlB |>.getD ""
    hdrsRaw := String.fromUTF8? hdrB |>.getD ""
    body := bodyB
  }

/-! ## 6. Pure In-Memory `MemBus` for Host Unit Tests & Loopback Simulation -/

def mkInMemoryBus (sizeBytes : Nat) : BaseIO MemBus := do
  let bufRef ← IO.mkRef (ByteArray.mk (Array.replicate sizeBytes 0))
  return {
    rd8 := fun pa => do
      let b ← bufRef.get
      let i := pa.toNat
      if i < b.size then return b.get! i else return 0
    wr8 := fun pa v => do
      let b ← bufRef.get
      let i := pa.toNat
      if i < b.size then
        bufRef.set (b.set! i v)
    rd32 := fun pa => do
      let b ← bufRef.get
      let i := pa.toNat
      if i + 4 <= b.size then return SiloPlatform.read32Le b i else return 0
    wr32 := fun pa v => do
      let b ← bufRef.get
      let i := pa.toNat
      if i + 4 <= b.size then
        let b1 := b.set! i v.toUInt8
        let b2 := b1.set! (i + 1) (v >>> 8).toUInt8
        let b3 := b2.set! (i + 2) (v >>> 16).toUInt8
        let b4 := b3.set! (i + 3) (v >>> 24).toUInt8
        bufRef.set b4
    rd64 := fun pa => do
      let b ← bufRef.get
      let i := pa.toNat
      if i + 8 <= b.size then return SiloPlatform.read64Le b i else return 0
    wr64 := fun pa v => do
      let b ← bufRef.get
      let i := pa.toNat
      if i + 8 <= b.size then
        let mut cur := b
        for k in [:8] do
          cur := cur.set! (i + k) ((v >>> (k.toUInt64 * 8)) &&& 0xFF).toUInt8
        bufRef.set cur
    readBytes := fun pa len => do
      let b ← bufRef.get
      return sliceBytesLocal b pa.toNat len.toNat
    writeBytes := fun pa src off len => do
      let b ← bufRef.get
      let dst0 := pa.toNat
      let src0 := off.toNat
      let n := len.toNat
      let mut cur := b
      for k in [:n] do
        if dst0 + k < cur.size && src0 + k < src.size then
          cur := cur.set! (dst0 + k) (src.get! (src0 + k))
      bufRef.set cur
    memzero := fun pa len => do
      let b ← bufRef.get
      let start := pa.toNat
      let n := len.toNat
      let mut cur := b
      for k in [:n] do
        if start + k < cur.size then
          cur := cur.set! (start + k) 0
      bufRef.set cur
    memmove := fun dst src len => do
      let b ← bufRef.get
      let n := len.toNat
      let tmp := sliceBytesLocal b src.toNat n
      let d0 := dst.toNat
      let mut cur := b
      for k in [:tmp.size] do
        if d0 + k < cur.size then
          cur := cur.set! (d0 + k) (tmp.get! k)
      bufRef.set cur
    dmb := pure ()
    dcacheCivac := fun _ _ => pure ()
  }

/-! ### Freestanding String/List Helpers (Zero `Init` External Symbol Dependencies) -/

/-- Freestanding UTF-8 byte substring split avoiding `Init.Data.String.splitOn`. -/
def strSplitOn (s sep : String) : List String := Id.run do
  let b := s.toUTF8
  let p := sep.toUTF8
  if p.size == 0 then return [s]
  let mut parts : List String := []
  let mut start : Nat := 0
  let mut i : Nat := 0
  while i + p.size <= b.size do
    let mut eq := true
    for j in [:p.size] do
      if b.get! (i + j) != p.get! j then
        eq := false
        break
    if eq then
      parts := parts ++ [String.fromUTF8? (sliceBytesLocal b start (i - start)) |>.getD ""]
      i := i + p.size
      start := i
    else
      i := i + 1
  parts := parts ++ [String.fromUTF8? (sliceBytesLocal b start (b.size - start)) |>.getD ""]
  return parts

/-- Freestanding substring check avoiding `String.Slice.contains`. -/
def strContainsSub (hay needle : String) : Bool := Id.run do
  let b := hay.toUTF8
  let p := needle.toUTF8
  if p.size == 0 then return true
  if p.size > b.size then return false
  let mut i : Nat := 0
  while i + p.size <= b.size do
    let mut eq := true
    for j in [:p.size] do
      if b.get! (i + j) != p.get! j then
        eq := false
        break
    if eq then return true
    i := i + 1
  return false

/-- Freestanding decimal parser avoiding `String.Slice.toNat?`. -/
def strToNatOpt (s : String) : Option Nat := Id.run do
  let b := s.toUTF8
  if b.size == 0 then return none
  let mut acc : Nat := 0
  for i in [:b.size] do
    let c := b.get! i
    if c < 0x30 || c > 0x39 then return none
    acc := acc * 10 + (c - 0x30).toNat
  return some acc

/-- Writes a structured `"MRSP"` command response at `mboxOff + 0x200` in Stage-2 shared memory. -/
def writeMailboxResp (shm : MemBus) (mboxOff : UInt64)
    (seq status cmd val0 val1 flags : UInt32) (msg : String) : BaseIO Unit := do
  let rp := mboxOff + mrspOff
  let mb := msg.toUTF8
  let mlen := if mb.size > 512 then (512 : UInt32) else mb.size.toUInt32
  shm.memzero rp 576
  shm.wr32 (rp + 0) mrspMagic
  shm.wr32 (rp + 4) seq
  shm.wr32 (rp + 8) status
  shm.wr32 (rp + 12) cmd
  shm.wr32 (rp + 16) val0
  shm.wr32 (rp + 20) val1
  shm.wr32 (rp + 24) mlen
  shm.wr32 (rp + 28) flags
  if mlen > 0 then shm.writeBytes (rp + 32) mb 0 mlen
  shm.dmb
  shm.dcacheCivac rp 576

def listHeadOpt {α : Type} : List α → Option α
  | x :: _ => some x
  | []     => none

def listDropN {α : Type} : Nat → List α → List α
  | 0, xs        => xs
  | _ + 1, []    => []
  | n + 1, _::xs => listDropN n xs

end ServiceAbi

end Common
