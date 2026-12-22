import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloEl2.TrustyTipc — Pure Lean 4 Trusty Virtio-over-SMC & FF-A v1.0 TIPC Client

Target: Tensor G4 (`zumapro` / `stallion` & `komodo`), Trusty API v5 (`FF-A v1.0`).
Supports `com.android.trusty.gsa.hwmgr.aoc` (`GSA_AOC_START` / `GSA_AOC_SHUTDOWN`)
over 4 KiB-aligned EL2 shared DMA (`0x84E00000`, `0x10000 B`) via `SiloEl2.Hal`.
-/

namespace SiloEl2

namespace TrustyTipc

abbrev okBit : UInt64 := (1 : UInt64) <<< 63
abbrev faultSentinel : UInt32 := 0xDEADFA17

abbrev smcFastcallBit : UInt64 := 0x80000000
abbrev smcEntityTrustedOs : UInt64 := 50
abbrev smcEntitySecureMonitor : UInt64 := 60

abbrev smcFastcallNr (entity fn : UInt64) : UInt64 :=
  smcFastcallBit ||| ((entity &&& 0x3F) <<< 24) ||| (fn &&& 0xFFFF)

abbrev smcStdcallNr (entity fn : UInt64) : UInt64 :=
  ((entity &&& 0x3F) <<< 24) ||| (fn &&& 0xFFFF)

abbrev smcFcGetVersionStr  : UInt64 := smcFastcallNr smcEntitySecureMonitor 10 -- 0xBC00000A
abbrev smcFcApiVersion     : UInt64 := smcFastcallNr smcEntitySecureMonitor 11 -- 0xBC00000B
abbrev smcScRestartLast    : UInt64 := smcStdcallNr  smcEntitySecureMonitor 0  -- 0x3C000000
abbrev smcScLockedNop      : UInt64 := smcStdcallNr  smcEntitySecureMonitor 1  -- 0x3C000001
abbrev smcScRestartFiq     : UInt64 := smcStdcallNr  smcEntitySecureMonitor 2  -- 0x3C000002
abbrev smcScNop            : UInt64 := smcStdcallNr  smcEntitySecureMonitor 3  -- 0x3C000003

abbrev smcScVirtioGetDescr : UInt64 := smcStdcallNr  smcEntityTrustedOs 20     -- 0x32000014
abbrev smcScVirtioStart    : UInt64 := smcStdcallNr  smcEntityTrustedOs 21     -- 0x32000015
abbrev smcScVirtioStop     : UInt64 := smcStdcallNr  smcEntityTrustedOs 22     -- 0x32000016
abbrev smcScVdevReset      : UInt64 := smcStdcallNr  smcEntityTrustedOs 23     -- 0x32000017
abbrev smcScVdevKickVq     : UInt64 := smcStdcallNr  smcEntityTrustedOs 24     -- 0x32000018
abbrev smcNcVdevKickVq     : UInt64 := smcStdcallNr  smcEntityTrustedOs 25     -- 0x32000019

-- ARM FF-A v1.0 SMCs
abbrev smcFcFfaError      : UInt64 := 0x84000060
abbrev smcFcFfaSuccess    : UInt64 := 0x84000061
abbrev smcFcFfaVersion    : UInt64 := 0x84000063
abbrev smcFcFfaFeatures   : UInt64 := 0x84000064
abbrev smcFczFfaRxtxMap   : UInt64 := 0xC4000066
abbrev smcFcFfaRxtxUnmap  : UInt64 := 0x84000067
abbrev smcFcFfaIdGet      : UInt64 := 0x84000069
abbrev smcFcFfaMemShare   : UInt64 := 0x84000073
abbrev smcFcFfaMemReclaim : UInt64 := 0x84000077

abbrev ffaCurrentVersion  : UInt64 := 0x00010000
abbrev ffaRemoteTrustyId  : UInt64 := 0x8000
abbrev ffaMemAttrWbIs     : UInt64 := 0x2F
abbrev ffaMemPermRw       : UInt64 := 0x02
abbrev ffaMtdSize         : UInt64 := 80
abbrev ffaCompMrdOff      : UInt64 := 48
abbrev ffaPageSize        : UInt64 := 0x1000
abbrev ffaErrDenied       : UInt64 := 0xFFFFFFFA

abbrev trustyApiVerMemObj : UInt64 := 5

abbrev smErrInterrupted       : UInt64 := 0xFFFFFFFD
abbrev smErrBusy              : UInt64 := 0xFFFFFFFB
abbrev smErrNotAllowed        : UInt64 := 0xFFFFFFF7
abbrev smErrFiqInterrupted    : UInt64 := 0xFFFFFFF4
abbrev smErrNopInterrupted    : UInt64 := 0xFFFFFFF2

abbrev errBadShm       : UInt64 := 0x01
abbrev errShmAbove4G   : UInt64 := 0x02
abbrev errShmTooSmall  : UInt64 := 0x03
abbrev errApiVerFail   : UInt64 := 0x04
abbrev errGetDescrFail : UInt64 := 0x05
abbrev errBadRscTable  : UInt64 := 0x06
abbrev errNoTipcVdev   : UInt64 := 0x07
abbrev errBadVringCfg  : UInt64 := 0x08
abbrev errVringNoFit   : UInt64 := 0x09
abbrev errStartFail    : UInt64 := 0x0A
abbrev errKickFail     : UInt64 := 0x0E
abbrev errRxTimeout    : UInt64 := 0x0F
abbrev errBadConnRsp   : UInt64 := 0x10
abbrev errFaultWrite   : UInt64 := 0x11
abbrev errFfaVersion   : UInt64 := 0x12
abbrev errFfaFeatures  : UInt64 := 0x13
abbrev errFfaIdGet     : UInt64 := 0x14
abbrev errFfaRxtxMap   : UInt64 := 0x15
abbrev errFfaMemShare  : UInt64 := 0x16
abbrev errBadReqLen    : UInt64 := 0x17
abbrev errBadReply     : UInt64 := 0x19
abbrev errBadPortName  : UInt64 := 0x1A

-- Remoteproc / Virtio Ring / TIPC constants
abbrev rscVdev          : UInt64 := 3
abbrev virtioIdTipc     : UInt64 := 13
abbrev fwRscVringSize   : UInt64 := 20
abbrev rscTableHdrSize  : UInt64 := 16

abbrev vringDescFWrite  : UInt64 := 2
abbrev tipcCtrlAddr     : UInt64 := 53
abbrev tipcMinLocalAddr : UInt64 := 1024
abbrev tipcMaxSrvNameLen : UInt64 := 256
abbrev tipcMsgHdrSize   : UInt64 := 16
abbrev tipcCtrlMsgHdrSz : UInt64 := 8
abbrev tipcConnRspBodySz : UInt64 := 20
abbrev tipcDiscReqBodySz : UInt64 := 4

abbrev tipcCtrlConnReq  : UInt64 := 3
abbrev tipcCtrlConnRsp  : UInt64 := 4
abbrev tipcCtrlDiscReq  : UInt64 := 5

-- Default 64 KiB EL2 Trusty shared buffer (disjoint from WiFi/Modem/UFS/Sip/Beeper/TLS)
def shmDefaultPa        : UInt64 := 0x84E00000
def shmDefaultSz        : UInt64 := 0x00010000

abbrev shmDramMin       : UInt64 := 0x80000000
abbrev shmDramMax32     : UInt64 := 0x100000000
abbrev shmMinSize       : UInt64 := 0x0000D000
abbrev shmDescrOff      : UInt64 := 0x00000000
abbrev shmDescrSize     : UInt64 := 0x00001000
abbrev shmVring0Off     : UInt64 := 0x00001000
abbrev shmVring1Off     : UInt64 := 0x00003000
abbrev shmVringRegionSz : UInt64 := 0x00002000
abbrev shmRx0Off        : UInt64 := 0x00005000
abbrev shmRx1Off        : UInt64 := 0x00006000
abbrev shmTx0Off        : UInt64 := 0x00007000
abbrev shmTx1Off        : UInt64 := 0x00008000
abbrev shmSlotSize      : UInt64 := 0x00000200
abbrev shmV5MaxVringNum : UInt64 := 64
abbrev shmScratchOff    : UInt64 := 0x00009000
abbrev shmCallerOff     : UInt64 := 0x00009200
abbrev shmCallerEnd     : UInt64 := 0x0000A000
abbrev shmMaxHwmgrLen   : UInt64 := 1024
abbrev shmMaxCallerLen  : UInt64 := 3584
abbrev shmMaxTipcDataLen : UInt64 := 4080
abbrev shmFfaTxOff      : UInt64 := 0x0000A000
abbrev shmFfaRxOff      : UInt64 := 0x0000B000
abbrev shmSmc8Off       : UInt64 := 0x0000C000
abbrev shmFfaDiagOff    : UInt64 := 0x0000C100

def isTrustySmcAllowed (fid : UInt64) : Bool :=
  fid == smcFcGetVersionStr ||
  fid == smcFcApiVersion ||
  fid == smcScRestartLast ||
  fid == smcScLockedNop ||
  fid == smcScRestartFiq ||
  fid == smcScNop ||
  fid == smcScVirtioGetDescr ||
  fid == smcScVirtioStart ||
  fid == smcScVirtioStop ||
  fid == smcScVdevReset ||
  fid == smcScVdevKickVq ||
  fid == smcFcFfaVersion ||
  fid == smcFcFfaFeatures ||
  fid == smcFczFfaRxtxMap ||
  fid == smcFcFfaRxtxUnmap ||
  fid == smcFcFfaIdGet ||
  fid == smcFcFfaMemShare ||
  fid == smcFcFfaMemReclaim

def ffaMtdWord0 (senderId : UInt64) : UInt64 :=
  (ffaMemAttrWbIs <<< 16) ||| (senderId &&& 0xFFFF)

def ffaEmadWord0 (endpointId : UInt64) : UInt64 :=
  (ffaMemPermRw <<< 16) ||| (endpointId &&& 0xFFFF)

def isPowerOfTwo (x : UInt64) : Bool :=
  x != 0 && (x &&& (x - 1)) == 0

def alignUp (x align : UInt64) : UInt64 :=
  let mask := align - 1
  (x + mask) &&& (mask ^^^ 0xFFFFFFFFFFFFFFFF)

def vringAvailOff (num : UInt64) : UInt64 := num <<< 4

def vringUsedOff (num align : UInt64) : UInt64 :=
  alignUp ((num <<< 4) + (num <<< 1) + 6) align

def vringTotalSize (num align : UInt64) : UInt64 :=
  let used := vringUsedOff num align
  used + alignUp ((num <<< 3) + 6) align

def validateVringParams (num align : UInt64) : Bool :=
  isPowerOfTwo num && num >= 1 && num <= 256 &&
  isPowerOfTwo align && align >= 4 && align <= 4096

def validateShmBuf (phys sz : UInt64) : UInt64 :=
  if (phys &&& 0xFFF) != 0 then errBadShm
  else if phys < shmDramMin then errBadShm
  else if sz < shmMinSize then errShmTooSmall
  else if phys + sz < phys || phys + sz > shmDramMax32 then errShmAbove4G
  else 0

def isSmErr (r : UInt64) : Bool :=
  let w := r &&& 0xFFFFFFFF
  w >= 0xFFFFFF80 && w <= 0xFFFFFFFF

def isSmInterrupted (r : UInt64) : Bool :=
  let w := r &&& 0xFFFFFFFF
  w == smErrInterrupted || w == smErrFiqInterrupted || w == smErrNopInterrupted || w == smErrBusy

def tipcMsgHdrWord3 (payLen flags : UInt64) : UInt64 :=
  ((flags &&& 0xFFFF) <<< 16) ||| (payLen &&& 0xFFFF)

def packConnRspMeta (status remote maxMsgCnt maxMsgSize : UInt64) : UInt64 :=
  let parsedBit : UInt64 := (1 : UInt64) <<< 62
  let okConn : UInt64 := if (status &&& 0xFFFFFFFF) == 0 then okBit else 0
  let rem14 := remote &&& 0x3FFF
  let cnt8 := if maxMsgCnt > 255 then 255 else maxMsgCnt
  let _ := maxMsgSize
  okConn ||| parsedBit ||| (rem14 <<< 48) ||| (cnt8 <<< 40) ||| (status &&& 0xFFFFFFFF)

def validateHwmgrSlice (shmPhys shmSize reqOff reqLen rspOff rspCap : UInt64) : UInt64 :=
  let sErr := validateShmBuf shmPhys shmSize
  if sErr != 0 then sErr
  else if reqLen == 0 || reqLen > shmMaxHwmgrLen then errBadReqLen
  else if reqOff < shmCallerOff || reqOff + reqLen < reqOff || reqOff + reqLen > shmCallerEnd then errBadReqLen
  else if rspCap == 0 then 0
  else if rspCap > shmMaxHwmgrLen then errBadReqLen
  else if rspOff < shmCallerOff || rspOff + rspCap < rspOff || rspOff + rspCap > shmCallerEnd then errBadReqLen
  else 0

def validatePortName (portName : String) : Bool :=
  let utf := portName.toUTF8
  utf.size > 0 && utf.size < tipcMaxSrvNameLen.toNat

def validateCallerSlice (shmPhys shmSize reqOff reqLen rspOff rspCap : UInt64) : UInt64 :=
  let sErr := validateShmBuf shmPhys shmSize
  if sErr != 0 then sErr
  else if reqLen == 0 || reqLen > shmMaxCallerLen then errBadReqLen
  else if reqOff < shmCallerOff || reqOff + reqLen < reqOff || reqOff + reqLen > shmCallerEnd then errBadReqLen
  else if rspCap == 0 then 0
  else if rspCap > shmMaxCallerLen then errBadReqLen
  else if rspOff < shmCallerOff || rspOff + rspCap < rspOff || rspOff + rspCap > shmCallerEnd then errBadReqLen
  else 0

def packHwmgrReplyMeta (gotReply remote rspLen low32 : UInt64) : UInt64 :=
  let repBit : UInt64 := if gotReply != 0 then (1 : UInt64) <<< 62 else 0
  okBit ||| repBit ||| ((remote &&& 0x3FFF) <<< 48) ||| ((rspLen &&& 0xFFFF) <<< 32) ||| (low32 &&& 0xFFFFFFFF)

-- `"com.android.trusty.gsa.hwmgr.aoc"` (32 bytes) as 8 LE 32-bit words
private def hwmgrPortWord (idx : UInt64) : UInt64 :=
  if idx == 0 then 0x2E6D6F63      -- "com."
  else if idx == 1 then 0x72646E61 -- "andr"
  else if idx == 2 then 0x2E64696F -- "oid."
  else if idx == 3 then 0x73757274 -- "trus"
  else if idx == 4 then 0x672E7974 -- "ty.g"
  else if idx == 5 then 0x682E6173 -- "sa.h"
  else if idx == 6 then 0x72676D77 -- "wmgr"
  else if idx == 7 then 0x636F612E -- ".aoc"
  else 0

theorem trusty_layout_and_allowlist_verified :
    isTrustySmcAllowed smcFcApiVersion = true ∧
    isTrustySmcAllowed smcScVirtioGetDescr = true ∧
    isTrustySmcAllowed smcScVirtioStart = true ∧
    isTrustySmcAllowed smcScVirtioStop = true ∧
    isTrustySmcAllowed smcScVdevReset = true ∧
    isTrustySmcAllowed smcScVdevKickVq = true ∧
    isTrustySmcAllowed smcFcFfaVersion = true ∧
    isTrustySmcAllowed smcFcFfaMemShare = true ∧
    isTrustySmcAllowed 0x3C000014 = false ∧
    isTrustySmcAllowed 0x84000009 = false ∧
    validateShmBuf 0x84E00000 0x10000 = 0 ∧
    validateShmBuf 0x100000000 0x10000 = errShmAbove4G ∧
    validateHwmgrSlice 0x84E00000 0x10000 0x9200 8 0x9400 12 = 0 ∧
    validateHwmgrSlice 0x84E00000 0x10000 0x9000 8 0x9400 12 = errBadReqLen ∧
    vringTotalSize 16 4096 = 8192 ∧
    vringTotalSize 64 4096 = 8192 := by
  decide

/-! ## Fail-Closed DMA Memory & SMC Helpers -/

private def dmaRead32 (addr : UInt64) : BaseIO UInt32 := Hal.probeRd32 addr

private def dmaWrite32 (addr val : UInt64) : BaseIO Bool := do
  let rc ← Hal.probeWr32 addr val.toUInt32
  return rc.toUInt64 == 0

private def dmaRead64 (addr : UInt64) : BaseIO UInt64 := do
  let lo ← dmaRead32 addr
  let hi ← dmaRead32 (addr + 4)
  return lo.toUInt64 ||| (hi.toUInt64 <<< 32)

private def dmaWrite64 (addr val : UInt64) : BaseIO Bool := do
  let ok0 ← dmaWrite32 addr (val &&& 0xFFFFFFFF)
  let ok1 ← dmaWrite32 (addr + 4) (val >>> 32)
  return ok0 && ok1

private def dmaRead8 (addr : UInt64) : BaseIO UInt64 := do
  let base := addr &&& 0xFFFFFFFFFFFFFFFC
  let sh := (addr &&& 3) <<< 3
  let w ← dmaRead32 base
  return (w.toUInt64 >>> sh) &&& 0xFF

private def dmaWrite8 (addr val : UInt64) : BaseIO Bool := do
  let base := addr &&& 0xFFFFFFFFFFFFFFFC
  let sh := (addr &&& 3) <<< 3
  let cur ← dmaRead32 base
  let mask := ((0xFF : UInt64) <<< sh) ^^^ 0xFFFFFFFF
  let nv := (cur.toUInt64 &&& mask) ||| ((val &&& 0xFF) <<< sh)
  dmaWrite32 base nv

private def dmaRead16 (addr : UInt64) : BaseIO UInt64 := do
  let base := addr &&& 0xFFFFFFFFFFFFFFFC
  let w ← dmaRead32 base
  if (addr &&& 2) == 0 then return w.toUInt64 &&& 0xFFFF
  else return (w.toUInt64 >>> 16) &&& 0xFFFF

private def dmaWrite16 (addr val : UInt64) : BaseIO Bool := do
  let base := addr &&& 0xFFFFFFFFFFFFFFFC
  let cur ← dmaRead32 base
  let cur64 := cur.toUInt64
  let nv : UInt64 :=
    if (addr &&& (2 : UInt64)) == 0 then (cur64 &&& (0xFFFF0000 : UInt64)) ||| (val &&& (0xFFFF : UInt64))
    else (cur64 &&& (0x0000FFFF : UInt64)) ||| ((val &&& (0xFFFF : UInt64)) <<< (16 : UInt64))
  dmaWrite32 base nv

private partial def zeroWordsLoop (addr count : UInt64) : BaseIO Bool := do
  if count == 0 then return true
  let ok ← dmaWrite32 addr 0
  if !ok then return false
  zeroWordsLoop (addr + 4) (count - 1)

private def dmaZeroRange (addr bytes : UInt64) : BaseIO Bool :=
  zeroWordsLoop addr (bytes >>> 2)

private partial def copyBytesLoop (src dst idx len : UInt64) : BaseIO Bool := do
  if idx >= len then return true
  let b ← dmaRead8 (src + idx)
  let ok ← dmaWrite8 (dst + idx) b
  if !ok then return false
  copyBytesLoop src dst (idx + 1) len

private def guardedSmc (fid a1 a2 a3 : UInt64) : BaseIO UInt64 := do
  if !isTrustySmcAllowed fid then return smErrNotAllowed
  Hal.smc4Allowlisted false fid a1 a2 a3

private partial def trustyStdCallLoop (fid a1 a2 a3 rem : UInt64) : BaseIO UInt64 := do
  let r ← guardedSmc fid a1 a2 a3
  if !isSmInterrupted r || rem == 0 then return r
  let contFid := if (r &&& 0xFFFFFFFF) == smErrFiqInterrupted then smcScRestartFiq else smcScRestartLast
  trustyStdCallLoop contFid 0 0 0 (rem - 1)

private def trustyStdCall (fid a1 a2 a3 : UInt64) : BaseIO UInt64 :=
  trustyStdCallLoop fid a1 a2 a3 8

private def guardedSmc8 (shmPhys r0 r1 r2 r3 : UInt64) : BaseIO UInt64 := do
  if !isTrustySmcAllowed r0 then return smcFcFfaError
  let base := shmPhys + shmSmc8Off
  let _ ← dmaWrite64 (base + 0)  r0
  let _ ← dmaWrite64 (base + 8)  r1
  let _ ← dmaWrite64 (base + 16) r2
  let _ ← dmaWrite64 (base + 24) r3
  let _ ← dmaWrite64 (base + 32) 0
  let _ ← dmaWrite64 (base + 40) 0
  let _ ← dmaWrite64 (base + 48) 0
  let _ ← dmaWrite64 (base + 56) 0
  Hal.dcacheCivac base 64
  Hal.smc8Allowlisted false base

private def ffaSetDiag (shmPhys step err : UInt64) : BaseIO Unit := do
  let d := shmPhys + shmFfaDiagOff
  let _ ← dmaWrite32 (d + 0x08) step
  let _ ← dmaWrite32 (d + 0x0C) err

private def ffaUnmap (shmPhys : UInt64) : BaseIO Unit := do
  let _ ← guardedSmc8 shmPhys smcFcFfaRxtxUnmap 0 0 0

private def ffaReclaim (shmPhys handle : UInt64) : BaseIO Unit := do
  if handle != 0 then
    let _ ← guardedSmc8 shmPhys smcFcFfaMemReclaim (handle &&& 0xFFFFFFFF) (handle >>> 32) 0

private def ffaInit (shmPhys : UInt64) : BaseIO UInt64 := do
  let diag := shmPhys + shmFfaDiagOff
  let smc8 := shmPhys + shmSmc8Off
  let _ ← dmaZeroRange diag 0x60
  let r0v ← guardedSmc8 shmPhys smcFcFfaVersion ffaCurrentVersion 0 0
  let _ ← dmaWrite32 (diag + 0x00) (r0v &&& 0xFFFFFFFF)
  if ((r0v >>> 16) &&& 0x7FFF) != 1 then
    ffaSetDiag shmPhys 1 r0v
    return errFfaVersion
  let r0f ← guardedSmc8 shmPhys smcFcFfaFeatures smcFcFfaMemShare 0 0
  if (r0f &&& 0xFFFFFFFF) != smcFcFfaSuccess then
    let e2 ← dmaRead64 (smc8 + 16)
    ffaSetDiag shmPhys 2 e2
    return errFfaFeatures
  let r0i ← guardedSmc8 shmPhys smcFcFfaIdGet 0 0 0
  if (r0i &&& 0xFFFFFFFF) != smcFcFfaSuccess then
    let e3 ← dmaRead64 (smc8 + 16)
    ffaSetDiag shmPhys 3 e3
    return errFfaIdGet
  let id2 ← dmaRead64 (smc8 + 16)
  let localId := id2 &&& 0xFFFF
  let _ ← dmaWrite32 (diag + 0x04) localId
  let txPa := shmPhys + shmFfaTxOff
  let rxPa := shmPhys + shmFfaRxOff
  let r0m ← guardedSmc8 shmPhys smcFczFfaRxtxMap txPa rxPa 1
  if (r0m &&& 0xFFFFFFFF) == smcFcFfaSuccess then return 0
  let e4a ← dmaRead64 (smc8 + 16)
  if (e4a &&& 0xFFFFFFFF) == ffaErrDenied then
    ffaUnmap shmPhys
    let r1m ← guardedSmc8 shmPhys smcFczFfaRxtxMap txPa rxPa 1
    if (r1m &&& 0xFFFFFFFF) == smcFcFfaSuccess then return 0
    let e4b ← dmaRead64 (smc8 + 16)
    ffaSetDiag shmPhys 4 e4b
    return errFfaRxtxMap
  ffaSetDiag shmPhys 4 e4a
  return errFfaRxtxMap

private def ffaShareRegion (shmPhys localId pagePa pageCnt handleDiagOff : UInt64) : BaseIO UInt64 := do
  let tx := shmPhys + shmFfaTxOff
  let smc8 := shmPhys + shmSmc8Off
  let _ ← dmaZeroRange tx ffaMtdSize
  -- struct ffa_mtd (32 B at +0)
  let ok0 ← dmaWrite32 (tx + 0)  (ffaMtdWord0 localId)
  let ok1 ← dmaWrite32 (tx + 28) 1 -- emad_count = 1
  -- struct ffa_emad[0] (16 B at +32)
  let ok2 ← dmaWrite32 (tx + 32) (ffaEmadWord0 ffaRemoteTrustyId)
  let ok3 ← dmaWrite32 (tx + 36) ffaCompMrdOff
  -- struct ffa_comp_mrd (16 B at +48)
  let ok4 ← dmaWrite32 (tx + 48) pageCnt
  let ok5 ← dmaWrite32 (tx + 52) 1
  -- struct ffa_cons_mrd[0] (16 B at +64)
  let ok6 ← dmaWrite64 (tx + 64) pagePa
  let ok7 ← dmaWrite32 (tx + 72) pageCnt
  if !(ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7) then
    ffaSetDiag shmPhys 5 0xDEAD0001
    return errFaultWrite
  Hal.dcacheCivac tx ffaMtdSize
  let r0 ← guardedSmc8 shmPhys smcFcFfaMemShare ffaMtdSize ffaMtdSize 0
  if (r0 &&& 0xFFFFFFFF) != smcFcFfaSuccess then
    let e5 ← dmaRead64 (smc8 + 16)
    ffaSetDiag shmPhys 5 e5
    return errFfaMemShare
  let w2 ← dmaRead64 (smc8 + 16)
  let w3 ← dmaRead64 (smc8 + 24)
  let h : UInt64 := (w2 &&& (0xFFFFFFFF : UInt64)) ||| ((w3 &&& (0xFFFFFFFF : UInt64)) <<< (32 : UInt64))
  let _ ← dmaWrite64 (shmPhys + shmFfaDiagOff + handleDiagOff) h
  return 0

private def ffaReclaimAll (shmPhys : UInt64) : BaseIO Unit := do
  let d := shmPhys + shmFfaDiagOff
  for off in [0x10, 0x18, 0x20, 0x28, 0x30, 0x38, 0x40] do
    let h ← dmaRead64 (d + off.toUInt64)
    ffaReclaim shmPhys h
  ffaUnmap shmPhys

private partial def getDescrV5WithRetryLoop (descrId rem : UInt64) : BaseIO UInt64 := do
  let dsz ← trustyStdCall smcScVirtioGetDescr (descrId &&& 0xFFFFFFFF) (descrId >>> 32) shmDescrSize
  if !isSmErr dsz || rem == 0 then return dsz
  Hal.delayMs 5
  getDescrV5WithRetryLoop descrId (rem - 1)

private def getDescrV5WithRetry (descrId : UInt64) : BaseIO UInt64 :=
  getDescrV5WithRetryLoop descrId 5

private def stopVirtioV5 (descrId dsz : UInt64) : BaseIO UInt64 :=
  trustyStdCall smcScVirtioStop (descrId &&& 0xFFFFFFFF) (descrId >>> 32) dsz

private partial def findTipcVdevLoop (shmPhys descrSz num idx : UInt64) : BaseIO UInt64 := do
  if idx >= num then return errNoTipcVdev
  let offAddr := shmPhys + shmDescrOff + rscTableHdrSize + (idx <<< 2)
  let rscOff32 ← dmaRead32 offAddr
  let rscOff := rscOff32.toUInt64
  if rscOff + 48 > descrSz then
    findTipcVdevLoop shmPhys descrSz num (idx + 1)
  else
    let rscBase := shmPhys + shmDescrOff + rscOff
    let rtype ← dmaRead32 rscBase
    let vid   ← dmaRead32 (rscBase + 4)
    if rtype.toUInt64 == rscVdev && vid.toUInt64 == virtioIdTipc then
      let numVrings ← dmaRead8 (rscBase + 25)
      if numVrings < 2 || rscOff + (28 : UInt64) + (numVrings <<< (4 : UInt64)) + (numVrings <<< (2 : UInt64)) > descrSz then
        return errBadRscTable
      let vr0Num ← dmaRead32 (rscBase + 28 + 8)
      let vr0Align ← dmaRead32 (rscBase + 28 + 4)
      let vr1Num ← dmaRead32 (rscBase + 28 + fwRscVringSize + 8)
      let vr1Align ← dmaRead32 (rscBase + 28 + fwRscVringSize + 4)
      if !validateVringParams vr0Num.toUInt64 vr0Align.toUInt64 ||
         !validateVringParams vr1Num.toUInt64 vr1Align.toUInt64 then
        return errBadVringCfg
      let mut alLog : UInt64 := 0
      let mut a := vr0Align.toUInt64
      while a > 1 do
        a := a >>> 1
        alLog := alLog + 1
      return okBit ||| ((vr0Num.toUInt64 &&& 0xFF) <<< 32) |||
        ((vr1Num.toUInt64 &&& 0xFF) <<< 24) ||| ((alLog &&& 0xFF) <<< 16) ||| (rscOff &&& 0xFFFF)
    else
      findTipcVdevLoop shmPhys descrSz num (idx + 1)

private def parseDescrInternal (shmPhys shmSize descrSz : UInt64) : BaseIO UInt64 := do
  let err := validateShmBuf shmPhys shmSize
  if err != 0 then return err
  if descrSz < rscTableHdrSize + 4 || descrSz > shmDescrSize then return errBadRscTable
  let ver ← dmaRead32 (shmPhys + shmDescrOff)
  let num ← dmaRead32 (shmPhys + shmDescrOff + 4)
  if ver.toUInt64 != 1 || num.toUInt64 == 0 || num.toUInt64 > 16 then return errBadRscTable
  if rscTableHdrSize + (num.toUInt64 <<< 2) > descrSz then return errBadRscTable
  findTipcVdevLoop shmPhys descrSz num.toUInt64 0

private def initRingsV5 (shmPhys vr0Num vr1Num vrAlign rx0Id rx1Id : UInt64) : BaseIO UInt64 := do
  if !validateVringParams vr0Num vrAlign || !validateVringParams vr1Num vrAlign then return errBadVringCfg
  if vr0Num > shmV5MaxVringNum || vr1Num > shmV5MaxVringNum then return errVringNoFit
  let sz0 := vringTotalSize vr0Num vrAlign
  let sz1 := vringTotalSize vr1Num vrAlign
  if sz0 > shmVringRegionSz || sz1 > shmVringRegionSz then return errVringNoFit
  let okZ0 ← dmaZeroRange (shmPhys + shmVring0Off) (shmVringRegionSz <<< 1)
  let okZ1 ← dmaZeroRange (shmPhys + shmRx0Off) (4 * ffaPageSize)
  if !(okZ0 && okZ1) then return errFaultWrite
  let vr0Pa := shmPhys + shmVring0Off
  let okD0 ← dmaWrite64 (vr0Pa + 0) rx0Id
  let okD0b ← dmaWrite32 (vr0Pa + 8) ffaPageSize
  let okD0c ← dmaWrite32 (vr0Pa + 12) vringDescFWrite
  let okD1 ← dmaWrite64 (vr0Pa + 16) rx1Id
  let okD1b ← dmaWrite32 (vr0Pa + 24) ffaPageSize
  let okD1c ← dmaWrite32 (vr0Pa + 28) vringDescFWrite
  let avBase := vr0Pa + vringAvailOff vr0Num
  let okA0 ← dmaWrite16 (avBase + 4) 0
  let okA1 ← dmaWrite16 (avBase + 6) 1
  let okIdx ← dmaWrite16 (avBase + 2) 2
  if !(okD0 && okD0b && okD0c && okD1 && okD1b && okD1c && okA0 && okA1 && okIdx) then
    return errFaultWrite
  let used0 := vringUsedOff vr0Num vrAlign
  return okBit ||| ((used0 &&& 0xFFFF) <<< 16) ||| (vr0Num &&& 0xFFFF)

private def writeVringDaV5 (shmPhys rscOff vr0Id vr1Id : UInt64) : BaseIO Bool := do
  let rscBase := shmPhys + shmDescrOff + rscOff
  let ok0 ← dmaWrite32 (rscBase + 28) (vr0Id &&& 0xFFFFFFFF)
  let ok1 ← dmaWrite32 (rscBase + 28 + fwRscVringSize) (vr1Id &&& 0xFFFFFFFF)
  let ok2 ← dmaWrite8 (rscBase + 24) 7
  return ok0 && ok1 && ok2

private def writeTipcCtrlHdr (slotPa localAddr dstAddr msgType bodyLen : UInt64) : BaseIO Bool := do
  let payLen := tipcCtrlMsgHdrSz + bodyLen
  let ok0 ← dmaWrite32 slotPa localAddr
  let ok1 ← dmaWrite32 (slotPa + 4) dstAddr
  let ok2 ← dmaWrite32 (slotPa + 8) 0
  let ok3 ← dmaWrite32 (slotPa + 12) (tipcMsgHdrWord3 payLen 0)
  let ok4 ← dmaWrite32 (slotPa + 16) msgType
  let ok5 ← dmaWrite32 (slotPa + 20) bodyLen
  return ok0 && ok1 && ok2 && ok3 && ok4 && ok5

private def writeTipcDataHdr (slotPa localAddr remoteAddr payloadLen : UInt64) : BaseIO Bool := do
  let ok0 ← dmaWrite32 slotPa localAddr
  let ok1 ← dmaWrite32 (slotPa + 4) remoteAddr
  let ok2 ← dmaWrite32 (slotPa + 8) 0
  let ok3 ← dmaWrite32 (slotPa + 12) (tipcMsgHdrWord3 payloadLen 0)
  return ok0 && ok1 && ok2 && ok3

private def enqueueTxSlotV5 (shmPhys vr1Num txSlotIdx memId txTotalLen : UInt64) : BaseIO UInt64 := do
  let vr1Pa := shmPhys + shmVring1Off
  let dAddr := vr1Pa + (txSlotIdx <<< 4)
  let ok0 ← dmaWrite64 dAddr memId
  let ok1 ← dmaWrite32 (dAddr + 8) txTotalLen
  let ok2 ← dmaWrite32 (dAddr + 12) 0
  let availBase := vr1Pa + vringAvailOff vr1Num
  let curIdx ← dmaRead16 (availBase + 2)
  let ringPos : UInt64 := curIdx &&& (vr1Num - 1)
  let ok3 ← dmaWrite16 (availBase + 4 + (ringPos <<< (1 : UInt64))) txSlotIdx
  let newIdx := (curIdx + 1) &&& 0xFFFF
  let ok4 ← dmaWrite16 (availBase + 2) newIdx
  if !(ok0 && ok1 && ok2 && ok3 && ok4) then return errFaultWrite
  return okBit ||| ((txTotalLen &&& 0xFFFF) <<< 32) ||| (newIdx <<< 16)

private def repostRxSlotV5 (shmPhys vr0Num vdevNotify rxNotify rxId : UInt64) : BaseIO Unit := do
  let vr0Pa := shmPhys + shmVring0Off
  let avBase := vr0Pa + vringAvailOff vr0Num
  let availIdx ← dmaRead16 (avBase + 2)
  let avPos : UInt64 := availIdx &&& (vr0Num - 1)
  let _ ← dmaWrite16 (avBase + 4 + (avPos <<< (1 : UInt64))) rxId
  let _ ← dmaWrite16 (avBase + 2) ((availIdx + 1) &&& 0xFFFF)
  let _ ← trustyStdCall smcScVdevKickVq vdevNotify rxNotify 0

private def parseConnRspAtAddr (shmPhys slotPa rxLen expectLocal : UInt64) : BaseIO UInt64 := do
  if rxLen < tipcMsgHdrSize + tipcCtrlMsgHdrSz || rxLen > ffaPageSize then return errBadConnRsp
  let src ← dmaRead32 slotPa
  let dst ← dmaRead32 (slotPa + 4)
  let lenFlags ← dmaRead32 (slotPa + 12)
  let payLen := lenFlags.toUInt64 &&& 0xFFFF
  if src.toUInt64 != tipcCtrlAddr || dst.toUInt64 != tipcCtrlAddr then return errBadConnRsp
  if payLen < tipcCtrlMsgHdrSz || tipcMsgHdrSize + payLen > rxLen then return errBadConnRsp
  let mtype ← dmaRead32 (slotPa + 16)
  let bodyLen ← dmaRead32 (slotPa + 20)
  if mtype.toUInt64 != tipcCtrlConnRsp then return errBadConnRsp
  if bodyLen.toUInt64 < tipcConnRspBodySz || payLen < tipcCtrlMsgHdrSz + tipcConnRspBodySz then
    return errBadConnRsp
  let target ← dmaRead32 (slotPa + 24)
  if target.toUInt64 != expectLocal then return errBadConnRsp
  let status ← dmaRead32 (slotPa + 28)
  let remote ← dmaRead32 (slotPa + 32)
  let maxMsgSz ← dmaRead32 (slotPa + 36)
  let maxMsgCnt ← dmaRead32 (slotPa + 40)
  let _ ← dmaWrite32 (shmPhys + shmScratchOff + 0x00) status.toUInt64
  let _ ← dmaWrite32 (shmPhys + shmScratchOff + 0x04) remote.toUInt64
  let _ ← dmaWrite32 (shmPhys + shmScratchOff + 0x08) maxMsgSz.toUInt64
  let _ ← dmaWrite32 (shmPhys + shmScratchOff + 0x0C) maxMsgCnt.toUInt64
  return packConnRspMeta status.toUInt64 remote.toUInt64 maxMsgCnt.toUInt64 maxMsgSz.toUInt64

private partial def pollConnRspWithNextV5
    (shmPhys vr0UsedOff vr0Num vdevNotify rxNotify lastUsed expectLocal rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return errRxTimeout
  let _ ← trustyStdCall smcScNop 0 0 0
  let vr0Pa := shmPhys + shmVring0Off
  let usedIdx ← dmaRead16 (vr0Pa + vr0UsedOff + 2)
  if usedIdx == lastUsed then
    Hal.delayMs 2
    pollConnRspWithNextV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify lastUsed expectLocal (rem - 1)
  else
    let slotPos : UInt64 := lastUsed &&& (vr0Num - 1)
    let elemAddr := vr0Pa + vr0UsedOff + 4 + (slotPos <<< (3 : UInt64))
    let rxId ← dmaRead32 elemAddr
    let rxLen ← dmaRead32 (elemAddr + 4)
    let nextUsed := (lastUsed + 1) &&& 0xFFFF
    let slotPa := if rxId.toUInt64 == 0 then shmPhys + shmRx0Off else shmPhys + shmRx1Off
    let pr ← parseConnRspAtAddr shmPhys slotPa rxLen.toUInt64 expectLocal
    repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
    if ((pr >>> 62) &&& 1) == 1 then
      let _ ← dmaWrite32 (shmPhys + shmScratchOff + 0x2C) nextUsed
      return pr
    pollConnRspWithNextV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify nextUsed expectLocal (rem - 1)

private def readFirstLeWord (addr len : UInt64) : BaseIO UInt64 := do
  let b0 ← if len >= 1 then dmaRead8 addr else pure 0
  let b1 ← if len >= 2 then dmaRead8 (addr + 1) else pure 0
  let b2 ← if len >= 3 then dmaRead8 (addr + 2) else pure 0
  let b3 ← if len >= 4 then dmaRead8 (addr + 3) else pure 0
  return (b0 &&& (0xFF : UInt64)) ||| ((b1 &&& (0xFF : UInt64)) <<< (8 : UInt64)) |||
    ((b2 &&& (0xFF : UInt64)) <<< (16 : UInt64)) ||| ((b3 &&& (0xFF : UInt64)) <<< (24 : UInt64))

private partial def pollDataRspLoopV5
    (shmPhys vr0UsedOff vr0Num vdevNotify rxNotify lastUsed expectLocal expectRemote rspOff rspCap rem : UInt64) :
    BaseIO UInt64 := do
  if rem == 0 then
    return packHwmgrReplyMeta 0 expectRemote 0 errRxTimeout
  let _ ← trustyStdCall smcScNop 0 0 0
  let vr0Pa := shmPhys + shmVring0Off
  let usedIdx ← dmaRead16 (vr0Pa + vr0UsedOff + 2)
  if usedIdx == lastUsed then
    Hal.delayMs 4
    pollDataRspLoopV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify lastUsed expectLocal expectRemote rspOff rspCap (rem - 1)
  else
    let slotPos : UInt64 := lastUsed &&& (vr0Num - 1)
    let elemAddr := vr0Pa + vr0UsedOff + 4 + (slotPos <<< (3 : UInt64))
    let rxId ← dmaRead32 elemAddr
    let rxLen ← dmaRead32 (elemAddr + 4)
    let nextUsed := (lastUsed + 1) &&& 0xFFFF
    let slotPa := if rxId.toUInt64 == 0 then shmPhys + shmRx0Off else shmPhys + shmRx1Off
    if rxLen.toUInt64 >= tipcMsgHdrSize && rxLen.toUInt64 <= ffaPageSize then
      let src ← dmaRead32 slotPa
      let dst ← dmaRead32 (slotPa + 4)
      let lenFlags ← dmaRead32 (slotPa + 12)
      let payLen := lenFlags.toUInt64 &&& 0xFFFF
      if dst.toUInt64 == expectLocal && (src.toUInt64 == expectRemote || src.toUInt64 == 0) &&
         tipcMsgHdrSize + payLen <= rxLen.toUInt64 && payLen <= rspCap then
        let okCopy ← copyBytesLoop (slotPa + tipcMsgHdrSize) (shmPhys + rspOff) 0 payLen
        let low32 ← if okCopy then readFirstLeWord (slotPa + tipcMsgHdrSize) payLen else pure 0
        repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
        if !okCopy then return (errFaultWrite <<< 48)
        return packHwmgrReplyMeta 1 src.toUInt64 payLen low32
      else if src.toUInt64 == tipcCtrlAddr && dst.toUInt64 == tipcCtrlAddr then
        repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
        pollDataRspLoopV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify nextUsed expectLocal expectRemote rspOff rspCap (rem - 1)
      else
        repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
        return (errBadReply <<< 48) ||| (src.toUInt64 &&& 0xFFFFFFFF)
    else
      repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
      pollDataRspLoopV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify nextUsed expectLocal expectRemote rspOff rspCap (rem - 1)

private partial def waitTxSlotConsumed (vr1Pa vr1UsedOff vr1Num lastUsed rem : UInt64) : BaseIO Bool := do
  let usedIdx ← dmaRead16 (vr1Pa + vr1UsedOff + 2)
  if usedIdx != lastUsed then return true
  if rem == 0 then return false
  let _ ← trustyStdCall smcScNop 0 0 0
  Hal.delayMs 1
  waitTxSlotConsumed vr1Pa vr1UsedOff vr1Num lastUsed (rem - 1)

private def writePortName (dst : UInt64) (portName : String) : BaseIO Bool := do
  let utf := portName.toUTF8
  if utf.size == 0 || utf.size >= tipcMaxSrvNameLen.toNat then return false
  for i in [:utf.size] do
    let ok ← dmaWrite8 (dst + i.toUInt64) (utf.get! i).toUInt64
    if !ok then return false
  dmaWrite8 (dst + utf.size.toUInt64) 0

private def writeBytesToDma (dst : UInt64) (ba : @& ByteArray) : BaseIO Bool := do
  for i in [:ba.size] do
    let ok ← dmaWrite8 (dst + i.toUInt64) (ba.get! i).toUInt64
    if !ok then return false
  return true

private def readBytesFromDma (src : UInt64) (len : Nat) : BaseIO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [:len] do
    let b ← dmaRead8 (src + i.toUInt64)
    out := out.push b.toUInt8
  return out

private partial def pollDataRspBytesLoopV5
    (shmPhys vr0UsedOff vr0Num vdevNotify rxNotify lastUsed expectLocal expectRemote rspCap rem : UInt64) :
    BaseIO (UInt64 × UInt64 × ByteArray) := do
  if rem == 0 then
    return ((errRxTimeout <<< 48) ||| (expectRemote &&& 0xFFFF), lastUsed, ByteArray.emptyWithCapacity 0)
  let _ ← trustyStdCall smcScNop 0 0 0
  let vr0Pa := shmPhys + shmVring0Off
  let usedIdx ← dmaRead16 (vr0Pa + vr0UsedOff + 2)
  if usedIdx == lastUsed then
    Hal.delayMs 4
    pollDataRspBytesLoopV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify lastUsed expectLocal expectRemote rspCap (rem - 1)
  else
    let slotPos : UInt64 := lastUsed &&& (vr0Num - 1)
    let elemAddr := vr0Pa + vr0UsedOff + 4 + (slotPos <<< (3 : UInt64))
    let rxId ← dmaRead32 elemAddr
    let rxLen ← dmaRead32 (elemAddr + 4)
    let nextUsed := (lastUsed + 1) &&& 0xFFFF
    let slotPa := if rxId.toUInt64 == 0 then shmPhys + shmRx0Off else shmPhys + shmRx1Off
    if rxLen.toUInt64 >= tipcMsgHdrSize && rxLen.toUInt64 <= ffaPageSize then
      let src ← dmaRead32 slotPa
      let dst ← dmaRead32 (slotPa + 4)
      let lenFlags ← dmaRead32 (slotPa + 12)
      let payLen := lenFlags.toUInt64 &&& 0xFFFF
      if dst.toUInt64 == expectLocal && (src.toUInt64 == expectRemote || src.toUInt64 == 0) &&
         tipcMsgHdrSize + payLen <= rxLen.toUInt64 && payLen <= rspCap then
        let rspBytes ← readBytesFromDma (slotPa + tipcMsgHdrSize) payLen.toNat
        let low32 ← readFirstLeWord (slotPa + tipcMsgHdrSize) payLen
        repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
        return (packHwmgrReplyMeta 1 src.toUInt64 payLen low32, nextUsed, rspBytes)
      else if src.toUInt64 == tipcCtrlAddr && dst.toUInt64 == tipcCtrlAddr then
        repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
        pollDataRspBytesLoopV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify nextUsed expectLocal expectRemote rspCap (rem - 1)
      else
        repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
        return ((errBadReply <<< 48) ||| ((dst.toUInt64 &&& 0xFFFF) <<< 32) ||| ((payLen &&& 0xFFFF) <<< 16) ||| (src.toUInt64 &&& 0xFFFF), nextUsed, ByteArray.emptyWithCapacity 0)
    else
      repostRxSlotV5 shmPhys vr0Num vdevNotify rxNotify rxId.toUInt64
      pollDataRspBytesLoopV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify nextUsed expectLocal expectRemote rspCap (rem - 1)

/-- Queries Trusty SMCCC `SMC_FC_API_VERSION`. Returns `5` on Pixel 10a (`stallion`) / Pixel 9 Pro XL (`komodo`). -/
def trustyGetApiVersion : BaseIO UInt64 :=
  guardedSmc smcFcApiVersion trustyApiVerMemObj 0 0

private structure TipcConnCtx where
  shmPhys    : UInt64
  vr0UsedOff : UInt64
  vr1UsedOff : UInt64
  vr0Num     : UInt64
  vr1Num     : UInt64
  vdevNotify : UInt64
  rxNotify   : UInt64
  txNotify   : UInt64
  tx1Id      : UInt64
  localAddr  : UInt64
  remoteAddr : UInt64
  maxMsgSz   : UInt64
  nextRxUsed : UInt64
  ver        : UInt64

private def withTipcConnection (portName : String) (shmPhys shmSize : UInt64)
    (body : TipcConnCtx → BaseIO (UInt64 × List ByteArray)) : BaseIO (UInt64 × List ByteArray) := do
  if !validatePortName portName then return (errBadPortName <<< 48, [])
  let sErr := validateShmBuf shmPhys shmSize
  if sErr != 0 then return (sErr <<< 48, [])
  let ver ← trustyGetApiVersion
  if isSmErr ver || ver > 16 || ver < trustyApiVerMemObj then
    return ((errApiVerFail <<< 48) ||| (ver &&& 0xFFFFFFFF), [])
  let fi ← ffaInit shmPhys
  if fi != 0 then
    let fErr ← dmaRead32 (shmPhys + shmFfaDiagOff + 0x0C)
    return (((ver &&& 0xF) <<< 56) ||| (fi <<< 48) ||| fErr.toUInt64, [])
  let localId ← dmaRead32 (shmPhys + shmFfaDiagOff + 0x04)
  let s0 ← ffaShareRegion shmPhys localId.toUInt64 (shmPhys + shmDescrOff) 1 0x10
  if s0 != 0 then
    let fErr ← dmaRead32 (shmPhys + shmFfaDiagOff + 0x0C)
    ffaUnmap shmPhys
    return (((ver &&& 0xF) <<< 56) ||| (s0 <<< 48) ||| fErr.toUInt64, [])
  let d := shmPhys + shmFfaDiagOff
  let descrId ← dmaRead64 (d + 0x10)
  let _ ← dmaZeroRange (shmPhys + shmDescrOff) shmDescrSize
  let dsz ← getDescrV5WithRetry descrId
  if isSmErr dsz || dsz == 0 || dsz > shmDescrSize then
    if !isSmErr dsz then
      let _ ← stopVirtioV5 descrId shmDescrSize
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| (errGetDescrFail <<< 48) ||| (dsz &&& 0xFFFFFFFF), [])
  let parsed ← parseDescrInternal shmPhys shmSize dsz
  if (parsed >>> 63) == 0 then
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| ((parsed &&& 0xFF) <<< 48) ||| (dsz &&& 0xFFFF), [])
  let rscOff := parsed &&& 0xFFFF
  let vr0Num := (parsed >>> 32) &&& 0xFF
  let vr1Num := (parsed >>> 24) &&& 0xFF
  let alLog  := (parsed >>> 16) &&& 0xFF
  let vrAlign := (1 : UInt64) <<< alLog
  if vr0Num < 2 || vr1Num < 4 then
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| (errVringNoFit <<< 48), [])
  let rscBase := shmPhys + shmDescrOff + rscOff
  let vdevNotify := (← dmaRead32 (rscBase + 8)).toUInt64
  let rxNotify   := (← dmaRead32 (rscBase + 28 + 12)).toUInt64
  let txNotify   := (← dmaRead32 (rscBase + 28 + fwRscVringSize + 12)).toUInt64
  let s1 ← ffaShareRegion shmPhys localId.toUInt64 (shmPhys + shmVring0Off) 2 0x18
  let s2 ← if s1 == 0 then ffaShareRegion shmPhys localId.toUInt64 (shmPhys + shmVring1Off) 2 0x20 else pure s1
  let s3 ← if s2 == 0 then ffaShareRegion shmPhys localId.toUInt64 (shmPhys + shmRx0Off) 1 0x28 else pure s2
  let s4 ← if s3 == 0 then ffaShareRegion shmPhys localId.toUInt64 (shmPhys + shmRx1Off) 1 0x30 else pure s3
  let s5 ← if s4 == 0 then ffaShareRegion shmPhys localId.toUInt64 (shmPhys + shmTx0Off) 1 0x38 else pure s4
  let s6 ← if s5 == 0 then ffaShareRegion shmPhys localId.toUInt64 (shmPhys + shmTx1Off) 1 0x40 else pure s5
  if s6 != 0 then
    let fErr ← dmaRead32 (shmPhys + shmFfaDiagOff + 0x0C)
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| (s6 <<< 48) ||| fErr.toUInt64, [])
  let vr0Id ← dmaRead64 (d + 0x18)
  let vr1Id ← dmaRead64 (d + 0x20)
  let rx0Id ← dmaRead64 (d + 0x28)
  let rx1Id ← dmaRead64 (d + 0x30)
  let tx0Id ← dmaRead64 (d + 0x38)
  let tx1Id ← dmaRead64 (d + 0x40)
  let ir ← initRingsV5 shmPhys vr0Num vr1Num vrAlign rx0Id rx1Id
  if (ir >>> 63) == 0 then
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| ((ir &&& 0xFF) <<< 48), [])
  let vr0UsedOff := (ir >>> 16) &&& 0xFFFF
  let vr1UsedOff := vringUsedOff vr1Num vrAlign
  let okDa ← writeVringDaV5 shmPhys rscOff vr0Id vr1Id
  if !okDa then
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| (errFaultWrite <<< 48), [])
  let stErr ← trustyStdCall smcScVirtioStart (descrId &&& 0xFFFFFFFF) (descrId >>> 32) dsz
  if isSmErr stErr then
    let _ ← trustyStdCall smcScVdevReset vdevNotify 0 0
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| (errStartFail <<< 48) ||| (stErr &&& 0xFFFFFFFF), [])
  let _ ← trustyStdCall smcScVdevKickVq vdevNotify rxNotify 0
  let _ ← trustyStdCall smcScNop 0 0 0
  let localAddr := tipcMinLocalAddr
  let tx0Pa := shmPhys + shmTx0Off
  let connTotalLen := tipcMsgHdrSize + tipcCtrlMsgHdrSz + tipcMaxSrvNameLen
  let okHdr ← writeTipcCtrlHdr tx0Pa localAddr tipcCtrlAddr tipcCtrlConnReq tipcMaxSrvNameLen
  let okZero ← dmaZeroRange (tx0Pa + 24) tipcMaxSrvNameLen
  let okName ← writePortName (tx0Pa + 24) portName
  if !(okHdr && okZero && okName) then
    let _ ← trustyStdCall smcScVdevReset vdevNotify 0 0
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| (errFaultWrite <<< 48), [])
  let eq0 ← enqueueTxSlotV5 shmPhys vr1Num 0 tx0Id connTotalLen
  if (eq0 >>> 63) == 0 then
    let _ ← trustyStdCall smcScVdevReset vdevNotify 0 0
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| ((eq0 &&& 0xFF) <<< 48), [])
  let k0 ← trustyStdCall smcScVdevKickVq vdevNotify txNotify 0
  if isSmErr k0 then
    let _ ← trustyStdCall smcScVdevReset vdevNotify 0 0
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (((ver &&& 0xF) <<< 56) ||| (errKickFail <<< 48) ||| (k0 &&& 0xFFFFFFFF), [])
  let rsp ← pollConnRspWithNextV5 shmPhys vr0UsedOff vr0Num vdevNotify rxNotify 0 localAddr 32
  if (rsp >>> 63) == 0 then
    let _ ← trustyStdCall smcScVdevReset vdevNotify 0 0
    let _ ← stopVirtioV5 descrId dsz
    ffaReclaimAll shmPhys
    return (rsp, [])
  let remoteAddr := (rsp >>> 48) &&& 0x3FFF
  let maxMsgSz := (← dmaRead32 (shmPhys + shmScratchOff + 0x08)).toUInt64
  let nextRxUsed := (← dmaRead32 (shmPhys + shmScratchOff + 0x2C)).toUInt64
  let ctx : TipcConnCtx := {
    shmPhys := shmPhys, vr0UsedOff := vr0UsedOff, vr1UsedOff := vr1UsedOff,
    vr0Num := vr0Num, vr1Num := vr1Num, vdevNotify := vdevNotify,
    rxNotify := rxNotify, txNotify := txNotify, tx1Id := tx1Id,
    localAddr := localAddr, remoteAddr := remoteAddr, maxMsgSz := maxMsgSz,
    nextRxUsed := nextRxUsed, ver := ver
  }
  let (mutRes, outRsps) ← body ctx
  let tx0Free ← waitTxSlotConsumed (shmPhys + shmVring1Off) vr1UsedOff vr1Num 0 16
  if tx0Free then
    let okDh ← writeTipcCtrlHdr tx0Pa localAddr tipcCtrlAddr tipcCtrlDiscReq tipcDiscReqBodySz
    let okDb ← dmaWrite32 (tx0Pa + 24) remoteAddr
    if okDh && okDb then
      let dEq ← enqueueTxSlotV5 shmPhys vr1Num 2 tx0Id (tipcMsgHdrSize + tipcCtrlMsgHdrSz + tipcDiscReqBodySz)
      if (dEq >>> 63) == 1 then
        let _ ← trustyStdCall smcScVdevKickVq vdevNotify txNotify 0
        let _ ← trustyStdCall smcScNop 0 0 0
  let _ ← trustyStdCall smcScVdevReset vdevNotify 0 0
  let _ ← stopVirtioV5 descrId dsz
  ffaReclaimAll shmPhys
  return (mutRes, outRsps)

private def sendPortSeqLoop (ctx : TipcConnCtx) (rspCap : UInt64)
    (nextRxUsed curTxUsed : UInt64) (acc : List ByteArray) :
    List ByteArray → BaseIO (UInt64 × List ByteArray)
  | [] => pure (packHwmgrReplyMeta 1 ctx.remoteAddr 0 0, acc.reverse)
  | req :: rest => do
    let reqLen := req.size.toUInt64
    if reqLen == 0 || reqLen > shmMaxTipcDataLen || (ctx.maxMsgSz != 0 && reqLen > ctx.maxMsgSz) then
      return (((ctx.ver &&& 0xF) <<< 56) ||| (errBadReqLen <<< 48) ||| (ctx.maxMsgSz &&& 0xFFFFFFFF), acc.reverse)
    let tx1Pa := ctx.shmPhys + shmTx1Off
    let okDh ← writeTipcDataHdr tx1Pa ctx.localAddr ctx.remoteAddr reqLen
    let okPay ← writeBytesToDma (tx1Pa + tipcMsgHdrSize) req
    if !(okDh && okPay) then
      return (((ctx.ver &&& 0xF) <<< 56) ||| (errFaultWrite <<< 48), acc.reverse)
    let eq1 ← enqueueTxSlotV5 ctx.shmPhys ctx.vr1Num 1 ctx.tx1Id (tipcMsgHdrSize + reqLen)
    if (eq1 >>> 63) == 0 then
      return (((ctx.ver &&& 0xF) <<< 56) ||| ((eq1 &&& 0xFF) <<< 48), acc.reverse)
    let k1 ← trustyStdCall smcScVdevKickVq ctx.vdevNotify ctx.txNotify 0
    if isSmErr k1 then
      return (((ctx.ver &&& 0xF) <<< 56) ||| (errKickFail <<< 48) ||| (k1 &&& 0xFFFFFFFF), acc.reverse)
    let _ ← waitTxSlotConsumed (ctx.shmPhys + shmVring1Off) ctx.vr1UsedOff ctx.vr1Num curTxUsed 16
    let nextTxUsed ← dmaRead16 (ctx.shmPhys + shmVring1Off + ctx.vr1UsedOff + 2)
    let (metaR, nextRx2, rspBytes) ←
      pollDataRspBytesLoopV5 ctx.shmPhys ctx.vr0UsedOff ctx.vr0Num ctx.vdevNotify ctx.rxNotify nextRxUsed ctx.localAddr ctx.remoteAddr rspCap 500
    if (metaR >>> 63) == 0 then
      return (metaR, acc.reverse)
    sendPortSeqLoop ctx rspCap nextRx2 nextTxUsed (rspBytes :: acc) rest

/-- Connects to any named Trusty TIPC port `portName` over FF-A v1.0 + Virtio TIPC,
    sends a sequence of `reqs` payloads on the same connection, and collects replies (up to `rspCap`).
    Returns `(0, [])` immediately if `isQemuVirt = true`. -/
def trustyCallPortSeq (isQemuVirt : Bool) (portName : String) (shmPhys shmSize : UInt64)
    (reqs : List ByteArray) (rspCap : UInt64) : BaseIO (UInt64 × List ByteArray) := do
  if isQemuVirt then return (0, [])
  if rspCap > shmMaxTipcDataLen then return (errBadReqLen <<< 48, [])
  withTipcConnection portName shmPhys shmSize fun ctx => do
    let _ ← waitTxSlotConsumed (ctx.shmPhys + shmVring1Off) ctx.vr1UsedOff ctx.vr1Num 0 16
    let curTxUsed ← dmaRead16 (ctx.shmPhys + shmVring1Off + ctx.vr1UsedOff + 2)
    sendPortSeqLoop ctx rspCap ctx.nextRxUsed curTxUsed [] reqs

/-- KeyMint TIPC multi-fragment framing constants (`kmr_wire::keymint::NEXT_MESSAGE_SIGNAL_*`). -/
def keymintChunkSignalMore : UInt8 := 1
def keymintChunkSignalLast : UInt8 := 0
def keymintMaxRspBytes : Nat := 16384

/-- Strips the 1-byte `NEXT_MESSAGE_SIGNAL` prefix from one KeyMint TIPC packet (`kmService::split_rsp`)
    and appends its payload onto `acc`. Returns `(hasMoreFragments, updatedAcc)` or an error code. -/
def appendKeymintChunk (acc chunk : ByteArray) (maxBytes : Nat := keymintMaxRspBytes) :
    Except UInt64 (Bool × ByteArray) :=
  if chunk.size < 2 then
    .error errBadReply
  else
    let sig := chunk.get! 0
    if sig != keymintChunkSignalLast && sig != keymintChunkSignalMore then
      .error errBadReply
    else
      let payloadLen := chunk.size - 1
      if acc.size + payloadLen > maxBytes then
        .error errBadReply
      else
        let nextAcc := Id.run do
          let mut out := acc
          for i in [1:chunk.size] do
            out := out.push (chunk.get! i)
          return out
        .ok (sig == keymintChunkSignalMore, nextAcc)

private partial def recvKeymintMsgLoop (ctx : TipcConnCtx) (nextRxUsed : UInt64)
    (acc : ByteArray) (remChunks : Nat) : BaseIO (UInt64 × UInt64 × ByteArray) := do
  if remChunks == 0 then
    return (errBadReply <<< 48, nextRxUsed, ByteArray.emptyWithCapacity 0)
  let (metaR, nextRx2, chunk) ←
    pollDataRspBytesLoopV5 ctx.shmPhys ctx.vr0UsedOff ctx.vr0Num ctx.vdevNotify ctx.rxNotify nextRxUsed ctx.localAddr ctx.remoteAddr shmMaxTipcDataLen 500
  if (metaR >>> 63) == 0 then
    return (metaR, nextRx2, ByteArray.emptyWithCapacity 0)
  match appendKeymintChunk acc chunk with
  | .error eCode =>
    let low16 := if chunk.size > 0 then (chunk.get! 0).toUInt64 else 0xFF
    return ((eCode <<< 48) ||| ((chunk.size.toUInt64 &&& 0xFFFF) <<< 16) ||| low16, nextRx2, ByteArray.emptyWithCapacity 0)
  | .ok (true, nextAcc) =>
    recvKeymintMsgLoop ctx nextRx2 nextAcc (remChunks - 1)
  | .ok (false, finalAcc) =>
    return (packHwmgrReplyMeta 1 ctx.remoteAddr (finalAcc.size.toUInt64 &&& 0xFFFF) 0, nextRx2, finalAcc)

private def sendKeymintCborSeqLoop (ctx : TipcConnCtx)
    (nextRxUsed curTxUsed : UInt64) (acc : List ByteArray) :
    List ByteArray → BaseIO (UInt64 × List ByteArray)
  | [] => pure (packHwmgrReplyMeta 1 ctx.remoteAddr 0 0, acc.reverse)
  | req :: rest => do
    let reqLen := req.size.toUInt64
    if reqLen == 0 || reqLen > shmMaxTipcDataLen || (ctx.maxMsgSz != 0 && reqLen > ctx.maxMsgSz) then
      return (((ctx.ver &&& 0xF) <<< 56) ||| (errBadReqLen <<< 48) ||| (ctx.maxMsgSz &&& 0xFFFFFFFF), acc.reverse)
    let tx1Pa := ctx.shmPhys + shmTx1Off
    let okDh ← writeTipcDataHdr tx1Pa ctx.localAddr ctx.remoteAddr reqLen
    let okPay ← writeBytesToDma (tx1Pa + tipcMsgHdrSize) req
    if !(okDh && okPay) then
      return (((ctx.ver &&& 0xF) <<< 56) ||| (errFaultWrite <<< 48), acc.reverse)
    let eq1 ← enqueueTxSlotV5 ctx.shmPhys ctx.vr1Num 1 ctx.tx1Id (tipcMsgHdrSize + reqLen)
    if (eq1 >>> 63) == 0 then
      return (((ctx.ver &&& 0xF) <<< 56) ||| ((eq1 &&& 0xFF) <<< 48), acc.reverse)
    let k1 ← trustyStdCall smcScVdevKickVq ctx.vdevNotify ctx.txNotify 0
    if isSmErr k1 then
      return (((ctx.ver &&& 0xF) <<< 56) ||| (errKickFail <<< 48) ||| (k1 &&& 0xFFFFFFFF), acc.reverse)
    let _ ← waitTxSlotConsumed (ctx.shmPhys + shmVring1Off) ctx.vr1UsedOff ctx.vr1Num curTxUsed 16
    let nextTxUsed ← dmaRead16 (ctx.shmPhys + shmVring1Off + ctx.vr1UsedOff + 2)
    let (metaR, nextRx2, rspMsg) ← recvKeymintMsgLoop ctx nextRxUsed (ByteArray.emptyWithCapacity 0) 16
    if (metaR >>> 63) == 0 then
      return (metaR, acc.reverse)
    sendKeymintCborSeqLoop ctx nextRx2 nextTxUsed (rspMsg :: acc) rest

/-- Connects to Trusty KeyMint CBOR port (`com.android.trusty.keymint`) over FF-A v1.0 + Virtio TIPC,
    sends CBOR `PerformOpReq` requests in order, and reassembles `NEXT_MESSAGE_SIGNAL`-framed
    multi-packet replies (up to `keymintMaxRspBytes` = 16 KiB per reply).
    Returns `(0, [])` immediately if `isQemuVirt = true`. -/
def trustyCallKeymintCbor (isQemuVirt : Bool) (portName : String) (shmPhys shmSize : UInt64)
    (reqs : List ByteArray) : BaseIO (UInt64 × List ByteArray) := do
  if isQemuVirt then return (0, [])
  withTipcConnection portName shmPhys shmSize fun ctx => do
    let _ ← waitTxSlotConsumed (ctx.shmPhys + shmVring1Off) ctx.vr1UsedOff ctx.vr1Num 0 16
    let curTxUsed ← dmaRead16 (ctx.shmPhys + shmVring1Off + ctx.vr1UsedOff + 2)
    sendKeymintCborSeqLoop ctx ctx.nextRxUsed curTxUsed [] reqs

/-- Parameterized single-shot Trusty TIPC call over EL2 shared DMA (`shmPhys + reqOff -> rspOff`). -/
def trustyCallPort (portName : String) (shmPhys shmSize reqOff reqLen rspOff rspCap : UInt64) : BaseIO UInt64 := do
  let err := validateCallerSlice shmPhys shmSize reqOff reqLen rspOff rspCap
  if err != 0 then return (err <<< 48)
  let (res, _) ← withTipcConnection portName shmPhys shmSize fun ctx => do
    let r ←
      if ctx.maxMsgSz != 0 && reqLen > ctx.maxMsgSz then
        pure (((ctx.ver &&& 0xF) <<< 56) ||| (errBadReqLen <<< 48) ||| (ctx.maxMsgSz &&& 0xFFFFFFFF))
      else do
        let tx1Pa := ctx.shmPhys + shmTx1Off
        let okDh ← writeTipcDataHdr tx1Pa ctx.localAddr ctx.remoteAddr reqLen
        let okPay ← copyBytesLoop (ctx.shmPhys + reqOff) (tx1Pa + tipcMsgHdrSize) 0 reqLen
        if !(okDh && okPay) then
          pure (((ctx.ver &&& 0xF) <<< 56) ||| (errFaultWrite <<< 48))
        else do
          let eq1 ← enqueueTxSlotV5 ctx.shmPhys ctx.vr1Num 1 ctx.tx1Id (tipcMsgHdrSize + reqLen)
          if (eq1 >>> 63) == 0 then
            pure (((ctx.ver &&& 0xF) <<< 56) ||| ((eq1 &&& 0xFF) <<< 48))
          else do
            let k1 ← trustyStdCall smcScVdevKickVq ctx.vdevNotify ctx.txNotify 0
            if isSmErr k1 then
              pure (((ctx.ver &&& 0xF) <<< 56) ||| (errKickFail <<< 48) ||| (k1 &&& 0xFFFFFFFF))
            else if rspCap == 0 then do
              let _ ← trustyStdCall smcScNop 0 0 0
              pure (packHwmgrReplyMeta 0 ctx.remoteAddr 0 0)
            else
              pollDataRspLoopV5 ctx.shmPhys ctx.vr0UsedOff ctx.vr0Num ctx.vdevNotify ctx.rxNotify ctx.nextRxUsed ctx.localAddr ctx.remoteAddr rspOff rspCap 500
    pure (r, [])
  return res

/-- Connects to `com.android.trusty.gsa.hwmgr.aoc` over FF-A v1.0 + Virtio TIPC, sends
    `shmPhys + reqOff[0..reqLen-1]`, awaits reply into `shmPhys + rspOff[0..rspCap-1]`,
    and performs clean `DISC_REQ -> VDEV_RESET -> VIRTIO_STOP -> FFA_MEM_RECLAIM -> FFA_RXTX_UNMAP`.
    Returns `(1 <<< 63) | (gotReply <<< 62) | (remote <<< 48) | (rspLen <<< 32) | rspLow32`, or err. -/
def trustyCallHwmgr (shmPhys shmSize reqOff reqLen rspOff rspCap : UInt64) : BaseIO UInt64 := do
  let err := validateHwmgrSlice shmPhys shmSize reqOff reqLen rspOff rspCap
  if err != 0 then return (err <<< 48)
  trustyCallPort "com.android.trusty.gsa.hwmgr.aoc" shmPhys shmSize reqOff reqLen rspOff rspCap

def selfTestTrustyTipc (scratchBase : UInt64) : BaseIO Bool := do
  let (qRes, qRsps) ← trustyCallPortSeq true "com.android.trusty.keymaster" shmDefaultPa shmDefaultSz ["test".toUTF8] 256
  let (kmRes, kmRsps) ← trustyCallKeymintCbor true "com.android.trusty.keymint" shmDefaultPa shmDefaultSz ["test".toUTF8]
  -- Test single-frame (`0x00`) and multi-frame (`0x01` + `0x00`) KeyMint chunk assembly
  let singleChunk := ByteArray.mk #[keymintChunkSignalLast, 0x82, 0x00]
  let part1 := ByteArray.mk #[keymintChunkSignalMore, 0x82, 0x00]
  let part2 := ByteArray.mk #[keymintChunkSignalLast, 0x81, 0x82, 0x11]
  let chunkOk :=
    match appendKeymintChunk (ByteArray.emptyWithCapacity 0) singleChunk with
    | .ok (false, out1) =>
      if out1 != ByteArray.mk #[0x82, 0x00] then false
      else match appendKeymintChunk (ByteArray.emptyWithCapacity 0) part1 with
        | .ok (true, acc1) =>
          match appendKeymintChunk acc1 part2 with
          | .ok (false, out2) =>
            out2 == ByteArray.mk #[0x82, 0x00, 0x81, 0x82, 0x11]
          | _ => false
        | _ => false
    | _ => false
  let badChunkOk :=
    match appendKeymintChunk (ByteArray.emptyWithCapacity 0) (ByteArray.mk #[0x00]) with
    | .error _ =>
      match appendKeymintChunk (ByteArray.emptyWithCapacity 0) (ByteArray.mk #[0x02, 0xaa]) with
      | .error _ => true
      | _ => false
    | _ => false
  let ok :=
    validateShmBuf shmDefaultPa shmDefaultSz == 0 &&
    validateHwmgrSlice shmDefaultPa shmDefaultSz 0x9200 8 0x9400 12 == 0 &&
    validateCallerSlice shmDefaultPa shmDefaultSz 0x9200 2048 0x9A00 1024 == 0 &&
    validatePortName "com.android.trusty.gsa.hwmgr.aoc" &&
    validatePortName "com.android.trusty.keymaster" &&
    validatePortName "com.android.trusty.keymint" &&
    !validatePortName "" &&
    qRes == 0 && qRsps.isEmpty &&
    kmRes == 0 && kmRsps.isEmpty &&
    chunkOk && badChunkOk &&
    isTrustySmcAllowed smcFcApiVersion && !isTrustySmcAllowed 0x84000009
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU TrustyTipc : "
    if ok then Console.println scratchBase "PASS (FF-A v1.0 + parameterized TIPC + KM3 chunking)"
    else Console.println scratchBase "FAIL"
  return ok

end TrustyTipc

end SiloEl2
