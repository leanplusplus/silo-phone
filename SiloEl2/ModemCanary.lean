import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.ModemPcie

/-! # SiloModemCanary — Pure Lean 4 Exynos 5400 Hardware/OTA Tripwire, Kill-Switch & Zero-PII Forensic Ring

Defends Pixel 9 Pro XL (`komodo`) EL2 against rogue baseband DMA, SHMEM corruption,
unauthorized IPC channels, silent/Type-0 SMS probes, SIM-OTA binary data download,
unsolicited SIM Toolkit (STK) proactive commands, and unexpected OEM maintenance probes.

Design invariants:
  - **Single-copy safety (no DMA TOCTOU):** Every SIT/SMS classifier accepts an already-copied
    EL2 `@& ByteArray` snapshot with total bounds checks (never dereferences `0xEA400000` twice).
  - **Fail-closed hardware tripwires:** `S2MPU_DMA_FAULT` (`kind=1`) and `SHMEM_CLOBBER` (`kind=2`)
    ALWAYS return `actionHardKill (2)` regardless of `strictKill` user preference.
  - **Zero PII / Zero secrets:** Forensic ring records only `(bootSeq, monoSec, kind, action,
    chOrVid, msgIdOrInfo, addrOrMeta)` (24 B × max 8 = 192 B). Never stores MSISDN, IMSI,
    SMS sender/body, or subscriber identifiers.
  - **Acyclic module graph:** Imports ONLY `SiloEl2.Hal`, `SiloEl2.Console`, `SiloEl2.ModemPcie`
    (never imports `NvConfig` or `Modem`).
-/

namespace SiloEl2

namespace ModemCanary

/-! ## 1. Tripwire Kinds, Actions & Zero-PII Forensic Event Layout (24 B LE) -/

def kindNone            : UInt8 := 0
def kindS2mpuDmaFault   : UInt8 := 1
def kindShmemClobber    : UInt8 := 2
def kindRogueIpcCh      : UInt8 := 3
def kindSilentSmsType0  : UInt8 := 4
def kindSimOtaDataDl    : UInt8 := 5
def kindSimStkProactive : UInt8 := 6
def kindOemMaintProbe   : UInt8 := 7

def actionAllow         : UInt8 := 0
def actionDropAndAlert  : UInt8 := 1
def actionHardKill      : UInt8 := 2

def maxRingEvents       : Nat   := 8
def eventBytes          : Nat   := 24
def maxRingBytes        : Nat   := maxRingEvents * eventBytes -- 192 B

def kindTag (kind : UInt8) : String :=
  if kind == kindS2mpuDmaFault then "S2MPU"
  else if kind == kindShmemClobber then "SHMEM"
  else if kind == kindRogueIpcCh then "IPC_CH"
  else if kind == kindSilentSmsType0 then "SMS0"
  else if kind == kindSimOtaDataDl then "SIMOTA"
  else if kind == kindSimStkProactive then "STK"
  else if kind == kindOemMaintProbe then "OEM"
  else ""

def kindName (kind : UInt8) : String :=
  if kind == kindS2mpuDmaFault then "S2MPU_DMA_FAULT"
  else if kind == kindShmemClobber then "SHMEM_CLOBBER"
  else if kind == kindRogueIpcCh then "ROGUE_IPC_CH"
  else if kind == kindSilentSmsType0 then "SILENT_SMS_TYPE0"
  else if kind == kindSimOtaDataDl then "SIM_OTA_DATA_DL"
  else if kind == kindSimStkProactive then "SIM_STK_PROACTIVE"
  else if kind == kindOemMaintProbe then "OEM_MAINT_PROBE"
  else "NONE"

def actionName (act : UInt8) : String :=
  if act == actionHardKill then "HARD_KILL"
  else if act == actionDropAndAlert then "DROP_ALERT"
  else "ALLOW"

/-- Zero-PII 24-byte forensic tripwire record persisted in `SILO_NV2` (`"CNRY"` trailer). -/
structure CanaryEvent where
  bootSeq     : UInt32 := 0
  monoSec     : UInt32 := 0
  kind        : UInt8  := 0
  action      : UInt8  := 0
  chOrVid     : UInt16 := 0
  msgIdOrInfo : UInt32 := 0
  addrOrMeta  : UInt64 := 0
  deriving BEq, DecidableEq, Inhabited

/-! ## 2. Total Bounds-Checked Byte Helpers & Event Serialization -/

@[inline]
private def getU8Safe (b : @& ByteArray) (off : Nat) : UInt8 :=
  if h : off < b.size then b[off] else 0

@[inline]
private def readLe16Safe (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 <= b.size then
    (getU8Safe b off).toUInt16 ||| ((getU8Safe b (off + 1)).toUInt16 <<< 8)
  else 0

@[inline]
private def readLe32Safe (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 <= b.size then
    (getU8Safe b off).toUInt32 |||
    ((getU8Safe b (off + 1)).toUInt32 <<< 8) |||
    ((getU8Safe b (off + 2)).toUInt32 <<< 16) |||
    ((getU8Safe b (off + 3)).toUInt32 <<< 24)
  else 0

@[inline]
private def readLe64Safe (b : @& ByteArray) (off : Nat) : UInt64 :=
  if off + 8 <= b.size then
    (readLe32Safe b off).toUInt64 ||| ((readLe32Safe b (off + 4)).toUInt64 <<< 32)
  else 0

private def pushLe16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

private def pushLe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushLe64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushLe32 (pushLe32 b v.toUInt32) (v >>> 32).toUInt32

/-- Encodes a single `CanaryEvent` into exactly 24 little-endian bytes. -/
def encodeEvent (b : ByteArray) (ev : CanaryEvent) : ByteArray :=
  let b := pushLe32 b ev.bootSeq
  let b := pushLe32 b ev.monoSec
  let b := b.push ev.kind
  let b := b.push ev.action
  let b := pushLe16 b ev.chOrVid
  let b := pushLe32 b ev.msgIdOrInfo
  pushLe64 b ev.addrOrMeta

/-- Decodes one 24-byte `CanaryEvent` at `off`, returning `none` if out of bounds. -/
def decodeEventAt (b : @& ByteArray) (off : Nat) : Option CanaryEvent :=
  if off + eventBytes <= b.size then
    some {
      bootSeq     := readLe32Safe b off
      monoSec     := readLe32Safe b (off + 4)
      kind        := getU8Safe b (off + 8)
      action      := getU8Safe b (off + 9)
      chOrVid     := readLe16Safe b (off + 10)
      msgIdOrInfo := readLe32Safe b (off + 12)
      addrOrMeta  := readLe64Safe b (off + 16)
    }
  else none

/-- Packs up to 8 `CanaryEvent`s into a bounded `ByteArray` (`<= 192 B`). -/
def packEvents (evs : Array CanaryEvent) : ByteArray := Id.run do
  let n := if evs.size <= maxRingEvents then evs.size else maxRingEvents
  let start := evs.size - n
  let mut out := ByteArray.emptyWithCapacity (n * eventBytes)
  for i in [:n] do
    let idx := start + i
    if h : idx < evs.size then
      out := encodeEvent out evs[idx]
  return out

/-- Unpacks up to 8 `CanaryEvent`s from a persisted `ByteArray`. -/
def unpackEvents (b : @& ByteArray) : Array CanaryEvent := Id.run do
  let rawCnt := b.size / eventBytes
  let cnt := if rawCnt <= maxRingEvents then rawCnt else maxRingEvents
  let mut out : Array CanaryEvent := Array.mkEmpty cnt
  for i in [:cnt] do
    match decodeEventAt b (i * eventBytes) with
    | some ev => out := out.push ev
    | none => pure ()
  return out

/-! ## 3. Pure Single-Copy SIT / 3GPP TS 23.040 SMS-DELIVER Classifiers -/

/-- Non-RIL Exynos 5400 `FMT_RXQ` (`iod,format = 0`) sideband channels verified from `komodo` FDT:
    - `129..136` (`io_device_13` `oem_ipc`, `ch=129, ch_count=8`: `oem_ipc0..7` CP internal telemetry)
    - `91` (`io_device_9` `umts_rcs0`) and `93` (`io_device_11` `umts_wfc0`).
    Silo EL2 never opens these channels; frames on them do NOT use SIT RCM headers and must be
    silently dropped without tripping `ROGUE_IPC_CH` or parsing bytes `[2..3]` as SIT `msgId`s. -/
@[inline]
def isSilentDropFmtChannel (ch : UInt8) : Bool :=
  (ch >= 129 && ch <= 136) || ch == 91 || ch == 93

/-- Allowlisted Exynos 5400 `SHMEM_IPC` channels (verified against live `komodo` FDT `io_device_0..16`):
    - Silent-drop `FMT_RXQ` sideband channels: `129..136` (`oem_ipc0..7`), `91` (`umts_rcs0`), `93` (`umts_wfc0`)
    - SIT / Data channels: `241` (`umts_boot0`), `245` (`umts_ipc` slot 0), `246` (`umts_ipc` slot 1), `181..211` (`rmnet`).
    Strictly blocks FDT maintenance/diagnostic/FS channels: `21` (`umts_router`), `41` (`umts_rfs0`),
    `81` (`umts_dm0`), `82` (`umts_loopback`), `137` (`oem_test`), `239` (`gnss_dump`), `235`, `0`, etc. -/
@[inline]
def isAllowedIpcChannel (ch : UInt8) : Bool :=
  isSilentDropFmtChannel ch || ch == 241 || ch == 245 || ch == 246 || (ch >= 181 && ch <= 211)

-- Verified Exynos 5400 SMS & STK opcodes (`aims_aoc_spec.md §1, §4`):
-- `0x010C` = `SIT_IND_NEW_SMS` (NOT `0x0402`, which is `SIT_GET_IMEISV`!)
-- `0x0D1E` = `SIT_IND_AIMS_NEW_SMS`
-- `0x0303..0x0313` = unsolicited SIM Toolkit (STK) proactive/event indications (`0x0303` BER-TLV `0xD0`)
def sitIndNewSms     : UInt16 := 0x010C
def sitIndAimsNewSms : UInt16 := 0x0D1E

/-- Parses `TP-PID` and `TP-DCS` from a 3GPP TS 23.040 SMS-DELIVER TPDU starting at `tpduOff`
    inside an already-copied EL2 `@& ByteArray`.
    SMS-DELIVER layout:
      - `+0`: `firstOctet` (`(firstOctet & 0x03) == 0x00` for SMS-DELIVER)
      - `+1`: `TP-OA` Address-Length in semi-octets (`oaDigits`)
      - `+2`: `TP-OA` Type-of-Address (1 byte)
      - `+3 .. +3 + oaBytes - 1`: `TP-OA` Address-Value (`oaBytes = (oaDigits + 1) / 2`)
      - `+3 + oaBytes`: `TP-PID`
      - `+4 + oaBytes`: `TP-DCS`
    Total and completely bounds-checked; returns `none` on truncated or non-DELIVER PDUs. -/
def parseSmsDeliverPidDcs (buf : @& ByteArray) (tpduOff : Nat := 0) (endOff : Nat := buf.size) : Option (UInt8 × UInt8) :=
  let lim := if endOff <= buf.size then endOff else buf.size
  if tpduOff + 5 > lim then none
  else
    let firstOctet := getU8Safe buf tpduOff
    if (firstOctet &&& 0x03) != 0x00 then none
    else
      let oaDigits := (getU8Safe buf (tpduOff + 1)).toNat
      let oaBytes := (oaDigits + 1) / 2
      let pidOff := tpduOff + 3 + oaBytes
      let dcsOff := pidOff + 1
      if dcsOff < lim then
        some (getU8Safe buf pidOff, getU8Safe buf dcsOff)
      else none

/-- Extracts `(TP-PID, TP-DCS)` from exact disassembled Exynos 5400 SMS indication payloads
    (`payload` starts immediately after the 8-byte `RCM_IND_HEADER`, `aims_aoc_spec.md §4`):
      - **`0x010C` (`SIT_IND_NEW_SMS`)**:
        `[+0] msgType (0=3GPP/GSM), [+1] pduLen, [+2] smscLen, [+3..+2+smscLen] smscAddr, [+3+smscLen..] SMS-DELIVER TPDU`
      - **`0x0D1E` (`SIT_IND_AIMS_NEW_SMS`)**:
        `[+0] msgTpid, [+1] tpduLen (<= 244), [+2..+2+tpduLen-1] SMS-DELIVER TPDU` (NO SMSC prefix!).
    Every index is strictly bounds-checked against both `payload.size` and declared PDU length. -/
def extractSmsPidDcs (msgId : UInt16) (payload : @& ByteArray) : Option (UInt8 × UInt8) :=
  if msgId == sitIndNewSms then
    if payload.size < 8 then none
    else
      let msgType := getU8Safe payload 0
      if msgType != 0 then none
      else
        let pduLen := (getU8Safe payload 1).toNat
        let smscLen := (getU8Safe payload 2).toNat
        if smscLen > 32 then none
        else
          let tpduOff := 3 + smscLen
          let endOff := if 2 + pduLen <= payload.size && 2 + pduLen > tpduOff then 2 + pduLen else payload.size
          parseSmsDeliverPidDcs payload tpduOff endOff
  else if msgId == sitIndAimsNewSms then
    if payload.size < 7 then none
    else
      let tpduLen := (getU8Safe payload 1).toNat
      if tpduLen < 5 || tpduLen > 244 || 2 + tpduLen > payload.size then none
      else
        parseSmsDeliverPidDcs payload 2 (2 + tpduLen)
  else none

/-- Classifies `(TP-PID, TP-DCS)` per 3GPP TS 23.040 / TS 23.038 (`aims_aoc_spec.md §4.3`):
    - `SIM_OTA_DATA_DL` (`5`): `TP-PID == 0x7F` (USIM Data DL) or `0x7D` (ME Data DL),
      OR `(TP-DCS & 0xF4) == 0xF4` (8-bit binary / Class-2 `0xF4..0xF7`, incl. `0xF6`),
      OR `(TP-DCS & 0xF3) == 0xF2` / `(TP-DCS & 0xD3) == 0x12` (Class-2 SIM-specific message).
    - `SILENT_SMS_TYPE0` (`4`): `TP-PID == 0x40` (Short Message Type 0),
      OR `(TP-DCS & 0xF3) == 0xF0` (Class 0 immediate/flash).
    - `kindNone` (`0`): normal user SMS (e.g. `PID=0x00, DCS=0x00` or `0x08`). -/
@[inline]
def classifySmsPidDcs (pid dcs : UInt8) : UInt8 :=
  if pid == 0x7F || pid == 0x7D ||
     (dcs &&& 0xF4) == 0xF4 || (dcs &&& 0xF3) == 0xF2 || (dcs &&& 0xD3) == 0x12 then
    kindSimOtaDataDl
  else if pid == 0x40 || (dcs &&& 0xF3) == 0xF0 then
    kindSilentSmsType0
  else
    kindNone

/-- Returns `true` for unsolicited SIM Toolkit (`StkService`) proactive/event indications
    (`0x0303` Proactive BER-TLV `0xD0`, `0x0304`, `0x0306`, `0x0307`, `0x0309`, `0x030C..0x0313`;
    `aims_aoc_spec.md §1`). Does NOT match `0x05xx` (CS call control). -/
@[inline]
def isSimStkProactiveOpcode (msgId : UInt16) : Bool :=
  msgId == 0x0303 || msgId == 0x0304 || msgId == 0x0306 || msgId == 0x0307 ||
  msgId == 0x0309 || (msgId >= 0x030C && msgId <= 0x0313)

/-- Parses the 3GPP TS 102.223 Proactive SIM command type (`typeOfCmd`) from a `0x0303` BER-TLV
    `0xD0` frame (allowing up to 4 leading metadata bytes before `0xD0`). -/
def extractStkProactiveCmdType (payload : @& ByteArray) : Option UInt8 :=
  let tryAt (i : Nat) : Option UInt8 :=
    if i + 1 >= payload.size || getU8Safe payload i != 0xD0 then none
    else
      let lenB := getU8Safe payload (i + 1)
      let bodyOff? : Option Nat :=
        if lenB < 0x80 then some (i + 2)
        else if lenB == 0x81 && i + 2 < payload.size then some (i + 3)
        else none
      match bodyOff? with
      | none => none
      | some b =>
        let tag := getU8Safe payload b
        let dlen := getU8Safe payload (b + 1)
        if (tag == 0x81 || tag == 0x01) && dlen == 0x03 && b + 4 < payload.size then
          some (getU8Safe payload (b + 3))
        else
          none
  match tryAt 0 with
  | some c => some c
  | none =>
  match tryAt 1 with
  | some c => some c
  | none =>
  match tryAt 2 with
  | some c => some c
  | none =>
  match tryAt 3 with
  | some c => some c
  | none => tryAt 4

/-- Returns `true` ONLY for non-interactive UICC / multi-IMSI housekeeping STK proactive commands
    that Silo EL2 safely drops without sending `TERMINAL RESPONSE` or triggering a hard-kill. -/
@[inline]
def isBenignStkHousekeepingCmd (cmdType : UInt8) : Bool :=
  cmdType == 0x01 || cmdType == 0x02 || cmdType == 0x03 || cmdType == 0x04 ||
  cmdType == 0x05 || cmdType == 0x25 || cmdType == 0x26 || cmdType == 0x27 ||
  cmdType == 0x28

/-- Returns `true` for a `0x0303` IND carrying a parseable benign housekeeping STK command. -/
def isBenignStkProactiveFrame (msgType : UInt8) (msgId : UInt16) (payload : @& ByteArray) : Bool :=
  if msgType == 2 && msgId == 0x0303 then
    match extractStkProactiveCmdType payload with
    | some cmd => isBenignStkHousekeepingCmd cmd
    | none => false
  else false

/-- Returns `true` for unsolicited `OEM_MAINT_PROBE` opcodes:
    - Unsolicited `0x46xx` EXCEPT benign `0x4601` (carrier-cfg ack) and `0x4602` (carrier info IND
      consumed by `Modem.lean`),
    - Unsolicited OMA-DM opcodes (`0x0F00..0x0F0F` and `0x4500..0x450F`). -/
@[inline]
def isOemMaintProbeOpcode (msgId : UInt16) : Bool :=
  let is46xx := (msgId &&& 0xFF00) == 0x4600 && msgId != 0x4601 && msgId != 0x4602
  let isOmaDm := (msgId >= 0x0F00 && msgId <= 0x0F0F) || (msgId >= 0x4500 && msgId <= 0x450F)
  is46xx || isOmaDm

/-- Pure single-copy SIT frame classifier returning `(tripwireKind, zeroPiiMeta)`.
    `msgType`: `0=REQ, 1=RSP, 2=IND`. -/
def classifySitFrameWithMeta (ch : UInt8) (msgType : UInt8) (msgId : UInt16)
    (payload : @& ByteArray) : UInt8 × UInt64 :=
  if !isAllowedIpcChannel ch then
    (kindRogueIpcCh, payload.size.toUInt64)
  else if isSilentDropFmtChannel ch then
    (kindNone, 0)
  else if msgType == 2 && (msgId == sitIndNewSms || msgId == sitIndAimsNewSms) then
    match extractSmsPidDcs msgId payload with
    | some (pid, dcs) =>
      let k := classifySmsPidDcs pid dcs
      let metaVal : UInt64 := ((pid.toUInt64) <<< 8) ||| dcs.toUInt64 ||| ((payload.size.toUInt64 &&& 0xFFFF) <<< 16)
      (k, metaVal)
    | none => (kindNone, 0)
  else if msgType == 2 && isSimStkProactiveOpcode msgId &&
      !(msgId == 0x0306 && payload.size == 0) &&
      !(isBenignStkProactiveFrame msgType msgId payload) then
    let cmdMeta : UInt64 :=
      if msgId == 0x0303 then
        ((extractStkProactiveCmdType payload).getD 0xFF).toUInt64 <<< 16
      else 0
    (kindSimStkProactive, cmdMeta ||| payload.size.toUInt64)
  else if msgType == 2 && isOemMaintProbeOpcode msgId then
    (kindOemMaintProbe, payload.size.toUInt64)
  else
    (kindNone, 0)

@[inline]
def classifySitFramePure (ch : UInt8) (msgType : UInt8) (msgId : UInt16)
    (payload : @& ByteArray) : UInt8 :=
  (classifySitFrameWithMeta ch msgType msgId payload).1

/-- Maps a tripwire kind + user `strictKill` policy to an enforcement action:
    - `S2MPU_DMA_FAULT (1)` & `SHMEM_CLOBBER (2)` ALWAYS enforce `actionHardKill (2)`!
    - Kinds `3..7` enforce `actionHardKill (2)` when `strictKill = true`, else `actionDropAndAlert (1)`.
    - `kindNone (0)` returns `actionAllow (0)`. -/
@[inline]
def decideAction (kind : UInt8) (strictKill : Bool) : UInt8 :=
  if kind == kindNone then actionAllow
  else if kind == kindS2mpuDmaFault || kind == kindShmemClobber then actionHardKill
  else if strictKill then actionHardKill
  else actionDropAndAlert

/-! ## 4. Kernel-Checked `decide` Proofs (Zero False Positives + Positive Detection + Bounds Safety) -/

-- Synthetic `0x010C SIT_IND_NEW_SMS` payload (`aims_aoc_spec.md §4.1`):
-- `[msgType=0, pduLen=16, smscLen=7, smsc(7B dummy), SMS-DELIVER TPDU(8B)]` (zero PII)
private def mkTestSitNewSms (pid dcs : UInt8) : ByteArray :=
  ByteArray.mk #[0x00, 0x10, 0x07, 0x91, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                 0x04, 0x04, 0x91, 0x00, 0x00, pid, dcs, 0x00]

-- Synthetic `0x010C` payload with `smscLen=0` (zero-length SMSC prefix)
private def mkTestSitNewSmsNoSmsc (pid dcs : UInt8) : ByteArray :=
  ByteArray.mk #[0x00, 0x09, 0x00,
                 0x04, 0x04, 0x91, 0x00, 0x00, pid, dcs, 0x00]

-- Synthetic `0x0D1E SIT_IND_AIMS_NEW_SMS` payload (`aims_aoc_spec.md §4.2`):
-- `[msgTpid=1, tpduLen=8, SMS-DELIVER TPDU(8B)]` (NO SMSC prefix, zero PII)
private def mkTestAimsNewSms (pid dcs : UInt8) : ByteArray :=
  ByteArray.mk #[0x01, 0x08,
                 0x04, 0x04, 0x91, 0x00, 0x00, pid, dcs, 0x00]

-- Synthetic 13-byte `0x0303` proactive BER-TLV `0xD0` frames (with 2B header or raw offset-0)
private def mkTestStkPrefixed (cmdType : UInt8) : ByteArray :=
  ByteArray.mk #[0x00, 0x0B, 0xD0, 0x09, 0x81, 0x03, 0x01, cmdType, 0x00, 0x82, 0x02, 0x81, 0x82]

private def mkTestStkRaw (cmdType : UInt8) : ByteArray :=
  ByteArray.mk #[0xD0, 0x09, 0x81, 0x03, 0x01, cmdType, 0x00, 0x82, 0x02, 0x81, 0x82, 0x00, 0x00]

theorem modem_canary_zero_false_positives :
    -- Normal SMS (`PID=0x00, DCS=0x00` and UCS2 `DCS=0x08`) on `0x010C` and `0x0D1E`: ALLOW
    classifySitFramePure 246 2 0x010C (mkTestSitNewSms 0x00 0x00) = kindNone ∧
    classifySitFramePure 246 2 0x010C (mkTestSitNewSmsNoSmsc 0x00 0x08) = kindNone ∧
    classifySitFramePure 246 2 0x0D1E (mkTestAimsNewSms 0x00 0x00) = kindNone ∧
    classifySitFramePure 246 2 0x0D1E (mkTestAimsNewSms 0x00 0x08) = kindNone ∧
    -- `0x0402` (`SIT_GET_IMEISV`) & `0x0500..0x0502` (CS call control) MUST NOT false-positive!
    classifySitFramePure 246 1 0x0402 (ByteArray.mk #[0, 0]) = kindNone ∧
    classifySitFramePure 246 1 0x0501 (ByteArray.mk #[0]) = kindNone ∧
    -- Benign `0x4601` carrier-cfg ack and `0x4602` carrier-info IND on ch 245/246: ALLOW
    classifySitFramePure 246 2 0x4601 (ByteArray.mk #[0, 0, 0, 0]) = kindNone ∧
    classifySitFramePure 245 2 0x4601 (ByteArray.mk #[0, 0, 0, 0]) = kindNone ∧
    classifySitFramePure 246 2 0x4602 (ByteArray.mk #[0, 0, 0, 0]) = kindNone ∧
    -- Allowed IPC channels: `oem_ipc0..7` (129..136, even if raw header bytes collide with SIT opcodes),
    -- `umts_rcs0`/`umts_wfc0` (91, 93), BOOT (241), FMT0 (245), FMT1 (246), PDP (181..211): ALLOW
    classifySitFramePure 129 2 0x1115 (ByteArray.mk #[0, 0]) = kindNone ∧
    classifySitFramePure 129 2 0x010C (mkTestSitNewSms 0x40 0xF6) = kindNone ∧
    classifySitFramePure 129 2 0x0303 (ByteArray.mk #[0x02, 0x00, 0xD0, 0x10]) = kindNone ∧
    classifySitFramePure 129 2 0x4607 (ByteArray.mk #[0x01]) = kindNone ∧
    classifySitFramePure 130 2 0x0715 (ByteArray.mk #[0, 0]) = kindNone ∧
    classifySitFramePure 132 2 0x080A (ByteArray.mk #[0, 0]) = kindNone ∧
    classifySitFramePure 136 2 0x4607 (ByteArray.mk #[0, 0]) = kindNone ∧
    classifySitFramePure 91  2 0x0303 (ByteArray.mk #[0x01]) = kindNone ∧
    classifySitFramePure 93  2 0x4607 (ByteArray.mk #[0x01]) = kindNone ∧
    classifySitFramePure 241 1 0x0902 (ByteArray.mk #[]) = kindNone ∧
    classifySitFramePure 245 2 0x070E (ByteArray.mk #[]) = kindNone ∧
    classifySitFramePure 246 2 0x0D05 (ByteArray.mk #[1, 0]) = kindNone ∧
    classifySitFramePure 181 2 0x0600 (ByteArray.mk #[]) = kindNone ∧
    classifySitFramePure 211 2 0x0600 (ByteArray.mk #[]) = kindNone ∧
    -- Benign 0-byte UICC boot-init `0x0306` on ch 245/246: ALLOW
    classifySitFramePure 245 2 0x0306 (ByteArray.mk #[]) = kindNone ∧
    classifySitFramePure 246 2 0x0306 (ByteArray.mk #[]) = kindNone ∧
    -- Benign non-interactive housekeeping `0x0303` STK commands (prefixed & raw offset-0): ALLOW
    classifySitFramePure 245 2 0x0303 (mkTestStkPrefixed 0x01) = kindNone ∧
    classifySitFramePure 245 2 0x0303 (mkTestStkPrefixed 0x03) = kindNone ∧
    classifySitFramePure 245 2 0x0303 (mkTestStkPrefixed 0x25) = kindNone ∧
    classifySitFramePure 245 2 0x0303 (mkTestStkRaw 0x26) = kindNone ∧
    isBenignStkProactiveFrame 2 0x0303 (mkTestStkPrefixed 0x26) = true ∧
    -- Normal `0x4600` / `0x4605` RSP (`msgType=1`) is NOT flagged as unsolicited OEM probe
    classifySitFramePure 246 1 0x4600 (ByteArray.mk #[]) = kindNone ∧
    classifySitFramePure 246 1 0x4605 (ByteArray.mk #[]) = kindNone ∧
    decideAction kindNone true = actionAllow := by
  decide

theorem modem_canary_positive_detection_all_7_kinds :
    -- Kind 1 & 2: S2MPU DMA fault & SHMEM clobber ALWAYS hard-kill even when strictKill=false!
    decideAction kindS2mpuDmaFault true  = actionHardKill ∧
    decideAction kindS2mpuDmaFault false = actionHardKill ∧
    decideAction kindShmemClobber  true  = actionHardKill ∧
    decideAction kindShmemClobber  false = actionHardKill ∧
    -- Kind 3: Rogue IPC channel (all FDT maintenance/diagnostic/FS channels:
    -- `21` umts_router, `41` umts_rfs0, `81` umts_dm0, `82` umts_loopback, `137` oem_test, `239` gnss_dump, plus `235`/`243`/`0`)
    classifySitFramePure 21  2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    classifySitFramePure 41  2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    classifySitFramePure 81  2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    classifySitFramePure 82  2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    classifySitFramePure 137 2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    classifySitFramePure 239 2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    classifySitFramePure 243 2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    classifySitFramePure 235 2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    classifySitFramePure 0   2 0x0902 (ByteArray.mk #[]) = kindRogueIpcCh ∧
    decideAction kindRogueIpcCh true  = actionHardKill ∧
    decideAction kindRogueIpcCh false = actionDropAndAlert ∧
    -- Kind 4: Silent SMS Type-0 (`PID=0x40`) and Class-0 (`DCS=0xF0`) on `0x010C` & `0x0D1E`
    classifySitFramePure 246 2 0x010C (mkTestSitNewSms 0x40 0x00) = kindSilentSmsType0 ∧
    classifySitFramePure 246 2 0x010C (mkTestSitNewSmsNoSmsc 0x40 0x00) = kindSilentSmsType0 ∧
    classifySitFramePure 246 2 0x0D1E (mkTestAimsNewSms 0x00 0xF0) = kindSilentSmsType0 ∧
    -- Kind 5: SIM-OTA Data Download (`PID=0x7F`, `PID=0x7D`, `DCS=0xF6`, `DCS=0xF2`, `DCS=0x12`)
    classifySitFramePure 246 2 0x010C (mkTestSitNewSms 0x7F 0x00) = kindSimOtaDataDl ∧
    classifySitFramePure 246 2 0x010C (mkTestSitNewSms 0x7D 0x00) = kindSimOtaDataDl ∧
    classifySitFramePure 246 2 0x0D1E (mkTestAimsNewSms 0x00 0xF6) = kindSimOtaDataDl ∧
    classifySitFramePure 246 2 0x0D1E (mkTestAimsNewSms 0x00 0x12) = kindSimOtaDataDl ∧
    classifySitFramePure 246 2 0x010C (mkTestSitNewSms 0x7F 0xF6) = kindSimOtaDataDl ∧
    -- Kind 6: SIM STK proactive (`0x0303` attack commands & truncated `0xD0`, `0x0304`, non-empty `0x0306`, `0x0307`, `0x030C..0x0313`)
    classifySitFramePure 246 2 0x0303 (ByteArray.mk #[0x02, 0x00, 0xD0, 0x10]) = kindSimStkProactive ∧
    classifySitFramePure 245 2 0x0303 (mkTestStkPrefixed 0x10) = kindSimStkProactive ∧
    classifySitFramePure 245 2 0x0303 (mkTestStkPrefixed 0x13) = kindSimStkProactive ∧
    classifySitFramePure 245 2 0x0303 (mkTestStkPrefixed 0x15) = kindSimStkProactive ∧
    classifySitFramePure 245 2 0x0303 (mkTestStkPrefixed 0x34) = kindSimStkProactive ∧
    classifySitFramePure 245 2 0x0303 (mkTestStkRaw 0x40) = kindSimStkProactive ∧
    classifySitFrameWithMeta 245 2 0x0303 (mkTestStkPrefixed 0x13) = (kindSimStkProactive, 0x0013000D) ∧
    classifySitFrameWithMeta 246 2 0x0303 (ByteArray.mk #[0x02, 0x00, 0xD0, 0x10]) = (kindSimStkProactive, 0x00FF0004) ∧
    classifySitFramePure 246 2 0x0304 (ByteArray.mk #[]) = kindSimStkProactive ∧
    classifySitFramePure 246 2 0x0306 (ByteArray.mk #[0x01]) = kindSimStkProactive ∧
    classifySitFramePure 246 2 0x0307 (ByteArray.mk #[0x00]) = kindSimStkProactive ∧
    classifySitFramePure 246 2 0x0313 (ByteArray.mk #[]) = kindSimStkProactive ∧
    -- Kind 7: Unsolicited OEM maintenance probe (`0x46xx` != `0x4601`/`0x4602`, OMA-DM `0x0F01`/`0x4501`)
    classifySitFramePure 246 2 0x4607 (ByteArray.mk #[]) = kindOemMaintProbe ∧
    classifySitFramePure 246 2 0x0F01 (ByteArray.mk #[]) = kindOemMaintProbe ∧
    classifySitFramePure 246 2 0x4501 (ByteArray.mk #[]) = kindOemMaintProbe := by
  decide

theorem modem_canary_bounds_and_event_roundtrip :
    -- Total bounds safety on truncated/malformed `0x010C` and `0x0D1E` SMS payloads
    classifySitFramePure 246 2 0x010C (ByteArray.mk #[]) = kindNone ∧
    classifySitFramePure 246 2 0x010C (ByteArray.mk #[0x00, 0x08, 0xFF, 0x04, 0x04, 0x91, 0x00, 0x00, 0x40, 0xF6]) = kindNone ∧
    classifySitFramePure 246 2 0x0D1E (ByteArray.mk #[0x01, 0xFF, 0x04, 0x04, 0x91, 0x00, 0x00, 0x40, 0xF6]) = kindNone ∧
    classifySitFramePure 246 2 0x0D1E (ByteArray.mk #[0x01, 0x06, 0x04, 0xFF, 0x91, 0x00, 0x40, 0xF6]) = kindNone ∧
    -- Exact 24-byte forensic event pack/unpack roundtrip
    let ev : CanaryEvent := {
      bootSeq := 7, monoSec := 42, kind := kindS2mpuDmaFault,
      action := actionHardKill, chOrVid := 1, msgIdOrInfo := 0x00200001, addrOrMeta := 0x80080000
    }
    let bs := encodeEvent (ByteArray.mk #[]) ev
    bs.size = eventBytes ∧ decodeEventAt bs 0 = some ev := by
  decide

/-! ## 5. Live EL2 Canary State, Hardware Poller & Forensic Ring API -/

initialize strictKillRef : IO.Ref Bool                ← IO.mkRef true
initialize hardLockedRef : IO.Ref Bool                ← IO.mkRef false
initialize alertCountRef : IO.Ref UInt32              ← IO.mkRef 0
initialize lastKindRef   : IO.Ref UInt8               ← IO.mkRef 0
initialize lastMetaRef   : IO.Ref UInt64              ← IO.mkRef 0
initialize ringRef       : IO.Ref (Array CanaryEvent) ← IO.mkRef (Array.mkEmpty maxRingEvents)
initialize nvDirtyRef    : IO.Ref Bool                ← IO.mkRef false
initialize bootSeqRef    : IO.Ref UInt32              ← IO.mkRef 1

def isHardLocked : BaseIO Bool :=
  hardLockedRef.get

def clearHardLock : BaseIO Unit :=
  hardLockedRef.set false

def getStrictKill : BaseIO Bool :=
  strictKillRef.get

def setStrictKill (v : Bool) : BaseIO Unit := do
  let prev ← strictKillRef.get
  if prev != v then
    strictKillRef.set v
    nvDirtyRef.set true

/-- Internal/NvConfig loader that restores saved `strictKill` policy without marking NV dirty. -/
def setStrictKillFromNv (v : Bool) : BaseIO Unit :=
  strictKillRef.set v

def takeNvDirty : BaseIO Bool := do
  let d ← nvDirtyRef.get
  if d then nvDirtyRef.set false
  return d

def getUiStatus : BaseIO (UInt32 × Bool × Bool × UInt8 × String) := do
  let cnt ← alertCountRef.get
  let locked ← hardLockedRef.get
  let strict ← strictKillRef.get
  let lk ← lastKindRef.get
  return (cnt, locked, strict, lk, kindTag lk)

private def pushRingEvent (ev : CanaryEvent) : BaseIO Unit := do
  let cur ← ringRef.get
  let next : Array CanaryEvent :=
    if cur.size < maxRingEvents then
      cur.push ev
    else Id.run do
      let mut arr : Array CanaryEvent := Array.mkEmpty maxRingEvents
      for i in [1:cur.size] do
        if h : i < cur.size then
          arr := arr.push cur[i]
      return arr.push ev
  ringRef.set next

private def recordTripwire (kind act : UInt8) (chOrVid : UInt16)
    (msgIdOrInfo : UInt32) (addrOrMeta : UInt64) : BaseIO Unit := do
  let bSeq ← bootSeqRef.get
  let ms ← Hal.timeMs
  let monoSec := (ms / 1000).toUInt32
  let ev : CanaryEvent := {
    bootSeq     := bSeq
    monoSec     := monoSec
    kind        := kind
    action      := act
    chOrVid     := chOrVid
    msgIdOrInfo := msgIdOrInfo
    addrOrMeta  := addrOrMeta
  }
  pushRingEvent ev
  alertCountRef.set ((← alertCountRef.get) + 1)
  lastKindRef.set kind
  lastMetaRef.set addrOrMeta
  if act == actionHardKill then
    hardLockedRef.set true
  nvDirtyRef.set true

/-- Inspects a single-copy EL2 SIT frame snapshot `(ch, msgType, msgId, payload)`.
    Returns:
      - `0` (`actionAllow`): safe to dispatch
      - `1` (`actionDropAndAlert`): drop frame, alert logged
      - `2` (`actionHardKill`): drop frame, hard-lock engaged, caller MUST invoke `Modem.hardKillNow`! -/
def inspectSitFrame (ch : UInt8) (msgType : UInt8) (msgId : UInt16)
    (payload : @& ByteArray) : BaseIO UInt8 := do
  let (kind, metaVal) := classifySitFrameWithMeta ch msgType msgId payload
  if kind == kindNone then
    return actionAllow
  let strict ← strictKillRef.get
  let act := decideAction kind strict
  recordTripwire kind act ch.toUInt16 msgId.toUInt32 metaVal
  return act

/-- Polls hardware DMA & SHMEM tripwires (`S2MPU_HSI1 FAULT_STATUS` + `SHMEM_IPC` canary watermark).
    Returns `true` if a hardware violation occurred and caller MUST execute `Modem.hardKillNow`!
    Always SError-safe on QEMU and powered-down HSI1. -/
def pollHardwareTripwire (isQemuVirt : Bool) (modemCaged : Bool) : BaseIO Bool := do
  if isQemuVirt then return false
  let syn ← ModemPcie.readS2mpuHsi1FaultSyndrome false
  if syn.statusBitmap != 0 then
    recordTripwire kindS2mpuDmaFault actionHardKill syn.vid.toUInt16 syn.rawInfo syn.faultPa
    return true
  if modemCaged then
    let intact ← ModemPcie.checkShmemCanaryWatermark false
    if !intact then
      let metaPa := ModemPcie.modemIpcShmemBase + ModemPcie.shmemCanaryOff0
      recordTripwire kindShmemClobber actionHardKill 0 0x5110CA4A metaPa
      return true
  return false

/-- Packs the forensic ring (`<= 8 × 24 B = 192 B`) for `NvConfig` encryption/persistence. -/
def packRingBytes : BaseIO ByteArray := do
  let evs ← ringRef.get
  return packEvents evs

/-- Restores persisted forensic ring events from `NvConfig` without triggering `hardLockedRef`
    or `nvDirtyRef`, advancing `bootSeqRef` past the highest persisted sequence number. -/
def loadRingBytes (bs : @& ByteArray) : BaseIO Unit := do
  let evs := unpackEvents bs
  ringRef.set evs
  let mut maxBoot : UInt32 := 0
  for i in [:evs.size] do
    if h : i < evs.size then
      let b := evs[i].bootSeq
      if b > maxBoot then maxBoot := b
  bootSeqRef.set (maxBoot + 1)

private def hex32 (v : UInt32) : String := Id.run do
  let digits := "0123456789abcdef".toUTF8
  let mut cs : List Char := []
  for i in [:8] do
    let nib := ((v >>> ((7 - i).toUInt32 * 4)) &&& 0xF).toNat
    cs := Char.ofNat (digits.get! nib).toNat :: cs
  return "0x" ++ String.ofList cs.reverse

/-- Zero-PII forensic status + ring dump for USB `'GN'` command. -/
def formatStatus : BaseIO String := do
  let cnt ← alertCountRef.get
  let locked ← hardLockedRef.get
  let strict ← strictKillRef.get
  let lk ← lastKindRef.get
  let evs ← ringRef.get
  let wmArmed ← ModemPcie.isShmemCanaryArmed
  let mut out := "CANARY: locked=" ++ (if locked then "1" else "0") ++
    " strict=" ++ (if strict then "1" else "0") ++
    " wm=" ++ (if wmArmed then "1" else "0") ++
    " count=" ++ Nat.repr cnt.toNat ++
    " ring=" ++ Nat.repr evs.size ++
    " last=" ++ kindName lk ++ "\n"
  for i in [:evs.size] do
    if h : i < evs.size then
      let e := evs[i]
      out := out ++ "  [" ++ Nat.repr i ++ "] boot=" ++ Nat.repr e.bootSeq.toNat ++
        " t=" ++ Nat.repr e.monoSec.toNat ++ "s" ++
        " kind=" ++ kindName e.kind ++
        " act=" ++ actionName e.action ++
        " chv=" ++ Nat.repr e.chOrVid.toNat ++
        " id=" ++ hex32 e.msgIdOrInfo ++
        " meta=" ++ Console.hex64Str e.addrOrMeta ++ "\n"
  return out

/-- Non-destructive deterministic self-test verifying all 7 tripwire kinds, strict vs drop policy,
    zero false positives on benign traffic (`0x4601`, `0x4602`, normal SMS, allowed channels),
    bounds safety, and 8-entry forensic ring wraparound & serialization.
    Snapshots and restores all live refs so running on live silicon causes zero side effects. -/
def runSelfTest : BaseIO Bool := do
  let svStrict ← strictKillRef.get
  let svLocked ← hardLockedRef.get
  let svCnt    ← alertCountRef.get
  let svLk     ← lastKindRef.get
  let svMeta   ← lastMetaRef.get
  let svRing   ← ringRef.get
  let svDirty  ← nvDirtyRef.get
  let svBoot   ← bootSeqRef.get

  -- Reset to clean scratch state
  strictKillRef.set true
  hardLockedRef.set false
  alertCountRef.set 0
  lastKindRef.set 0
  lastMetaRef.set 0
  ringRef.set (Array.mkEmpty maxRingEvents)
  nvDirtyRef.set false
  bootSeqRef.set 1

  -- 1. Benign traffic MUST return actionAllow (0) and leave count=0, hardLocked=false
  let b1 ← inspectSitFrame 246 2 0x010C (mkTestSitNewSms 0x00 0x00)
  let b2 ← inspectSitFrame 246 2 0x0D1E (mkTestAimsNewSms 0x00 0x08)
  let b3 ← inspectSitFrame 246 2 0x4601 (ByteArray.mk #[0, 0, 0, 0])
  let b4 ← inspectSitFrame 246 2 0x4602 (ByteArray.mk #[0, 0, 0, 0])
  let b5 ← inspectSitFrame 241 1 0x0902 (ByteArray.mk #[])
  let b6 ← inspectSitFrame 197 2 0x0600 (ByteArray.mk #[])
  let b7 ← inspectSitFrame 246 1 0x0402 (ByteArray.mk #[0, 0])
  let b8 ← inspectSitFrame 246 1 0x0501 (ByteArray.mk #[0])
  let b9 ← inspectSitFrame 129 2 0x1115 (ByteArray.mk #[0, 0])
  let b9b ← inspectSitFrame 129 2 0x0303 (ByteArray.mk #[0x02, 0x00, 0xD0, 0x10])
  let b10 ← inspectSitFrame 136 2 0x4607 (ByteArray.mk #[0, 0])
  let b10b ← inspectSitFrame 91 2 0x010C (mkTestSitNewSms 0x40 0xF6)
  let b10c ← inspectSitFrame 93 2 0x4607 (ByteArray.mk #[0x01])
  let b11 ← inspectSitFrame 246 2 0x0306 (ByteArray.mk #[])
  let bStk1 ← inspectSitFrame 245 2 0x0303 (mkTestStkPrefixed 0x01)
  let bStk2 ← inspectSitFrame 245 2 0x0303 (mkTestStkPrefixed 0x03)
  let bStk3 ← inspectSitFrame 245 2 0x0303 (mkTestStkPrefixed 0x25)
  let bStk4 ← inspectSitFrame 245 2 0x0303 (mkTestStkRaw 0x26)
  let bTrunc ← inspectSitFrame 246 2 0x010C (ByteArray.mk #[0x00, 0xFF, 0x91])
  let benignOk := b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0 && b5 == 0 && b6 == 0 &&
    b7 == 0 && b8 == 0 && b9 == 0 && b9b == 0 && b10 == 0 && b10b == 0 && b10c == 0 && b11 == 0 &&
    bStk1 == 0 && bStk2 == 0 && bStk3 == 0 && bStk4 == 0 &&
    bTrunc == 0 && (← alertCountRef.get) == 0 && !(← hardLockedRef.get)

  -- 2. Kinds 3..7 under strictKill = true MUST return actionHardKill (2) and engage hardLocked
  let t3 ← inspectSitFrame 41 2 0x0902 (ByteArray.mk #[])
  let lockAfter3 ← isHardLocked
  clearHardLock
  let lockCleared ← isHardLocked
  let t3r ← inspectSitFrame 21 2 0x0902 (ByteArray.mk #[])
  clearHardLock
  let t3d ← inspectSitFrame 81 2 0x0902 (ByteArray.mk #[])
  clearHardLock
  let t3l ← inspectSitFrame 82 2 0x0902 (ByteArray.mk #[])
  clearHardLock
  let t3t ← inspectSitFrame 137 2 0x0902 (ByteArray.mk #[])
  clearHardLock
  let t3g ← inspectSitFrame 239 2 0x0902 (ByteArray.mk #[])
  clearHardLock
  let t4a ← inspectSitFrame 246 2 0x010C (mkTestSitNewSms 0x40 0x00)
  clearHardLock
  let t4b ← inspectSitFrame 246 2 0x0D1E (mkTestAimsNewSms 0x00 0xF0)
  clearHardLock
  let t5a ← inspectSitFrame 246 2 0x010C (mkTestSitNewSms 0x7F 0x00)
  clearHardLock
  let t5b ← inspectSitFrame 246 2 0x0D1E (mkTestAimsNewSms 0x00 0xF6)
  clearHardLock
  let t6 ← inspectSitFrame 246 2 0x0303 (ByteArray.mk #[0x02, 0x00, 0xD0, 0x10])
  clearHardLock
  let t6Call ← inspectSitFrame 245 2 0x0303 (mkTestStkPrefixed 0x10)
  clearHardLock
  let t6Sms ← inspectSitFrame 245 2 0x0303 (mkTestStkPrefixed 0x13)
  clearHardLock
  let t6Bip ← inspectSitFrame 245 2 0x0303 (mkTestStkRaw 0x40)
  clearHardLock
  let t7 ← inspectSitFrame 246 2 0x4607 (ByteArray.mk #[0x01])
  clearHardLock
  let strictOk := t3 == 2 && lockAfter3 && !lockCleared &&
    t3r == 2 && t3d == 2 && t3l == 2 && t3t == 2 && t3g == 2 &&
    t4a == 2 && t4b == 2 && t5a == 2 && t5b == 2 && t6 == 2 &&
    t6Call == 2 && t6Sms == 2 && t6Bip == 2 && t7 == 2

  -- 3. Non-strict policy: kinds 3..7 drop+alert (1) without hard-lock; kinds 1..2 ALWAYS hard-kill (2)!
  strictKillRef.set false
  let ns3 ← inspectSitFrame 235 2 0x0902 (ByteArray.mk #[])
  let nsLock := !(← isHardLocked)
  let hw1Act := decideAction kindS2mpuDmaFault false
  let hw2Act := decideAction kindShmemClobber false
  let nonStrictOk := ns3 == 1 && nsLock && hw1Act == 2 && hw2Act == 2

  -- 4. Hardware tripwire synthetic record + ring wraparound (>8 events keeps newest 8 = 192 B)
  recordTripwire kindS2mpuDmaFault actionHardKill 0 0x00200001 0x80080000
  recordTripwire kindShmemClobber actionHardKill 0 0x5110CA4A (ModemPcie.modemIpcShmemBase + ModemPcie.shmemCanaryOff0)
  let packed ← packRingBytes
  let unpacked := unpackEvents packed
  let lastEvOk :=
    if h : unpacked.size > 0 then
      let last := unpacked[unpacked.size - 1]
      last.kind == kindShmemClobber && last.action == actionHardKill
    else false
  let ringOk := packed.size == maxRingBytes && unpacked.size == maxRingEvents && lastEvOk

  -- 5. UI status, nvDirty tracking, zero-PII formatStatus, and QEMU hardware poll safety
  let (uiCnt, uiLocked, uiStrict, uiLast, uiTag) ← getUiStatus
  let uiOk := uiCnt > 0 && uiLocked && !uiStrict && uiLast == kindShmemClobber && uiTag == "SHMEM"
  let dirty1 ← takeNvDirty
  let dirty2 ← takeNvDirty
  let dirtyOk := dirty1 && !dirty2
  let statusStr ← formatStatus
  let fmtOk := statusStr.length >= 20
  let qemuPollOk := !(← pollHardwareTripwire true true)

  -- Restore exact live state
  strictKillRef.set svStrict
  hardLockedRef.set svLocked
  alertCountRef.set svCnt
  lastKindRef.set svLk
  lastMetaRef.set svMeta
  ringRef.set svRing
  nvDirtyRef.set svDirty
  bootSeqRef.set svBoot

  return benignOk && strictOk && nonStrictOk && ringOk && uiOk && dirtyOk && fmtOk && qemuPollOk

end ModemCanary

end SiloEl2
