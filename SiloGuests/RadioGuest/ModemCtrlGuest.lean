import SiloPlatform.Types
import RadioGuest.ModemFsGuest

/-! Pure-Lean 4 EL1 ModemDriverGuest (`Exynos 5400` Link/UDL/SIT/PKTPROC).

    - Ported/adapted from `SiloEl2.Modem` for isolated EL1 guest execution.
    - Reads `modem_a` TOC & firmware slices via `HVC_BLK_READ = 0x0203`.
    - Rings PCIe0 doorbells via `HVC_DOORBELL = 0x0204` (`devId = 0`).
    - Operates inside S2MPU-caged `[0x84200000, 0x84400000)` + `0xE8000000..` arenas.
    - Bridges IPv4/L2 Ethernet frames with `NetGuest` over Stage-2 SPSC L2 rings. -/

namespace RadioGuest

namespace ModemCtrlGuest

open ModemFsGuest

def modemDmaBaseDefault   : UInt64 := 0x84200000
def modemShmemGb3Default  : UInt64 := 0xE8000000
def modemPktprocUlDefault : UInt64 := 0xE9C00000
def modemIpcShmemDefault  : UInt64 := 0xEA400000
def dbDevModemPcie0       : UInt64 := 0

-- Arena-relative offsets inside [arenaBase, arenaBase + 0x200000)
def offUdlFrame    : UInt64 := 0x080000 -- 64 KiB UDL / FMT scratch
def offBlkStage    : UInt64 := 0x090000 -- 64 KiB HVC_BLK_READ TOC/FW staging
def offTocBuf      : UInt64 := 0x0A0000 -- 4 KiB TOC buffer

-- Exynos 5400 SHMEM_IPC offsets
def shmemFmtHtOff         : UInt64 := 0x0008
def shmemRawHtOff         : UInt64 := 0x0018
def shmemFmtTxBaseOff     : UInt64 := 0x1000
def shmemFmtRxBaseOff     : UInt64 := 0x2000
def shmemFmtQSize         : UInt64 := 0x1000
def shmemRawTxBaseOff     : UInt64 := 0x3000
def shmemRawRxBaseOff     : UInt64 := 0x13000
def shmemRawTxQSize       : UInt64 := 0x10000
def shmemRawRxQSize       : UInt64 := 0x10000

def exynosFmtCh0          : UInt8  := 245
def exynosFmtCh1          : UInt8  := 246
def exynosBootCh          : UInt8  := 241
def exynosPdpChBase       : UInt8  := 180

def sitMsgTypeReq         : UInt8  := 0x00
def sitMsgTypeRsp         : UInt8  := 0x01
def sitMsgTypeInd         : UInt8  := 0x02

def sitGetSimStatus       : UInt16 := 0x0200
def sitSetUiccSub         : UInt16 := 0x0249
def sitSetupDataCall      : UInt16 := 0x0600
def sitGetDataCallList    : UInt16 := 0x0602
def sitSetIaApn           : UInt16 := 0x0603
def sitSetMobileData      : UInt16 := 0x0625
def sitGetPsRegState      : UInt16 := 0x0701
def sitGetSignal          : UInt16 := 0x0704
def sitSetPsService       : UInt16 := 0x0710
def sitSetAllowedNtw      : UInt16 := 0x074F
def sitSetRadioPower      : UInt16 := 0x0800

abbrev SimStatus := UInt8
def simUnknown   : SimStatus := 0
def simNoSim     : SimStatus := 1
def simEseReady  : SimStatus := 2
def simPinLocked : SimStatus := 3
def simReady     : SimStatus := 4

structure TocEntry where
  name  : String := ""
  bOff  : UInt32 := 0
  mOff  : UInt32 := 0
  size  : UInt32 := 0
  crc   : UInt32 := 0
  deriving Inhabited

structure ModemToc where
  valid    : Bool   := false
  bootOff  : UInt32 := 0
  bootSize : UInt32 := 0
  pspOff   : UInt32 := 0
  pspSize  : UInt32 := 0
  mainOff  : UInt32 := 0
  mainSize : UInt32 := 0
  entries  : List TocEntry := []
  deriving Inhabited

structure ModemGuestState where
  arenaBase     : UInt64 := modemDmaBaseDefault
  shmemGb3Base  : UInt64 := modemShmemGb3Default
  pktprocUlBase : UInt64 := modemPktprocUlDefault
  ipcShmemBase  : UInt64 := modemIpcShmemDefault
  sharedBase    : UInt64 := 0
  rawTxQSize    : UInt32 := 0x1FD000
  rawRxQSize    : UInt32 := 0x200000
  rawRxBaseOff  : UInt64 := 0x200000
  cellEn        : Bool := false
  pcieUp        : Bool := false
  fwStage       : UInt8 := 0
  simStatus     : SimStatus := simUnknown
  up            : Bool := false
  cid           : UInt8 := 1
  ipv4Be        : UInt32 := 0
  dnsBe         : UInt32 := 0
  udlFrameSeq   : UInt16 := 0
  udlChSeq      : UInt8 := 0
  fmtFrameSeq   : UInt16 := 0
  fmtChSeq      : UInt8 := 0
  dlDone0       : UInt32 := 0
  dlDone1       : UInt32 := 0
  dlDone2       : UInt32 := 0
  dlDone3       : UInt32 := 0
  txPkts        : UInt32 := 0
  rxPkts        : UInt32 := 0
  deriving Inhabited

initialize modemGuestRef : IO.Ref ModemGuestState ← IO.mkRef {}

/-! ## 1. Pure Exynos `0xABCD` Link, `RCM` `SIT` & `PKTPROC` IPv4<->Eth Codec -/

private def extractBytes (b : @& ByteArray) (start stop : Nat) : ByteArray := Id.run do
  let s := if start < b.size then start else b.size
  let e := if stop <= b.size then stop else b.size
  if e <= s then return ByteArray.emptyWithCapacity 0
  let mut out := ByteArray.emptyWithCapacity (e - s)
  for i in [s:e] do
    out := out.push (if h : i < b.size then b[i] else 0)
  return out

private def pushLe16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

private def pushLe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

def readLe16At (b : @& ByteArray) (off : Nat) : UInt16 :=
  if h : off + 1 < b.size then b[off].toUInt16 ||| ((b[off + 1]).toUInt16 <<< 8) else 0

def readLe32At (b : @& ByteArray) (off : Nat) : UInt32 :=
  if h : off + 3 < b.size then
    b[off].toUInt32 ||| ((b[off + 1]).toUInt32 <<< 8) |||
    ((b[off + 2]).toUInt32 <<< 16) ||| ((b[off + 3]).toUInt32 <<< 24)
  else 0

def readBe32At (b : @& ByteArray) (off : Nat) : UInt32 :=
  if h : off + 3 < b.size then
    ((b[off]).toUInt32 <<< 24) ||| ((b[off + 1]).toUInt32 <<< 16) |||
    ((b[off + 2]).toUInt32 <<< 8) ||| (b[off + 3]).toUInt32
  else 0

@[inline] def exynosPad8 (len : UInt32) : UInt32 :=
  let r := len &&& 7
  if r == 0 then 0 else 8 - r

@[inline] def circSpace (qsize head tail : UInt32) : UInt32 :=
  if qsize == 0 || head >= qsize || tail >= qsize then 0
  else
    let used := if head >= tail then head - tail else (qsize - tail) + head
    if used + 1 >= qsize then 0 else qsize - used - 1

@[inline] def circUsage (qsize head tail : UInt32) : UInt32 :=
  if qsize == 0 || head >= qsize || tail >= qsize then 0
  else if head >= tail then head - tail
  else (qsize - tail) + head

@[inline] def circAdvance (qsize ptr delta : UInt32) : UInt32 :=
  if qsize == 0 || ptr >= qsize || delta >= qsize then 0
  else
    let s := ptr + delta
    if s >= qsize then s - qsize else s

@[inline] def udlCmdPair (opKind stageId isBoot : UInt32) : UInt64 :=
  let s4 := (stageId <<< 4) &&& 0xFFFFFFFF
  if opKind == 0 then
    let req := if stageId == 0xF then 0xA400 else 0xA100 ||| (s4 &&& 0xFFF0)
    let exp := if stageId == 0xF then 0xC400 else 0xC100 ||| (s4 &&& 0xFFF0)
    (exp.toUInt64 <<< 32) ||| req.toUInt64
  else if opKind == 1 then
    let req := 0xA10B ||| (s4 &&& 0xFFF0)
    let exp := 0xC10B ||| (s4 &&& 0xFFF0)
    (exp.toUInt64 <<< 32) ||| req.toUInt64
  else if opKind == 2 then
    let req := 0xA301 ||| (s4 &&& 0xFFF0)
    let exp := 0xC300 ||| (s4 &&& 0xFFF0)
    (exp.toUInt64 <<< 32) ||| req.toUInt64
  else if opKind == 3 then
    let req := if isBoot != 0 then 0xA00B ||| (s4 &&& 0x5FF0) else 0xA10D ||| (s4 &&& 0x5EF0)
    let exp := if isBoot != 0 then 0xC00B ||| (s4 &&& 0x3FF0) else 0xC10D ||| (s4 &&& 0x3EF0)
    (exp.toUInt64 <<< 32) ||| req.toUInt64
  else 0

def buildExynosSitReq (ch : UInt8) (fseq : UInt16) (cseq : UInt8)
    (msgId : UInt16) (token : UInt32) (payload : @& ByteArray) : ByteArray := Id.run do
  let rcmLen : UInt16 := (12 + payload.size).toUInt16
  let flen : UInt16 := (24 + payload.size).toUInt16
  let mut out := ByteArray.emptyWithCapacity flen.toNat
  out := pushLe16 out 0xABCD
  out := pushLe16 out fseq
  out := pushLe16 out 0xC000
  out := pushLe16 out flen
  out := (((out.push ch).push cseq).push 0).push 0
  out := (out.push sitMsgTypeReq).push 0
  out := pushLe16 out msgId
  out := pushLe16 out rcmLen
  out := pushLe32 out token
  out := (out.push 0).push 0
  for h : i in [:payload.size] do
    out := out.push payload[i]
  return out

def buildExynosLinkFrame (ch : UInt8) (fseq : UInt16) (cseq : UInt8) (payload : @& ByteArray) : ByteArray := Id.run do
  let flen : UInt16 := (12 + payload.size).toUInt16
  let mut out := ByteArray.emptyWithCapacity flen.toNat
  out := pushLe16 out 0xABCD
  out := pushLe16 out fseq
  out := pushLe16 out 0xC000
  out := pushLe16 out flen
  out := (((out.push ch).push cseq).push 0).push 0
  for h : i in [:payload.size] do
    out := out.push payload[i]
  return out

def parseExynosLinkFrame (frame : @& ByteArray) : Option (UInt8 × ByteArray) :=
  if frame.size < 12 then none
  else
    let sync := readLe16At frame 0
    let flen := readLe16At frame 6
    if sync != 0xABCD || flen.toNat < 12 || flen.toNat > frame.size then none
    else some (frame.get! 8, extractBytes frame 12 flen.toNat)

def parseExynosRcmResp (rcm : @& ByteArray) : Option (UInt16 × UInt16 × UInt32 × UInt8 × ByteArray) :=
  if rcm.size < 12 then none
  else
    let rtype  := rcm.get! 0
    let msgId  := readLe16At rcm 2
    let rcmLen := readLe16At rcm 4
    let token  := readLe32At rcm 6
    let err    := rcm.get! 10
    if rcmLen.toNat < 12 || rcmLen.toNat > rcm.size then none
    else if rtype != sitMsgTypeRsp then none
    else some (msgId, rcmLen, token, err, extractBytes rcm 12 rcmLen.toNat)

def parseSitSimStatusRsp (sitPayload : @& ByteArray) : SimStatus :=
  if sitPayload.size < 3 then simUnknown
  else
    let rawCs := sitPayload.get! 0
    let numApps := sitPayload.get! 2
    let cardState : UInt8 := if rawCs == 3 then 1 else rawCs
    let effApps : UInt8 := if rawCs == 3 then 0 else numApps
    if cardState == 0 || cardState == 2 then simNoSim
    else if (cardState == 1 || cardState == 4) && effApps >= 1 && sitPayload.size >= 66 then
      let appState := sitPayload.get! 4
      let pin1St   := sitPayload.get! 60
      if appState == 5 || pin1St == 3 || pin1St == 2 then simReady
      else if appState == 2 || pin1St == 1 || pin1St == 4 then simPinLocked
      else simReady
    else if cardState == 1 || cardState == 4 then
      if effApps == 0 then simNoSim else simReady
    else simUnknown

def parseSitDataCallRsp (p : @& ByteArray) : Option (UInt8 × UInt32 × UInt32) :=
  if p.size < 67 then none
  else
    let status  := readLe16At p 0
    let cid     := p.get! 2
    let pdpType := p.get! 4
    let ipBe    := readBe32At p 5
    let dnsType := p.get! 25
    let dnsRaw  := if dnsType == 1 || dnsType == 3 then readBe32At p 26 else 0
    let dnsBe   := if dnsRaw != 0 then dnsRaw else 0x01010101
    if status != 0 || (pdpType != 1 && pdpType != 3) || ipBe == 0 then none
    else some (cid, ipBe, dnsBe)

def rmnetStripEthToIpv4 (eth : @& ByteArray) : Option ByteArray :=
  if eth.size < 34 then none
  else if eth.get! 12 != 0x08 || eth.get! 13 != 0x00 then none
  else if (eth.get! 14 &&& 0xF0) != 0x40 then none
  else
    let ipTot := ((eth.get! 16).toNat <<< 8) ||| (eth.get! 17).toNat
    if ipTot < 20 || ipTot > 1500 || 14 + ipTot > eth.size then none
    else some (extractBytes eth 14 (14 + ipTot))

def rmnetWrapIpv4ToEth (ipv4 : @& ByteArray) (dstMacHi dstMacLo srcMacHi srcMacLo : UInt32) : Option ByteArray :=
  if ipv4.size < 20 || ipv4.size > 1500 then none
  else if (ipv4.get! 0 &&& 0xF0) != 0x40 then none
  else Id.run do
    let mut out := ByteArray.emptyWithCapacity (14 + ipv4.size)
    out := (out.push (dstMacHi >>> 8).toUInt8).push dstMacHi.toUInt8
    out := (out.push (dstMacLo >>> 24).toUInt8).push (dstMacLo >>> 16).toUInt8
    out := (out.push (dstMacLo >>> 8).toUInt8).push dstMacLo.toUInt8
    out := (out.push (srcMacHi >>> 8).toUInt8).push srcMacHi.toUInt8
    out := (out.push (srcMacLo >>> 24).toUInt8).push (srcMacLo >>> 16).toUInt8
    out := (out.push (srcMacLo >>> 8).toUInt8).push srcMacLo.toUInt8
    out := (out.push 0x08).push 0x00
    for h : i in [:ipv4.size] do
      out := out.push ipv4[i]
    return some out

/-! ## 2. Samsung `modem_a` TOC Parser via `HVC_BLK_READ` (`0x0203`) -/

private def readAsciiName (pa : UInt64) (maxBytes : Nat) : BaseIO String := do
  let mut out : List Char := []
  for i in [:maxBytes] do
    let b ← rd8 (pa + i.toUInt64)
    if b == 0 then break
    out := Char.ofNat b.toNat :: out
  return String.ofList out.reverse

def parseModemTocFromBlk (lba : UInt64) : BaseIO ModemToc := do
  let st ← modemGuestRef.get
  let tocBufPa := st.arenaBase + offTocBuf
  memzero tocBufPa 4096
  let got ← hvcBlkRead lba 1 tocBufPa
  if got == 0 then return {}
  dcacheCivac tocBufPa 512
  let mut toc : ModemToc := {}
  let mut sawToc := false
  let mut ents : List TocEntry := []
  for i in [:16] do
    let entPa := tocBufPa + i.toUInt64 * 32
    let nm ← readAsciiName entPa 12
    let eOff  ← rd32LeMem (entPa + 12)
    let eMOff ← rd32LeMem (entPa + 16)
    let eSize ← rd32LeMem (entPa + 20)
    let eCrc  ← rd32LeMem (entPa + 24)
    if nm != "" then
      ents := { name := nm, bOff := eOff, mOff := eMOff, size := eSize, crc := eCrc } :: ents
    if nm == "TOC" then sawToc := true
    else if nm == "BOOT" then toc := { toc with bootOff := eOff, bootSize := eSize }
    else if nm == "PSP"  then toc := { toc with pspOff  := eOff, pspSize  := eSize }
    else if nm == "MAIN" then toc := { toc with mainOff := eOff, mainSize := eSize }
  return { toc with valid := sawToc && toc.bootSize > 0, entries := ents.reverse }

/-! ## 3. Circular `SHMEM_IPC` (`UDL`/`FMT`/`RAW_RXQ`) & `PKTPROC` UL/DL + `HVC_DOORBELL` -/

private def ringCopyOut (qBase : UInt64) (qSize tail : UInt32) (dstPa : UInt64) (len : UInt32) : BaseIO Unit := do
  let mut first := qSize - tail
  if first > len then first := len
  let second := len - first
  dcacheCivac (qBase + tail.toUInt64) first.toUInt64
  memmove dstPa (qBase + tail.toUInt64) first.toUInt64
  if second > 0 then
    dcacheCivac qBase second.toUInt64
    memmove (dstPa + first.toUInt64) qBase second.toUInt64

private def ringCopyIn (qBase : UInt64) (qSize head : UInt32) (srcPa : UInt64) (len : UInt32) : BaseIO Unit := do
  let mut first := qSize - head
  if first > len then first := len
  let second := len - first
  memmove (qBase + head.toUInt64) srcPa first.toUInt64
  dcacheClean (qBase + head.toUInt64) first.toUInt64
  if second > 0 then
    memmove qBase (srcPa + first.toUInt64) second.toUInt64
    dcacheClean qBase second.toUInt64

def fmtTxSitReq (ch : UInt8) (msgId : UInt16) (token : UInt32) (payload : @& ByteArray) : BaseIO Bool := do
  let st ← modemGuestRef.get
  let fseq := st.fmtFrameSeq + 1
  let cseq := st.fmtChSeq + 1
  modemGuestRef.set { st with fmtFrameSeq := fseq, fmtChSeq := cseq }
  let frm := buildExynosSitReq ch fseq cseq msgId token payload
  let pad := exynosPad8 frm.size.toUInt32
  let total := frm.size.toUInt32 + pad
  let udlPa := st.arenaBase + offUdlFrame
  writeBytes udlPa frm 0 frm.size.toUInt32
  if pad > 0 then memzero (udlPa + frm.size.toUInt64) pad.toUInt64
  let qSz := shmemFmtQSize.toUInt32
  let htPa := st.ipcShmemBase + shmemFmtHtOff
  dcacheCivac st.ipcShmemBase 64
  let txH ← rd32LeMem htPa
  let txT ← rd32LeMem (htPa + 4)
  if circSpace qSz txH txT < total then return false
  ringCopyIn (st.ipcShmemBase + shmemFmtTxBaseOff) qSz txH udlPa total
  wr32LeMem htPa (circAdvance qSz txH total)
  dcacheCivac st.ipcShmemBase 64
  let _ ← hvcDoorbell dbDevModemPcie0 0 0x00010000
  return true

def fmtRxPollOnce : BaseIO (Option (UInt16 × UInt16 × UInt32 × UInt8 × ByteArray)) := do
  let st ← modemGuestRef.get
  let qSz := shmemFmtQSize.toUInt32
  let htPa := st.ipcShmemBase + shmemFmtHtOff + 8
  let qBase := st.ipcShmemBase + shmemFmtRxBaseOff
  dcacheCivac st.ipcShmemBase 64
  let rxH ← rd32LeMem htPa
  let rxT ← rd32LeMem (htPa + 4)
  let usage := circUsage qSz rxH rxT
  if usage < 12 then return none
  let rxBufPa := st.arenaBase + offUdlFrame + 0x8000
  ringCopyOut qBase qSz rxT rxBufPa 12
  let sync := ← rd16LeMem rxBufPa
  let flen := (← rd16LeMem (rxBufPa + 6)).toUInt32
  if sync != 0xABCD || flen < 12 || flen > 4096 then return none
  let tot := flen + exynosPad8 flen
  if usage < tot then return none
  ringCopyOut qBase qSz rxT rxBufPa flen
  wr32LeMem (htPa + 4) (circAdvance qSz rxT tot)
  dcacheCivac st.ipcShmemBase 64
  let rcmBytes ← readBytes (rxBufPa + 12) (flen - 12)
  return parseExynosRcmResp rcmBytes

def initPktprocUl (preserveCpHdr : Bool) : BaseIO Unit := do
  let st ← modemGuestRef.get
  let ulInfoPa := st.pktprocUlBase
  if !preserveCpHdr then
    memzero ulInfoPa 0x1000
    memzero (ulInfoPa + 0x1000) 0x14A00
    wr32LeMem (ulInfoPa + 0) 2
    wr32LeMem (ulInfoPa + 4) 0
  else
    dcacheCivac ulInfoPa 0x1000
    let w0 ← rd32LeMem ulInfoPa
    wr32LeMem ulInfoPa ((w0 &&& 0xFFFFFFF0) ||| 2)
  wr32LeMem (ulInfoPa + 8)  0x21C01000
  wr32LeMem (ulInfoPa + 12) 1760
  wr32LeMem (ulInfoPa + 16) 0x21C90000
  wr32LeMem (ulInfoPa + 20) 0
  wr32LeMem (ulInfoPa + 24) 0
  wr32LeMem (ulInfoPa + 28) 0x21C0EC00
  wr32LeMem (ulInfoPa + 32) 880
  wr32LeMem (ulInfoPa + 36) 0x21E48000
  wr32LeMem (ulInfoPa + 40) 0
  wr32LeMem (ulInfoPa + 44) 0
  dcacheClean ulInfoPa (if preserveCpHdr then 0x1000 else 0x15A00)

def rmnetTxIpPacket (ipv4 : @& ByteArray) : BaseIO Bool := do
  if ipv4.size < 20 || ipv4.size > 1500 then return false
  let st ← modemGuestRef.get
  if !st.cellEn || !st.pcieUp || st.fwStage < 3 || !st.up || st.simStatus != simReady then
    return false
  let ipcMagic ← rd32LeMem st.ipcShmemBase
  if ipcMagic != 0x000000AA then return false
  let chId : UInt32 := exynosPdpChBase.toUInt32 + st.cid.toUInt32
  let qIdx : UInt32 := if ipv4.size <= 948 then 0 else 1
  let ulInfoPa := st.pktprocUlBase
  dcacheCivac ulInfoPa 0x1000
  let info0 ← rd32LeMem ulInfoPa
  let endOwner := (info0 >>> 24) &&& 1
  let qBase : UInt64 := if qIdx == 0 then 2 else 7
  let numDesc ← rd32LeMem (ulInfoPa + (qBase + 1) * 4)
  let fore    ← rd32LeMem (ulInfoPa + (qBase + 3) * 4)
  let rear    ← rd32LeMem (ulInfoPa + (qBase + 4) * 4)
  let expNd : UInt32 := if qIdx == 0 then 1760 else 880
  if numDesc != expNd || fore >= numDesc || rear >= numDesc then return false
  let nextFore := (fore + 1) % numDesc
  if nextFore == rear then return false
  let slotSz : UInt64 := if qIdx == 0 then 1024 else 2048
  let buffBaseAp : UInt64 := ulInfoPa + (if qIdx == 0 then 0x00090000 else 0x00248000)
  let buffAp := buffBaseAp + fore.toUInt64 * slotSz
  let buffCp : UInt32 := (if qIdx == 0 then 0x21C90000 else 0x21E48000) + fore * slotSz.toUInt32
  let plen := ipv4.size.toUInt32
  writeBytes buffAp ipv4 0 plen
  memzero (buffAp + plen.toUInt64) 76
  let bCbase := buffAp &&& (~~~(63 : UInt64))
  let bCend := (buffAp + plen.toUInt64 + 76 + 63) &&& (~~~(63 : UInt64))
  dcacheClean bCbase (bCend - bCbase)
  let descBaseAp : UInt64 := ulInfoPa + (if qIdx == 0 then 0x1000 else 0xEC00)
  let descAp := descBaseAp + fore.toUInt64 * 32
  let w0 := (plen + 76) &&& 0xFFFFF
  let w4 : UInt32 := if endOwner == 0 then 1 else 0
  let w5 : UInt32 := (chId &&& 0xFF) <<< 8
  wr32LeMem (descAp + 0) w0
  wr32LeMem (descAp + 4) w0
  wr32LeMem (descAp + 8) buffCp
  wr32LeMem (descAp + 12) 0
  wr32LeMem (descAp + 16) w4
  wr32LeMem (descAp + 20) w5
  wr32LeMem (descAp + 24) 0
  wr32LeMem (descAp + 28) 0
  dcacheClean (descAp &&& (~~~(63 : UInt64))) 64
  wr32LeMem (ulInfoPa + (qBase + 3) * 4) nextFore
  dcacheClean ulInfoPa 0x1000
  wr32LeMem (st.ipcShmemBase + 0x0800) 0x0081
  dcacheCivac (st.ipcShmemBase + 0x0800) 64
  let _ ← hvcDoorbell dbDevModemPcie0 0 0x00010000
  modemGuestRef.set { st with txPkts := st.txPkts + 1 }
  return true

def rmnetPollRxIpPacket : BaseIO (Option ByteArray) := do
  let st ← modemGuestRef.get
  if !st.cellEn || !st.pcieUp || st.fwStage < 3 || !st.up || st.simStatus != simReady then
    return none
  let htPa := st.ipcShmemBase + shmemRawHtOff + 8
  dcacheCivac st.ipcShmemBase 64
  let head ← rd32LeMem htPa
  let tail ← rd32LeMem (htPa + 4)
  if head == tail then return none
  let qSz := st.rawRxQSize
  let qBase := st.ipcShmemBase + st.rawRxBaseOff
  let usage := circUsage qSz head tail
  if usage < 12 then return none
  let udlPa := st.arenaBase + offUdlFrame
  ringCopyOut qBase qSz tail udlPa 12
  let sync ← rd16LeMem udlPa
  let flen := (← rd16LeMem (udlPa + 6)).toUInt32
  if sync != 0xABCD || flen < 12 || flen > 1600 then return none
  let tot := flen + exynosPad8 flen
  if usage < tot then return none
  ringCopyOut qBase qSz tail udlPa flen
  wr32LeMem (htPa + 4) (circAdvance qSz tail tot)
  dcacheCivac st.ipcShmemBase 64
  let ch ← rd8 (udlPa + 8)
  if ch >= 180 && flen >= 32 then
    let pkt ← readBytes (udlPa + 12) (flen - 12)
    if (pkt.get! 0 &&& 0xF0) == 0x40 then
      modemGuestRef.set { st with rxPkts := st.rxPkts + 1 }
      return some pkt
  return none

/-- Bridges `NetGuest` Stage-2 SPSC L2 rings <-> `rmnet0` (`PKTPROC` UL + `RAW_RXQ` DL). -/
def pumpModemL2BridgeOnce : BaseIO (UInt32 × UInt32) := do
  let st ← modemGuestRef.get
  if st.sharedBase == 0 then return (0, 0)
  let mut txCnt : UInt32 := 0
  let mut rxCnt : UInt32 := 0
  for _ in [:8] do
    let eth ← l2RxPop st.sharedBase
    if eth.size == 0 then break
    match rmnetStripEthToIpv4 eth with
    | some ip4 =>
      if ← rmnetTxIpPacket ip4 then txCnt := txCnt + 1
    | none => pure ()
  for _ in [:8] do
    match ← rmnetPollRxIpPacket with
    | none => break
    | some ip4 =>
      match rmnetWrapIpv4ToEth ip4 0x0200 0x00000001 0x0200 0x00000002 with
      | some eth =>
        if (← l2TxPush st.sharedBase eth) != 0 then rxCnt := rxCnt + 1
      | none => pure ()
  if rxCnt > 0 then
    let _ ← hvcIpcNotify 1 2 rxCnt.toUInt64
  return (txCnt, rxCnt)

/-! ## 4. Pure Host KATs & Freestanding EL1 Self-Test (`selfTestModemGuest`) -/

def runModemPureKat : Bool := Id.run do
  let sitReq := buildExynosSitReq exynosFmtCh1 1 1 sitGetSimStatus 7 (ByteArray.emptyWithCapacity 0)
  let exOk := match parseExynosLinkFrame sitReq with
    | some (ch, pay) =>
      ch == exynosFmtCh1 && pay.size == 12 && readLe16At pay 2 == sitGetSimStatus && readLe32At pay 6 == 7
    | none => false
  let mut simReadyPay := ByteArray.emptyWithCapacity 66
  for _ in [:66] do simReadyPay := simReadyPay.push 0
  simReadyPay := (simReadyPay.set! 0 1).set! 2 2 |>.set! 4 5 |>.set! 60 3
  let simOk := parseSitSimStatusRsp (ByteArray.mk #[0, 0, 0]) == simNoSim &&
               parseSitSimStatusRsp simReadyPay == simReady
  let mut dcPay := ByteArray.emptyWithCapacity 67
  for _ in [:67] do dcPay := dcPay.push 0
  dcPay := (dcPay.set! 2 17).set! 3 1 |>.set! 4 1
    |>.set! 5 10 |>.set! 6 20 |>.set! 7 30 |>.set! 8 40
    |>.set! 25 1 |>.set! 26 8 |>.set! 27 8 |>.set! 28 8 |>.set! 29 8
  let dcOk := match parseSitDataCallRsp dcPay with
    | some (cid, ipBe, dnsBe) => cid == 17 && ipBe == 0x0A141E28 && dnsBe == 0x08080808
    | none => false
  let udlOk := udlCmdPair 0 3 0 == 0xC1300000A130 && udlCmdPair 1 3 0 == 0xC13B0000A13B &&
               udlCmdPair 2 3 0 == 0xC3300000A331 && udlCmdPair 3 1 1 == 0xC01B0000A01B &&
               udlCmdPair 0 15 0 == 0xC4000000A400
  let mut fakeIp := ByteArray.emptyWithCapacity 20
  for _ in [:20] do fakeIp := fakeIp.push 0
  fakeIp := (fakeIp.set! 0 0x45).set! 3 20 |>.set! 8 64 |>.set! 9 17
    |>.set! 12 10 |>.set! 15 2 |>.set! 16 1 |>.set! 17 1 |>.set! 18 1 |>.set! 19 1
  let bridgeOk := match rmnetWrapIpv4ToEth fakeIp 0x0200 0x00000001 0x0200 0x00000002 with
    | some eth =>
      match rmnetStripEthToIpv4 eth with
      | some ip2 => ip2.size == 20 && ip2.get! 0 == 0x45 && ip2.get! 19 == 1
      | none => false
    | none => false
  exOk && simOk && dcOk && udlOk && bridgeOk

def selfTestModemGuest (sharedBase guestBase guestLimit : UInt64) : BaseIO Bool := do
  let guestSpan := if guestLimit > guestBase then guestLimit - guestBase else 0
  -- Allocate a 4 MiB test arena inside [guestBase, guestLimit) if available
  let arenaBase :=
    if guestBase != 0 && guestSpan >= 0x00600000 then guestBase + 0x00200000
    else modemDmaBaseDefault
  -- Sub-regions inside arenaBase..arenaBase+0x400000 for QEMU self-test
  let ipcBase  := arenaBase + 0x120000 -- 192 KiB SHMEM_IPC test
  let pktUl    := arenaBase + 0x150000 -- 2.5 MiB? keep compact: +0x150000
  let gb3Base  := arenaBase + 0x200000
  let workGz   := arenaBase + 0x0D0000
  let f2fsDisk := arenaBase + 0x0E0000 -- 64 KiB synthetic F2FS + TOC block
  memzero arenaBase 0x220000
  ModemFsGuest.setArenaBase arenaBase
  modemGuestRef.set {
    arenaBase := arenaBase
    shmemGb3Base := gb3Base
    pktprocUlBase := pktUl
    ipcShmemBase := ipcBase
    sharedBase := sharedBase
    rawTxQSize := 0x10000
    rawRxQSize := 0x10000
    rawRxBaseOff := 0x13000
    cellEn := true
    pcieUp := true
    fwStage := 4
    simStatus := simReady
    up := true
    cid := 1
  }

  -- 1. Pure KATs (SIT/FMT/UDL/PKTPROC IPv4<->Eth)
  let pureOk := runModemPureKat

  -- 2. Synthetic F2FS + gunzipMem via HVC_BLK_READ
  populateSyntheticF2fsImage f2fsDisk
  let fsOk ← ModemFsGuest.selfTestModemFsGuest workGz

  -- 3. Synthetic modem_a TOC parse via HVC_BLK_READ (LBA 2000)
  let tocBlk := f2fsDisk + 0x10000
  memzero tocBlk 4096
  writeBytes (tocBlk + 0) ("TOC".toUTF8) 0 3
  writeBytes (tocBlk + 32) ("BOOT".toUTF8) 0 4
  wr32LeMem (tocBlk + 32 + 12) 0x200
  wr32LeMem (tocBlk + 32 + 20) 0xB400
  writeBytes (tocBlk + 64) ("MAIN".toUTF8) 0 4
  wr32LeMem (tocBlk + 64 + 12) 0x10000
  wr32LeMem (tocBlk + 64 + 20) 0x400000
  let toc ← parseModemTocFromBlk 2000
  let tocOk := toc.valid && toc.bootOff == 0x200 && toc.bootSize == 0xB400 && toc.mainSize == 0x400000

  -- 4. SHMEM_IPC FMT TX + RAW_RXQ RX IPv4 -> Eth wrapping + HVC_DOORBELL
  memzero ipcBase 0x24000
  wr32LeMem ipcBase 0x000000AA
  let fmtOk ← fmtTxSitReq exynosFmtCh1 sitGetSimStatus 0x42 (ByteArray.emptyWithCapacity 0)
  -- Inject synthetic RAW_RXQ IPv4 packet wrapped in 0xABCD link header
  let mut fakeIp := ByteArray.emptyWithCapacity 20
  for _ in [:20] do fakeIp := fakeIp.push 0
  fakeIp := (fakeIp.set! 0 0x45).set! 3 20 |>.set! 8 64 |>.set! 9 17
    |>.set! 12 10 |>.set! 15 2 |>.set! 16 1 |>.set! 17 1 |>.set! 18 1 |>.set! 19 1
  let rawFrm := buildExynosLinkFrame 181 1 1 fakeIp
  let qBase := ipcBase + 0x13000
  writeBytes qBase rawFrm 0 rawFrm.size.toUInt32
  let tot := rawFrm.size.toUInt32 + exynosPad8 rawFrm.size.toUInt32
  wr32LeMem (ipcBase + shmemRawHtOff + 8) tot
  wr32LeMem (ipcBase + shmemRawHtOff + 12) 0
  let rxEthOk ← match ← rmnetPollRxIpPacket with
    | none => pure false
    | some ipOut =>
      match rmnetWrapIpv4ToEth ipOut 0x0200 0x00000001 0x0200 0x00000002 with
      | some eth =>
        let _ ← if sharedBase != 0 then l2TxPush sharedBase eth else pure 1
        pure (eth.size == 34 && eth.get! 12 == 0x08 && eth.get! 13 == 0x00)
      | none => pure false

  let allOk := pureOk && fsOk && tocOk && fmtOk && rxEthOk
  consolePuts (if allOk then "MODEM_GUEST: PASS (F2FS + Gunzip + TOC + SIT/FMT + PKTPROC/RAW_RXQ)\n"
               else "MODEM_GUEST: FAIL\n")
  return allOk

def mcmdShmOff : UInt64 := 0x00119000
def mcmdMagic  : UInt32 := 0x444D434D -- "MCMD"
def mrspMagic  : UInt32 := 0x5053524D -- "MRSP"
def mrspOff    : UInt64 := 0x00000200

private def writeModemMrsp (mboxPa : UInt64) (seq status cmd val0 val1 flags : UInt32) (msg : String) : BaseIO Unit := do
  let rp := mboxPa + mrspOff
  let mb := msg.toUTF8
  let mlen := if mb.size > 512 then (512 : UInt32) else mb.size.toUInt32
  memzero rp 576
  wr32LeMem (rp + 0)  mrspMagic
  wr32LeMem (rp + 4)  seq
  wr32LeMem (rp + 8)  status
  wr32LeMem (rp + 12) cmd
  wr32LeMem (rp + 16) val0
  wr32LeMem (rp + 20) val1
  wr32LeMem (rp + 24) mlen
  wr32LeMem (rp + 28) flags
  if mlen > 0 then writeBytes (rp + 32) mb 0 mlen
  dmb
  dcacheCivac rp 576

private partial def runModemCommandLoop (sharedBase : UInt64)
    (lastSeqRef cmdsRef : IO.Ref UInt32) : BaseIO UInt64 := do
  let mbox := sharedBase + mcmdShmOff
  dcacheCivac mbox 512
  let mag  ← rd32LeMem (mbox + 0)
  let cmd  ← rd32LeMem (mbox + 4)
  let seq  ← rd32LeMem (mbox + 8)
  let arg0 ← rd32LeMem (mbox + 12) -- hsi1_armed (0 or 1)
  let arg1 ← rd32LeMem (mbox + 16) -- modem_a start LBA
  let lastSeq ← lastSeqRef.get

  if mag == mcmdMagic && seq != lastSeq then
    lastSeqRef.set seq
    let cmds := (← cmdsRef.get) + 1
    cmdsRef.set cmds
    if cmd == 0xFF then
      writeModemMrsp mbox seq 0 cmd cmds 0 1 "modem_shutdown"
      return 0

    let mut val0 : UInt32 := 0
    let mut val1 : UInt32 := 0
    let mut msg := ""

    if cmd == 1 then -- bringup ('c'): HVC_BLK_READ(modem_a TOC) + HVC_DOORBELL(PCIe0) + L2 bridge
      let tocLba : UInt64 := if arg1 >= 34 then arg1.toUInt64 else 2000
      let toc ← parseModemTocFromBlk tocLba
      let dbRc ← if arg0 != 0 then hvcDoorbell dbDevModemPcie0 0 0x00010000 else pure 0
      let fmtOk ← if arg0 != 0 then fmtTxSitReq exynosFmtCh1 sitGetSimStatus seq (ByteArray.emptyWithCapacity 0) else pure false
      let (txN, rxN) ← pumpModemL2BridgeOnce
      val0 := if toc.valid then toc.bootSize else 0
      val1 := if dbRc != 0 then 1 else 0
      msg := "modem_bringup lba=" ++ Nat.repr tocLba.toNat ++
        " toc=" ++ (if toc.valid then "1" else "0") ++
        " boot=" ++ Nat.repr toc.bootSize.toNat ++
        " db=" ++ Nat.repr val1.toNat ++
        " fmt=" ++ (if fmtOk then "1" else "0") ++
        " l2=" ++ Nat.repr txN.toNat ++ "/" ++ Nat.repr rxN.toNat ++
        " cmds=" ++ Nat.repr cmds.toNat
    else -- rmnet poll / status
      let _ ← fmtRxPollOnce
      let (txN, rxN) ← pumpModemL2BridgeOnce
      let stNow ← modemGuestRef.get
      val0 := stNow.txPkts + txN
      val1 := stNow.rxPkts + rxN
      msg := "modem_poll tx=" ++ Nat.repr val0.toNat ++ " rx=" ++ Nat.repr val1.toNat ++
        " cmds=" ++ Nat.repr cmds.toNat

    writeModemMrsp mbox seq 0 cmd val0 val1 3 msg
    consolePuts ("[MODEM_GUEST] " ++ msg ++ "\n")

  hvcYield
  runModemCommandLoop sharedBase lastSeqRef cmdsRef

@[export silo_guest_modem_main]
def guestModemMain (sharedBase guestBase guestLimit : UInt64) : BaseIO UInt64 := do
  if sharedBase != 0 then
    let mbox := sharedBase + mcmdShmOff
    dcacheCivac mbox 64
    if (← rd32LeMem (mbox + 0)) == mcmdMagic then
      let guestSpan := if guestLimit > guestBase then guestLimit - guestBase else 0
      let arenaBase :=
        if guestBase != 0 && guestSpan >= 0x00600000 then guestBase + 0x00200000
        else modemDmaBaseDefault
      let ipcBase  := arenaBase + 0x120000
      let pktUl    := arenaBase + 0x150000
      let gb3Base  := arenaBase + 0x200000
      let f2fsDisk := arenaBase + 0x0E0000
      memzero arenaBase 0x220000
      -- Seed synthetic TOC block in guest arena for QEMU loopback LBA 2000 mirror
      let tocBlk := f2fsDisk + 0x10000
      writeBytes (tocBlk + 0) ("TOC".toUTF8) 0 3
      writeBytes (tocBlk + 32) ("BOOT".toUTF8) 0 4
      wr32LeMem (tocBlk + 32 + 12) 0x200
      wr32LeMem (tocBlk + 32 + 20) 0xB400
      writeBytes (tocBlk + 64) ("MAIN".toUTF8) 0 4
      wr32LeMem (tocBlk + 64 + 12) 0x10000
      wr32LeMem (tocBlk + 64 + 20) 0x400000
      dcacheCivac tocBlk 4096
      wr32LeMem ipcBase 0x000000AA
      ModemFsGuest.setArenaBase arenaBase
      modemGuestRef.set {
        arenaBase := arenaBase
        shmemGb3Base := gb3Base
        pktprocUlBase := pktUl
        ipcShmemBase := ipcBase
        sharedBase := sharedBase
        rawTxQSize := 0x10000
        rawRxQSize := 0x10000
        rawRxBaseOff := 0x13000
        cellEn := true
        pcieUp := true
        fwStage := 4
        simStatus := simReady
        up := true
        cid := 1
      }
      let lastSeqRef ← IO.mkRef (0 : UInt32)
      let cmdsRef ← IO.mkRef (0 : UInt32)
      return ← runModemCommandLoop sharedBase lastSeqRef cmdsRef
  let ok ← selfTestModemGuest sharedBase guestBase guestLimit
  if sharedBase != 0 then
    writeModemMrsp (sharedBase + mcmdShmOff) 0 (if ok then 0 else 1) 0 1 0 0 "modem_loopback"
  return if ok then 0 else 1

end ModemCtrlGuest

end RadioGuest
