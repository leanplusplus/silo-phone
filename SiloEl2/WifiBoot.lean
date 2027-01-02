import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Ufs
import SiloEl2.Ext4
import SiloEl2.WifiS2mpu
import SiloEl2.WifiPcie
import SiloEl2.WifiWpa
import SiloEl2.Dhcp
import SiloEl2.WifiKexec
import SiloEl2.Stage2

/-! Pure Lean 4 Cold-Boot Wi-Fi Firmware Loader, IPC v9 MsgBuf Engine, WPA2-PSK & DHCPv4 (`BCM4383`/`BCM4390`). -/

namespace SiloEl2

namespace WifiBoot

private def ext4WorkPa   : UInt64 := 0x84420000
private def stageBlkPa   : UInt64 := 0x84430000
private def rawCalPa     : UInt64 := 0x84440000
private def nvramPa      : UInt64 := 0x84450000
private def fwSigPa      : UInt64 := 0x84460000

-- pciedev_shared_t offsets verified against bcm4390/include/bcmpcie.h:370-441
def shOffHostCap      : UInt32 := 0x54
def shOffHostTrapAddr : UInt32 := 0x58 -- 8 B: DO NOT zero!
def shOffHostCap2     : UInt32 := 0x70
def shOffHostCap3     : UInt32 := 0x74
def shOffAggrInfo     : UInt32 := 0x84 -- pcie_aggr_sh_t: +0=flags, +1=hostcap, +2=txpost_max, +3=rxpost_max
def hostCapH2dDar     : UInt32 := 0x00010000
-- Unified DAR BAR0+0x0A20 doorbell mode (DAR_PCIH2D_DB0_0, REV_GE_64); keep HOSTRDY (0x400), omit PKT_TXSTATUS (0x00400000).
def hostCapBaseBits   : UInt32 := 0x00801400 ||| hostCapH2dDar
def wlcSetFakeFrag    : UInt32 := 219  -- WLC_SET_FAKEFRAG (wlioctl_defs.h:915)
def wlcBand6g         : UInt32 := 4    -- WLC_BAND_6G (wlioctl_defs.h:1139)
def wlEhtCmdFeatures  : UInt16 := 2    -- WL_EHT_CMD_FEATURES (wlioctl.h:20236)

private def pcie1DbiBase  : UInt64 := 0x13400000
private def pcie1Dbi2Base : UInt64 := 0x13500000

private def activeDmaBase : BaseIO UInt64 := do
  return (← WifiKexec.getActiveProfile).base

private def ring0PaOf (b : UInt64) : UInt64 := b + 0x00000 -- H2D Ctrl Submit
private def ring2PaOf (b : UInt64) : UInt64 := b + 0x02000 -- D2H Ctrl Cmpl
private def h2dWidxPaOf (b : UInt64) : UInt64 := b + 0x05000
private def h2dRidxPaOf (b : UInt64) : UInt64 := b + 0x05400
private def d2hWidxPaOf (b : UInt64) : UInt64 := b + 0x05800
private def d2hRidxPaOf (b : UInt64) : UInt64 := b + 0x05C00
private def scratchDmaPaOf (b : UInt64) : UInt64 := b + 0x06000
private def ioctlReqPaOf (b : UInt64) : UInt64 := b + 0x07000
private def ioctlRespPaOf (b : UInt64) : UInt64 := b + 0x08000
private def eventPoolPaOf (b : UInt64) : UInt64 := b + 0x0A000

structure ScannedAp where
  ssid     : ByteArray := ByteArray.emptyWithCapacity 0
  channel  : UInt8 := 0
  rssiI8   : UInt8 := 0x80
  rsnFlags : UInt8 := 0
  bssid    : ByteArray := ByteArray.emptyWithCapacity 0
  chanspec : UInt16 := 0
  deriving Inhabited

private structure CtrlRingState where
  booted      : Bool := false
  isUp        : Bool := false
  pcie2Base   : UInt64 := 0
  h2dCtrlWidx : UInt16 := 0
  d2hCtrlRidx : UInt16 := 0
  reqId       : UInt32 := 1
  transId     : UInt32 := 1
  flowCreated : Bool := false
  macHi       : UInt32 := 0
  macLo       : UInt32 := 0
  bssidHi     : UInt32 := 0
  bssidLo     : UInt32 := 0
  fwVer       : String := ""
  bootSummary : String := ""
  jev         : Array UInt32 := #[]
  diagStr     : String := ""
  shCons      : UInt32 := 0
  ramBase     : UInt64 := 0
  ramEnd      : UInt64 := 0
  aps         : Array ScannedAp := #[]
  curSsid     : ByteArray := ByteArray.emptyWithCapacity 0
  scanGen     : UInt32 := 0
  joinState   : UInt8 := 0
  statusMsg   : String := "Tap Scan Wi-Fi"
  deriving Inhabited

initialize ctrlRef : IO.Ref CtrlRingState ← IO.mkRef {}
initialize qemuSimRef : IO.Ref Bool ← IO.mkRef false
initialize promiscFallbackRef : IO.Ref Bool ← IO.mkRef false
initialize pmModeRef : IO.Ref UInt32 ← IO.mkRef 0
initialize pmSetOkRef : IO.Ref Bool ← IO.mkRef false
initialize pmLastStRef : IO.Ref UInt32 ← IO.mkRef 0
initialize pm2RetOkRef : IO.Ref Bool ← IO.mkRef false
initialize pm2RetStRef : IO.Ref UInt32 ← IO.mkRef 0
initialize allmultiOffRef : IO.Ref Bool ← IO.mkRef false
initialize promiscActiveRef : IO.Ref Bool ← IO.mkRef false
initialize promiscClearedAfterDhcpRef : IO.Ref Bool ← IO.mkRef false

def setQemuSim (v : Bool) : BaseIO Unit :=
  qemuSimRef.set v

def setPromiscFallback (en : Bool) : BaseIO Unit :=
  promiscFallbackRef.set en
initialize savedDevKeyRef   : IO.Ref UInt64    ← IO.mkRef 0
initialize savedSsidRef     : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize savedPskRef      : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize savedAutoJoinRef : IO.Ref Bool      ← IO.mkRef false

def getSavedCreds : BaseIO (Bool × UInt64 × ByteArray × ByteArray) := do
  return (← savedAutoJoinRef.get, ← savedDevKeyRef.get, ← savedSsidRef.get, ← savedPskRef.get)

def setSavedCreds (autoJoin : Bool) (devKey : UInt64) (ssid psk : @& ByteArray) : BaseIO Unit := do
  savedAutoJoinRef.set autoJoin
  savedDevKeyRef.set devKey
  savedSsidRef.set ssid
  savedPskRef.set psk

def setDevKeyOnly (wRef : IO.Ref WifiKexec.WdevState) (devKey : UInt64) : BaseIO Unit := do
  savedDevKeyRef.set devKey
  let w ← wRef.get
  wRef.set { w with devKey := devKey }

private def formatIpv4 (ip : UInt32) : String :=
  Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++
  Nat.repr (ip &&& 0xFF).toNat

private def formatMac (hi lo : UInt32) : String :=
  let hx := fun (b : UInt64) =>
    let hex := "0123456789abcdef".toUTF8
    String.ofList [Char.ofNat (hex.get! ((b >>> 4) &&& 0xF).toNat).toNat,
                   Char.ofNat (hex.get! (b &&& 0xF).toNat).toNat]
  hx ((hi.toUInt64 >>> 8) &&& 0xFF) ++ ":" ++ hx (hi.toUInt64 &&& 0xFF) ++ ":" ++
  hx ((lo.toUInt64 >>> 24) &&& 0xFF) ++ ":" ++ hx ((lo.toUInt64 >>> 16) &&& 0xFF) ++ ":" ++
  hx ((lo.toUInt64 >>> 8) &&& 0xFF) ++ ":" ++ hx (lo.toUInt64 &&& 0xFF)

/-! ## 1. FWPKG / Ext4 Firmware Streaming & NVRAM Compaction -/

private partial def parseFwpkgLoop
    (ufsArena : @& Hal.UfsDmaArena) (partLba : UInt64) (sb : @& Ext4.SuperInfo)
    (fwIno left fwOff fwLen sigOff sigLen step : UInt64) : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  if step == 0 || left < 8 then return (fwOff, fwLen, sigOff, sigLen)
  let nextLeft := left - 8
  let got ← Ext4.readFileRange false ufsArena 0 partLba sb fwIno nextLeft 8 stageBlkPa ext4WorkPa
  if got != 8 then return (fwOff, fwLen, sigOff, sigLen)
  let usz  := (← Hal.rd32LeMem (stageBlkPa + 0)).toUInt64
  let utyp := (← Hal.rd32LeMem (stageBlkPa + 4)).toUInt64
  if usz > nextLeft then return (fwOff, fwLen, sigOff, sigLen)
  let payOff := nextLeft - usz
  let (fwO', fwL') := if utyp == 1 then (payOff, usz) else (fwOff, fwLen)
  let (sigO', sigL') := if utyp == 2 then (payOff, usz) else (sigOff, sigLen)
  parseFwpkgLoop ufsArena partLba sb fwIno payOff fwO' fwL' sigO' sigL' (step - 1)

private def inspectFwpkg
    (ufsArena : @& Hal.UfsDmaArena) (partLba : UInt64) (sb : @& Ext4.SuperInfo)
    (fwIno fwSize : UInt64) : BaseIO (Bool × UInt64 × UInt64 × UInt64 × UInt64) := do
  if fwSize < 28 then return (false, 0, fwSize, 0, 0)
  let got ← Ext4.readFileRange false ufsArena 0 partLba sb fwIno (fwSize - 20) 20 stageBlkPa ext4WorkPa
  if got != 20 then return (false, 0, fwSize, 0, 0)
  let fver   := (← Hal.rd32LeMem (stageBlkPa + 4)).toUInt64
  let pkgLen := (← Hal.rd32LeMem (stageBlkPa + 8)).toUInt64
  let m0     := (← Hal.rd32LeMem (stageBlkPa + 12)).toUInt64
  let m1     := (← Hal.rd32LeMem (stageBlkPa + 16)).toUInt64
  if !WifiPcie.bcmFwpkgCheckHdr m0 m1 fver pkgLen fwSize then
    return (false, 0, fwSize, 0, 0)
  let (fwOff, fwLen, sigOff, sigLen) ←
    parseFwpkgLoop ufsArena partLba sb fwIno (fwSize - 20) 0 fwSize 0 0 8
  return (true, fwOff, fwLen, sigOff, sigLen)

private partial def writeChunkWordsToRam
    (bus : @& Hal.Pcie1Bus) (bpBase srcPa off byteLen : UInt64) : BaseIO Unit := do
  if off >= byteLen then return ()
  let w ← Hal.rd32LeMem (srcPa + off)
  let _ ← WifiPcie.bcmRamWrite32 false bus (bpBase + off).toUInt32 w
  writeChunkWordsToRam bus bpBase srcPa (off + 4) byteLen

private partial def streamFileToBcmRamFastLoop
    (ufsArena : @& Hal.UfsDmaArena) (partLba : UInt64)
    (bus : @& Hal.Pcie1Bus) (fileOff ramBase totalLen done : UInt64) : BaseIO UInt64 := do
  if done >= totalLen then return done
  Hal.pumpUsbKeepAlive
  let rem := totalLen - done
  let want := if rem <= 65536 then rem else 65536
  let got ← Ext4.readLoadedInodeSliceFast false ufsArena 0 partLba ext4WorkPa rawCalPa stageBlkPa (fileOff + done) want
  if got == 0 then return done
  let aligned := WifiPcie.bcmRoundUp4 got
  if aligned > got then
    Hal.memzero (stageBlkPa + got) (aligned - got)
  writeChunkWordsToRam bus (ramBase + done) stageBlkPa 0 aligned
  streamFileToBcmRamFastLoop ufsArena partLba bus fileOff ramBase totalLen (done + got)

private def streamFileToBcmRamLoop
    (ufsArena : @& Hal.UfsDmaArena) (partLba : UInt64) (sb : @& Ext4.SuperInfo)
    (bus : @& Hal.Pcie1Bus) (fwIno fileOff ramBase totalLen done : UInt64) : BaseIO UInt64 := do
  if (← Ext4.prepareInodeFast false ufsArena 0 partLba sb fwIno ext4WorkPa).isNone then
    return done
  streamFileToBcmRamFastLoop ufsArena partLba bus fileOff ramBase totalLen done

private partial def compactNvramLoop
    (srcPa dstPa rcal idx st outLen : UInt64) : BaseIO (UInt64 × UInt64) := do
  if idx >= rcal || outLen >= 65528 then return (st, outLen)
  let b := (← Hal.rd8 (srcPa + idx)).toUInt64
  let sr := WifiPcie.bcmNvramStep st b
  let nextOut ←
    if (sr >>> 32) != 0 then do
      Hal.wr8 (dstPa + outLen) ((sr >>> 8) &&& 0xFF).toUInt8
      pure (outLen + 1)
    else
      pure outLen
  compactNvramLoop srcPa dstPa rcal (idx + 1) (sr &&& 0xFF) nextOut

private def loadAndWriteNvram
    (ufsArena : @& Hal.UfsDmaArena) (partLba : UInt64) (sb : @& Ext4.SuperInfo)
    (bus : @& Hal.Pcie1Bus) (calIno calSize ramEnd : UInt64) : BaseIO (UInt64 × UInt64 × UInt64) := do
  if calIno == 0 || calSize == 0 || calSize > 65536 then
    return (ramEnd - 4, 0, 0)
  Hal.memzero rawCalPa 65536
  Hal.memzero nvramPa 65536
  let rcal ← Ext4.readFileRange false ufsArena 0 partLba sb calIno 0 calSize rawCalPa ext4WorkPa
  let (stFin, out0) ← compactNvramLoop rawCalPa nvramPa rcal 0 0 0
  let sf := WifiPcie.bcmNvramStep stFin 0
  let out1 ←
    if (sf >>> 32) != 0 && out0 < 65528 then do
      Hal.wr8 (nvramPa + out0) ((sf >>> 8) &&& 0xFF).toUInt8
      pure (out0 + 1)
    else
      pure out0
  let nvLen := WifiPcie.bcmRoundUp4 (out1 + 1)
  let ramTop := (ramEnd - 4) - nvLen
  writeChunkWordsToRam bus ramTop nvramPa 0 nvLen
  let nvTok := WifiPcie.bcmNvramToken nvLen
  let _ ← WifiPcie.bcmRamWrite32 false bus (ramEnd - 4).toUInt32 nvTok.toUInt32
  return (ramTop, nvLen, nvTok)

private partial def pollSharedBootState
    (bus : @& Hal.Pcie1Bus) (ramBase ramEnd : UInt64)
    (curSh : UInt32) (iters : UInt32) : BaseIO (UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := do
  let tailSh ← WifiPcie.bcmRamRead32 false bus (ramEnd - 4).toUInt32
  let shAddr :=
    if tailSh.toUInt64 >= ramBase && tailSh.toUInt64 + 0x60 <= ramEnd && (tailSh &&& 3) == 0 then tailSh
    else curSh
  let flg ← WifiPcie.bcmRamRead32 false bus (shAddr + 0x00)
  let trp ← WifiPcie.bcmRamRead32 false bus (shAddr + 0x04)
  let fid ← WifiPcie.bcmRamRead32 false bus (shAddr + 0x1C)
  let ri  ← WifiPcie.bcmRamRead32 false bus (shAddr + 0x30)
  if (ri.toUInt64 >= ramBase && ri.toUInt64 < ramEnd) || (flg &&& 0x600) != 0 || iters == 0 then
    return (shAddr, flg, trp, fid, ri)
  Hal.delayMs 10
  pollSharedBootState bus ramBase ramEnd shAddr (iters - 1)

/-! ## 2. Pure-Lean IPC v9 MsgBuf Ring Engine & IOCTL Transport -/

private def nextCtrlPktId : BaseIO UInt32 := do
  let c ← ctrlRef.get
  let id := c.reqId
  -- Disjoint from event (0x0100..0x010F), RX (0x0200..0x07FF), TX (0x0300..0x0BFF), and < PKTID_MAX_MAP_SZ_CTRLRING (1024).
  let next :=
    if id + 1 == 0x0100 then 0x0110
    else if id + 1 >= 0x0200 then 1
    else id + 1
  ctrlRef.set { c with reqId := next }
  return id

private def nextTransId : BaseIO UInt32 := do
  let c ← ctrlRef.get
  let tid := c.transId
  ctrlRef.set { c with transId := tid + 1 }
  return tid

private def descStagePa    : UInt64 := 0x84470000 -- 4 KiB descriptor scratch
private def bufPostStagePa : UInt64 := 0x84470040 -- dedicated slot for postBufDesc

private def writeH2dIdx (w : WifiKexec.WdevState) (ringId : UInt64) (val : UInt16) : BaseIO Unit := do
  if w.dmaIdx then
    let pa := h2dWidxPaOf (← activeDmaBase)
    if w.idx2b then Hal.wr16LeMem (pa + ringId * 2) val
    else Hal.wr32LeMem (pa + ringId * 4) val.toUInt32
    Hal.dcacheCivac pa 64
  else if w.h2dWidxTcm != 0 then
    let bus := WifiPcie.mkStallionPcie1Bus ()
    let _ ← WifiPcie.bcmRamWrite32 false bus (w.h2dWidxTcm + ringId.toUInt32 * 4) val.toUInt32

private def readD2hWidx (w : WifiKexec.WdevState) (ringId : UInt64) : BaseIO UInt16 := do
  if w.dmaIdx then
    let pa := d2hWidxPaOf (← activeDmaBase)
    Hal.dcacheCivac pa 64
    if w.idx2b then Hal.rd16LeMem (pa + ringId * 2)
    else return (← Hal.rd32LeMem (pa + ringId * 4)).toUInt16
  else if w.d2hWidxTcm != 0 then
    let bus := WifiPcie.mkStallionPcie1Bus ()
    return ((← WifiPcie.bcmRamRead32 false bus (w.d2hWidxTcm + ringId.toUInt32 * 4)) &&& 0xFFFF).toUInt16
  else
    return 0

private def writeD2hRidx (w : WifiKexec.WdevState) (ringId : UInt64) (val : UInt16) : BaseIO Unit := do
  if w.dmaIdx then
    let pa := d2hRidxPaOf (← activeDmaBase)
    if w.idx2b then Hal.wr16LeMem (pa + ringId * 2) val
    else Hal.wr32LeMem (pa + ringId * 4) val.toUInt32
    Hal.dcacheCivac pa 64
  else if w.d2hRidxTcm != 0 then
    let bus := WifiPcie.mkStallionPcie1Bus ()
    let _ ← WifiPcie.bcmRamWrite32 false bus (w.d2hRidxTcm + ringId.toUInt32 * 4) val.toUInt32

private def ringDoorbell0 (w : WifiKexec.WdevState) (ringIdx : UInt64) (widx : UInt16) : BaseIO Unit := do
  let bus := WifiPcie.mkStallionPcie1Bus ()
  let pcie2B := w.pcie2Core &&& 0xFFFFF000
  if pcie2B == 0 then return ()
  let word := WifiPcie.flowDoorbellWord32 ringIdx.toUInt32 widx.toUInt32
  WifiPcie.bcmWriteBar0 false bus pcie2B.toUInt32 WifiPcie.bcmPcie2DarH2dDb0.toUInt32 word

private def submitCtrlDesc (w : WifiKexec.WdevState) (descPa : UInt64) (descLen : UInt64 := 40) : BaseIO Unit := do
  let c ← ctrlRef.get
  let itemSz : UInt64 := if w.rev7 then 40 else 32
  let slot := (c.h2dCtrlWidx.toUInt64) &&& 63
  let dst := ring0PaOf (← activeDmaBase) + slot * itemSz
  let copyN := if descLen < itemSz then descLen else itemSz
  Hal.memzero dst itemSz
  Hal.memmove dst descPa copyN
  Hal.dcacheCivac dst 64
  let nw := (c.h2dCtrlWidx + 1) &&& 63
  ctrlRef.set { c with h2dCtrlWidx := nw }
  writeH2dIdx w 0 nw
  ringDoorbell0 w 0 nw

private def postBufDesc (w : WifiKexec.WdevState) (msgType : UInt8) (reqId bufLen : UInt32) (bufPa : UInt64) : BaseIO Unit := do
  Hal.memzero bufPostStagePa 40
  Hal.wr8 bufPostStagePa msgType
  Hal.wr32LeMem (bufPostStagePa + 4) reqId
  Hal.wr16LeMem (bufPostStagePa + 8) bufLen.toUInt16
  Hal.wr64LeMem (bufPostStagePa + 16) bufPa
  submitCtrlDesc w bufPostStagePa 40

private def postIoctlRespBuf (w : WifiKexec.WdevState) : BaseIO Unit := do
  let rid ← nextCtrlPktId
  postBufDesc w WifiWpa.msgTypeIoctlRespPost rid 8192 (ioctlRespPaOf (← activeDmaBase))

private def postEventBuf (w : WifiKexec.WdevState) (slotIdx : UInt32) : BaseIO Unit := do
  let s := slotIdx &&& 15
  let epa := eventPoolPaOf (← activeDmaBase) + s.toUInt64 * 2048
  postBufDesc w WifiWpa.msgTypeEventBufPost (0x0100 + s) 2048 epa

private def initMsgbufRings
    (bus : @& Hal.Pcie1Bus) (pcie2Base sharedAddr : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  let prof ← WifiKexec.getActiveProfile
  let base := prof.base
  let flags ← WifiPcie.bcmRamRead32 false bus (sharedAddr.toUInt32 + 0x00)
  let trapA ← WifiPcie.bcmRamRead32 false bus (sharedAddr.toUInt32 + 0x04)
  let rxOff0 ← WifiPcie.bcmRamRead32 false bus (sharedAddr.toUInt32 + 0x24)
  let rinfo ← WifiPcie.bcmRamRead32 false bus (sharedAddr.toUInt32 + 0x30)
  if trapA != 0 || rinfo == 0 then return false
  let rxOff := if rxOff0 > 512 then 0 else rxOff0
  let rev7 := (flags &&& 0xFF) >= 7
  let dmaIdx := (flags &&& 0x00010000) != 0
  let idx2b := (flags &&& 0x00100000) != 0

  -- Zero active Host DMA cage (2 MiB safe [0x84000000, 0x84200000) or 8 MiB turbo [0x85000000, 0x85800000))
  Hal.memzero base prof.size
  Hal.dcacheCivac base prof.size
  WifiKexec.resetTxInFlight

  let ringmemPtr ← WifiPcie.bcmRamRead32 false bus (rinfo + 0x00)
  let h2dWidxTcm ← WifiPcie.bcmRamRead32 false bus (rinfo + 0x04)
  let d2hWidxTcm ← WifiPcie.bcmRamRead32 false bus (rinfo + 0x0C)
  let d2hRidxTcm ← WifiPcie.bcmRamRead32 false bus (rinfo + 0x10)
  if ringmemPtr == 0 || (ringmemPtr &&& 3) != 0 || h2dWidxTcm == 0 || d2hWidxTcm == 0 then
    return false

  -- Enable DWC PCIe1 RC upstream DMA from EP to active DMA cage by clearing RC BAR masks
  Hal.wr32 (pcie1DbiBase + 0x8BC) 0x00000001
  Hal.wr32 (pcie1Dbi2Base + 0x10) 0x00000000
  Hal.wr32 (pcie1Dbi2Base + 0x14) 0x00000000
  Hal.wr32 (pcie1Dbi2Base + 0x30) 0x00000000
  Hal.wr32 (pcie1DbiBase + 0x10) 0x00000000
  Hal.wr32 (pcie1DbiBase + 0x14) 0x00000000
  Hal.wr32 (pcie1DbiBase + 0x20) 0x60FF6000
  Hal.wr32 (pcie1DbiBase + 0x24) 0x0000FFF0
  Hal.wr32 (pcie1DbiBase + 0x04) 0x00000107
  Hal.wr32 (pcie1DbiBase + 0x8BC) 0x00000000

  -- Fix pciedev_shared_t offsets (bcmpcie.h:415-441):
  --   +0x54 host_cap (legacy BAR0+0x0140 doorbell; omit HOSTCAP_H2D_DAR)
  --   +0x58 host_trap_addr (8 B - DO NOT zero!)
  --   +0x70 host_cap2, +0x74 host_cap3
  --   +0x84 aggr_sh_info (+0x84 flags, +0x85 hostcap, +0x86 txpost_max, +0x87 rxpost_max)
  let hostCap : UInt32 := (flags &&& 0xFF) ||| hostCapBaseBits
  let _ ← WifiPcie.bcmRamWrite32 false bus (sharedAddr.toUInt32 + shOffHostCap) hostCap
  let _ ← WifiPcie.bcmRamWrite32 false bus (sharedAddr.toUInt32 + shOffHostCap2) 0
  let _ ← WifiPcie.bcmRamWrite32 false bus (sharedAddr.toUInt32 + shOffHostCap3) 0

  -- Negotiate Aggregated Work Items (`DHD_AGGR_WI_EN = 0x0E`: RXPOST=0x2 | TXCPL=0x4 | RXCPL=0x8)
  let mut rxPostAggrEn := false
  let mut rxCplAggrEn := false
  if prof.aggrWiEn != 0 && (flags &&& 0xFF) >= 9 then
    let aggrWord0 ← WifiPcie.bcmRamRead32 false bus (sharedAddr.toUInt32 + shOffAggrInfo)
    let fwAggrFlags : UInt8 := (aggrWord0 &&& 0xFF).toUInt8
    let effAggr : UInt8 := fwAggrFlags &&& prof.aggrWiEn
    if effAggr != 0 then
      let rxPostMax : UInt32 := if (effAggr &&& WifiKexec.aggrWiRxPost) != 0 then 2 else 0
      let nextAggr : UInt32 :=
        (aggrWord0 &&& (0x000000FF : UInt32)) ||| (effAggr.toUInt32 <<< 8) ||| (rxPostMax <<< 24)
      let _ ← WifiPcie.bcmRamWrite32 false bus (sharedAddr.toUInt32 + shOffAggrInfo) nextAggr
      rxPostAggrEn := (effAggr &&& WifiKexec.aggrWiRxPost) != 0
      rxCplAggrEn := (effAggr &&& WifiKexec.aggrWiRxCpl) != 0
  WifiKexec.setAggrModes rxPostAggrEn rxCplAggrEn

  -- Program 4 Host DMA index array pointers at rinfo + 0x14..0x33
  let wrIdxPtr := fun (k : UInt32) (ipa : UInt64) => do
    let off := rinfo + 0x14 + (k * 8)
    let _ ← WifiPcie.bcmRamWrite32 false bus off ipa.toUInt32
    let _ ← WifiPcie.bcmRamWrite32 false bus (off + 4) (ipa >>> 32).toUInt32
  wrIdxPtr 0 (h2dWidxPaOf base)
  wrIdxPtr 1 (h2dRidxPaOf base)
  wrIdxPtr 2 (d2hWidxPaOf base)
  wrIdxPtr 3 (d2hRidxPaOf base)

  -- Program 5 common ring_mem_t entries preserving word 0
  let wrRingMem := fun (r maxIt itLen : UInt32) (pa : UInt64) => do
    let rBase := ringmemPtr + (r * 16)
    let _ ← WifiPcie.bcmRamWrite32 false bus (rBase + 4) (maxIt ||| (itLen <<< 16))
    let _ ← WifiPcie.bcmRamWrite32 false bus (rBase + 8) pa.toUInt32
    let _ ← WifiPcie.bcmRamWrite32 false bus (rBase + 12) (pa >>> 32).toUInt32
  wrRingMem 0 64               (if rev7 then 40 else 32) (ring0PaOf base)
  wrRingMem 1 prof.rxPostItems 32                        prof.rxPostRingPa
  wrRingMem 2 64               24                        (ring2PaOf base)
  wrRingMem 3 prof.txItems     (if rev7 then 24 else 16) prof.txCmplRingPa
  wrRingMem 4 prof.rxCmplItems (if rev7 then 40 else 32) prof.rxCmplRingPa

  -- Program host_dma_scratch_buffer (4 KiB @ base + 0x6000)
  let scrPa := scratchDmaPaOf base
  let _ ← WifiPcie.bcmRamWrite32 false bus (sharedAddr.toUInt32 + 0x38) scrPa.toUInt32
  let _ ← WifiPcie.bcmRamWrite32 false bus (sharedAddr.toUInt32 + 0x3C) (scrPa >>> 32).toUInt32
  let _ ← WifiPcie.bcmRamWrite32 false bus (sharedAddr.toUInt32 + 0x34) 4096

  let wPrev ← wRef.get
  let wInit : WifiKexec.WdevState := { wPrev with
    booted      := true
    pcie2Core   := pcie2Base
    h2dWidxTcm  := h2dWidxTcm
    d2hWidxTcm  := d2hWidxTcm
    d2hRidxTcm  := d2hRidxTcm
    dmaIdx      := dmaIdx
    idx2b       := idx2b
    rev7        := rev7
    dmaRxOffset := rxOff
    rxpostWidx  := 0
    d2hTxRidx   := 0
    d2hRxRidx   := 0
    flowWidx0   := 0
    txSlot      := 0
  }
  wRef.set wInit
  ctrlRef.set { (← ctrlRef.get) with
    booted := true, isUp := false, pcie2Base := pcie2Base,
    h2dCtrlWidx := 0, d2hCtrlRidx := 0, flowCreated := false
  }

  let pcie2B := pcie2Base &&& 0xFFFFF000
  if pcie2B != 0 then
    WifiPcie.bcmWriteBar0 false bus pcie2B.toUInt32 0x0144 0x12345678
  Hal.delayMs 50
  postIoctlRespBuf wInit
  for e in [:16] do
    postEventBuf wInit e.toUInt32
  return true

private def recordWlEventAndRepost (w : WifiKexec.WdevState) (rid : UInt32) : BaseIO Unit := do
  if rid < 0x0100 || rid >= 0x0110 then return ()
  let es := rid - 0x0100
  let epa := eventPoolPaOf (← activeDmaBase) + es.toUInt64 * 2048
  Hal.dcacheCivac epa 256
  let ep ← Hal.readBytes epa 128
  let rxo0 := w.dmaRxOffset.toNat
  let rxo := if rxo0 + 40 <= 128 && WifiWpa.byteAt ep (rxo0 + 12) == 0x88 && WifiWpa.byteAt ep (rxo0 + 13) == 0x6C then rxo0 else 0
  if WifiWpa.byteAt ep (rxo + 12) == 0x88 && WifiWpa.byteAt ep (rxo + 13) == 0x6C then
    let et := (WifiWpa.byteAt ep (rxo + 28)).toUInt32 <<< 24 ||| (WifiWpa.byteAt ep (rxo + 29)).toUInt32 <<< 16 |||
              (WifiWpa.byteAt ep (rxo + 30)).toUInt32 <<< 8  ||| (WifiWpa.byteAt ep (rxo + 31)).toUInt32
    let st := (WifiWpa.byteAt ep (rxo + 32)).toUInt32 <<< 24 ||| (WifiWpa.byteAt ep (rxo + 33)).toUInt32 <<< 16 |||
              (WifiWpa.byteAt ep (rxo + 34)).toUInt32 <<< 8  ||| (WifiWpa.byteAt ep (rxo + 35)).toUInt32
    let rn := (WifiWpa.byteAt ep (rxo + 36)).toUInt32 <<< 24 ||| (WifiWpa.byteAt ep (rxo + 37)).toUInt32 <<< 16 |||
              (WifiWpa.byteAt ep (rxo + 38)).toUInt32 <<< 8  ||| (WifiWpa.byteAt ep (rxo + 39)).toUInt32
    if et != 69 then
      let packed : UInt32 := ((et &&& 0xFF) <<< 24) ||| ((st &&& 0xFF) <<< 16) ||| (rn &&& 0xFFFF)
      let c1 ← ctrlRef.get
      let j1 := if c1.jev.size < 16 then c1.jev.push packed else c1.jev
      ctrlRef.set { c1 with jev := j1 }
  postEventBuf w es

private partial def pollCtrlCmplLoop
    (w : WifiKexec.WdevState) (wantTid : UInt32) (isFlow : Bool) (remMs : UInt32) :
    BaseIO (Bool × UInt32 × ByteArray) := do
  Hal.pumpUsbKeepAlive
  let mut widx ← readD2hWidx w 0
  let mut c ← ctrlRef.get
  for _ in [:64] do
    if widx >= 64 || c.d2hCtrlRidx == widx then break
    let slot := c.d2hCtrlRidx.toUInt64 &&& 63
    let cpa := ring2PaOf (← activeDmaBase) + slot * 24
    Hal.dcacheCivac cpa 64
    let bytes ← Hal.readBytes cpa 24
    let nr := (c.d2hCtrlRidx + 1) &&& 63
    ctrlRef.set { c with d2hCtrlRidx := nr }
    writeD2hRidx w 0 nr
    c ← ctrlRef.get
    let mt := WifiWpa.byteAt bytes 0
    if mt == WifiWpa.msgTypeWlEvent then
      recordWlEventAndRepost w (WifiWpa.readU32Le bytes 4)
    else if isFlow && mt == 0x04 then
      let pr ← WifiPcie.parseFlowCreateCmplt cpa
      if (pr >>> 63) != 0 then
        let stU := ((pr >>> 40) &&& 0xFFFF).toUInt32
        return (stU == 0, stU, ByteArray.emptyWithCapacity 0)
    else if isFlow && mt == 0x06 then
      let pr ← WifiPcie.parseFlowDeleteCmplt cpa
      if (pr >>> 63) != 0 then
        let stU := ((pr >>> 40) &&& 0xFFFF).toUInt32
        return (stU == 0, stU, ByteArray.emptyWithCapacity 0)
    else if !isFlow && mt == WifiWpa.msgTypeIoctlCmplt then
      let st16 := WifiWpa.readU16Le bytes 8
      let rlen := (WifiWpa.readU16Le bytes 12).toNat
      let tid := (WifiWpa.readU16Le bytes 14).toUInt32
      if tid == (wantTid &&& 0xFFFF) || wantTid == 0 then
        let resp ←
          if rlen > 0 then do
            let n := if rlen <= 8192 then rlen else 8192
            let respPa := ioctlRespPaOf (← activeDmaBase)
            Hal.dcacheCivac respPa ((n.toUInt64 + 63) &&& 0xFFFFFFC0)
            Hal.readBytes respPa n.toUInt32
          else pure (ByteArray.emptyWithCapacity 0)
        return (st16 == 0, st16.toUInt32, resp)
    widx ← readD2hWidx w 0
  if remMs == 0 then return (false, 0xEEEE, ByteArray.emptyWithCapacity 0)
  Hal.delayMs 1
  pollCtrlCmplLoop w wantTid isFlow (remMs - 1)

private def drainCtrlEventsOnce (w : WifiKexec.WdevState) : BaseIO Unit := do
  let widx ← readD2hWidx w 0
  let mut c ← ctrlRef.get
  for _ in [:64] do
    if widx >= 64 || c.d2hCtrlRidx == widx then break
    let slot := c.d2hCtrlRidx.toUInt64 &&& 63
    let cpa := ring2PaOf (← activeDmaBase) + slot * 24
    Hal.dcacheCivac cpa 64
    let mt ← Hal.rd8 cpa
    let rid ← Hal.rd32LeMem (cpa + 4)
    let nr := (c.d2hCtrlRidx + 1) &&& 63
    ctrlRef.set { c with d2hCtrlRidx := nr }
    writeD2hRidx w 0 nr
    c ← ctrlRef.get
    if mt == WifiWpa.msgTypeWlEvent then
      recordWlEventAndRepost w rid

private def drainCtrlEvents (w : WifiKexec.WdevState) (msTotal : UInt32) : BaseIO Unit := do
  drainCtrlEventsOnce w
  for _ in [:msTotal.toNat] do
    drainCtrlEventsOnce w
    Hal.delayMs 1

private def ioctlRaw
    (w : WifiKexec.WdevState) (cmd : UInt32) (pay : @& ByteArray)
    (outLen timeoutMs : UInt32) : BaseIO (Bool × UInt32 × ByteArray) := do
  if pay.size > 3840 then return (false, 0xEE16, ByteArray.emptyWithCapacity 0)
  let tid ← nextTransId
  let rid ← nextCtrlPktId
  let effOut := if outLen < pay.size.toUInt32 then pay.size.toUInt32 else outLen
  let reqPa := ioctlReqPaOf (← activeDmaBase)
  Hal.memzero reqPa ((pay.size.toUInt64 + 63) &&& 0xFFFFFFC0)
  if pay.size > 0 then
    Hal.writeBytes reqPa pay 0 pay.size.toUInt32
  Hal.dcacheCivac reqPa ((pay.size.toUInt64 + 63) &&& 0xFFFFFFC0)
  postIoctlRespBuf w
  WifiWpa.writeIoctlDesc40Ram descStagePa cmd rid tid pay.size.toUInt16 effOut.toUInt16 reqPa
  submitCtrlDesc w descStagePa 40
  pollCtrlCmplLoop w tid false timeoutMs

private def setIovarStr32St (w : WifiKexec.WdevState) (name : String) (v : UInt32) (timeoutMs : UInt32 := 400) : BaseIO (Bool × UInt32) := do
  let p := WifiWpa.pushLe32 (name.toUTF8.push 0) v
  let (ok, st, _) ← ioctlRaw w WifiWpa.wlcSetVar p p.size.toUInt32 timeoutMs
  return (ok, st)

private def setIovarStr32 (w : WifiKexec.WdevState) (name : String) (v : UInt32) (timeoutMs : UInt32 := 400) : BaseIO Bool := do
  let (ok, _) ← setIovarStr32St w name v timeoutMs
  return ok

private def setIoctl32St (w : WifiKexec.WdevState) (cmd v : UInt32) (timeoutMs : UInt32 := 400) : BaseIO (Bool × UInt32) := do
  let p := WifiWpa.pushLe32 (ByteArray.emptyWithCapacity 4) v
  let (ok, st, _) ← ioctlRaw w cmd p 4 timeoutMs
  return (ok, st)

private def setIoctl32 (w : WifiKexec.WdevState) (cmd v : UInt32) (timeoutMs : UInt32 := 400) : BaseIO Bool := do
  let (ok, _) ← setIoctl32St w cmd v timeoutMs
  return ok

private def enableRadioEvents (w : WifiKexec.WdevState) : BaseIO Bool := do
  let (_, mpcSt) ← setIovarStr32St w "mpc" 0
  let (pmOk, pmSt) ← setIoctl32St w 86 0 -- WLC_SET_PM = 0 (PM_OFF)
  pmModeRef.set 0
  pmSetOkRef.set pmOk
  pmLastStRef.set pmSt
  -- Pre-WLC_UP: enable VHT features (bits 0..2: 1024-QAM/mu/dyn-bw) per dhd_linux.c:11064-11078
  let vhtGetReq := "vht_features".toUTF8.push 0
  let (vhtGOk, _, vhtGBytes) ← ioctlRaw w WifiWpa.wlcGetVar vhtGetReq 16 400
  let vhtCur := if vhtGOk && vhtGBytes.size >= 4 then WifiWpa.readU32Le vhtGBytes 0 else 0
  let (_, vhtSt) ← setIovarStr32St w "vht_features" (vhtCur ||| 0x7)
  let ctryExact := (((((((("country".toUTF8.push 0).push 85).push 83).push 0).push 0)
    |> fun b => WifiWpa.pushLe32 b 0xFFFFFFFF).push 85).push 83).push 0 |>.push 0
  let (_, ctrySt, _) ← ioctlRaw w WifiWpa.wlcSetVar ctryExact ctryExact.size.toUInt32 400
  let (upOk, upSt) ← setIoctl32St w WifiWpa.wlcUp 0 800
  if upOk then
    ctrlRef.set { (← ctrlRef.get) with isUp := true }
  let (_, roamSt) ← setIovarStr32St w "roam_off" 1
  -- BCM4390 throughput bring-up iovars (dhd_linux.c / Kbuild:986 / wlioctl_defs.h:915)
  let (_, baSt) ← setIovarStr32St w "ampdu_ba_wsize" 64
  let (_, txbfSt) ← setIovarStr32St w "txbf" 1
  let (_, ffragSt) ← setIoctl32St w wlcSetFakeFrag 1 -- WLC_SET_FAKEFRAG (frameburst)
  let (_, fburstSt) ← setIovarStr32St w "frameburst" 1
  let (_, amSt) ← setIovarStr32St w "allmulti" 0
  -- Query 6 GHz bw_cap (WLC_BAND_6G = 4; 0x1F = 320 MHz bit 4 set) & EHT features XTLV
  let bw6Req := WifiWpa.pushLe32 ("bw_cap".toUTF8.push 0) wlcBand6g
  let (bw6Ok, bw6St, bw6Bytes) ← ioctlRaw w WifiWpa.wlcGetVar bw6Req 16 400
  let bw6Val := if bw6Ok && bw6Bytes.size >= 4 then WifiWpa.readU32Le bw6Bytes 0 else 0
  let ehtReq := WifiWpa.pushLe16 (WifiWpa.pushLe16 (WifiWpa.pushLe16 ("eht".toUTF8.push 0) wlEhtCmdFeatures) 4) 0
  let (ehtOk, ehtSt, ehtBytes) ← ioctlRaw w WifiWpa.wlcGetVar ehtReq 32 400
  let ehtVal := if ehtOk && ehtBytes.size >= 8 then WifiWpa.readU32Le ehtBytes 4 else 0
  let evReq := "event_msgs".toUTF8.push 0
  let (evOk, evGetSt, evCur) ← ioctlRaw w WifiWpa.wlcGetVar evReq 64 400
  let mlen := if evOk && evCur.size >= 16 && evCur.size <= 64 then evCur.size else 27
  let mut mask := ByteArray.emptyWithCapacity mlen
  for i in [:mlen] do
    mask := mask.push (WifiWpa.byteAt evCur i)
  let bits : List Nat := [0, 1, 3, 5, 6, 7, 16, 26, 46, 69]
  for bit in bits do
    let bi := bit >>> 3
    if h : bi < mask.size then
      let cur := mask[bi]
      mask := mask.set bi (cur ||| (1 : UInt8) <<< (bit &&& 7).toUInt8) h
  let evSet := WifiWpa.appendBytes evReq mask
  let (_, evSetSt, _) ← ioctlRaw w WifiWpa.wlcSetVar evSet evSet.size.toUInt32 400
  let diag := "mpc=" ++ Nat.repr mpcSt.toNat ++ " pm=" ++ Nat.repr pmSt.toNat ++
    " vht=" ++ Nat.repr vhtSt.toNat ++ " ctry=" ++ Nat.repr ctrySt.toNat ++
    " up=" ++ Nat.repr upSt.toNat ++ " roam=" ++ Nat.repr roamSt.toNat ++
    " ba=" ++ Nat.repr baSt.toNat ++ " txbf=" ++ Nat.repr txbfSt.toNat ++
    " ff=" ++ Nat.repr ffragSt.toNat ++ " fb=" ++ Nat.repr fburstSt.toNat ++
    " am=" ++ Nat.repr amSt.toNat ++
    " bw6g=" ++ Console.hex64Str bw6Val.toUInt64 ++ "(" ++ Nat.repr bw6St.toNat ++ ")" ++
    " eht=" ++ Console.hex64Str ehtVal.toUInt64 ++ "(" ++ Nat.repr ehtSt.toNat ++ ")" ++
    " spd=G" ++ Nat.repr (← WifiPcie.getNegotiatedLinkSpeed).toNat ++
    " evg=" ++ Nat.repr evGetSt.toNat ++
    "/" ++ Nat.repr evCur.size ++ " evs=" ++ Nat.repr evSetSt.toNat
  ctrlRef.set { (← ctrlRef.get) with diagStr := diag }
  return upOk

private def loadClmBlob
    (w : WifiKexec.WdevState) (ufsArena : @& Hal.UfsDmaArena)
    (partLba : UInt64) (sb : @& Ext4.SuperInfo) (clmIno clmSize : UInt64) : BaseIO UInt32 := do
  if clmIno == 0 || clmSize == 0 then return 0
  if (← Ext4.prepareInodeFast false ufsArena 0 partLba sb clmIno ext4WorkPa).isNone then
    return 0
  let hdr := "clmload".toUTF8.push 0
  let mut off : UInt64 := 0
  let mut chunks : UInt32 := 0
  let mut cacheOff : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut cacheLen : UInt64 := 0
  while off < clmSize do
    if (chunks &&& 3) == 0 then
      Hal.pumpUsbKeepAlive
    let rem := clmSize - off
    let clen := if rem <= 1400 then rem else 1400
    let flg0 : UInt16 := 0x1001 ||| (if off == 0 then 0x0002 else 0) ||| (if off + clen >= clmSize then 0x0004 else 0)
    if off < cacheOff || off + clen > cacheOff + cacheLen then
      let alignedOff := off &&& (~~~(4095 : UInt64))
      let fileRem := clmSize - alignedOff
      let fetchSz := if fileRem <= 65536 then fileRem else 65536
      let got ← Ext4.readLoadedInodeSliceFast false ufsArena 0 partLba ext4WorkPa rawCalPa stageBlkPa alignedOff fetchSz
      if got < (off - alignedOff) + clen then break
      cacheOff := alignedOff
      cacheLen := got
    let chunk ← Hal.readBytes (stageBlkPa + (off - cacheOff)) clen.toUInt32
    let p := WifiWpa.pushLe32 (WifiWpa.pushLe32 (WifiWpa.pushLe16 (WifiWpa.pushLe16 hdr flg0) 2) clen.toUInt32) 0
    let full := WifiWpa.appendBytes p chunk
    let (ok, _, _) ← ioctlRaw w WifiWpa.wlcSetVar full full.size.toUInt32 800
    if !ok then break
    chunks := chunks + 1
    off := off + clen
  return chunks

private def readFwConsTail (maxChars : UInt32 := 180) : BaseIO String := do
  let c ← ctrlRef.get
  let shCons := c.shCons.toUInt64
  if shCons == 0 || shCons < c.ramBase || shCons + 20 >= c.ramEnd then return ""
  let bus := WifiPcie.mkStallionPcie1Bus ()
  let logBuf := (← WifiPcie.bcmRamRead32 false bus (c.shCons + 8)).toUInt64
  let logSz  := (← WifiPcie.bcmRamRead32 false bus (c.shCons + 12)).toUInt64
  let logIdx := (← WifiPcie.bcmRamRead32 false bus (c.shCons + 16)).toUInt64
  if logBuf < c.ramBase || logBuf >= c.ramEnd || logSz < 64 || logSz > 65536 then return ""
  let n := if logIdx > 0 && logIdx < maxChars.toUInt64 then logIdx else maxChars.toUInt64
  let start := if logIdx > n then logIdx - n else 0
  let o0 := start &&& (~~~(3 : UInt64))
  let mut chars : List Char := []
  let mut o := o0
  while o < start + n && (logBuf + o) < c.ramEnd do
    let cw ← WifiPcie.bcmRamRead32 false bus (logBuf + o).toUInt32
    for k in [:4] do
      let ch := ((cw >>> (k.toUInt32 * 8)) &&& 0xFF).toUInt8
      if ch >= 0x20 && ch <= 0x7E then
        chars := Char.ofNat ch.toNat :: chars
      else if ch == 10 then
        chars := ' ' :: chars
    o := o + 4
  return String.ofList chars.reverse

private def mkEscanVerPayload (ver : UInt8) (action : UInt8 := 1) : ByteArray := Id.run do
  let plen : UInt8 := if ver == 3 then 72 else 76
  let tOff : Nat := if ver == 3 then 66 else 70
  let tot : Nat := 14 + plen.toNat
  let mut evx := ByteArray.emptyWithCapacity tot
  for _ in [:tot] do evx := evx.push 0
  let nm := "escan".toUTF8
  for k in [:nm.size] do evx := evx.set! k (WifiWpa.byteAt nm k)
  evx := evx.set! 6 ver
  evx := evx.set! 10 action
  evx := evx.set! 12 0x55
  evx := evx.set! 14 ver
  evx := evx.set! 16 plen
  for k in [:6] do evx := evx.set! (54 + k) 0xFF
  evx := evx.set! 60 2
  for k in [:16] do evx := evx.set! (tOff + k) 0xFF
  evx

private def abortEscanIoctl (w : WifiKexec.WdevState) : BaseIO Unit := do
  for ver in ([4, 3] : List UInt8) do
    let evx := mkEscanVerPayload ver 3 -- WL_SCAN_ACTION_ABORT = 3
    let (ok, _, _) ← ioctlRaw w WifiWpa.wlcSetVar evx evx.size.toUInt32 300
    if ok then break
  drainCtrlEvents w 60

private structure EscanAcc where
  evCnt     : UInt32 := 0
  ev69Cnt   : UInt32 := 0
  parsed    : UInt32 := 0
  matchCnt  : UInt32 := 0
  matched   : Bool   := false
  mCh       : UInt8  := 0
  mRssi     : UInt8  := 0
  mRsn      : UInt8  := 0
  mBssid    : ByteArray := ByteArray.emptyWithCapacity 0
  mChanspec : UInt16 := 0
  chSample  : String := ""
  aps       : Array ScannedAp := #[]
  done      : Bool   := false

private def replaceApAt (aps : Array ScannedAp) (targetIdx : Nat) (cand : ScannedAp) : Array ScannedAp := Id.run do
  let mut out := Array.emptyWithCapacity aps.size
  for i in [:aps.size] do
    if h : i < aps.size then
      out := out.push (if i == targetIdx then cand else aps[i])
  return out

private def sortScannedApsByRssi (aps : Array ScannedAp) : Array ScannedAp := Id.run do
  let mut out := aps
  for i in [1:out.size] do
    if hI : i < out.size then
      let key := out[i]
      let keyRank := WifiWpa.rssiSignedRank key.rssiI8
      let mut j := i
      while j > 0 do
        if hPrev : j - 1 < out.size then
          if WifiWpa.rssiSignedRank out[j - 1].rssiI8 < keyRank then
            out := out.set! j out[j - 1]
            j := j - 1
          else
            break
        else
          break
      out := out.set! j key
  return out

private def upsertScannedAp (aps : Array ScannedAp) (bss : @& WifiWpa.EscanBss)
    (bssid : @& ByteArray) (chanspec : UInt16) : Array ScannedAp := Id.run do
  if bss.ssid.size == 0 || bss.ssid.size > 32 then return aps
  let cand : ScannedAp := {
    ssid := bss.ssid, channel := bss.channel, rssiI8 := bss.rssiI8,
    rsnFlags := bss.rsnFlags, bssid := bssid, chanspec := chanspec
  }
  let candRank := WifiWpa.rssiSignedRank bss.rssiI8
  let mut foundIdx : Option Nat := none
  for i in [:aps.size] do
    if h : i < aps.size then
      if WifiWpa.bytesEq aps[i].ssid bss.ssid then
        foundIdx := some i
        break
  match foundIdx with
  | some idx =>
    if h : idx < aps.size then
      if candRank > WifiWpa.rssiSignedRank aps[idx].rssiI8 then
        return replaceApAt aps idx cand
    return aps
  | none =>
    if aps.size < 8 then
      return aps.push cand
    let mut worstIdx : Nat := 0
    let mut worstRank : UInt8 := 0xFF
    for i in [:aps.size] do
      if h : i < aps.size then
        let r := WifiWpa.rssiSignedRank aps[i].rssiI8
        if r < worstRank then
          worstRank := r
          worstIdx := i
    if candRank > worstRank then
      return replaceApAt aps worstIdx cand
    return aps

private def processEscanEvent (w : WifiKexec.WdevState) (targetSsid : @& ByteArray)
    (rid : UInt32) (evLen0 : Nat) (acc0 : EscanAcc) : BaseIO EscanAcc := do
  if rid < 0x0100 || rid >= 0x0110 then return acc0
  let es := rid - 0x0100
  let epa := eventPoolPaOf (← activeDmaBase) + es.toUInt64 * 2048
  Hal.dcacheCivac epa 2048
  let ep ← Hal.readBytes epa 2048
  let rxo0 := w.dmaRxOffset.toNat
  let rxo := if rxo0 + 84 <= 2048 && !(WifiWpa.byteAt ep (rxo0 + 12) == 0x88 && WifiWpa.byteAt ep (rxo0 + 13) == 0x6C) &&
                WifiWpa.byteAt ep 12 == 0x88 && WifiWpa.byteAt ep 13 == 0x6C then 0 else rxo0
  let avail := if rxo < 2048 then 2048 - rxo else 0
  let evLen := if evLen0 <= avail then evLen0 else avail
  let evType := if avail >= 36 then
    ((WifiWpa.byteAt ep (rxo + 28)).toUInt32 <<< 24) ||| ((WifiWpa.byteAt ep (rxo + 29)).toUInt32 <<< 16) |||
    ((WifiWpa.byteAt ep (rxo + 30)).toUInt32 <<< 8)  ||| (WifiWpa.byteAt ep (rxo + 31)).toUInt32
    else 0
  let evStat := if avail >= 36 then
    ((WifiWpa.byteAt ep (rxo + 32)).toUInt32 <<< 24) ||| ((WifiWpa.byteAt ep (rxo + 33)).toUInt32 <<< 16) |||
    ((WifiWpa.byteAt ep (rxo + 34)).toUInt32 <<< 8)  ||| (WifiWpa.byteAt ep (rxo + 35)).toUInt32
    else 99
  let mut acc := { acc0 with evCnt := acc0.evCnt + 1 }
  if evType == 69 then
    acc := { acc with ev69Cnt := acc.ev69Cnt + 1 }
    if evLen > 84 then
      let bssCnt0 := (WifiWpa.readU16Le ep (rxo + 82)).toNat
      let bssCnt := if bssCnt0 == 0 then 1 else bssCnt0
      let mut boff := 84
      for _ in [:bssCnt] do
        if boff + 0x7C > evLen then break
        let blen := (WifiWpa.readU32Le ep (rxo + boff + 4)).toNat
        if blen < 0x7C || boff + blen > evLen then break
        let sl := WifiWpa.sliceBytes ep (rxo + boff) blen
        match WifiWpa.parseEscanBss sl with
        | some bss =>
          let cs := if acc.chSample.length < 40 then
            acc.chSample ++ (if acc.chSample == "" then "" else ",") ++ Nat.repr bss.channel.toNat
            else acc.chSample
          let isMatch := targetSsid.size > 0 && WifiWpa.bytesEq bss.ssid targetSsid
          let better := isMatch && (!acc.matched || WifiWpa.rssiSignedRank bss.rssiI8 > WifiWpa.rssiSignedRank acc.mRssi)
          let bssBssid := WifiWpa.sliceBytes sl 8 6
          let bssChanspec := WifiWpa.readU16Le sl WifiWpa.wlBssOffChanspec
          let nextAps := upsertScannedAp acc.aps bss bssBssid bssChanspec
          acc := {
            acc with
            parsed    := acc.parsed + 1
            chSample  := cs
            matchCnt  := if isMatch then acc.matchCnt + 1 else acc.matchCnt
            matched   := if isMatch then true else acc.matched
            mCh       := if better then bss.channel else acc.mCh
            mRssi     := if better then bss.rssiI8 else acc.mRssi
            mRsn      := if better then bss.rsnFlags else acc.mRsn
            mBssid    := if better then bssBssid else acc.mBssid
            mChanspec := if better then bssChanspec else acc.mChanspec
            aps       := nextAps
          }
        | none => pure ()
        boff := boff + (((blen + 3) / 4) * 4)
    if evStat == 0 then acc := { acc with done := true }
  postEventBuf w es
  return acc

private def scanApsRaw (w : WifiKexec.WdevState) (targetSsid : @& ByteArray) : BaseIO (String × EscanAcc) := do
  let (_, _, radBytes) ← ioctlRaw w 37 (ByteArray.emptyWithCapacity 4) 4 300 -- WLC_GET_RADIO = 37
  let radioVal := if radBytes.size >= 4 then WifiWpa.readU32Le radBytes 0 else 0xEEEE
  let mut usedVer : UInt8 := 1
  let mut esOk := false
  let mut esSt : UInt32 := 0xEEEE
  match WifiWpa.buildIoctlGetVar WifiWpa.varTagEscan 1 1 (ioctlReqPaOf (← activeDmaBase)) with
  | some frame =>
    let pay := WifiWpa.sliceBytes frame 40 (frame.size - 40)
    let (ok1, st1, _) ← ioctlRaw w WifiWpa.wlcSetVar pay pay.size.toUInt32 800
    esOk := ok1
    esSt := st1
  | none => pure ()
  if !esOk then
    for ver in ([3, 4] : List UInt8) do
      if !esOk then
        let evx := mkEscanVerPayload ver
        let (okV, stV, _) ← ioctlRaw w WifiWpa.wlcSetVar evx evx.size.toUInt32 800
        usedVer := ver
        esOk := okV
        esSt := stV
  let mut acc : EscanAcc := {}
  if esOk then
    let tStart ← Hal.timeMs
    let deadline := tStart + 9500
    for _ in [:12000] do
      if acc.done then break
      let now ← Hal.timeMs
      if now >= deadline then break
      Hal.pumpUsbKeepAlive
      let mut widx ← readD2hWidx w 0
      let mut c ← ctrlRef.get
      for _ in [:64] do
        if widx >= 64 || c.d2hCtrlRidx == widx then break
        let slot := c.d2hCtrlRidx.toUInt64 &&& 63
        let cpa := ring2PaOf (← activeDmaBase) + slot * 24
        Hal.dcacheCivac cpa 64
        let bytes ← Hal.readBytes cpa 24
        let nr := (c.d2hCtrlRidx + 1) &&& 63
        ctrlRef.set { c with d2hCtrlRidx := nr }
        writeD2hRidx w 0 nr
        c ← ctrlRef.get
        if WifiWpa.byteAt bytes 0 == WifiWpa.msgTypeWlEvent then
          acc ← processEscanEvent w targetSsid (WifiWpa.readU32Le bytes 4) (WifiWpa.readU16Le bytes 12).toNat acc
        widx ← readD2hWidx w 0
      Hal.delayMs 1
    if !acc.done then
      abortEscanIoctl w
  let s := "escan(rad=" ++ Nat.repr radioVal.toNat ++ ",ver=" ++ Nat.repr usedVer.toNat ++
    ",st=" ++ Nat.repr esSt.toNat ++ ",ev=" ++ Nat.repr acc.evCnt.toNat ++
    ",ev69=" ++ Nat.repr acc.ev69Cnt.toNat ++ ",parsed=" ++ Nat.repr acc.parsed.toNat ++
    ",matches=" ++ Nat.repr acc.matchCnt.toNat ++ ",ch=" ++ Nat.repr acc.mCh.toNat ++
    ",rssi=" ++ Nat.repr acc.mRssi.toNat ++ ",rsn=" ++ Nat.repr acc.mRsn.toNat ++
    ",chs=[" ++ acc.chSample ++ "])"
  return (s, acc)

private def scanApsDiag (w : WifiKexec.WdevState) (targetSsid : @& ByteArray) : BaseIO String := do
  let (s, _) ← scanApsRaw w targetSsid
  return s

def checkLinkDiag (wRef : IO.Ref WifiKexec.WdevState) (skipConsTail : Bool := false) : BaseIO String := do
  let base ← WifiKexec.diagStatus wRef
  let w ← wRef.get
  if !w.booted then return base
  let wasAspm ← WifiPcie.isAspmL1Enabled
  if wasAspm then
    let _ ← WifiPcie.setAspmL1 false
  let (bOk, bSt, bOut) ← ioctlRaw w 23 (ByteArray.emptyWithCapacity 0) 6 300 -- WLC_GET_BSSID = 23
  let bhi : UInt32 := if bOk && bOut.size >= 6 then ((WifiWpa.byteAt bOut 0).toUInt32 <<< 8) ||| (WifiWpa.byteAt bOut 1).toUInt32 else 0
  let blo : UInt32 := if bOk && bOut.size >= 6 then ((WifiWpa.byteAt bOut 2).toUInt32 <<< 24) ||| ((WifiWpa.byteAt bOut 3).toUInt32 <<< 16) |||
    ((WifiWpa.byteAt bOut 4).toUInt32 <<< 8) ||| (WifiWpa.byteAt bOut 5).toUInt32 else 0
  let (rOk, _, rOut) ← ioctlRaw w 12 (ByteArray.emptyWithCapacity 0) 4 200 -- WLC_GET_RATE = 12 (units of 500 kbps)
  let rate500k : UInt32 := if rOk && rOut.size >= 4 then WifiWpa.readU32Le rOut 0 else 0
  let (cOk, _, cOut) ← ioctlRaw w 29 (ByteArray.emptyWithCapacity 0) 16 200 -- WLC_GET_CHANNEL = 29
  let curCh : UInt32 := if cOk && cOut.size >= 4 then WifiWpa.readU32Le cOut 0 else 0
  let (rsOk, _, rsOut) ← ioctlRaw w 127 (ByteArray.emptyWithCapacity 0) 4 200 -- WLC_GET_RSSI = 127
  let curRssiU8 : UInt8 := if rsOk && rsOut.size >= 1 then WifiWpa.byteAt rsOut 0 else 0x80
  let cons ← if bSt != 0 && !wasAspm then readFwConsTail 1600
             else if skipConsTail || wasAspm then pure "skip_sleep"
             else readFwConsTail 120
  if wasAspm then
    for _ in [:4] do
      let _ ← WifiKexec.drainTxCmpl wRef
      Hal.delayMs 1
    let _ ← WifiPcie.setAspmL1 true
  let rssiStr :=
    if curRssiU8 >= 128 then "-" ++ Nat.repr (256 - curRssiU8.toNat)
    else Nat.repr curRssiU8.toNat
  let txDbg ← if bSt != 0 && !wasAspm then do
    let s ← WifiKexec.getTxDebugStr
    let c ← ctrlRef.get
    pure (" " ++ s ++ " ctrlRid=" ++ Nat.repr c.reqId.toNat)
  else pure ""
  return base ++ "WIFI LINK: bssid=" ++ formatMac bhi blo ++ " bst=" ++ Nat.repr bSt.toNat ++
    " ch=" ++ Nat.repr curCh.toNat ++ " rssi=" ++ rssiStr ++
    " rateMbps=" ++ Nat.repr (rate500k.toNat / 2) ++ txDbg ++ " cons=[" ++ cons ++ "]\n"

private def writeFixedCString (pa maxWithNul : UInt64) (bs : @& ByteArray) : BaseIO Unit := do
  Hal.memzero pa maxWithNul
  let maxChars := if maxWithNul > 0 then (maxWithNul - 1).toNat else 0
  let take := if bs.size < maxChars then bs.size else maxChars
  for i in [:take] do
    let b := WifiWpa.byteAt bs i
    Hal.wr8 (pa + i.toUInt64) (if b >= 0x20 && b <= 0x7E then b else 0x3F)

def syncEl1WifiShm (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let base := sharedBase + 1024
  let w ← wRef.get
  let c ← ctrlRef.get
  Hal.memzero base 512
  Hal.wr32LeMem base 0x57494649 -- "WIFI"
  Hal.wr32LeMem (base + 4) w.dhcpIp
  Hal.wr32LeMem (base + 8) c.scanGen
  Hal.wr8 (base + 12) (if w.booted then 1 else 0)
  let apCnt := if c.aps.size < 8 then c.aps.size else 8
  Hal.wr8 (base + 13) apCnt.toUInt8
  Hal.wr8 (base + 14) c.joinState
  let curLen := if c.curSsid.size <= 32 then c.curSsid.size else 32
  Hal.wr8 (base + 15) curLen.toUInt8
  writeFixedCString (base + 16) 36 c.curSsid
  writeFixedCString (base + 52) 48 c.statusMsg.toUTF8
  for i in [:apCnt] do
    if h : i < c.aps.size then
      let ap := c.aps[i]
      let apPa := base + 100 + i.toUInt64 * 40
      let sl := if ap.ssid.size <= 32 then ap.ssid.size else 32
      writeFixedCString apPa 33 ap.ssid
      Hal.wr8 (apPa + 33) sl.toUInt8
      Hal.wr8 (apPa + 34) ap.rssiI8
      Hal.wr8 (apPa + 35) ap.channel
      Hal.wr8 (apPa + 36) ap.rsnFlags
  Hal.dcacheCivac base 512

def seedQemuSim (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  qemuSimRef.set true
  let w ← wRef.get
  wRef.set { w with booted := true, active := true, dhcpIp := 0x0A00020F }
  let demoAps : Array ScannedAp := #[
    { ssid := "HomeWiFi-6G".toUTF8, channel := 149, rssiI8 := 0xD6, rsnFlags := 1 },
    { ssid := "SiloLab-5G".toUTF8, channel := 36, rssiI8 := 0xC9, rsnFlags := 1 },
    { ssid := "Guest-Open".toUTF8, channel := 6, rssiI8 := 0xBC, rsnFlags := 0 }
  ]
  ctrlRef.set {
    booted := true
    isUp := true
    aps := demoAps
    curSsid := "HomeWiFi-6G".toUTF8
    scanGen := 1
    joinState := 3
    statusMsg := "Connected (QEMU Sim)"
  }
  syncEl1WifiShm sharedBase wRef

private def asciiSafeStr (bs : @& ByteArray) (maxN : Nat) : String := Id.run do
  let n := if bs.size < maxN then bs.size else maxN
  let mut chars : List Char := []
  for i in [:n] do
    let b := WifiWpa.byteAt bs i
    if b == 0 then break
    chars := (if b >= 0x20 && b <= 0x7E then Char.ofNat b.toNat else ' ') :: chars
  return String.ofList chars.reverse

private def formatRssiDbm (rssiI8 : UInt8) : String :=
  if rssiI8 >= 0x80 then "-" ++ Nat.repr (256 - rssiI8.toNat)
  else Nat.repr rssiI8.toNat

private def formatApSummaryList (aps : @& Array ScannedAp) : String := Id.run do
  let mut out := ""
  for i in [:aps.size] do
    if h : i < aps.size then
      let ap := aps[i]
      let secTag :=
        if (ap.rsnFlags &&& 0x03) == 0x02 then ",WPA3)"
        else if (ap.rsnFlags &&& 0x03) == 0x03 then ",WPA2/3)"
        else if ap.rsnFlags != 0 then ",WPA2)"
        else ",OPEN)"
      let item := asciiSafeStr ap.ssid 32 ++ "(ch=" ++ Nat.repr ap.channel.toNat ++
        ",rssi=" ++ formatRssiDbm ap.rssiI8 ++ secTag
      out := out ++ (if i == 0 then "" else ", ") ++ item
  return out

/-! ## 3. Cold-Boot Wi-Fi Firmware + MsgBuf Entry Point (`'W'`) -/

/-- Cleanly deletes Broadcom MsgBuf TX Flowring #2 (`MSG_TYPE_FLOW_RING_DELETE = 0x05`)
    so firmware releases the flowring table entry before disassociate or re-create.
    Skipping this caused a Broadcom firmware trap (`0x007a2380`) on Wi-Fi OFF -> ON rejoin. -/
private def deleteTxFlowring2 (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  let c ← ctrlRef.get
  let w ← wRef.get
  if !c.flowCreated || !c.booted || !w.booted then
    if c.flowCreated then
      ctrlRef.set { c with flowCreated := false, bssidHi := 0, bssidLo := 0 }
    return true
  let _ ← WifiKexec.drainTxCmpl wRef
  let rid ← nextCtrlPktId
  let ok ← WifiPcie.buildFlowDeleteReq descStagePa rid 2
  if !ok then return false
  submitCtrlDesc w descStagePa 40
  let (delOk, _, _) ← pollCtrlCmplLoop w 0 true 500
  WifiKexec.resetTxInFlight
  let cPost ← ctrlRef.get
  ctrlRef.set { cPost with flowCreated := false, bssidHi := 0, bssidLo := 0 }
  return delOk

/-- Wakes BCM4390/BCM4383 back out of `mpc=1` / PCIe1 L1.2 and re-arms `WLC_UP` + `event_msgs`
    whenever the radio was suspended (`!c.isUp`), returning `true` iff firmware responds cleanly. -/
def ensureRadioUpCheck (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  let c ← ctrlRef.get
  let w ← wRef.get
  if !c.booted || !w.booted then return false
  if ← qemuSimRef.get then return true
  let _ ← WifiPcie.setAspmL1 false
  let (mpcOk, mpcSt) ← setIovarStr32St w "mpc" 0 400
  if !mpcOk && mpcSt == 0xEEEE then
    return false
  let (pmOk, pmSt) ← setIoctl32St w 86 0 400 -- WLC_SET_PM = 0 (PM_OFF)
  if !pmOk && pmSt == 0xEEEE then
    return false
  pmModeRef.set 0
  pmSetOkRef.set pmOk
  pmLastStRef.set pmSt
  if !c.isUp then
    drainCtrlEvents w 15
    let upOk ← enableRadioEvents w
    if !upOk then
      return false
    ctrlRef.set { (← ctrlRef.get) with isUp := true }
  return true

/-- Backwards-compatible `Unit` wrapper for `ensureRadioUpCheck`. -/
def ensureRadioUp (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  let _ ← ensureRadioUpCheck wRef

def bootWifiFromUfs (_scratchBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) : BaseIO String := do
  let c0 ← ctrlRef.get
  if c0.booted && c0.bootSummary != "" then
    if ← ensureRadioUpCheck wRef then
      return c0.bootSummary
    -- Firmware trapped or PCIe1 link degraded: clear state and perform a clean cold reboot!
    let wDead ← wRef.get
    wRef.set { wDead with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
    ctrlRef.modify (fun c => { c with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "" })
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let alreadyUp ← Ufs.tryReuseAblLink false ufsArena
  let wake ←
    if alreadyUp then
      pure ((1 : UInt64) <<< 32)
    else do
      let activeWin ← WifiS2mpu.mkActiveWifiWindow
      let _ ← WifiS2mpu.cageHsi2 false activeWin
        (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
      let w ← Ufs.ufsWakeAndLinkup false
      let _ ← Ufs.nopPing false ufsArena
      let _ ← Ufs.deviceInit false ufsArena
      pure w
  let sup ← Ufs.findGptPartition false ufsArena "super"
  let va ← match sup with
    | some (sup0, _) => Ufs.lpFindPartition false ufsArena sup0 "vendor_a"
    | none => pure none
  let some (va0, _) := va
    | return "WIFI FW BOOT: ERR no_vendor_a wake=" ++ Console.hex64Str wake ++ "\n"
  Ufs.ensureFastPwm2Lane false ufsArena ext4WorkPa
  let fw ← Ext4.findWifiFirmware false ufsArena 0 va0 ext4WorkPa isStallion
  if !fw.superOk || fw.fwIno == 0 then
    return "WIFI FW BOOT: ERR no_fw va=" ++ Console.hex64Str va0 ++ " fw=" ++ fw.fwName ++ "\n"

  let bus := WifiPcie.mkStallionPcie1Bus ()
  let pwr ← WifiPcie.pcie1Powerup false bus
  if (pwr >>> 32) == 0 then
    return "WIFI FW BOOT: ERR pcie1 pwr=" ++ Console.hex64Str pwr ++ "\n"
  let bars ← WifiPcie.pcie1EnumBars false bus
  let bp ← WifiPcie.bcmProbeBackplane false bus
  let _ ← WifiPcie.bcmProbeErom false bus
  let armCr4 ← WifiPcie.bcmFindCoreBase false bus WifiPcie.bcmCoreArmCr4.toUInt32
  let armFound ← if (armCr4 >>> 32) != 0 then pure armCr4 else WifiPcie.bcmFindCoreBase false bus WifiPcie.bcmCoreArmCa7.toUInt32
  let armWrap := (armFound >>> 32).toUInt32
  let pcie2Found ← WifiPcie.bcmFindCoreBase false bus WifiPcie.bcmCorePcie2.toUInt32
  let pcie2Base := (pcie2Found &&& 0xFFFFF000).toUInt32
  let sm ← WifiPcie.bcmSysmemSize false bus
  let ramBase := sm >>> 32
  let ramSize := sm &&& 0xFFFFFFFF
  if armWrap == 0 || ramSize == 0 then
    return "WIFI FW BOOT: ERR core bp=" ++ Console.hex64Str bp ++ " sm=" ++ Console.hex64Str sm ++ "\n"
  let ramEnd := ramBase + ramSize
  let darSec ← WifiPcie.bcmDarSecStatus false bus
  let sboot := (darSec.toUInt64 &&& WifiPcie.bcmDarSecSbootMask) != 0

  let _ ← WifiPcie.bcmArmHaltReset false bus armWrap 1
  let _ ← WifiPcie.bcmRamWrite32 false bus (ramEnd - 4).toUInt32 0
  let (fwpkgOk, fwOff, fwLen, sigOff, sigLen) ←
    inspectFwpkg ufsArena va0 fw.sb fw.fwIno fw.fwSize
  let fwBytes ←
    if fwLen > 0 && fwOff + fwLen <= fw.fwSize && fwLen <= ramSize then
      streamFileToBcmRamLoop ufsArena va0 fw.sb bus fw.fwIno fwOff ramBase fwLen 0
    else pure 0
  let hdr0 ← WifiPcie.bcmRamRead32 false bus ramBase.toUInt32
  let (ramTop0, calBytes, _) ←
    loadAndWriteNvram ufsArena va0 fw.sb bus fw.calIno fw.calSize ramEnd
  let rngTop ← WifiPcie.bcmWriteRngRtlv false bus ramTop0.toUInt32
  let mut ramTop := if rngTop != 0 then rngTop.toUInt64 else ramTop0
  let mut sbR : UInt64 := 0
  if sboot && sigLen > 0 && sigLen <= 16384 then
    let sigAligned := WifiPcie.bcmRoundUp4 sigLen
    let sigAddr := ramTop - 8 - sigAligned
    Hal.memzero fwSigPa sigAligned
    let _ ← Ext4.readFileRange false ufsArena 0 va0 fw.sb fw.fwIno sigOff sigLen fwSigPa ext4WorkPa
    writeChunkWordsToRam bus sigAddr fwSigPa 0 sigAligned
    sbR ← WifiPcie.bcmWriteSbootTail false bus ramBase.toUInt32 fwLen.toUInt32 sigAddr.toUInt32 sigLen.toUInt32 ramTop.toUInt32
  else
    let _ ← WifiPcie.bcmRamWrite32 false bus 0 hdr0

  if pcie2Base != 0 then
    let pwr0 ← WifiPcie.bcmReadBar0 false bus pcie2Base 0x0A0C
    WifiPcie.bcmWriteBar0 false bus pcie2Base 0x0A0C (pwr0 ||| 0x00000300)
    let clk0 ← WifiPcie.bcmReadBar0 false bus pcie2Base 0x0A08
    WifiPcie.bcmWriteBar0 false bus pcie2Base 0x0A08 (clk0 ||| 0x00000002)
    Hal.delayMs 2

  let bootR ← WifiPcie.bcmArmBootAndWait false bus armWrap ramSize.toUInt32 2500
  if (bootR >>> 63) == 0 then
    let s2Err ← WifiS2mpu.probeHsi2S2mpu false
    return "WIFI FW BOOT: ERR arm_timeout boot=" ++ Console.hex64Str bootR ++ " bars=" ++ Console.hex64Str bars ++
      " s2hsi2=" ++ WifiS2mpu.formatProbeSummary s2Err ++ "\n"

  let (shA, shFlg, shTrp, shFid, shRi) ←
    pollSharedBootState bus ramBase ramEnd (bootR &&& 0xFFFFFFFF).toUInt32 250
  let shCons ← WifiPcie.bcmRamRead32 false bus (shA + 0x14)
  ctrlRef.set { (← ctrlRef.get) with shCons := shCons, ramBase := ramBase, ramEnd := ramEnd }
  if shTrp != 0 || shRi == 0 then
    let s2Err ← WifiS2mpu.probeHsi2S2mpu false
    return "WIFI FW BOOT: ERR shared=" ++ Console.hex64Str shA.toUInt64 ++
      " flags=" ++ Console.hex64Str shFlg.toUInt64 ++ " trap=" ++ Console.hex64Str shTrp.toUInt64 ++
      " s2hsi2=" ++ WifiS2mpu.formatProbeSummary s2Err ++ "\n"

  let ringsOk ← initMsgbufRings bus pcie2Base.toUInt64 shA.toUInt64 wRef
  if !ringsOk then
    let s2Err ← WifiS2mpu.probeHsi2S2mpu false
    return "WIFI FW BOOT: ERR msgbuf_init ri=" ++ Console.hex64Str shRi.toUInt64 ++
      " s2hsi2=" ++ WifiS2mpu.formatProbeSummary s2Err ++ "\n"

  let wNow ← wRef.get
  let (macOk, macSt, macBytes) ← ioctlRaw wNow WifiWpa.wlcGetVar ("cur_etheraddr".toUTF8.push 0) 64 1000
  let (macHi, macLo) :=
    if macOk && macBytes.size >= 6 then
      let mhi : UInt32 := ((WifiWpa.byteAt macBytes 0).toUInt32 <<< 8) ||| (WifiWpa.byteAt macBytes 1).toUInt32
      let mlo : UInt32 := ((WifiWpa.byteAt macBytes 2).toUInt32 <<< 24) ||| ((WifiWpa.byteAt macBytes 3).toUInt32 <<< 16) |||
                          ((WifiWpa.byteAt macBytes 4).toUInt32 <<< 8) ||| (WifiWpa.byteAt macBytes 5).toUInt32
      (mhi, mlo)
    else (0, 0)
  let (verOk, _, verBytes) ← ioctlRaw wNow WifiWpa.wlcGetVar ("ver".toUTF8.push 0) 200 1000
  let verStr := if verOk then asciiSafeStr verBytes 64 else ""
  let clmChunks ← loadClmBlob wNow ufsArena va0 fw.sb fw.clmIno fw.clmSize
  let upOk ← enableRadioEvents wNow
  let (isupOk, isupSt, isupBytes) ← ioctlRaw wNow WifiWpa.wlcGetVar ("isup".toUTF8.push 0) 8 400
  let isupVal := if isupOk && isupBytes.size >= 4 then WifiWpa.readU32Le isupBytes 0 else 0
  let prof ← WifiKexec.getActiveProfile
  WifiKexec.postRxPool wRef prof.rxPoolCount

  let cPost ← ctrlRef.get
  let cons ← readFwConsTail 160
  let s2p ← WifiS2mpu.probeHsi2S2mpu false
  let wUpdated := { (← wRef.get) with myMacHi := macHi, myMacLo := macLo }
  wRef.set wUpdated
  let line := "WIFI FW BOOT: fw=" ++ fw.fwName ++ "(" ++ Nat.repr fwBytes.toNat ++
    ") cal=" ++ fw.calName ++ "(" ++ Nat.repr calBytes.toNat ++
    ") clm=" ++ fw.clmName ++ ":" ++ Nat.repr clmChunks.toNat ++ "/" ++ Nat.repr fw.clmSize.toNat ++
    " fwpkg=" ++ (if fwpkgOk then "1" else "0") ++
    " sb=" ++ Console.hex64Str sbR ++ " boot=" ++ Console.hex64Str bootR ++
    " fwid=" ++ Console.hex64Str shFid.toUInt64 ++ " ri=" ++ Console.hex64Str shRi.toUInt64 ++
    " s2hsi2=" ++ WifiS2mpu.formatProbeSummary s2p ++
    " MAC=" ++ formatMac macHi macLo ++ " macSt=" ++ Nat.repr macSt.toNat ++
    " WLC_UP=" ++ (if upOk then "1" else "0") ++ " ISUP=" ++ Nat.repr isupVal.toNat ++
    "(" ++ Nat.repr isupSt.toNat ++ ") [" ++ cPost.diagStr ++ "] cons=[" ++ cons ++ "] VER=" ++ verStr ++ "\n"
  let cEnd ← ctrlRef.get
  ctrlRef.set { cEnd with macHi := macHi, macLo := macLo, fwVer := verStr, bootSummary := line, scanGen := cEnd.scanGen + 1, statusMsg := "Wi-Fi Ready" }
  return line

/-- Sets Broadcom Wi-Fi power-save mode via `WLC_SET_PM` (ioctl 86):
    `0 = PM_OFF` (active bulk transfers/joins), `1 = PM_MAX`, `2 = PM_FAST` (idle/sleeping).
    When entering `PM_FAST (2)`, also tunes `pm2_sleep_ret = 100` ms and disables `allmulti`
    (best-effort) so LAN multicast chatter does not defeat radio doze.
    When booted but unassociated, toggles `mpc` (Minimum Power Consumption).
    Returns `false` as a no-op if Wi-Fi is not booted. -/
def setPowerSave (wRef : IO.Ref WifiKexec.WdevState) (pmMode : UInt32) : BaseIO Bool := do
  let c ← ctrlRef.get
  let w ← wRef.get
  if !c.booted || !w.booted then
    return false
  let mode : UInt32 := if pmMode > 2 then 2 else pmMode
  if ← qemuSimRef.get then
    pmModeRef.set mode
    pmSetOkRef.set true
    pmLastStRef.set 0
    if mode == 2 then
      pm2RetOkRef.set true
      pm2RetStRef.set 0
      allmultiOffRef.set true
    return true
  if !w.active then
    let mpcVal : UInt32 := if mode >= 1 then 1 else 0
    let (mOk, mSt) ← setIovarStr32St w "mpc" mpcVal 300
    pmLastStRef.set mSt
    pmSetOkRef.set mOk
    if mOk then pmModeRef.set mode
    return mOk
  if mode == 2 then
    let (rOk, rSt) ← setIovarStr32St w "pm2_sleep_ret" 100 300
    pm2RetOkRef.set rOk
    pm2RetStRef.set rSt
    let (amOk, _) ← setIovarStr32St w "allmulti" 0 300
    if amOk then allmultiOffRef.set true
  else if mode == 1 then
    let (amOk, _) ← setIovarStr32St w "allmulti" 0 300
    if amOk then allmultiOffRef.set true
  let (ok, st) ← setIoctl32St w 86 mode 400
  pmLastStRef.set st
  pmSetOkRef.set ok
  if ok then
    pmModeRef.set mode
  return ok

/-- Toggles Broadcom `WLC_SET_PROMISC` (ioctl 10) safely after boot. -/
def setPromisc (wRef : IO.Ref WifiKexec.WdevState) (enable : Bool) : BaseIO Bool := do
  let c ← ctrlRef.get
  let w ← wRef.get
  if !c.booted || !w.booted then return false
  if ← qemuSimRef.get then
    promiscActiveRef.set enable
    return true
  let (ok, _) ← setIoctl32St w 10 (if enable then 1 else 0) 300
  if ok then
    promiscActiveRef.set enable
  return ok

/-- Current cached Broadcom `WLC_SET_PM` mode (`0 = PM_OFF`, `1 = PM_MAX`, `2 = PM_FAST`). -/
def getPowerSaveMode : BaseIO UInt32 := pmModeRef.get

/-- Privacy-safe summary of Wi-Fi power-save and promiscuous-filter state. -/
def getPowerSaveStatus : BaseIO String := do
  let c ← ctrlRef.get
  let pm ← pmModeRef.get
  let ok ← pmSetOkRef.get
  let st ← pmLastStRef.get
  let rOk ← pm2RetOkRef.get
  let rSt ← pm2RetStRef.get
  let amOff ← allmultiOffRef.get
  let pr ← promiscActiveRef.get
  let prClr ← promiscClearedAfterDhcpRef.get
  let modeStr := if pm == 2 then "PM_FAST" else if pm == 1 then "PM_MAX" else "PM_OFF"
  return "wifi_pm(boot=" ++ (if c.booted then "1" else "0") ++
    ",up=" ++ (if c.isUp then "1" else "0") ++
    ",mode=" ++ Nat.repr pm.toNat ++ "(" ++ modeStr ++ ")" ++
    ",ok=" ++ (if ok then "1" else "0") ++
    ",st=" ++ Nat.repr st.toNat ++
    ",pm2ret=" ++ (if rOk then "100" else "err:" ++ Nat.repr rSt.toNat) ++
    ",amOff=" ++ (if amOff then "1" else "0") ++
    ",promisc=" ++ (if pr then "1" else "0") ++
    ",promisc_clr=" ++ (if prClr then "1" else "0") ++ ")"

/-- Returns whether the Wi-Fi radio is currently up (false when suspended for LTE-only standby). -/
def isRadioUp : BaseIO Bool := do
  return (← ctrlRef.get).isUp

/-- Cleanly powers down Broadcom BCM4390/BCM4383 (`FLOW_RING_DELETE` -> `WLC_DISASSOC` ->
    `LTSSM=0` -> `PERST#=LOW` -> `WL_REG_ON=LOW` -> PHY parked) for true 0 mW LTE-only standby
    and 100% clean cold reboot on next Wi-Fi ON / Scan / Rejoin. -/
def suspendRadioForLteOnly (wRef : IO.Ref WifiKexec.WdevState) : BaseIO String := do
  let c ← ctrlRef.get
  let w ← wRef.get
  wRef.set { w with active := false, dhcpIp := 0 }
  if ← qemuSimRef.get then
    ctrlRef.set { c with isUp := false, flowCreated := false, joinState := 0, statusMsg := "Wi-Fi Off", scanGen := c.scanGen + 1 }
    return "WIFI DOWN: OK (qemu-sim)\n"
  if !c.booted || !w.booted then
    let _ ← WifiPcie.pcie1Powerdown false (WifiPcie.mkStallionPcie1Bus ())
    ctrlRef.set { c with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "", joinState := 0, statusMsg := "Wi-Fi Off", scanGen := c.scanGen + 1 }
    return "WIFI DOWN: OK (not_booted)\n"
  let _ ← WifiPcie.setAspmL1 false
  let delOk ← deleteTxFlowring2 wRef
  let (disOk, disSt) ← setIoctl32St w 52 0 300 -- WLC_DISASSOC = 52
  let pdOk ← WifiPcie.pcie1Powerdown false (WifiPcie.mkStallionPcie1Bus ())
  let wPost ← wRef.get
  wRef.set { wPost with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
  let cPost ← ctrlRef.get
  ctrlRef.set { cPost with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "", joinState := 0, statusMsg := "Wi-Fi Off", scanGen := cPost.scanGen + 1 }
  return "WIFI DOWN: OK flDel=" ++ (if delOk then "1" else "0") ++
    " dis=" ++ (if disOk then "1" else "0") ++ "(" ++ Nat.repr disSt.toNat ++ ")" ++
    " pwrDown=" ++ (if pdOk then "1" else "0") ++ "\n"

/-- Ensures Wi-Fi firmware is booted, awake in L0, and responding to ioctls; auto-recovers
    via a clean UFS cold reboot (~350 ms) if the Broadcom dongle ever trapped or wedged. -/
def ensureRadioAliveOrReboot (scratchBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  if ← qemuSimRef.get then return true
  let c ← ctrlRef.get
  let w ← wRef.get
  if c.booted && w.booted then
    if ← ensureRadioUpCheck wRef then
      return true
  let _ ← bootWifiFromUfs scratchBase isStallion wRef
  let c2 ← ctrlRef.get
  let w2 ← wRef.get
  return c2.booted && w2.booted

def scanWifiForUi (scratchBase sharedBase : UInt64) (isStallion : Bool) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO String := do
  if ← qemuSimRef.get then
    seedQemuSim sharedBase wRef
    return "WIFI SCAN: aps=3 (QEMU Sim)\n"
  let c0 ← ctrlRef.get
  let w0 ← wRef.get
  if w0.booted && !c0.booted then
    return "WIFI SCAN: WARN post_kexec_ctrl_untracked\n"
  if !c0.booted then
    ctrlRef.set { c0 with joinState := 1, statusMsg := "Booting Wi-Fi...", scanGen := c0.scanGen + 1 }
    syncEl1WifiShm sharedBase wRef
  if !(← ensureRadioAliveOrReboot scratchBase isStallion wRef) then
    let cErr ← ctrlRef.get
    ctrlRef.set { cErr with joinState := 4, statusMsg := "Wi-Fi boot err", scanGen := cErr.scanGen + 1 }
    syncEl1WifiShm sharedBase wRef
    return "WIFI SCAN: ERR boot_or_recover_failed\n"
  let w ← wRef.get
  let c1 ← ctrlRef.get
  ctrlRef.set { c1 with joinState := 1, statusMsg := "Scanning...", scanGen := c1.scanGen + 1 }
  syncEl1WifiShm sharedBase wRef
  let (sc0, acc0) ← scanApsRaw w (ByteArray.emptyWithCapacity 0)
  let (sc, acc) ←
    if acc0.evCnt == 0 then do
      -- Zero D2H escan events (e.g. post-MPC radio wakeup needed WLC_UP/event_msgs or ring reset)
      let _ ← enableRadioEvents w
      let (sc1, acc1) ← scanApsRaw w (ByteArray.emptyWithCapacity 0)
      if acc1.evCnt > 0 then
        pure (sc1, acc1)
      else do
        -- Last-resort clean cold-reboot recovery from UFS (~350 ms)
        let wDead ← wRef.get
        wRef.set { wDead with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
        let cDead ← ctrlRef.get
        ctrlRef.set { cDead with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "" }
        let _ ← bootWifiFromUfs scratchBase isStallion wRef
        scanApsRaw (← wRef.get) (ByteArray.emptyWithCapacity 0)
    else
      pure (sc0, acc0)
  let sortedAps := sortScannedApsByRssi acc.aps
  let c2 ← ctrlRef.get
  let jSt : UInt8 := if w.active && w.dhcpIp != 0 then 3 else 0
  let sMsg := if sortedAps.size > 0 then "Found " ++ Nat.repr sortedAps.size ++ " networks" else "No APs found"
  ctrlRef.set { c2 with aps := sortedAps, joinState := jSt, statusMsg := sMsg, scanGen := c2.scanGen + 1 }
  syncEl1WifiShm sharedBase wRef
  return "WIFI SCAN: aps=" ++ Nat.repr sortedAps.size ++ " [" ++ formatApSummaryList sortedAps ++ "] " ++ sc ++ "\n"

def scanWifiDiag (scratchBase sharedBase : UInt64) (isStallion : Bool) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO String :=
  scanWifiForUi scratchBase sharedBase isStallion wRef

/-! ## 4. WPA2-PSK Associate + TX Flowring 2 + RFC 2131 DHCPv4 (`"GJ"`) -/

private def createTxFlowring2
    (wRef : IO.Ref WifiKexec.WdevState) (daHi daLo saHi saLo : UInt32) : BaseIO (Bool × UInt32) := do
  let c ← ctrlRef.get
  if c.flowCreated && c.bssidHi == daHi && c.bssidLo == daLo then return (true, 0)
  if c.flowCreated then
    let _ ← deleteTxFlowring2 wRef
  let prof ← WifiKexec.getActiveProfile
  let ringBytes : UInt64 := prof.txItems.toUInt64 * 48
  let ringClear := if ringBytes < 16384 then 16384 else ringBytes
  Hal.memzero prof.txFlowRingPa ringClear
  Hal.dcacheCivac prof.txFlowRingPa ringClear
  let w ← wRef.get
  wRef.set { w with flowWidx0 := 0, txSlot := 0 }
  WifiKexec.resetTxInFlight
  writeH2dIdx w 2 0
  let rid ← nextCtrlPktId
  let ok ← WifiPcie.buildFlowCreateReq descStagePa rid 2 prof.txItems daHi daLo saHi saLo prof.txFlowRingPa
  if !ok then return (false, 0xEE03)
  submitCtrlDesc w descStagePa 40
  let (flOk, flSt, _) ← pollCtrlCmplLoop w 0 true 1000
  if flOk then
    ctrlRef.set { (← ctrlRef.get) with flowCreated := true, bssidHi := daHi, bssidLo := daLo }
  return (flOk, flSt)

private def sendDhcpPacket
    (wRef : IO.Ref WifiKexec.WdevState) (msgType : UInt8) (macHi : UInt16) (macLo : UInt32)
    (xid reqIp srvIp : UInt32) (clearBcast : Bool) : BaseIO Bool := do
  let mut frm :=
    if msgType == Dhcp.dhcpMsgDiscover then Dhcp.buildDhcpDiscover macHi macLo xid
    else Dhcp.buildDhcpRequest macHi macLo xid reqIp srvIp
  if clearBcast && frm.size >= 54 then
    frm := frm.set! 52 0
    frm := frm.set! 53 0
    frm := frm.set! 40 0
    frm := frm.set! 41 0
  WifiKexec.txEthFrame wRef frm

private def hasPskSupKeyed (jev : @& Array UInt32) : Bool := Id.run do
  for v in jev do
    let et := (v >>> 24) &&& 0xFF
    let st := (v >>> 16) &&& 0xFF
    if et == 46 && st == 6 then return true -- WLC_E_PSK_SUP + WLC_SUP_KEYED (6)
  return false

private partial def pollBssidAssocLoop
    (w : WifiKexec.WdevState) (usePsk : Bool) (tries bssidSeen : UInt32) : BaseIO (Option (UInt32 × UInt32)) := do
  if tries == 0 then return none
  Hal.pumpUsbKeepAlive
  drainCtrlEvents w 250
  let (bOk, _, bOut) ← ioctlRaw w 23 (ByteArray.emptyWithCapacity 0) 6 300 -- WLC_GET_BSSID = 23
  let nz := bOk && bOut.size >= 6 &&
    ((WifiWpa.byteAt bOut 0 ||| WifiWpa.byteAt bOut 1 ||| WifiWpa.byteAt bOut 2 |||
      WifiWpa.byteAt bOut 3 ||| WifiWpa.byteAt bOut 4 ||| WifiWpa.byteAt bOut 5) != 0)
  if nz then
    let cNow ← ctrlRef.get
    let keyed := hasPskSupKeyed cNow.jev
    if usePsk && !keyed && bssidSeen < 6 then
      pollBssidAssocLoop w usePsk (tries - 1) (bssidSeen + 1)
    else
      let bhi : UInt32 := ((WifiWpa.byteAt bOut 0).toUInt32 <<< 8) ||| (WifiWpa.byteAt bOut 1).toUInt32
      let blo : UInt32 := ((WifiWpa.byteAt bOut 2).toUInt32 <<< 24) ||| ((WifiWpa.byteAt bOut 3).toUInt32 <<< 16) |||
                          ((WifiWpa.byteAt bOut 4).toUInt32 <<< 8) ||| (WifiWpa.byteAt bOut 5).toUInt32
      return some (bhi, blo)
  else
    pollBssidAssocLoop w usePsk (tries - 1) 0

private def runDhcpClient (wRef : IO.Ref WifiKexec.WdevState) (macHi : UInt16) (macLo : UInt32) :
    BaseIO (Bool × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := do
  let w0 ← wRef.get
  let xid : UInt32 := 0x5111BEEF + (w0.txSlot &&& 0xFF)
  let mut stage : UInt32 := 0
  let mut offerIp : UInt32 := 0
  let mut srvIp : UInt32 := 0
  let mut myIp : UInt32 := 0
  let mut gwIp : UInt32 := 0
  let mut dnsIp : UInt32 := 0
  let mut maskIp : UInt32 := 0
  let mut rxFrames : UInt32 := 0
  let mut txCmpls : UInt32 := 0
  for ms in [:6000] do
    if stage >= 2 then break
    Hal.pumpUsbKeepAlive
    if (stage == 0 && (ms == 0 || ms == 1000 || ms == 2500 || ms == 4200)) ||
       (stage == 1 && (ms == 0 || (ms % 1000) == 0)) then
      let mtype := if stage == 0 then Dhcp.dhcpMsgDiscover else Dhcp.dhcpMsgRequest
      let clearBcast := (stage == 1) || (ms == 0 || ms == 2500)
      let _ ← sendDhcpPacket wRef mtype macHi macLo xid offerIp srvIp clearBcast
    txCmpls := txCmpls + (← WifiKexec.drainTxCmpl wRef)
    drainCtrlEvents (← wRef.get) 0
    for _ in [:8] do
      match ← WifiKexec.pollRxEth wRef with
      | none => break
      | some eth =>
        rxFrames := rxFrames + 1
        match Dhcp.parseDhcpReply eth xid with
        | none => pure ()
        | some dr =>
          if dr.msgType == Dhcp.dhcpMsgOffer && stage == 0 then
            offerIp := dr.yiaddrBe
            srvIp := dr.serverIdBe
            stage := 1
            let _ ← sendDhcpPacket wRef Dhcp.dhcpMsgRequest macHi macLo xid offerIp srvIp true
          else if dr.msgType == Dhcp.dhcpMsgAck then
            myIp := dr.yiaddrBe
            maskIp := dr.subnetBe
            gwIp := dr.routerBe
            dnsIp := dr.dnsBe
            stage := 2
    Hal.delayMs 1
  return (stage == 2, myIp, maskIp, gwIp, dnsIp, rxFrames, txCmpls)

/-- Resolves the default gateway's real Ethernet MAC via RFC 826 ARP (instead of assuming
    the Wi-Fi AP's BSSID equals the L3 router's MAC, which breaks on bridged/mesh/multi-AP LANs). -/
private partial def resolveGwMacArpPoll
    (wRef : IO.Ref WifiKexec.WdevState) (gwIp : UInt32) (fuel : Nat) :
    BaseIO (Option (UInt32 × UInt32)) := do
  if fuel == 0 then return none
  match ← WifiKexec.pollRxEth wRef with
  | none => return none
  | some eth =>
    WifiKexec.maybeReplyArp wRef eth
    match Dhcp.parseArpFrame eth with
    | some hdr =>
      if hdr.op == Dhcp.arpOperReply && hdr.spa == gwIp && (hdr.shaHi != 0 || hdr.shaLo != 0) then
        return some (hdr.shaHi.toUInt32, hdr.shaLo)
      resolveGwMacArpPoll wRef gwIp (fuel - 1)
    | none => resolveGwMacArpPoll wRef gwIp (fuel - 1)

private partial def resolveGwMacArpLoop
    (wRef : IO.Ref WifiKexec.WdevState) (req : @& ByteArray) (gwIp : UInt32) (iter rem : Nat) :
    BaseIO (UInt32 × UInt32) := do
  if rem == 0 then return (0, 0)
  if iter % 60 == 0 then
    let _ ← WifiKexec.txEthFrame wRef req
    let _ ← WifiKexec.drainTxCmpl wRef
  if (iter &&& 15) == 0 then
    Hal.pumpUsbKeepAlive
  match ← resolveGwMacArpPoll wRef gwIp 8 with
  | some mac => return mac
  | none =>
    Hal.delayMs 2
    resolveGwMacArpLoop wRef req gwIp (iter + 1) (rem - 1)

private def resolveGwMacArp
    (wRef : IO.Ref WifiKexec.WdevState) (macHi : UInt16) (macLo myIp gwIp : UInt32) :
    BaseIO (UInt32 × UInt32) := do
  if myIp == 0 || gwIp == 0 then return (0, 0)
  let req := Dhcp.buildArpRequest macHi macLo myIp gwIp
  resolveGwMacArpLoop wRef req gwIp 0 250

initialize wifiAssocHealthyRef : IO.Ref Bool ← IO.mkRef false

def isAssocHealthy : BaseIO Bool := wifiAssocHealthyRef.get

/-- Non-blocking single-pass drain of BCM4390/BCM4383 D2H control/event rings (0 ms delay!)
    so event buffers never overflow during long background ops such as modem bring-up. -/
def pumpCtrlEventsNonBlock (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  if ← qemuSimRef.get then return ()
  let c ← ctrlRef.get
  let w ← wRef.get
  if !c.booted || !w.booted then return ()
  drainCtrlEvents w 0

private def findCachedApBySsid (aps : @& Array ScannedAp) (ssid : @& ByteArray) : Option ScannedAp := Id.run do
  for i in [:aps.size] do
    if h : i < aps.size then
      if WifiWpa.bytesEq aps[i].ssid ssid then
        return some aps[i]
  return none

private def configureJoinSecurity (w : WifiKexec.WdevState) (psk : @& ByteArray) (useSae : Bool) (preferMfpCap : Bool) :
    BaseIO (UInt32 × String) := do
  let (infOk, infSt) ← setIoctl32St w WifiWpa.wlcSetInfra 1 500
  let authMode : UInt32 := if psk.size > 0 && useSae then WifiWpa.wlAuthSae else WifiWpa.wlAuthOpen
  let (authOk, authSt) ← setIoctl32St w WifiWpa.wlcSetAuth authMode 500
  let mut stepMask : UInt32 := (if infOk then 0x02 else 0) ||| (if authOk then 0x04 else 0)
  if psk.size > 0 then
    let (supOk, supSt) ← setIovarStr32St w "sup_wpa" 1 500
    if supOk then stepMask := stepMask ||| 0x01
    let wantMfp : UInt32 := if useSae then 2 else if preferMfpCap then 1 else 0
    let (mfpOk0, mfpSt0) ← setIovarStr32St w "mfp" wantMfp
    let mfpSt ←
      if !mfpOk0 && wantMfp == 1 then
        let (_, stFb) ← setIovarStr32St w "mfp" 0
        pure stFb
      else
        pure mfpSt0
    let (_, eapvSt) ← setIovarStr32St w "sup_wpa2_eapver" 0xFFFFFFFF
    let (_, eaprSt) ← setIovarStr32St w "eap_restrict" 0
    let (wsecOk, wsecSt) ← setIoctl32St w WifiWpa.wlcSetWsec WifiWpa.aesEnabled 500
    if wsecOk then stepMask := stepMask ||| 0x08
    let wantWpaAuth : UInt32 := if useSae then WifiWpa.wpa3AuthSaePsk else WifiWpa.wpa2AuthPsk
    let (wpaOk, wpaSt) ← setIoctl32St w WifiWpa.wlcSetWpaAuth wantWpaAuth 500
    if wpaOk then stepMask := stepMask ||| 0x10
    -- Broadcom BCM4390/BCM4383 uses WLC_SET_WSEC_PMK (WSEC_PASSPHRASE) for both WPA2-PSK and
    -- on-chip WPA3-SAE (`sae_password` iovar returns BCME_UNSUPPORTED -23 on BCM4390).
    let pmkDesc := descStagePa
    let tid ← nextTransId
    let rid ← nextCtrlPktId
    let reqPa := ioctlReqPaOf (← activeDmaBase)
    let pmkStaged ← WifiWpa.stageWsecPmkAndScrub pmkDesc reqPa psk rid tid
    let mut pmkSt : UInt32 := 0xEEEE
    if pmkStaged then
      Hal.dcacheCivac reqPa 320
      postIoctlRespBuf w
      submitCtrlDesc w pmkDesc 40
      let (pmkOk, pst, _) ← pollCtrlCmplLoop w tid false 800
      pmkSt := pst
      if pmkOk then stepMask := stepMask ||| 0x20
    WifiWpa.scrubPmkDma reqPa
    Hal.dcacheCivac reqPa 512
    stepMask := stepMask ||| 0x40
    let secDiag := "sec(" ++ (if useSae then "sae," else "psk,") ++
      "inf=" ++ Nat.repr infSt.toNat ++ ",au=" ++ Nat.repr authSt.toNat ++
      ",sup=" ++ Nat.repr supSt.toNat ++ ",mfp=" ++ Nat.repr mfpSt.toNat ++
      ",ev=" ++ Nat.repr eapvSt.toNat ++ ",er=" ++ Nat.repr eaprSt.toNat ++
      ",ws=" ++ Nat.repr wsecSt.toNat ++ ",wa=" ++ Nat.repr wpaSt.toNat ++
      ",pmk=" ++ Nat.repr pmkSt.toNat ++ ")"
    return (stepMask, secDiag)
  else
    let _ ← setIovarStr32 w "sup_wpa" 0
    let _ ← setIovarStr32 w "mfp" 0
    let _ ← setIovarStr32 w "eap_restrict" 0
    let _ ← setIoctl32 w WifiWpa.wlcSetWsec 0
    let _ ← setIoctl32 w WifiWpa.wlcSetWpaAuth 0
    return (stepMask, "sec(open)")

private def tryBssidJoin (w : WifiKexec.WdevState) (ssidPay bssid : @& ByteArray) (chanspec : UInt16) (hasPsk : Bool) :
    BaseIO (Option (UInt32 × UInt32) × UInt32 × UInt32 × UInt32) := do
  let mut jvSt : UInt32 := 0xEEEE
  let mut ejSt : UInt32 := 0xEEEE
  let mut ej70St : UInt32 := 0xEEEE
  let mut jTriedOk := false
  let mut bssidOpt : Option (UInt32 × UInt32) := none
  if bssid.size == 6 then
    let mut jp52 := WifiWpa.appendBytes ("join".toUTF8.push 0) ssidPay
    jp52 := WifiWpa.appendBytes jp52 bssid
    jp52 := WifiWpa.pushLe16 jp52 0
    jp52 := WifiWpa.pushLe32 jp52 1
    jp52 := WifiWpa.pushLe16 jp52 chanspec
    jp52 := WifiWpa.pushLe16 jp52 0
    let (jOk, jSt, _) ← ioctlRaw w WifiWpa.wlcSetVar jp52 jp52.size.toUInt32 1200
    jvSt := jSt
    if jOk then
      jTriedOk := true
      bssidOpt ← pollBssidAssocLoop w hasPsk 20 0
    if !jTriedOk then
      let mut ej72 := WifiWpa.appendBytes ("join".toUTF8.push 0) ssidPay
      ej72 := WifiWpa.pushLe32 ej72 0
      for _ in [:4] do ej72 := WifiWpa.pushLe32 ej72 0xFFFFFFFF
      ej72 := WifiWpa.appendBytes ej72 bssid
      ej72 := WifiWpa.pushLe16 ej72 0
      ej72 := WifiWpa.pushLe32 ej72 1
      ej72 := WifiWpa.pushLe16 ej72 chanspec
      let ej70 := ej72
      ej72 := WifiWpa.pushLe16 ej72 0
      let (eOk, eSt, _) ← ioctlRaw w WifiWpa.wlcSetVar ej72 ej72.size.toUInt32 1200
      ejSt := eSt
      if eOk then
        jTriedOk := true
        bssidOpt ← pollBssidAssocLoop w hasPsk 20 0
      else
        let (pOk, pSt, _) ← ioctlRaw w WifiWpa.wlcSetVar ej70 ej70.size.toUInt32 1200
        ej70St := pSt
        if pOk then
          jTriedOk := true
          bssidOpt ← pollBssidAssocLoop w hasPsk 20 0
  return (bssidOpt, jvSt, ejSt, ej70St)

def joinWifiAndDhcp
    (scratchBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState)
    (devKey : UInt64) (ssid psk : @& ByteArray) (sharedBase : UInt64 := 0)
    (powerDownIfMissing : Bool := false) : BaseIO String := do
  if ssid.size == 0 || ssid.size > 32 || psk.size > 64 then
    return "WIFI JOIN: ERR bad_args\n"
  let effShared ←
    if sharedBase != 0 then pure sharedBase
    else do
      let st0 ← stRef.get
      pure st0.sharedBase
  let setFail := fun (msg : String) => do
    let cF ← ctrlRef.get
    ctrlRef.set { cF with joinState := 4, statusMsg := msg, scanGen := cF.scanGen + 1 }
    syncEl1WifiShm effShared wRef
  let c0 ← ctrlRef.get
  let w0 ← wRef.get
  if c0.booted && c0.flowCreated && WifiWpa.bytesEq c0.curSsid ssid && w0.active && w0.dhcpIp != 0 then
    let wUpd : WifiKexec.WdevState := { w0 with devKey := devKey }
    wRef.set wUpd
    let st ← stRef.get
    WifiKexec.syncCtrlNet st.sharedBase wUpd
    WifiKexec.sendGratuitousArp wRef
    let _ ← WifiKexec.drainTxCmpl wRef
    let cFast ← ctrlRef.get
    let macHi := cFast.macHi
    let macLo := cFast.macLo
    let bssidHi := cFast.bssidHi
    let bssidLo := cFast.bssidLo
    ctrlRef.set { cFast with joinState := 3, statusMsg := "Connected", scanGen := cFast.scanGen + 1 }
    syncEl1WifiShm effShared wRef
    return "WIFI JOIN: OK MAC=" ++ formatMac macHi macLo ++
      " BSSID=" ++ formatMac bssidHi bssidLo ++ " FLOW2=1 IP=" ++ formatIpv4 w0.dhcpIp ++
      " MASK=" ++ formatIpv4 w0.dhcpMask ++ " GW=" ++ formatIpv4 w0.gwIp ++
      " DNS=" ++ formatIpv4 w0.dnsIp ++ " SDV1=5111\n"
  let cachedAp? := findCachedApBySsid c0.aps ssid
  let c0b ← ctrlRef.get
  ctrlRef.set { c0b with curSsid := ssid, joinState := 2, statusMsg := "Joining...", scanGen := c0b.scanGen + 1 }
  syncEl1WifiShm effShared wRef
  if !(← ensureRadioAliveOrReboot scratchBase isStallion wRef) then
    setFail "Wi-Fi boot err"
    return "WIFI JOIN: ERR boot_or_recover_failed\n"
  let c1 ← ctrlRef.get
  if c1.macHi == 0 && c1.macLo == 0 then
    setFail "No MAC"
    return "WIFI JOIN: ERR no_mac\n"

  let _ ← deleteTxFlowring2 wRef
  let w ← wRef.get
  -- Always leave any prior BSS cleanly before scanning or reconfiguring
  -- mfp/wpa_auth (prevents BCME_BUSY -14 and stale channel locks when switching networks).
  let _ ← setIoctl32St w 52 0 400 -- WLC_DISASSOC = 52
  drainCtrlEvents w 120
  ctrlRef.set { (← ctrlRef.get) with jev := #[] }
  wRef.set { (← wRef.get) with active := false, dhcpIp := 0 }
  let (_, up2St) ← setIoctl32St w WifiWpa.wlcUp 0 800

  let mut ssidPay := WifiWpa.pushLe32 (ByteArray.emptyWithCapacity 36) ssid.size.toUInt32
  ssidPay := WifiWpa.appendBytes ssidPay ssid
  ssidPay := WifiWpa.pushZeros ssidPay (32 - ssid.size)

  -- Fast path: if UI scan already cached BSSID + chanspec for this SSID, skip redundant 9s pre-scan!
  let useCachedFast :=
    !powerDownIfMissing &&
    match cachedAp? with
    | some cap => cap.bssid.size == 6 && cap.chanspec != 0
    | none => false
  let (preScan, scanAcc) ←
    if useCachedFast then pure ("cached_ap", ({} : EscanAcc))
    else scanApsRaw w ssid
  if scanAcc.aps.size > 0 then
    let cAp ← ctrlRef.get
    ctrlRef.set { cAp with aps := sortScannedApsByRssi scanAcc.aps }
  let (effMatched, effBssid, effChanspec, effRsn) :=
    if scanAcc.matched && scanAcc.mBssid.size == 6 then
      (true, scanAcc.mBssid, scanAcc.mChanspec, scanAcc.mRsn)
    else
      match cachedAp? with
      | some cap =>
        if cap.bssid.size == 6 then (true, cap.bssid, cap.chanspec, cap.rsnFlags)
        else (false, ByteArray.emptyWithCapacity 0, 0, cap.rsnFlags)
      | none => (false, ByteArray.emptyWithCapacity 0, 0, 0)

  if !effMatched && powerDownIfMissing && scanAcc.done && !scanAcc.matched then
    -- Background saved-SSID rejoin: AP confirmed not in range -> park Wi-Fi at 0 mW.
    let _ ← deleteTxFlowring2 wRef
    let _ ← WifiPcie.pcie1Powerdown false (WifiPcie.mkStallionPcie1Bus ())
    let wOor ← wRef.get
    wRef.set { wOor with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
    let cOor ← ctrlRef.get
    ctrlRef.set { cOor with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "", joinState := 4, statusMsg := "AP not in range", scanGen := cOor.scanGen + 1 }
    syncEl1WifiShm effShared wRef
    return "WIFI JOIN: ERR not_in_range " ++ preScan ++ "\n"

  let isSaeOnly := psk.size > 0 && (effRsn &&& 0x03) == 0x02
  let hasSae := psk.size > 0 && (effRsn &&& 0x02) != 0
  let (stepMask0, secDiag0) ← configureJoinSecurity w psk isSaeOnly hasSae
  let mut stepMask := stepMask0
  let mut secDiag := secDiag0

  let (bssidOpt0, jvSt0, ejSt0, ej70St0) ←
    if effMatched then tryBssidJoin w ssidPay effBssid effChanspec (psk.size > 0)
    else pure (none, 0xEEEE, 0xEEEE, 0xEEEE)
  let mut bssidOpt := bssidOpt0
  let mut jvSt := jvSt0
  let mut ejSt := ejSt0
  let mut ej70St := ej70St0

  -- If WPA2/WPA3-transitional failed on WPA2-PSK, retry once with Broadcom on-chip WPA3-SAE!
  if bssidOpt.isNone && hasSae && !isSaeOnly && effMatched then
    let (smSae, sdSae) ← configureJoinSecurity w psk true true
    stepMask := smSae
    secDiag := sdSae
    let (boSae, jvS, ejS, ej70S) ← tryBssidJoin w ssidPay effBssid effChanspec true
    bssidOpt := boSae
    jvSt := jvS
    ejSt := ejS
    ej70St := ej70S

  let mut gs0Len : UInt32 := 0
  let mut gs0St : UInt32 := 0xEEEE
  let mut sidStSave : UInt32 := 0xEEEE
  if bssidOpt.isNone then
    let _ ← setIoctl32 w 185 20 300 -- WLC_SET_SCAN_CHANNEL_TIME
    let _ ← setIoctl32 w 258 30 300 -- WLC_SET_SCAN_PASSIVE_TIME
    let (sidOk, sidSt, _) ← ioctlRaw w WifiWpa.wlcSetSsid ssidPay 36 1200
    sidStSave := sidSt
    if !sidOk then
      setFail ("set_ssid st=" ++ Nat.repr sidSt.toNat)
      return "WIFI JOIN: ERR set_ssid st=" ++ Nat.repr sidSt.toNat ++ " up2=" ++ Nat.repr up2St.toNat ++
        " jv=" ++ Nat.repr jvSt.toNat ++ " ej=" ++ Nat.repr ejSt.toNat ++ " ej70=" ++ Nat.repr ej70St.toNat ++
        " step=" ++ Console.hex64Str stepMask.toUInt64 ++ " " ++ secDiag ++ "\n"
    stepMask := stepMask ||| 0x80
    let (_, gSt0, gs0Bytes) ← ioctlRaw w 25 (ByteArray.emptyWithCapacity 0) 36 300
    gs0St := gSt0
    gs0Len := if gs0Bytes.size >= 4 then WifiWpa.readU32Le gs0Bytes 0 else 0
    bssidOpt ← pollBssidAssocLoop w (psk.size > 0) 24 0

  let some (bhi, blo) := bssidOpt
    | do
      let cDiag ← ctrlRef.get
      let mut jevStr := ""
      for v in cDiag.jev do
        jevStr := jevStr ++ (if jevStr == "" then "" else ",") ++ Console.hex64Str v.toUInt64
      let (_, gsSt, gsBytes) ← ioctlRaw w 25 (ByteArray.emptyWithCapacity 0) 36 400 -- WLC_GET_SSID = 25
      let gsLen := if gsBytes.size >= 4 then WifiWpa.readU32Le gsBytes 0 else 0
      let (_, bssSt, bssBytes) ← ioctlRaw w WifiWpa.wlcGetVar ("bss".toUTF8.push 0) 8 300
      let bssVal := if bssBytes.size >= 4 then WifiWpa.readU32Le bssBytes 0 else 0xEEEE
      let (_, chSt, chBytes) ← ioctlRaw w 29 (ByteArray.emptyWithCapacity 0) 16 300 -- WLC_GET_CHANNEL = 29
      let chVal := if chBytes.size >= 4 then WifiWpa.readU32Le chBytes 0 else 0xEEEE
      let cons ← readFwConsTail 200
      setFail "Assoc timeout"
      return "WIFI JOIN: ERR assoc_timeout step=" ++ Console.hex64Str stepMask.toUInt64 ++
        " " ++ secDiag ++ " up2=" ++ Nat.repr up2St.toNat ++ " sid=" ++ Nat.repr sidStSave.toNat ++
        " jv=" ++ Nat.repr jvSt.toNat ++ " ej=" ++ Nat.repr ejSt.toNat ++ " ej70=" ++ Nat.repr ej70St.toNat ++
        " gs0=" ++ Nat.repr gs0Len.toNat ++ "(" ++ Nat.repr gs0St.toNat ++ ")" ++
        " gsLen=" ++ Nat.repr gsLen.toNat ++ "(" ++ Nat.repr gsSt.toNat ++ ")" ++
        " bss=" ++ Nat.repr bssVal.toNat ++ "(" ++ Nat.repr bssSt.toNat ++ ")" ++
        " ch=" ++ Nat.repr chVal.toNat ++ "(" ++ Nat.repr chSt.toNat ++ ")" ++
        " [" ++ cDiag.diagStr ++ "] jev=[" ++ jevStr ++ "] " ++ preScan ++ " cons=[" ++ cons ++ "]\n"

  let _ ← setIovarStr32 w "arp_ol" 0 300
  let _ ← setIovarStr32 w "allmulti" 1 300
  let _ ← setIovarStr32 w "eap_restrict" 0 300
  let promiscVal : UInt32 := if (!isStallion && !hasSae) || (← promiscFallbackRef.get) then 1 else 0
  let (promOk, _) ← setIoctl32St w 10 promiscVal 300 -- WLC_SET_PROMISC (BCM4390 uses 1; BCM4383 defaults to 0)
  let mut promiscOn := promiscVal != 0 && promOk
  promiscActiveRef.set promiscOn
  promiscClearedAfterDhcpRef.set false

  let (flOk, flSt) ← createTxFlowring2 wRef bhi blo c1.macHi c1.macLo
  if !flOk then
    setFail ("Flow2 st=" ++ Nat.repr flSt.toNat)
    return "WIFI JOIN: ERR flow2 st=" ++ Nat.repr flSt.toNat ++ " BSSID=" ++ formatMac bhi blo ++ "\n"

  let (dhcpOk0, myIp0, maskIp0, gwIp0, dnsIp0, rxCnt0, txCnt0) ←
    runDhcpClient wRef c1.macHi.toUInt16 c1.macLo
  let (dhcpOk, myIp, maskIp, gwIp, dnsIp, rxCnt, txCnt) ←
    if !dhcpOk0 || myIp0 == 0 then do
      Hal.delayMs 400
      for _ in [:32] do
        if (← WifiKexec.pollRxEth wRef).isNone then break
      if promiscVal == 0 then
        let (pRetryOk, _) ← setIoctl32St w 10 1 300 -- WLC_SET_PROMISC = 1 retry fallback
        if pRetryOk then
          promiscOn := true
          promiscActiveRef.set true
        Hal.delayMs 20
      runDhcpClient wRef c1.macHi.toUInt16 c1.macLo
    else
      pure (dhcpOk0, myIp0, maskIp0, gwIp0, dnsIp0, rxCnt0, txCnt0)
  if !dhcpOk || myIp == 0 then
    let cDiag ← ctrlRef.get
    let mut jevStr := ""
    for v in cDiag.jev do
      jevStr := jevStr ++ (if jevStr == "" then "" else ",") ++ Console.hex64Str v.toUInt64
    let cons ← readFwConsTail 200
    setFail "DHCP timeout"
    return "WIFI JOIN: ERR dhcp rx=" ++ Nat.repr rxCnt.toNat ++ " txc=" ++ Nat.repr txCnt.toNat ++
      " MAC=" ++ formatMac c1.macHi c1.macLo ++ " BSSID=" ++ formatMac bhi blo ++
      " " ++ secDiag ++ " jev=[" ++ jevStr ++ "] cons=[" ++ cons ++ "]\n"

  if promiscOn then
    let (clrOk, _) ← setIoctl32St w 10 0 300 -- Clear WLC_SET_PROMISC after DHCP succeeds
    if clrOk then
      promiscActiveRef.set false
      promiscClearedAfterDhcpRef.set true

  let wNow ← wRef.get
  let effMask := if maskIp != 0 then maskIp else 0xFFFFFF00
  let wPre : WifiKexec.WdevState := { wNow with
    active   := true
    devKey   := devKey
    dhcpIp   := myIp
    dhcpMask := effMask
    gwIp     := gwIp
    dnsIp    := dnsIp
    myMacHi  := c1.macHi
    myMacLo  := c1.macLo
    gwMacHi  := 0
    gwMacLo  := 0
  }
  wRef.set wPre
  WifiKexec.sendGratuitousArp wRef
  let _ ← WifiKexec.drainTxCmpl wRef
  let (gwMacHi, gwMacLo) ← resolveGwMacArp wRef c1.macHi.toUInt16 c1.macLo myIp gwIp
  let wAfter ← wRef.get
  let wFinal : WifiKexec.WdevState := { wAfter with
    gwMacHi  := gwMacHi
    gwMacLo  := gwMacLo
  }
  wRef.set wFinal
  let st ← stRef.get
  WifiKexec.syncCtrlNet st.sharedBase wFinal
  Hal.delayMs 10
  WifiKexec.sendGratuitousArp wRef
  let _ ← WifiKexec.drainTxCmpl wRef
  let cDone ← ctrlRef.get
  ctrlRef.set { cDone with curSsid := ssid, joinState := 3, statusMsg := "Connected", scanGen := cDone.scanGen + 1 }
  let _ ← setPowerSave wRef 2
  setSavedCreds true devKey ssid psk
  wifiAssocHealthyRef.set true
  syncEl1WifiShm effShared wRef

  return "WIFI JOIN: OK MAC=" ++ formatMac c1.macHi c1.macLo ++
    " BSSID=" ++ formatMac bhi blo ++ " FLOW2=1 IP=" ++ formatIpv4 myIp ++
    " MASK=" ++ formatIpv4 effMask ++ " GW=" ++ formatIpv4 gwIp ++
    " DNS=" ++ formatIpv4 dnsIp ++ " SDV1=5111" ++
    " GWARP=" ++ (if (gwMacHi ||| gwMacLo) != 0 then "1" else "0") ++ "\n"

def joinWifiFromEl1Shm
    (scratchBase sharedBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState) : BaseIO String := do
  if sharedBase == 0 then return "WIFI JOIN: ERR no_shared\n"
  let reqPa := sharedBase + 1536
  Hal.dcacheCivac reqPa 128
  let sl := (← Hal.rd8 reqPa).toNat
  let pl := (← Hal.rd8 (reqPa + 1)).toNat
  let ssid ← if sl > 0 && sl <= 32 then Hal.readBytes (reqPa + 4) sl.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  let psk  ← if pl > 0 && pl <= 64 then Hal.readBytes (reqPa + 36) pl.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  Hal.memzero reqPa 128
  Hal.dcacheCivac reqPa 128
  if ssid.size == 0 || ssid.size > 32 || pl > 64 then
    let cBad ← ctrlRef.get
    ctrlRef.set { cBad with joinState := 4, statusMsg := "Invalid SSID/PSK", scanGen := cBad.scanGen + 1 }
    syncEl1WifiShm sharedBase wRef
    return "WIFI JOIN: ERR bad_el1_req\n"
  let w0 ← wRef.get
  if ← qemuSimRef.get then
    let cOk ← ctrlRef.get
    ctrlRef.set { cOk with booted := true, curSsid := ssid, joinState := 3, scanGen := cOk.scanGen + 1, statusMsg := "Connected (QEMU Sim)" }
    syncEl1WifiShm sharedBase wRef
    return "WIFI JOIN: OK (QEMU Sim)\n"
  let effKey ←
    if w0.devKey != 0 then pure w0.devKey
    else do
      let t ← Hal.cntpct
      pure ((t ^^^ 0x5111CAFE12345678) ||| 1)
  joinWifiAndDhcp scratchBase isStallion wRef stRef effKey ssid psk sharedBase

/-- Bounded check (`WLC_GET_BSSID`) verifying the Broadcom firmware is still associated with its AP.
    Returns `false` when Wi-Fi is inactive, unbooted, or disassociated so EL2 can automatically
    fail over to LTE `rmnet0`. -/
def checkAssocAlive (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  if ← qemuSimRef.get then
    wifiAssocHealthyRef.set true
    return true
  let c ← ctrlRef.get
  let w ← wRef.get
  if !c.booted || !w.booted || !w.active || w.dhcpIp == 0 then
    wifiAssocHealthyRef.set false
    return false
  let (bOk, bSt, bOut) ← ioctlRaw w 23 (ByteArray.emptyWithCapacity 0) 6 500 -- WLC_GET_BSSID = 23
  if !bOk || bSt != 0 || bOut.size < 6 then
    wifiAssocHealthyRef.set false
    return false
  let nz := (WifiWpa.byteAt bOut 0 ||| WifiWpa.byteAt bOut 1 ||| WifiWpa.byteAt bOut 2 |||
             WifiWpa.byteAt bOut 3 ||| WifiWpa.byteAt bOut 4 ||| WifiWpa.byteAt bOut 5) != 0
  wifiAssocHealthyRef.set nz
  return nz

/-- Tears down a dead Wi-Fi association after link loss so `Modem.netCfg`, Beeper, Winnow, and SIP
    immediately route over LTE `rmnet0`, while leaving `wifiEnRef` enabled for automatic failback. -/
def dropLinkForLteFailover (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  wifiAssocHealthyRef.set false
  let w ← wRef.get
  let wDown : WifiKexec.WdevState := { w with active := false, dhcpIp := 0 }
  wRef.set wDown
  if sharedBase != 0 then
    WifiKexec.syncCtrlNet sharedBase wDown
  let c ← ctrlRef.get
  if !(← qemuSimRef.get) && c.booted && w.booted then
    let _ ← WifiPcie.setAspmL1 false
    let _ ← deleteTxFlowring2 wRef
    let _ ← setIoctl32St w 52 0 300 -- WLC_DISASSOC = 52
    let _ ← WifiPcie.pcie1Powerdown false (WifiPcie.mkStallionPcie1Bus ())
  let wPost ← wRef.get
  wRef.set { wPost with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
  let cPost ← ctrlRef.get
  ctrlRef.set { cPost with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "", joinState := 4, statusMsg := "Wi-Fi lost -> LTE", scanGen := cPost.scanGen + 1 }
  syncEl1WifiShm sharedBase wRef

/-- Checks whether the saved SSID is back in range when Wi-Fi is enabled but unassociated (e.g.
    roaming on LTE). Keeps `w.active = false` during the scan so active LTE traffic is undisturbed,
    boots Wi-Fi if cold, joins immediately on match, or re-parks in `mpc=1` + PCIe1 ASPM L1 otherwise. -/
def tryAutoRejoinSaved
    (scratchBase sharedBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState) : BaseIO Bool := do
  if ← qemuSimRef.get then return false
  let (autoJoin, devKey, ssid, psk) ← getSavedCreds
  if !autoJoin || ssid.size == 0 then return false
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then return true
  if !(← ensureRadioAliveOrReboot scratchBase isStallion wRef) then return false
  let wUp ← wRef.get
  let (_, scanAcc0) ← scanApsRaw wUp ssid
  let scanAcc ←
    if scanAcc0.evCnt == 0 then do
      let _ ← enableRadioEvents wUp
      let (_, scanAcc1) ← scanApsRaw wUp ssid
      if scanAcc1.evCnt > 0 then pure scanAcc1
      else do
        let wDead ← wRef.get
        wRef.set { wDead with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
        let cDead ← ctrlRef.get
        ctrlRef.set { cDead with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "" }
        let _ ← bootWifiFromUfs scratchBase isStallion wRef
        let (_, scanAcc2) ← scanApsRaw (← wRef.get) ssid
        pure scanAcc2
    else
      pure scanAcc0
  if scanAcc.matched then
    let wCur ← wRef.get
    let effKey := if devKey != 0 then devKey else wCur.devKey
    let _ ← joinWifiAndDhcp scratchBase isStallion wRef stRef effKey ssid psk sharedBase true
    let wPost ← wRef.get
    return wPost.active && wPost.dhcpIp != 0
  else
    let _ ← WifiPcie.pcie1Powerdown false (WifiPcie.mkStallionPcie1Bus ())
    let wNow ← wRef.get
    wRef.set { wNow with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
    let cNow ← ctrlRef.get
    ctrlRef.set { cNow with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "" }
    return false

/-- Renews DHCPv4 lease on an active association (Settings Wi-Fi Picker `"DHCP"` button, `actId=15`),
    or falls back to rejoining the saved network if currently unassociated. -/
def renewDhcpOrRejoin
    (scratchBase sharedBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState) : BaseIO Bool := do
  if ← qemuSimRef.get then
    syncEl1WifiShm sharedBase wRef
    return true
  let c ← ctrlRef.get
  let w ← wRef.get
  if c.booted && c.flowCreated && w.booted && w.active then
    let _ ← WifiPcie.setAspmL1 false
    let _ ← setPowerSave wRef 0
    ctrlRef.set { c with joinState := 2, statusMsg := "Renewing DHCP...", scanGen := c.scanGen + 1 }
    syncEl1WifiShm sharedBase wRef
    let (ok, myIp, maskIp, gwIp, dnsIp, _, _) ← runDhcpClient wRef c.macHi.toUInt16 c.macLo
    if ok && myIp != 0 then
      let wNow ← wRef.get
      let effMask := if maskIp != 0 then maskIp else 0xFFFFFF00
      let wFinal : WifiKexec.WdevState := { wNow with
        active := true
        dhcpIp := myIp
        dhcpMask := effMask
        gwIp := gwIp
        dnsIp := dnsIp
      }
      wRef.set wFinal
      let st ← stRef.get
      WifiKexec.syncCtrlNet st.sharedBase wFinal
      WifiKexec.sendGratuitousArp wRef
      let _ ← WifiKexec.drainTxCmpl wRef
      let cDone ← ctrlRef.get
      ctrlRef.set { cDone with joinState := 3, statusMsg := "DHCP Renewed", scanGen := cDone.scanGen + 1 }
      let _ ← setPowerSave wRef 2
      syncEl1WifiShm sharedBase wRef
      return true
    else
      let cFail ← ctrlRef.get
      ctrlRef.set { cFail with joinState := (if w.dhcpIp != 0 then 3 else 4), statusMsg := "DHCP retry failed", scanGen := cFail.scanGen + 1 }
      let _ ← setPowerSave wRef 2
      syncEl1WifiShm sharedBase wRef
      return false
  let ok ← tryAutoRejoinSaved scratchBase sharedBase isStallion wRef stRef
  syncEl1WifiShm sharedBase wRef
  return ok

/-! ## 5. Non-Blocking `WifiAsyncJob` (Tick-Driven eScan / Auto-Rejoin / DHCP Renew) -/

private inductive WifiAsyncState where
  | idle
  | scan (acc : EscanAcc) (targetSsid : ByteArray) (rejoinSaved retried : Bool) (deadlineMs lastUiSyncMs : UInt64)
  | dhcp (xid : UInt32) (stage : UInt32) (offerIp srvIp : UInt32) (deadlineMs nextTxMs : UInt64) (sharedBase : UInt64)
  deriving Inhabited

initialize wifiAsyncRef : IO.Ref WifiAsyncState ← IO.mkRef .idle

def isWifiAsyncActive : BaseIO Bool := do
  match ← wifiAsyncRef.get with
  | .idle => return false
  | _ => return true

private def triggerEscanIoctl (w : WifiKexec.WdevState) : BaseIO Bool := do
  match WifiWpa.buildIoctlGetVar WifiWpa.varTagEscan 1 1 (ioctlReqPaOf (← activeDmaBase)) with
  | some frame =>
    let pay := WifiWpa.sliceBytes frame 40 (frame.size - 40)
    let (ok1, _, _) ← ioctlRaw w WifiWpa.wlcSetVar pay pay.size.toUInt32 500
    if ok1 then return true
  | none => pure ()
  for ver in ([3, 4] : List UInt8) do
    let evx := mkEscanVerPayload ver
    let (okV, _, _) ← ioctlRaw w WifiWpa.wlcSetVar evx evx.size.toUInt32 500
    if okV then return true
  return false

/-- Starts a non-blocking Wi-Fi eScan (for Settings UI or background saved-SSID rejoin) driven
    by `stepWifiAsync` in `runHwInteractiveLoop` (eliminates the 3.5s `scanApsRaw` freeze!). -/
def startScanAsync (scratchBase sharedBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (rejoinSaved : Bool := false) : BaseIO Bool := do
  if ← isWifiAsyncActive then return true
  if ← qemuSimRef.get then
    if !rejoinSaved then seedQemuSim sharedBase wRef
    return false
  let (autoJoin, _, savedSsid, _) ← getSavedCreds
  if rejoinSaved && (!autoJoin || savedSsid.size == 0) then return false
  let w0 ← wRef.get
  if rejoinSaved && w0.active && w0.dhcpIp != 0 then return false
  let c0 ← ctrlRef.get
  if !rejoinSaved && w0.booted && !c0.booted then return false
  if ← WifiPcie.isAspmL1Enabled then
    let _ ← WifiPcie.setAspmL1 false
  if !(← ensureRadioAliveOrReboot scratchBase isStallion wRef) then
    if !rejoinSaved then
      let cErr ← ctrlRef.get
      ctrlRef.set { cErr with joinState := 4, statusMsg := "Wi-Fi boot err", scanGen := cErr.scanGen + 1 }
      syncEl1WifiShm sharedBase wRef
    return false
  let w ← wRef.get
  if !rejoinSaved then
    let c1 ← ctrlRef.get
    ctrlRef.set { c1 with joinState := 1, statusMsg := "Scanning...", scanGen := c1.scanGen + 1 }
    syncEl1WifiShm sharedBase wRef
  if !(← triggerEscanIoctl w) then
    let _ ← enableRadioEvents w
    if !(← triggerEscanIoctl w) then
      if rejoinSaved then
        let _ ← WifiPcie.pcie1Powerdown false (WifiPcie.mkStallionPcie1Bus ())
        let wNow ← wRef.get
        wRef.set { wNow with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
        let cNow ← ctrlRef.get
        ctrlRef.set { cNow with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "" }
      else
        let cErr ← ctrlRef.get
        ctrlRef.set { cErr with joinState := 4, statusMsg := "Scan trigger failed", scanGen := cErr.scanGen + 1 }
        syncEl1WifiShm sharedBase wRef
      return false
  let now ← Hal.timeMs
  let tgt := if rejoinSaved then savedSsid else ByteArray.emptyWithCapacity 0
  wifiAsyncRef.set (.scan {} tgt rejoinSaved false (now + 11000) now)
  return true

/-- Starts a non-blocking DHCPv4 renewal on an active Wi-Fi association (eliminates the 6s
    `runDhcpClient` freeze!). -/
def startDhcpAsync (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  if ← isWifiAsyncActive then return true
  if ← qemuSimRef.get then
    syncEl1WifiShm sharedBase wRef
    return false
  let c ← ctrlRef.get
  let w ← wRef.get
  if !(c.booted && c.flowCreated && w.booted) then return false
  let _ ← WifiPcie.setAspmL1 false
  let _ ← setPowerSave wRef 0
  ctrlRef.set { c with joinState := 2, statusMsg := "Renewing DHCP...", scanGen := c.scanGen + 1 }
  syncEl1WifiShm sharedBase wRef
  let xid : UInt32 := 0x5111BEEF + (w.txSlot &&& 0xFF)
  let _ ← sendDhcpPacket wRef Dhcp.dhcpMsgDiscover c.macHi.toUInt16 c.macLo xid 0 0 true
  let now ← Hal.timeMs
  wifiAsyncRef.set (.dhcp xid 0 0 0 (now + 6000) (now + 1000) sharedBase)
  return true

/-- Feeds an incoming Wi-Fi Ethernet frame into the non-blocking DHCP renew state machine. -/
def onWifiRxEth (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState) (eth : @& ByteArray) : BaseIO Bool := do
  match ← wifiAsyncRef.get with
  | .dhcp xid stage _offerIp _srvIp deadlineMs _nextTxMs sharedBase =>
    match Dhcp.parseDhcpReply eth xid with
    | none => return false
    | some dr =>
      let c ← ctrlRef.get
      if dr.msgType == Dhcp.dhcpMsgOffer && stage == 0 then
        let _ ← sendDhcpPacket wRef Dhcp.dhcpMsgRequest c.macHi.toUInt16 c.macLo xid dr.yiaddrBe dr.serverIdBe true
        let now ← Hal.timeMs
        wifiAsyncRef.set (.dhcp xid 1 dr.yiaddrBe dr.serverIdBe deadlineMs (now + 1000) sharedBase)
        return false
      else if dr.msgType == Dhcp.dhcpMsgAck && dr.yiaddrBe != 0 then
        let wNow ← wRef.get
        let effMask := if dr.subnetBe != 0 then dr.subnetBe else 0xFFFFFF00
        let wFinal : WifiKexec.WdevState := { wNow with
          active := true, dhcpIp := dr.yiaddrBe, dhcpMask := effMask,
          gwIp := dr.routerBe, dnsIp := dr.dnsBe }
        wRef.set wFinal
        let st ← stRef.get
        WifiKexec.syncCtrlNet st.sharedBase wFinal
        WifiKexec.sendGratuitousArp wRef
        let _ ← WifiKexec.drainTxCmpl wRef
        let cDone ← ctrlRef.get
        ctrlRef.set { cDone with joinState := 3, statusMsg := "DHCP Renewed", scanGen := cDone.scanGen + 1 }
        let _ ← setPowerSave wRef 2
        wifiAssocHealthyRef.set true
        syncEl1WifiShm sharedBase wRef
        wifiAsyncRef.set .idle
        return true
      return false
  | _ => return false

/-- Advances any active `WifiAsyncJob` by one non-blocking tick (0 ms `delayMs`!).
    Returns `true` when scan/rejoin/DHCP finishes and UI/network state should refresh. -/
def stepWifiAsync (scratchBase sharedBase : UInt64) (isStallion : Bool)
    (wRef : IO.Ref WifiKexec.WdevState) (stRef : IO.Ref Stage2.TrapState) : BaseIO Bool := do
  let now ← Hal.timeMs
  match ← wifiAsyncRef.get with
  | .idle => return false
  | .scan acc0 targetSsid rejoinSaved retried deadlineMs lastUiSyncMs =>
    if ← WifiPcie.isAspmL1Enabled then
      let _ ← WifiPcie.setAspmL1 false
    let w ← wRef.get
    let mut acc := acc0
    let mut widx ← readD2hWidx w 0
    let mut c ← ctrlRef.get
    for _ in [:32] do
      if acc.done || widx >= 64 || c.d2hCtrlRidx == widx then break
      let slot := c.d2hCtrlRidx.toUInt64 &&& 63
      let cpa := ring2PaOf (← activeDmaBase) + slot * 24
      Hal.dcacheCivac cpa 64
      let bytes ← Hal.readBytes cpa 24
      let nr := (c.d2hCtrlRidx + 1) &&& 63
      ctrlRef.set { c with d2hCtrlRidx := nr }
      writeD2hRidx w 0 nr
      c ← ctrlRef.get
      if WifiWpa.byteAt bytes 0 == WifiWpa.msgTypeWlEvent then
        acc ← processEscanEvent w targetSsid (WifiWpa.readU32Le bytes 4) (WifiWpa.readU16Le bytes 12).toNat acc
      widx ← readD2hWidx w 0
    if acc.done || now >= deadlineMs then
      if !acc.done then
        abortEscanIoctl w
      if acc.evCnt == 0 && !retried then
        let _ ← enableRadioEvents w
        if ← triggerEscanIoctl w then
          let (_, _, savedRetry, _) ← getSavedCreds
          let retryTgt := if rejoinSaved then savedRetry else ByteArray.emptyWithCapacity 0
          wifiAsyncRef.set (.scan {} retryTgt rejoinSaved true (now + 11000) now)
          return false
      wifiAsyncRef.set .idle
      if rejoinSaved then
        if acc.matched then
          let (_, devKey, ssid, psk) ← getSavedCreds
          let wCur ← wRef.get
          let effKey := if devKey != 0 then devKey else wCur.devKey
          let _ ← joinWifiAndDhcp scratchBase isStallion wRef stRef effKey ssid psk sharedBase true
          return true
        else
          let _ ← WifiPcie.pcie1Powerdown false (WifiPcie.mkStallionPcie1Bus ())
          let wNow ← wRef.get
          wRef.set { wNow with booted := false, active := false, dhcpIp := 0, flowWidx0 := 0, txSlot := 0 }
          let cNow ← ctrlRef.get
          ctrlRef.set { cNow with booted := false, isUp := false, flowCreated := false, bssidHi := 0, bssidLo := 0, bootSummary := "" }
          return false
      else
        let sortedAps := sortScannedApsByRssi acc.aps
        let c2 ← ctrlRef.get
        let jSt : UInt8 := if w.active && w.dhcpIp != 0 then 3 else 0
        let sMsg := if sortedAps.size > 0 then "Found " ++ Nat.repr sortedAps.size ++ " networks" else "No APs found"
        ctrlRef.set { c2 with aps := sortedAps, joinState := jSt, statusMsg := sMsg, scanGen := c2.scanGen + 1 }
        syncEl1WifiShm sharedBase wRef
        return true
    else
      -- Stream partial AP list to Settings UI every 900 ms so 2.4/5/6 GHz APs appear live while scanning
      if !rejoinSaved && acc.aps.size > 0 && now >= lastUiSyncMs + 900 then
        let sortedAps := sortScannedApsByRssi acc.aps
        let cMid ← ctrlRef.get
        ctrlRef.set { cMid with aps := sortedAps, joinState := 1, statusMsg := "Scanning (" ++ Nat.repr sortedAps.size ++ ")...", scanGen := cMid.scanGen + 1 }
        syncEl1WifiShm sharedBase wRef
        wifiAsyncRef.set (.scan acc targetSsid rejoinSaved retried deadlineMs now)
        return true
      else
        wifiAsyncRef.set (.scan acc targetSsid rejoinSaved retried deadlineMs lastUiSyncMs)
        return false
  | .dhcp xid stage offerIp srvIp deadlineMs nextTxMs sharedBase =>
    if ← WifiPcie.isAspmL1Enabled then
      let _ ← WifiPcie.setAspmL1 false
    if now >= deadlineMs then
      wifiAsyncRef.set .idle
      let w ← wRef.get
      let cFail ← ctrlRef.get
      ctrlRef.set { cFail with joinState := (if w.dhcpIp != 0 then 3 else 4), statusMsg := "DHCP retry failed", scanGen := cFail.scanGen + 1 }
      let _ ← setPowerSave wRef 2
      syncEl1WifiShm sharedBase wRef
      return true
    if now >= nextTxMs then
      let c ← ctrlRef.get
      let mtype := if stage == 0 then Dhcp.dhcpMsgDiscover else Dhcp.dhcpMsgRequest
      let _ ← sendDhcpPacket wRef mtype c.macHi.toUInt16 c.macLo xid offerIp srvIp true
      wifiAsyncRef.set (.dhcp xid stage offerIp srvIp deadlineMs (now + 1200) sharedBase)
    return false

end WifiBoot

end SiloEl2
