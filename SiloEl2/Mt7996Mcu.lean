import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Mt7996

/-! # SiloEl2.Mt7996Mcu — Pure Lean 4 MediaTek MT7996 (Connac3 `0x7990`) MCU & 802.11 TX/RX Driver

Implements Connac3 Unified MCU command framing (`mt76_connac2_mcu_uni_txd` + `MCU_UNI_CMD_*` TLVs)
and WFDMA0 802.11 TX/RX ring transport verified against Linux `mt76/mt7996/mcu.c`, `mcu.h`, and
`mt76_connac_mcu.h`:
- **WFDMA0 Rings** inside `Hal.BpiDmaArena.wifiRing` (`0x54800000`, 8 MiB):
  - `TXQ_MCU_WM` (ring 17, slot 1 @ `+0x1000`), `RXQ_MCU_WM` (ring 0, slot 0 @ `+0x8000`)
  - `TXQ_BAND0` (ring 18, slot 2 @ `+0x2000`), `RXQ_BAND0` (ring 4, slot 2 @ `+0xA000`)
  - TX packet slab at `+0x20000` (128 × 2 KiB), RX packet slab at `+0x60000` (128 × 2 KiB)
- **Unified MCU Commands (`MCU_UNI_CMD_*`)**:
  - `mcuDevInfoUpdate` (`0x01`, `DEV_INFO_ACTIVE = 0`)
  - `mcuBssInfoUpdate` (`0x02`, `UNI_BSS_INFO_BASIC = 0`, `RLM = 2`, `BCN_CONTENT = 7`)
  - `mcuChannelSwitch` (`0x34`, `UNI_CHANNEL_SWITCH = 0`)
  - `mcuStaRecUpdate` (`0x03`, `STA_REC_BASIC = 0`) + `mcuInstallKey` (`STA_REC_KEY_V3 = 0x27`)
- **802.11 Data/Mgmt TX & RX**:
  - `txWifi80211` (wraps raw 802.11 frame in 32B Connac3 `MT_TXD` onto `TXQ_BAND0`)
  - `rxWifi80211` (drains `RXQ_BAND0` and strips 32B Connac3 `MT_RXD` header)
  - Full QEMU loopback queues (`injectQemuRxFrame` / `popQemuTxFrame`) for end-to-end AP testing. -/

namespace SiloEl2

namespace Mt7996Mcu

/-! ## 1. Verified Connac3 MCU Command & TLV Constants (`mt76_connac_mcu.h`, `mt7996/mcu.h`) -/

/-- Default BPI-R4 BE14 AP BSSID/MAC (`02:51:10:B4:00:02`, distinct from Ethernet `02:51:10:B4:00:01`). -/
def defaultApMac : ByteArray :=
  ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x02]

-- `enum mcu_uni_cmd` (`mt76_connac_mcu.h`)
def mcuUniDevInfoUpdate : UInt16 := 0x0001
def mcuUniBssInfoUpdate : UInt16 := 0x0002
def mcuUniStaRecUpdate  : UInt16 := 0x0003
def mcuUniChannelSwitch : UInt16 := 0x0034

-- TLV tags (`mt76_connac_mcu.h` & `mt7996/mcu.h`)
def uniDevInfoActive     : UInt16 := 0x0000
def uniBssInfoBasic      : UInt16 := 0x0000
def uniBssInfoRlm        : UInt16 := 0x0002
def uniBssInfoBcnContent : UInt16 := 0x0007
def uniStaRecBasic       : UInt16 := 0x0000
def uniStaRecKeyV3       : UInt16 := 0x0027
def uniChannelSwitch     : UInt16 := 0x0000

-- `mt76_connac2_mcu_uni_txd` constants
def mcuPktId             : UInt8  := 0xA0
def mcuS2dH2n            : UInt8  := 0x00 -- Host -> WM
def uniCmdOptAckSet      : UInt8  := 0x07 -- MCU_CMD_ACK(1) | MCU_CMD_SET(2) | MCU_CMD_UNI(4)

-- Connac3 cipher & TXD/RXD constants
def cipherCcmp128        : UInt8  := 0x04
def mtTxdSize            : Nat    := 32
def mtRxdSize            : Nat    := 32
def mcuUniTxdSize        : Nat    := 48   -- 32B txd[8] + 16B uni header

-- Packet slab offsets inside `Hal.BpiDmaArena.wifiRing` (`0x54800000`, 8 MiB)
def mcuTxSlabOff         : UInt64 := 0x00010000 -- 64 KiB (32 × 2 KiB MCU cmd buffers)
def dataTxSlabOff        : UInt64 := 0x00020000 -- 256 KiB (128 × 2 KiB 802.11 TX buffers)
def dataRxSlabOff        : UInt64 := 0x00060000 -- 256 KiB (128 × 2 KiB 802.11 RX buffers)
def mcuRxSlabOff         : UInt64 := 0x000A0000 -- 256 KiB (128 × 2 KiB MCU event buffers)
def pktBufBytes          : UInt64 := 2048

/-! ## 2. Little-Endian Byte Packing Helpers -/

@[inline] private def pushU16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v &&& 0xFF).toUInt8).push (v >>> 8).toUInt8

@[inline] private def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8).push
    ((v >>> 16) &&& 0xFF).toUInt8).push (v >>> 24).toUInt8

private def pushZeros (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := b
  for _ in [:n] do out := out.push 0
  return out

private def pushBytes (b : ByteArray) (src : @& ByteArray) (count : Nat) : ByteArray := Id.run do
  let mut out := b
  for i in [:count] do
    out := out.push (if i < src.size then src.get! i else 0)
  return out

private def sliceBytes (b : @& ByteArray) (start len : Nat) : ByteArray := Id.run do
  let stop := min b.size (start + len)
  if start >= stop then return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity (stop - start)
  for i in [start:stop] do
    out := out.push (b.get! i)
  return out

/-! ## 3. Connac3 `mt76_connac2_mcu_uni_txd` & `MT_TXD` / `MT_RXD` Encoders -/

/-- Builds a 48-byte Connac3 `struct mt76_connac2_mcu_uni_txd` + `payload` for `TXQ_MCU_WM`. -/
def encodeUniMcuCmd (cid : UInt16) (seq : UInt8) (payload : @& ByteArray) : ByteArray := Id.run do
  let totalLen : UInt32 := (mcuUniTxdSize + payload.size).toUInt32
  let bodyLen  : UInt16 := (16 + payload.size).toUInt16 -- total length excluding txd[8] (32B)
  -- txd[0]: [15:0]=tx_byte_count, [24:23]=TX_TYPE_CMD(2), [31:25]=Q_IDX(0x20=MCU)
  let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| ((2 : UInt32) <<< 23) ||| ((0x20 : UInt32) <<< 25)
  -- txd[1]: [17:16]=MT_HDR_FORMAT_CMD(1) (`mt76_connac2_mac.h:9`)
  let txd1 : UInt32 := (1 : UInt32) <<< 16
  let mut out := ByteArray.emptyWithCapacity (mcuUniTxdSize + payload.size)
  out := pushU32Le out txd0
  out := pushU32Le out txd1
  out := pushZeros out 24 -- txd[2..7]
  -- DW1: len (2B) + cid (2B)
  out := pushU16Le out bodyLen
  out := pushU16Le out cid
  -- DW2: rsv (1B) + pkt_type (0xA0) + frag_n (0) + seq (1B)
  out := (((out.push 0).push mcuPktId).push 0).push seq
  -- DW3: checksum (0) + s2d_index (H2N=0) + option (ACK|SET_QUERY)
  out := pushU16Le out 0
  out := (out.push mcuS2dH2n).push uniCmdOptAckSet
  -- DW4: rsv[4]
  out := pushZeros out 4
  -- Append TLV payload
  for i in [:payload.size] do
    out := out.push (payload.get! i)
  return out

/-- Builds a 32-byte Connac3 `MT_TXD` header (`txd[0..7]`) for an 802.11 mgmt or data frame. -/
def encodeDataTxd (frameLen : Nat) (wlanIdx : UInt16 := 0) (isMgmt : Bool := false) : ByteArray := Id.run do
  let totalLen : UInt32 := (mtTxdSize + frameLen).toUInt32
  -- txd[0]: [15:0]=tx_byte_count, [24:23]=PKT_FMT(0=TXD), [31:25]=Q_IDX(0=AC0 / 0x10=ALTX mgmt)
  let qIdx : UInt32 := if isMgmt then 0x10 else 0x00
  let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| (qIdx <<< 25)
  -- txd[1]: [9:0]=wlan_idx, [17:16]=HDR_FORMAT_802_11(2), [31]=MT_TXD1_LONG_FORMAT (`mt76_connac2_mac.h:55`)
  let txd1 : UInt32 := (wlanIdx.toUInt32 &&& (0x3FF : UInt32)) ||| ((2 : UInt32) <<< 16) ||| ((1 : UInt32) <<< 31)
  -- txd[2]: [23:16]=HDR_LEN(24B -> 12 in 2B units)
  let txd2 : UInt32 := (12 : UInt32) <<< 16
  let mut out := ByteArray.emptyWithCapacity mtTxdSize
  out := pushU32Le out txd0
  out := pushU32Le out txd1
  out := pushU32Le out txd2
  out := pushZeros out 20 -- txd[3..7]
  return out

/-- Strips the 32-byte Connac3 `MT_RXD` header from a received `RXQ_BAND0` packet,
    returning the raw 802.11 MAC frame (minimum 24 bytes). -/
def stripDataRxd (pkt : @& ByteArray) : Option ByteArray :=
  if pkt.size < mtRxdSize + 24 then none
  else
    let rxd0 : UInt32 :=
      (pkt.get! 0).toUInt32 ||| ((pkt.get! 1).toUInt32 <<< 8) |||
      ((pkt.get! 2).toUInt32 <<< 16) ||| ((pkt.get! 3).toUInt32 <<< 24)
    let rxByteCnt := (rxd0 &&& 0xFFFF).toNat
    let endPos := if rxByteCnt >= mtRxdSize + 24 && rxByteCnt <= pkt.size then rxByteCnt else pkt.size
    let rxd2 : UInt32 :=
      (pkt.get! 8).toUInt32 ||| ((pkt.get! 9).toUInt32 <<< 8) |||
      ((pkt.get! 10).toUInt32 <<< 16) ||| ((pkt.get! 11).toUInt32 <<< 24)
    -- Connac3 optional 2-byte header alignment padding (RXD2 BIT(4))
    let pad := if (rxd2 &&& ((1 : UInt32) <<< 4)) != 0 then 2 else 0
    let start := mtRxdSize + pad
    if start + 24 > endPos then none
    else some (sliceBytes pkt start (endPos - start))

/-! ## 4. Runtime Ring State & QEMU Loopback Queues -/

structure McuStats where
  ringsReady   : Bool   := false
  mcuSeq       : UInt8  := 0
  mcuCmdCount  : UInt64 := 0
  mcuAcks      : UInt64 := 0
  txFrames     : UInt64 := 0
  rxFrames     : UInt64 := 0
  keyInstalls  : UInt64 := 0
  lastChannel  : UInt8  := 6
  mcuTxIdx     : UInt32 := 0
  mcuRxIdx     : UInt32 := 0
  dataTxIdx    : UInt32 := 0
  dataRxIdx    : UInt32 := 0
  deriving BEq, Repr, Inhabited

initialize mcuStatsRef  : IO.Ref McuStats ← IO.mkRef {}
initialize qemuRxQRef   : IO.Ref (Array ByteArray) ← IO.mkRef #[]
initialize qemuTxQRef   : IO.Ref (Array ByteArray) ← IO.mkRef #[]
initialize qemuMcuQRef  : IO.Ref (Array ByteArray) ← IO.mkRef #[]

def getStats : BaseIO McuStats := mcuStatsRef.get

def resetQemuQueues : BaseIO Unit := do
  qemuRxQRef.set #[]
  qemuTxQRef.set #[]
  qemuMcuQRef.set #[]

/-- Injects a raw 802.11 frame into the QEMU `rxWifi80211` queue (wrapped in `MT_RXD` internally). -/
def injectQemuRxFrame (frame : @& ByteArray) : BaseIO Unit := do
  let totalLen : UInt32 := (mtRxdSize + frame.size).toUInt32
  let mut rxd := ByteArray.emptyWithCapacity (mtRxdSize + frame.size)
  rxd := pushU32Le rxd (totalLen &&& 0xFFFF)
  rxd := pushZeros rxd (mtRxdSize - 4)
  for i in [:frame.size] do rxd := rxd.push (frame.get! i)
  let q ← qemuRxQRef.get
  qemuRxQRef.set (q.push rxd)

/-- Pops the oldest raw 802.11 frame transmitted via `txWifi80211` in QEMU mode. -/
def popQemuTxFrame : BaseIO (Option ByteArray) := do
  let q ← qemuTxQRef.get
  if q.size == 0 then return none
  let head := q[0]!
  let mut rest := Array.emptyWithCapacity (q.size - 1)
  for i in [1:q.size] do rest := rest.push q[i]!
  qemuTxQRef.set rest
  return some head

/-- Pops the oldest Connac3 UNI MCU command transmitted in QEMU mode (for self-tests). -/
def popQemuMcuCmd : BaseIO (Option ByteArray) := do
  let q ← qemuMcuQRef.get
  if q.size == 0 then return none
  let head := q[0]!
  let mut rest := Array.emptyWithCapacity (q.size - 1)
  for i in [1:q.size] do rest := rest.push q[i]!
  qemuMcuQRef.set rest
  return some head

/-! ## 5. WFDMA0 Ring Init (`TXQ_MCU_WM`, `RXQ_MCU_WM`, `TXQ_BAND0`, `RXQ_BAND0`) -/

/-- Pre-populates `RXQ_MCU_WM` (ring 0) and `RXQ_BAND0` (ring 4) descriptors with 2 KiB buffers
    inside `Hal.BpiDmaArena.wifiRing` and resets software ring indices. -/
def initMcuRings (isQemuVirt : Bool) (dma : @& Hal.BpiDmaArena) : BaseIO Bool := do
  let wifiSt ← Mt7996.getState
  if !isQemuVirt then
    if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return false
    let bar0 := wifiSt.bar0Pa
    let nEnt := Mt7996.wifiRingEntries.toNat
    -- Populate RXQ_MCU_WM (ring 0, desc at wifiRing + 0x8000, buffers at wifiRing + mcuRxSlabOff)
    let rxMcuDescBase := dma.wifiRing + 0x8000
    for i in [:nEnt] do
      let descPa := rxMcuDescBase + i.toUInt64 * Mt7996.wifiDescBytes
      let bufPa  := dma.wifiRing + mcuRxSlabOff + i.toUInt64 * pktBufBytes
      Hal.wr32 (descPa + 0x00) bufPa.toUInt32
      Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16) -- SDL0 = 2048, DDONE = 0 (HW owns)
      Hal.wr32 (descPa + 0x08) 0
      Hal.wr32 (descPa + 0x0C) 0
    -- Populate RXQ_BAND0 (ring 4, desc at wifiRing + 0xA000, buffers at wifiRing + dataRxSlabOff)
    let rxBand0DescBase := dma.wifiRing + 0xA000
    for i in [:nEnt] do
      let descPa := rxBand0DescBase + i.toUInt64 * Mt7996.wifiDescBytes
      let bufPa  := dma.wifiRing + dataRxSlabOff + i.toUInt64 * pktBufBytes
      Hal.wr32 (descPa + 0x00) bufPa.toUInt32
      Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
      Hal.wr32 (descPa + 0x08) 0
      Hal.wr32 (descPa + 0x0C) 0
    Hal.dmb
    -- Arm RXQ_MCU_WM (0) & RXQ_BAND0 (4) CIDX = entries - 1
    Hal.wr32 (bar0 + Mt7996.wfdma0RxBaseOff + Mt7996.rxqMcuWm.toUInt64 * 0x10 + 0x08) (Mt7996.wifiRingEntries - 1)
    Hal.wr32 (bar0 + Mt7996.wfdma0RxBaseOff + Mt7996.rxqBand0.toUInt64 * 0x10 + 0x08) (Mt7996.wifiRingEntries - 1)
    Hal.dmb

  let st ← mcuStatsRef.get
  let initTxIdx := if wifiSt.fwLoaded then wifiSt.mcuWmTxIdx else 0
  mcuStatsRef.set { st with ringsReady := true, mcuTxIdx := initTxIdx, mcuRxIdx := 0, dataTxIdx := 0, dataRxIdx := 0 }
  return true

/-- Submits a Connac3 UNI MCU command (`MCU_UNI_CMD_*`) onto WFDMA0 `TXQ_MCU_WM` (ring 17)
    and polls `RXQ_MCU_WM` (ring 0) for an ACK event on real silicon. -/
def sendMcuUniCmd (isQemuVirt : Bool) (cid : UInt16) (payload : @& ByteArray) : BaseIO Bool := do
  let st ← mcuStatsRef.get
  let seqRaw := (st.mcuSeq + 1) &&& 0x0F
  let seq := if seqRaw == 0 then 1 else seqRaw
  let pkt := encodeUniMcuCmd cid seq payload
  if pkt.size > pktBufBytes.toNat then return false

  if isQemuVirt then
    let q ← qemuMcuQRef.get
    qemuMcuQRef.set (q.push pkt)
    mcuStatsRef.set { st with mcuSeq := seq, mcuCmdCount := st.mcuCmdCount + 1, mcuAcks := st.mcuAcks + 1 }
    return true

  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return false
  let dma := Hal.mintBpiDmaArena ()
  let idx := st.mcuTxIdx % Mt7996.wifiRingEntries
  let slotIdx := idx % 32
  let bufPa := dma.wifiRing + mcuTxSlabOff + slotIdx.toUInt64 * pktBufBytes
  for i in [:pkt.size] do
    Hal.wr8 (bufPa + i.toUInt64) (pkt.get! i)
  Hal.dcacheCivac bufPa pkt.size.toUInt64
  -- TXQ_MCU_WM (ring 17) is index 1 in `Mt7996.initWfdma0` -> desc at `wifiRing + 0x1000`
  let descPa := dma.wifiRing + 0x1000 + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) ((pkt.size.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30)) -- SDL0 | LS0
  Hal.wr32 (descPa + 0x08) 0
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dmb
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + Mt7996.txqMcuWm.toUInt64 * 0x10 + 0x08) nextIdx
  Hal.dmb

  -- Poll RXQ_MCU_WM (ring 0) up to 100 ms for UNI event ACK
  let mut rxIdx := st.mcuRxIdx % Mt7996.wifiRingEntries
  let mut gotAck := false
  for _ in [:100] do
    let rDescPa := dma.wifiRing + 0x8000 + rxIdx.toUInt64 * Mt7996.wifiDescBytes
    Hal.dmb
    let ctrl ← Hal.rd32 (rDescPa + 0x04)
    if (ctrl &&& ((1 : UInt32) <<< 31)) != 0 then
      let rBufPa := dma.wifiRing + mcuRxSlabOff + rxIdx.toUInt64 * pktBufBytes
      Hal.wr32 (rDescPa + 0x00) rBufPa.toUInt32
      Hal.wr32 (rDescPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
      Hal.dmb
      Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + Mt7996.rxqMcuWm.toUInt64 * 0x10 + 0x08) rxIdx
      Hal.dmb
      rxIdx := (rxIdx + 1) % Mt7996.wifiRingEntries
      gotAck := true
      break
    Hal.delayMs 1

  mcuStatsRef.set { st with
    mcuSeq      := seq
    mcuCmdCount := st.mcuCmdCount + 1
    mcuAcks     := if gotAck then st.mcuAcks + 1 else st.mcuAcks
    mcuTxIdx    := nextIdx
    mcuRxIdx    := rxIdx
  }
  return true

/-! ## 6. Connac3 Unified MCU AP Commands (`DEV_INFO`, `BSS_INFO`, `CHANNEL_SWITCH`, `STA_REC`, `KEY`) -/

/-- `MCU_UNI_CMD_DEV_INFO_UPDATE` (`0x01`): activates own MAC on `bandIdx` (default Band 0, `02:51:10:B4:00:02`). -/
def mcuDevInfoUpdate (isQemuVirt : Bool) (bandIdx : UInt8 := 0)
    (mac : @& ByteArray := defaultApMac) (active : Bool := true) : BaseIO Bool := do
  -- Header (4B: omac_idx, band_idx, pad[2]) + DEV_INFO_ACTIVE TLV (16B: tag=0, len=16, active, pad, mac[6], rsv[4])
  let mut pay := ByteArray.emptyWithCapacity 20
  pay := (((pay.push 0).push bandIdx).push 0).push 0
  pay := pushU16Le pay uniDevInfoActive
  pay := pushU16Le pay 16
  pay := (pay.push (if active then 1 else 0)).push 0
  pay := pushBytes pay mac 6
  pay := pushZeros pay 4
  sendMcuUniCmd isQemuVirt mcuUniDevInfoUpdate pay

/-- `MCU_UNI_CMD_CHANNEL_SWITCH` (`0x34`): tunes `bandIdx` to `channel` (2.4 GHz Ch 1..14 or 5 GHz Ch 36..165). -/
def mcuChannelSwitch (isQemuVirt : Bool) (bandIdx : UInt8 := 0) (channel : UInt8 := 6)
    (bwMhz : UInt8 := 20) : BaseIO Bool := do
  let is5G := channel >= 36
  let chBand : UInt8 := if is5G then 1 else 0 -- 0=2.4G, 1=5G
  let bwCode : UInt8 := if bwMhz >= 80 then 2 else if bwMhz >= 40 then 1 else 0
  -- Header (4B: band_idx, rsv[3]) + UNI_CHANNEL_SWITCH TLV (28B: tag=0, len=28, ctrl_ch, center_ch, bw, ...)
  let mut pay := ByteArray.emptyWithCapacity 32
  pay := (((pay.push bandIdx).push 0).push 0).push 0
  pay := pushU16Le pay uniChannelSwitch
  pay := pushU16Le pay 28
  pay := pay.push channel  -- control_ch
  pay := pay.push channel  -- center_ch
  pay := pay.push bwCode   -- bw (0=20MHz, 1=40MHz, 2=80MHz)
  pay := pay.push 1        -- tx_stream
  pay := pay.push 1        -- rx_stream
  pay := pay.push 0        -- switch_reason (CH_SWITCH_NORMAL)
  pay := pay.push chBand   -- ch_band
  pay := pushZeros pay 17
  let ok ← sendMcuUniCmd isQemuVirt mcuUniChannelSwitch pay
  if ok then
    let st ← mcuStatsRef.get
    mcuStatsRef.set { st with lastChannel := channel }
  return ok

/-- `MCU_UNI_CMD_BSS_INFO_UPDATE` (`0x02`): configures BSS 0 AP mode (`UNI_BSS_INFO_BASIC` +
    `UNI_BSS_INFO_RLM` + `UNI_BSS_INFO_BCN_CONTENT` uploading the raw 802.11 Beacon frame). -/
def mcuBssInfoUpdate (isQemuVirt : Bool) (bssIdx : UInt8 := 0)
    (bssid : @& ByteArray := defaultApMac) (channel : UInt8 := 6)
    (beaconFrame : @& ByteArray) (enable : Bool := true) : BaseIO Bool := do
  let bandIdx : UInt8 := if channel >= 36 then 1 else 0
  -- 1. BSS request header (4B: bss_idx, rsv[3])
  let mut pay := ByteArray.emptyWithCapacity (96 + beaconFrame.size)
  pay := (((pay.push bssIdx).push 0).push 0).push 0

  -- 2. UNI_BSS_INFO_BASIC (tag=0, len=32): AP mode (net_type=1), bssid[6], bcn_interval=100 TU, dtim=1
  pay := pushU16Le pay uniBssInfoBasic
  pay := pushU16Le pay 32
  pay := pushU32Le pay (if enable then 1 else 0) -- network_type = CONNECTION_INFRA_AP (1)
  pay := (pay.push (if enable then 1 else 0)).push bandIdx
  pay := pushU16Le pay 100 -- bcn_interval = 100 TU
  pay := pushBytes pay bssid 6
  pay := (pay.push 0).push 1 -- wmm_idx=0, dtim_period=1
  pay := pushU16Le pay 0 -- bmc_tx_wlan_idx
  pay := pushZeros pay 10

  -- 3. UNI_BSS_INFO_RLM (tag=2, len=16): control/center channel + 20 MHz HT/VHT
  pay := pushU16Le pay uniBssInfoRlm
  pay := pushU16Le pay 16
  pay := (((pay.push channel).push channel).push 0).push 0 -- ctrl_ch, center_ch, bw=20MHz, tx_streams
  pay := pushZeros pay 8

  -- 4. UNI_BSS_INFO_BCN_CONTENT (tag=7, struct bss_bcn_content_tlv = 14B header + 32B TXD + beacon)
  if beaconFrame.size > 0 then
    let bcnTxd := encodeDataTxd beaconFrame.size 0 true
    let pktLen : UInt16 := (bcnTxd.size + beaconFrame.size).toUInt16
    let tlvLen : UInt16 := (14 + bcnTxd.size + beaconFrame.size).toUInt16
    pay := pushU16Le pay uniBssInfoBcnContent
    pay := pushU16Le pay tlvLen
    pay := pushU16Le pay 0 -- tim_ie_pos
    pay := pushU16Le pay 0 -- csa_ie_pos
    pay := pushU16Le pay 0 -- bcc_ie_pos
    pay := (pay.push (if enable then 1 else 0)).push 0 -- enable, type=0 (beacon)
    pay := pushU16Le pay pktLen
    for i in [:bcnTxd.size] do pay := pay.push (bcnTxd.get! i)
    for i in [:beaconFrame.size] do pay := pay.push (beaconFrame.get! i)

  let ok ← sendMcuUniCmd isQemuVirt mcuUniBssInfoUpdate pay
  if ok then
    Mt7996.setApActive enable
  return ok

/-- `MCU_UNI_CMD_STA_REC_UPDATE` (`0x03`, `STA_REC_BASIC = 0`): registers or removes an associated STA. -/
def mcuStaRecUpdate (isQemuVirt : Bool) (wlanIdx : UInt16) (aid : UInt16)
    (staMac : @& ByteArray) (bssIdx : UInt8 := 0) (add : Bool := true) : BaseIO Bool := do
  -- STA_REC header (8B: bss_idx, wlan_idx_lo, tlv_num=1, is_append=0, wlan_idx_hi, muar_idx, rsv[2])
  let mut pay := ByteArray.emptyWithCapacity 36
  pay := pay.push bssIdx
  pay := pay.push (wlanIdx &&& 0xFF).toUInt8
  pay := pushU16Le pay 1 -- tlv_num = 1
  pay := pay.push (wlanIdx >>> 8).toUInt8
  pay := ((pay.push 0).push 0).push 0
  -- STA_REC_BASIC TLV (tag=0, len=24): conn_type=AP(1), conn_state, qos=1, aid, peer_addr[6]
  pay := pushU16Le pay uniStaRecBasic
  pay := pushU16Le pay 24
  pay := pushU32Le pay (if add then 1 else 0) -- conn_type
  pay := (pay.push (if add then 2 else 0)).push 1 -- conn_state=STATE_PORT_SECURE/ASSOC, qos=1
  pay := pushU16Le pay aid
  pay := pushBytes pay staMac 6
  pay := pushZeros pay 6
  sendMcuUniCmd isQemuVirt mcuUniStaRecUpdate pay

/-- `MCU_UNI_CMD_STA_REC_UPDATE` (`0x03`, `STA_REC_KEY_V3 = 0x27`, `struct sta_rec_sec_uni`):
    installs a 16-byte AES-CCMP-128 PTK (unicast `wlanIdx`) or GTK (`isGroup = true`, `wlanIdx = 0`). -/
def mcuInstallKey (isQemuVirt : Bool) (wlanIdx : UInt16) (keyId : UInt8)
    (key16 : @& ByteArray) (isGroup : Bool := false) (add : Bool := true) : BaseIO Bool := do
  if key16.size < 16 then return false
  -- STA_REC header (8B)
  let mut pay := ByteArray.emptyWithCapacity 64
  pay := pay.push 0 -- bss_idx
  pay := pay.push (wlanIdx &&& 0xFF).toUInt8
  pay := pushU16Le pay 1 -- tlv_num = 1
  pay := pay.push (wlanIdx >>> 8).toUInt8
  pay := ((pay.push 0).push 0).push 0
  -- struct sta_rec_sec_uni header (8B) + 1 × struct sec_key_uni (48B) = 56B
  pay := pushU16Le pay uniStaRecKeyV3
  pay := pushU16Le pay 56
  pay := (pay.push (if add then 1 else 0)).push 1 -- add, n_cipher = 1
  pay := (pay.push 0).push 0 -- rsv[2]
  -- struct sec_key_uni (48B): wlan_idx(2), mgmt_prot(1), cipher_id(1), cipher_len(1), key_id(1), key_len(1), need_resp(1), key[32], pn[6], bcn_mode(1), rsv(1)
  pay := pushU16Le pay (if isGroup then 0 else wlanIdx)
  pay := pay.push 0 -- mgmt_prot
  pay := pay.push cipherCcmp128
  pay := pay.push 16 -- cipher_len
  pay := pay.push keyId
  pay := pay.push 16 -- key_len
  pay := pay.push 0 -- need_resp
  pay := pushBytes pay key16 16
  pay := pushZeros pay 16 -- remaining 16 bytes of key[32]
  pay := pushZeros pay 8  -- pn[6] + bcn_mode + rsv
  let ok ← sendMcuUniCmd isQemuVirt mcuUniStaRecUpdate pay
  if ok then
    let st ← mcuStatsRef.get
    mcuStatsRef.set { st with keyInstalls := st.keyInstalls + 1 }
  return ok

/-! ## 7. 802.11 Frame TX (`TXQ_BAND0`) & RX (`RXQ_BAND0`) Data Path -/

/-- Wraps a raw 802.11 management or data frame in a 32-byte Connac3 `MT_TXD` header
    and transmits it onto WFDMA0 `TXQ_BAND0` (ring 18) or QEMU loopback TX queue. -/
def txWifi80211 (isQemuVirt : Bool) (frame : @& ByteArray)
    (wlanIdx : UInt16 := 0) (isMgmt : Bool := false) : BaseIO Bool := do
  if frame.size < 24 || mtTxdSize + frame.size > pktBufBytes.toNat then return false
  let st ← mcuStatsRef.get

  if isQemuVirt then
    let q ← qemuTxQRef.get
    qemuTxQRef.set (q.push frame)
    mcuStatsRef.set { st with txFrames := st.txFrames + 1 }
    return true

  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return false
  let txd := encodeDataTxd frame.size wlanIdx isMgmt
  let totalLen := txd.size + frame.size
  let dma := Hal.mintBpiDmaArena ()
  let idx := st.dataTxIdx % Mt7996.wifiRingEntries
  let bufPa := dma.wifiRing + dataTxSlabOff + idx.toUInt64 * pktBufBytes
  for i in [:txd.size] do
    Hal.wr8 (bufPa + i.toUInt64) (txd.get! i)
  for i in [:frame.size] do
    Hal.wr8 (bufPa + txd.size.toUInt64 + i.toUInt64) (frame.get! i)
  Hal.dcacheCivac bufPa totalLen.toUInt64
  -- TXQ_BAND0 (ring 18) is index 2 in `Mt7996.initWfdma0` -> desc at `wifiRing + 0x2000`
  let descPa := dma.wifiRing + 0x2000 + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) ((totalLen.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30)) -- SDL0 | LS0
  Hal.wr32 (descPa + 0x08) 0
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dmb
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + Mt7996.txqBand0.toUInt64 * 0x10 + 0x08) nextIdx
  Hal.dmb
  mcuStatsRef.set { st with txFrames := st.txFrames + 1, dataTxIdx := nextIdx }
  return true

/-- Non-blocking poll of WFDMA0 `RXQ_BAND0` (ring 4): strips the 32-byte Connac3 `MT_RXD` header
    and returns the raw 802.11 frame if available (or drains QEMU loopback RX queue). -/
def rxWifi80211 (isQemuVirt : Bool) : BaseIO (Option ByteArray) := do
  let st ← mcuStatsRef.get
  if isQemuVirt then
    let q ← qemuRxQRef.get
    if q.size == 0 then return none
    let head := q[0]!
    let mut rest := Array.emptyWithCapacity (q.size - 1)
    for i in [1:q.size] do rest := rest.push q[i]!
    qemuRxQRef.set rest
    match stripDataRxd head with
    | some frame =>
      mcuStatsRef.set { st with rxFrames := st.rxFrames + 1 }
      return some frame
    | none => return none

  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return none
  let dma := Hal.mintBpiDmaArena ()
  let idx := st.dataRxIdx % Mt7996.wifiRingEntries
  -- RXQ_BAND0 (ring 4) is index 2 in `Mt7996.initWfdma0` -> desc at `wifiRing + 0xA000`
  let descPa := dma.wifiRing + 0xA000 + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.dmb
  let ctrl ← Hal.rd32 (descPa + 0x04)
  -- DDONE = BIT(31)
  if (ctrl &&& ((1 : UInt32) <<< 31)) == 0 then return none
  let pktLen := ((ctrl >>> 16) &&& 0x3FFF).toNat
  let bufPa := dma.wifiRing + dataRxSlabOff + idx.toUInt64 * pktBufBytes
  let capped := min pktLen pktBufBytes.toNat
  let mut raw := ByteArray.emptyWithCapacity capped
  for i in [:capped] do
    raw := raw.push (← Hal.rd8 (bufPa + i.toUInt64))
  -- Recycle descriptor back to hardware (DDONE=0, SDL0=2048) and advance RXQ_BAND0 CIDX
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
  Hal.dmb
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + Mt7996.rxqBand0.toUInt64 * 0x10 + 0x08) idx
  Hal.dmb
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  match stripDataRxd raw with
  | some frame =>
    mcuStatsRef.set { st with rxFrames := st.rxFrames + 1, dataRxIdx := nextIdx }
    return some frame
  | none =>
    mcuStatsRef.set { st with dataRxIdx := nextIdx }
    return none

/-! ## 8. QEMU Self-Test -/

def selfTestMt7996Mcu (scratchBase : UInt64) : BaseIO Bool := do
  resetQemuQueues
  let dma := Hal.mintBpiDmaArena ()
  let ringOk ← initMcuRings true dma

  -- 1. Exercise all 5 Connac3 UNI MCU commands & verify 48B UNI TXD framing
  let fakeBeacon := ByteArray.mk (Array.replicate 64 0x80)
  let devOk  ← mcuDevInfoUpdate true 0 defaultApMac true
  let chOk   ← mcuChannelSwitch true 0 6 20
  let bssOk  ← mcuBssInfoUpdate true 0 defaultApMac 6 fakeBeacon true
  let staMac := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01]
  let staOk  ← mcuStaRecUpdate true 1 1 staMac 0 true
  let ptk16  := ByteArray.mk (Array.replicate 16 0x5A)
  let keyOk  ← mcuInstallKey true 1 0 ptk16 false true

  -- Inspect first queued MCU command (DEV_INFO_UPDATE): pkt_type == 0xA0 at +37, cid == 0x01 at +34
  let hdrOk ← match ← popQemuMcuCmd with
    | some pkt => pure (pkt.size == mcuUniTxdSize + 20 && pkt.get! 34 == 0x01 && pkt.get! 37 == mcuPktId)
    | none => pure false

  -- 2. Verify TX/RX 802.11 loopback with 32B Connac3 MT_TXD / MT_RXD framing
  let sample80211 := ByteArray.mk (Array.replicate 36 0x42)
  let txOk ← txWifi80211 true sample80211 1 false
  let popTxOk ← match ← popQemuTxFrame with
    | some f => pure (f.size == 36 && f.get! 0 == 0x42)
    | none => pure false

  injectQemuRxFrame sample80211
  let rxOk ← match ← rxWifi80211 true with
    | some f => pure (f.size == 36 && f.get! 0 == 0x42)
    | none => pure false

  let stats ← getStats
  let statsOk := stats.ringsReady && stats.mcuCmdCount >= 5 && stats.keyInstalls >= 1 && stats.lastChannel == 6
  resetQemuQueues

  let ok := ringOk && devOk && chOk && bssOk && staOk && keyOk && hdrOk && txOk && popTxOk && rxOk && statsOk
  Console.puts scratchBase "BPI-R4 Mt7996Mcu  : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end Mt7996Mcu

end SiloEl2
