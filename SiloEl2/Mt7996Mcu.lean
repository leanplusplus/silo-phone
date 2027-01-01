import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.MtkWdt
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
def mcuUniDevInfoUpdate   : UInt16 := 0x0001
def mcuUniBssInfoUpdate   : UInt16 := 0x0002
def mcuUniStaRecUpdate    : UInt16 := 0x0003
def mcuUniEdcaUpdate      : UInt16 := 0x0004
def mcuUniBandConfig      : UInt16 := 0x0008
def mcuUniWsysConfig      : UInt16 := 0x000B
def mcuUniChipConfig      : UInt16 := 0x000E
def mcuUniRxHdrTrans      : UInt16 := 0x0012
def mcuUniTxpower         : UInt16 := 0x002B
def mcuUniEfuseCtrl       : UInt16 := 0x002D
def mcuUniBf              : UInt16 := 0x0033
def mcuUniChannelSwitch   : UInt16 := 0x0034
def mcuUniThermal         : UInt16 := 0x0035
def mcuUniVow             : UInt16 := 0x0037
def mcuUniFixedRateTable  : UInt16 := 0x0040
def mcuUniRro             : UInt16 := 0x0057
def mcuUniAllStaInfo      : UInt16 := 0x006E

-- TLV tags (`mt76_connac_mcu.h` & `mt7996/mcu.h`)
def uniDevInfoActive      : UInt16 := 0x0000
def uniBssInfoBasic       : UInt16 := 0x0000
def uniBssInfoRa          : UInt16 := 0x0001
def uniBssInfoRlm         : UInt16 := 0x0002
def uniBssInfoHeBasic     : UInt16 := 0x0005 -- UNI_BSS_INFO_HE_BASIC (`mt76_connac_mcu.h:1430`)
def uniBssInfoBcnContent  : UInt16 := 0x0007
def uniBssInfoRate        : UInt16 := 0x000B
def uniBssInfoSec         : UInt16 := 0x0010
def uniBssInfoTxcmd       : UInt16 := 0x0012
def uniBssInfoIfsTime     : UInt16 := 0x0017
def uniBssInfoMld         : UInt16 := 0x001A
def uniBandRadioEnable    : UInt16 := 0x0000
def uniBandRtsThreshold   : UInt16 := 0x0008
def uniBandMacEnableCtrl  : UInt16 := 0x000C
def uniEfuseAccess        : UInt16 := 0x0001
def uniEfuseBufferMode    : UInt16 := 0x0002
def uniEfuseFreeBlock     : UInt16 := 0x0003
def uniTxpowerSkuCtrl     : UInt16 := 0x0000
def uniTxpowerLimitTable  : UInt16 := 0x0004
def uniThermalEnable      : UInt16 := 0x0006
def uniThermalDisable     : UInt16 := 0x0007
def uniThermalDutyConfig  : UInt16 := 0x0008
def uniVowRxAirtimeEn     : UInt16 := 0x000B
def uniVowRxAirtimeClrEn  : UInt16 := 0x000E
def uniStaRecBasic        : UInt16 := 0x0000
def uniStaRecRa           : UInt16 := 0x0001
def uniStaRecBf           : UInt16 := 0x0004 -- STA_REC_BF (`mt76_connac_mcu.h:842`)
def uniStaRecAmsdu        : UInt16 := 0x0005
def uniStaRecHwAmsdu      : UInt16 := 0x000F -- STA_REC_HW_AMSDU (`mt7996/mcu.c:1766`)
def uniStaRecBa           : UInt16 := 0x0006
def uniStaRecTxProc       : UInt16 := 0x0008
def uniStaRecHt           : UInt16 := 0x0009
def uniStaRecVht          : UInt16 := 0x000A
def uniStaRecKeyV2        : UInt16 := 0x0011 -- STA_REC_KEY_V2 (`mt76_connac_mcu.h:855`)
def uniStaRecMuru         : UInt16 := 0x0012 -- STA_REC_MURU (`mt76_connac_mcu.h:856`)
def uniStaRecBfee         : UInt16 := 0x0014 -- STA_REC_BFEE (`mt76_connac_mcu.h:858`)
def uniStaRecHe6g         : UInt16 := 0x0017 -- STA_REC_HE_6G (`mt76_connac_mcu.h:860`)
def uniStaRecHeV2         : UInt16 := 0x0019 -- STA_REC_HE_V2 (`mt76_connac_mcu.h:861`)
def uniStaRecEht          : UInt16 := 0x0022 -- STA_REC_EHT (`mt76_connac_mcu.h:864`)
def uniStaRecKeyV3        : UInt16 := 0x0027
def uniStaRecHdrt         : UInt16 := 0x0028 -- STA_REC_HDRT (`mt76_connac_mcu.h:869`)
def uniStaRecHdrTrans     : UInt16 := 0x002B
def uniVowDrrCtrl         : UInt16 := 0x0000
def uniChannelSwitch      : UInt16 := 0x0000
def uniChannelRxPath      : UInt16 := 0x0001
def uniRroSetPlatformType : UInt16 := 0x0002
def uniRroSetBypassMode   : UInt16 := 0x0004
def uniRroSetTxfreePath   : UInt16 := 0x0005
def mt7996BeaconRatesTbl   : UInt8  := 25 -- MT7996_BEACON_RATES_TBL (`mt7996.h:117`)
def mt7996BasicRatesTbl    : UInt8  := 31 -- MT7996_BASIC_RATES_TBL (`mt7996.h:116`)
def mt7996BmcWlanIdx       : UInt16 := 1087 -- MT7996_WTBL_RESERVED = (4<<8)+64-1 (`mt7996.h:18`)
def connInfraBc            : UInt32 := 0x00010020 -- STA_TYPE_BC(BIT 5!) | NETWORK_INFRA(BIT 16) (`mt76_connac_mcu.h:901`)
def mt7996CfendRateDefault : UInt8  := 0x49 -- MT7996_CFEND_RATE_DEFAULT (OFDM 24M, `mt7996.h:102`)
def mt7996IbfTimeout       : UInt8  := 0x18 -- MT7996_IBF_TIMEOUT (`mt7996.h:105`)
def mt7996IbfTimeoutLegacy : UInt8  := 0x48 -- MT7996_IBF_TIMEOUT_LEGACY (`mt7996.h:106`)
def mt7996IbfMaxNc         : UInt8  := 2    -- MT7996_IBF_MAX_NC (`mt7996.h:104`)
def mtPhyTypeOfdm          : UInt8  := 1    -- MT_PHY_TYPE_OFDM (`mt76.h:349`)
def mtPhyTypeHt            : UInt8  := 2    -- MT_PHY_TYPE_HT (`mt76.h:350`)
def mtPhyTypeVht           : UInt8  := 4    -- MT_PHY_TYPE_VHT (`mt76.h:352`)
def mtPhyTypeHeSu          : UInt8  := 8    -- MT_PHY_TYPE_HE_SU (`mt76.h:353`)
def mtPhyTypeEhtMu         : UInt8  := 15   -- MT_PHY_TYPE_EHT_MU (`mt76.h:359`)

-- `mt76_connac2_mcu_uni_txd` constants
def mcuPktId             : UInt8  := 0xA0
def mcuS2dH2n            : UInt8  := 0x00 -- Host -> WM
def mcuS2dH2c            : UInt8  := 0x02 -- Host -> WA
def mcuS2dH2cn           : UInt8  := 0x03 -- Host -> WA & WM (`MCU_WMWA_UNI_CMD`)
def uniCmdOptAckSet      : UInt8  := 0x07 -- MCU_CMD_ACK(1) | MCU_CMD_UNI(2) | MCU_CMD_SET(4)
def uniCmdOptAckQuery    : UInt8  := 0x03 -- MCU_CMD_ACK(1) | MCU_CMD_UNI(2) (QUERY)
def connInfraAp          : UInt32 := 0x00010002 -- STA_TYPE_AP(BIT 1) | NETWORK_INFRA(BIT 16)

-- Connac3 cipher & TXD/RXD constants (`mt76_connac_mcu.h:1180`: 4=TKIP, 5=AES_CCMP, 0x0A=BIP_CMAC_128!)
def cipherCcmp128        : UInt8  := 0x05
def cipherBipCmac128     : UInt8  := 0x0A
def mtTxdSize            : Nat    := 32
def mtRxdSize            : Nat    := 32
def mcuUniTxdSize        : Nat    := 48   -- 32B txd[8] + 16B uni header

-- Packet slab offsets inside `Hal.BpiDmaArena.wifiRing` (`0x54800000`, 8 MiB, 256 entries × 2 KiB = 512 KiB/slab)
def mcuTxSlabOff         : UInt64 := 0x00010000 -- 64 KiB  (32 × 2 KiB MCU cmd buffers)
def dataTxSlabOff        : UInt64 := 0x00020000 -- 512 KiB (256 × 2 KiB 802.11 TX buffers)
def dataRxSlabOff        : UInt64 := 0x000A0000 -- 512 KiB (256 × 2 KiB 802.11 RX buffers)
def mcuRxSlabOff         : UInt64 := 0x00120000 -- 512 KiB (256 × 2 KiB RXQ_MCU_WM event buffers)
def mcuWaRxSlabOff       : UInt64 := 0x001A0000 -- 512 KiB (256 × 2 KiB RXQ_MCU_WA event buffers)
def rx2TxFreeSlabOff     : UInt64 := 0x00220000 -- 512 KiB (256 × 2 KiB RXQ_MCU_WA_MAIN buffers)
def dataRxBand2SlabOff   : UInt64 := 0x00340000 -- 512 KiB (256 × 2 KiB RXQ_BAND2 6 GHz buffers, disjoint from eepBasePa @ 0x320000)
def pktBufBytes          : UInt64 := 2048

-- Zero-copy DL buffer pool + software pacing queue (`MtkEth RX -> dlPaceQPa -> MT7996 TX`, `[0x55000000, 0x55820000)` NC DMA)
def dlPoolBufsBase       : UInt64 := 0x55000000 -- 4,096 × 2048 B = 8.0 MiB [0x55000000, 0x55800000)
def dlPoolCount          : UInt32 := 4096       -- mask 4095
def dlFreeRingPa         : UInt64 := 0x55800000 -- 4,096 × 4 B = 16 KiB [0x55800000, 0x55804000)
def dlTokBufPa           : UInt64 := 0x55804000 -- 2,048 × 4 B = 8 KiB  [0x55804000, 0x55806000) (tok 0..2047 -> bufPa)
def dlPaceQPa            : UInt64 := 0x55810000 -- 4,096 × 16 B = 64 KiB [0x55810000, 0x55820000) (+0 bufPa, +4 len, +8 wlan, +12 enqMs)
def dlPaceMaxHw          : UInt32 := 384        -- cap in-flight MT7996 WA tokens at 384 (512 triggered err+=205 on live WAN)
def apBenchBufPa         : UInt64 := 0x543D8000 -- 4 × 2 KiB = 8 KiB static pre-built frames for AP BENCH TX

-- Disjoint 2.0 MiB NC DMA TX slabs per band (above MtkEth.ulFreeRingPa @ [0x55A00000, 0x55A00800))
def txBand0SlabPa        : UInt64 := 0x55A10000 -- 2.0 MiB (1,024 × 2,048 B) [0x55A10000, 0x55C10000)
def txBand1SlabPa        : UInt64 := 0x55C10000 -- 2.0 MiB (1,024 × 2,048 B) [0x55C10000, 0x55E10000)

@[inline] private def txSlabPaForBand (bandIdx : UInt8) : UInt64 :=
  if bandIdx == 2 then Mt7996.dataTxSlabPa
  else if bandIdx == 1 then txBand1SlabPa
  else txBand0SlabPa

@[inline] def bmcWlanIdxForBss (bssIdx : UInt8) : UInt16 :=
  mt7996BmcWlanIdx - bssIdx.toUInt16

@[inline] private def txRingIdForBand (bandIdx : UInt8) : UInt32 :=
  if bandIdx == 2 then Mt7996.txqBand2 else if bandIdx == 1 then Mt7996.txqBand1 else Mt7996.txqBand0

@[inline] private def txDescPaForBand (bandIdx : UInt8) : UInt64 :=
  if bandIdx == 2 then Mt7996.txBand2DescPa
  else if bandIdx == 1 then Mt7996.txBand1DescPa
  else Mt7996.txBand0DescPa

@[inline] private def rxRingIdForBand (bandIdx : UInt8) : UInt32 :=
  if bandIdx == 2 then Mt7996.rxqBand2 else Mt7996.rxqBand0

@[inline] private def rxDescOffForBand (bandIdx : UInt8) : UInt64 :=
  if bandIdx == 2 then 0xB000 else 0xA000

@[inline] private def rxBufOffForBand (bandIdx : UInt8) : UInt64 :=
  if bandIdx == 2 then dataRxBand2SlabOff else dataRxSlabOff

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

/-- Builds a 48-byte Connac3 `struct mt76_connac2_mcu_uni_txd` + `payload` for `TXQ_MCU_WA`/`WM`. -/
def encodeUniMcuCmd (cid : UInt16) (seq : UInt8) (payload : @& ByteArray)
    (s2dIdx : UInt8 := mcuS2dH2n) (opt : UInt8 := uniCmdOptAckSet) : ByteArray := Id.run do
  let totalLen : UInt32 := (mcuUniTxdSize + payload.size).toUInt32
  let bodyLen  : UInt16 := (16 + payload.size).toUInt16 -- total length excluding txd[8] (32B)
  -- txd[0]: [15:0]=tx_byte_count, [24:23]=TX_TYPE_CMD(2), [31:25]=Q_IDX(0x20=MCU)
  let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| ((2 : UInt32) <<< 23) ||| ((0x20 : UInt32) <<< 25)
  -- txd[1]: [15:14]=MT_HDR_FORMAT_CMD(1) (`mt76_connac3_mac.h:232`, `MT_TXD1_HDR_FORMAT = GENMASK(15, 14)`)
  let txd1 : UInt32 := (1 : UInt32) <<< 14
  let mut out := ByteArray.emptyWithCapacity (mcuUniTxdSize + payload.size)
  out := pushU32Le out txd0
  out := pushU32Le out txd1
  out := pushZeros out 24 -- txd[2..7]
  -- DW1: len (2B) + cid (2B)
  out := pushU16Le out bodyLen
  out := pushU16Le out cid
  -- DW2: rsv (1B) + pkt_type (0xA0) + frag_n (0) + seq (1B)
  out := (((out.push 0).push mcuPktId).push 0).push seq
  -- DW3: checksum (0) + s2d_index (H2N=0 or H2CN=3) + option (ACK|UNI|SET=7 or QUERY=3)
  out := pushU16Le out 0
  out := (out.push s2dIdx).push opt
  -- DW4: rsv[4]
  out := pushZeros out 4
  -- Append TLV payload
  for i in [:payload.size] do
    out := out.push (payload.get! i)
  return out

/-- Returns the 80 MHz VHT/HE/EHT center channel for a 5 GHz primary channel. -/
def centerChan80 (ch : UInt8) : UInt8 :=
  if ch >= 36 && ch <= 48 then 42
  else if ch >= 52 && ch <= 64 then 58
  else if ch >= 100 && ch <= 112 then 106
  else if ch >= 116 && ch <= 128 then 122
  else if ch >= 132 && ch <= 144 then 138
  else if ch >= 149 && ch <= 161 then 155
  else ch

/-- Returns the 160 MHz VHT/HE/EHT center channel for a 5 GHz primary channel (falls back to 80 MHz). -/
def centerChan160 (ch : UInt8) : UInt8 :=
  if ch >= 36 && ch <= 64 then 50
  else if ch >= 100 && ch <= 128 then 114
  else centerChan80 ch

/-- Returns the 80 MHz center channel for a 6 GHz primary channel (`1,5,9,...,221`). -/
def centerChan6g80 (ch : UInt8) : UInt8 :=
  if ch == 0 then 7 else ((ch - 1) / 16) * 16 + 7

/-- Returns the 160 MHz center channel for a 6 GHz primary channel (`1..29->15, 33..61->47, ...`). -/
def centerChan6g160 (ch : UInt8) : UInt8 :=
  if ch == 0 then 15 else ((ch - 1) / 32) * 32 + 15

/-- Returns the 320 MHz (`320-1`) center channel for a 6 GHz primary channel (`1..61->31, 65..125->95, 129..189->159`). -/
def centerChan6g320 (ch : UInt8) : UInt8 :=
  if ch == 0 then 31
  else if ch <= 61 then 31
  else if ch <= 125 then 95
  else 159

/-- Connac3 `CMD_CBW_*` channel width code (`mt76_connac.h:64`: 320MHz = 7, NOT 4!). -/
def bwMhzToCode (bwMhz : UInt16) : UInt8 :=
  if bwMhz >= 320 then 7 else if bwMhz >= 160 then 3 else if bwMhz >= 80 then 2 else if bwMhz >= 40 then 1 else 0

/-- Linux `enum ieee80211_sta_rx_bandwidth` code (`mt7996_mcu.c:2319`: `bf->bw` uses 4 for 320MHz, NOT 7!). -/
private def bwMhzToStaRxBw (bwMhz : UInt16) : UInt8 :=
  if bwMhz >= 320 then 4 else if bwMhz >= 160 then 3 else if bwMhz >= 80 then 2 else if bwMhz >= 40 then 1 else 0

/-- Upstream `mt7996_mcu_sta_bfer_tlv` `matrix[tx_ant][ncol]` (`mt7996/mcu.c:2275`). -/
private def bfMem20m (txAnt ncol : UInt8) : UInt8 :=
  match txAnt, ncol with
  | 1, 0 => 1 | 1, 1 => 1
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 4
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 6
  | _, _ => 0

/-- Builds a 32-byte Connac3 `MT_TXD` header (`txd[0..7]`) for an 802.11 mgmt or data frame.
    Encrypted unicast Data frames omit `MT_TXD1_FIXED_RATE`, `MT_TXD6_FIXED_BW`, and `MT_TXD3_BA_DISABLE`
    so MT7996 HW Rate Adaptation (`auto_rate=1`) and A-MPDU Block Ack scale to 80 MHz VHT/HE/EHT MCS 9/11/13. -/
def encodeDataTxd (frameLen : Nat) (wlanIdx : UInt16 := 0) (isMgmt : Bool := false)
    (fc0 : UInt8 := 0x80) (encrypted : Bool := false) (seqCtrl : UInt16 := 0)
    (bandIdx : UInt8 := 0) (isAddbaReq : Bool := false) (bssIdx : UInt8 := 0) : ByteArray := Id.run do
  let totalLen : UInt32 := (mtTxdSize + frameLen).toUInt32
  -- Map `wlanIdx == 0` -> `MT7996_WTBL_RESERVED - bssIdx` (per-BSS BMC/mgmt WTBL entry)!
  let hwWlanIdx : UInt32 := (if wlanIdx == 0 then bmcWlanIdxForBss bssIdx else wlanIdx).toUInt32 &&& 0xFFF
  let isBeacon := isMgmt && ((fc0 >>> 4) &&& 0xF) == 8
  let isBcastData := !isMgmt && wlanIdx == 0
  let isQosData := !isMgmt && ((fc0 &&& 0x80) != 0)
  let useAutoRate := !isMgmt && encrypted && wlanIdx != 0
  let hdrWords : UInt32 := if isQosData then 13 else 12 -- 26B QoS hdr / 2 vs 24B / 2
  let fixedRateTbl : UInt32 :=
    (if bandIdx >= 1 then (mt7996BasicRatesTbl + 4) else mt7996BasicRatesTbl).toUInt32 &&& 0x3F
  -- txd[0]: [15:0]=tx_byte_count, [24:23]=PKT_FMT(0=CT), [31:25]=Q_IDX(0x10=ALTX mgmt, 1=WMM0 AC_BE data & ADDBA_REQ matching wmm_idx=0)
  let qIdx : UInt32 := if isMgmt && !isAddbaReq then 0x10 else 1
  let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| (qIdx <<< 25)
  -- txd[1]: [11:0]=wlan_idx, [13:12]=TGID(bandIdx), [15:14]=HDR_FORMAT_802_11(2), [20:16]=HDR_INFO, [23:21]=TID(2=ADDBA), [31]=FIXED_RATE
  let txd1 : UInt32 := hwWlanIdx ||| ((bandIdx.toUInt32 &&& 0x3) <<< 12) |||
    ((2 : UInt32) <<< 14) ||| (hdrWords <<< 16) |||
    (if isAddbaReq then ((2 : UInt32) <<< 21) else (0 : UInt32)) |||
    (if useAutoRate then (0 : UInt32) else ((1 : UInt32) <<< 31))
  -- txd[2]: exact [5:4]=FRAME_TYPE | [3:0]=SUB_TYPE from 802.11 fc0 (`mt7996_mac_write_txwi_80211:825`)
  let fcType : UInt32 := ((fc0 >>> 2) &&& 0x3).toUInt32
  let fcStype : UInt32 := ((fc0 >>> 4) &&& 0xF).toUInt32
  let txd2 : UInt32 := (fcType <<< 4) ||| fcStype
  -- txd[3]: NO_ACK(0)|BCM(4) for beacon/bcast data, PROTECT_FRAME(1) for encrypted data,
  -- REM_TX_COUNT=15([15:11]), BA_DISABLE(28) on non-ADDBA mgmt/EAPOL/bcast only, SW_POWER_MGMT(29).
  let _ := seqCtrl
  let txd3 : UInt32 := ((15 : UInt32) <<< 11) |||
    (if isBeacon then (1 : UInt32) ||| ((1 : UInt32) <<< 4) ||| ((1 : UInt32) <<< 28)
     else if isBcastData then (1 : UInt32) ||| ((1 : UInt32) <<< 4) ||| ((1 : UInt32) <<< 28) ||| ((1 : UInt32) <<< 29) |||
          (if encrypted then ((1 : UInt32) <<< 1) else 0)
     else ((1 : UInt32) <<< 29) ||| (if !isAddbaReq && (isMgmt || !encrypted) then ((1 : UInt32) <<< 28) else 0) |||
          (if encrypted then ((1 : UInt32) <<< 1) else 0))
  -- txd[6]: DAS(BIT 2) | DIS_MAT(BIT 3 for non-ADDBA mgmt/EAPOL) | MSDU_CNT=1([9:4]) | TX_RATE([21:16]) | FIXED_BW(BIT 25) | VTA(BIT 28)
  let txd6 : UInt32 := ((1 : UInt32) <<< 2) ||| ((1 : UInt32) <<< 4) ||| ((1 : UInt32) <<< 28) |||
    (if useAutoRate then (0 : UInt32) else (fixedRateTbl <<< 16) ||| ((1 : UInt32) <<< 25)) |||
    (if !isAddbaReq && (isMgmt || !encrypted) then ((1 : UInt32) <<< 3) else 0)
  -- txd[5]: request host TXS (`MT_TXD5_TX_STATUS_HOST | pid=0x42`) on ADDBA_REQ for HW ACK X-ray
  let txd5 : UInt32 := if isAddbaReq then (((1 : UInt32) <<< 10) ||| (0x42 : UInt32)) else 0
  -- txd[7]: MT_TXD7_MAC_TXD (BIT 27) required by HW for ADDBA_REQ (`mt7996/mac.c:805`)
  let txd7 : UInt32 := if isAddbaReq then ((1 : UInt32) <<< 27) else 0
  let mut out := ByteArray.emptyWithCapacity mtTxdSize
  out := pushU32Le out txd0
  out := pushU32Le out txd1
  out := pushU32Le out txd2
  out := pushU32Le out txd3
  out := pushU32Le out 0 -- txd[4]
  out := pushU32Le out txd5 -- txd[5]
  out := pushU32Le out txd6
  out := pushU32Le out txd7
  return out

/-- Builds an exact 32-byte Connac3 Beacon `MT_TXD` (`mt7996_mac_write_txwi` +
    `mt7996_mac_write_txwi_80211` for `BSS_CHANGED_BEACON`) for `UNI_BSS_INFO_BCN_CONTENT`. -/
def encodeBeaconTxd (bcnLen : Nat) (bandIdx : UInt8 := 0) (rateTblIdx : UInt8 := mt7996BeaconRatesTbl) : ByteArray := Id.run do
  let totalLen : UInt32 := (mtTxdSize + bcnLen).toUInt32
  -- txd[0]: TX_BYTES | PKT_FMT=MT_TX_TYPE_FW(3) | Q_IDX=MT_LMAC_BCN0(0x12)
  let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| ((3 : UInt32) <<< 23) ||| ((0x12 : UInt32) <<< 25)
  -- txd[1]: WLAN_IDX=0 (`dev->mt76.global_wcid`, `mt7996_mcu_beacon_cont:3357`) | TGID=bandIdx | HDR_FORMAT=802_11(2) | HDR_INFO=12(24B/2) | FIXED_RATE(BIT 31)
  let txd1 : UInt32 := ((bandIdx.toUInt32 &&& 0x3) <<< 12) |||
    ((2 : UInt32) <<< 14) ||| ((12 : UInt32) <<< 16) ||| ((1 : UInt32) <<< 31)
  -- txd[2]: FRAME_TYPE=0 (MGMT) | SUB_TYPE=8 (BEACON)
  let txd2 : UInt32 := 0x00000008
  -- txd[3]: NO_ACK(BIT 0) | BCM(BIT 4) | REM_TX_COUNT=0x1F([15:11]) | BA_DISABLE(BIT 28) (SW_POWER_MGMT cleared for beacon)
  let txd3 : UInt32 := (1 : UInt32) ||| ((1 : UInt32) <<< 4) ||| ((0x1F : UInt32) <<< 11) ||| ((1 : UInt32) <<< 28)
  -- txd[6]: DAS(BIT 2) | DIS_MAT(BIT 3) | MSDU_CNT=1([9:4]) | TX_RATE([21:16]) | FIXED_BW(BIT 25) | VTA(BIT 28)
  let txd6 : UInt32 := ((1 : UInt32) <<< 2) ||| ((1 : UInt32) <<< 3) ||| ((1 : UInt32) <<< 4) |||
    ((rateTblIdx.toUInt32 &&& 0x3F) <<< 16) ||| ((1 : UInt32) <<< 25) ||| ((1 : UInt32) <<< 28)
  let mut out := ByteArray.emptyWithCapacity mtTxdSize
  out := pushU32Le out txd0
  out := pushU32Le out txd1
  out := pushU32Le out txd2
  out := pushU32Le out txd3
  out := pushU32Le out 0 -- txd[4]
  out := pushU32Le out 0 -- txd[5]
  out := pushU32Le out txd6
  out := pushU32Le out 0 -- txd[7]
  return out

/-- Finds the byte offset of the TIM IE (ID=5) inside an 802.11 Beacon frame (after 36B header+fixed). -/
private def findTimIePos (bcn : @& ByteArray) : UInt16 := Id.run do
  let mut pos : Nat := 36
  for _ in [:32] do
    if pos + 2 > bcn.size then break
    let ieId := bcn.get! pos
    let ieLen := (bcn.get! (pos + 1)).toNat
    if ieId == 5 then return pos.toUInt16
    pos := pos + 2 + ieLen
  return 0

/-- Strips the Connac3 `MT_RXD` header (`mt7996/mac.c:mt7996_mac_fill_rx:522-647`):
    base 32B + optional `GROUP_4` (BIT 19, +16B) + `GROUP_1` (BIT 16, +16B) + `GROUP_2` (BIT 17, +16B)
    + `GROUP_3` (BIT 18, +16B, plus nested `GROUP_5` BIT 20, +96B) + `2 * remove_pad` (`rxd2[15:13]`),
    returning the raw 802.11 MAC frame (minimum 24 bytes). -/
def stripDataRxd (pkt : @& ByteArray) : Option ByteArray :=
  if pkt.size < mtRxdSize + 24 then none
  else
    let rxd0 : UInt32 :=
      (pkt.get! 0).toUInt32 ||| ((pkt.get! 1).toUInt32 <<< 8) |||
      ((pkt.get! 2).toUInt32 <<< 16) ||| ((pkt.get! 3).toUInt32 <<< 24)
    let rawPktType := (rxd0 >>> 27) &&& 0x1F
    let swType := (rxd0 >>> 16) &&& 0xFFFF
    let pktType := if rawPktType != 2 && (swType &&& 0x380F) == 0x3801 then 2 else rawPktType
    -- Accept PKT_TYPE_NORMAL (2), MT_RXD0_SW_PKT_TYPE_FRAME (0x3801), or QEMU test fixture (0)
    if pktType != 0 && pktType != 2 then none
    else
      let rxByteCnt := (rxd0 &&& 0xFFFF).toNat
      let endPos := if rxByteCnt >= mtRxdSize + 24 && rxByteCnt <= pkt.size then rxByteCnt else pkt.size
      let rxd1 : UInt32 :=
        (pkt.get! 4).toUInt32 ||| ((pkt.get! 5).toUInt32 <<< 8) |||
        ((pkt.get! 6).toUInt32 <<< 16) ||| ((pkt.get! 7).toUInt32 <<< 24)
      let rxd2 : UInt32 :=
        (pkt.get! 8).toUInt32 ||| ((pkt.get! 9).toUInt32 <<< 8) |||
        ((pkt.get! 10).toUInt32 <<< 16) ||| ((pkt.get! 11).toUInt32 <<< 24)
      let g4 := if (rxd1 &&& ((1 : UInt32) <<< 19)) != 0 then 16 else 0
      let g1 := if (rxd1 &&& ((1 : UInt32) <<< 16)) != 0 then 16 else 0
      let g2 := if (rxd1 &&& ((1 : UInt32) <<< 17)) != 0 then 16 else 0
      let g3 := if (rxd1 &&& ((1 : UInt32) <<< 18)) != 0 then 16 else 0
      let g5 := if g3 != 0 && (rxd1 &&& ((1 : UInt32) <<< 20)) != 0 then 96 else 0
      let removePad := ((rxd2 >>> 13) &&& 0x7).toNat -- MT_RXD2_NORMAL_HDR_OFFSET = GENMASK(15, 13)
      let start := mtRxdSize + g4 + g1 + g2 + g3 + g5 + 2 * removePad
      if start + 24 > endPos then none
      else some (sliceBytes pkt start (endPos - start))

/-! ## 4. Runtime Ring State & QEMU Loopback Queues -/

structure McuStats where
  ringsReady   : Bool   := false
  efusePushed  : Bool   := false
  mcuSeq       : UInt8  := 0
  mcuCmdCount  : UInt64 := 0
  mcuAcks      : UInt64 := 0
  uniErrs      : UInt32 := 0
  lastUniErr   : UInt32 := 0
  txFrames     : UInt64 := 0
  rxFrames     : UInt64 := 0
  keyInstalls  : UInt64 := 0
  lastChannel  : UInt8  := 6
  activeBand   : UInt8  := 0
  activeBw     : UInt16 := 20
  activeIs6g   : Bool   := false
  ehtEnabled   : Bool   := true
  mcuTxIdx     : UInt32 := 0
  mcuWaTxIdx   : UInt32 := 0
  mcuRxIdx     : UInt32 := 0
  mcuWaRxIdx   : UInt32 := 0
  rx2TxFreeIdx : UInt32 := 0
  dataTxIdx    : UInt32 := 0
  dataTxIdx0   : UInt32 := 0
  dataTxIdx1   : UInt32 := 0
  dataRxIdx    : UInt32 := 0
  dataRxIdx0   : UInt32 := 0
  cachedDtxIdx : UInt32 := 0
  cachedDtxIdx0 : UInt32 := 0
  cachedDtxIdx1 : UInt32 := 0
  pendingTxKick : Bool  := false
  pendingTxKick0 : Bool := false
  pendingTxKick1 : Bool := false
  pendingTxCount : UInt32 := 0
  pendingTxCount0 : UInt32 := 0
  pendingTxCount1 : UInt32 := 0
  firstPendingTxTick : UInt64 := 0
  firstPendingTxTick0 : UInt64 := 0
  firstPendingTxTick1 : UInt64 := 0
  inRxFrag     : Bool   := false
  inRxFrag0    : Bool   := false
  txToken      : UInt16 := 1
  mgmtTxToken  : UInt16 := 2048 -- disjoint [2048..3071] pool for mgmt/beacon/broadcast/fallback so RX2 never collides with dlTokBufPa[0..2047]
  lastBcnTick  : UInt64 := 0
  lastStaRateTick : UInt64 := 0
  bcnSeqNum    : UInt16 := 1
  dlPoolInit   : Bool   := false
  dlFreeHead   : UInt32 := 0
  dlFreeTail   : UInt32 := 0
  dlFreeCount  : UInt32 := 0
  dlZcCount    : UInt64 := 0
  dlCopyCount  : UInt64 := 0
  dlMinFree    : UInt32 := 4096
  dlQHead      : UInt32 := 0
  dlQTail      : UInt32 := 0
  dlQCount     : UInt32 := 0
  dlQMax       : UInt32 := 0
  dlAqmDrops   : UInt64 := 0
  lastAqmDropMs : UInt64 := 0
  rx2MaxBurst  : UInt32 := 0
  txKickThresh : UInt32 := 128  -- live-proven best on 160 MHz Fast.com: 1.2 Gbps DL / 810 Mbps UL / 10 ms loaded
  txCoalesceUs : UInt32 := 250
  dlMaxHw      : UInt32 := 1024 -- 0 new AQM drops across 6.35M bridged frames, txf_err=0.0036%
  deriving BEq, Repr, Inhabited

structure BssSlot where
  active      : Bool      := false
  bssIdx      : UInt8     := 0
  bandIdx     : UInt8     := 0
  bssid       : ByteArray := ByteArray.empty
  channel     : UInt8     := 0
  bwMhz       : UInt16    := 20
  is6g        : Bool      := false
  ehtEn       : Bool      := true
  beacon      : ByteArray := ByteArray.empty
  lastBcnTick : UInt64    := 0
  bcnSeqNum   : UInt16    := 1
  deriving BEq, Inhabited

@[inline] def getDataTxIdx (st : McuStats) (bandIdx : UInt8) : UInt32 :=
  if bandIdx == 2 then st.dataTxIdx else if bandIdx == 1 then st.dataTxIdx1 else st.dataTxIdx0

@[inline] def setDataTxIdx (st : McuStats) (bandIdx : UInt8) (v : UInt32) : McuStats :=
  if bandIdx == 2 then { st with dataTxIdx := v }
  else if bandIdx == 1 then { st with dataTxIdx1 := v }
  else { st with dataTxIdx0 := v }

@[inline] private def getCachedDtxIdx (st : McuStats) (bandIdx : UInt8) : UInt32 :=
  if bandIdx == 2 then st.cachedDtxIdx else if bandIdx == 1 then st.cachedDtxIdx1 else st.cachedDtxIdx0

@[inline] private def setCachedDtxIdx (st : McuStats) (bandIdx : UInt8) (v : UInt32) : McuStats :=
  if bandIdx == 2 then { st with cachedDtxIdx := v }
  else if bandIdx == 1 then { st with cachedDtxIdx1 := v }
  else { st with cachedDtxIdx0 := v }

@[inline] private def getPendingTxKick (st : McuStats) (bandIdx : UInt8) : Bool :=
  if bandIdx == 2 then st.pendingTxKick else if bandIdx == 1 then st.pendingTxKick1 else st.pendingTxKick0

@[inline] private def getPendingTxCount (st : McuStats) (bandIdx : UInt8) : UInt32 :=
  if bandIdx == 2 then st.pendingTxCount else if bandIdx == 1 then st.pendingTxCount1 else st.pendingTxCount0

@[inline] private def getFirstPendingTxTick (st : McuStats) (bandIdx : UInt8) : UInt64 :=
  if bandIdx == 2 then st.firstPendingTxTick else if bandIdx == 1 then st.firstPendingTxTick1 else st.firstPendingTxTick0

@[inline] private def setTxCursor (st : McuStats) (bandIdx : UInt8)
    (txIdx cachedDtx : UInt32) (kick : Bool) (pendCnt : UInt32) (firstTick : UInt64) : McuStats :=
  if bandIdx == 2 then
    { st with dataTxIdx := txIdx, cachedDtxIdx := cachedDtx, pendingTxKick := kick,
              pendingTxCount := pendCnt, firstPendingTxTick := firstTick }
  else if bandIdx == 1 then
    { st with dataTxIdx1 := txIdx, cachedDtxIdx1 := cachedDtx, pendingTxKick1 := kick,
              pendingTxCount1 := pendCnt, firstPendingTxTick1 := firstTick }
  else
    { st with dataTxIdx0 := txIdx, cachedDtxIdx0 := cachedDtx, pendingTxKick0 := kick,
              pendingTxCount0 := pendCnt, firstPendingTxTick0 := firstTick }

@[inline] def getDataRxIdx (st : McuStats) (isBand2 : Bool) : UInt32 :=
  if isBand2 then st.dataRxIdx else st.dataRxIdx0

@[inline] private def getInRxFrag (st : McuStats) (isBand2 : Bool) : Bool :=
  if isBand2 then st.inRxFrag else st.inRxFrag0

@[inline] private def setRxCursor (st : McuStats) (isBand2 : Bool) (rxIdx : UInt32) (frag : Bool) : McuStats :=
  if isBand2 then { st with dataRxIdx := rxIdx, inRxFrag := frag }
  else { st with dataRxIdx0 := rxIdx, inRxFrag0 := frag }

initialize mcuStatsRef       : IO.Ref McuStats ← IO.mkRef {}
initialize activeBeaconRef   : IO.Ref ByteArray ← IO.mkRef ByteArray.empty
initialize bssSlotsRef       : IO.Ref (Array BssSlot) ←
  IO.mkRef #[{ bandIdx := 0 }, { bandIdx := 1 }, { bandIdx := 2 }]
initialize pendingRxFramesRef : IO.Ref (Array ByteArray) ← IO.mkRef #[]
initialize qemuRxQRef        : IO.Ref (Array ByteArray) ← IO.mkRef #[]
initialize qemuTxQRef        : IO.Ref (Array ByteArray) ← IO.mkRef #[]
initialize qemuMcuQRef       : IO.Ref (Array ByteArray) ← IO.mkRef #[]

def getBssSlot (bandIdx : UInt8) : BaseIO BssSlot := do
  let slots ← bssSlotsRef.get
  let idx := bandIdx.toNat
  if idx < slots.size then return slots[idx]!
  return {}

def setBssSlot (slot : BssSlot) : BaseIO Unit := do
  let idx := slot.bandIdx.toNat
  if idx >= 3 then return ()
  let slots ← bssSlotsRef.get
  if idx < slots.size then
    bssSlotsRef.set (slots.set! idx slot)

def clearBssSlot (bandIdx : UInt8) : BaseIO Unit := do
  let idx := bandIdx.toNat
  if idx >= 3 then return ()
  let slots ← bssSlotsRef.get
  if idx < slots.size then
    bssSlotsRef.set (slots.set! idx { bandIdx := bandIdx })

def drainPendingRxFrames : BaseIO (Array ByteArray) := do
  let cur ← pendingRxFramesRef.get
  if cur.size == 0 then return #[]
  pendingRxFramesRef.set #[]
  return cur

def getStats : BaseIO McuStats := mcuStatsRef.get

/-- Returns current free DL zero-copy buffer count (0..1024). -/
def getDlFreeCount : BaseIO UInt32 := do
  return (← mcuStatsRef.get).dlFreeCount

/-- Updates live TX doorbell coalescing + HW in-flight cap knobs
    (`kick` in `1..1024`, `coalesceUs` in `0..10000`, `maxHw` in `64..1024`; enforces `kick < maxHw`). -/
def setTxTuning (kick coalesceUs : UInt32) (maxHw : UInt32 := 0) : BaseIO (UInt32 × UInt32 × UInt32) := do
  let c : UInt32 := if coalesceUs > 10000 then 10000 else coalesceUs
  let st ← mcuStatsRef.get
  let mh : UInt32 :=
    if maxHw == 0 then st.dlMaxHw
    else if maxHw < 64 then 64
    else if maxHw > 1024 then 1024
    else maxHw
  let rawK : UInt32 := if kick == 0 then 1 else if kick > 1024 then 1024 else kick
  let k : UInt32 := if rawK >= mh then mh - 1 else rawK
  mcuStatsRef.set { st with txKickThresh := k, txCoalesceUs := c, dlMaxHw := mh }
  return (k, c, mh)

/-- Initializes the 4,096-buffer DL zero-copy pool and software pacing queue ONCE
    (on repeat calls, reclaims queued `dlPaceQPa` entries and non-zero `dlTokBufPa` entries cleanly). -/
def initDlPoolOnce : BaseIO Unit := do
  let st ← mcuStatsRef.get
  if !st.dlPoolInit then
    for i in [:dlPoolCount.toNat] do
      let pa := dlPoolBufsBase + i.toUInt64 * pktBufBytes
      Hal.wr32 (dlFreeRingPa + i.toUInt64 * 4) pa.toUInt32
    Hal.memzero dlTokBufPa (2048 * 4)
    Hal.memzero dlPaceQPa (dlPoolCount.toUInt64 * 16)
    Hal.dmb
    mcuStatsRef.set { st with
      dlPoolInit := true, dlFreeHead := 0, dlFreeTail := 0, dlFreeCount := dlPoolCount,
      dlMinFree := dlPoolCount, dlQHead := 0, dlQTail := 0, dlQCount := 0, dlQMax := 0 }
  else
    let mask := dlPoolCount - 1
    let mut tail := st.dlFreeTail &&& mask
    let mut freeCnt := st.dlFreeCount
    let mut qHead := st.dlQHead &&& mask
    for _ in [:st.dlQCount.toNat] do
      let slotPa := dlPaceQPa + qHead.toUInt64 * 16
      let qBufPa ← Hal.rd32 slotPa
      Hal.wr32 slotPa 0
      if qBufPa != 0 && freeCnt < dlPoolCount then
        Hal.wr32 (dlFreeRingPa + tail.toUInt64 * 4) qBufPa
        tail := (tail + 1) &&& mask
        freeCnt := freeCnt + 1
      qHead := (qHead + 1) &&& mask
    for tok in [:2048] do
      let pa32 ← Hal.rd32 (dlTokBufPa + tok.toUInt64 * 4)
      if pa32 != 0 then
        Hal.wr32 (dlTokBufPa + tok.toUInt64 * 4) 0
        if freeCnt < dlPoolCount then
          Hal.wr32 (dlFreeRingPa + tail.toUInt64 * 4) pa32
          tail := (tail + 1) &&& mask
          freeCnt := freeCnt + 1
    mcuStatsRef.set { st with
      dlFreeTail := tail, dlFreeCount := freeCnt,
      dlQHead := 0, dlQTail := 0, dlQCount := 0 }

def setEhtEnabled (en : Bool) : BaseIO Unit := do
  let st ← mcuStatsRef.get
  mcuStatsRef.set { st with ehtEnabled := en }

def setActiveIs6g (v : Bool) : BaseIO Unit := do
  let st ← mcuStatsRef.get
  mcuStatsRef.set { st with activeIs6g := v }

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
  let q ← qemuRxQRef.swap #[]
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

/-- Pre-populates `RXQ_BAND0` (ring 4) descriptors with 2 KiB buffers inside `Hal.BpiDmaArena.wifiRing`
    while preserving live `RXQ_MCU_WM` (ring 0) hardware `DRX_IDX` after ROM firmware boot. -/
def initMcuRings (isQemuVirt : Bool) (dma : @& Hal.BpiDmaArena) : BaseIO Bool := do
  initDlPoolOnce
  let st0 ← mcuStatsRef.get
  if !isQemuVirt && st0.ringsReady then
    return true
  let wifiSt ← Mt7996.getState
  if !isQemuVirt then
    if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return false
    let bar0 := wifiSt.bar0Pa
    let nEnt := Mt7996.wifiRingEntries.toNat
    -- Populate RXQ_BAND0 (ring 4, desc at wifiRing + 0xA000) and RXQ_BAND2 (ring 5, desc at wifiRing + 0xB000)
    -- NOTE: Do NOT re-zero RXQ_MCU_WM (ring 0) — hardware DRX_IDX is already at `wifiSt.mcuWmRxIdx`!
    let rxBand0DescBase := dma.wifiRing + 0xA000
    let rxBand2DescBase := dma.wifiRing + 0xB000
    for i in [:nEnt] do
      let descPa := rxBand0DescBase + i.toUInt64 * Mt7996.wifiDescBytes
      let bufPa  := dma.wifiRing + dataRxSlabOff + i.toUInt64 * pktBufBytes
      Hal.wr32 (descPa + 0x00) bufPa.toUInt32
      Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
      Hal.wr32 (descPa + 0x08) 0
      Hal.wr32 (descPa + 0x0C) 0
      let descPa2 := rxBand2DescBase + i.toUInt64 * Mt7996.wifiDescBytes
      let bufPa2  := dma.wifiRing + dataRxBand2SlabOff + i.toUInt64 * pktBufBytes
      Hal.wr32 (descPa2 + 0x00) bufPa2.toUInt32
      Hal.wr32 (descPa2 + 0x04) (pktBufBytes.toUInt32 <<< 16)
      Hal.wr32 (descPa2 + 0x08) 0
      Hal.wr32 (descPa2 + 0x0C) 0
    let ringBytes := nEnt.toUInt64 * Mt7996.wifiDescBytes
    Hal.dcacheCivac rxBand0DescBase ringBytes
    Hal.dcacheCivac rxBand2DescBase ringBytes
    Hal.dcacheCivac (dma.wifiRing + 0xC000) ringBytes
    Hal.dcacheCivac (dma.wifiRing + 0x9000) ringBytes
    Hal.dcacheCivac (dma.wifiRing + 0x8000) ringBytes
    let dataTxRingBytes := Mt7996.dataTxRingEntries.toUInt64 * Mt7996.wifiDescBytes
    Hal.dcacheCivac Mt7996.txBand0DescPa dataTxRingBytes
    Hal.dcacheCivac Mt7996.txBand1DescPa dataTxRingBytes
    Hal.dcacheCivac Mt7996.txBand2DescPa dataTxRingBytes
    Hal.dmb
    Hal.wr32 (bar0 + Mt7996.wfdma0RxBaseOff + Mt7996.rxqBand0.toUInt64 * 0x10 + 0x08) (Mt7996.wifiRingEntries - 1)
    Hal.wr32 (bar0 + Mt7996.wfdma0RxBaseOff + Mt7996.rxqBand2.toUInt64 * 0x10 + 0x08) (Mt7996.wifiRingEntries - 1)
    Hal.dmb

  let st ← mcuStatsRef.get
  let initTxIdx := if wifiSt.fwLoaded then wifiSt.mcuWmTxIdx else 0
  let initRxIdx := if wifiSt.fwLoaded then wifiSt.mcuWmRxIdx else 0
  mcuStatsRef.set { st with
    ringsReady := true, mcuTxIdx := initTxIdx, mcuWaTxIdx := 0,
    mcuRxIdx := initRxIdx, mcuWaRxIdx := 0, rx2TxFreeIdx := 0,
    dataTxIdx := 0, dataTxIdx0 := 0, dataTxIdx1 := 0,
    cachedDtxIdx := 0, cachedDtxIdx0 := 0, cachedDtxIdx1 := 0,
    pendingTxKick := false, pendingTxKick0 := false, pendingTxKick1 := false,
    pendingTxCount := 0, pendingTxCount0 := 0, pendingTxCount1 := 0,
    dataRxIdx := 0, dataRxIdx0 := 0, inRxFrag := false, inRxFrag0 := false,
    lastBcnTick := 0
  }
  return true

private def hexNibMcu (n : UInt8) : Char :=
  let d := (n &&& 0x0F).toNat
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Parses an unsolicited `MCU_UNI_EVENT_ALL_STA_INFO` (`eid = 0x6E`) buffer (`sizeof(mt7996_mcu_rxd) = 44`),
    capturing raw hex of `[36..68)` into `rx6e_hex` and updating `sta_tx`/`sta_rx` on `UNI_ALL_STA_TXRX_RATE`. -/
private def parseAllStaInfoEventHw (b : UInt64) : BaseIO Unit := do
  Hal.dcacheCivac b 128
  Hal.dmb
  let mut chars : List Char := []
  for i in [:32] do
    let v ← Hal.rd8 (b + 36 + i.toUInt64)
    chars := chars ++ [hexNibMcu (v >>> 4), hexNibMcu v]
  Mt7996.recordRx6eHex (String.ofList chars)
  let tagLo ← Hal.rd8 (b + 48)
  let tagHi ← Hal.rd8 (b + 49)
  let evTag : UInt16 := tagLo.toUInt16 ||| (tagHi.toUInt16 <<< 8)
  let numLo ← Hal.rd8 (b + 54)
  let numHi ← Hal.rd8 (b + 55)
  let staNum : Nat := (numLo.toUInt16 ||| (numHi.toUInt16 <<< 8)).toNat
  if evTag == 0 && staNum > 0 then
    let lim := min staNum 8
    let mut txParts : List String := []
    let mut rxParts : List String := []
    let mut recorded : Nat := 0
    for k in [:lim] do
      if recorded >= 4 then break
      let base := b + 60 + k.toUInt64 * 20
      let wLo ← Hal.rd8 base
      let wHi ← Hal.rd8 (base + 1)
      let widx : UInt16 := wLo.toUInt16 ||| (wHi.toUInt16 <<< 8)
      if widx > 0 && widx < 1000 then
        let txMode ← Hal.rd8 (base + 4)
        let txGi   ← Hal.rd8 (base + 7)
        let txBw   ← Hal.rd8 (base + 8)
        let txMcs  ← Hal.rd8 (base + 10)
        let txNss  ← Hal.rd8 (base + 11)
        let rxRate ← Hal.rd8 (base + 12)
        let rxMode ← Hal.rd8 (base + 13)
        let rxNsts ← Hal.rd8 (base + 14)
        let rxGi   ← Hal.rd8 (base + 15)
        let rxBw   ← Hal.rd8 (base + 18)
        let txStr := "w" ++ Nat.repr widx.toNat ++ "=" ++ Nat.repr txMode.toNat ++ ":" ++ Nat.repr txBw.toNat ++ ":" ++
          Nat.repr txMcs.toNat ++ ":" ++ Nat.repr txNss.toNat ++ ":" ++ Nat.repr txGi.toNat
        let rxStr := "w" ++ Nat.repr widx.toNat ++ "=" ++ Nat.repr rxMode.toNat ++ ":" ++ Nat.repr rxBw.toNat ++ ":" ++
          Nat.repr rxRate.toNat ++ ":" ++ Nat.repr rxNsts.toNat ++ ":" ++ Nat.repr rxGi.toNat
        txParts := txParts ++ [txStr]
        rxParts := rxParts ++ [rxStr]
        recorded := recorded + 1
    if recorded > 0 then
      Mt7996.recordStaRates (String.intercalate "," txParts) (String.intercalate "," rxParts)

/-- Parses all 48-byte `MT_TXS` entries inside a `PKT_TYPE_TXS` (`pktType == 0`) DMA buffer
    (`MT_TXS_HDR_SIZE = 16 B`, `MT_TXS_SIZE = 48 B`). -/
private def parseTxsBufHw (bufPa : UInt64) (capped : Nat) : BaseIO Unit := do
  let mut off : Nat := 16
  for _ in [:16] do
    if off + 48 > capped then break
    let txs0 ← Hal.rd32 (bufPa + off.toUInt64)
    let txs1 ← Hal.rd32 (bufPa + off.toUInt64 + 4)
    let txs2 ← Hal.rd32 (bufPa + off.toUInt64 + 8)
    let txs3 ← Hal.rd32 (bufPa + off.toUInt64 + 12)
    let pid := (txs3 >>> 24) &&& 0xFF
    Mt7996.recordTxs pid txs0 txs1 txs2
    off := off + 48

/-- Inspects a buffer received on `RX0` (`RXQ_MCU_WM`), `RX1` (`RXQ_MCU_WA`), or `RX2` (`RXQ_MCU_WA_MAIN`):
    MT7996 firmware delivers `0xD0` Action frames (`ADDBA_REQ`/`ADDBA_RESP`/`DELBA`) and `PKT_TYPE_TXS`
    on `RX1`/`RX0` as `PKT_TYPE_NORMAL (2)` / `SW_PKT_TYPE_FRAME (0x3801)`. Queues rescued 802.11 frames
    into `pendingRxFramesRef` for `WifiAp.pollWifiAndBridge` and returns `true` if handled. -/
private def tryQueueNormalRxFromBufHw (bufPa : UInt64) (pktLen : Nat) : BaseIO Bool := do
  let capped := min pktLen pktBufBytes.toNat
  if capped < 16 then return false
  let w0 ← Hal.rd32 bufPa
  let w1 ← Hal.rd32 (bufPa + 4)
  let w2 ← Hal.rd32 (bufPa + 8)
  let rawPktType := (w0 >>> 27) &&& 0x1F
  let swType := (w0 >>> 16) &&& 0xFFFF
  if rawPktType == 0 then
    parseTxsBufHw bufPa capped
    return true
  let isNormal := rawPktType == 2 || (swType &&& 0x380F) == 0x3801
  if !isNormal then return false
  if capped < mtRxdSize + 24 then return true
  let rxByteCnt := (w0 &&& 0xFFFF).toNat
  let endPos := if rxByteCnt >= mtRxdSize + 24 && rxByteCnt <= capped then rxByteCnt else capped
  let g4 := if (w1 &&& ((1 : UInt32) <<< 19)) != 0 then 16 else 0
  let g1 := if (w1 &&& ((1 : UInt32) <<< 16)) != 0 then 16 else 0
  let g2 := if (w1 &&& ((1 : UInt32) <<< 17)) != 0 then 16 else 0
  let g3 := if (w1 &&& ((1 : UInt32) <<< 18)) != 0 then 16 else 0
  let g5 := if g3 != 0 && (w1 &&& ((1 : UInt32) <<< 20)) != 0 then 96 else 0
  let removePad := ((w2 >>> 13) &&& 0x7).toNat
  let start := mtRxdSize + g4 + g1 + g2 + g3 + g5 + 2 * removePad
  if start + 24 <= endPos then
    let frame ← Hal.readBytes (bufPa + start.toUInt64) (endPos - start).toUInt32
    if frame.size >= 24 then
      Mt7996.recordRxMcuNorm (frame.get! 0)
      let q ← pendingRxFramesRef.swap #[]
      if q.size < 64 then
        pendingRxFramesRef.set (q.push frame)
      else
        pendingRxFramesRef.set q
  return true

/-- Submits a Connac3 UNI MCU command (`MCU_UNI_CMD_*`) onto WFDMA0 `TXQ_MCU_WA` (ring 20 when
    WM+WA are running, matching `mt7996_mcu_send_message:328`) and polls `RXQ_MCU_WM` (ring 0)
    for `mt7996_mcu_uni_event` ACK, parsing `status` (offset 48) on real silicon. -/
def sendMcuUniCmd (isQemuVirt : Bool) (cid : UInt16) (payload : @& ByteArray)
    (s2dIdx : UInt8 := mcuS2dH2n) : BaseIO Bool := do
  let st ← mcuStatsRef.get
  let seqRaw := (st.mcuSeq + 1) &&& 0x0F
  let seq := if seqRaw == 0 then 1 else seqRaw
  let pkt := encodeUniMcuCmd cid seq payload s2dIdx
  if pkt.size > pktBufBytes.toNat then return false

  if isQemuVirt then
    let q ← qemuMcuQRef.swap #[]
    qemuMcuQRef.set (q.push pkt)
    mcuStatsRef.set { st with mcuSeq := seq, mcuCmdCount := st.mcuCmdCount + 1, mcuAcks := st.mcuAcks + 1 }
    return true

  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return false
  let dma := Hal.mintBpiDmaArena ()
  -- Upstream `mt7996_mcu_send_message:328`: once WM+WA are running (`top == 7`), send UNI on TXQ_MCU_WA (ring 20, slot 4)
  let useWa := (wifiSt.topMisc &&& 0x7) == 7
  let txRingId := if useWa then Mt7996.txqMcuWa else Mt7996.txqMcuWm
  let descBase := if useWa then dma.wifiRing + 0x4000 else dma.wifiRing + 0x1000
  let idx := (if useWa then st.mcuWaTxIdx else st.mcuTxIdx) % Mt7996.wifiRingEntries
  let slotIdx := idx % 32
  let bufPa := dma.wifiRing + mcuTxSlabOff + slotIdx.toUInt64 * pktBufBytes
  for i in [:pkt.size] do
    Hal.wr8 (bufPa + i.toUInt64) (pkt.get! i)
  Hal.dcacheCivac bufPa pkt.size.toUInt64
  let descPa := descBase + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) ((pkt.size.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30)) -- SDL0 | LS0
  Hal.wr32 (descPa + 0x08) 0
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dcacheCivac descPa 16
  Hal.dmb
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x08) nextIdx
  Hal.dmb

  -- Poll BOTH RXQ_MCU_WM (ring 0) and RXQ_MCU_WA (ring 1) for matching `seq` UNI event ACK.
  -- `MCU_UNI_CMD_EFUSE_CTRL` final page (page 7) triggers ~5.5 s on-chip RF/DPD calibration (`30*HZ` in Linux).
  let maxWaitMs : Nat :=
    if cid == mcuUniEfuseCtrl then 15000
    else if cid == mcuUniChannelSwitch || cid == mcuUniBssInfoUpdate then 2000
    else 500
  let mut rxIdx0 := st.mcuRxIdx % Mt7996.wifiRingEntries
  let mut rxIdx1 := st.mcuWaRxIdx % Mt7996.wifiRingEntries
  let mut gotAck := false
  let mut uniStatus : UInt32 := 0xFF
  let mut lastEvInfo : UInt32 := 0
  for ms in [:maxWaitMs] do
    if ms % 500 == 499 then MtkWdt.petWdt false
    let mut progressed := false
    for _ in [:64] do
      -- Check RXQ_MCU_WM (ring 0, desc @ +0x8000, bufs @ +mcuRxSlabOff)
      let rDesc0 := dma.wifiRing + 0x8000 + rxIdx0.toUInt64 * Mt7996.wifiDescBytes
      Hal.dcacheCivac rDesc0 16
      Hal.dmb
      let ctrl0 ← Hal.rd32 (rDesc0 + 0x04)
      if (ctrl0 &&& ((1 : UInt32) <<< 31)) != 0 then
        progressed := true
        let rBuf0 := dma.wifiRing + mcuRxSlabOff + rxIdx0.toUInt64 * pktBufBytes
        let rLen0 := min (((ctrl0 >>> 16) &&& 0x3FFF).toNat) pktBufBytes.toNat
        Hal.dcacheCivac rBuf0 128
        Hal.dmb
        let rescued0 ← tryQueueNormalRxFromBufHw rBuf0 rLen0
        let rEid ← if rescued0 then pure 0 else Hal.rd8 (rBuf0 + 36)
        let rSeq ← if rescued0 then pure 0 else Hal.rd8 (rBuf0 + 37)
        let rOpt ← if rescued0 then pure 0 else Hal.rd8 (rBuf0 + 38)
        let st0 ← if rescued0 then pure 0 else Hal.rd8 (rBuf0 + 48)
        let st1 ← if rescued0 then pure 0 else Hal.rd8 (rBuf0 + 49)
        let st2 ← if rescued0 then pure 0 else Hal.rd8 (rBuf0 + 50)
        let st3 ← if rescued0 then pure 0 else Hal.rd8 (rBuf0 + 51)
        let evStatus : UInt32 :=
          st0.toUInt32 ||| (st1.toUInt32 <<< 8) ||| (st2.toUInt32 <<< 16) ||| (st3.toUInt32 <<< 24)
        Hal.wr32 (rDesc0 + 0x00) rBuf0.toUInt32
        Hal.wr32 (rDesc0 + 0x04) (pktBufBytes.toUInt32 <<< 16)
        Hal.wr32 (rDesc0 + 0x08) 0
        Hal.wr32 (rDesc0 + 0x0C) 0
        Hal.dcacheCivac rDesc0 16
        Hal.dmb
        Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + Mt7996.rxqMcuWm.toUInt64 * 0x10 + 0x08) rxIdx0
        Hal.dmb
        rxIdx0 := (rxIdx0 + 1) % Mt7996.wifiRingEntries
        if rescued0 then
          pure ()
        else if rEid == 0x6E then
          parseAllStaInfoEventHw rBuf0
        else if rSeq == seq then
          gotAck := true
          lastEvInfo := (rEid.toUInt32 <<< 24) ||| (rOpt.toUInt32 <<< 16) ||| (evStatus &&& 0xFFFF)
          uniStatus := if (rOpt &&& 0x02) != 0 && rEid == 0x01 then evStatus else 0
          break
      -- Check RXQ_MCU_WA (ring 1, desc @ +0x9000, bufs @ +mcuWaRxSlabOff)
      let rDesc1 := dma.wifiRing + 0x9000 + rxIdx1.toUInt64 * Mt7996.wifiDescBytes
      Hal.dcacheCivac rDesc1 16
      Hal.dmb
      let ctrl1 ← Hal.rd32 (rDesc1 + 0x04)
      if (ctrl1 &&& ((1 : UInt32) <<< 31)) != 0 then
        progressed := true
        let rBuf1 := dma.wifiRing + mcuWaRxSlabOff + rxIdx1.toUInt64 * pktBufBytes
        let rLen1 := min (((ctrl1 >>> 16) &&& 0x3FFF).toNat) pktBufBytes.toNat
        Hal.dcacheCivac rBuf1 128
        Hal.dmb
        let rescued1 ← tryQueueNormalRxFromBufHw rBuf1 rLen1
        let rEid ← if rescued1 then pure 0 else Hal.rd8 (rBuf1 + 36)
        let rSeq ← if rescued1 then pure 0 else Hal.rd8 (rBuf1 + 37)
        let rOpt ← if rescued1 then pure 0 else Hal.rd8 (rBuf1 + 38)
        let st0 ← if rescued1 then pure 0 else Hal.rd8 (rBuf1 + 48)
        let st1 ← if rescued1 then pure 0 else Hal.rd8 (rBuf1 + 49)
        let st2 ← if rescued1 then pure 0 else Hal.rd8 (rBuf1 + 50)
        let st3 ← if rescued1 then pure 0 else Hal.rd8 (rBuf1 + 51)
        let evStatus : UInt32 :=
          st0.toUInt32 ||| (st1.toUInt32 <<< 8) ||| (st2.toUInt32 <<< 16) ||| (st3.toUInt32 <<< 24)
        Hal.wr32 (rDesc1 + 0x00) rBuf1.toUInt32
        Hal.wr32 (rDesc1 + 0x04) (pktBufBytes.toUInt32 <<< 16)
        Hal.wr32 (rDesc1 + 0x08) 0
        Hal.wr32 (rDesc1 + 0x0C) 0
        Hal.dcacheCivac rDesc1 16
        Hal.dmb
        Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + Mt7996.rxqMcuWa.toUInt64 * 0x10 + 0x08) rxIdx1
        Hal.dmb
        rxIdx1 := (rxIdx1 + 1) % Mt7996.wifiRingEntries
        if rescued1 then
          pure ()
        else if rEid == 0x6E then
          parseAllStaInfoEventHw rBuf1
        else if rSeq == seq then
          gotAck := true
          lastEvInfo := (rEid.toUInt32 <<< 24) ||| (rOpt.toUInt32 <<< 16) ||| (evStatus &&& 0xFFFF)
          uniStatus := if (rOpt &&& 0x02) != 0 && rEid == 0x01 then evStatus else 0
          break
    if gotAck then break
    if !progressed then
      Hal.delayMs 1

  let errCode : UInt32 :=
    if !gotAck then (cid.toUInt32 <<< 16) ||| 0xFF
    else if uniStatus != 0 then (cid.toUInt32 <<< 16) ||| (uniStatus &&& 0xFFFF)
    else 0
  Mt7996.recordUniResult gotAck errCode lastEvInfo
  mcuStatsRef.set { st with
    mcuSeq      := seq
    mcuCmdCount := st.mcuCmdCount + 1
    mcuAcks     := if gotAck then st.mcuAcks + 1 else st.mcuAcks
    uniErrs     := if errCode != 0 then st.uniErrs + 1 else st.uniErrs
    lastUniErr  := if errCode != 0 then errCode else st.lastUniErr
    mcuTxIdx    := if useWa then st.mcuTxIdx else nextIdx
    mcuWaTxIdx  := if useWa then nextIdx else st.mcuWaTxIdx
    mcuRxIdx    := rxIdx0
    mcuWaRxIdx  := rxIdx1
  }
  return gotAck && uniStatus == 0

/-! ## 6. Connac3 Unified MCU AP Commands (`BAND_CONFIG`, `DEV_INFO`, `CHANNEL_SWITCH`, `BSS_INFO`, `STA_REC`, `KEY`) -/

/-- `MCU_UNI_CMD_WSYS_CONFIG` (`0x0B`, `UNI_WSYS_CONFIG_FW_LOG_CTRL = 0`): first post-FW UNI command
    sent by upstream `mt7996_mcu_init_firmware` (`mt7996_mcu_fw_log_2_host`). -/
def mcuFwLog2Host (isQemuVirt : Bool) (isWa : Bool) (ctrl : UInt8 := 0) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 12
  pay := pushZeros pay 4
  pay := pushU16Le pay 0 -- UNI_WSYS_CONFIG_FW_LOG_CTRL
  pay := pushU16Le pay 8
  pay := (((pay.push ctrl).push 0).push 0).push 0
  sendMcuUniCmd isQemuVirt mcuUniWsysConfig pay (if isWa then mcuS2dH2c else mcuS2dH2n)

/-- `MCU_UNI_CMD_BAND_CONFIG` (`0x08`, `UNI_BAND_CONFIG_RADIO_ENABLE = 0`): enables/disables radio PA/RF. -/
def mcuSetRadioEn (isQemuVirt : Bool) (bandIdx : UInt8 := 0) (enable : Bool := true) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 12
  pay := (((pay.push bandIdx).push 0).push 0).push 0
  pay := pushU16Le pay uniBandRadioEnable
  pay := pushU16Le pay 8
  pay := (((pay.push (if enable then 1 else 0)).push 0).push 0).push 0
  sendMcuUniCmd isQemuVirt mcuUniBandConfig pay mcuS2dH2n

/-- `MCU_UNI_CMD_BAND_CONFIG` (`0x08`, `UNI_BAND_CONFIG_MAC_ENABLE_CTRL = 0x0C`): enables MAC TX/RX (`2`). -/
def mcuSetMacEn (isQemuVirt : Bool) (bandIdx : UInt8 := 0) (enable : Bool := true) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 12
  pay := (((pay.push bandIdx).push 0).push 0).push 0
  pay := pushU16Le pay uniBandMacEnableCtrl
  pay := pushU16Le pay 8
  pay := (((pay.push (if enable then 2 else 0)).push 0).push 0).push 0
  sendMcuUniCmd isQemuVirt mcuUniBandConfig pay mcuS2dH2n

/-- `MCU_UNI_CMD_FIXED_RATE_TABLE` (`0x40`, `mt7996_mcu_set_fixed_rate_table`): installs a
    hardware fixed-rate entry (e.g. `tableIdx=31` = 1 Mbps CCK for 2.4 GHz beacons). -/
def mcuSetFixedRateTable (isQemuVirt : Bool) (bandIdx : UInt8 := 0)
    (tableIdx : UInt8 := mt7996BasicRatesTbl) (rateIdx : UInt16 := 0) (beacon : Bool := true) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 20
  pay := pushZeros pay 4
  pay := pushU16Le pay 0  -- UNI_FIXED_RATE_TABLE_SET
  pay := pushU16Le pay 16
  pay := (pay.push tableIdx).push 0 -- table_idx, antenna_idx
  pay := pushU16Le pay rateIdx
  pay := pay.push (if beacon then 0 else 1) -- spe_idx_sel (0=TXD, 1=BMC_WTBL)
  pay := pay.push (if beacon then 24 + bandIdx else 0) -- spe_idx
  pay := ((pay.push 1).push 1).push 0 -- gi=1, he_ltf=1, ldpc=0
  pay := ((pay.push 0).push 0).push 0 -- txbf=0, dynamic_bw=0, rsv2=0
  sendMcuUniCmd isQemuVirt mcuUniFixedRateTable pay mcuS2dH2n

/-- `MCU_UNI_CMD_RRO` (`0x57`, `mt7996_mcu_set_rro`): configures RRO platform/bypass/txfree path. -/
def mcuSetRro (isQemuVirt : Bool) (tag : UInt16) (val : UInt8) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 16
  pay := pushZeros pay 4
  pay := pushU16Le pay tag
  pay := pushU16Le pay 12
  pay := (((pay.push val).push 0).push 0).push 0
  pay := pushZeros pay 4
  sendMcuUniCmd isQemuVirt mcuUniRro pay mcuS2dH2n

/-- `MCU_UNI_CMD_EFUSE_CTRL` (`0x2D`, `UNI_EFUSE_BUFFER_MODE = 2`): tells WM to initialize RF PA
    and calibration tables directly from on-chip eFuse (`EE_MODE_EFUSE = 0`). -/
def mcuSetEepromEfuse (isQemuVirt : Bool) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 12
  pay := pushZeros pay 4
  pay := pushU16Le pay uniEfuseBufferMode
  pay := pushU16Le pay 8
  pay := (pay.push 0).push 0 -- buffer_mode = EE_MODE_EFUSE(0), format = 0
  pay := pushU16Le pay 0     -- buf_len = 0
  sendMcuUniCmd isQemuVirt mcuUniEfuseCtrl pay mcuS2dH2n

/-- `MCU_UNI_CMD_BAND_CONFIG` (`0x08`, `UNI_BAND_CONFIG_RTS_THRESHOLD = 0x08`, `mt7996_main.c:17`):
    configures RTS/CTS protection (`len_thresh = 2347 = 0x92B, pkt_thresh = 2` matches upstream `mt7996_run`). -/
def mcuSetRtsThresh (isQemuVirt : Bool) (bandIdx : UInt8 := 0)
    (val : UInt32 := 2347) (pktThresh : UInt32 := 2) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 16
  pay := (((pay.push bandIdx).push 0).push 0).push 0
  pay := pushU16Le pay uniBandRtsThreshold
  pay := pushU16Le pay 12
  pay := pushU32Le pay val
  pay := pushU32Le pay pktThresh
  sendMcuUniCmd isQemuVirt mcuUniBandConfig pay mcuS2dH2n

/-- `MCU_UNI_CMD_TXPOWER` (`0x2B`, `UNI_TXPOWER_SKU_POWER_LIMIT_CTRL = 0`, `mt7996_run:37`):
    enables/disables SKU power limit control on `bandIdx`. -/
def mcuSetTxPowerCtrl (isQemuVirt : Bool) (bandIdx : UInt8 := 0) (skuEnable : Bool := true) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 12
  pay := pushZeros pay 4
  pay := pushU16Le pay uniTxpowerSkuCtrl
  pay := pushU16Le pay 8
  pay := (((pay.push 0).push (if skuEnable then 1 else 0)).push bandIdx).push 0
  sendMcuUniCmd isQemuVirt mcuUniTxpower pay mcuS2dH2n

/-- `MCU_UNI_CMD_THERMAL` (`0x35`, `mt7996_mcu_set_thermal_throttling`, `mt7996_run:29`):
    programs duty-cycle levels 0..3 (`100, 50, 25, 12`) so WM does not throttle TX to 0%. -/
def mcuSetThermalThrottling (isQemuVirt : Bool) (bandIdx : UInt8 := 0) : BaseIO Bool := do
  let duties : Array UInt8 := #[100, 50, 25, 12]
  let mut ok := true
  for lvl in [:4] do
    let mut pay := ByteArray.emptyWithCapacity 12
    pay := pushZeros pay 4
    pay := pushU16Le pay uniThermalDutyConfig
    pay := pushU16Le pay 8
    pay := (((pay.push 0).push bandIdx).push lvl.toUInt8).push duties[lvl]!
    let r ← sendMcuUniCmd isQemuVirt mcuUniThermal pay mcuS2dH2n
    ok := ok && r
  return ok

/-- `MCU_UNI_CMD_THERMAL` (`0x35`, `mt7996_mcu_set_thermal_protect`, `mt7996_run:33`):
    resets and enables thermal protection (`restore=110C, trigger=120C, sustain=10s`). -/
def mcuSetThermalProtect (isQemuVirt : Bool) (bandIdx : UInt8 := 0) : BaseIO Bool := do
  let mut pDis := ByteArray.emptyWithCapacity 12
  pDis := pushZeros pDis 4
  pDis := pushU16Le pDis uniThermalDisable
  pDis := pushU16Le pDis 8
  pDis := (((pDis.push 0).push bandIdx).push 1).push 1
  let ok1 ← sendMcuUniCmd isQemuVirt mcuUniThermal pDis mcuS2dH2n
  let mut pEn := ByteArray.emptyWithCapacity 24
  pEn := pushZeros pEn 4
  pEn := pushU16Le pEn uniThermalEnable
  pEn := pushU16Le pEn 20
  pEn := (((pEn.push 0).push bandIdx).push 1).push 1
  pEn := pushU32Le pEn 120 -- trigger_temp
  pEn := pushU32Le pEn 110 -- restore_temp
  pEn := pushU16Le pEn 10  -- sustain_time
  pEn := (pEn.push 0).push 0
  let ok2 ← sendMcuUniCmd isQemuVirt mcuUniThermal pEn mcuS2dH2n
  return ok1 && ok2

/-- `MCU_UNI_CMD_VOW` (`0x37`, `UNI_VOW_DRR_CTRL = 0`, `mt7996_mcu_add_group:2685`):
    binds `wlanIdx` (e.g. BMC `1087`) to BSS group `bssIdx % 16`. -/
def mcuAddGroup (isQemuVirt : Bool) (wlanIdx : UInt16) (bssIdx : UInt8 := 0) (bandIdx : UInt8 := 0) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 28
  pay := pushZeros pay 4
  pay := pushU16Le pay uniVowDrrCtrl
  pay := pushU16Le pay 24
  pay := pushU16Le pay wlanIdx
  pay := (pay.push bandIdx).push 0
  pay := pushU32Le pay 1 -- MT_STA_BSS_GROUP
  pay := pushU32Le pay (bssIdx.toUInt32 % 16)
  pay := pushZeros pay 8
  sendMcuUniCmd isQemuVirt mcuUniVow pay mcuS2dH2n

/-- `MCU_UNI_CMD_VOW` (`0x37`, `mt7996_mcu_init_rx_airtime`, `mt7996_mcu_init_firmware:4030`):
    enables RX airtime accounting on `bandIdx`. -/
def mcuInitRxAirtime (isQemuVirt : Bool) (bandIdx : UInt8 := 0) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 20
  pay := pushZeros pay 4
  pay := pushU16Le pay uniVowRxAirtimeClrEn
  pay := pushU16Le pay 8
  pay := (((pay.push 1).push bandIdx).push 0).push 0
  pay := pushU16Le pay uniVowRxAirtimeEn
  pay := pushU16Le pay 8
  pay := (((pay.push 1).push bandIdx).push 0).push 0
  sendMcuUniCmd isQemuVirt mcuUniVow pay mcuS2dH2n

/-- `MCU_UNI_CMD_VOW` (`0x37`, `UNI_VOW_DRR_CTRL = 0`):
    enables MT7996 hardware Airtime Fairness (DRR weighted airtime scheduling) on `bandIdx`/`bssIdx`
    so a single slow sticky client cannot starve fast clients on the same band. -/
def mcuEnableAirtimeFairness (isQemuVirt : Bool) (bandIdx : UInt8 := 0)
    (bssIdx : UInt8 := 0) (airtimeWeight : UInt32 := 16) : BaseIO Bool := do
  -- Sub-TLV 1: UNI_VOW_DRR_CTRL (0x0000) — set equal DRR airtime quantum for BSS group
  let mut pay := ByteArray.emptyWithCapacity 40
  pay := pushZeros pay 4
  pay := pushU16Le pay uniVowDrrCtrl
  pay := pushU16Le pay 24
  pay := pushU16Le pay 0 -- wlan_idx=0 (band-level DRR group rule)
  pay := (pay.push bandIdx).push 1 -- ctrl=1 (enable DRR airtime fairness)
  pay := pushU32Le pay 2 -- MT_DRR_AIRTIME_WEIGHT
  pay := pushU32Le pay (bssIdx.toUInt32 % 16)
  pay := pushU32Le pay (if airtimeWeight == 0 then 16 else airtimeWeight)
  pay := pushZeros pay 4
  -- Sub-TLV 2: UNI_VOW_RX_AIRTIME_EN (0x000B) — ensure RX airtime accounting stays active
  pay := pushU16Le pay uniVowRxAirtimeEn
  pay := pushU16Le pay 8
  pay := (((pay.push 1).push bandIdx).push 0).push 0
  sendMcuUniCmd isQemuVirt mcuUniVow pay mcuS2dH2n

/-- `MCU_UNI_CMD_TXPOWER` (`0x2B`, `UNI_TXPOWER_POWER_LIMIT_TABLE_CTRL = 4`, `mt7996_mcu_set_txpower_sku`):
    sets `pwrHalfDbm` (0.5 dBm units) across all 417 SKU rates + 77B padding (`MT7996_SKU_PATH_NUM = 494`). -/
def mcuSetTxpowerSku (isQemuVirt : Bool) (bandIdx : UInt8 := 0) (pwrHalfDbm : UInt8 := 40) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 508
  pay := pushZeros pay 4
  pay := pushU16Le pay uniTxpowerLimitTable
  pay := pushU16Le pay 501 -- sizeof(req) + 494 - 4 = 11 + 494 - 4 = 501
  pay := ((pay.push 4).push 0).push bandIdx -- power_ctrl_id=4, power_limit_type=0 (RATE), band_idx
  for _ in [:417] do pay := pay.push pwrHalfDbm
  pay := pushZeros pay 77 -- 494 - 417 padding
  sendMcuUniCmd isQemuVirt mcuUniTxpower pay mcuS2dH2n

/-- Conservative regulatory SKU power in 0.5 dBm units (`regCode`: `0=US, 1=EU, 2=RU`).
    On US Band 2 (6 GHz), flat `26` (13 dBm/chain ≈ 17.8 dBm EIRP on 3T3R) stays strictly ≤ FCC LPI
    5 dBm/MHz PSD even at 20 MHz (18 dBm EIRP max). -/
def regPowerHalfDbm (regCode : UInt8) (bandIdx : UInt8) : UInt8 :=
  if regCode == 0 then
    if bandIdx == 2 then 26 else 52 -- US: 26 dBm (2.4G/5G), 13 dBm/chain (6G LPI 20MHz-safe)
  else
    if bandIdx == 0 then 40 else 46 -- EU/RU: 20 dBm (2.4G), 23 dBm (5G/6G)

/-- Applies regulatory TX power SKU table and SKU limit control (`skuEnable := false` keeps eFuse
    default power until toggled for live A/B testing). `regCode`: `0=US, 1=EU, 2=RU`. -/
def mcuApplyRegPower (isQemuVirt : Bool) (bandIdx : UInt8) (regCode : UInt8)
    (skuEnable : Bool := false) : BaseIO Bool := do
  let pwr := regPowerHalfDbm regCode bandIdx
  let ok1 ← mcuSetTxpowerSku isQemuVirt bandIdx pwr
  let ok2 ← mcuSetTxPowerCtrl isQemuVirt bandIdx skuEnable
  return ok1 && ok2

/-- Configures Band 0 (`0x820E_xxxx`) or Band 1 (`0x820F_xxxx`) LMAC `MT_ARB_SCR`, RMAC EIFS,
    and `MT_WF_RFCR` / `MT_WF_RFCR1` matching `mt7996_mac_init_band` + `mt7996_phy_set_rxfilter`. -/
private def initBandLmacHw (bandIdx : UInt8 := 0) : BaseIO Unit := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return
  let bar0 := wifiSt.bar0Pa
  -- MT_WF_RFCR: DROP_STBC_MULTI(1) | DROP_OTHER_BEACON(11) | DROP_FCS_ERR(13..15) | DROP_OTHER_BSS(17) | DROP_OTHER_UC(18) | DROP_OTHER_TIM(19)
  let rfcr : UInt32 := ((1 : UInt32) <<< 1) ||| ((1 : UInt32) <<< 11) |||
    ((1 : UInt32) <<< 13) ||| ((1 : UInt32) <<< 14) ||| ((1 : UInt32) <<< 15) |||
    ((1 : UInt32) <<< 17) ||| ((1 : UInt32) <<< 18) ||| ((1 : UInt32) <<< 19)
  if bandIdx == 2 then
    let safeL2Rmw (phys mask setBits : UInt32) : BaseIO Unit := do
      if let some v ← Mt7996.readL2Bar0? bar0 phys then
        if v != 0xFFFFFFFF && (v &&& 0xFFFF0000) != 0xDEAD0000 then
          Mt7996.writeL2Bar0 bar0 phys ((v &&& (~~~mask)) ||| setBits)
    safeL2Rmw 0x830E53E0 0 ((1 : UInt32) <<< 21)                                -- MT_WF_RMAC_RSVD0(2)
    safeL2Rmw 0x830E3000 (((1 : UInt32) <<< 8) ||| ((1 : UInt32) <<< 9)) 0       -- MT_ARB_SCR(2) TX/RX en
    Mt7996.writeL2Bar0 bar0 0x830E5000 rfcr                                      -- MT_WF_RFCR(2)
    safeL2Rmw 0x830E5004 ((1 : UInt32) <<< 22) 0x000001F0                        -- MT_WF_RFCR1(2)
  else if bandIdx == 1 then
    let safeL2Rmw (phys mask setBits : UInt32) : BaseIO Unit := do
      if let some v ← Mt7996.readL2Bar0? bar0 phys then
        if v != 0xFFFFFFFF && (v &&& 0xFFFF0000) != 0xDEAD0000 then
          Mt7996.writeL2Bar0 bar0 phys ((v &&& (~~~mask)) ||| setBits)
    safeL2Rmw 0x820F53E0 0 ((1 : UInt32) <<< 21)                                -- MT_WF_RMAC_RSVD0(1)
    safeL2Rmw 0x820F3000 (((1 : UInt32) <<< 8) ||| ((1 : UInt32) <<< 9)) 0       -- MT_ARB_SCR(1) TX/RX en
    Mt7996.writeL2Bar0 bar0 0x820F5000 rfcr                                      -- MT_WF_RFCR(1)
    safeL2Rmw 0x820F5004 ((1 : UInt32) <<< 22) 0x000001F0                        -- MT_WF_RFCR1(1)
  else
    let safeRmw (off mask setBits : UInt32) : BaseIO Unit := do
      if let some v ← Hal.probeRd32? (bar0 + off.toUInt64) then
        if v != 0xFFFFFFFF && (v &&& 0xFFFF0000) != 0xDEAD0000 then
          Hal.wr32 (bar0 + off.toUInt64) ((v &&& (~~~mask)) ||| setBits)
    safeRmw 0x000217E0 0 ((1 : UInt32) <<< 21)
    safeRmw 0x00020C00 (((1 : UInt32) <<< 8) ||| ((1 : UInt32) <<< 9)) 0
    Hal.wr32 (bar0 + 0x00021400) rfcr
    safeRmw 0x00021404 ((1 : UInt32) <<< 22) 0x000001F0
  Hal.dmb

/-- Dynamically updates `MT_WF_RFCR` for the active band (live promiscuous vs filtered RX4 probe). -/
def setBandRfcrHw (isQemuVirt : Bool) (rfcr : UInt32) : BaseIO Bool := do
  if isQemuVirt then return true
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return false
  let st ← mcuStatsRef.get
  if st.activeBand == 2 then
    Mt7996.writeL2Bar0 wifiSt.bar0Pa 0x830E5000 rfcr
  else if st.activeBand == 1 then
    Mt7996.writeL2Bar0 wifiSt.bar0Pa 0x820F5000 rfcr
  else
    Hal.wr32 (wifiSt.bar0Pa + 0x00021400) rfcr
  Hal.dmb
  return true

/-- Sends a legacy 64-byte `mt76_connac2_mcu_txd` WA command (`mt7996_mcu_wa_cmd`, `MCU_CMD_WA_PARAM = 0xC4`,
    `ext_cid = 1 (SET)`, `s2d = H2C (2)`) onto `TXQ_MCU_WA` (ring 20, fire-and-forget matching Linux). -/
private def sendWaParamSetHw (a1 a2 a3 : UInt32) : BaseIO Unit := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return
  let st ← mcuStatsRef.get
  let seqRaw := (st.mcuSeq + 1) &&& 0x0F
  let seq := if seqRaw == 0 then 1 else seqRaw
  let totalLen : UInt32 := 76 -- 64B mcu_txd + 12B args[3]
  let bodyLen  : UInt16 := 44 -- 76 - 32
  let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| ((2 : UInt32) <<< 23) ||| ((0x20 : UInt32) <<< 25)
  let txd1 : UInt32 := (1 : UInt32) <<< 14
  let mut pkt := ByteArray.emptyWithCapacity 76
  pkt := pushU32Le pkt txd0
  pkt := pushU32Le pkt txd1
  pkt := pushZeros pkt 24
  pkt := pushU16Le pkt bodyLen
  pkt := pushU16Le pkt 0x8000 -- MCU_PQ_ID(1, 0x20)
  pkt := (((pkt.push 0xC4).push mcuPktId).push 1).push seq -- cid=0xC4, pkt_type=0xA0, set_query=SET(1), seq
  pkt := (((pkt.push 0).push 1).push mcuS2dH2c).push 1     -- rev=0, ext_cid=1(SET), s2d=H2C(2), ext_cid_ack=1
  pkt := pushZeros pkt 20 -- rsv[5]
  pkt := pushU32Le pkt a1
  pkt := pushU32Le pkt a2
  pkt := pushU32Le pkt a3
  let dma := Hal.mintBpiDmaArena ()
  let idx := st.mcuWaTxIdx % Mt7996.wifiRingEntries
  let bufPa := dma.wifiRing + mcuTxSlabOff + (idx % 32).toUInt64 * pktBufBytes
  for i in [:pkt.size] do Hal.wr8 (bufPa + i.toUInt64) (pkt.get! i)
  Hal.dcacheCivac bufPa pkt.size.toUInt64
  let descPa := dma.wifiRing + 0x4000 + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) ((pkt.size.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30))
  Hal.wr32 (descPa + 0x08) 0
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dcacheCivac descPa 16
  Hal.dmb
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + Mt7996.txqMcuWa.toUInt64 * 0x10 + 0x08) nextIdx
  Hal.dmb
  Hal.delayMs 2
  mcuStatsRef.set { st with mcuSeq := seq, mcuWaTxIdx := nextIdx }

/-- Reads on-chip MT7996 eFuse (`MT7996_EEPROM_SIZE = 7680 B` = 480 × 16B blocks via `UNI_EFUSE_ACCESS`)
    into physical DRAM at `dma.wifiRing + 0x1A0000` (zero Lean heap allocation), records `(freeBlk, efuseWord0)`,
    and pushes all 8 pages (`7 × 1024 + 512 B`) to WM via `UNI_EFUSE_BUFFER_MODE` (`EE_MODE_BUFFER = 1`),
    matching upstream `mt7996_eeprom_load` + `mt7996_mcu_set_eeprom` 1:1. -/
private def loadAndPushEfuseHw : BaseIO Unit := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return
  let dma := Hal.mintBpiDmaArena ()
  let eepBasePa := dma.wifiRing + 0x320000
  Hal.memzero eepBasePa 8192
  let runQuery (pay : ByteArray) : BaseIO (Option UInt64) := do
    let st ← mcuStatsRef.get
    let seqRaw := (st.mcuSeq + 1) &&& 0x0F
    let seq := if seqRaw == 0 then 1 else seqRaw
    let pkt := encodeUniMcuCmd mcuUniEfuseCtrl seq pay mcuS2dH2n uniCmdOptAckQuery
    let idx := st.mcuWaTxIdx % Mt7996.wifiRingEntries
    let bufPa := dma.wifiRing + mcuTxSlabOff + (idx % 32).toUInt64 * pktBufBytes
    for i in [:pkt.size] do Hal.wr8 (bufPa + i.toUInt64) (pkt.get! i)
    Hal.dcacheCivac bufPa pkt.size.toUInt64
    let descPa := dma.wifiRing + 0x4000 + idx.toUInt64 * Mt7996.wifiDescBytes
    Hal.wr32 (descPa + 0x00) bufPa.toUInt32
    Hal.wr32 (descPa + 0x04) ((pkt.size.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30))
    Hal.wr32 (descPa + 0x08) 0
    Hal.wr32 (descPa + 0x0C) 0
    Hal.dcacheCivac descPa 16
    Hal.dmb
    let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
    Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + Mt7996.txqMcuWa.toUInt64 * 0x10 + 0x08) nextIdx
    Hal.dmb
    let mut rxIdx1 := st.mcuWaRxIdx % Mt7996.wifiRingEntries
    let mut hitBuf : Option UInt64 := none
    for _ in [:100] do
      let mut gotAny := false
      for _ in [:128] do
        let rDesc1 := dma.wifiRing + 0x9000 + rxIdx1.toUInt64 * Mt7996.wifiDescBytes
        Hal.dcacheCivac rDesc1 16
        Hal.dmb
        let ctrl1 ← Hal.rd32 (rDesc1 + 0x04)
        if (ctrl1 &&& ((1 : UInt32) <<< 31)) != 0 then
          gotAny := true
          let rBuf1 := dma.wifiRing + mcuWaRxSlabOff + rxIdx1.toUInt64 * pktBufBytes
          Hal.dcacheCivac rBuf1 128
          Hal.dmb
          let rSeq ← Hal.rd8 (rBuf1 + 37)
          Hal.wr32 (rDesc1 + 0x00) rBuf1.toUInt32
          Hal.wr32 (rDesc1 + 0x04) (pktBufBytes.toUInt32 <<< 16)
          Hal.wr32 (rDesc1 + 0x08) 0
          Hal.wr32 (rDesc1 + 0x0C) 0
          Hal.dcacheCivac rDesc1 16
          Hal.dmb
          Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + Mt7996.rxqMcuWa.toUInt64 * 0x10 + 0x08) rxIdx1
          Hal.dmb
          rxIdx1 := (rxIdx1 + 1) % Mt7996.wifiRingEntries
          if rSeq == seq then
            hitBuf := some rBuf1
            break
      if hitBuf.isSome then break
      if !gotAny then
        Hal.delayMs 1
    mcuStatsRef.set { st with mcuSeq := seq, mcuWaTxIdx := nextIdx, mcuWaRxIdx := rxIdx1 }
    return hitBuf

  -- 1. UNI_EFUSE_FREE_BLOCK (tag=3, len=8, num=0, version=2)
  let mut qFree := ByteArray.emptyWithCapacity 12
  qFree := pushZeros qFree 4
  qFree := pushU16Le qFree uniEfuseFreeBlock
  qFree := pushU16Le qFree 8
  qFree := (((qFree.push 0).push 2).push 0).push 0
  let freeBlk : UInt32 ← match ← runQuery qFree with
    | some rBuf => pure (← Hal.rd8 (rBuf + 52)).toUInt32
    | none => pure 0xFF

  -- 2. Seed `eepBasePa` (7,680 B) from staged official `mt7996_eeprom_233_2i5i6i.bin` (FW slot 4)
  --    when available, then overlay ONLY the 36 upstream `mt7996_mcu_get_cal_free_data` factory
  --    calibration bytes (ADIE0 `cal_7976` 19B + ADIE2 `cal_7977` 17B) from on-chip eFuse.
  --    Falls back to reading all 480 × 16 B blocks from eFuse when slot 4 is not staged.
  let mut word0 : UInt32 := 0
  let mut wifiConf : UInt32 := 0
  let mut paConf : UInt32 := 0
  let mut validBlks : UInt32 := 0
  let mut efValid := false
  let queryEfuseBlk (addr : UInt32) : BaseIO (Option UInt64) := do
    let mut qAcc := ByteArray.emptyWithCapacity 32
    qAcc := pushZeros qAcc 4
    qAcc := pushU16Le qAcc uniEfuseAccess
    qAcc := pushU16Le qAcc 28
    qAcc := pushU32Le qAcc addr -- `info.addr` at +8 (NOT +12!)
    qAcc := pushU32Le qAcc 0    -- `info.valid` at +12
    qAcc := pushZeros qAcc 16   -- `union eeprom_data`
    runQuery qAcc
  let rdU32LePhys (pa : UInt64) : BaseIO UInt32 := do
    let b0 ← Hal.rd8 pa
    let b1 ← Hal.rd8 (pa + 1)
    let b2 ← Hal.rd8 (pa + 2)
    let b3 ← Hal.rd8 (pa + 3)
    return b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

  let hasBin := wifiSt.eepromSlot.ready && wifiSt.eepromSlot.len == 7680
  if hasBin then
    let binBase := Mt7996.fwSlotBasePa Mt7996.fwBlobEeprom
    for i in [:7680] do
      Hal.wr8 (eepBasePa + i.toUInt64) (← Hal.rd8 (binBase + i.toUInt64))
    efValid := true
    word0    ← rdU32LePhys eepBasePa
    wifiConf ← rdU32LePhys (eepBasePa + 0x190)
    paConf   ← rdU32LePhys (eepBasePa + 0x194)

  if hasBin && freeBlk >= 59 then
    -- eFuse incomplete (`freeBlk >= 59`): overlay ONLY the 36 upstream `mt7996_mcu_get_cal_free_data` bytes.
    let overlayCalBlk (blkAddr mask : UInt32) : BaseIO Bool := do
      if let some rBuf ← queryEfuseBlk blkAddr then
        let v0 ← Hal.rd8 (rBuf + 60)
        if v0 != 0 then
          for k in [:16] do
            if (mask &&& ((1 : UInt32) <<< k.toUInt32)) != 0 then
              let b ← Hal.rd8 (rBuf + 92 + k.toUInt64)
              if b != 0 then
                Hal.wr8 (eepBasePa + blkAddr.toUInt64 + k.toUInt64) b
          return true
      return false
    -- cal_7976: 0x44c..0x44f, 0x450/1/3/5/7/9, 0x470..0x471, 0xb90/1/4/5, 0xba6/8/a
    if ← overlayCalBlk 0x0440 0xF000 then validBlks := validBlks + 1
    if ← overlayCalBlk 0x0450 0x02AB then validBlks := validBlks + 1
    if ← overlayCalBlk 0x0470 0x0003 then validBlks := validBlks + 1
    if ← overlayCalBlk 0x0B90 0x0033 then validBlks := validBlks + 1
    if ← overlayCalBlk 0x0BA0 0x0540 then validBlks := validBlks + 1
    -- cal_7977: 0x124c..0x124f, 0x1250/1/3/5/7/9, 0x1269..0x126a, 0x127a..0x127e
    if ← overlayCalBlk 0x1240 0xF000 then validBlks := validBlks + 1
    if ← overlayCalBlk 0x1250 0x02AB then validBlks := validBlks + 1
    if ← overlayCalBlk 0x1260 0x0600 then validBlks := validBlks + 1
    if ← overlayCalBlk 0x1270 0x7C00 then validBlks := validBlks + 1
  else
    -- Factory-calibrated eFuse (`freeBlk < 59`, e.g. BE14 `freeBlk=35`) or no bin staged:
    -- overlay all valid on-chip eFuse blocks onto `eepBasePa` (preserving bin defaults for unburned blocks).
    for blk in [:480] do
      if blk % 64 == 63 then MtkWdt.petWdt false
      let addr : UInt32 := (blk * 16).toUInt32
      if let some rBuf ← queryEfuseBlk addr then
        let v0 ← Hal.rd8 (rBuf + 60)
        if v0 != 0 then
          validBlks := validBlks + 1
          for k in [:16] do
            let b ← Hal.rd8 (rBuf + 92 + k.toUInt64)
            Hal.wr8 (eepBasePa + addr.toUInt64 + k.toUInt64) b
          if blk == 0 then
            efValid := true
            word0 ← rdU32LePhys (rBuf + 92)
          if addr == 0x190 then
            wifiConf ← rdU32LePhys (rBuf + 92)
            paConf   ← rdU32LePhys (rBuf + 96)
      if blk == 0 && !efValid then break

  Mt7996.recordEfuseInfo freeBlk word0 wifiConf validBlks paConf

  -- 3. Push all 8 pages (`7 × 1024 + 512 = 7680 B`) via `UNI_EFUSE_BUFFER_MODE` (`EE_MODE_BUFFER = 1`),
  --    breaking immediately if a page fails so WDT is never tripped.
  if efValid then
    for page in [:8] do
      let eepOff := page * 1024
      let pageLen := if page == 7 then 512 else 1024
      let msgLen := 12 + pageLen
      let fmt : UInt8 := ((7 : UInt8) <<< 5) ||| (page.toUInt8 <<< 2) ||| 1 -- MAX=7, PAGE=page, EE_FORMAT_WHOLE(1)
      let mut pay := ByteArray.emptyWithCapacity msgLen
      pay := pushZeros pay 4
      pay := pushU16Le pay uniEfuseBufferMode
      pay := pushU16Le pay (msgLen - 4).toUInt16
      pay := (pay.push 1).push fmt -- buffer_mode = EE_MODE_BUFFER(1), format
      pay := pushU16Le pay pageLen.toUInt16
      for k in [:pageLen] do
        pay := pay.push (← Hal.rd8 (eepBasePa + (eepOff + k).toUInt64))
      let pageOk ← sendMcuUniCmd false mcuUniEfuseCtrl pay mcuS2dH2n
      if !pageOk then break

/-- `MCU_UNI_CMD_CHIP_CONFIG` (`0x0E`, `UNI_CHIP_CONFIG_DUP_WTBL = 4`, `mt7996_mcu_set_dup_wtbl:5946`). -/
def mcuSetDupWtbl (isQemuVirt : Bool) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 16
  pay := pushZeros pay 4
  pay := pushU16Le pay 4   -- UNI_CHIP_CONFIG_DUP_WTBL
  pay := pushU16Le pay 12
  pay := pushU16Le pay 944 -- MT7996_WTBL_STA(1023) - 80 + 1
  pay := pushU16Le pay 80  -- DUP_WTBL_NUM
  pay := pushZeros pay 4
  sendMcuUniCmd isQemuVirt mcuUniChipConfig pay mcuS2dH2n

/-- `MCU_UNI_CMD_BF` (`0x33`, `mt7996_txbf_init` / `mt7996_mcu_set_txbf`, `mt7996/mcu.c:5499`):
    enables 3T3R explicit Tx Beamforming (`BF_MOD_EN_CTRL`, `BF_SOUNDING_ON`, `BF_HW_EN_UPDATE`)
    so Wi-Fi 7 `802.11be` clients can perform explicit sounding for MCS 12/13 (4096-QAM). -/
def mcuInitTxbf (isQemuVirt : Bool) : BaseIO Bool := do
  -- 1. BF_MOD_EN_CTRL (tag=20, len=16: bf_num=3, bf_bitmap=0x07, bf_sel[8]=0, rsv[2]=0)
  let mut p1 := ByteArray.emptyWithCapacity 20
  p1 := pushZeros p1 4
  p1 := pushU16Le p1 20
  p1 := pushU16Le p1 16
  p1 := (p1.push 3).push 0x07
  p1 := pushZeros p1 10
  let ok1 ← sendMcuUniCmd isQemuVirt mcuUniBf p1 mcuS2dH2n
  -- 2. BF_SOUNDING_ON (tag=1, len=20: snd_mode=4 BF_PROCESSING, sta_num=0, rsv[2]=0, wlan_id[4]=0, snd_period=0)
  let mut p2 := ByteArray.emptyWithCapacity 24
  p2 := pushZeros p2 4
  p2 := pushU16Le p2 1
  p2 := pushU16Le p2 20
  p2 := (p2.push 4).push 0
  p2 := pushZeros p2 14
  let ok2 ← sendMcuUniCmd isQemuVirt mcuUniBf p2 mcuS2dH2n
  -- 3. BF_HW_EN_UPDATE (tag=17, len=8: ebf=1, ibf=0, rsv[2]=0)
  let mut p3 := ByteArray.emptyWithCapacity 12
  p3 := pushZeros p3 4
  p3 := pushU16Le p3 17
  p3 := pushU16Le p3 8
  p3 := (((p3.push 1).push 0).push 0).push 0
  let ok3 ← sendMcuUniCmd isQemuVirt mcuUniBf p3 mcuS2dH2n
  return ok1 && ok2 && ok3

/-- `MCU_UNI_CMD_RX_HDR_TRANS` (`0x12`, `mt7996_mcu_set_hdr_trans`): enables HW 802.11->802.3 RX
    header translation (plus `UNI_HDR_TRANS_BLACKLIST` for `0x888E` EAPOL so 4-way handshake stays raw 802.11). -/
def mcuSetRxHdrTrans (isQemuVirt : Bool) (enable : Bool := true) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity (if enable then 28 else 20)
  pay := pushZeros pay 4
  pay := pushU16Le pay 0 -- UNI_HDR_TRANS_EN
  pay := pushU16Le pay 8
  pay := (((pay.push (if enable then 1 else 0)).push 0).push 0).push 0
  pay := pushU16Le pay 1 -- UNI_HDR_TRANS_VLAN
  pay := pushU16Le pay 8
  pay := pushZeros pay 4
  if enable then
    pay := pushU16Le pay 2      -- UNI_HDR_TRANS_BLACKLIST (`mt7996/mcu.c:4092`)
    pay := pushU16Le pay 8      -- sizeof(struct hdr_trans_blacklist) = 8
    pay := (pay.push 0).push 1  -- idx=0, enable=1
    pay := pushU16Le pay 0x888E -- type = ETH_P_PAE (0x888E LE)
  sendMcuUniCmd isQemuVirt mcuUniRxHdrTrans pay mcuS2dH2n

/-- `MCU_UNI_CMD_EDCA_UPDATE` (`0x04`, `mt7996_mcu_set_tx`): programs high-throughput WMM EDCA
    parameters for all 4 ACs (`0=VO, 1=VI, 2=BE (2ms TXOP bursting), 3=BK`). -/
def mcuSetEdca (isQemuVirt : Bool) (bssIdx : UInt8 := 0) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 52
  pay := (((pay.push bssIdx).push 0).push 0).push 0
  -- (cw_min_exp, cw_max_exp, txop, aifs) for ac=0..3 (VO, VI, BE, BK)
  let cwMins : Array UInt8  := #[2, 3, 3, 4]
  let cwMaxs : Array UInt8  := #[3, 4, 5, 10]
  let txops  : Array UInt16 := #[47, 128, 160, 0]
  let aifss  : Array UInt8  := #[2, 2, 2, 7]
  for ac in [:4] do
    pay := pushU16Le pay 0  -- MCU_EDCA_AC_PARAM
    pay := pushU16Le pay 12 -- sizeof(struct edca) = 12 (`mt7996/mcu.h:355`)
    pay := pay.push ac.toUInt8  -- queue
    pay := pay.push 0x0F        -- set = AIFS|CW_MIN|CW_MAX|TXOP
    pay := pay.push cwMins[ac]! -- cw_min
    pay := pay.push cwMaxs[ac]! -- cw_max
    pay := pushU16Le pay txops[ac]! -- txop
    pay := (pay.push aifss[ac]!).push 0 -- aifs, rsv
  sendMcuUniCmd isQemuVirt mcuUniEdcaUpdate pay mcuS2dH2n

/-- Samples Band 0 `(fcs_err, rx_ok, drx4)` after `250 ms` for 5-stage `rx_trace=a/b/c/d/e` isolation. -/
private def sampleRxCheckpoint (tag : String) : BaseIO String := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return tag ++ ":0:0:0"
  Hal.delayMs 250
  MtkWdt.petWdt false
  let bar0 := wifiSt.bar0Pa
  let fcs ← Hal.probeRd32 (bar0 + 0x00024FAC) -- MIB_RSCR1(0)
  let rxk ← Mt7996.readL2Bar0 bar0 0x820ED964 -- MIB_RSCR31(0)
  let d4  ← Hal.probeRd32 (bar0 + Mt7996.wfdma0RxBaseOff + Mt7996.rxqBand0.toUInt64 * 0x10 + 0x0C)
  return tag ++ ":" ++ Nat.repr fcs.toNat ++ ":" ++ Nat.repr rxk.toNat ++ ":" ++ Nat.repr d4.toNat

/-- Sends legacy WA EXT command `MCU_WA_EXT_CMD(MWDS_SUPPORT)` (`cid=0xED, ext_cid=0x80, s2d=H2C`, `mt7996_mcu_set_mwds`). -/
private def sendWaMwdsHw (enable : Bool := true) : BaseIO Unit := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return
  let st ← mcuStatsRef.get
  let seqRaw := (st.mcuSeq + 1) &&& 0x0F
  let seq := if seqRaw == 0 then 1 else seqRaw
  let totalLen : UInt32 := 68 -- 64B mcu_txd + 4B {enable, rsv[3]}
  let bodyLen  : UInt16 := 36 -- 68 - 32
  let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| ((2 : UInt32) <<< 23) ||| ((0x20 : UInt32) <<< 25)
  let txd1 : UInt32 := (1 : UInt32) <<< 14
  let mut pkt := ByteArray.emptyWithCapacity 68
  pkt := pushU32Le pkt txd0
  pkt := pushU32Le pkt txd1
  pkt := pushZeros pkt 24
  pkt := pushU16Le pkt bodyLen
  pkt := pushU16Le pkt 0x8000
  pkt := (((pkt.push 0xED).push mcuPktId).push 1).push seq -- cid=0xED (EXT_CID), set_query=1
  pkt := (((pkt.push 0).push 0x80).push mcuS2dH2c).push 1  -- ext_cid=0x80 (MWDS_SUPPORT), s2d=H2C(2)
  pkt := pushZeros pkt 20
  pkt := (((pkt.push (if enable then 1 else 0)).push 0).push 0).push 0
  let dma := Hal.mintBpiDmaArena ()
  let idx := st.mcuWaTxIdx % Mt7996.wifiRingEntries
  let bufPa := dma.wifiRing + mcuTxSlabOff + (idx % 32).toUInt64 * pktBufBytes
  for i in [:pkt.size] do Hal.wr8 (bufPa + i.toUInt64) (pkt.get! i)
  Hal.dcacheCivac bufPa pkt.size.toUInt64
  let descPa := dma.wifiRing + 0x4000 + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) ((pkt.size.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30))
  Hal.wr32 (descPa + 0x08) 0
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dcacheCivac descPa 16
  Hal.dmb
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + Mt7996.txqMcuWa.toUInt64 * 0x10 + 0x08) nextIdx
  Hal.dmb
  Hal.delayMs 2
  mcuStatsRef.set { st with mcuSeq := seq, mcuWaTxIdx := nextIdx }

/-- `MCU_UNI_CMD_DEV_INFO_UPDATE` (`0x01`, `MCU_WMWA_UNI_CMD`): runs post-FW eFuse/RRO/WA/rate/radio
    enable sequence and activates own MAC (`mt7996_mcu_add_dev_info`, 12B `DEV_INFO_ACTIVE` TLV). -/
def mcuDevInfoUpdate (isQemuVirt : Bool) (bandIdx : UInt8 := 0)
    (mac : @& ByteArray := defaultApMac) (active : Bool := true) : BaseIO Bool := do
  if active then
    Mt7996.setActiveBand bandIdx
    let stB ← mcuStatsRef.get
    if !isQemuVirt then
      let wifiStSw ← Mt7996.getState
      if wifiStSw.initialized && wifiStSw.bar0Pa != 0 then
        let newTxRing := txRingIdForBand bandIdx
        let newRxRing := rxRingIdForBand bandIdx
        let isB2 := bandIdx == 2
        let dtx? ← Hal.probeRd32? (wifiStSw.bar0Pa + Mt7996.wfdma0TxBaseOff + newTxRing.toUInt64 * 0x10 + 0x0C)
        let drx? ← Hal.probeRd32? (wifiStSw.bar0Pa + Mt7996.wfdma0RxBaseOff + newRxRing.toUInt64 * 0x10 + 0x0C)
        let curSlot ← getBssSlot bandIdx
        let stBase := { stB with activeBand := bandIdx, activeIs6g := isB2 }
        if !curSlot.active then
          let txInit := match dtx? with
            | some dtx => dtx % Mt7996.dataTxRingEntries
            | none => getDataTxIdx stB bandIdx
          let stTx := setTxCursor stBase bandIdx txInit txInit false 0 (getFirstPendingTxTick stB bandIdx)
          -- Only sync RXQ_BAND0 cursor if neither Band 0 nor Band 1 is already active
          let otherLowActive ← if isB2 then pure true else do
            let s0 ← getBssSlot 0
            let s1 ← getBssSlot 1
            pure (s0.active || s1.active)
          if isB2 || !otherLowActive then
            let rxInit := match drx? with
              | some drx => drx % Mt7996.wifiRingEntries
              | none => getDataRxIdx stB isB2
            mcuStatsRef.set (setRxCursor stTx isB2 rxInit false)
          else
            mcuStatsRef.set stTx
        else
          mcuStatsRef.set stBase
      else
        mcuStatsRef.set { stB with activeBand := bandIdx, activeIs6g := bandIdx == 2 }
    else
      mcuStatsRef.set { stB with activeBand := bandIdx, activeIs6g := bandIdx == 2 }
    let _ ← mcuFwLog2Host isQemuVirt false 0 -- WM FW_LOG_CTRL (first post-FW UNI cmd in Linux)
    if !isQemuVirt then
      initBandLmacHw bandIdx
      let trA ← sampleRxCheckpoint "a"
      if !stB.efusePushed then
        let _ ← mcuFwLog2Host false true  0 -- WA FW_LOG_CTRL
        sendWaMwdsHw true                   -- `mt7996_mcu_set_mwds(dev, 1)` (`mt7996_mcu_init_firmware:4025`)
        sendWaParamSetHw 0x0E 0 0           -- MCU_WA_PARAM_RED = 0 (`mt7996_mcu_init_firmware:4034`)
        loadAndPushEfuseHw                  -- 480-block BE14 on-chip eFuse -> 8-page EE_MODE_BUFFER
        let _ ← mcuSetRro false uniRroSetPlatformType 0 -- single-HIF HIF0 (`mt7996/init.c:647`)
        let _ ← mcuSetRro false uniRroSetBypassMode 3   -- bypass HW RRO -> RXQ_BAND0
        let _ ← mcuSetRro false uniRroSetTxfreePath 1
        -- Clear `MT_MDP_DCR2_RX_TRANS_SHORT` (BIT 2 at `0x820CC8E8`, `mt7996/init.c:631`)
        let wifiStMdp ← Mt7996.getState
        if wifiStMdp.initialized && wifiStMdp.bar0Pa != 0 then
          if let some dcr2 ← Mt7996.readL2Bar0? wifiStMdp.bar0Pa 0x820CC8E8 then
            if dcr2 != 0xFFFFFFFF && (dcr2 &&& 0xFFFF0000) != 0xDEAD0000 then
              Mt7996.writeL2Bar0 wifiStMdp.bar0Pa 0x820CC8E8 (dcr2 &&& (~~~((1 : UInt32) <<< 2)))
        let _ ← mcuSetDupWtbl false          -- `mt7996_mcu_set_dup_wtbl` (`mt7996_init_work:798`)
        let _ ← mcuInitTxbf false            -- `mt7996_txbf_init` (explicit 3T3R beamforming for EHT MCS 12/13)
        sendWaParamSetHw 0x2F 0x21 0        -- MCU_WA_PARAM_HW_PATH_HIF_VER = HIF_TXD_V2_1 (`mt7996_mac_init:660`)
        let _ ← mcuSetRxHdrTrans false false -- keep raw 802.11 frames on RXQ_BAND0 (`mt7996/mcu.c:2413`)
        let stE ← mcuStatsRef.get
        mcuStatsRef.set { stE with efusePushed := true }
      let _ ← mcuInitRxAirtime false bandIdx -- enable RX airtime on each activated band
      let _ ← mcuEnableAirtimeFairness false bandIdx bandIdx 16 -- HW DRR Airtime Fairness (anti-sticky-client)
      let trB ← sampleRxCheckpoint "b"
      let _ ← mcuSetFixedRateTable false 0 mt7996BasicRatesTbl 0x0000 false           -- tbl 31 (odd): 1 Mbps CCK (Band 0 BMC)
      let _ ← mcuSetFixedRateTable false 0 mt7996BeaconRatesTbl 0x0000 true           -- tbl 25 (odd): 1 Mbps CCK (Band 0 beacon)
      let _ ← mcuSetFixedRateTable false 1 (mt7996BeaconRatesTbl + 2) 0x004B true     -- tbl 27 (odd): 6 Mbps OFDM (Band 1 beacon, spe_idx=25)
      let _ ← mcuSetFixedRateTable false 2 (mt7996BeaconRatesTbl + 4) 0x004B true     -- tbl 29 (odd): 6 Mbps OFDM (Band 2 6G beacon, spe_idx=26)
      let _ ← mcuSetFixedRateTable false bandIdx (mt7996BasicRatesTbl + 4) 0x004B false -- tbl 35 (odd): 6 Mbps OFDM (5G/6G basic/mgmt)
      -- Upstream `mt7996_run` (`main.c:17-38`): RTS -> RADIO_EN -> THERMAL_THROTTLE -> THERMAL_PROTECT -> SKU_EN
      let _ ← mcuSetRtsThresh false bandIdx 2347 2
      let _ ← mcuSetRadioEn false bandIdx true
      let _ ← mcuSetThermalThrottling false bandIdx
      let _ ← mcuSetThermalProtect false bandIdx
      let _ ← mcuSetTxPowerCtrl false bandIdx false -- use eFuse default TX power (avoid SKU clamping)
      initBandLmacHw bandIdx
      let trC ← sampleRxCheckpoint "c"
      Mt7996.setRxTrace (trA ++ "/" ++ trB ++ "/" ++ trC)
  -- Header (4B: omac_idx, band_idx, pad[2]) + DEV_INFO_ACTIVE TLV (12B: tag=0, len=12, active, pad, mac[6])
  let mut pay := ByteArray.emptyWithCapacity 16
  pay := (((pay.push 0).push bandIdx).push 0).push 0
  pay := pushU16Le pay uniDevInfoActive
  pay := pushU16Le pay 12
  pay := (pay.push (if active then 1 else 0)).push 0
  pay := pushBytes pay mac 6
  sendMcuUniCmd isQemuVirt mcuUniDevInfoUpdate pay mcuS2dH2cn

/-- `MCU_UNI_CMD_CHANNEL_SWITCH` (`0x34`, `mt7996_mcu_set_chan_info`): sends `UNI_CHANNEL_RX_PATH`
    (rx chainmask `0x03`) followed by `UNI_CHANNEL_SWITCH` (`rx_path = 2` stream count) tuning
    `bandIdx` to `channel`. -/
def mcuChannelSwitch (isQemuVirt : Bool) (bandIdx : UInt8 := 0) (channel : UInt8 := 6)
    (bwMhz : UInt16 := 20) (is6g : Bool := false) : BaseIO Bool := do
  let is6G := is6g || bandIdx == 2
  let is5G := !is6G && channel >= 36
  let chBand : UInt8 := if is6G then 2 else if is5G then 1 else 0 -- 0=2.4G, 1=5G, 2=6G
  let can160_5g := is5G && ((channel >= 36 && channel <= 64) || (channel >= 100 && channel <= 128))
  let effBw : UInt16 :=
    if is6G then
      if bwMhz >= 320 then 320 else if bwMhz >= 160 then 160 else if bwMhz >= 80 then 80 else if bwMhz >= 40 then 40 else 20
    else if can160_5g && bwMhz >= 160 then 160
    else if is5G && bwMhz >= 80 then 80
    else if bwMhz >= 40 then 40
    else 20
  let bwCode : UInt8 := bwMhzToCode effBw
  let centerCh : UInt8 :=
    if is6G then
      if effBw >= 320 then centerChan6g320 channel
      else if effBw >= 160 then centerChan6g160 channel
      else if effBw >= 80 then centerChan6g80 channel
      else channel
    else if effBw >= 160 then centerChan160 channel
    else if is5G && effBw >= 80 then centerChan80 channel
    else channel
  let nStreams : UInt8 := if is6G || is5G then 3 else 2 -- BE14 `233`: 2T2R on 2.4G, 3T3R on 5G & 6G!
  let rxMask : UInt8 := if is6G || is5G then 0x07 else 0x03
  let buildChanReq (tag : UInt16) (rxPathVal : UInt8) : ByteArray := Id.run do
    let mut p := ByteArray.emptyWithCapacity 80
    p := pushZeros p 4
    p := pushU16Le p tag
    p := pushU16Le p 76
    p := p.push channel   -- control_ch
    p := p.push centerCh  -- center_ch
    p := p.push bwCode    -- bw (0=20, 1=40, 2=80, 3=160, 7=320)
    p := p.push nStreams  -- tx_path_num (2 on 2.4G, 3 on 5G/6G)
    p := p.push rxPathVal -- rx_path (mask for RX_PATH, count for CHANNEL_SWITCH)
    p := p.push 0         -- switch_reason (CH_SWITCH_NORMAL)
    p := p.push bandIdx   -- band_idx
    p := p.push 0         -- center_ch2
    p := pushU16Le p 0    -- cac_case
    p := p.push chBand    -- channel_band (0=2.4G, 1=5G, 2=6G)
    p := p.push 0         -- rsv0
    p := pushU32Le p 0    -- outband_freq
    p := p.push 0         -- txpower_drop
    p := p.push 0         -- ap_bw
    p := p.push 0         -- ap_center_ch
    p := pushZeros p 53   -- rsv1[53]
    return p
  -- Upstream `mt7996_run` (`main.c:25`, `UNI_CHANNEL_RX_PATH`) BEFORE `mt7996_set_channel` (`UNI_CHANNEL_SWITCH`)!
  if !isQemuVirt then
    let _ ← sendMcuUniCmd false mcuUniChannelSwitch (buildChanReq uniChannelRxPath rxMask) mcuS2dH2cn
  let ok ← sendMcuUniCmd isQemuVirt mcuUniChannelSwitch (buildChanReq uniChannelSwitch nStreams) mcuS2dH2cn
  if !isQemuVirt then
    let _ ← mcuSetTxpowerSku false bandIdx (if is6G || is5G then 46 else 40) -- 23 dBm on 5G/6G, 20 dBm on 2.4G
    initBandLmacHw bandIdx
    let trD ← sampleRxCheckpoint "d"
    let curTr := (← Mt7996.getState).rxTrace
    Mt7996.setRxTrace (curTr ++ "/" ++ trD)
  if ok then
    let st ← mcuStatsRef.get
    mcuStatsRef.set { st with lastChannel := channel, activeBand := bandIdx, activeBw := effBw, activeIs6g := is6G }
  return ok

/-- `MCU_UNI_CMD_BSS_INFO_UPDATE` (`0x02`, `MCU_WMWA_UNI_CMD`): mirrors upstream
    `mt7996_mcu_add_bss_info` (`BASIC`, `SEC`, `RLM`, `RATE`, `RA`, `TXCMD`, `IFS_TIME`, `MLD`)
    followed by `mt7996_mcu_add_beacon` (`BCN_CONTENT` with exact Connac3 `MT_TX_TYPE_FW` /
    `MT_LMAC_BCN0` 32B TXD and `tim_ie_pos`). -/
def mcuBssInfoUpdate (isQemuVirt : Bool) (bssIdx : UInt8 := 0)
    (bssid : @& ByteArray := defaultApMac) (channel : UInt8 := 6)
    (beaconFrame : @& ByteArray) (enable : Bool := true) (is6g : Bool := false)
    (bandIdxOpt : Option UInt8 := none) (bwMhzOpt : Option UInt16 := none)
    (ehtEnOpt : Option Bool := none) : BaseIO Bool := do
  let stBw ← mcuStatsRef.get
  let bandIdx : UInt8 := match bandIdxOpt with
    | some b => b
    | none =>
      let is6G0 := is6g || stBw.activeIs6g || stBw.activeBand == 2
      if is6G0 then 2 else if channel >= 36 then 1 else 0
  let is6G := is6g || bandIdx == 2
  let is5G := !is6G && (bandIdx == 1 || channel >= 36)
  let isHigh := is5G || is6G
  let bwMhz : UInt16 := bwMhzOpt.getD (if is6G then stBw.activeBw else if is5G then stBw.activeBw else 20)
  let ehtEn : Bool := ehtEnOpt.getD stBw.ehtEnabled
  let bmcWlan : UInt16 := bmcWlanIdxForBss bssIdx
  let is160_5g := is5G && bwMhz >= 160 && ((channel >= 36 && channel <= 64) || (channel >= 100 && channel <= 128))
  let is160 := is160_5g || (is6G && bwMhz >= 160)
  let rlmBand : UInt8 := if is6G then 3 else if is5G then 2 else 1 -- rlm_ch_band: 1=2.4G, 2=5G, 3=6G
  let bwCode  : UInt8 :=
    if is6G then bwMhzToCode bwMhz
    else if is160_5g then 3 else if is5G then (if bwMhz >= 80 then 2 else if bwMhz >= 40 then 1 else 0) else 0
  let centerCh : UInt8 :=
    if is6G then
      if bwMhz >= 320 then centerChan6g320 channel
      else if bwMhz >= 160 then centerChan6g160 channel
      else if bwMhz >= 80 then centerChan6g80 channel
      else channel
    else if is160_5g then centerChan160 channel
    else if is5G && bwMhz >= 80 then centerChan80 channel
    else channel
  let nStreams : UInt8 := if is6G || is5G then 3 else 2
  -- PHY_MODE: 6G & 5G = 0xB1 (`mt76_connac_mcu.c:1466`); ext: 6G = AX_6G(0x01) | BE_6G(0x08), 5G = BE_5G(0x04), 2.4G = BE_24G(0x02)
  let phyMode    : UInt8 := if is6G || is5G then 0xB1 else 0x4E
  let phyModeExt : UInt8 :=
    if is6G then (if ehtEn then 0x09 else 0x01)
    else if !ehtEn then 0 else if is5G then 0x04 else 0x02
  let rateIdx    : UInt8 := if is6G || is5G then mt7996BasicRatesTbl + 4 else mt7996BasicRatesTbl
  let bcnRateIdx : UInt8 := mt7996BeaconRatesTbl + 2 * bandIdx -- odd index: 25 (Band 0), 27 (Band 1), 29 (Band 2)
  -- Command A: `mt7996_mcu_add_bss_info`
  let mut pay := ByteArray.emptyWithCapacity 180
  pay := (((pay.push bssIdx).push 0).push 0).push 0

  -- 1. UNI_BSS_INFO_BASIC (`struct mt76_connac_bss_basic_tlv`, 32B)
  pay := pushU16Le pay uniBssInfoBasic
  pay := pushU16Le pay 32
  pay := pay.push (if enable then 1 else 0) -- active
  pay := pay.push 0                         -- omac_idx (per-band!)
  pay := pay.push 0                         -- hw_bss_idx
  pay := pay.push bandIdx                   -- band_idx
  pay := pushU32Le pay connInfraAp          -- conn_type = CONNECTION_INFRA_AP (0x00010002)
  pay := pay.push (if enable then 0 else 1) -- conn_state = !enable
  pay := pay.push 0                         -- wmm_idx = 0 for AP (`mt7996/main.c:455` & `mcuSetEdca bssIdx=0`)
  pay := pushBytes pay bssid 6              -- bssid[6]
  pay := pushU16Le pay bmcWlan              -- bmc_tx_wlan_idx = MT7996_WTBL_RESERVED - bssIdx
  pay := pushU16Le pay 100                  -- bcn_interval = 100 TU
  pay := pay.push 1                         -- dtim_period
  pay := pay.push phyMode                   -- phymode
  pay := pushU16Le pay bmcWlan              -- sta_idx = MT7996_WTBL_RESERVED - bssIdx
  pay := pushU16Le pay 0                    -- nonht_basic_phy
  pay := pay.push phyModeExt                -- phymode_ext (BE_5G / BE_24G)
  pay := pay.push 0                         -- link_idx

  -- 2. UNI_BSS_INFO_SEC (`struct bss_sec_tlv`, 8B: 0 at BSS create matching `mt7996_mcu_bss_sec_tlv` before SET_KEY!)
  pay := pushU16Le pay uniBssInfoSec
  pay := pushU16Le pay 8
  pay := pushZeros pay 4

  if enable then
    -- 3. UNI_BSS_INFO_RLM (`struct bss_rlm_tlv`, 16B — exact `mt7996/mcu.h:439` field order!)
    pay := pushU16Le pay uniBssInfoRlm
    pay := pushU16Le pay 16
    pay := pay.push channel  -- control_channel (+4)
    pay := pay.push centerCh -- center_chan (+5)
    pay := pay.push 0        -- center_chan2 (+6)
    pay := pay.push bwCode   -- bw (0=20MHz, 2=80MHz) (+7)
    pay := pay.push nStreams -- tx_streams (+8)
    pay := pay.push nStreams -- rx_streams (+9)
    pay := pay.push (if is5G then 1 else 0) -- ht_op_info (1=sec above for Ch 149) (+10)
    pay := pay.push (if is5G then 1 else 0) -- sco (+11)
    pay := pay.push rlmBand  -- band (1=2.4G, 2=5G) (+12)
    pay := ((pay.push 0).push 0).push 0 -- __rsv[3] (+13..15)

    -- 4. UNI_BSS_INFO_RATE (`struct bss_rate_tlv`, 24B)
    pay := pushU16Le pay uniBssInfoRate
    pay := pushU16Le pay 24
    pay := pushZeros pay 8 -- rsv1[4], bc_trans(2), mc_trans(2)
    pay := ((pay.push (if isHigh then 0 else 1)).push rateIdx).push rateIdx
    pay := pushZeros pay 9 -- rsv2[9]

    -- 5. UNI_BSS_INFO_RA (`struct bss_ra_tlv`, 16B — `mt7996/mcu.h:425`, NOT 8B!)
    pay := pushU16Le pay uniBssInfoRa
    pay := pushU16Le pay 16
    pay := pay.push (if isHigh then 0 else 1) -- short_preamble
    pay := pushZeros pay 11 -- force_sgi..__rsv[3]

    -- 6. UNI_BSS_INFO_TXCMD (`struct bss_txcmd_tlv`, 8B: txcmd_mode=1)
    pay := pushU16Le pay uniBssInfoTxcmd
    pay := pushU16Le pay 8
    pay := (((pay.push 1).push 0).push 0).push 0

    -- 7. UNI_BSS_INFO_IFS_TIME (`struct bss_ifs_time_tlv`, 20B)
    pay := pushU16Le pay uniBssInfoIfsTime
    pay := pushU16Le pay 20
    pay := (((pay.push 1).push 1).push 1).push 1 -- slot/sifs/rifs/eifs valid
    pay := pushU16Le pay 9                       -- slot_time = 9 us
    pay := pushU16Le pay 10                      -- sifs_time = 10 us
    pay := pushU16Le pay 2                       -- rifs_time = 2 us
    pay := pushU16Le pay (if isHigh then 84 else 78) -- eifs_time
    pay := (pay.push (if isHigh then 0 else 1)).push 0 -- eifs_cck_valid, rsv
    pay := pushU16Le pay (if isHigh then 0 else 314)   -- eifs_cck_time

    -- 8. UNI_BSS_INFO_HE_BASIC (`struct bss_info_uni_he`, 16B — `mt76_connac_mcu.h:1714`)
    pay := pushU16Le pay uniBssInfoHeBasic
    pay := pushU16Le pay 16
    pay := pushU16Le pay 1023 -- he_rts_thres = DEFAULT_HE_DURATION_RTS_THRES
    pay := (pay.push 4).push 0 -- he_pe_duration = 4, su_disable = 0
    let heMcs : UInt16 := if isHigh then 0xFFEA else 0xFFFA -- 3SS (5G/6G) / 2SS (2.4G) HE MCS 0-11
    pay := pushU16Le pay heMcs  -- max_nss_mcs[BW80]
    pay := pushU16Le pay (if is160 then heMcs else 0xFFFF) -- max_nss_mcs[BW160]
    pay := pushU16Le pay 0xFFFF -- max_nss_mcs[BW8080]
    pay := (pay.push 0).push 0  -- rsv[2]

    -- 9. UNI_BSS_INFO_MLD (`struct bss_mld_tlv`, 16B — required even for non-MLD APs!)
    pay := pushU16Le pay uniBssInfoMld
    pay := pushU16Le pay 16
    pay := (pay.push 0xFF).push bssIdx -- group_mld_id=0xFF, own_mld_id=bssIdx
    pay := pushZeros pay 6             -- mac_addr[6]
    pay := (((pay.push 0xFF).push 0).push 0).push 0 -- remap_idx=0xFF, link_id=0, rsv[2]

  let ok1 ← sendMcuUniCmd isQemuVirt mcuUniBssInfoUpdate pay mcuS2dH2cn

  -- Command A2: Register BMC/groupcast STA_REC at `MT7996_WTBL_RESERVED - bssIdx` (`mt7996_vif_link_add:466` + `mt7996_mcu_add_sta:2975`):
  -- Must include `STA_REC_BASIC` (`CONNECTION_INFRA_BC = 0x00010020`), `STA_REC_HDR_TRANS` (`0x2B`), `STA_REC_TX_PROC` (`0x08`),
  -- plus `mt7996_mcu_add_group` (`UNI_VOW_DRR_CTRL`)!
  if enable && !isQemuVirt then
    let _ ← mcuAddGroup false bmcWlan bssIdx bandIdx
    let mut bmcPay := ByteArray.emptyWithCapacity 44
    bmcPay := bmcPay.push bssIdx
    bmcPay := bmcPay.push (bmcWlan &&& 0xFF).toUInt8
    bmcPay := pushU16Le bmcPay 3 -- tlv_num = 3 (BASIC + HDR_TRANS + TX_PROC)
    bmcPay := (bmcPay.push 1).push 0x0E -- is_tlv_append=1 (+4), muar_idx=0x0E for BMC (`mt76_connac_mcu.c:330`)
    bmcPay := (bmcPay.push (bmcWlan >>> 8).toUInt8).push 0 -- wlan_idx_hi (+6), rsv (+7)
    -- 1. STA_REC_BASIC (20B)
    bmcPay := pushU16Le bmcPay uniStaRecBasic
    bmcPay := pushU16Le bmcPay 20 -- sizeof(struct sta_rec_basic) = 20 (`mt76_connac_mcu.h:316`)
    bmcPay := pushU32Le bmcPay connInfraBc -- CONNECTION_INFRA_BC (0x00010020 = STA_TYPE_BC|NETWORK_INFRA)
    bmcPay := (bmcPay.push 2).push 0       -- conn_state=CONN_STATE_PORT_SECURE(2), qos=0
    bmcPay := pushU16Le bmcPay 0           -- aid=0
    for _ in [:6] do bmcPay := bmcPay.push 0xFF -- peer_addr = broadcast FF:FF:FF:FF:FF:FF
    bmcPay := pushU16Le bmcPay 3           -- extra_info = EXTRA_INFO_VER(1) | EXTRA_INFO_NEW(2)
    -- 2. STA_REC_HDR_TRANS (`0x2B`, 8B: from_ds=1, to_ds=0, dis_rx_hdr_tran=1, mesh=0)
    bmcPay := pushU16Le bmcPay uniStaRecHdrTrans
    bmcPay := pushU16Le bmcPay 8
    bmcPay := (((bmcPay.push 1).push 0).push 1).push 0
    -- 3. STA_REC_TX_PROC (`0x08`, 8B: flag=0)
    bmcPay := pushU16Le bmcPay uniStaRecTxProc
    bmcPay := pushU16Le bmcPay 8
    bmcPay := pushU32Le bmcPay 0
    let _ ← sendMcuUniCmd false mcuUniStaRecUpdate bmcPay mcuS2dH2cn
    let _ ← mcuSetEdca false bssIdx

  -- Command B: `mt7996_mcu_add_beacon` (`UNI_BSS_INFO_BCN_CONTENT` with Connac3 Beacon TXD)
  let mut ok := ok1
  if enable && beaconFrame.size > 0 then
    -- Ensure a valid TIM IE (ID=5) is present so WM's TBTT beacon offload has a non-zero `tim_ie_pos`!
    let existingTimPos := findTimIePos beaconFrame
    let (bcnBuf, timPos) :=
      if existingTimPos != 0 then
        (beaconFrame, existingTimPos)
      else
        let timOff := beaconFrame.size.toUInt16
        -- TIM IE: ID=5, len=4, DTIM_count=0, DTIM_period=1, bitmap_ctrl=0, partial_virtual_bitmap=0
        let withTim :=
          ((((((beaconFrame.push 0x05).push 0x04).push 0x00).push 0x01).push 0x00).push 0x00)
        (withTim, timOff)
    let bcnTxd := encodeBeaconTxd bcnBuf.size bandIdx bcnRateIdx
    let pktLen : UInt16 := (bcnTxd.size + bcnBuf.size).toUInt16
    let rawTlvLen := 14 + bcnTxd.size + bcnBuf.size
    let alignedLen := ((rawTlvLen + 3) / 4) * 4
    let padBytes := alignedLen - rawTlvLen
    let mut bcnPay := ByteArray.emptyWithCapacity (4 + alignedLen)
    bcnPay := (((bcnPay.push bssIdx).push 0).push 0).push 0
    bcnPay := pushU16Le bcnPay uniBssInfoBcnContent
    bcnPay := pushU16Le bcnPay alignedLen.toUInt16
    bcnPay := pushU16Le bcnPay timPos -- tim_ie_pos (guaranteed non-zero!)
    bcnPay := pushU16Le bcnPay 0      -- csa_ie_pos
    bcnPay := pushU16Le bcnPay 0      -- bcc_ie_pos
    bcnPay := (bcnPay.push 1).push 0  -- enable=1, type=0 (beacon)
    bcnPay := pushU16Le bcnPay pktLen
    for i in [:bcnTxd.size] do bcnPay := bcnPay.push (bcnTxd.get! i)
    for i in [:bcnBuf.size] do bcnPay := bcnPay.push (bcnBuf.get! i)
    bcnPay := pushZeros bcnPay padBytes
    let ok2 ← sendMcuUniCmd isQemuVirt mcuUniBssInfoUpdate bcnPay mcuS2dH2cn
    ok := ok1 && ok2
    if ok2 then
      let prevSlot ← getBssSlot bandIdx
      setBssSlot {
        active      := true
        bssIdx      := bssIdx
        bandIdx     := bandIdx
        bssid       := bssid
        channel     := channel
        bwMhz       := bwMhz
        is6g        := is6G
        ehtEn       := ehtEn
        beacon      := bcnBuf
        lastBcnTick := prevSlot.lastBcnTick
        bcnSeqNum   := prevSlot.bcnSeqNum
      }
    if !isQemuVirt && ok2 then
      Mt7996.setBcnLen bcnBuf.size.toUInt32
      activeBeaconRef.set bcnBuf
      let wifiSt ← Mt7996.getState
      if wifiSt.initialized && wifiSt.bar0Pa != 0 then
        let parseLen : UInt32 := (min 72 bcnBuf.size).toUInt32
        -- Build Connac3 CT Beacon TXD with `wlanIdx = 0` mapped to `MT7996_WTBL_RESERVED - bssIdx`!
        let txd := encodeDataTxd bcnBuf.size 0 true 0x80 false 0 bandIdx false bssIdx
        let txDescBase := txDescPaForBand bandIdx
        let txSlabBase := txSlabPaForBand bandIdx
        let txRingId   := txRingIdForBand bandIdx
        for k in [:8] do
          let stNow ← mcuStatsRef.get
          let idx := getDataTxIdx stNow bandIdx % Mt7996.dataTxRingEntries
          let tok : UInt16 := if stNow.mgmtTxToken < 2048 || stNow.mgmtTxToken >= 3072 then 2048 else stNow.mgmtTxToken
          let nextTok : UInt16 := if tok >= 3071 then 2048 else tok + 1
          let bufPa := txSlabBase + idx.toUInt64 * pktBufBytes
          let framePa := bufPa + 128
          for i in [:txd.size] do Hal.wr8 (bufPa + i.toUInt64) (txd.get! i)
          let mut txp := ByteArray.emptyWithCapacity 44
          txp := pushU16Le txp 0x008D -- FROM_HOST|APPLY_TXD|NONE_CIPHER|MGMT_FRAME
          txp := pushU16Le txp tok
          txp := txp.push bssIdx
          txp := pushU16Le txp 0x0FFF
          txp := txp.push 1
          txp := pushU32Le txp framePa.toUInt32
          txp := pushZeros txp 20
          txp := pushU16Le txp bcnBuf.size.toUInt16
          txp := pushZeros txp 10
          for i in [:txp.size] do Hal.wr8 (bufPa + 32 + i.toUInt64) (txp.get! i)
          for i in [:bcnBuf.size] do Hal.wr8 (framePa + i.toUInt64) (bcnBuf.get! i)
          Hal.dcacheCivac bufPa (128 + bcnBuf.size).toUInt64
          let descPa := txDescBase + idx.toUInt64 * Mt7996.wifiDescBytes
          Hal.wr32 (descPa + 0x00) bufPa.toUInt32
          Hal.wr32 (descPa + 0x04) (((76 : UInt32) <<< 16) ||| ((1 : UInt32) <<< 14) ||| (parseLen &&& 0x3FFF))
          Hal.wr32 (descPa + 0x08) framePa.toUInt32
          Hal.wr32 (descPa + 0x0C) 0
          Hal.dcacheCivac descPa 16
          Hal.dmb
          let nextIdx := (idx + 1) % Mt7996.dataTxRingEntries
          Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x08) nextIdx
          Hal.dmb
          mcuStatsRef.set (setDataTxIdx { stNow with txFrames := stNow.txFrames + 1, mgmtTxToken := nextTok } bandIdx nextIdx)
          if k < 7 then Hal.delayMs 5
      let trE ← sampleRxCheckpoint "e"
      let curTr := (← Mt7996.getState).rxTrace
      Mt7996.setRxTrace (curTr ++ "/" ++ trE)
  else if !enable then
    clearBssSlot bandIdx
    let slotsNow ← bssSlotsRef.get
    if !slotsNow.any (fun s => s.active) then
      activeBeaconRef.set ByteArray.empty

  if ok then
    if enable then
      Mt7996.setApActive true
    else
      let slotsNow ← bssSlotsRef.get
      if !slotsNow.any (fun s => s.active) then
        Mt7996.setApActive false
  return ok

/-- Per-STA PHY capabilities parsed from the client's 802.11 Association Request IEs
    (defaults to full capabilities for synthetic no-IE QEMU test frames). -/
structure StaPhyCaps where
  hasHt        : Bool      := true
  hasVht       : Bool      := true
  hasHe        : Bool      := true
  hasEht       : Bool      := true
  ht40         : Bool      := true
  sgi20        : Bool      := true
  sgi40        : Bool      := true
  ldpc         : Bool      := true
  maxNss       : UInt8     := 3
  heMcs80      : UInt16    := 0
  heBw80       : Bool      := true
  heBw160      : Bool      := true
  ehtBw320     : Bool      := true
  htCapVal     : UInt16    := 0x0180
  htAmpduParam : UInt8     := 0x17
  vhtCapVal    : UInt32    := 0x038001B2
  heMacCap     : ByteArray := ByteArray.empty
  hePhyCap     : ByteArray := ByteArray.empty
  vhtSuBfee    : Bool      := false
  vhtBfeeSts   : UInt8     := 0
  heSuBfee     : Bool      := false
  heBfeeSts80  : UInt8     := 0
  heBfeeSts160 : UInt8     := 0
  ehtSuBfee    : Bool      := false
  ehtPhyCap    : ByteArray := ByteArray.empty
  deriving BEq, Inhabited

/-- Intersects BSS channel width with the STA's advertised PHY bandwidth capabilities. -/
def effectiveStaBwMhz (is6G is5G : Bool) (bssBw : UInt16) (caps : StaPhyCaps) : UInt16 :=
  if is6G then
    if bssBw >= 320 && caps.hasEht && caps.ehtBw320 then 320
    else if bssBw >= 160 && caps.heBw160 then 160
    else if bssBw >= 80 && caps.heBw80 then 80
    else 20
  else if is5G then
    if bssBw >= 160 && caps.heBw160 then 160
    else if bssBw >= 80 && (caps.heBw80 || caps.hasVht) then 80
    else if bssBw >= 40 && caps.ht40 then 40
    else 20
  else
    if bssBw >= 40 && caps.ht40 then 40 else 20

/-- Computes Connac3 `STA_REC_RA` `supp_mode` bitmask (`CCK=0x01, OFDM=0x02, HT=0x04, VHT=0x08, HE=0x10, EHT=0x20`),
    ensuring `MODE_EHT (0x20)` is NEVER enabled on non-EHT BSSes (such as 2.4 GHz `fralex-2g`) or for non-Wi-Fi-7 clients. -/
def computeStaSuppMode (is6G is5G ehtEn : Bool) (caps : StaPhyCaps) : UInt8 :=
  let ehtOn := (is6G || is5G) && ehtEn && caps.hasEht
  if is6G then
    if ehtOn then 0x3E else 0x1E
  else if is5G then
    let ht  : UInt8 := if caps.hasHt then 0x04 else 0
    let vht : UInt8 := if caps.hasVht || caps.hasHe then 0x08 else 0
    let he  : UInt8 := if caps.hasHe then 0x10 else 0
    let eht : UInt8 := if ehtOn then 0x20 else 0
    (0x02 : UInt8) ||| ht ||| vht ||| he ||| eht
  else
    let ht  : UInt8 := if caps.hasHt then 0x04 else 0
    let he  : UInt8 := if caps.hasHe then 0x10 else 0
    (0x03 : UInt8) ||| ht ||| he

/-- Dedicated `MCU_UNI_CMD_STA_REC_UPDATE` (`STA_REC_RA = 0x01`, 60B `struct sta_rec_ra_uni`):
    configures HW Rate Adaptation (`auto_rate=1`) clamped to the STA's actual PHY mode, NSS, MCS, and BW
    matching upstream `mt7996_mcu_add_rate_ctrl` (`mt7996/mcu.c:2667`). -/
def mcuStaRateCtrl (isQemuVirt : Bool) (wlanIdx : UInt16) (bssIdx : UInt8 := 0)
    (bandIdxOpt : Option UInt8 := none) (caps : StaPhyCaps := {}) : BaseIO Bool := do
  let stNow ← mcuStatsRef.get
  let bIdx : UInt8 := bandIdxOpt.getD stNow.activeBand
  let slot ← getBssSlot bIdx
  let ch : UInt8 := if slot.active && slot.channel != 0 then slot.channel
    else if stNow.lastChannel == 0 then 6 else stNow.lastChannel
  let rawBwMhz : UInt16 := if slot.active then slot.bwMhz else stNow.activeBw
  let is6G := if slot.active then slot.is6g else (stNow.activeIs6g || bIdx == 2)
  let ehtEn := if slot.active then slot.ehtEn else stNow.ehtEnabled
  let is5G := !is6G && (bIdx == 1 || ch >= 36)
  let isHigh := is5G || is6G
  let bwMhz := effectiveStaBwMhz is6G is5G rawBwMhz caps
  let is160 := (is6G && bwMhz >= 160) || (is5G && bwMhz >= 160 && ((ch >= 36 && ch <= 64) || (ch >= 100 && ch <= 128)))
  let bwCode : UInt8 := if is6G then bwMhzToCode bwMhz else if is160 then 3 else if is5G then (if bwMhz >= 80 then 2 else if bwMhz >= 40 then 1 else 0) else (if bwMhz >= 40 then 1 else 0)
  let apMaxNss : UInt8 := if isHigh then 3 else 2
  let effNss : UInt8 := max 1 (min apMaxNss caps.maxNss)
  let htOn  := !is6G && caps.hasHt
  let vhtOn := is6G || (is5G && (caps.hasVht || caps.hasHe))
  let heOn  := is6G || caps.hasHe
  let suppMode := computeStaSuppMode is6G is5G ehtEn caps
  let mut pay := ByteArray.emptyWithCapacity 68
  pay := pay.push bssIdx
  pay := pay.push (wlanIdx &&& 0xFF).toUInt8
  pay := pushU16Le pay 1 -- tlv_num = 1
  pay := (pay.push 1).push 0 -- is_tlv_append=1, muar_idx=0
  pay := (pay.push (wlanIdx >>> 8).toUInt8).push 0 -- wlan_idx_hi, rsv
  pay := pushU16Le pay uniStaRecRa
  pay := pushU16Le pay 60
  pay := (pay.push 1).push 1 -- valid=1, auto_rate=1
  pay := (pay.push (if isHigh then 0xB1 else 0x4E)).push ch -- phy_mode, channel
  pay := (pay.push bwCode).push (if isHigh then 1 else 0)   -- bw (20/40/80/160/320), disable_cck
  pay := (pay.push 0).push 0 -- ht_mcs32=0, ht_gf=0
  pay := (((pay.push 0xFF).push (if effNss >= 2 then 0xFF else 0)).push (if effNss >= 3 then 0xFF else 0)).push 0 -- ht_mcs[4]
  pay := (((pay.push 3).push 0).push (if isHigh then 7 else 3)).push 0 -- mmps_mode=3, gband_256=0, af=7/3, auth_wapi=0
  pay := pay.push (if isHigh then 8 else 12)     -- rate_len
  pay := pay.push suppMode                       -- supp_mode (clamped to BSS & STA capabilities)
  pay := pay.push (if isHigh then 0 else 0x0F)   -- supp_cck_rate
  pay := pay.push 0xFF                           -- supp_ofdm_rate
  let suppHtMcs : UInt32 :=
    if effNss >= 3 then 0x00FFFFFF else if effNss == 2 then 0x0000FFFF else 0x000000FF
  pay := pushU32Le pay suppHtMcs -- supp_ht_mcs
  if isHigh then
    pay := pushU16Le pay 0x03FF -- vht mcs SS1 (0..9)
    pay := pushU16Le pay (if effNss >= 2 then 0x03FF else 0x0000) -- vht mcs SS2
    pay := pushU16Le pay (if effNss >= 3 then 0x03FF else 0x0000) -- vht mcs SS3
    pay := pushU16Le pay 0x0000
  else
    pay := pushZeros pay 8
  pay := pushZeros pay 4  -- op_mode, op_vht_chan_width, op_vht_rx_nss, op_vht_rx_nss_type
  let txStbc := (caps.htCapVal &&& 0x0080) != 0
  let rxStbc := (caps.htCapVal &&& 0x0300) != 0
  let staCap : UInt32 :=
    (0x00000001 : UInt32) |||
    (if is6G || caps.sgi20 then (0x00000010 : UInt32) else 0) |||
    (if (isHigh && bwMhz >= 40) || caps.sgi40 then (0x00000020 : UInt32) else 0) |||
    (if txStbc then (0x00000040 : UInt32) else 0) |||
    (if rxStbc then (0x00000080 : UInt32) else 0) |||
    (if isHigh && bwMhz >= 80 then (0x000D0000 : UInt32) else 0) |||
    (if is160 then ((1 : UInt32) <<< 17) else 0) |||
    (if isHigh && (is6G || caps.ldpc) then (0x00800000 : UInt32) else 0) |||
    (if is6G || caps.ldpc then (0x01000000 : UInt32) else 0) |||
    (if is6G || htOn then (0x04000000 : UInt32) else 0) |||
    (if is6G || vhtOn then (0x08000000 : UInt32) else 0) |||
    (if heOn then (0x10000000 : UInt32) else 0)
  pay := pushU32Le pay staCap
  pay := (((pay.push 0).push 0).push 0).push 0
  pay := (pay.push bwCode).push 0
  pay := pushZeros pay 6
  for _ in [:4] do pay := pay.push 180 -- rx_rcpi[4] = INIT_RCPI (180)
  sendMcuUniCmd isQemuVirt mcuUniStaRecUpdate pay mcuS2dH2cn

/-- `MCU_UNI_CMD_STA_REC_UPDATE` (`0x03`, `STA_REC_BASIC + HDR_TRANS + TX_PROC + HDRT + HT + [VHT] + AMSDU + [HE_V2] + [HE_6G] + [EHT] + [MURU]`):
    registers or removes an associated STA clamped to its advertised Wi-Fi 4/5/6/7 capabilities, followed by `mcuStaRateCtrl`. -/
def mcuStaRecUpdate (isQemuVirt : Bool) (wlanIdx : UInt16) (aid : UInt16)
    (staMac : @& ByteArray) (bssIdx : UInt8 := 0) (add : Bool := true)
    (bandIdxOpt : Option UInt8 := none) (caps : StaPhyCaps := {}) : BaseIO Bool := do
  let stNow ← mcuStatsRef.get
  let bIdx : UInt8 := bandIdxOpt.getD stNow.activeBand
  if add && !isQemuVirt then
    let _ ← mcuAddGroup false wlanIdx bssIdx bIdx
  let slot ← getBssSlot bIdx
  let ch : UInt8 := if slot.active && slot.channel != 0 then slot.channel
    else if stNow.lastChannel == 0 then 6 else stNow.lastChannel
  let rawBwMhz : UInt16 := if slot.active then slot.bwMhz else stNow.activeBw
  let is6G := if slot.active then slot.is6g else (stNow.activeIs6g || bIdx == 2)
  let ehtEn := if slot.active then slot.ehtEn else stNow.ehtEnabled
  let is5G := !is6G && (bIdx == 1 || ch >= 36)
  let isHigh := is5G || is6G
  let bwMhz := effectiveStaBwMhz is6G is5G rawBwMhz caps
  let is160 := (is6G && bwMhz >= 160) || (is5G && bwMhz >= 160 && ((ch >= 36 && ch <= 64) || (ch >= 100 && ch <= 128)))
  let is320 := is6G && bwMhz >= 320
  let apMaxNss : UInt8 := if isHigh then 3 else 2
  let effNss : UInt8 := max 1 (min apMaxNss caps.maxNss)
  let vhtOn := is6G || (is5G && (caps.hasVht || caps.hasHe))
  let heOn  := is6G || caps.hasHe
  let ehtOn := isHigh && ehtEn && caps.hasEht
  let txAnt : UInt8 := if isHigh then 2 else 1 -- 3T3R on 5G/6G, 2T2R on 2.4G
  -- Explicit SU TxBF (`STA_REC_BF` / `STA_REC_BFEE`, `mt7996_mcu.c:2003-2378`):
  -- gate strictly on client SU Beamformee / Beamformer caps so legacy clients stay unaffected.
  let bfMode : UInt8 :=
    if ehtOn && caps.ehtSuBfee then 3
    else if heOn && caps.heSuBfee then 2
    else if vhtOn && caps.vhtSuBfee then 1
    else 0
  let emitBf : Bool := bfMode != 0
  let emitBfee : Bool :=
    if ehtOn then caps.ehtPhyCap.size >= 1 && ((caps.ehtPhyCap.get! 0) &&& 0x20) != 0
    else if heOn then caps.hePhyCap.size >= 6 && ((caps.hePhyCap.get! 3) &&& 0x80) != 0
    else if vhtOn then (caps.vhtCapVal &&& 0x00000800) != 0
    else false
  -- STA_REC header (`struct sta_req_hdr`, 8B: bss_idx, wlan_idx_lo, tlv_num(2), is_tlv_append, muar_idx, wlan_idx_hi, rsv)
  let tlvNum : UInt16 :=
    if !add then 1
    else
      6 + -- BASIC, HDR_TRANS, TX_PROC, HDRT, HT, HW_AMSDU
      (if emitBf   then 1 else 0) + -- STA_REC_BF
      (if emitBfee then 1 else 0) + -- STA_REC_BFEE
      (if vhtOn    then 1 else 0) +
      (if heOn     then 2 else 0) + -- HE_V2 + MURU
      (if is6G     then 1 else 0) + -- HE_6G
      (if ehtOn    then 1 else 0)   -- EHT
  let mut pay := ByteArray.emptyWithCapacity 320
  pay := pay.push bssIdx
  pay := pay.push (wlanIdx &&& 0xFF).toUInt8
  pay := pushU16Le pay tlvNum
  pay := (pay.push 1).push 0 -- is_tlv_append=1 (+4), muar_idx=0 (+5)
  pay := (pay.push (wlanIdx >>> 8).toUInt8).push 0 -- wlan_idx_hi (+6), rsv (+7)
  -- 1. STA_REC_BASIC TLV (tag=0, len=20 — `mt76_connac_mcu.h:316`)
  pay := pushU16Le pay uniStaRecBasic
  pay := pushU16Le pay 20
  pay := pushU32Le pay (if add then 0x00010001 else 0) -- CONNECTION_INFRA_STA (STA_TYPE_STA|NETWORK_INFRA)
  pay := (pay.push (if add then 2 else 0)).push (if add then 1 else 0) -- conn_state=PORT_SECURE, qos=1 (WMM)
  pay := pushU16Le pay aid
  pay := pushBytes pay staMac 6
  pay := pushU16Le pay (if add then 3 else 1) -- EXTRA_INFO_VER(1) | EXTRA_INFO_NEW(2)
  if add then
    -- 2. STA_REC_HDR_TRANS (`0x2B`, 8B: from_ds=1, to_ds=0, dis_rx_hdr_tran=1, mesh=0 — raw 802.11 RX)
    pay := pushU16Le pay uniStaRecHdrTrans
    pay := pushU16Le pay 8
    pay := (((pay.push 1).push 0).push 1).push 0
    -- 3. STA_REC_TX_PROC (`0x08`, 8B: flag=0)
    pay := pushU16Le pay uniStaRecTxProc
    pay := pushU16Le pay 8
    pay := pushU32Le pay 0
    -- 4. STA_REC_HDRT (`0x28`, 8B: hdrt_mode=1, rsv[3]=0 — `mt7996_mcu_sta_hdrt_tlv:2239`)
    pay := pushU16Le pay uniStaRecHdrt
    pay := pushU16Le pay 8
    pay := (((pay.push 1).push 0).push 0).push 0
    -- 4b. STA_REC_BF (`0x04`, 48B `struct sta_rec_bf`, `mt76_connac_mcu.h:477`, `mt7996_mcu.c:2263`)
    if emitBf then
      let nssMcs0 : UInt8 := effNss - 1
      let bfBw : UInt8 := bwMhzToStaRxBw bwMhz
      let (txMode, nrow0, ncol0, nrowGt80, ncolGt80, trigSu, trigMu) :=
        if bfMode == 3 then
          let tSu := caps.ehtPhyCap.size >= 4 && ((caps.ehtPhyCap.get! 3) &&& 0x20) != 0
          let tMu := caps.ehtPhyCap.size >= 4 && ((caps.ehtPhyCap.get! 3) &&& 0x40) != 0
          let sts80 : UInt8 :=
            if caps.ehtPhyCap.size >= 2 then
              (((caps.ehtPhyCap.get! 0) >>> 7) &&& (0x01 : UInt8)) + (((caps.ehtPhyCap.get! 1) &&& (0x03 : UInt8)) <<< 1)
            else nssMcs0
          let nr : UInt8 := min txAnt sts80
          let nc : UInt8 := min nssMcs0 nr
          let (nrG, ncG) :=
            if bfBw == 4 then
              let sts320 : UInt8 := if caps.ehtPhyCap.size >= 2 then ((caps.ehtPhyCap.get! 1) >>> 5) &&& (0x07 : UInt8) else nssMcs0
              ((min txAnt sts320) <<< 4, nssMcs0 <<< 4)
            else if bfBw == 3 then
              let sts160 : UInt8 := if caps.ehtPhyCap.size >= 2 then ((caps.ehtPhyCap.get! 1) >>> 2) &&& (0x07 : UInt8) else nssMcs0
              (min txAnt sts160, nssMcs0)
            else (0, 0)
          (mtPhyTypeEhtMu, nr, nc, nrG, ncG, tSu, tMu)
        else if bfMode == 2 then
          let tSu := caps.hePhyCap.size >= 7 && ((caps.hePhyCap.get! 6) &&& 0x04) != 0
          let tMu := caps.hePhyCap.size >= 7 && ((caps.hePhyCap.get! 6) &&& 0x08) != 0
          let nr := min txAnt caps.heBfeeSts80
          let nc := min nssMcs0 nr
          let (nrG, ncG) :=
            if bfBw >= 3 then
              (min txAnt caps.heBfeeSts160, if caps.heBw160 then nssMcs0 else 0)
            else (0, 0)
          (mtPhyTypeHeSu, nr, nc, nrG, ncG, tSu, tMu)
        else
          let rawNr := min txAnt caps.vhtBfeeSts
          let nc := min nssMcs0 rawNr
          let nr := if bfBw == 3 then 1 else rawNr -- `mt7996_mcu.c:2119-2120`
          (mtPhyTypeVht, nr, nc, 0, 0, false, false)
      let ibfNcol : UInt8 := min mt7996IbfMaxNc ncol0
      let mem20 : UInt8 := if ncol0 < 4 && txAnt < 4 then bfMem20m txAnt ncol0 else 0
      pay := pushU16Le pay uniStaRecBf
      pay := pushU16Le pay 48
      pay := pushU16Le pay 0                    -- pfmu = 0 (let WM allocate)
      pay := (pay.push 0).push 1                -- su_mu = 0 (SU), bf_cap = EBF_MODE(1)
      pay := pay.push mtPhyTypeOfdm             -- sounding_phy = MT_PHY_TYPE_OFDM(1)
      pay := pay.push mt7996CfendRateDefault    -- ndpa_rate = OFDM 24M (0x49)
      pay := pay.push 0                         -- ndp_rate = mcs0
      pay := pay.push mt7996CfendRateDefault    -- rept_poll_rate = OFDM 24M (0x49)
      pay := pay.push txMode                    -- tx_mode
      pay := pay.push ncol0                     -- ncol
      pay := pay.push nrow0                     -- nrow
      pay := pay.push bfBw                      -- bw (`enum ieee80211_sta_rx_bandwidth`)
      pay := pay.push 0                         -- mem_total
      pay := pay.push mem20                     -- mem_20m
      pay := pushZeros pay 8                    -- mem[4]
      pay := pushU16Le pay 0                    -- smart_ant
      pay := (pay.push 0).push 0                -- se_idx, auto_sounding
      pay := pay.push mt7996IbfTimeout          -- ibf_timeout = 0x18
      pay := pay.push bfBw                      -- ibf_dbw
      pay := pay.push ibfNcol                   -- ibf_ncol
      pay := pay.push txAnt                     -- ibf_nrow
      pay := (pay.push nrowGt80).push ncolGt80  -- nrow_gt_bw80, ncol_gt_bw80
      pay := (pay.push 0).push 0                -- ru_start_idx, ru_end_idx
      pay := (pay.push (if trigSu then 1 else 0)).push (if trigMu then 1 else 0) -- trigger_su, trigger_mu
      pay := pushZeros pay 4                    -- ng16_su, ng16_mu, codebook42_su, codebook75_mu
      pay := pushZeros pay 4                    -- he_ltf, rsv[3]
    -- 4c. STA_REC_BFEE (`0x14`, 8B `struct sta_rec_bfee`, `mt76_connac_mcu.h:526`, `mt7996_mcu.c:2340`)
    if emitBfee then
      let bfeeNrow : UInt8 :=
        if heOn && caps.hePhyCap.size >= 6 then (caps.hePhyCap.get! 5) &&& 0x07
        else if vhtOn then ((caps.vhtCapVal >>> 16) &&& 0x7).toUInt8
        else 0
      let fbIdentity : UInt8 := if bfeeNrow == 1 && txAnt == 2 then 1 else 0
      pay := pushU16Le pay uniStaRecBfee
      pay := pushU16Le pay 8
      pay := (((pay.push fbIdentity).push 0).push 0).push 0 -- fb_identity_matrix, ignore_feedback=0, rsv[2]
    -- 5. STA_REC_HT (`0x09`, 12B `struct sta_rec_ht_uni`: ht_cap, ht_cap_ext, ampdu_param, rsv[3])
    pay := pushU16Le pay uniStaRecHt
    pay := pushU16Le pay 12
    let htCapVal : UInt16 :=
      if caps.hasHt && caps.htCapVal != 0 then caps.htCapVal
      else
        (if is6G || caps.ldpc then (0x0001 : UInt16) else 0) |||
        (if bwMhz >= 40 then (0x0002 : UInt16) else 0) |||
        (0x000C : UInt16) ||| -- SM_PS disabled
        (if is6G || caps.sgi20 then (0x0020 : UInt16) else 0) |||
        (if (bwMhz >= 40) && (isHigh || caps.sgi40) then (0x0040 : UInt16) else 0) |||
        (0x0180 : UInt16)
    pay := pushU16Le pay htCapVal
    pay := pushU16Le pay 0
    pay := pay.push (if caps.hasHt && caps.htAmpduParam != 0 then caps.htAmpduParam else 0x17) -- verbatim or max_ampdu_len_exp=3 (64KB), min_mpdu_spacing=5 (4us)
    pay := ((pay.push 0).push 0).push 0
    -- 6. STA_REC_VHT (`0x0A`, 16B `struct sta_rec_vht`, 5G/6G VHT/HE clients)
    if vhtOn then
      let vhtMcs : UInt16 := if effNss >= 3 then 0xFFEA else if effNss == 2 then 0xFFFA else 0xFFFE
      let vhtCap : UInt32 :=
        if caps.hasVht && caps.vhtCapVal != 0 then caps.vhtCapVal
        else if is160 then 0x038001F6 else 0x038001B2
      pay := pushU16Le pay uniStaRecVht
      pay := pushU16Le pay 16
      pay := pushU32Le pay vhtCap
      pay := pushU16Le pay vhtMcs
      pay := pushU16Le pay vhtMcs
      pay := pushZeros pay 4
    -- 7. STA_REC_HW_AMSDU (`0x0F`, 8B `struct sta_rec_amsdu` — `mt7996/mcu.c:1766`, NOT legacy `0x05`!)
    pay := pushU16Le pay uniStaRecHwAmsdu
    pay := pushU16Le pay 8
    pay := (((pay.push 8).push (if isHigh then 2 else 1)).push 1).push 0
    -- 8. STA_REC_HE_V2 (`0x19`, 28B `struct sta_rec_he_v2`: mac_cap[6], phy_cap[11], pkt_ext, max_nss_mcs[3])
    if heOn then
      pay := pushU16Le pay uniStaRecHeV2
      pay := pushU16Le pay 28
      if caps.heMacCap.size == 6 then
        pay := pushBytes pay caps.heMacCap 6
      else
        pay := pushBytes pay (ByteArray.mk #[0x01, 0x00, 0x44, 0x1A, 0x40, 0x00]) 6
      if caps.hePhyCap.size == 11 then
        pay := pushBytes pay caps.hePhyCap 11
      else
        let hePhy0 : UInt8 :=
          if is160 then 0x0C else if isHigh then 0x04 else if bwMhz >= 40 then 0x02 else 0x00
        let hePhy1 : UInt8 := if is6G || caps.ldpc then 0x20 else 0x00
        let hePhy4 : UInt8 := if isHigh then 0x6D else 0x0D
        let hePhy5 : UInt8 := if isHigh then 0x52 else 0x41
        let hePhy7 : UInt8 := if isHigh then 0xD4 else 0x0C
        pay := pushBytes pay (ByteArray.mk #[hePhy0, hePhy1, 0x4E, 0x92, hePhy4, hePhy5, 0x25, hePhy7, 0x11, 0x8C, 0x00]) 11
      pay := pay.push 2 -- pkt_ext = 2 (`mt7996_mcu_sta_he_tlv:1793`)
      let heMcsFallback : UInt16 := if effNss >= 3 then 0xFFEA else if effNss == 2 then 0xFFFA else 0xFFFE
      let nssKeepMask : UInt16 := if effNss >= 3 then 0x003F else if effNss == 2 then 0x000F else 0x0003
      let heMcs : UInt16 :=
        if caps.heMcs80 != 0 && caps.heMcs80 != 0xFFFF then
          (caps.heMcs80 &&& nssKeepMask) ||| (~~~nssKeepMask)
        else heMcsFallback
      pay := pushU16Le pay heMcs
      pay := pushU16Le pay (if is160 then heMcs else 0xFFFF)
      pay := pushU16Le pay 0xFFFF
    -- 8b. STA_REC_HE_6G (`0x17`, 8B `struct sta_rec_he_6g_capa`: tag, len=8, capa(2), rsv[2], 6G only)
    if is6G then
      pay := pushU16Le pay uniStaRecHe6g
      pay := pushU16Le pay 8
      pay := pushU16Le pay 0x1B37 -- MPDU start=1, max AMPDU exp=7, max MPDU=11454, ant pat consistent=1
      pay := pushZeros pay 2
    -- 9. STA_REC_EHT (`0x22`, 40B `struct sta_rec_eht` = 4B hdr + 36B body, `mt7996/mcu.h:602`, 5G/6G + EHT BSS + EHT STA only)
    if ehtOn then
      let ehtNss : UInt8 := if effNss >= 3 then 0x33 else if effNss == 2 then 0x22 else 0x11
      let ehtMap3 := ByteArray.mk #[ehtNss, ehtNss, ehtNss]
      pay := pushU16Le pay uniStaRecEht
      pay := pushU16Le pay 40
      pay := (pay.push 0xFF).push 0 -- tid_bitmap=0xFF, _rsv=0
      pay := pushU16Le pay 0x0180   -- mac_cap: #[0x80, 0x01] (MAX_MPDU_LEN_11454 | MAX_AMPDU_LEN_MASK)
      pay := pushBytes pay (ByteArray.mk #[if is320 then 0xEE else 0xEC, if is320 then 0x6D else 0x0D, if is320 then 0x92 else 0x12, 0, 0, 0, 0, 0]) 8
      pay := pushZeros pay 8        -- phy_cap_ext(8)
      pay := pushZeros pay 4        -- mcs_map_bw20[4]
      pay := pushBytes pay ehtMap3 3 -- mcs_map_bw80 (clamped to STA effNss!)
      if is320 then
        pay := pushBytes pay ehtMap3 3
        pay := pushBytes pay ehtMap3 3
        pay := pushZeros pay 3
      else if is160 then
        pay := pushBytes pay ehtMap3 3
        pay := pushZeros pay 6
      else
        pay := pushZeros pay 9
    -- 10. STA_REC_MURU (`0x12`, 36B `struct sta_rec_muru` — `mt76_connac_mcu.h:534`: ofdma_dl_en=1 for HE/EHT STAs)
    if heOn then
      pay := pushU16Le pay uniStaRecMuru
      pay := pushU16Le pay 36
      pay := (((pay.push 1).push 0).push 0).push 0
      pay := pushZeros pay 28
  let ok ← sendMcuUniCmd isQemuVirt mcuUniStaRecUpdate pay mcuS2dH2cn
  if add && ok then
    Mt7996.setActiveStaWlanIdx wlanIdx
    let _ ← mcuStaRateCtrl isQemuVirt wlanIdx bssIdx (some bIdx) caps
  return ok

/-- `MCU_UNI_CMD_STA_REC_UPDATE` (`0x03`, `STA_REC_BA = 0x06`, `struct sta_rec_ba_uni` 16B):
    configures a hardware Block Ack (A-MPDU) session for `wlanIdx` + `tid` (`isTx=true` Originator, `false` Recipient). -/
def mcuStaBa (isQemuVirt : Bool) (wlanIdx : UInt16) (tid : UInt8) (ssn : UInt16)
    (winSize : UInt16) (isTx : Bool) (enable : Bool := true) (bssIdx : UInt8 := 0) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 24
  pay := pay.push bssIdx
  pay := pay.push (wlanIdx &&& 0xFF).toUInt8
  pay := pushU16Le pay 1 -- tlv_num = 1
  pay := (pay.push 1).push 0 -- is_tlv_append=1, muar_idx=0
  pay := (pay.push (wlanIdx >>> 8).toUInt8).push 0 -- wlan_idx_hi, rsv
  -- struct sta_rec_ba_uni (16B, `mt7996/mcu.h:584`)
  pay := pushU16Le pay uniStaRecBa
  pay := pushU16Le pay 16
  pay := pay.push (tid &&& 0x7)
  pay := pay.push (if isTx then 1 else 2) -- MT_BA_TYPE_ORIGINATOR(1) / RECIPIENT(2)
  pay := pay.push 1                       -- amsdu = 1
  pay := pay.push (if enable then ((1 : UInt8) <<< (tid &&& 0x7)) else 0) -- ba_en
  pay := pushU16Le pay ssn
  pay := pushU16Le pay (if winSize == 0 then 256 else min 1024 winSize)
  pay := (((pay.push 0).push 0).push 0).push 0 -- ba_rdd_rro=0 (bypass RRO), __rsv[3]
  sendMcuUniCmd isQemuVirt mcuUniStaRecUpdate pay mcuS2dH2cn

/-- `MCU_UNI_CMD_STA_REC_UPDATE` (`0x03`, `STA_REC_KEY_V2 = 0x11`, `struct sta_rec_sec_uni` 104B):
    installs a 16-byte AES-CCMP-128 PTK (unicast `wlanIdx`) or GTK (`isGroup = true`, `wlanIdx = 1087`)
    matching upstream `mt7996_mcu_sta_key_tlv` (`mt7996/mcu.c:3138-3205`) 1:1. -/
def mcuInstallKey (isQemuVirt : Bool) (wlanIdx : UInt16) (keyId : UInt8)
    (key16 : @& ByteArray) (isGroup : Bool := false) (add : Bool := true)
    (cipherId : UInt8 := cipherCcmp128) (bssIdx : UInt8 := 0) : BaseIO Bool := do
  if key16.size < 16 then return false
  let hwWlanIdx : UInt16 := if isGroup || wlanIdx == 0 then bmcWlanIdxForBss bssIdx else wlanIdx
  -- STA_REC header (`struct sta_req_hdr`, 8B: bss_idx, wlan_idx_lo, tlv_num=1, is_tlv_append=1, muar_idx, wlan_idx_hi, rsv)
  let mut pay := ByteArray.emptyWithCapacity 112
  pay := pay.push bssIdx -- bss_idx (+0)
  pay := pay.push (hwWlanIdx &&& 0xFF).toUInt8 -- wlan_idx_lo (+1)
  pay := pushU16Le pay 1 -- tlv_num = 1 (+2..3)
  pay := (pay.push 1).push (if isGroup || wlanIdx == 0 then 0x0E else 0) -- is_tlv_append=1 (+4), muar_idx (+5)
  pay := (pay.push (hwWlanIdx >>> 8).toUInt8).push 0 -- wlan_idx_hi (+6), rsv (+7)
  -- struct sta_rec_sec_uni: header (8B) + 2 × struct sec_key_uni (48B) = 104B (`mt7996/mcu.h:626`)
  pay := pushU16Le pay uniStaRecKeyV2
  pay := pushU16Le pay 104
  pay := (pay.push (if add then 0 else 1)).push 1 -- add: SET_KEY=0 (Linux enum set_key_cmd!), n_cipher=1
  pay := (pay.push 0).push 0 -- rsv[2]
  -- key[0]: struct sec_key_uni (48B)
  pay := pushU16Le pay hwWlanIdx
  pay := pay.push 0 -- mgmt_prot (keep 0 matching mt7996/mcu.c:3527)
  pay := pay.push cipherId
  pay := pay.push 48 -- cipher_len = sizeof(struct sec_key_uni) = 48 (`mcu.c:3168`)
  pay := pay.push keyId
  pay := pay.push 16 -- key_len
  pay := pay.push 0 -- need_resp
  pay := pushBytes pay key16 16
  pay := pushZeros pay 16 -- remaining 16 bytes of key[32]
  pay := pushZeros pay 8  -- pn[6] + bcn_mode + _rsv
  -- key[1]: unused 48B zeroed
  pay := pushZeros pay 48
  let ok ← sendMcuUniCmd isQemuVirt mcuUniStaRecUpdate pay mcuS2dH2cn
  if ok then
    let st ← mcuStatsRef.get
    mcuStatsRef.set { st with keyInstalls := st.keyInstalls + 1 }
  return ok

/-- `MCU_UNI_CMD_BSS_INFO_UPDATE` (`0x02`, `UNI_BSS_INFO_SEC = 0x10`, `struct bss_sec_tlv` 8B):
    updates BSS security cipher (`cipher = 4` CCMP-128 at byte `+6`, `mt7996/mcu.h:515`) after GTK install. -/
def mcuBssUpdateSec (isQemuVirt : Bool) (bssIdx : UInt8 := 0) (cipher : UInt8 := 4) : BaseIO Bool := do
  let mut pay := ByteArray.emptyWithCapacity 12
  pay := (((pay.push bssIdx).push 0).push 0).push 0
  pay := pushU16Le pay uniBssInfoSec
  pay := pushU16Le pay 8
  pay := (((pay.push 0).push 0).push cipher).push 0 -- __rsv1[2], cipher, __rsv2[1]
  sendMcuUniCmd isQemuVirt mcuUniBssInfoUpdate pay mcuS2dH2cn

/-! ## 7. 802.11 Frame TX (`TXQ_BAND0`) & RX (`RXQ_BAND0`) Data Path -/

/-- Drains completed `RX2` (`MT_RXQ_MCU_WA_MAIN`, `TX_FREE`) events to free TX tokens & rings. -/
private def drainRx2Hw (bar0Pa : UInt64) (dma : @& Hal.BpiDmaArena) : BaseIO Unit := do
  let st ← mcuStatsRef.get
  let mut rx2Idx := st.rx2TxFreeIdx % Mt7996.wifiRingEntries
  let mut txfOk : UInt64 := 0
  let mut txfErr : UInt64 := 0
  let mut ew2 : UInt32 := 0
  let mut ew3 : UInt32 := 0
  let mut dlTail := st.dlFreeTail &&& (dlPoolCount - 1)
  let mut dlFree := st.dlFreeCount
  let mut drained : UInt32 := 0
  let mut lastRx2Idx : UInt32 := rx2Idx
  for _ in [:128] do
    let d2 := dma.wifiRing + 0xC000 + rx2Idx.toUInt64 * Mt7996.wifiDescBytes
    let c2 ← Hal.rd32 (d2 + 0x04)
    if (c2 &&& ((1 : UInt32) <<< 31)) == 0 then break
    Hal.dmb
    let b2 := dma.wifiRing + rx2TxFreeSlabOff + rx2Idx.toUInt64 * pktBufBytes
    let rx2Len := min (((c2 >>> 16) &&& 0x3FFF).toNat) pktBufBytes.toNat
    let w0 ← Hal.rd32 b2
    let w1 ← Hal.rd32 (b2 + 4)
    let w2 ← Hal.rd32 (b2 + 8)
    let pktType := (w0 >>> 27) &&& 0x1F
    if pktType == 6 then
      -- Per-MSDU TX_FREE accounting (`mt7996/mac.c:1387-1465`) + DL zero-copy buffer reclamation
      let ver := (w1 >>> 16) &&& 0xF
      let mut off : Nat := 8
      let mut curStat : UInt32 := 0
      for _ in [:256] do
        if off + 4 > rx2Len then break
        let info ← Hal.rd32 (b2 + off.toUInt64)
        if (info &&& ((1 : UInt32) <<< 31)) != 0 then
          -- MT_TXFREE_INFO_PAIR: skip extra pair DW on ver == 7
          if ver == 7 && off + 8 <= rx2Len then
            let nextInfo ← Hal.rd32 (b2 + (off + 4).toUInt64)
            if (nextInfo &&& ((1 : UInt32) <<< 31)) != 0 then
              off := off + 4
          off := off + 4
        else if (info &&& ((1 : UInt32) <<< 30)) != 0 then
          -- MT_TXFREE_INFO_HEADER: update per-PPDU status
          curStat := (info >>> 28) &&& 0x3
          if curStat != 0 then
            ew2 := w2
            ew3 := info
          off := off + 4
        else
          -- Up to two 15-bit MSDU IDs per DW (`0x7FFF` = empty slot)
          let m0 := info &&& (0x7FFF : UInt32)
          let m1 := (info >>> 15) &&& (0x7FFF : UInt32)
          let cnt : UInt64 := (if m0 != 0x7FFF then 1 else 0) + (if m1 != 0x7FFF then 1 else 0)
          if curStat == 0 then txfOk := txfOk + cnt else txfErr := txfErr + cnt
          if m0 < 2048 then
            let fp0 ← Hal.rd32 (dlTokBufPa + m0.toUInt64 * 4)
            if fp0 != 0 then
              Hal.wr32 (dlTokBufPa + m0.toUInt64 * 4) 0
              if dlFree < dlPoolCount then
                Hal.wr32 (dlFreeRingPa + dlTail.toUInt64 * 4) fp0
                dlTail := (dlTail + 1) &&& (dlPoolCount - 1)
                dlFree := dlFree + 1
          if m1 < 2048 then
            let fp1 ← Hal.rd32 (dlTokBufPa + m1.toUInt64 * 4)
            if fp1 != 0 then
              Hal.wr32 (dlTokBufPa + m1.toUInt64 * 4) 0
              if dlFree < dlPoolCount then
                Hal.wr32 (dlFreeRingPa + dlTail.toUInt64 * 4) fp1
                dlTail := (dlTail + 1) &&& (dlPoolCount - 1)
                dlFree := dlFree + 1
          off := off + 4
    else if pktType == 0 then
      parseTxsBufHw b2 rx2Len
    else
      if !(← tryQueueNormalRxFromBufHw b2 rx2Len) then
        Mt7996.recordR2Other w0
    Hal.wr32 (d2 + 0x00) b2.toUInt32
    Hal.wr32 (d2 + 0x04) (pktBufBytes.toUInt32 <<< 16)
    Hal.wr32 (d2 + 0x08) 0
    Hal.wr32 (d2 + 0x0C) 0
    lastRx2Idx := rx2Idx
    rx2Idx := (rx2Idx + 1) % Mt7996.wifiRingEntries
    drained := drained + 1
  if drained > 0 then
    Hal.dmb
    Hal.wr32 (bar0Pa + Mt7996.wfdma0RxBaseOff + Mt7996.rxqMcuWaMain.toUInt64 * 0x10 + 0x08) lastRx2Idx
    Hal.dmb
  if txfOk > 0 || txfErr > 0 then
    Mt7996.recordTxFree txfOk txfErr ew2 ew3
  if drained > 0 || dlFree != st.dlFreeCount then
    let stNow ← mcuStatsRef.get
    let newMax := if drained > stNow.rx2MaxBurst then drained else stNow.rx2MaxBurst
    mcuStatsRef.set { stNow with
      rx2TxFreeIdx := rx2Idx, dlFreeTail := dlTail, dlFreeCount := dlFree, rx2MaxBurst := newMax }

/-- Wraps a raw 802.11 management or data frame in a 32-byte Connac3 `MT_TXD` header
    and transmits it onto the WFDMA0 TX ring for `bandIdx` (18/19/21) or QEMU loopback TX queue. -/
def txWifi80211OnBand (isQemuVirt : Bool) (bandIdx : UInt8) (frame : @& ByteArray)
    (wlanIdx : UInt16 := 0) (isMgmt : Bool := false) (protect : Bool := false) : BaseIO Bool := do
  if frame.size < 24 || mtTxdSize + frame.size > pktBufBytes.toNat then return false
  let st ← mcuStatsRef.get

  if isQemuVirt then
    let q ← qemuTxQRef.swap #[]
    let nextIdx := (getDataTxIdx st bandIdx + 1) % Mt7996.dataTxRingEntries
    let nextTok : UInt16 := if st.txToken >= 2047 then 1 else st.txToken + 1
    qemuTxQRef.set (q.push frame)
    mcuStatsRef.set (setDataTxIdx { st with txFrames := st.txFrames + 1, txToken := nextTok } bandIdx nextIdx)
    return true

  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return false
  let slot ← getBssSlot bandIdx
  let bssIdx := if slot.active then slot.bssIdx else 0
  let dma := Hal.mintBpiDmaArena ()
  let txRingId   := txRingIdForBand bandIdx
  let txDescBase := txDescPaForBand bandIdx
  let txSlabBase := txSlabPaForBand bandIdx
  let seqCtrl : UInt16 := (frame.get! 22).toUInt16 ||| ((frame.get! 23).toUInt16 <<< 8)
  let isAddbaReq := isMgmt && frame.size >= 29 && frame.get! 0 == 0xD0 && frame.get! 24 == 3 && frame.get! 25 == 0
  let txd := encodeDataTxd frame.size wlanIdx isMgmt (frame.get! 0) protect seqCtrl bandIdx isAddbaReq bssIdx
  let idx := getDataTxIdx st bandIdx % Mt7996.dataTxRingEntries
  let nextIdx := (idx + 1) % Mt7996.dataTxRingEntries
  -- Guard against TX18/TX19/TX21 ring overflow: drain RX2 once and spin briefly if ring is temporarily full
  let dtxReg := wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x0C
  let mut dtxNow? ← Hal.probeRd32? dtxReg
  if dtxNow? == some nextIdx then
    drainRx2Hw wifiSt.bar0Pa dma
    for _ in [:64] do
      dtxNow? ← Hal.probeRd32? dtxReg
      if dtxNow? != some nextIdx then break
  if dtxNow? == some nextIdx then
    return false
  let stCur ← mcuStatsRef.get
  let tok : UInt16 := if stCur.mgmtTxToken < 2048 || stCur.mgmtTxToken >= 3072 then 2048 else stCur.mgmtTxToken
  let nextTok : UInt16 := if tok >= 3071 then 2048 else tok + 1
  let bufPa := txSlabBase + idx.toUInt64 * pktBufBytes
  let framePa := bufPa + 128
  let parseLen : UInt32 := (min 72 frame.size).toUInt32
  Hal.writeBytes bufPa txd 0 txd.size.toUInt32
  let sdl0 : UInt32 := if isAddbaReq then 64 else 76
  if isAddbaReq then
    -- 32-byte `struct mt76_connac_hw_txp` (`mt7996/mac.c:1180`) required by HW for ADDBA_REQ!
    let tidAddba : UInt32 := (((frame.get! 27) >>> 2) &&& 0x7).toUInt32
    let w0 : UInt32 := (tok.toUInt32 &&& (0x7FFF : UInt32)) ||| ((1 : UInt32) <<< 15) -- MT_TXP0_TOKEN_ID0 | VALID
    let w1 : UInt32 := tidAddba <<< 12                                      -- MT_TXP1_TID_ADDBA
    let w2 : UInt32 := framePa.toUInt32                                     -- buf0
    let w3 : UInt32 := (frame.size.toUInt32 &&& (0xFFF : UInt32)) ||| ((1 : UInt32) <<< 15) -- BUF_LEN | ML0_MASK
    Hal.wr32 (bufPa + 32) w0
    Hal.wr32 (bufPa + 36) w1
    Hal.wr32 (bufPa + 40) w2
    Hal.wr32 (bufPa + 44) w3
    Hal.wr32 (bufPa + 48) 0
    Hal.wr32 (bufPa + 52) 0
    Hal.wr32 (bufPa + 56) 0
    Hal.wr32 (bufPa + 60) 0
  else
    -- Zero-alloc 44-byte `struct mt76_connac_fw_txp` written directly via `MutByteSlice`
    let ctFlags : UInt16 :=
      if isMgmt then
        if protect then 0x0085    -- FROM_HOST|APPLY_TXD|MGMT (PMF-protected unicast Action/Deauth/Disassoc)
        else 0x008D               -- FROM_HOST|APPLY_TXD|NONE_CIPHER|MGMT
      else if protect then 0x0081 -- FROM_HOST|APPLY_TXD (HW CCMP-128)
      else 0x0089                 -- FROM_HOST|APPLY_TXD|NONE_CIPHER (EAPOL)
    let wcid : UInt16 := if wlanIdx == 0 || wlanIdx >= 1084 then 0x0FFF else wlanIdx
    let txp := MutByteSlice.fromRawAddr (bufPa + 32) 44
    txp.zeroRange 0 44
    txp.setU16LE 0 ctFlags
    txp.setU16LE 2 tok
    txp.setU8 4 bssIdx
    txp.setU16LE 5 wcid
    txp.setU8 7 1 -- nbuf = 1
    txp.setU32LE 8 framePa.toUInt32
    txp.setU16LE 32 frame.size.toUInt16
  Hal.writeBytes framePa frame 0 frame.size.toUInt32
  -- TXQ_BAND0 (ring 18) -> +0x2000; TXQ_BAND1 (ring 19) -> +0x3000 (0x54800000 is NC RAM, dmb only)
  let descPa := txDescBase + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) ((sdl0 <<< 16) ||| ((1 : UInt32) <<< 14) ||| (parseLen &&& 0x3FFF))
  Hal.wr32 (descPa + 0x08) framePa.toUInt32
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dmb
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x08) nextIdx
  Hal.dmb
  mcuStatsRef.set (setTxCursor { stCur with txFrames := stCur.txFrames + 1, mgmtTxToken := nextTok }
    bandIdx nextIdx (getCachedDtxIdx stCur bandIdx) false 0 (getFirstPendingTxTick stCur bandIdx))
  return true

/-- Wraps a raw 802.11 management or data frame in a 32-byte Connac3 `MT_TXD` header
    and transmits it onto the active band's WFDMA0 TX ring or QEMU loopback TX queue. -/
def txWifi80211 (isQemuVirt : Bool) (frame : @& ByteArray)
    (wlanIdx : UInt16 := 0) (isMgmt : Bool := false) (encrypted : Bool := false) : BaseIO Bool := do
  let st ← mcuStatsRef.get
  txWifi80211OnBand isQemuVirt st.activeBand frame wlanIdx isMgmt encrypted

/-- Flushes any batched `CTX_IDX` doorbell queued on `bandIdx`. -/
def flushTxDoorbellOnBand (bandIdx : UInt8) : BaseIO Unit := do
  let st ← mcuStatsRef.get
  if !getPendingTxKick st bandIdx then return ()
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return ()
  let txRingId := txRingIdForBand bandIdx
  Hal.dmb
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x08) (getDataTxIdx st bandIdx)
  Hal.dmb
  mcuStatsRef.set (setTxCursor st bandIdx (getDataTxIdx st bandIdx) (getCachedDtxIdx st bandIdx)
    false 0 (getFirstPendingTxTick st bandIdx))

/-- Flushes any batched TX18/TX19/TX21 `CTX_IDX` doorbell across all bands. -/
def flushTxDoorbell : BaseIO Unit := do
  let st ← mcuStatsRef.get
  if st.pendingTxKick then flushTxDoorbellOnBand 2
  if st.pendingTxKick1 then flushTxDoorbellOnBand 1
  if st.pendingTxKick0 then flushTxDoorbellOnBand 0

/-- Flushes pending TX18/TX19/TX21 doorbells immediately when the MT7996 radio pipeline is idle/low
    (`hwAlreadyKicked < 32`, zero idle latency for pings/handshakes/single-stream TCP), OR when
    `>= txKickThresh` frames are queued or `>= txCoalesceUs` µs have elapsed while busy (A-MPDU batching). -/
def flushTxDoorbellIfDue : BaseIO Unit := do
  let st ← mcuStatsRef.get
  let anyPend := st.pendingTxKick || st.pendingTxKick1 || st.pendingTxKick0
  if !anyPend then return ()
  let totalPend := st.pendingTxCount + st.pendingTxCount1 + st.pendingTxCount0
  let hwInFlight :=
    if dlPoolCount >= st.dlFreeCount + st.dlQCount then dlPoolCount - st.dlFreeCount - st.dlQCount
    else dlPoolCount
  let hwAlreadyKicked := if hwInFlight > totalPend then hwInFlight - totalPend else 0
  let now ← Hal.cntpct
  let freq ← Hal.cntfrq
  let freqHz : UInt64 := if freq == 0 then 13000000 else freq
  let coalesceTicks : UInt64 := (freqHz * st.txCoalesceUs.toUInt64) / 1000000
  if st.pendingTxKick then
    if hwAlreadyKicked < 32 || st.pendingTxCount >= st.txKickThresh || st.txCoalesceUs == 0 ||
       now - st.firstPendingTxTick >= coalesceTicks then
      flushTxDoorbellOnBand 2
  if st.pendingTxKick1 then
    if hwAlreadyKicked < 32 || st.pendingTxCount1 >= st.txKickThresh || st.txCoalesceUs == 0 ||
       now - st.firstPendingTxTick1 >= coalesceTicks then
      flushTxDoorbellOnBand 1
  if st.pendingTxKick0 then
    if hwAlreadyKicked < 32 || st.pendingTxCount0 >= st.txKickThresh || st.txCoalesceUs == 0 ||
       now - st.firstPendingTxTick0 >= coalesceTicks then
      flushTxDoorbellOnBand 0

/-- Submits a caller-owned NC DMA Ethernet frame buffer (`srcPa`) directly onto MT7996 TXQ for `bandIdx`
    (zero payload bytes copied, registers `srcPa` in `dlTokBufPa[tok]`). Returns `false` if the
    WFDMA0 TX ring is transiently full (caller retains ownership of `srcPa`).
    When `popFree = true`, commits the DL pool pop in the same single `mcuStatsRef.set`. -/
private def submitOwnedBufToWifiHw (bar0Pa : UInt64) (srcPa : UInt64) (pktLen : UInt32)
    (wlanIdx : UInt16) (bandIdx : UInt8) (eth12Opt : UInt16 := 0)
    (popFree : Bool := false) (newFreeHead : UInt32 := 0)
    (newFreeCount : UInt32 := 0) (newMinFree : UInt32 := 0)
    (bssIdx : UInt8 := 0) (popDlQ : Bool := false) : BaseIO Bool := do
  let st ← mcuStatsRef.get
  let txRingId   := txRingIdForBand bandIdx
  let txDescBase := txDescPaForBand bandIdx
  let txSlabBase := txSlabPaForBand bandIdx
  let idx := getDataTxIdx st bandIdx % Mt7996.dataTxRingEntries
  let nextIdx := (idx + 1) % Mt7996.dataTxRingEntries
  let mut cachedDtx := getCachedDtxIdx st bandIdx
  if nextIdx == cachedDtx then
    let dtxReg := bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x0C
    if let some dtxNow ← Hal.probeRd32? dtxReg then
      cachedDtx := dtxNow
      if nextIdx == dtxNow then
        Mt7996.recordTxFullWait
        let stC := setCachedDtxIdx st bandIdx cachedDtx
        if popFree then
          mcuStatsRef.set { stC with dlFreeHead := newFreeHead, dlFreeCount := newFreeCount, dlMinFree := newMinFree }
        else
          mcuStatsRef.set stC
        return false
  let mask := dlPoolCount - 1
  let tok : UInt16 := if st.txToken == 0 || st.txToken >= 2048 then 1 else st.txToken
  let nextTok : UInt16 := if tok >= 2047 then 1 else tok + 1
  let mut dlTail := st.dlFreeTail &&& mask
  let mut dlFree := if popFree then newFreeCount else st.dlFreeCount
  let oldTokPa ← Hal.rd32 (dlTokBufPa + tok.toUInt64 * 4)
  if oldTokPa != 0 then
    if dlFree < dlPoolCount then
      Hal.wr32 (dlFreeRingPa + dlTail.toUInt64 * 4) oldTokPa
      dlTail := (dlTail + 1) &&& mask
      dlFree := dlFree + 1
  Hal.wr32 (dlTokBufPa + tok.toUInt64 * 4) srcPa.toUInt32
  let bufPa := txSlabBase + idx.toUInt64 * pktBufBytes
  let parseLen : UInt32 := if pktLen < 72 then pktLen else 72
  let qIdx : UInt32 := 1
  let txd0 : UInt32 := ((mtTxdSize.toUInt32 + pktLen) &&& (0xFFFF : UInt32)) ||| (qIdx <<< 25)
  let ethType : UInt16 ← if eth12Opt != 0 then pure eth12Opt else do
    let etHi ← Hal.rd8 (srcPa + 12)
    let etLo ← Hal.rd8 (srcPa + 13)
    pure ((etHi.toUInt16 <<< 8) ||| etLo.toUInt16)
  let isEth2 := ethType >= 0x0600
  let txd1 : UInt32 := (wlanIdx.toUInt32 &&& (0xFFF : UInt32)) ||| ((bandIdx.toUInt32 &&& 0x3) <<< 12) |||
    (if isEth2 then ((1 : UInt32) <<< 20) else (0 : UInt32))
  let txd2 : UInt32 := 0x00000028 -- Data (2<<4) | QoS Data (8)
  let txd3 : UInt32 := ((15 : UInt32) <<< 11) ||| ((1 : UInt32) <<< 29) |||
    ((1 : UInt32) <<< 1) ||| ((1 : UInt32) <<< 5) -- REM_TX_COUNT=15 | SW_POWER_MGMT | PROTECT | HW_AMSDU
  let txd5 : UInt32 :=
    if (st.txFrames &&& 0xFF) == 0 then (((1 : UInt32) <<< 10) ||| (0x43 : UInt32)) else 0
  let txd6 : UInt32 := ((1 : UInt32) <<< 2) ||| ((1 : UInt32) <<< 4) ||| ((1 : UInt32) <<< 28)
  -- Packed 64-bit NC stores cut MT_TXD + HW_TXP + WFDMA0 descriptor writes nearly in half!
  Hal.wr64 (bufPa + 0x00) (txd0.toUInt64 ||| (txd1.toUInt64 <<< 32))
  Hal.wr64 (bufPa + 0x08) (txd2.toUInt64 ||| (txd3.toUInt64 <<< 32))
  Hal.wr64 (bufPa + 0x10) (txd5.toUInt64 <<< 32)
  Hal.wr64 (bufPa + 0x18) txd6.toUInt64
  let txpW0 : UInt32 := (0x0081 : UInt32) ||| (tok.toUInt32 <<< 16)
  let txpW1 : UInt32 := (bssIdx.toUInt32 &&& (0xFF : UInt32)) |||
    ((wlanIdx.toUInt32 &&& (0xFF : UInt32)) <<< 8) |||
    ((wlanIdx.toUInt32 >>> 8) <<< 16) ||| ((1 : UInt32) <<< 24)
  Hal.wr64 (bufPa + 32) (txpW0.toUInt64 ||| (txpW1.toUInt64 <<< 32))
  Hal.wr64 (bufPa + 40) (srcPa &&& (0xFFFFFFFF : UInt64))
  Hal.wr64 (bufPa + 48) 0
  Hal.wr64 (bufPa + 56) 0
  Hal.wr64 (bufPa + 64) (pktLen &&& (0xFFFF : UInt32)).toUInt64
  Hal.wr32 (bufPa + 72) 0
  let descPa := txDescBase + idx.toUInt64 * Mt7996.wifiDescBytes
  let d1 : UInt32 := ((76 : UInt32) <<< 16) ||| ((1 : UInt32) <<< 14) ||| (parseLen &&& 0x3FFF)
  Hal.wr64 (descPa + 0x00) ((bufPa &&& (0xFFFFFFFF : UInt64)) ||| (d1.toUInt64 <<< 32))
  Hal.wr64 (descPa + 0x08) (srcPa &&& (0xFFFFFFFF : UInt64))
  let newPending := getPendingTxCount st bandIdx + 1
  let firstTick ← if newPending == 1 then Hal.cntpct else pure (getFirstPendingTxTick st bandIdx)
  let kickNow := newPending >= st.txKickThresh
  if kickNow then
    Hal.dmb
    Hal.wr32 (bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x08) nextIdx
  let stBase := { st with
    txFrames := st.txFrames + 1,
    txToken := nextTok,
    dlFreeHead := if popFree then newFreeHead else st.dlFreeHead,
    dlMinFree := if popFree then newMinFree else st.dlMinFree,
    dlFreeTail := dlTail, dlFreeCount := dlFree,
    dlQHead := if popDlQ then (st.dlQHead + 1) &&& mask else st.dlQHead,
    dlQCount := if popDlQ && st.dlQCount > 0 then st.dlQCount - 1 else st.dlQCount,
    dlZcCount := st.dlZcCount + 1 }
  mcuStatsRef.set (setTxCursor stBase bandIdx nextIdx cachedDtx (!kickNow)
    (if kickNow then 0 else newPending) firstTick)
  return true

@[inline] private def enqueueDlPaceSlot (bufPa : UInt64) (pktLen : UInt32) (wlanIdx : UInt16)
    (bandIdx : UInt8) (bssIdx : UInt8 := 0) : BaseIO Unit := do
  let nowMs ← Hal.timeMs
  let st ← mcuStatsRef.get
  let mask := dlPoolCount - 1
  let tail := st.dlQTail &&& mask
  let slotPa := dlPaceQPa + tail.toUInt64 * 16
  Hal.wr32 (slotPa + 0)  bufPa.toUInt32
  Hal.wr32 (slotPa + 4)  pktLen
  Hal.wr32 (slotPa + 8)  (wlanIdx.toUInt32 ||| ((bandIdx.toUInt32 &&& 0x3) <<< 16) ||| ((bssIdx.toUInt32 &&& 0xFF) <<< 24))
  Hal.wr32 (slotPa + 12) nowMs.toUInt32
  let newQCount := st.dlQCount + 1
  let newQMax := if newQCount > st.dlQMax then newQCount else st.dlQMax
  mcuStatsRef.set { st with
    dlQTail := (tail + 1) &&& mask,
    dlQCount := newQCount,
    dlQMax := newQMax }

/-- Drains `RX2` (`TX_FREE`) and feeds queued frames from `dlPaceQPa` into MT7996 while keeping
    in-flight WA tokens strictly capped at `<= dlPaceMaxHw` (384). Runs rate-limited CoDel sojourn AQM
    **even when `hwInFlight >= dlPaceMaxHw`** so `dlQCount` cannot balloon to 3,712 / `dl_min_free=0`. -/
def drainDlPaceQueueHw : BaseIO Unit := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return ()
  let dma := Hal.mintBpiDmaArena ()
  drainRx2Hw wifiSt.bar0Pa dma
  let mask := dlPoolCount - 1
  -- 1. Active AQM runs unconditionally even while the radio ring is saturated (prevents tail-drop storms!)
  for _ in [:64] do
    let st ← mcuStatsRef.get
    if st.dlQCount < 512 then break
    let qHead := st.dlQHead &&& mask
    let slotPa := dlPaceQPa + qHead.toUInt64 * 16
    let bufPa32 ← Hal.rd32 (slotPa + 0)
    let enqMs32 ← Hal.rd32 (slotPa + 12)
    let nowMs ← Hal.timeMs
    let age := nowMs.toUInt32 - enqMs32
    let minInterval : UInt64 := if st.dlQCount >= 1536 then 1 else if st.dlQCount >= 1024 then 2 else 5
    let rateLimitedCap := st.dlQCount >= 2048 && (nowMs - st.lastAqmDropMs) >= 1
    let hardRail := st.dlQCount >= 2560
    let softDrop := age >= 12 && (nowMs - st.lastAqmDropMs) >= minInterval
    if !(hardRail || rateLimitedCap || softDrop) then break
    Hal.wr32 (slotPa + 0) 0
    let mut dlTail := st.dlFreeTail &&& mask
    let mut dlFree := st.dlFreeCount
    if bufPa32 != 0 && dlFree < dlPoolCount then
      Hal.wr32 (dlFreeRingPa + dlTail.toUInt64 * 4) bufPa32
      dlTail := (dlTail + 1) &&& mask
      dlFree := dlFree + 1
    mcuStatsRef.set { st with
      dlQHead := (qHead + 1) &&& mask,
      dlQCount := st.dlQCount - 1,
      dlFreeTail := dlTail,
      dlFreeCount := dlFree,
      dlAqmDrops := st.dlAqmDrops + 1,
      lastAqmDropMs := nowMs }
  -- 2. Feed MT7996 TXQ up to `st.dlMaxHw` in-flight tokens (up to 256/burst)
  for _ in [:256] do
    let st ← mcuStatsRef.get
    if st.dlQCount == 0 then break
    let hwInFlight :=
      if dlPoolCount >= st.dlFreeCount + st.dlQCount then dlPoolCount - st.dlFreeCount - st.dlQCount
      else dlPoolCount
    if hwInFlight >= st.dlMaxHw then break
    let qHead := st.dlQHead &&& mask
    let slotPa := dlPaceQPa + qHead.toUInt64 * 16
    let bufPa32 ← Hal.rd32 (slotPa + 0)
    let pktLen  ← Hal.rd32 (slotPa + 4)
    let wlan32  ← Hal.rd32 (slotPa + 8)
    let wlanIdx := (wlan32 &&& 0xFFFF).toUInt16
    let bandIdx := ((wlan32 >>> 16) &&& 0x3).toUInt8
    let bssIdx  := ((wlan32 >>> 24) &&& 0xFF).toUInt8
    let ok ← submitOwnedBufToWifiHw wifiSt.bar0Pa bufPa32.toUInt64 pktLen wlanIdx bandIdx 0 false 0 0 0 bssIdx true
    if !ok then break
    Hal.wr32 (slotPa + 0) 0
  flushTxDoorbellIfDue

/-- Compile-time linear (`@* DmaBuf`) zero-copy DMA-to-DMA Hardware 802.3 Encapsulation TX directly from
    non-cacheable Ethernet RX DMA RAM into the 4,096-buffer DL pacing ring / MT7996 TXQ (0 payload copies, 0 allocs!).
    Consumes `buf` and returns unboxed `some replBuf` (`@* DmaBuf` to replace `srcPa` in the `MtkEth` RX ring)
    when HW / pacing ring accepted ownership, or `none` on drop/backpressure. -/
def txWifi8023FromDma (buf : @* DmaBuf) (pktLen : UInt32) (wlanIdx : UInt16)
    (eth12 : UInt16 := 0) (bandIdxOpt : Option UInt8 := none)
    (bssIdxOpt : Option UInt8 := none) (bar0Opt : UInt64 := 0) : BaseIO (Option (@* DmaBuf)) := do
  let srcPa := DmaBuf.intoPa buf
  if wlanIdx == 0 || pktLen < 14 || mtTxdSize + pktLen.toNat > pktBufBytes.toNat then
    return none
  let bar0Pa : UInt64 ← if bar0Opt != 0 then pure bar0Opt else do
    let wifiSt ← Mt7996.getState
    if !wifiSt.initialized || wifiSt.bar0Pa == 0 then pure 0
    else pure wifiSt.bar0Pa
  if bar0Pa == 0 then return none
  let mut st ← mcuStatsRef.get
  if st.dlFreeCount < 256 then
    drainDlPaceQueueHw
    st ← mcuStatsRef.get
  if !st.dlPoolInit || st.dlFreeCount == 0 then
    Mt7996.recordTxDrop
    return none
  let bandIdx := bandIdxOpt.getD st.activeBand
  let bssIdx : UInt8 ← match bssIdxOpt with
    | some b => pure b
    | none =>
      let sl ← getBssSlot bandIdx
      pure (if sl.active then sl.bssIdx else 0)
  let mask := dlPoolCount - 1
  let prevHwInFlight :=
    if dlPoolCount >= st.dlFreeCount + st.dlQCount then dlPoolCount - st.dlFreeCount - st.dlQCount
    else dlPoolCount
  let dlHead := st.dlFreeHead &&& mask
  let replPa := (← Hal.rd32 (dlFreeRingPa + dlHead.toUInt64 * 4)).toUInt64
  if replPa == 0 then
    Mt7996.recordTxDrop
    return none
  let newHead := (dlHead + 1) &&& mask
  let newFree := st.dlFreeCount - 1
  let newMinFree := if newFree < st.dlMinFree then newFree else st.dlMinFree
  if st.dlQCount == 0 && prevHwInFlight < st.dlMaxHw then
    let ok ← submitOwnedBufToWifiHw bar0Pa srcPa pktLen wlanIdx bandIdx eth12 true newHead newFree newMinFree bssIdx false
    if !ok then
      enqueueDlPaceSlot srcPa pktLen wlanIdx bandIdx bssIdx
    let replBuf ← DmaBuf.fromPa replPa
    return some replBuf
  else
    let nowMs ← Hal.timeMs
    let tail := st.dlQTail &&& mask
    let slotPa := dlPaceQPa + tail.toUInt64 * 16
    Hal.wr32 (slotPa + 0)  srcPa.toUInt32
    Hal.wr32 (slotPa + 4)  pktLen
    Hal.wr32 (slotPa + 8)  (wlanIdx.toUInt32 ||| ((bandIdx.toUInt32 &&& 0x3) <<< 16) ||| ((bssIdx.toUInt32 &&& 0xFF) <<< 24))
    Hal.wr32 (slotPa + 12) nowMs.toUInt32
    let newQCount := st.dlQCount + 1
    let newQMax := if newQCount > st.dlQMax then newQCount else st.dlQMax
    mcuStatsRef.set { st with
      dlFreeHead := newHead,
      dlFreeCount := newFree,
      dlMinFree := newMinFree,
      dlQTail := (tail + 1) &&& mask,
      dlQCount := newQCount,
      dlQMax := newQMax }
    if newFree < 256 then
      drainDlPaceQueueHw
    let replBuf ← DmaBuf.fromPa replPa
    return some replBuf

/-- Zero-copy Hardware 802.3 Encapsulation TX (`mt7996_mac_write_txwi_8023`, `HDR_FORMAT=0`,
    `MT_TXD3_HW_AMSDU`) for encrypted unicast bridged Ethernet frames on real silicon. -/
def txWifi8023 (isQemuVirt : Bool) (ethFrame : @& ByteArray) (wlanIdx : UInt16)
    (bandIdxOpt : Option UInt8 := none) (bssIdxOpt : Option UInt8 := none) : BaseIO Bool := do
  if isQemuVirt || wlanIdx == 0 || ethFrame.size < 14 || mtTxdSize + ethFrame.size > pktBufBytes.toNat then
    return false
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return false
  let st ← mcuStatsRef.get
  let bandIdx := bandIdxOpt.getD st.activeBand
  let bssIdx : UInt8 ← match bssIdxOpt with
    | some b => pure b
    | none =>
      let sl ← getBssSlot bandIdx
      pure (if sl.active then sl.bssIdx else 0)
  let dma := Hal.mintBpiDmaArena ()
  let txRingId   := txRingIdForBand bandIdx
  let txDescBase := txDescPaForBand bandIdx
  let txSlabBase := txSlabPaForBand bandIdx
  let idx := getDataTxIdx st bandIdx % Mt7996.dataTxRingEntries
  let nextIdx := (idx + 1) % Mt7996.dataTxRingEntries
  let dtxReg := wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x0C
  let mut dtxNow? ← Hal.probeRd32? dtxReg
  if dtxNow? == some nextIdx then
    drainRx2Hw wifiSt.bar0Pa dma
    for _ in [:64] do
      dtxNow? ← Hal.probeRd32? dtxReg
      if dtxNow? != some nextIdx then break
  if dtxNow? == some nextIdx then
    return false
  let stCur ← mcuStatsRef.get
  let tok : UInt16 := if stCur.mgmtTxToken < 2048 || stCur.mgmtTxToken >= 3072 then 2048 else stCur.mgmtTxToken
  let nextTok : UInt16 := if tok >= 3071 then 2048 else tok + 1
  let bufPa := txSlabBase + idx.toUInt64 * pktBufBytes
  let framePa := bufPa + 128
  let parseLen : UInt32 := (min 72 ethFrame.size).toUInt32
  let qIdx : UInt32 := 1
  let txd0 : UInt32 := ((mtTxdSize + ethFrame.size).toUInt32 &&& (0xFFFF : UInt32)) ||| (qIdx <<< 25)
  let ethType : UInt16 := ((ethFrame.get! 12).toUInt16 <<< 8) ||| (ethFrame.get! 13).toUInt16
  let isEth2 := ethType >= 0x0600
  let txd1 : UInt32 := (wlanIdx.toUInt32 &&& (0xFFF : UInt32)) ||| ((bandIdx.toUInt32 &&& 0x3) <<< 12) |||
    (if isEth2 then ((1 : UInt32) <<< 20) else (0 : UInt32))
  let txd2 : UInt32 := 0x00000028 -- Data (2<<4) | QoS Data (8)
  -- REM_TX_COUNT=15 | SW_POWER_MGMT(29) | PROTECT_FRAME(1) | MT_TXD3_HW_AMSDU(5)
  let txd3 : UInt32 := ((15 : UInt32) <<< 11) ||| ((1 : UInt32) <<< 29) |||
    ((1 : UInt32) <<< 1) ||| ((1 : UInt32) <<< 5)
  let txd5 : UInt32 :=
    if (stCur.txFrames &&& 0xFF) == 0 then (((1 : UInt32) <<< 10) ||| (0x43 : UInt32)) else 0
  let txd6 : UInt32 := ((1 : UInt32) <<< 2) ||| ((1 : UInt32) <<< 4) ||| ((1 : UInt32) <<< 28)
  Hal.wr32 (bufPa + 0x00) txd0
  Hal.wr32 (bufPa + 0x04) txd1
  Hal.wr32 (bufPa + 0x08) txd2
  Hal.wr32 (bufPa + 0x0C) txd3
  Hal.wr32 (bufPa + 0x10) 0
  Hal.wr32 (bufPa + 0x14) txd5
  Hal.wr32 (bufPa + 0x18) txd6
  Hal.wr32 (bufPa + 0x1C) 0
  -- Zero-alloc 44-byte `struct mt76_connac_fw_txp` written directly via 11 × `Hal.wr32`
  Hal.wr32 (bufPa + 32) ((0x0081 : UInt32) ||| (tok.toUInt32 <<< 16))
  Hal.wr32 (bufPa + 36) ((bssIdx.toUInt32 &&& (0xFF : UInt32)) |||
    ((wlanIdx.toUInt32 &&& (0xFF : UInt32)) <<< 8) |||
    ((wlanIdx.toUInt32 >>> 8) <<< 16) ||| ((1 : UInt32) <<< 24))
  Hal.wr32 (bufPa + 40) framePa.toUInt32
  Hal.wr32 (bufPa + 44) 0
  Hal.wr32 (bufPa + 48) 0
  Hal.wr32 (bufPa + 52) 0
  Hal.wr32 (bufPa + 56) 0
  Hal.wr32 (bufPa + 60) 0
  Hal.wr32 (bufPa + 64) (ethFrame.size.toUInt32 &&& (0xFFFF : UInt32))
  Hal.wr32 (bufPa + 68) 0
  Hal.wr32 (bufPa + 72) 0
  Hal.writeBytes framePa ethFrame 0 ethFrame.size.toUInt32
  let descPa := txDescBase + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) (((76 : UInt32) <<< 16) ||| ((1 : UInt32) <<< 14) ||| (parseLen &&& 0x3FFF))
  Hal.wr32 (descPa + 0x08) framePa.toUInt32
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dmb
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x08) nextIdx
  Hal.dmb
  mcuStatsRef.set (setTxCursor { stCur with txFrames := stCur.txFrames + 1, mgmtTxToken := nextTok }
    bandIdx nextIdx (getCachedDtxIdx stCur bandIdx) false 0 (getFirstPendingTxTick stCur bandIdx))
  return true

private def lponFrcrForBand (bar0Pa : UInt64) (bandIdx : UInt8) : BaseIO UInt32 :=
  if bandIdx == 2 then Mt7996.readL2Bar0 bar0Pa 0x830EB37C
  else if bandIdx == 1 then Mt7996.readL2Bar0 bar0Pa 0x820FB37C
  else Hal.probeRd32 (bar0Pa + 0x0002457C)

/-- Per-tick WFDMA0 maintenance (called ONCE per `WifiAp.pollWifiAndBridge` tick instead of 64×):
    drains `RX2` (`TX_FREE`), drains `RX0` (`RXQ_MCU_WM`), and sends periodic 100 ms Beacons. -/
def pollMaintenanceHw (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return ()
  let dma := Hal.mintBpiDmaArena ()
  -- 1. Drain completed `RX2` (`TX_FREE`) and feed queued DL pacing frames into MT7996
  drainDlPaceQueueHw
  let stPostRx2 ← mcuStatsRef.get
  if stPostRx2.dlPoolInit && stPostRx2.dlFreeCount < 256 then
    drainRx2Hw wifiSt.bar0Pa dma
  -- 2. Drain unsolicited WM MCU events on `RX0` (`RXQ_MCU_WM`, up to 16 slots, batched CRX_IDX)
  let st0Now ← mcuStatsRef.get
  let mut rx0Idx := st0Now.mcuRxIdx % Mt7996.wifiRingEntries
  let mut rx0Cnt : UInt64 := 0
  let mut rx0Moved := false
  let mut lastRx0Idx : UInt32 := rx0Idx
  let mut lastRx0Ev : UInt32 := 0
  for _ in [:16] do
    let d0 := dma.wifiRing + 0x8000 + rx0Idx.toUInt64 * Mt7996.wifiDescBytes
    let c0 ← Hal.rd32 (d0 + 0x04)
    if (c0 &&& ((1 : UInt32) <<< 31)) == 0 then break
    Hal.dmb
    let b0 := dma.wifiRing + mcuRxSlabOff + rx0Idx.toUInt64 * pktBufBytes
    let evLen := (c0 >>> 16) &&& 0x3FFF
    if !(← tryQueueNormalRxFromBufHw b0 (min evLen.toNat pktBufBytes.toNat)) then
      let eid ← Hal.rd8 (b0 + 36)
      let subEid ← Hal.rd8 (b0 + 38)
      lastRx0Ev := (eid.toUInt32 <<< 24) ||| (subEid.toUInt32 <<< 16) ||| (evLen &&& 0xFFFF)
      Mt7996.recordRx0Other eid.toUInt32
      if eid == 0x6E then
        parseAllStaInfoEventHw b0
    rx0Cnt := rx0Cnt + 1
    rx0Moved := true
    lastRx0Idx := rx0Idx
    Hal.wr32 (d0 + 0x00) b0.toUInt32
    Hal.wr32 (d0 + 0x04) (pktBufBytes.toUInt32 <<< 16)
    Hal.wr32 (d0 + 0x08) 0
    Hal.wr32 (d0 + 0x0C) 0
    rx0Idx := (rx0Idx + 1) % Mt7996.wifiRingEntries
  if rx0Moved then
    Hal.dmb
    Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + Mt7996.rxqMcuWm.toUInt64 * 0x10 + 0x08) lastRx0Idx
    Hal.dmb
  -- 2b. Also drain unsolicited events / rescued normal 802.11 Action frames on `RX1` (`RXQ_MCU_WA`, batched CRX_IDX)
  let mut rx1Idx := st0Now.mcuWaRxIdx % Mt7996.wifiRingEntries
  let mut rx1Moved := false
  let mut lastRx1Idx : UInt32 := rx1Idx
  for _ in [:16] do
    let d1 := dma.wifiRing + 0x9000 + rx1Idx.toUInt64 * Mt7996.wifiDescBytes
    let c1 ← Hal.rd32 (d1 + 0x04)
    if (c1 &&& ((1 : UInt32) <<< 31)) == 0 then break
    Hal.dmb
    let b1 := dma.wifiRing + mcuWaRxSlabOff + rx1Idx.toUInt64 * pktBufBytes
    let evLen1 := (c1 >>> 16) &&& 0x3FFF
    if !(← tryQueueNormalRxFromBufHw b1 (min evLen1.toNat pktBufBytes.toNat)) then
      let eid1 ← Hal.rd8 (b1 + 36)
      let subEid1 ← Hal.rd8 (b1 + 38)
      lastRx0Ev := (eid1.toUInt32 <<< 24) ||| (subEid1.toUInt32 <<< 16) ||| (evLen1 &&& 0xFFFF)
      Mt7996.recordRx0Other eid1.toUInt32
      if eid1 == 0x6E then
        parseAllStaInfoEventHw b1
    rx0Cnt := rx0Cnt + 1
    rx1Moved := true
    lastRx1Idx := rx1Idx
    Hal.wr32 (d1 + 0x00) b1.toUInt32
    Hal.wr32 (d1 + 0x04) (pktBufBytes.toUInt32 <<< 16)
    Hal.wr32 (d1 + 0x08) 0
    Hal.wr32 (d1 + 0x0C) 0
    rx1Idx := (rx1Idx + 1) % Mt7996.wifiRingEntries
  if rx1Moved then
    Hal.dmb
    Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + Mt7996.rxqMcuWa.toUInt64 * 0x10 + 0x08) lastRx1Idx
    Hal.dmb
  if rx0Cnt > 0 || rx1Moved then
    Mt7996.recordRx0Ev lastRx0Ev rx0Cnt
    let stNow ← mcuStatsRef.get
    mcuStatsRef.set { stNow with mcuRxIdx := rx0Idx, mcuWaRxIdx := rx1Idx }
  -- 3. Periodic 100 ms Beacon TX for all active BssSlots (falling back to activeBeaconRef)
  let now ← Hal.cntpct
  let freq ← Hal.cntfrq
  let interval : UInt64 := if freq >= 10 then freq / 10 else 1300000
  let slots ← bssSlotsRef.get
  let mut anySlotActive := false
  for i in [:slots.size] do
    let slot := slots[i]!
    if slot.active && slot.beacon.size >= 36 then
      anySlotActive := true
      if slot.lastBcnTick == 0 || now - slot.lastBcnTick >= interval then
        let seqVal : UInt16 := (slot.bcnSeqNum &&& 0xFFF) <<< 4
        let frcr ← lponFrcrForBand wifiSt.bar0Pa slot.bandIdx
        let mut bcnLive := slot.beacon
        bcnLive := bcnLive.set! 22 (seqVal &&& 0xFF).toUInt8
        bcnLive := bcnLive.set! 23 (seqVal >>> 8).toUInt8
        bcnLive := bcnLive.set! 24 (frcr &&& 0xFF).toUInt8
        bcnLive := bcnLive.set! 25 ((frcr >>> 8) &&& 0xFF).toUInt8
        bcnLive := bcnLive.set! 26 ((frcr >>> 16) &&& 0xFF).toUInt8
        bcnLive := bcnLive.set! 27 (frcr >>> 24).toUInt8
        setBssSlot { slot with lastBcnTick := now, bcnSeqNum := (slot.bcnSeqNum + 1) &&& 0xFFF }
        let stNow ← mcuStatsRef.get
        mcuStatsRef.set { stNow with lastBcnTick := now, bcnSeqNum := (stNow.bcnSeqNum + 1) &&& 0xFFF }
        let _ ← txWifi80211OnBand false slot.bandIdx bcnLive 0 true
  if !anySlotActive then
    let bcn ← activeBeaconRef.get
    if bcn.size >= 36 then
      let stNow ← mcuStatsRef.get
      if stNow.lastBcnTick == 0 || now - stNow.lastBcnTick >= interval then
        let seqVal : UInt16 := (stNow.bcnSeqNum &&& 0xFFF) <<< 4
        let frcr ← lponFrcrForBand wifiSt.bar0Pa stNow.activeBand
        let mut bcnLive := bcn
        bcnLive := bcnLive.set! 22 (seqVal &&& 0xFF).toUInt8
        bcnLive := bcnLive.set! 23 (seqVal >>> 8).toUInt8
        bcnLive := bcnLive.set! 24 (frcr &&& 0xFF).toUInt8
        bcnLive := bcnLive.set! 25 ((frcr >>> 8) &&& 0xFF).toUInt8
        bcnLive := bcnLive.set! 26 ((frcr >>> 16) &&& 0xFF).toUInt8
        bcnLive := bcnLive.set! 27 (frcr >>> 24).toUInt8
        mcuStatsRef.set { stNow with lastBcnTick := now, bcnSeqNum := (stNow.bcnSeqNum + 1) &&& 0xFFF }
        let _ ← txWifi80211 false bcnLive 0 true
  -- 4. Periodic ~1000 ms non-blocking `MCU_WM_UNI_CMD(ALL_STA_INFO, UNI_ALL_STA_TXRX_RATE=0)` query
  --    Use `seq = 0`, `opt = 0x06` (MCU_CMD_UNI | MCU_CMD_SET, no ACK) matching `mt7996_mcu_get_all_sta_info`.
  if wifiSt.apRunning then
    let now ← Hal.cntpct
    let freq ← Hal.cntfrq
    let rateInterval : UInt64 := if freq >= 1 then freq else 13000000
    let stR ← mcuStatsRef.get
    if stR.lastStaRateTick == 0 || now - stR.lastStaRateTick >= rateInterval then
      let reqPay := ByteArray.mk #[0, 0, 0, 0, 0x00, 0x00, 0x04, 0x00]
      let pkt := encodeUniMcuCmd mcuUniAllStaInfo 0 reqPay mcuS2dH2n 0x06
      let idx := stR.mcuWaTxIdx % Mt7996.wifiRingEntries
      let bufPa := dma.wifiRing + mcuTxSlabOff + (idx % 32).toUInt64 * pktBufBytes
      Hal.writeBytes bufPa pkt 0 pkt.size.toUInt32
      let descPa := dma.wifiRing + 0x4000 + idx.toUInt64 * Mt7996.wifiDescBytes
      Hal.wr32 (descPa + 0x00) bufPa.toUInt32
      Hal.wr32 (descPa + 0x04) ((pkt.size.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30))
      Hal.wr32 (descPa + 0x08) 0
      Hal.wr32 (descPa + 0x0C) 0
      Hal.dmb
      let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
      Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0TxBaseOff + Mt7996.txqMcuWa.toUInt64 * 0x10 + 0x08) nextIdx
      Hal.dmb
      mcuStatsRef.set { stR with mcuWaTxIdx := nextIdx, lastStaRateTick := now }

/-- Zero-copy real-silicon `RXQ_BAND0` (ring 4) / `RXQ_BAND2` (ring 5) poll: parses Connac3 `MT_RXD`
    directly from non-cacheable DMA RAM and returns `(framePa, frameLen, descIdx, isHwAmsdu, isHdrTrans, rxBand)`
    where `rxBand = MT_RXD1_NORMAL_BAND_IDX` (`bits [28:27]`) distinguishes Band 0 vs Band 1 on `RXQ_BAND0`.
    Caller MUST call `rxReleasePaOnRing isBand2 idx` (and batch `rxFlushCrxOnRing` at end of burst). -/
def rxWifi80211PaOnRing (isBand2 : Bool) : BaseIO (Option (UInt64 × UInt32 × UInt32 × Bool × Bool × UInt8)) := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return none
  let st ← mcuStatsRef.get
  let dma := Hal.mintBpiDmaArena ()
  let idx := getDataRxIdx st isBand2 % Mt7996.wifiRingEntries
  let rxRingId := if isBand2 then Mt7996.rxqBand2 else Mt7996.rxqBand0
  let descOff  := if isBand2 then (0xB000 : UInt64) else 0xA000
  let bufOff   := if isBand2 then dataRxBand2SlabOff else dataRxSlabOff
  let descPa := dma.wifiRing + descOff + idx.toUInt64 * Mt7996.wifiDescBytes
  let ctrl ← Hal.rd32 (descPa + 0x04)
  if (ctrl &&& ((1 : UInt32) <<< 31)) == 0 then return none
  Hal.dmb
  let isLast := (ctrl &&& ((1 : UInt32) <<< 30)) != 0 -- LS0 = BIT(30)
  let rawBufPa ← Hal.rd32 (descPa + 0x00)
  let bufPa : UInt64 := if rawBufPa != 0 then rawBufPa.toUInt64
    else dma.wifiRing + bufOff + idx.toUInt64 * pktBufBytes
  if getInRxFrag st isBand2 || !isLast then
    -- Skip multi-segment (>2048B) RX4/RX5 continuation descriptors cleanly until LS0 == 1
    Hal.wr32 (descPa + 0x00) bufPa.toUInt32
    Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
    Hal.wr32 (descPa + 0x08) 0
    Hal.wr32 (descPa + 0x0C) 0
    Hal.dmb
    Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + rxRingId.toUInt64 * 0x10 + 0x08) idx
    let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
    mcuStatsRef.set (setRxCursor st isBand2 nextIdx (!isLast))
    return none
  let pktLen := ((ctrl >>> 16) &&& 0x3FFF).toNat
  let capped := min pktLen pktBufBytes.toNat
  let r4w0 ← Hal.rd32 bufPa
  let r4w1 ← Hal.rd32 (bufPa + 4)
  let r4w2 ← Hal.rd32 (bufPa + 8)
  if (idx &&& 0x3F) == 0 then
    let r4w3 ← Hal.rd32 (bufPa + 12)
    Mt7996.recordRx4NextCtrl ctrl
    Mt7996.recordRx4Hdr r4w0 r4w1 r4w2 r4w3
  if (r4w1 &&& (0xFFF : UInt32)) != (0xFFF : UInt32) then
    Mt7996.recordRxAmpdu ((r4w2 &&& ((1 : UInt32) <<< 30)) == 0)
  let rawPktType := (r4w0 >>> 27) &&& 0x1F
  let swType := (r4w0 >>> 16) &&& 0xFFFF
  let pktType := if rawPktType != 2 && (swType &&& 0x380F) == 0x3801 then 2 else rawPktType
  if pktType == 0 then
    -- PKT_TYPE_TXS (`MT_TXS_HDR_SIZE = 16 B`, 48 B per TXS entry)
    parseTxsBufHw bufPa capped
    Hal.wr32 (descPa + 0x00) bufPa.toUInt32
    Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
    Hal.wr32 (descPa + 0x08) 0
    Hal.wr32 (descPa + 0x0C) 0
    Hal.dmb
    Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + rxRingId.toUInt64 * 0x10 + 0x08) idx
    let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
    mcuStatsRef.set (setRxCursor st isBand2 nextIdx false)
    return none
  let isHdrTrans := (r4w2 &&& ((1 : UInt32) <<< 7)) != 0 -- MT_RXD2_NORMAL_HDR_TRANS = BIT(7)
  let hdrTransErr := isHdrTrans &&
    (((r4w2 &&& ((1 : UInt32) <<< 25)) != 0) || ((r4w1 &&& ((1 : UInt32) <<< 23)) != 0))
  let minFrameLen : Nat := if isHdrTrans then 14 else 24
  if capped < mtRxdSize + minFrameLen || pktType != 2 || hdrTransErr then
    -- Non-NORMAL / malformed / HDR_TRANS_ERROR: record drop telemetry, recycle immediately and advance
    Mt7996.recordR4Drop r4w0 r4w1
    Hal.wr32 (descPa + 0x00) bufPa.toUInt32
    Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
    Hal.wr32 (descPa + 0x08) 0
    Hal.wr32 (descPa + 0x0C) 0
    Hal.dmb
    Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + rxRingId.toUInt64 * 0x10 + 0x08) idx
    let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
    mcuStatsRef.set (setRxCursor st isBand2 nextIdx false)
    return none
  let rxByteCnt := (r4w0 &&& 0xFFFF).toNat
  let endPos := if rxByteCnt >= mtRxdSize + minFrameLen && rxByteCnt <= capped then rxByteCnt else capped
  let g4 := if (r4w1 &&& ((1 : UInt32) <<< 19)) != 0 then 16 else 0
  let g1 := if (r4w1 &&& ((1 : UInt32) <<< 16)) != 0 then 16 else 0
  let g2 := if (r4w1 &&& ((1 : UInt32) <<< 17)) != 0 then 16 else 0
  let g3 := if (r4w1 &&& ((1 : UInt32) <<< 18)) != 0 then 16 else 0
  let g5 := if g3 != 0 && (r4w1 &&& ((1 : UInt32) <<< 20)) != 0 then 96 else 0
  if g2 != 0 && mtRxdSize + g4 + g1 + 4 <= capped then
    let rxTs ← Hal.rd32 (bufPa + (mtRxdSize + g4 + g1).toUInt64)
    Mt7996.recordRxPpdu rxTs
  let r4w4 ← Hal.rd32 (bufPa + 16)
  let isHwAmsdu := (r4w4 &&& (0x3 : UInt32)) != 0
  let removePad := ((r4w2 >>> 13) &&& 0x7).toNat
  let start := mtRxdSize + g4 + g1 + g2 + g3 + g5 + 2 * removePad
  if start + minFrameLen > endPos then
    Mt7996.recordR4Drop r4w0 r4w1
    Hal.wr32 (descPa + 0x00) bufPa.toUInt32
    Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
    Hal.wr32 (descPa + 0x08) 0
    Hal.wr32 (descPa + 0x0C) 0
    Hal.dmb
    Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + rxRingId.toUInt64 * 0x10 + 0x08) idx
    let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
    mcuStatsRef.set (setRxCursor st isBand2 nextIdx false)
    return none
  let rxBand : UInt8 := ((r4w1 >>> 27) &&& 0x3).toUInt8
  return some (bufPa + start.toUInt64, (endPos - start).toUInt32, idx, isHwAmsdu, isHdrTrans, rxBand)

/-- Captures immutable burst context for zero-alloc `rxWifi80211PaAt` polling:
    returns `(ready, bar0Pa, wifiRingPa, startIdx, startInFrag, lastRxTs)`. -/
def getRxBurstCtx (isBand2 : Bool) : BaseIO (Bool × UInt64 × UInt64 × UInt32 × Bool × UInt32) := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then
    return (false, 0, 0, 0, false, 0)
  let st ← mcuStatsRef.get
  let dma := Hal.mintBpiDmaArena ()
  return (true, wifiSt.bar0Pa, dma.wifiRing, getDataRxIdx st isBand2 % Mt7996.wifiRingEntries,
    getInRxFrag st isBand2, wifiSt.lastRxTs)

/-- Commits RX ring cursor once per burst (zero per-packet `mcuStatsRef.set`!). -/
def commitRxBurst (isBand2 : Bool) (nextIdx : UInt32) (inFrag : Bool) : BaseIO Unit := do
  let st ← mcuStatsRef.get
  mcuStatsRef.set (setRxCursor st isBand2 (nextIdx % Mt7996.wifiRingEntries) inFrag)

/-- Pure-scalar RX descriptor record (10 scalar fields <= 16; `Option WifiRxDesc` unboxes with 0 heap allocs!). -/
structure WifiRxDesc where
  framePa     : UInt64
  frameLen    : UInt32
  descIdx     : UInt32
  isHwAmsdu   : Bool
  isHdrTrans  : Bool
  rxBand      : UInt8
  isAmpduFlag : Bool
  hasAmpdu    : Bool
  rxTs        : UInt32
  nextIdx     : UInt32
  deriving Inhabited

/-- Zero-alloc real-silicon `RXQ_BAND0`/`RXQ_BAND2` descriptor pop at caller-cached cursor `idx`:
    performs ZERO `mcuStatsRef.set` and ZERO `wifi7StateRef.set` on the normal fast path!
    Returns unboxed `some WifiRxDesc` or `none`. -/
def rxWifi80211PaAt (bar0Pa wifiRingPa : UInt64) (isBand2 : Bool)
    (idx : UInt32) (inFrag : Bool)
    : BaseIO (Option WifiRxDesc) := do
  let rxRingId := if isBand2 then Mt7996.rxqBand2 else Mt7996.rxqBand0
  let descOff  := if isBand2 then (0xB000 : UInt64) else 0xA000
  let bufOff   := if isBand2 then dataRxBand2SlabOff else dataRxSlabOff
  let idxM := idx % Mt7996.wifiRingEntries
  let descPa := wifiRingPa + descOff + idxM.toUInt64 * Mt7996.wifiDescBytes
  let ctrl ← Hal.rd32 (descPa + 0x04)
  if (ctrl &&& ((1 : UInt32) <<< 31)) == 0 then return none
  Hal.dmb
  let isLast := (ctrl &&& ((1 : UInt32) <<< 30)) != 0
  let rawBufPa ← Hal.rd32 (descPa + 0x00)
  let bufPa : UInt64 := if rawBufPa != 0 then rawBufPa.toUInt64
    else wifiRingPa + bufOff + idxM.toUInt64 * pktBufBytes
  let recycleSlow (fragNext : Bool) : BaseIO Unit := do
    Hal.wr32 (descPa + 0x00) bufPa.toUInt32
    Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
    Hal.wr32 (descPa + 0x08) 0
    Hal.wr32 (descPa + 0x0C) 0
    Hal.dmb
    Hal.wr32 (bar0Pa + Mt7996.wfdma0RxBaseOff + rxRingId.toUInt64 * 0x10 + 0x08) idxM
    let st ← mcuStatsRef.get
    mcuStatsRef.set (setRxCursor st isBand2 ((idxM + 1) % Mt7996.wifiRingEntries) fragNext)
  if inFrag || !isLast then
    recycleSlow (!isLast)
    return none
  let pktLen := ((ctrl >>> 16) &&& 0x3FFF).toNat
  let capped := min pktLen pktBufBytes.toNat
  let r4w0 ← Hal.rd32 bufPa
  let r4w1 ← Hal.rd32 (bufPa + 4)
  let r4w2 ← Hal.rd32 (bufPa + 8)
  if (idxM &&& 0x3F) == 0 then
    let r4w3 ← Hal.rd32 (bufPa + 12)
    Mt7996.recordRx4NextCtrl ctrl
    Mt7996.recordRx4Hdr r4w0 r4w1 r4w2 r4w3
  let hasAmpdu := (r4w1 &&& (0xFFF : UInt32)) != (0xFFF : UInt32)
  let isAmpduFlag := hasAmpdu && ((r4w2 &&& ((1 : UInt32) <<< 30)) == 0)
  let rawPktType := (r4w0 >>> 27) &&& 0x1F
  let swType := (r4w0 >>> 16) &&& 0xFFFF
  let pktType := if rawPktType != 2 && (swType &&& 0x380F) == 0x3801 then 2 else rawPktType
  if pktType == 0 then
    parseTxsBufHw bufPa capped
    recycleSlow false
    return none
  let isHdrTrans := (r4w2 &&& ((1 : UInt32) <<< 7)) != 0
  let hdrTransErr := isHdrTrans &&
    (((r4w2 &&& ((1 : UInt32) <<< 25)) != 0) || ((r4w1 &&& ((1 : UInt32) <<< 23)) != 0))
  let minFrameLen : Nat := if isHdrTrans then 14 else 24
  if capped < mtRxdSize + minFrameLen || pktType != 2 || hdrTransErr then
    Mt7996.recordR4Drop r4w0 r4w1
    recycleSlow false
    return none
  let rxByteCnt := (r4w0 &&& 0xFFFF).toNat
  let endPos := if rxByteCnt >= mtRxdSize + minFrameLen && rxByteCnt <= capped then rxByteCnt else capped
  let g4 := if (r4w1 &&& ((1 : UInt32) <<< 19)) != 0 then 16 else 0
  let g1 := if (r4w1 &&& ((1 : UInt32) <<< 16)) != 0 then 16 else 0
  let g2 := if (r4w1 &&& ((1 : UInt32) <<< 17)) != 0 then 16 else 0
  let g3 := if (r4w1 &&& ((1 : UInt32) <<< 18)) != 0 then 16 else 0
  let g5 := if g3 != 0 && (r4w1 &&& ((1 : UInt32) <<< 20)) != 0 then 96 else 0
  let rxTs : UInt32 ← if g2 != 0 && mtRxdSize + g4 + g1 + 4 <= capped then
    Hal.rd32 (bufPa + (mtRxdSize + g4 + g1).toUInt64)
  else pure 0
  let r4w4 ← Hal.rd32 (bufPa + 16)
  let isHwAmsdu := (r4w4 &&& (0x3 : UInt32)) != 0
  let removePad := ((r4w2 >>> 13) &&& 0x7).toNat
  let start := mtRxdSize + g4 + g1 + g2 + g3 + g5 + 2 * removePad
  if start + minFrameLen > endPos then
    Mt7996.recordR4Drop r4w0 r4w1
    recycleSlow false
    return none
  let rxBand : UInt8 := ((r4w1 >>> 27) &&& 0x3).toUInt8
  let nextIdx := (idxM + 1) % Mt7996.wifiRingEntries
  return some {
    framePa     := bufPa + start.toUInt64
    frameLen    := (endPos - start).toUInt32
    descIdx     := idxM
    isHwAmsdu   := isHwAmsdu
    isHdrTrans  := isHdrTrans
    rxBand      := rxBand
    isAmpduFlag := isAmpduFlag
    hasAmpdu    := hasAmpdu
    rxTs        := rxTs
    nextIdx     := nextIdx
  }

/-- Zero-copy real-silicon `RXQ_BAND0`/`RXQ_BAND2` poll for `bandIdx` (backwards-compatible 5-tuple). -/
def rxWifi80211PaOnBand (bandIdx : UInt8) : BaseIO (Option (UInt64 × UInt32 × UInt32 × Bool × Bool)) := do
  match ← rxWifi80211PaOnRing (bandIdx == 2) with
  | some (pa, len, idx, amsdu, hdrT, _) => return some (pa, len, idx, amsdu, hdrT)
  | none => return none

/-- Zero-copy real-silicon `RXQ_BAND0`/`RXQ_BAND2` poll for the active band. -/
def rxWifi80211Pa : BaseIO (Option (UInt64 × UInt32 × UInt32 × Bool × Bool)) := do
  let st ← mcuStatsRef.get
  rxWifi80211PaOnBand st.activeBand

/-- Recycles one `RXQ_BAND0` (ring 4) or `RXQ_BAND2` (ring 5) descriptor back to hardware (preserving
    its dynamic buffer PA if previously swapped) and advances that ring's cursor (batched CRX). -/
def rxReleasePaOnRing (isBand2 : Bool) (idx : UInt32) : BaseIO Unit := do
  let stCur ← mcuStatsRef.get
  let dma := Hal.mintBpiDmaArena ()
  let descOff := if isBand2 then (0xB000 : UInt64) else 0xA000
  let bufOff  := if isBand2 then dataRxBand2SlabOff else dataRxSlabOff
  let descPa := dma.wifiRing + descOff + idx.toUInt64 * Mt7996.wifiDescBytes
  let rawBufPa ← Hal.rd32 (descPa + 0x00)
  let bufPa : UInt64 := if rawBufPa != 0 then rawBufPa.toUInt64
    else dma.wifiRing + bufOff + idx.toUInt64 * pktBufBytes
  Hal.wr64 (descPa + 0x00) ((bufPa &&& (0xFFFFFFFF : UInt64)) ||| ((pktBufBytes <<< 16) <<< 32))
  Hal.wr64 (descPa + 0x08) 0
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  mcuStatsRef.set (setRxCursor { stCur with rxFrames := stCur.rxFrames + 1 } isBand2 nextIdx false)

/-- Recycles one descriptor on the active band's RX ring. -/
def rxReleasePa (idx : UInt32) : BaseIO Unit := do
  let stCur ← mcuStatsRef.get
  rxReleasePaOnRing (stCur.activeBand == 2) idx

/-- Recycles one `RXQ_BAND0` / `RXQ_BAND2` descriptor with a replacement NC DMA buffer `newBufPa`
    (zero-copy UL handoff: previous RX buffer is now owned by `MtkEth` QDMA TX until reclaimed). -/
def rxReleasePaWithBufOnRing (isBand2 : Bool) (idx : UInt32) (newBufPa : UInt64) : BaseIO Unit := do
  let stCur ← mcuStatsRef.get
  let dma := Hal.mintBpiDmaArena ()
  let descOff := if isBand2 then (0xB000 : UInt64) else 0xA000
  let bufOff  := if isBand2 then dataRxBand2SlabOff else dataRxSlabOff
  let descPa := dma.wifiRing + descOff + idx.toUInt64 * Mt7996.wifiDescBytes
  let bufPa : UInt64 := if newBufPa != 0 then newBufPa
    else dma.wifiRing + bufOff + idx.toUInt64 * pktBufBytes
  Hal.wr64 (descPa + 0x00) ((bufPa &&& (0xFFFFFFFF : UInt64)) ||| ((pktBufBytes <<< 16) <<< 32))
  Hal.wr64 (descPa + 0x08) 0
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  mcuStatsRef.set (setRxCursor { stCur with rxFrames := stCur.rxFrames + 1 } isBand2 nextIdx false)

/-- Recycles one descriptor with a replacement buffer on the active band's RX ring. -/
def rxReleasePaWithBuf (idx : UInt32) (newBufPa : UInt64) : BaseIO Unit := do
  let stCur ← mcuStatsRef.get
  rxReleasePaWithBufOnRing (stCur.activeBand == 2) idx newBufPa

/-- Linearly consumes a replacement `@* DmaBuf` onto `RX4`/`RX5`. -/
@[inline] def rxReleaseDmaOnRing (isBand2 : Bool) (idx : UInt32) (replBuf : @* DmaBuf) : BaseIO Unit :=
  rxReleasePaWithBufOnRing isBand2 idx (DmaBuf.intoPa replBuf)

/-- Pure-air Wi-Fi 7 DL blaster (`MT7996 TXQ_BAND0/1/2 -> STA`) using pre-staged static NC DMA frames
    in `apBenchBufPa` (zero Ethernet involvement, zero payload copies, zero heap allocs, WA token-paced).
    Caps in-flight WA tokens at `512` (2× max 256-MPDU A-MPDU, well below 2,047 token wrap)
    so MT7996 WA firmware can never experience duplicate active token collisions.
    Returns `(elapsedMs, sentPkts, wireBytes, txFreeOkDelta, txFreeErrDelta)`. -/
def benchWifiTxZeroCopy (isQemuVirt : Bool) (wlanIdx : UInt16) (frames : @& Array ByteArray)
    (durationMs : UInt64) (bandIdxOpt : Option UInt8 := none)
    (bssIdxOpt : Option UInt8 := none) : BaseIO (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  if isQemuVirt then
    return (durationMs, 1000, 1514000, 1000, 0)
  let wifiSt0 ← Mt7996.getState
  if !wifiSt0.initialized || wifiSt0.bar0Pa == 0 || wlanIdx == 0 || frames.size == 0 then
    return (0, 0, 0, 0, 0)
  let nFrames : Nat := min 4 frames.size
  let nFramesU64 : UInt64 := nFrames.toUInt64
  let pktLen : UInt32 := (min frames[0]!.size (pktBufBytes.toNat - 128)).toUInt32
  for i in [:nFrames] do
    let f := frames[i]!
    let len := min f.size (pktBufBytes.toNat - 128)
    Hal.writeBytes (apBenchBufPa + i.toUInt64 * pktBufBytes) f 0 len.toUInt32
  Hal.dmb
  flushTxDoorbell
  let dma := Hal.mintBpiDmaArena ()
  -- Drain any prior in-flight DL tokens before starting
  for _ in [:8] do
    drainRx2Hw wifiSt0.bar0Pa dma
  let wifiStStart ← Mt7996.getState
  let ok0 := wifiStStart.txFreeOk
  let err0 := wifiStStart.txFreeErr
  let done0 := ok0 + err0
  let st0 ← mcuStatsRef.get
  let bandIdx := bandIdxOpt.getD st0.activeBand
  let bssIdx : UInt8 ← match bssIdxOpt with
    | some b => pure b
    | none =>
      let sl ← getBssSlot bandIdx
      pure (if sl.active then sl.bssIdx else 0)
  let txRingId := txRingIdForBand bandIdx
  let txDescBase := txDescPaForBand bandIdx
  let txSlabBase := txSlabPaForBand bandIdx
  let bar0Pa := wifiSt0.bar0Pa
  let ctxReg := bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x08
  let dtxReg := bar0Pa + Mt7996.wfdma0TxBaseOff + txRingId.toUInt64 * 0x10 + 0x0C
  let mut cachedDtx : UInt32 := (← Hal.probeRd32? dtxReg).getD (getCachedDtxIdx st0 bandIdx)
  let mut idx : UInt32 := getDataTxIdx st0 bandIdx % Mt7996.dataTxRingEntries
  let mut tok : UInt16 := if st0.txToken == 0 || st0.txToken >= 2048 then 1 else st0.txToken
  let txd1Base : UInt32 := (wlanIdx.toUInt32 &&& (0xFFF : UInt32)) ||| ((bandIdx.toUInt32 &&& 0x3) <<< 12) |||
    ((1 : UInt32) <<< 20)
  let txd2 : UInt32 := 0x00000028
  let txd3 : UInt32 := ((15 : UInt32) <<< 11) ||| ((1 : UInt32) <<< 29) |||
    ((1 : UInt32) <<< 1) ||| ((1 : UInt32) <<< 5)
  let txd6 : UInt32 := ((1 : UInt32) <<< 2) ||| ((1 : UInt32) <<< 4) ||| ((1 : UInt32) <<< 28)
  let txpW1 : UInt32 := (bssIdx.toUInt32 &&& (0xFF : UInt32)) |||
    (((wlanIdx.toUInt32 &&& (0xFF : UInt32)) <<< 8) |||
    ((wlanIdx.toUInt32 >>> 8) <<< 16) ||| ((1 : UInt32) <<< 24))
  let parseLen : UInt32 := if pktLen < 72 then pktLen else 72
  let startMs ← Hal.timeMs
  let endMs := startMs + durationMs
  let mut sent : UInt64 := 0
  let mut wireB : UInt64 := 0
  let mut unKicked : UInt32 := 0
  let mut spins : UInt32 := 0
  let mut running : Bool := true
  while running do
    let nextIdx := (idx + 1) % Mt7996.dataTxRingEntries
    let wifiCur ← Mt7996.getState
    let txDone := (wifiCur.txFreeOk + wifiCur.txFreeErr) - done0
    let inFlight := if sent >= txDone then sent - txDone else 0
    if nextIdx == cachedDtx || inFlight >= 512 then
      if unKicked > 0 then
        Hal.dmb
        Hal.wr32 ctxReg idx
        unKicked := 0
      drainRx2Hw bar0Pa dma
      if let some dtxNow ← Hal.probeRd32? dtxReg then
        cachedDtx := dtxNow
      spins := spins + 1
      if (spins &&& 0x3F) == 0 then
        MtkWdt.petWdt false
        if (← Hal.timeMs) >= endMs then
          running := false
    else
      let oldTokPa ← Hal.rd32 (dlTokBufPa + tok.toUInt64 * 4)
      if oldTokPa != 0 then
        let stDl ← mcuStatsRef.get
        if stDl.dlPoolInit && stDl.dlFreeCount < dlPoolCount then
          let dlTail := stDl.dlFreeTail &&& (dlPoolCount - 1)
          Hal.wr32 (dlFreeRingPa + dlTail.toUInt64 * 4) oldTokPa
          mcuStatsRef.set { stDl with
            dlFreeTail := (dlTail + 1) &&& (dlPoolCount - 1),
            dlFreeCount := stDl.dlFreeCount + 1 }
        Hal.wr32 (dlTokBufPa + tok.toUInt64 * 4) 0
      let slot : UInt64 := sent % nFramesU64
      let framePa : UInt64 := apBenchBufPa + slot * pktBufBytes
      let bufPa : UInt64 := txSlabBase + idx.toUInt64 * pktBufBytes
      let txd0 : UInt32 := ((mtTxdSize.toUInt32 + pktLen) &&& (0xFFFF : UInt32)) ||| ((1 : UInt32) <<< 25)
      let txd5 : UInt32 := if (sent &&& 0xFF) == 0 then (((1 : UInt32) <<< 10) ||| (0x43 : UInt32)) else 0
      Hal.wr32 (bufPa + 0x00) txd0
      Hal.wr32 (bufPa + 0x04) txd1Base
      Hal.wr32 (bufPa + 0x08) txd2
      Hal.wr32 (bufPa + 0x0C) txd3
      Hal.wr32 (bufPa + 0x10) 0
      Hal.wr32 (bufPa + 0x14) txd5
      Hal.wr32 (bufPa + 0x18) txd6
      Hal.wr32 (bufPa + 0x1C) 0
      Hal.wr32 (bufPa + 32) ((0x0081 : UInt32) ||| (tok.toUInt32 <<< 16))
      Hal.wr32 (bufPa + 36) txpW1
      Hal.wr32 (bufPa + 40) framePa.toUInt32
      Hal.wr32 (bufPa + 44) 0
      Hal.wr32 (bufPa + 48) 0
      Hal.wr32 (bufPa + 52) 0
      Hal.wr32 (bufPa + 56) 0
      Hal.wr32 (bufPa + 60) 0
      Hal.wr32 (bufPa + 64) (pktLen &&& (0xFFFF : UInt32))
      Hal.wr32 (bufPa + 68) 0
      Hal.wr32 (bufPa + 72) 0
      let descPa := txDescBase + idx.toUInt64 * Mt7996.wifiDescBytes
      Hal.wr32 (descPa + 0x00) bufPa.toUInt32
      Hal.wr32 (descPa + 0x04) (((76 : UInt32) <<< 16) ||| ((1 : UInt32) <<< 14) ||| (parseLen &&& 0x3FFF))
      Hal.wr32 (descPa + 0x08) framePa.toUInt32
      Hal.wr32 (descPa + 0x0C) 0
      idx := nextIdx
      tok := if tok >= 2047 then 1 else tok + 1
      sent := sent + 1
      wireB := wireB + pktLen.toUInt64
      unKicked := unKicked + 1
      if unKicked >= 32 then
        Hal.dmb
        Hal.wr32 ctxReg idx
        unKicked := 0
        drainRx2Hw bar0Pa dma
        if (sent &&& 0xFF) == 0 then
          MtkWdt.petWdt false
          if (← Hal.timeMs) >= endMs then
            running := false
  Hal.dmb
  Hal.wr32 ctxReg idx
  Hal.dmb
  let elMs := (← Hal.timeMs) - startMs
  let stEnd ← mcuStatsRef.get
  mcuStatsRef.set (setTxCursor { stEnd with txFrames := stEnd.txFrames + sent, txToken := tok }
    bandIdx idx cachedDtx false 0 (getFirstPendingTxTick stEnd bandIdx))
  -- Post-drain RX2 briefly (up to 25 ms) so final in-flight TX_FREE completions land
  let drainUntil := (← Hal.timeMs) + 25
  while (← Hal.timeMs) < drainUntil do
    drainRx2Hw wifiSt0.bar0Pa dma
  let wifiStEnd ← Mt7996.getState
  return (elMs, sent, wireB, wifiStEnd.txFreeOk - ok0, wifiStEnd.txFreeErr - err0)

/-- Flushes batched `RXQ_BAND0` (ring 4) / `RXQ_BAND2` (ring 5) `CRX_IDX` doorbell once after draining a burst. -/
def rxFlushCrxOnRing (isBand2 : Bool) (lastIdx : UInt32) : BaseIO Unit := do
  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return ()
  let rxRingId := if isBand2 then Mt7996.rxqBand2 else Mt7996.rxqBand0
  Hal.dmb
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + rxRingId.toUInt64 * 0x10 + 0x08) lastIdx
  Hal.dmb

/-- Flushes batched `CRX_IDX` doorbell for the active band's RX ring. -/
def rxFlushCrx (lastIdx : UInt32) : BaseIO Unit := do
  let st ← mcuStatsRef.get
  rxFlushCrxOnRing (st.activeBand == 2) lastIdx

/-- Non-blocking poll of WFDMA0 `RXQ_BAND0`/`RXQ_BAND2`: strips the 32-byte Connac3 `MT_RXD` header
    and returns the raw 802.11 frame if available (or drains QEMU loopback RX queue). -/
def rxWifi80211 (isQemuVirt : Bool) : BaseIO (Option ByteArray) := do
  let st ← mcuStatsRef.get
  let isBand2 := st.activeBand == 2
  if isQemuVirt then
    let q ← qemuRxQRef.get
    if q.size == 0 then return none
    let head := q[0]!
    let mut rest := Array.emptyWithCapacity (q.size - 1)
    for i in [1:q.size] do rest := rest.push q[i]!
    qemuRxQRef.set rest
    match stripDataRxd head with
    | some frame =>
      let nextIdx := (getDataRxIdx st isBand2 + 1) % Mt7996.wifiRingEntries
      mcuStatsRef.set (setRxCursor { st with rxFrames := st.rxFrames + 1 } isBand2 nextIdx false)
      return some frame
    | none => return none

  let wifiSt ← Mt7996.getState
  if !wifiSt.initialized || wifiSt.bar0Pa == 0 then return none
  let dma := Hal.mintBpiDmaArena ()
  let idx := getDataRxIdx st isBand2 % Mt7996.wifiRingEntries
  let rxRingId := if isBand2 then Mt7996.rxqBand2 else Mt7996.rxqBand0
  let descOff  := if isBand2 then (0xB000 : UInt64) else 0xA000
  let bufOff   := if isBand2 then dataRxBand2SlabOff else dataRxSlabOff
  let descPa := dma.wifiRing + descOff + idx.toUInt64 * Mt7996.wifiDescBytes
  Hal.dcacheCivac descPa 16
  Hal.dmb
  let ctrl ← Hal.rd32 (descPa + 0x04)
  Mt7996.recordRx4NextCtrl ctrl
  -- DDONE = BIT(31)
  if (ctrl &&& ((1 : UInt32) <<< 31)) == 0 then return none
  let pktLen := ((ctrl >>> 16) &&& 0x3FFF).toNat
  let rawBufPa ← Hal.rd32 (descPa + 0x00)
  let bufPa : UInt64 := if rawBufPa != 0 then rawBufPa.toUInt64
    else dma.wifiRing + bufOff + idx.toUInt64 * pktBufBytes
  let capped := min pktLen pktBufBytes.toNat
  let invLen := min pktBufBytes (max 64 (((capped.toUInt64 + 63) / 64) * 64))
  Hal.dcacheCivac bufPa invLen
  Hal.dmb
  let r4w0 ← Hal.rd32 bufPa
  let r4w1 ← Hal.rd32 (bufPa + 4)
  let r4w2 ← Hal.rd32 (bufPa + 8)
  let r4w3 ← Hal.rd32 (bufPa + 12)
  Mt7996.recordRx4Hdr r4w0 r4w1 r4w2 r4w3
  if (r4w1 &&& (0xFFF : UInt32)) != (0xFFF : UInt32) then
    Mt7996.recordRxAmpdu ((r4w2 &&& ((1 : UInt32) <<< 30)) == 0)
  let raw ← Hal.readBytes bufPa capped.toUInt32
  -- Recycle descriptor back to hardware (DDONE=0, SDL0=2048) and advance RX CIDX
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) (pktBufBytes.toUInt32 <<< 16)
  Hal.wr32 (descPa + 0x08) 0
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dcacheCivac descPa 16
  Hal.dmb
  Hal.wr32 (wifiSt.bar0Pa + Mt7996.wfdma0RxBaseOff + rxRingId.toUInt64 * 0x10 + 0x08) idx
  Hal.dmb
  let nextIdx := (idx + 1) % Mt7996.wifiRingEntries
  let stCur ← mcuStatsRef.get
  match stripDataRxd raw with
  | some frame =>
    mcuStatsRef.set (setRxCursor { stCur with rxFrames := stCur.rxFrames + 1 } isBand2 nextIdx false)
    return some frame
  | none =>
    mcuStatsRef.set (setRxCursor stCur isBand2 nextIdx false)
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
  let gtkOk  ← mcuInstallKey true 0 1 ptk16 true true

  -- Inspect first queued MCU command (WSYS_CONFIG WM): txd[1]==0x00004000 (Connac3 HDR_FORMAT_CMD), cid==0x0B at +34, pkt_type==0xA0 at +37
  let hdrOk ← match ← popQemuMcuCmd with
    | some pkt => pure (pkt.size == mcuUniTxdSize + 12 && pkt.get! 5 == 0x40 && pkt.get! 6 == 0x00 && pkt.get! 34 == 0x0B && pkt.get! 37 == mcuPktId)
    | none => pure false
  -- Verify GTK `mcuInstallKey` exact byte offsets: `sta_req_hdr` wlan_idx=1087 (0x3F @ +49, is_tlv_append=1 @ +52, hi=0x04 @ +54),
  -- `STA_REC_KEY_V2` (0x11 @ +56), len=104 (+58), add=0 (+60), cipher_id=5 (MCU_CIPHER_AES_CCMP @ +67), cipher_len=48 (+68)
  let mut keyLayoutOk := false
  for _ in [:8] do
    match ← popQemuMcuCmd with
    | none => break
    | some pkt =>
      if pkt.size == mcuUniTxdSize + 112 && pkt.get! 49 == 0x3F && pkt.get! 52 == 1 &&
         pkt.get! 54 == 0x04 && pkt.get! 56 == 0x11 && pkt.get! 58 == 104 &&
         pkt.get! 60 == 0 && pkt.get! 67 == 5 && pkt.get! 68 == 48 then
        keyLayoutOk := true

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

  -- 3. Verify Connac3 RXD with exact live silicon header (`0x1410009c 0x800f0fff 0x60008c0f`:
  --    PKT_TYPE_NORMAL=2, len=156, GROUP_1..4 (+64B), remove_pad=4 (+8B) => hdr_gap=104, 52B 802.11 frame)
  let mut gPkt := ByteArray.emptyWithCapacity 156
  gPkt := pushU32Le gPkt 0x1410009C -- PKT_TYPE_NORMAL(2), rx_byte_cnt=156
  gPkt := pushU32Le gPkt 0x800F0FFF -- GROUP_1|2|3|4 (+64B), WLAN_IDX=0xFFF
  gPkt := pushU32Le gPkt 0x60008C0F -- remove_pad=4 (+8B)
  gPkt := pushZeros gPkt (104 - 12)
  gPkt := gPkt.push 0xB0 -- Auth Req FC0 at exact offset 104!
  for _ in [:51] do gPkt := gPkt.push 0x11
  let rxdGroupOk := match stripDataRxd gPkt with
    | some f => f.size == 52 && f.get! 0 == 0xB0
    | none => false

  -- 4. Verify TX18/19/21 (1,024-entry) and RX4 (256-entry) ring index wraparound -> 3
  let mut wrapOk := true
  for _ in [:(Mt7996.dataTxRingEntries.toNat + 2)] do
    let tOk ← txWifi80211 true sample80211 1 false
    let _ ← popQemuTxFrame
    injectQemuRxFrame sample80211
    let rOpt ← rxWifi80211 true
    wrapOk := wrapOk && tOk && rOpt.isSome
  let stats ← getStats
  let statsOk := stats.ringsReady && stats.mcuCmdCount >= 5 && stats.keyInstalls >= 1 &&
    stats.lastChannel == 6 && getDataTxIdx stats 0 == 3 && getDataRxIdx stats false == 3 && wrapOk && rxdGroupOk &&
    Mt7996.dataTxRingEntries == 1024 &&
    txDescPaForBand 2 == Mt7996.txBand2DescPa &&
    Mt7996.txBand2DescPa + Mt7996.dataTxRingEntries.toUInt64 * Mt7996.wifiDescBytes <= Mt7996.dataTxSlabPa &&
    Mt7996.dataTxSlabPa + Mt7996.dataTxRingEntries.toUInt64 * pktBufBytes <= 0x55000000 &&
    (0x55A00800 : UInt64) <= txBand0SlabPa &&
    txBand0SlabPa + Mt7996.dataTxRingEntries.toUInt64 * pktBufBytes <= txBand1SlabPa &&
    txBand1SlabPa + Mt7996.dataTxRingEntries.toUInt64 * pktBufBytes <= 0x56000000 &&
    bmcWlanIdxForBss 0 == 1087 && bmcWlanIdxForBss 1 == 1086 && bmcWlanIdxForBss 2 == 1085

  -- 5. Verify 6 GHz Band 2 channel switch (160 MHz bwCode=3, 320 MHz bwCode=7)
  resetQemuQueues
  let ch6g160Ok ← mcuChannelSwitch true 2 37 160 true
  let pkt6g160Ok ← match ← popQemuMcuCmd with
    | some pkt => pure (pkt.size == mcuUniTxdSize + 80 && pkt.get! 56 == 37 && pkt.get! 57 == 47 && pkt.get! 58 == 3 && pkt.get! 62 == 2 && pkt.get! 66 == 2)
    | none => pure false
  let ch6g320Ok ← mcuChannelSwitch true 2 37 320 true
  let pkt6g320Ok ← match ← popQemuMcuCmd with
    | some pkt => pure (pkt.size == mcuUniTxdSize + 80 && pkt.get! 56 == 37 && pkt.get! 57 == 31 && pkt.get! 58 == 7 && pkt.get! 62 == 2 && pkt.get! 66 == 2)
    | none => pure false
  let b6gOk := ch6g160Ok && pkt6g160Ok && ch6g320Ok && pkt6g320Ok && bwMhzToCode 320 == 7
  -- Restore Band 0 state for subsequent tests & verify 4,096-buffer DL pool + pacing ring conservation
  let _ ← mcuChannelSwitch true 0 6 20 false
  let dlFree0 ← getDlFreeCount
  -- Simulate 1 in-flight token in dlTokBufPa and 1 queued entry in dlPaceQPa; verify initDlPoolOnce reclaims both cleanly
  let stDl ← mcuStatsRef.get
  let maskDl := dlPoolCount - 1
  let popPa1 ← Hal.rd32 (dlFreeRingPa + (stDl.dlFreeHead &&& maskDl).toUInt64 * 4)
  let popPa2 ← Hal.rd32 (dlFreeRingPa + ((stDl.dlFreeHead + 1) &&& maskDl).toUInt64 * 4)
  Hal.wr32 (dlTokBufPa + 7 * 4) popPa1
  Hal.wr32 (dlPaceQPa + 0) popPa2
  mcuStatsRef.set { stDl with
    dlFreeHead := (stDl.dlFreeHead + 2) &&& maskDl,
    dlFreeCount := stDl.dlFreeCount - 2,
    dlQHead := 0, dlQTail := 1, dlQCount := 1 }
  initDlPoolOnce
  let stDlAfter ← mcuStatsRef.get
  let tokCleared ← Hal.rd32 (dlTokBufPa + 7 * 4)
  let qCleared ← Hal.rd32 (dlPaceQPa + 0)
  let dlPoolOk := dlPoolCount == 4096 &&
    dlPoolBufsBase + dlPoolCount.toUInt64 * pktBufBytes <= dlFreeRingPa &&
    dlFreeRingPa + dlPoolCount.toUInt64 * 4 <= dlTokBufPa &&
    dlTokBufPa + 2048 * 4 <= dlPaceQPa &&
    dlPaceQPa + dlPoolCount.toUInt64 * 16 <= 0x56000000 &&
    dlFree0 == dlPoolCount && stDlAfter.dlFreeCount == dlPoolCount &&
    stDlAfter.dlQCount == 0 && tokCleared == 0 && qCleared == 0
  resetQemuQueues

  -- 6. Verify 3 concurrent BssSlot entries remain disjoint
  let bssid0 := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x00]
  let bssid1 := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x01]
  let bssid2 := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x02]
  setBssSlot { active := true, bssIdx := 0, bandIdx := 0, bssid := bssid0, channel := 6,  bwMhz := 20,  is6g := false, beacon := ByteArray.mk (Array.replicate 40 0x20) }
  setBssSlot { active := true, bssIdx := 1, bandIdx := 1, bssid := bssid1, channel := 36, bwMhz := 160, is6g := false, beacon := ByteArray.mk (Array.replicate 40 0x50) }
  setBssSlot { active := true, bssIdx := 2, bandIdx := 2, bssid := bssid2, channel := 37, bwMhz := 160, is6g := true,  beacon := ByteArray.mk (Array.replicate 40 0x60) }
  let txBand1Ok ← txWifi80211OnBand true 1 sample80211 1 false
  let _ ← popQemuTxFrame
  let s0 ← getBssSlot 0
  let s1 ← getBssSlot 1
  let s2 ← getBssSlot 2
  clearBssSlot 1
  let s0After ← getBssSlot 0
  let s1After ← getBssSlot 1
  let s2After ← getBssSlot 2
  clearBssSlot 0
  clearBssSlot 2
  let slotsOk := txBand1Ok &&
    s0.active && s0.bssIdx == 0 && s0.bandIdx == 0 && s0.channel == 6 && s0.bwMhz == 20 && !s0.is6g &&
    s0.bssid.get! 5 == 0x00 && s0.beacon.get! 0 == 0x20 &&
    s1.active && s1.bssIdx == 1 && s1.bandIdx == 1 && s1.channel == 36 && s1.bwMhz == 160 && !s1.is6g &&
    s1.bssid.get! 5 == 0x01 && s1.beacon.get! 0 == 0x50 &&
    s2.active && s2.bssIdx == 2 && s2.bandIdx == 2 && s2.channel == 37 && s2.bwMhz == 160 && s2.is6g &&
    s2.bssid.get! 5 == 0x02 && s2.beacon.get! 0 == 0x60 &&
    s0After.active && !s1After.active && s2After.active
  resetQemuQueues

  -- 7. Verify STA_REC_BF (0x04, 48B), STA_REC_BFEE (0x14, 8B), tlvNum, mcuSetRtsThresh, and mcuApplyRegPower
  resetQemuQueues
  -- 7a. Legacy non-BF client on 2.4G must NOT emit STA_REC_BF or STA_REC_BFEE (tlvNum = 6)
  let legacyCaps : StaPhyCaps := { hasHt := true, hasVht := false, hasHe := false, hasEht := false, maxNss := 1 }
  let legOk ← mcuStaRecUpdate true 2 2 staMac 0 true (some 0) legacyCaps
  let legPktOk ← match ← popQemuMcuCmd with
    | some pkt =>
      let tlvNum := (pkt.get! 50).toUInt16 ||| ((pkt.get! 51).toUInt16 <<< 8)
      -- At offset 100 (right after HDRT) must be STA_REC_HT (0x09), NOT STA_REC_BF (0x04)
      pure (tlvNum == 6 && pkt.get! 100 == 0x09 && pkt.get! 101 == 0x00)
    | none => pure false
  let _ ← popQemuMcuCmd -- STA_REC_RA

  -- 7b. EHT 320 MHz 6 GHz SU Beamformee + SU Beamformer (2SS, STS 320MHz=3, trig SU+MU, HE snd_dim=1 -> fbIdentity=1)
  setBssSlot { active := true, bssIdx := 2, bandIdx := 2, bssid := bssid2, channel := 37, bwMhz := 320, is6g := true, ehtEn := true }
  let ehtCaps : StaPhyCaps := {
    hasHt := true, hasVht := true, hasHe := true, hasEht := true,
    maxNss := 2, heBw80 := true, heBw160 := true, ehtBw320 := true,
    hePhyCap := ByteArray.mk #[0x0C, 0x20, 0x4E, 0x92, 0x6D, 0x41, 0x2C, 0xD4, 0x11, 0x8C, 0x00],
    ehtSuBfee := true,
    ehtPhyCap := ByteArray.mk #[0xE1, 0x6D, 0x12, 0x60, 0x00, 0x00, 0x00, 0x00]
  }
  -- ehtPhyCap: [0]=0xE1 (BFER=0x20|BFEE=0x40|sts80_lsb=1), [1]=0x6D (sts80_hi=1 -> sts80=3, sts160=3, sts320=3), [3]=0x60 (trigSu|trigMu)
  let ehtStaOk ← mcuStaRecUpdate true 3 3 staMac 2 true (some 2) ehtCaps
  let ehtPktOk ← match ← popQemuMcuCmd with
    | some pkt =>
      let tlvNum := (pkt.get! 50).toUInt16 ||| ((pkt.get! 51).toUInt16 <<< 8)
      pure (tlvNum == 13 &&
        pkt.get! 100 == 0x04 && pkt.get! 101 == 0x00 && pkt.get! 102 == 48 && pkt.get! 103 == 0x00 &&
        pkt.get! 107 == 1 && pkt.get! 108 == 1 && pkt.get! 109 == 0x49 && pkt.get! 111 == 0x49 &&
        pkt.get! 112 == mtPhyTypeEhtMu && pkt.get! 113 == 1 && pkt.get! 114 == 2 && pkt.get! 115 == 4 &&
        pkt.get! 117 == 4 && pkt.get! 130 == mt7996IbfTimeout && pkt.get! 131 == 4 &&
        pkt.get! 132 == 1 && pkt.get! 133 == 2 &&
        pkt.get! 134 == 0x20 && pkt.get! 135 == 0x10 && pkt.get! 138 == 1 && pkt.get! 139 == 1 &&
        pkt.get! 148 == 0x14 && pkt.get! 149 == 0x00 && pkt.get! 150 == 8 && pkt.get! 151 == 0x00 &&
        pkt.get! 152 == 1 && pkt.get! 153 == 0)
    | none => pure false
  let _ ← popQemuMcuCmd -- STA_REC_RA

  -- 7c. HE 160 MHz 5 GHz SU Beamformee (no BFER) -> tlvNum = 10, tx_mode = 8, bw = 3
  setBssSlot { active := true, bssIdx := 1, bandIdx := 1, bssid := bssid1, channel := 36, bwMhz := 160, is6g := false, ehtEn := true }
  let heCaps : StaPhyCaps := {
    hasHt := true, hasVht := true, hasHe := true, hasEht := false,
    maxNss := 2, heBw80 := true, heBw160 := true,
    hePhyCap := ByteArray.mk #[0x0C, 0x20, 0x4E, 0x12, 0x6D, 0x52, 0x24, 0xD4, 0x11, 0x8C, 0x00],
    heSuBfee := true, heBfeeSts80 := 3, heBfeeSts160 := 3
  }
  let heStaOk ← mcuStaRecUpdate true 4 4 staMac 1 true (some 1) heCaps
  let hePktOk ← match ← popQemuMcuCmd with
    | some pkt =>
      let tlvNum := (pkt.get! 50).toUInt16 ||| ((pkt.get! 51).toUInt16 <<< 8)
      pure (tlvNum == 10 &&
        pkt.get! 100 == 0x04 && pkt.get! 102 == 48 &&
        pkt.get! 112 == mtPhyTypeHeSu && pkt.get! 113 == 1 && pkt.get! 114 == 2 && pkt.get! 115 == 3 &&
        pkt.get! 134 == 2 && pkt.get! 135 == 1 && pkt.get! 138 == 1 && pkt.get! 139 == 0 &&
        pkt.get! 148 == 0x09) -- next TLV is STA_REC_HT (no BFEE)
    | none => pure false
  let _ ← popQemuMcuCmd -- STA_REC_RA

  -- 7d. VHT 80 MHz 5 GHz SU Beamformee -> tlvNum = 8, tx_mode = 4, bw = 2
  let vhtCaps : StaPhyCaps := {
    hasHt := true, hasVht := true, hasHe := false, hasEht := false,
    maxNss := 2, heBw80 := true, heBw160 := false, vhtCapVal := 0x038011B2, vhtSuBfee := true, vhtBfeeSts := 3
  }
  let vhtStaOk ← mcuStaRecUpdate true 5 5 staMac 1 true (some 1) vhtCaps
  let vhtPktOk ← match ← popQemuMcuCmd with
    | some pkt =>
      let tlvNum := (pkt.get! 50).toUInt16 ||| ((pkt.get! 51).toUInt16 <<< 8)
      pure (tlvNum == 8 &&
        pkt.get! 100 == 0x04 && pkt.get! 102 == 48 &&
        pkt.get! 112 == mtPhyTypeVht && pkt.get! 113 == 1 && pkt.get! 114 == 2 && pkt.get! 115 == 2 &&
        pkt.get! 148 == 0x09)
    | none => pure false
  let _ ← popQemuMcuCmd -- STA_REC_RA
  clearBssSlot 1
  clearBssSlot 2

  -- 7e. mcuSetRtsThresh default (2347, 2) and mcuApplyRegPower (US 2.4/5/6G & EU/RU)
  let rtsOk ← mcuSetRtsThresh true 1
  let rtsPktOk ← match ← popQemuMcuCmd with
    | some pkt =>
      pure (pkt.size == 64 && pkt.get! 48 == 1 && pkt.get! 52 == 0x08 && pkt.get! 54 == 12 &&
        pkt.get! 56 == 0x2B && pkt.get! 57 == 0x09 && pkt.get! 60 == 2)
    | none => pure false
  let checkReg (band regCode expPwr : UInt8) (skuEn : Bool) : BaseIO Bool := do
    let okCmd ← mcuApplyRegPower true band regCode skuEn
    let skuOk ← match ← popQemuMcuCmd with
      | some pkt => pure (pkt.size == mcuUniTxdSize + 505 && pkt.get! 52 == 4 && pkt.get! 56 == 4 && pkt.get! 58 == band && pkt.get! 59 == expPwr && pkt.get! 475 == expPwr)
      | none => pure false
    let ctlOk ← match ← popQemuMcuCmd with
      | some pkt => pure (pkt.size == mcuUniTxdSize + 12 && pkt.get! 52 == 0 && pkt.get! 57 == (if skuEn then 1 else 0) && pkt.get! 58 == band)
      | none => pure false
    return okCmd && skuOk && ctlOk
  let rpUs0 ← checkReg 0 0 52 false
  let rpUs1 ← checkReg 1 0 52 true
  let rpUs2 ← checkReg 2 0 26 false -- FCC LPI 6 GHz 20MHz-safe flat cap
  let rpEu0 ← checkReg 0 1 40 false
  let rpEu1 ← checkReg 1 1 46 false
  let rpRu2 ← checkReg 2 2 46 true
  let bfRtsPwrOk := legOk && legPktOk && ehtStaOk && ehtPktOk && heStaOk && hePktOk &&
    vhtStaOk && vhtPktOk && rtsOk && rtsPktOk && rpUs0 && rpUs1 && rpUs2 && rpEu0 && rpEu1 && rpRu2
  resetQemuQueues

  let ok := ringOk && devOk && chOk && bssOk && staOk && keyOk && gtkOk && keyLayoutOk && hdrOk && txOk && popTxOk && rxOk && statsOk && b6gOk && dlPoolOk && slotsOk && bfRtsPwrOk
  Console.puts scratchBase "BPI-R4 Mt7996Mcu  : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end Mt7996Mcu

end SiloEl2
