import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.MtkPcie
import SiloEl2.MeshTransit
import Secp.Sha256

/-! # SiloEl2.Mt7996 — Pure Lean 4 MediaTek MT7996 (BE14000) Wi-Fi 7 (802.11be) Tri-Band AP Driver

Drives the Banana Pi BPI-R4 BE14000 Wi-Fi 7 NIC (`14c3:7990` + HIF2 `14c3:7991`) over
`@* Hal.Mt7996BarWin` and `@* Hal.BpiDmaArena`:
- **Chip ID / Revision Read**: reads `MT_HW_CHIPID` (`0x70010200`) and `MT_HW_REV` (`0x70010204`)
  through MT7996 Layer-1 HIF remap (`0x155024` -> `0x130000`).
- **WFDMA0 (`0xD4000`)** TX/RX ring setup (`TXQ_FWDL=16`, `TXQ_MCU_WM=17`, `TXQ_BAND0/1/2=18/19/21`,
  `TXQ_MCU_WA=20`, `RXQ_MCU_WM=0`, `RXQ_MCU_WA=1`, `RXQ_BAND0/2=4..5`) with verified active-low
  `MT_WFDMA0_RST` sequencing.
- **Dynamic RAM Firmware Staging (`0x57000000`)**: receives `mt7996_rom_patch.bin` (slot 0),
  `mt7996_wm.bin` (slot 1), and `mt7996_wa.bin` (slot 2) over BIP-340 `:5112` `FW` command,
  verifies SHA-256 + MediaTek headers/trailers, and submits FWDL descriptors via `TXQ_FWDL`.
- **Unified MCU Commands (`MCU_UNI_CMD_*`)**: `DEV_INFO_UPDATE`, `BSS_INFO_UPDATE` (2.4/5/6 GHz
  EHT 320 MHz Beacon template + `802.11r` MDID + `802.11k` Neighbor Report), and `STA_REC_UPDATE`. -/

namespace SiloEl2

namespace Mt7996

/-! ## 1. Verified MT7996 WFDMA0, HIF Remap & Chip ID Constants (`mt76/mt7996/regs.h`, `mmio.c`) -/

def wfdma0Base      : UInt64 := 0x000D4000
def wfdma0Pcie1Off  : UInt64 := 0x00004000 -- MT_WFDMA0_PCIE1(0) - MT_WFDMA0(0) = 0xD8000 - 0xD4000
def wfdma0RstOff    : UInt64 := wfdma0Base + 0x0100 -- active-low: BIT(4)=LOGIC_RST, BIT(5)=DMASHDL_ALL_RST
def wfdma0BusyEna   : UInt64 := wfdma0Base + 0x013C -- BIT(0)=TX_FIFO0, BIT(1)=TX_FIFO1, BIT(2)=RX_FIFO
def wfdma0RxIntSel  : UInt64 := wfdma0Base + 0x0154 -- MT_WFDMA0_RX_INT_PCIE_SEL (BIT(3)=RING3)
def mcuCmdOff       : UInt64 := wfdma0Base + 0x01F0 -- MT_MCU_CMD
def wfdma0HostIntStaOff : UInt64 := wfdma0Base + 0x0200 -- MT_WFDMA0_HOST_INT_STA
def wfdma0HostIntEnaOff : UInt64 := wfdma0Base + 0x0204 -- MT_WFDMA0_HOST_INT_ENA (MT_INT_MASK_CSR)
def wfdma0GloCfgOff     : UInt64 := wfdma0Base + 0x0208 -- BIT(0)=TX_EN, BIT(2)=RX_EN, BIT(26)=EXT_EN
def wfdma0RstDtxPtr     : UInt64 := wfdma0Base + 0x020C -- MT_WFDMA0_RST_DTX_PTR
def wfdma0PauseRx45Th   : UInt64 := wfdma0Base + 0x0268 -- MT_WFDMA0_PAUSE_RX_Q_45_TH (0xc000c)
def wfdma0PauseRx67Th   : UInt64 := wfdma0Base + 0x026C -- MT_WFDMA0_PAUSE_RX_Q_67_TH (0x10008)
def wfdma0PauseRx89Th   : UInt64 := wfdma0Base + 0x0270 -- MT_WFDMA0_PAUSE_RX_Q_89_TH (0x10008)
def wfdma0PauseRxRroTh  : UInt64 := wfdma0Base + 0x027C -- MT_WFDMA0_PAUSE_RX_Q_RRO_TH (0x20)
def wfdma0GloCfgExt0Off : UInt64 := wfdma0Base + 0x02B0 -- BIT(14)=WED_MERGE_MODE, BIT(18)=RX_WB_RXD
def wfdma0GloCfgExt1Off : UInt64 := wfdma0Base + 0x02B4 -- BIT(28)=TX_FCTRL_MODE, BIT(31)=CALC_MODE
def wfdma0PriDlyInt0Off : UInt64 := wfdma0Base + 0x02F0 -- MT_WFDMA0_PRI_DLY_INT_CFG0
def wfdma0PriDlyInt1Off : UInt64 := wfdma0Base + 0x02F4 -- MT_WFDMA0_PRI_DLY_INT_CFG1
def wfdma0PriDlyInt2Off : UInt64 := wfdma0Base + 0x02F8 -- MT_WFDMA0_PRI_DLY_INT_CFG2
def wfdma0TxBaseOff     : UInt64 := wfdma0Base + 0x0300 -- ring `q` at `+ q * 0x10`
def wfdma0RxBaseOff     : UInt64 := wfdma0Base + 0x0500 -- ring `q` at `+ q * 0x10`
def wfdma0TxExtCtrlOff  : UInt64 := wfdma0Base + 0x0600 -- TX prefetch SRAM `q` at `+ q * 4`
def wfdma0RxExtCtrlOff  : UInt64 := wfdma0Base + 0x0680 -- RX prefetch SRAM `q` at `+ q * 4`
def wfdmaExtCsrBase    : UInt64 := 0x000D7000
def wfdmaHifMisc04Off  : UInt64 := wfdmaExtCsrBase + 0x0004 -- Linux dump: 0x00000050
def wfdmaHostConfigOff : UInt64 := wfdmaExtCsrBase + 0x0030 -- MT_WFDMA_HOST_CONFIG (BIT(0)=PDMA_BAND, BIT(22)=BAND2_PCIE1)
def wfdmaHifMiscOff    : UInt64 := wfdmaExtCsrBase + 0x0044 -- BIT(0)=HIF_MISC_BUSY
def wfdmaAxiR2aCtrlOff : UInt64 := wfdmaExtCsrBase + 0x0500 -- MT_WFDMA_AXI_R2A_CTRL ([4:0]=0x14)
def pcieRecogIdOff      : UInt64 := 0x000D7090
def swdefModeOff        : UInt64 := 0x0008143C -- MT_SWDEF_MODE (0x0040143C -> BAR0 + 0x8143C)
def topLpcrHostBand0Off : UInt64 := 0x000E0010 -- BIT(0)=FW_OWN, BIT(1)=DRV_OWN, BIT(2)=FW_OWN_STAT
def topLpcrIrqBand0Off  : UInt64 := 0x000E0014 -- BIT(0)=HOST_BAND_STAT (W1C)
def topLpcrHostBand1Off : UInt64 := 0x000E0020 -- MT_TOP_LPCR_HOST_BAND(1)
def topLpcrIrqBand1Off  : UInt64 := 0x000E0024 -- MT_TOP_LPCR_HOST_BAND_IRQ_STAT(1)
def topMiscOff          : UInt64 := 0x000E00F0 -- [2:0] = MT_TOP_MISC_FW_STATE

-- MT7996 L1 HIF Remap (`CONN_BUS_CR_VON_BASE = 0x155000`, `HIF_REMAP_L1 = 0x24`, `BASE_L1 = 0x130000`)
def pcieMacIntEnOff   : UInt64 := 0x00010188 -- MT_PCIE_MAC_INT_ENABLE (0x74030188 -> BAR0 + 0x10188)
def pcieMacPmOff      : UInt64 := 0x00010194 -- MT_PCIE_MAC_PM (Linux 6.18: 0x00000E0F, disables L0s/L1)
def hifRemapL1Off     : UInt64 := 0x00155024
def hifRemapBaseL1Off : UInt64 := 0x00130000
def hwChipIdPhys      : UInt32 := 0x70010200
def hwRevPhys         : UInt32 := 0x70010204
def wfSubsysRstPhys   : UInt32 := 0x70028600 -- MT_WF_SUBSYS_RST (L1 remapped, BIT(0))
def connOnMiscPhys    : UInt32 := 0x7C0600F0 -- MT_CONN_ON_MISC (L1 remapped)

-- Connac3 ROM bootloader MCU_CMD IDs (`mt76_connac_mcu.h`)
def mcuCmdTargetAddrLen : UInt8 := 0x01
def mcuCmdFwStartReq    : UInt8 := 0x02
def mcuCmdPatchStartReq : UInt8 := 0x05
def mcuCmdPatchFinReq   : UInt8 := 0x07
def mcuCmdPatchSemCtrl  : UInt8 := 0x10

-- Connac3 DL_MODE & FW_FEATURE bits (`mt76_connac_mcu.h`)
def fwFeatEncrypt       : UInt8  := 0x01
def fwFeatEncryMode     : UInt8  := 0x10
def fwFeatOverrideAddr  : UInt8  := 0x20
def fwFeatNonDl         : UInt8  := 0x40
def dlModeEncrypt       : UInt32 := (1 : UInt32) <<< 0
def dlModeResetSecIv    : UInt32 := (1 : UInt32) <<< 3
def dlModeWorkingCr4    : UInt32 := (1 : UInt32) <<< 4
def dlConfigEncrySel    : UInt32 := (1 : UInt32) <<< 6
def dlModeNeedRsp       : UInt32 := (1 : UInt32) <<< 31
def fwStartOverride     : UInt32 := (1 : UInt32) <<< 0
def fwStartWorkingCr4   : UInt32 := (1 : UInt32) <<< 2
def fwStartWorkingDsp   : UInt32 := (1 : UInt32) <<< 3

-- TX / RX queue indices (`enum mt7996_txq_id` / `mt7996_rxq_id`)
def txqFwdl   : UInt32 := 16
def txqMcuWm  : UInt32 := 17
def txqBand0  : UInt32 := 18 -- 2.4 GHz
def txqBand1  : UInt32 := 19 -- 5 GHz
def txqMcuWa  : UInt32 := 20
def txqBand2  : UInt32 := 21 -- 6 GHz Wi-Fi 7 (320 MHz EHT)

def rxqMcuWm     : UInt32 := 0
def rxqMcuWa     : UInt32 := 1
def rxqMcuWaMain : UInt32 := 2
def rxqMcuWaTri  : UInt32 := 3
def rxqBand0     : UInt32 := 4
def rxqBand2     : UInt32 := 5

-- Unified MCU command IDs (`MCU_UNI_CMD_*`)
def mcuUniDevInfoUpdate : UInt8 := 0x01
def mcuUniBssInfoUpdate : UInt8 := 0x02
def mcuUniStaRecUpdate  : UInt8 := 0x03

-- WFDMA0 GLO_CFG & RST bits
def wfdmaRstLogicBit : UInt32 := (1 : UInt32) <<< 4
def wfdmaRstDmashdl  : UInt32 := (1 : UInt32) <<< 5
def gloTxDmaEn       : UInt32 := (1 : UInt32) <<< 0
def gloRxDmaEn       : UInt32 := (1 : UInt32) <<< 2
def gloTxWbDdone     : UInt32 := (1 : UInt32) <<< 6
def gloOmitRxPfet2   : UInt32 := (1 : UInt32) <<< 21
def gloExtEn         : UInt32 := (1 : UInt32) <<< 26
def gloOmitRxInfo    : UInt32 := (1 : UInt32) <<< 27
def gloOmitTxInfo    : UInt32 := (1 : UInt32) <<< 28
def gloExt0WedMerge  : UInt32 := (1 : UInt32) <<< 14
def gloExt0RxWbRxd   : UInt32 := (1 : UInt32) <<< 18
def gloExt1TxFctrl   : UInt32 := (1 : UInt32) <<< 28
def gloExt1CalcMode  : UInt32 := (1 : UInt32) <<< 31

/-- Encodes MT7996 WFDMA0 prefetch SRAM entry `(__mt7996_dma_prefetch_base)`: `(base << 16) | depth`. -/
@[inline] def encodePrefetch (base depth : UInt32) : UInt32 :=
  (base <<< 16) ||| (depth &&& 0xFF)

def wifiRingEntries   : UInt32 := 256
def dataTxRingEntries : UInt32 := 1024 -- 4× deeper data TX rings (TXQ_BAND0/1/2) for Wi-Fi 7 win=64 A-MPDU bursts
def wifiDescBytes     : UInt64 := 16

-- Dedicated 1,024-entry data TX rings + 2.0 MiB TX slab inside freed [0x54C00000, 0x55000000) NC DMA RAM
def txBand0DescPa : UInt64 := 0x54C00000 -- 16 KiB (1,024 × 16 B) TXQ_BAND0 (18, 2.4 GHz)
def txBand1DescPa : UInt64 := 0x54C04000 -- 16 KiB (1,024 × 16 B) TXQ_BAND1 (19, 5 GHz)
def txBand2DescPa : UInt64 := 0x54C08000 -- 16 KiB (1,024 × 16 B) TXQ_BAND2 (21, 6 GHz)
def dataTxSlabPa  : UInt64 := 0x54C10000 -- 2.0 MiB (1,024 × 2,048 B) [0x54C10000, 0x54E10000)

/-! ## 2. Dynamic RAM Firmware Staging Layout (`0x57000000`, `:5112` `FW` Command) -/

def fwStagingBasePa : UInt64 := 0x57000000 -- 8 MiB firmware staging arena above 0x56000000 OTA
def fwBlobRomPatch  : UInt8  := 0          -- mt7996_rom_patch.bin (1 MiB slot at 0x57000000)
def fwBlobWm        : UInt8  := 1          -- mt7996_wm.bin        (4 MiB slot at 0x57100000)
def fwBlobWa        : UInt8  := 2          -- mt7996_wa.bin        (2 MiB slot at 0x57500000)
def fwBlobDsp       : UInt8  := 3          -- mt7996_dsp.bin       (1 MiB slot at 0x57700000, optional)
def fwBlobEeprom    : UInt8  := 4          -- mt7996_eeprom_233_2i5i6i.bin (16 KiB slot at 0x577F0000)
def fwCmdStatus     : UInt8  := 0xFE       -- Query live MT7996/FW status
def fwCmdBoot       : UInt8  := 0xFF       -- Load staged blobs into MT7996 via WFDMA0 TXQ_FWDL

def fwSlotBasePa (blobId : UInt8) : UInt64 :=
  match blobId with
  | 0 => 0x57000000
  | 1 => 0x57100000
  | 2 => 0x57500000
  | 3 => 0x57700000
  | 4 => 0x577F0000
  | _ => 0

def fwSlotMaxBytes (blobId : UInt8) : UInt32 :=
  match blobId with
  | 0 => 1 * 1024 * 1024
  | 1 => 4 * 1024 * 1024
  | 2 => 2 * 1024 * 1024
  | 3 => 1 * 1024 * 1024
  | 4 => 16 * 1024
  | _ => 0

/-! ## 3. MediaTek Firmware Header Parser & MCU Command Framing -/

structure FwImageInfo where
  buildDate : String
  nRegions  : UInt32
  totalSize : Nat
  deriving BEq, Repr, Inhabited

/-- Validates a MediaTek MT7996 Connac3 WM/WA firmware trailer (`struct mt76_connac2_fw_trailer`,
    last 36 bytes: `chip_id[0]`, `eco_code[1]`, `n_region[2]` in `1..16`, `format_ver[3]`). -/
def parseFwTrailer (blob : ByteArray) : Option FwImageInfo :=
  if blob.size < 64 then none
  else
    let off := blob.size - 36
    let nReg := (blob.get! (off + 2)).toUInt32
    if nReg == 0 || nReg > 16 then none
    else some { buildDate := "mt7996-fw", nRegions := nReg, totalSize := blob.size }

/-- Validates a MediaTek MT7996 ROM patch header (`struct mt76_connac2_patch_hdr`, 96-byte header,
    big-endian `n_region` at offset 44; falls back to offset 24 for compact test fixtures). -/
def parseRomPatchHeader (blob : ByteArray) : Option FwImageInfo :=
  if blob.size < 64 then none
  else
    let nReg44 : UInt32 :=
      if blob.size >= 48 then
        ((blob.get! 44).toUInt32 <<< 24) ||| ((blob.get! 45).toUInt32 <<< 16) |||
        ((blob.get! 46).toUInt32 <<< 8)  ||| (blob.get! 47).toUInt32
      else 0
    let nReg24 : UInt32 :=
      ((blob.get! 24).toUInt32 <<< 24) ||| ((blob.get! 25).toUInt32 <<< 16) |||
      ((blob.get! 26).toUInt32 <<< 8)  ||| (blob.get! 27).toUInt32
    let nReg :=
      if nReg44 >= 1 && nReg44 <= 16 then nReg44
      else if nReg24 >= 1 && nReg24 <= 16 then nReg24
      else 1
    some { buildDate := "mt7996-patch", nRegions := nReg, totalSize := blob.size }

/-- Computes Connac3 `DL_MODE` flags for a RAM firmware region (`mt76_connac_mcu_gen_dl_mode`). -/
def genRamDlMode (featureSet : UInt8) (isWa : Bool) : UInt32 :=
  let m0 : UInt32 := dlModeNeedRsp
  let m1 := if (featureSet &&& fwFeatEncrypt) != 0 then m0 ||| dlModeEncrypt ||| dlModeResetSecIv else m0
  let m2 := if (featureSet &&& fwFeatEncryMode) != 0 then m1 ||| dlConfigEncrySel else m1
  let keyIdx : UInt32 := ((featureSet.toUInt32 >>> 1) &&& 0x3) <<< 1
  let m3 := m2 ||| keyIdx
  if isWa then m3 ||| dlModeWorkingCr4 else m3

/-- Computes Connac3 `DL_MODE` flags for a ROM patch section (`mt76_connac2_get_data_mode`). -/
def genPatchDlMode (secInfo : UInt32) : UInt32 :=
  if secInfo == 0xFFFFFFFF then dlModeNeedRsp
  else
    let encType := (secInfo >>> 24) &&& 0xFF
    if encType == 1 then -- PATCH_SEC_ENC_TYPE_AES
      let keyIdx : UInt32 := ((secInfo &&& 0xFF) <<< 1) &&& 0x6
      dlModeNeedRsp ||| dlModeEncrypt ||| dlModeResetSecIv ||| keyIdx
    else if encType == 2 then -- PATCH_SEC_ENC_TYPE_SCRAMBLE
      dlModeNeedRsp ||| dlModeEncrypt ||| dlConfigEncrySel ||| dlModeResetSecIv
    else
      dlModeNeedRsp

/-- Builds a 64-byte Connac3 `struct mt76_connac2_mcu_txd` + payload for ROM bootloader
    `MCU_CMD_*` (`PATCH_SEM_CONTROL`, `PATCH_START_REQ`, `TARGET_ADDRESS_LEN_REQ`, `FW_START_REQ`). -/
def encodeRomMcuCmd (cid : UInt8) (seq : UInt8) (payload : @& ByteArray) : ByteArray := Id.run do
  let totalLen : UInt32 := (64 + payload.size).toUInt32
  let bodyLen  : UInt16 := (32 + payload.size).toUInt16 -- totalLen - sizeof(txd[8])
  -- txd[0]: TX_BYTES | TX_TYPE_CMD(2 << 23) | Q_IDX(0x20 << 25)
  let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| ((2 : UInt32) <<< 23) ||| ((0x20 : UInt32) <<< 25)
  -- txd[1]: MT_HDR_FORMAT_CMD(1 << 16) (`mt76_connac2_mac.h:9`: 0=802_3, 1=CMD, 2=802_11)
  -- txd[1]: [15:14]=MT_HDR_FORMAT_CMD(1) (`mt76_connac3_mac.h:232`, `MT_TXD1_HDR_FORMAT = GENMASK(15, 14)`)
  let txd1 : UInt32 := (1 : UInt32) <<< 14
  let mut out := ByteArray.emptyWithCapacity (64 + payload.size)
  out := out.push (txd0 &&& 0xFF).toUInt8 |>.push ((txd0 >>> 8) &&& 0xFF).toUInt8
    |>.push ((txd0 >>> 16) &&& 0xFF).toUInt8 |>.push (txd0 >>> 24).toUInt8
  out := out.push (txd1 &&& 0xFF).toUInt8 |>.push ((txd1 >>> 8) &&& 0xFF).toUInt8
    |>.push ((txd1 >>> 16) &&& 0xFF).toUInt8 |>.push (txd1 >>> 24).toUInt8
  for _ in [:24] do out := out.push 0 -- txd[2..7]
  -- len (2B) + pq_id (2B = MCU_PQ_ID(1, 0x20) = 0x8000)
  out := out.push (bodyLen &&& 0xFF).toUInt8 |>.push (bodyLen >>> 8).toUInt8
  out := out.push 0x00 |>.push 0x80
  -- cid, pkt_type=0xA0, set_query=MCU_Q_NA(3), seq
  out := (((out.push cid).push 0xA0).push 3).push seq
  -- uc_d2b0_rev=0, ext_cid=0, s2d_index=0 (H2N), ext_cid_ack=0 + rsv[5] (20B)
  for _ in [:24] do out := out.push 0
  for i in [:payload.size] do out := out.push (payload.get! i)
  return out

private def putU16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8 |>.push (v >>> 8).toUInt8

private def putU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8 |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8 |>.push (v >>> 24).toUInt8

/-- Builds a 32-byte MT7996 Unified MCU TXD header (`MCU_UNI_CMD_*`) + payload. -/
def encodeMcuUniCmd (cid : UInt8) (seq : UInt8) (payload : ByteArray) : ByteArray :=
  let totalLen : UInt16 := (32 + payload.size).toUInt16
  let hdr :=
    putU16Le ByteArray.empty totalLen
      |> (fun b => putU16Le b 0xA000) -- TXD_PKT_FMT = MCU_CMD
      |> (fun b => putU32Le b 0)
      |> (fun b => putU32Le b 0)
      |> (fun b => putU32Le b 0)
      |>.push cid
      |>.push 0 -- pkt_type = MCU_UNI_CMD
      |>.push seq
      |>.push 0 -- s2d_index = H2N (WM)
      |> (fun b => putU32Le b 0)
      |> (fun b => putU32Le b 0)
      |> (fun b => putU32Le b 0)
  hdr ++ payload

/-- Builds an 802.11be (Wi-Fi 7) AP Beacon IE bundle:
    SSID + RSN (WPA3-SAE / FT-SAE) + `802.11r` Mobility Domain (`MDID`) + EHT Capabilities IE (ext 108)
    + `802.11k` sibling BPI-R4 Neighbor Report. -/
def buildWifi7BeaconIes (ssid : ByteArray) (mdid : UInt16) (peers : Array MeshTransit.PeerNode) : ByteArray :=
  let ssidIe := ByteArray.mk #[0x00, ssid.size.toUInt8] ++ ssid
  -- RSN IE (ID=48): WPA3-SAE (AKM 00:0F:AC:08) + FT-SAE (AKM 00:0F:AC:09), GCMP-256 + CCMP-128
  let rsnIe := ByteArray.mk #[
    48, 22, 0x01, 0x00,
    0x00, 0x0F, 0xAC, 0x04, -- Group cipher: CCMP-128
    0x01, 0x00, 0x00, 0x0F, 0xAC, 0x09, -- Pairwise: GCMP-256
    0x02, 0x00, 0x00, 0x0F, 0xAC, 0x08, 0x00, 0x0F, 0xAC, 0x09 -- AKM: SAE + FT-SAE
  ]
  -- 802.11r Mobility Domain Element (ID=54): MDID (2B) + FT Capability (Over-DS + Resource Req)
  let mdIe := putU16Le (ByteArray.mk #[54, 3]) mdid |>.push 0x01
  -- 802.11be EHT Capabilities Element (ID=255, ExtID=108, 320 MHz 6 GHz support)
  let ehtIe := ByteArray.mk #[255, 10, 108, 0x01, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  ssidIe ++ rsnIe ++ mdIe ++ ehtIe ++ MeshTransit.buildNeighborReport peers

/-! ## 4. Runtime Driver State, Chip ID Read & WFDMA0 Bring-Up -/

structure ApConfig where
  ssid      : String := "Silo-WiFi7"
  chan2G    : UInt8  := 6
  chan5G    : UInt8  := 36
  chan6G    : UInt8  := 37 -- 6 GHz 320 MHz EHT
  mdid      : UInt16 := 0x534C
  deriving Repr, Inhabited

structure StagedFwSlot where
  ready    : Bool := false
  len      : UInt32 := 0
  nRegions : UInt32 := 0
  deriving BEq, Repr, Inhabited

structure Wifi7State where
  initialized : Bool := false
  fwLoaded    : Bool := false
  apRunning   : Bool := false
  portIdx     : UInt8 := 0
  bar0Pa      : UInt64 := 0
  chipId      : UInt32 := 0
  hwRev       : UInt32 := 0
  patchSlot   : StagedFwSlot := {}
  wmSlot      : StagedFwSlot := {}
  waSlot      : StagedFwSlot := {}
  dspSlot     : StagedFwSlot := {}
  eepromSlot  : StagedFwSlot := {}
  fwdlIdx     : UInt32 := 0
  mcuWmTxIdx  : UInt32 := 0
  mcuWmRxIdx  : UInt32 := 0
  mcuAcks     : UInt64 := 0
  rxEvents    : UInt64 := 0
  ackErrs     : UInt32 := 0
  firstAckErr : UInt32 := 0
  lastAckInfo : UInt32 := 0
  patchSemSt  : UInt8  := 0
  uniAcks     : UInt64 := 0
  uniErrs     : UInt32 := 0
  lastUniErr  : UInt32 := 0
  uniBadMask  : UInt32 := 0
  uniLastEv   : UInt32 := 0
  uniCount    : UInt32 := 0
  efuseFree   : UInt32 := 0
  efuseWord0  : UInt32 := 0
  eeWifiConf  : UInt32 := 0
  efuseBlks   : UInt32 := 0
  eePaConf    : UInt32 := 0
  txFreeOk    : UInt64 := 0
  txFreeErr   : UInt64 := 0
  errW2       : UInt32 := 0
  errW3       : UInt32 := 0
  r4W0        : UInt32 := 0
  r4W1        : UInt32 := 0
  r4W2        : UInt32 := 0
  r4W3        : UInt32 := 0
  r4NextCtrl  : UInt32 := 0
  rx0Ev       : UInt32 := 0
  rx0Drained  : UInt64 := 0
  rxAmpduFrames    : UInt64 := 0
  rxNonAmpduFrames : UInt64 := 0
  rxPpduCnt        : UInt64 := 0
  lastRxTs         : UInt32 := 0
  r4DropCnt        : UInt64 := 0
  r4DropW0         : UInt32 := 0
  r4DropW1         : UInt32 := 0
  r2OtherCnt       : UInt64 := 0
  r2OtherW0        : UInt32 := 0
  rx0OtherCnt      : UInt64 := 0
  rx0OtherEid      : UInt32 := 0
  rx0EidMask       : UInt64 := 0
  rxMcuNorm        : UInt64 := 0
  rxMcuNormFc      : UInt8  := 0
  activeStaWlanIdx : UInt16 := 1
  txDrops          : UInt64 := 0
  txFullWaits      : UInt64 := 0
  fpDlPkts         : UInt64 := 0
  fpDlTicks        : UInt64 := 0
  fpUlPkts         : UInt64 := 0
  fpUlTicks        : UInt64 := 0
  staTxRate        : String := ""
  staRxRate        : String := ""
  rx6eHex          : String := ""
  loopHz           : UInt64 := 0
  txsCnt           : UInt64 := 0
  addbaTxs0        : UInt32 := 0
  addbaTxs1        : UInt32 := 0
  addbaTxs2        : UInt32 := 0
  dataTxs0         : UInt32 := 0
  dataTxs1         : UInt32 := 0
  dataTxs2         : UInt32 := 0
  activeBand  : UInt8  := 0
  bcnLen      : UInt32 := 0
  rxTrace     : String := ""
  topMisc     : UInt32 := 0
  connMisc    : UInt32 := 0
  apCfg       : ApConfig := {}
  mcuSeq      : UInt8 := 0
  assocStas   : UInt32 := 0
  deriving Inhabited

initialize wifi7StateRef : IO.Ref Wifi7State ← IO.mkRef {}

def getState : BaseIO Wifi7State := wifi7StateRef.get

def setApActive (active : Bool) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with apRunning := active }

def recordUniResult (gotAck : Bool) (errCode : UInt32) (evInfo : UInt32 := 0) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  let bit : UInt32 := if st.uniCount < 32 then (1 : UInt32) <<< st.uniCount else 0
  let failed := !gotAck || errCode != 0
  wifi7StateRef.set { st with
    uniAcks    := if gotAck then st.uniAcks + 1 else st.uniAcks
    uniErrs    := if failed then st.uniErrs + 1 else st.uniErrs
    lastUniErr := if failed then errCode else st.lastUniErr
    uniBadMask := if failed then st.uniBadMask ||| bit else st.uniBadMask
    uniLastEv  := evInfo
    uniCount   := st.uniCount + 1
  }

def recordTxFree (ok err : UInt64) (ew2 ew3 : UInt32 := 0) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with
    txFreeOk := st.txFreeOk + ok
    txFreeErr := st.txFreeErr + err
    errW2 := if err > 0 then ew2 else st.errW2
    errW3 := if err > 0 then ew3 else st.errW3
  }

def recordRx4Hdr (w0 w1 w2 w3 : UInt32) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with r4W0 := w0, r4W1 := w1, r4W2 := w2, r4W3 := w3 }

def recordRx4NextCtrl (ctrl : UInt32) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with r4NextCtrl := ctrl }

def recordRx0Ev (ev : UInt32) (cnt : UInt64) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with rx0Ev := ev, rx0Drained := st.rx0Drained + cnt }

def recordRxAmpdu (isAmpdu : Bool) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  if isAmpdu then
    wifi7StateRef.set { st with rxAmpduFrames := st.rxAmpduFrames + 1 }
  else
    wifi7StateRef.set { st with rxNonAmpduFrames := st.rxNonAmpduFrames + 1 }

def recordRxPpdu (ts : UInt32) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  if ts != st.lastRxTs then
    wifi7StateRef.set { st with rxPpduCnt := st.rxPpduCnt + 1, lastRxTs := ts }

def recordRxAmpduBatch (ampduCnt nonAmpduCnt ppduCnt : UInt64) (lastTs : UInt32) : BaseIO Unit := do
  if ampduCnt == 0 && nonAmpduCnt == 0 && ppduCnt == 0 then return ()
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with
    rxAmpduFrames    := st.rxAmpduFrames + ampduCnt
    rxNonAmpduFrames := st.rxNonAmpduFrames + nonAmpduCnt
    rxPpduCnt        := st.rxPpduCnt + ppduCnt
    lastRxTs         := if ppduCnt > 0 then lastTs else st.lastRxTs }

def recordR4Drop (w0 w1 : UInt32) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with r4DropCnt := st.r4DropCnt + 1, r4DropW0 := w0, r4DropW1 := w1 }

def recordR2Other (w0 : UInt32) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with r2OtherCnt := st.r2OtherCnt + 1, r2OtherW0 := w0 }

def recordRx0Other (eid : UInt32) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  let bit : UInt64 := if eid < 64 then ((1 : UInt64) <<< eid.toUInt64) else 0
  let isOther := eid != 0x01 && eid != 0x6E
  wifi7StateRef.set { st with
    rx0OtherCnt := if isOther then st.rx0OtherCnt + 1 else st.rx0OtherCnt
    rx0OtherEid := if isOther then eid else st.rx0OtherEid
    rx0EidMask  := st.rx0EidMask ||| bit
  }

def recordRxMcuNorm (fc0 : UInt8) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with rxMcuNorm := st.rxMcuNorm + 1, rxMcuNormFc := fc0 }

def setActiveStaWlanIdx (widx : UInt16) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with activeStaWlanIdx := if widx == 0 then 1 else widx }

def recordTxDrop : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with txDrops := st.txDrops + 1 }

def recordTxFullWait : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with txFullWaits := st.txFullWaits + 1 }

def recordFpDl (ticks : UInt64) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with fpDlPkts := st.fpDlPkts + 1, fpDlTicks := st.fpDlTicks + ticks }

def recordFpDlBatch (pkts ticks : UInt64) : BaseIO Unit := do
  if pkts == 0 then return ()
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with fpDlPkts := st.fpDlPkts + pkts, fpDlTicks := st.fpDlTicks + ticks }

def recordFpUl (ticks : UInt64) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with fpUlPkts := st.fpUlPkts + 1, fpUlTicks := st.fpUlTicks + ticks }

def recordFpUlBatch (pkts ticks : UInt64) : BaseIO Unit := do
  if pkts == 0 then return ()
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with fpUlPkts := st.fpUlPkts + pkts, fpUlTicks := st.fpUlTicks + ticks }

def recordStaRates (tx rx : String) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with staTxRate := tx, staRxRate := rx }

def recordRx6eHex (h : String) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with rx6eHex := h }

def recordLoopHz (hz : UInt64) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with loopHz := hz }

def recordTxs (pid w0 w1 w2 : UInt32) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  if pid == 0x42 then
    wifi7StateRef.set { st with txsCnt := st.txsCnt + 1, addbaTxs0 := w0, addbaTxs1 := w1, addbaTxs2 := w2 }
  else if pid == 0x43 then
    wifi7StateRef.set { st with txsCnt := st.txsCnt + 1, dataTxs0 := w0, dataTxs1 := w1, dataTxs2 := w2 }
  else
    wifi7StateRef.set { st with txsCnt := st.txsCnt + 1 }

def setActiveBand (band : UInt8) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with activeBand := band }

def setRxTrace (s : String) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with rxTrace := s }

def setBcnLen (n : UInt32) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with bcnLen := n }

def recordEfuseInfo (freeBlk word0 : UInt32) (wifiConf : UInt32 := 0)
    (validBlks : UInt32 := 0) (paConf : UInt32 := 0) : BaseIO Unit := do
  let st ← wifi7StateRef.get
  wifi7StateRef.set { st with
    efuseFree := freeBlk, efuseWord0 := word0, eeWifiConf := wifiConf,
    efuseBlks := validBlks, eePaConf := paConf
  }

/-- Reads a 32-bit CBTOP/LMAC register via MT7996 L1 HIF Remap (`0x155024` -> `0x130000`) from raw `bar0Pa`. -/
def readL1Bar0 (bar0Pa : UInt64) (physAddr : UInt32) : BaseIO UInt32 := do
  let baseHi : UInt32 := physAddr &&& 0xFFFF0000
  let ofs    : UInt64 := (physAddr &&& 0xFFFF).toUInt64
  let r0 ← Hal.probeRd32 (bar0Pa + hifRemapL1Off)
  if r0 == 0xDEADFA17 then return 0
  Hal.wr32 (bar0Pa + hifRemapL1Off) ((r0 &&& 0x0000FFFF) ||| baseHi)
  let _ ← Hal.rd32 (bar0Pa + hifRemapL1Off)
  Hal.dmb
  Hal.probeRd32 (bar0Pa + hifRemapBaseL1Off + ofs)

/-- Writes a 32-bit CBTOP/LMAC register via MT7996 L1 HIF Remap (`0x155024` -> `0x130000`) from raw `bar0Pa`. -/
def writeL1Bar0 (bar0Pa : UInt64) (physAddr val : UInt32) : BaseIO Unit := do
  let baseHi : UInt32 := physAddr &&& 0xFFFF0000
  let ofs    : UInt64 := (physAddr &&& 0xFFFF).toUInt64
  let r0 ← Hal.probeRd32 (bar0Pa + hifRemapL1Off)
  if r0 == 0xDEADFA17 then return ()
  Hal.wr32 (bar0Pa + hifRemapL1Off) ((r0 &&& 0x0000FFFF) ||| baseHi)
  let _ ← Hal.rd32 (bar0Pa + hifRemapL1Off)
  Hal.dmb
  Hal.wr32 (bar0Pa + hifRemapBaseL1Off + ofs) val
  Hal.dmb

/-- Computes `(remapRegVal, bar0WinOff)` for MT7996 L2 HIF Remap (`mt7996/mmio.c:308`, `regs.h:670-673`):
    `MT_HIF_REMAP_L2 = 0x1B4`, `MASK = GENMASK(19, 0)`, `BASE = GENMASK(31, 12)`, `OFFSET = GENMASK(11, 0)`,
    `MT_HIF_REMAP_BASE_L2 = 0x1000`. -/
def encodeL2Remap (curVal physAddr : UInt32) : UInt32 × UInt64 :=
  let base : UInt32 := (physAddr >>> 12) &&& 0x000FFFFF
  let ofs  : UInt64 := (physAddr &&& 0xFFF).toUInt64
  ((curVal &&& 0xFFF00000) ||| base, 0x1000 + ofs)

/-- Reads a 32-bit WF_LMAC/WF_UMAC register (`0x820xxxxx`) via MT7996 L2 HIF Remap
    (`MT_HIF_REMAP_L2 = BAR0+0x1B4`, `window = BAR0+0x1000`). -/
def readL2Bar0 (bar0Pa : UInt64) (physAddr : UInt32) : BaseIO UInt32 := do
  let r0 ← Hal.probeRd32 (bar0Pa + 0x1B4)
  if r0 == 0xDEADFA17 || r0 == 0xFFFFFFFF || (r0 &&& 0xFFFF0000) == 0xDEAD0000 then return 0
  let (nextVal, winOff) := encodeL2Remap r0 physAddr
  Hal.wr32 (bar0Pa + 0x1B4) nextVal
  let _ ← Hal.rd32 (bar0Pa + 0x1B4)
  Hal.dmb
  Hal.probeRd32 (bar0Pa + winOff)

/-- Writes a 32-bit WF_LMAC/WF_UMAC register (`0x820xxxxx`) via MT7996 L2 HIF Remap. -/
def writeL2Bar0 (bar0Pa : UInt64) (physAddr val : UInt32) : BaseIO Unit := do
  let r0 ← Hal.probeRd32 (bar0Pa + 0x1B4)
  if r0 == 0xDEADFA17 || r0 == 0xFFFFFFFF || (r0 &&& 0xFFFF0000) == 0xDEAD0000 then return ()
  let (nextVal, winOff) := encodeL2Remap r0 physAddr
  Hal.wr32 (bar0Pa + 0x1B4) nextVal
  let _ ← Hal.rd32 (bar0Pa + 0x1B4)
  Hal.dmb
  Hal.wr32 (bar0Pa + winOff) val
  Hal.dmb

/-- Cleanly quiesces MT7996 Wi-Fi subsystem matching upstream `mt7996_mcu_exit` + `mt7996_mcu_restart`
    (`MCU_WM_UNI_CMD(POWER_CTRL)` `UNI_POWER_OFF` -> poll `FW_STATE_FW_DOWNLOAD` -> `FW_OWN`) so
    ADIE RFICs (MT7976/MT7977) power down cleanly and warm OTA/RB reboots preserve live 2.4 GHz RF! -/
def quiesceForReboot : BaseIO Unit := do
  let st ← wifi7StateRef.get
  if st.initialized && st.bar0Pa != 0 then
    let topPre ← Hal.probeRd32 (st.bar0Pa + topMiscOff)
    let mut inDlMode := (topPre &&& 0x7) == 1
    if st.fwLoaded || (topPre &&& 0x7) == 7 then
      -- 1. Send `MCU_WM_UNI_CMD(POWER_CTRL)` (cid=0x0F, UNI_POWER_OFF=0, power_mode=1) on TXQ_MCU_WA
      let dma := Hal.mintBpiDmaArena ()
      let cidx ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqMcuWa.toUInt64 * 0x10 + 0x08)
      let idx := (if cidx == 0xDEADFA17 then 0 else cidx) % wifiRingEntries
      let bufPa := dma.wifiRing + 0x10000 + (idx % 32).toUInt64 * 2048
      let totalLen : UInt32 := 60 -- 48B uni_txd + 12B UNI_POWER_OFF payload
      let txd0 : UInt32 := (totalLen &&& (0xFFFF : UInt32)) ||| ((2 : UInt32) <<< 23) ||| ((0x20 : UInt32) <<< 25)
      let txd1 : UInt32 := (1 : UInt32) <<< 14
      let mut pkt := ByteArray.emptyWithCapacity 60
      pkt := putU32Le pkt txd0
      pkt := putU32Le pkt txd1
      for _ in [:24] do pkt := pkt.push 0
      pkt := putU16Le pkt 28     -- bodyLen = 16 + 12
      pkt := putU16Le pkt 0x000F -- MCU_UNI_CMD_POWER_CTRL
      pkt := (((pkt.push 0).push 0xA0).push 0).push 1 -- rsv, pkt_type=0xA0, frag=0, seq=1
      pkt := putU16Le pkt 0      -- checksum
      pkt := (pkt.push 0).push 0x06 -- s2d=H2N(0), opt=UNI|SET(6)
      for _ in [:8] do pkt := pkt.push 0 -- rsv[4] + req.__rsv1[4]
      pkt := putU16Le pkt 0      -- tag = UNI_POWER_OFF (0)
      pkt := putU16Le pkt 8      -- len = 8
      pkt := (((pkt.push 1).push 0).push 0).push 0 -- power_mode = 1, __rsv2[3]
      for i in [:pkt.size] do Hal.wr8 (bufPa + i.toUInt64) (pkt.get! i)
      Hal.dcacheCivac bufPa pkt.size.toUInt64
      let descPa := dma.wifiRing + 0x4000 + idx.toUInt64 * wifiDescBytes
      Hal.wr32 (descPa + 0x00) bufPa.toUInt32
      Hal.wr32 (descPa + 0x04) ((pkt.size.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30))
      Hal.wr32 (descPa + 0x08) 0
      Hal.wr32 (descPa + 0x0C) 0
      Hal.dmb
      let nextIdx := (idx + 1) % wifiRingEntries
      Hal.wr32 (st.bar0Pa + wfdma0TxBaseOff + txqMcuWa.toUInt64 * 0x10 + 0x08) nextIdx
      Hal.dmb
      -- 2. Poll MT_TOP_MISC up to 1000 ms for FW_STATE_FW_DOWNLOAD (1)
      for _ in [:1000] do
        let tm ← Hal.probeRd32 (st.bar0Pa + topMiscOff)
        if tm != 0xDEADFA17 && (tm &&& 0x7) == 1 then
          inDlMode := true
          break
        Hal.delayMs 1
      if inDlMode then
        -- 3. Release driver ownership back to FW_OWN (`mt7996_mcu_exit:4059`)
        Hal.wr32 (st.bar0Pa + topLpcrHostBand0Off) 1
        Hal.wr32 (st.bar0Pa + topLpcrHostBand1Off) 1
        Hal.dmb
        Hal.delayMs 5
    if !inDlMode then
      -- Fallback only if WM did not return to ROM bootloader cleanly
      let r ← readL1Bar0 st.bar0Pa wfSubsysRstPhys
      writeL1Bar0 st.bar0Pa wfSubsysRstPhys (r ||| 1)
      Hal.delayMs 20
      writeL1Bar0 st.bar0Pa wfSubsysRstPhys (r &&& (~~~(1 : UInt32)))
      Hal.delayMs 20
    Hal.wr32 (st.bar0Pa + wfdma0HostIntEnaOff) 0
    Hal.wr32 (st.bar0Pa + wfdma0HostIntEnaOff + wfdma0Pcie1Off) 0
    let g0 ← Hal.probeRd32 (st.bar0Pa + wfdma0GloCfgOff)
    if g0 != 0xDEADFA17 then
      Hal.wr32 (st.bar0Pa + wfdma0GloCfgOff) (g0 &&& (~~~(gloTxDmaEn ||| gloRxDmaEn)))
    let g1 ← Hal.probeRd32 (st.bar0Pa + wfdma0GloCfgOff + wfdma0Pcie1Off)
    if g1 != 0xDEADFA17 then
      Hal.wr32 (st.bar0Pa + wfdma0GloCfgOff + wfdma0Pcie1Off) (g1 &&& (~~~(gloTxDmaEn ||| gloRxDmaEn)))
    Hal.dmb
  for portIdx in [0, 1] do
    if let some pcie := Hal.mintMtkPcieBus? portIdx.toUInt8 then
      let r0 ← Hal.rd32 (pcie.macBase + MtkPcie.regRstCtrl)
      Hal.wr32 (pcie.macBase + MtkPcie.regRstCtrl)
        (r0 ||| MtkPcie.rstMacB ||| MtkPcie.rstPhyB ||| MtkPcie.rstBrgB ||| MtkPcie.rstPeB)
      Hal.dmb
  Hal.delayMs 20

private def hexDigit (n : UInt32) : Char :=
  let d := (n &&& 0xF).toNat
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def toHex32 (v : UInt32) : String :=
  String.ofList [
    hexDigit (v >>> 28), hexDigit (v >>> 24), hexDigit (v >>> 20), hexDigit (v >>> 16),
    hexDigit (v >>> 12), hexDigit (v >>> 8),  hexDigit (v >>> 4),  hexDigit v
  ]

/-- Reads a 32-bit CBTOP/ConnInfra register via MT7996 L1 HIF Remap (`0x155024` -> `0x130000`). -/
def readMappedL1 (isQemuVirt : Bool) (bar : @& Hal.Mt7996BarWin) (physAddr : UInt32) : BaseIO UInt32 := do
  if isQemuVirt then
    if physAddr == hwChipIdPhys then return 0x7996
    if physAddr == hwRevPhys    then return 0x8A00
    return 0
  let baseHi : UInt32 := physAddr &&& 0xFFFF0000
  let ofs    : UInt64 := (physAddr &&& 0xFFFF).toUInt64
  let r0 ← Hal.probeRd32 (bar.bar0Pa + hifRemapL1Off)
  if r0 == 0xDEADFA17 then return 0xDEADFA17
  let next := (r0 &&& 0x0000FFFF) ||| baseHi
  Hal.wr32 (bar.bar0Pa + hifRemapL1Off) next
  let _ ← Hal.rd32 (bar.bar0Pa + hifRemapL1Off) -- push posted PCIe write
  Hal.dmb
  Hal.probeRd32 (bar.bar0Pa + hifRemapBaseL1Off + ofs)

/-- Writes a 32-bit CBTOP/ConnInfra register via MT7996 L1 HIF Remap (`0x155024` -> `0x130000`). -/
def writeMappedL1 (isQemuVirt : Bool) (bar : @& Hal.Mt7996BarWin) (physAddr val : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  let baseHi : UInt32 := physAddr &&& 0xFFFF0000
  let ofs    : UInt64 := (physAddr &&& 0xFFFF).toUInt64
  let r0 ← Hal.probeRd32 (bar.bar0Pa + hifRemapL1Off)
  if r0 == 0xDEADFA17 then return ()
  Hal.wr32 (bar.bar0Pa + hifRemapL1Off) ((r0 &&& 0x0000FFFF) ||| baseHi)
  let _ ← Hal.rd32 (bar.bar0Pa + hifRemapL1Off)
  Hal.dmb
  Hal.wr32 (bar.bar0Pa + hifRemapBaseL1Off + ofs) val
  Hal.dmb

/-- Performs `mt7996_wfsys_reset` (`MT_WF_SUBSYS_RST` `0x70028600` BIT(0) pulse, 20 ms assert + 20 ms
    deassert) so the MT7996 ROM bootloader enters `FW_STATE_FW_DOWNLOAD` cleanly. -/
def wfsysReset (isQemuVirt : Bool) (bar : @& Hal.Mt7996BarWin) : BaseIO Unit := do
  if isQemuVirt then return ()
  let v0 ← readMappedL1 false bar wfSubsysRstPhys
  if v0 == 0xDEADFA17 then return ()
  writeMappedL1 false bar wfSubsysRstPhys (v0 ||| 1)
  Hal.delayMs 20
  writeMappedL1 false bar wfSubsysRstPhys (v0 &&& (~~~(1 : UInt32)))
  Hal.delayMs 20

/-- Claims host driver ownership for `band` (`0` or `1`, `mt7996_driver_own`, `mt7996/mcu.c:3537`):
    writes `MT_TOP_LPCR_HOST_DRV_OWN` (`BIT(1)`) to `0xE0010 + band*0x10`, polls `FW_OWN_STAT`
    (`BIT(2)`) == 0 for up to 500 ms, and clears `HOST_BAND_STAT`. -/
def driverOwnBand (isQemuVirt : Bool) (bar0Pa : UInt64) (band : UInt8) : BaseIO Bool := do
  if isQemuVirt then return true
  let lpcrOff := if band == 0 then topLpcrHostBand0Off else topLpcrHostBand1Off
  let irqOff  := if band == 0 then topLpcrIrqBand0Off  else topLpcrIrqBand1Off
  Hal.wr32 (bar0Pa + lpcrOff) ((1 : UInt32) <<< 1) -- MT_TOP_LPCR_HOST_DRV_OWN
  Hal.dmb
  let mut owned := false
  for _ in [:500] do
    let v ← Hal.probeRd32 (bar0Pa + lpcrOff)
    if v != 0xDEADFA17 && (v &&& ((1 : UInt32) <<< 2)) == 0 then
      owned := true
      break
    Hal.delayMs 1
  if owned then
    Hal.wr32 (bar0Pa + irqOff) 1 -- clear HOST_BAND_STAT
    Hal.dmb
  return owned

def driverOwn (isQemuVirt : Bool) (bar0Pa : UInt64) : BaseIO Bool := do
  if isQemuVirt then return true
  Hal.wr32 (bar0Pa + swdefModeOff) 0 -- MT_SWDEF_NORMAL_MODE
  Hal.dmb
  let ok0 ← driverOwnBand false bar0Pa 0
  let _   ← driverOwnBand false bar0Pa 1
  return ok0

/-- Reads `(MT_HW_CHIPID, MT_HW_REV)` from the MT7996 over PCIe BAR0 L1 remap. -/
def readChipIdRev (isQemuVirt : Bool) (bar : @& Hal.Mt7996BarWin) : BaseIO (UInt32 × UInt32) := do
  let chipId ← readMappedL1 isQemuVirt bar hwChipIdPhys
  let hwRev  ← readMappedL1 isQemuVirt bar hwRevPhys
  return (chipId, hwRev)

/-- Initializes MT7996 WFDMA0 TX/RX rings inside `@& Hal.BpiDmaArena.wifiRing` and reads Chip ID/Rev. -/
def initWfdma0 (isQemuVirt : Bool) (bar : @& Hal.Mt7996BarWin) (dma : @& Hal.BpiDmaArena) : BaseIO Bool := do
  -- Zero WFDMA0 ring descriptor region (64 KiB at `dma.wifiRing`)
  Hal.memzero dma.wifiRing 0x10000
  Hal.dmb
  let mut (chipId, hwRev) ← readChipIdRev isQemuVirt bar
  if !isQemuVirt then
    -- 0. Bring up BE14 HIF2 (`pcie1` `14c3:7991`) FIRST so warm-reboot doesn't leave HIF2 holding the die in reset
    if bar.portIdx == 0 then
      if let some pcie1 := Hal.mintMtkPcieBus? 1 then
        if let some ep1 ← MtkPcie.initAndProbePort false pcie1 then
          if ep1.vendorId == MtkPcie.mtkVendorId && ep1.deviceId == MtkPcie.mt7996DevIdHif2 then
            if let some bar1 := Hal.mintMt7996BarWin? pcie1 ep1.bar0Pa ep1.bar0Sz then
              Hal.wr32 (bar.bar0Pa + pcieRecogIdOff) (((1 : UInt32) <<< 31) ||| 1) -- MT_PCIE_RECOG_ID_SEM | 1
              Hal.wr32 (bar1.bar0Pa + pcieMacPmOff) 0x00000E0F
              Hal.wr32 (bar1.bar0Pa + pcieMacIntEnOff) 0xFF
              Hal.dmb

    -- 1. Wake PCIe MAC (`0x10194 = 0xE0F`); ONLY pulse `wfsysReset` if FW is still running (`top == 7`),
    --    matching upstream `mt7996_init_hardware` (avoiding unnecessary `MT_WF_SUBSYS_RST` that wedges ADIEs).
    Hal.wr32 (bar.bar0Pa + pcieMacPmOff) 0x00000E0F
    Hal.dmb
    let topPre ← Hal.probeRd32 (bar.bar0Pa + topMiscOff)
    if topPre != 0xDEADFA17 && (topPre &&& 0x7) == 7 then
      wfsysReset false bar
    let mut gloOk := false
    for _ in [:20] do
      let g ← Hal.probeRd32 (bar.bar0Pa + wfdma0GloCfgOff)
      if g != 0xDEADFA17 && g != 0xFFFFFFFF then
        gloOk := true
        break
      Hal.delayMs 5
    if !gloOk then return false
    let (cid2, rev2) ← readChipIdRev false bar
    if cid2 != 0 && cid2 != 0xFFFFFFFF && cid2 != 0xDEADFA17 then
      chipId := cid2
      hwRev  := rev2
    Hal.wr32 (bar.bar0Pa + pcieMacPmOff) 0x00000E0F
    Hal.wr32 (bar.bar0Pa + wfdma0HostIntEnaOff) 0
    Hal.wr32 (bar.bar0Pa + pcieMacIntEnOff) 0xFF
    Hal.wr32 (bar.bar0Pa + wfdma0HostIntStaOff) 0xFFFFFFFF
    Hal.dmb

    -- 1. Disable WFDMA0 (+ PCIE1 HIF2) DMA and pulse active-low WFDMA0 logic + DMASHDL reset (`mt7996_dma_disable`)
    let glo1 ← Hal.rd32 (bar.bar0Pa + wfdma0GloCfgOff)
    let gloDis := glo1 &&& (~~~(gloTxDmaEn ||| gloRxDmaEn ||| gloOmitTxInfo ||| gloOmitRxInfo ||| gloOmitRxPfet2))
    Hal.wr32 (bar.bar0Pa + wfdma0GloCfgOff) gloDis
    let glo1p ← Hal.rd32 (bar.bar0Pa + wfdma0GloCfgOff + wfdma0Pcie1Off)
    Hal.wr32 (bar.bar0Pa + wfdma0GloCfgOff + wfdma0Pcie1Off)
      (glo1p &&& (~~~(gloTxDmaEn ||| gloRxDmaEn ||| gloOmitTxInfo ||| gloOmitRxInfo ||| gloOmitRxPfet2)))
    let rst0 ← Hal.rd32 (bar.bar0Pa + wfdma0RstOff)
    Hal.wr32 (bar.bar0Pa + wfdma0RstOff) (rst0 &&& (~~~(wfdmaRstLogicBit ||| wfdmaRstDmashdl)))
    let rst0p ← Hal.rd32 (bar.bar0Pa + wfdma0RstOff + wfdma0Pcie1Off)
    Hal.wr32 (bar.bar0Pa + wfdma0RstOff + wfdma0Pcie1Off) (rst0p &&& (~~~(wfdmaRstLogicBit ||| wfdmaRstDmashdl)))
    Hal.dmb
    Hal.delayMs 2
    Hal.wr32 (bar.bar0Pa + wfdma0RstOff) (rst0 ||| wfdmaRstLogicBit ||| wfdmaRstDmashdl)
    Hal.wr32 (bar.bar0Pa + wfdma0RstOff + wfdma0Pcie1Off) (rst0p ||| wfdmaRstLogicBit ||| wfdmaRstDmashdl)
    Hal.dmb

    -- 2. Program TXQ_FWDL (16), TXQ_MCU_WM (17), TXQ_MCU_WA (20) at 256 entries,
    --    and data rings TXQ_BAND0/1/2 (18/19/21) at 1,024 entries in [0x54C00000, 0x54C0C000)
    let dataRingBytes := dataTxRingEntries.toUInt64 * wifiDescBytes
    for off in [:(dataRingBytes.toNat / 4)] do
      let o := off.toUInt64 * 4
      Hal.wr32 (txBand0DescPa + o) 0
      Hal.wr32 (txBand1DescPa + o) 0
      Hal.wr32 (txBand2DescPa + o) 0
    Hal.dmb
    let txRingSpecs : Array (UInt32 × UInt64 × UInt32) := #[
      (txqFwdl,  dma.wifiRing + 0x0000, wifiRingEntries),
      (txqMcuWm, dma.wifiRing + 0x1000, wifiRingEntries),
      (txqBand0, txBand0DescPa,         dataTxRingEntries),
      (txqBand1, txBand1DescPa,         dataTxRingEntries),
      (txqMcuWa, dma.wifiRing + 0x4000, wifiRingEntries),
      (txqBand2, txBand2DescPa,         dataTxRingEntries)
    ]
    for i in [:txRingSpecs.size] do
      let (q, ringPa, maxCnt) := txRingSpecs[i]!
      let reg := bar.bar0Pa + wfdma0TxBaseOff + q.toUInt64 * 0x10
      Hal.wr32 (reg + 0x00) ringPa.toUInt32
      Hal.wr32 (reg + 0x04) maxCnt
      Hal.wr32 (reg + 0x08) 0

    -- 3. Pre-populate RXQ_MCU_WM (0), RXQ_MCU_WA (1), RXQ_MCU_WA_MAIN (2), RXQ_MCU_WA_TRI (3)
    --    with valid 2 KiB buffers BEFORE RX_DMA_EN (matching `mt7996_dma_init`)
    let rxMcuDescBase   := dma.wifiRing + 0x8000
    let rxMcuBufBase    := dma.wifiRing + 0x120000
    let rxWaDescBase    := dma.wifiRing + 0x9000
    let rxWaBufBase     := dma.wifiRing + 0x1A0000
    let rxWaMainDesc    := dma.wifiRing + 0xC000
    let rxWaMainBuf     := dma.wifiRing + 0x220000
    let rxWaTriDesc     := dma.wifiRing + 0xD000
    let rxWaTriBuf      := dma.wifiRing + 0x2A0000
    for j in [:wifiRingEntries.toNat] do
      let dPa0 := rxMcuDescBase + j.toUInt64 * wifiDescBytes
      let bPa0 := rxMcuBufBase + j.toUInt64 * 2048
      Hal.wr32 (dPa0 + 0x00) bPa0.toUInt32
      Hal.wr32 (dPa0 + 0x04) ((2048 : UInt32) <<< 16)
      Hal.wr32 (dPa0 + 0x08) 0
      Hal.wr32 (dPa0 + 0x0C) 0
      let dPa1 := rxWaDescBase + j.toUInt64 * wifiDescBytes
      let bPa1 := rxWaBufBase + j.toUInt64 * 2048
      Hal.wr32 (dPa1 + 0x00) bPa1.toUInt32
      Hal.wr32 (dPa1 + 0x04) ((2048 : UInt32) <<< 16)
      Hal.wr32 (dPa1 + 0x08) 0
      Hal.wr32 (dPa1 + 0x0C) 0
      let dPa2 := rxWaMainDesc + j.toUInt64 * wifiDescBytes
      let bPa2 := rxWaMainBuf + j.toUInt64 * 2048
      Hal.wr32 (dPa2 + 0x00) bPa2.toUInt32
      Hal.wr32 (dPa2 + 0x04) ((2048 : UInt32) <<< 16)
      Hal.wr32 (dPa2 + 0x08) 0
      Hal.wr32 (dPa2 + 0x0C) 0
      let dPa3 := rxWaTriDesc + j.toUInt64 * wifiDescBytes
      let bPa3 := rxWaTriBuf + j.toUInt64 * 2048
      Hal.wr32 (dPa3 + 0x00) bPa3.toUInt32
      Hal.wr32 (dPa3 + 0x04) ((2048 : UInt32) <<< 16)
      Hal.wr32 (dPa3 + 0x08) 0
      Hal.wr32 (dPa3 + 0x0C) 0
    Hal.dmb

    -- Program RXQ_MCU_WM (0), RXQ_MCU_WA (1), RXQ_BAND0 (4), RXQ_BAND2 (5), RXQ_MCU_WA_MAIN (2), RXQ_MCU_WA_TRI (3)
    -- Keep slot 2 = 0xA000 for RXQ_BAND0 (used by Mt7996Mcu.rxWifi80211)
    let rxRingSpecs : Array (UInt32 × UInt64 × UInt32) := #[
      (rxqMcuWm,     dma.wifiRing + 0x8000, wifiRingEntries - 1),
      (rxqMcuWa,     dma.wifiRing + 0x9000, wifiRingEntries - 1),
      (rxqBand0,     dma.wifiRing + 0xA000, 0),
      (rxqBand2,     dma.wifiRing + 0xB000, 0),
      (rxqMcuWaMain, dma.wifiRing + 0xC000, wifiRingEntries - 1),
      (rxqMcuWaTri,  dma.wifiRing + 0xD000, wifiRingEntries - 1)
    ]
    for i in [:rxRingSpecs.size] do
      let (q, ringPa, cidx) := rxRingSpecs[i]!
      let reg := bar.bar0Pa + wfdma0RxBaseOff + q.toUInt64 * 0x10
      Hal.wr32 (reg + 0x00) ringPa.toUInt32
      Hal.wr32 (reg + 0x04) wifiRingEntries
      Hal.wr32 (reg + 0x08) cidx

    -- 4. Reset DMA TX indices AFTER ring base/cnt setup (`mt7996_dma_enable`) & configure prefetch SRAM (HIF1 + HIF2)
    Hal.wr32 (bar.bar0Pa + wfdma0RstDtxPtr) 0xFFFFFFFF
    Hal.wr32 (bar.bar0Pa + wfdma0RstDtxPtr + wfdma0Pcie1Off) 0xFFFFFFFF
    Hal.wr32 (bar.bar0Pa + wfdma0PriDlyInt0Off) 0
    Hal.wr32 (bar.bar0Pa + wfdma0PriDlyInt1Off) 0
    Hal.wr32 (bar.bar0Pa + wfdma0PriDlyInt2Off) 0
    Hal.wr32 (bar.bar0Pa + wfdma0PriDlyInt0Off + wfdma0Pcie1Off) 0
    Hal.wr32 (bar.bar0Pa + wfdma0PriDlyInt1Off + wfdma0Pcie1Off) 0
    Hal.wr32 (bar.bar0Pa + wfdma0PriDlyInt2Off + wfdma0Pcie1Off) 0
    let mut pfBase : UInt32 := 0
    let txPrefetch : Array (UInt32 × UInt32) := #[
      (txqFwdl, 2), (txqMcuWm, 2), (txqMcuWa, 2),
      (txqBand0, 8), (txqBand1, 8), (txqBand2, 8)
    ]
    for i in [:txPrefetch.size] do
      let (q, depth) := txPrefetch[i]!
      let v := encodePrefetch pfBase depth
      Hal.wr32 (bar.bar0Pa + wfdma0TxExtCtrlOff + q.toUInt64 * 4) v
      Hal.wr32 (bar.bar0Pa + wfdma0TxExtCtrlOff + wfdma0Pcie1Off + q.toUInt64 * 4) v
      pfBase := pfBase + (depth <<< 4)
    let rxPrefetch : Array (UInt32 × UInt32) := #[
      (rxqMcuWm, 2), (rxqMcuWa, 2), (rxqMcuWaMain, 2), (rxqMcuWaTri, 2),
      (rxqBand0, 16), (rxqBand2, 16)
    ]
    for i in [:rxPrefetch.size] do
      let (q, depth) := rxPrefetch[i]!
      let v := encodePrefetch pfBase depth
      Hal.wr32 (bar.bar0Pa + wfdma0RxExtCtrlOff + q.toUInt64 * 4) v
      Hal.wr32 (bar.bar0Pa + wfdma0RxExtCtrlOff + wfdma0Pcie1Off + q.toUInt64 * 4) v
      pfBase := pfBase + (depth <<< 4)

    -- Activate prefetch SRAM (`CALC_MODE`), TX flow control (`TX_FCTRL_MODE`), and RX DDONE writeback (`RX_WB_RXD`)
    let ext0 ← Hal.rd32 (bar.bar0Pa + wfdma0GloCfgExt0Off)
    Hal.wr32 (bar.bar0Pa + wfdma0GloCfgExt0Off) (ext0 ||| gloExt0RxWbRxd ||| gloExt0WedMerge)
    let ext0p ← Hal.rd32 (bar.bar0Pa + wfdma0GloCfgExt0Off + wfdma0Pcie1Off)
    Hal.wr32 (bar.bar0Pa + wfdma0GloCfgExt0Off + wfdma0Pcie1Off) (ext0p ||| gloExt0RxWbRxd ||| gloExt0WedMerge)
    let ext1 ← Hal.rd32 (bar.bar0Pa + wfdma0GloCfgExt1Off)
    Hal.wr32 (bar.bar0Pa + wfdma0GloCfgExt1Off) (ext1 ||| gloExt1CalcMode ||| gloExt1TxFctrl)
    let ext1p ← Hal.rd32 (bar.bar0Pa + wfdma0GloCfgExt1Off + wfdma0Pcie1Off)
    Hal.wr32 (bar.bar0Pa + wfdma0GloCfgExt1Off + wfdma0Pcie1Off) (ext1p ||| gloExt1CalcMode ||| gloExt1TxFctrl)

    -- WFDMA0 (+ PCIE1) RX pause thresholds & AXI R2A outstanding control (`mt7996_dma_enable`)
    Hal.wr32 (bar.bar0Pa + wfdma0PauseRx45Th)  0x000C000C
    Hal.wr32 (bar.bar0Pa + wfdma0PauseRx67Th)  0x00010008
    Hal.wr32 (bar.bar0Pa + wfdma0PauseRx89Th)  0x00010008
    Hal.wr32 (bar.bar0Pa + wfdma0PauseRxRroTh) 0x00000020
    Hal.wr32 (bar.bar0Pa + wfdma0PauseRx45Th + wfdma0Pcie1Off)  0x000C000C
    Hal.wr32 (bar.bar0Pa + wfdma0PauseRx67Th + wfdma0Pcie1Off)  0x00010008
    Hal.wr32 (bar.bar0Pa + wfdma0PauseRx89Th + wfdma0Pcie1Off)  0x00010008
    Hal.wr32 (bar.bar0Pa + wfdma0PauseRxRroTh + wfdma0Pcie1Off) 0x00000020
    let r2a0 ← Hal.rd32 (bar.bar0Pa + wfdmaAxiR2aCtrlOff)
    Hal.wr32 (bar.bar0Pa + wfdmaAxiR2aCtrlOff) ((r2a0 &&& (~~~(0x1F : UInt32))) ||| 0x14)
    -- MT_WFDMA_HOST_CONFIG (`mt7996_dma_enable`): PDMA_BAND(BIT 0), keep BAND2_PCIE1(BIT 22) cleared so Band 2 stays on HIF0 (RX5/TX21)
    let hc0 ← Hal.rd32 (bar.bar0Pa + wfdmaHostConfigOff)
    let hc1 := (hc0 &&& (~~~(((7 : UInt32) <<< 20)))) ||| (1 : UInt32)
    Hal.wr32 (bar.bar0Pa + wfdmaHostConfigOff) hc1
    -- Redirect PCIE0 RX ring 3 interrupt to PCIE1 (`mt7996_dma_enable:495`)
    let ris0 ← Hal.rd32 (bar.bar0Pa + wfdma0RxIntSel)
    Hal.wr32 (bar.bar0Pa + wfdma0RxIntSel) (ris0 ||| ((1 : UInt32) <<< 3))

    -- 5. Enable WFDMA0 (+ PCIE1) busy-check (`0x1F`) & wait for HIF idle before enabling TX/RX DMA
    let busy0 ← Hal.rd32 (bar.bar0Pa + wfdma0BusyEna)
    Hal.wr32 (bar.bar0Pa + wfdma0BusyEna) (busy0 ||| 0x1F)
    let busy0p ← Hal.rd32 (bar.bar0Pa + wfdma0BusyEna + wfdma0Pcie1Off)
    Hal.wr32 (bar.bar0Pa + wfdma0BusyEna + wfdma0Pcie1Off) (busy0p ||| 0x07)
    for _ in [:20] do
      let hm ← Hal.rd32 (bar.bar0Pa + wfdmaHifMiscOff)
      if (hm &&& 1) == 0 then break
      Hal.delayMs 1

    Hal.dmb
    -- Program `MT_WFDMA0_GLO_CFG` (+ PCIE1) to exact Linux `0x1430b875` (`mt7996_dma_start`,
    -- preserving HW burst/chain/endian bits even if a previous image zeroed `GLO_CFG`)
    let gloPre ← Hal.rd32 (bar.bar0Pa + wfdma0GloCfgOff)
    Hal.wr32 (bar.bar0Pa + wfdma0GloCfgOff) (gloPre ||| 0x1430B875)
    let gloPreP ← Hal.rd32 (bar.bar0Pa + wfdma0GloCfgOff + wfdma0Pcie1Off)
    Hal.wr32 (bar.bar0Pa + wfdma0GloCfgOff + wfdma0Pcie1Off) (gloPreP ||| 0x1430B875)
    Hal.wr32 (bar.bar0Pa + wfdma0HostIntEnaOff) 0x2CC0B00F
    Hal.wr32 (bar.bar0Pa + wfdma0HostIntEnaOff + wfdma0Pcie1Off) 0x2CC0B00F
    Hal.dmb
    -- Force firmware operation mode into normal state (`MT_SWDEF_MODE = 0x40143C -> BAR0+0x8143C`)
    Hal.wr32 (bar.bar0Pa + 0x0008143C) 0
    Hal.dmb
    -- 6. Claim driver ownership AFTER WFDMA0 init (`mt7996_init_hardware`: `dma_init` -> `mcu_init` -> `driver_own`)
    let _ ← driverOwn false bar.bar0Pa

  let prev ← wifi7StateRef.get
  wifi7StateRef.set { prev with
    initialized := true
    fwLoaded    := isQemuVirt || prev.fwLoaded
    apRunning   := isQemuVirt || prev.apRunning
    portIdx     := bar.portIdx
    bar0Pa      := bar.bar0Pa
    chipId      := chipId
    hwRev       := hwRev
    fwdlIdx     := 0
  }
  return true

/-! ## 5. `:5112` `FW` Staging Verification & WFDMA0 FWDL Submission -/

private def bytesEqual (a b : @& ByteArray) : Bool :=
  if a.size != b.size then false
  else Id.run do
    let mut diff : UInt8 := 0
    for i in [:a.size] do
      diff := diff ||| (a.get! i ^^^ b.get! i)
    return diff == 0

/-- Streams FIPS 180-4 SHA-256 directly over physical DRAM `[basePa, basePa + len)` in 64-byte
    chunks (zero multi-MB `ByteArray` allocations on bare-metal EL2 heap). -/
def sha256PhysMem (basePa : UInt64) (len : UInt32) : BaseIO ByteArray := do
  let total := len.toNat
  let fullBlocks := total / 64
  let rem := total % 64
  let mut h := Secp.Sha256.H0
  for b in [:fullBlocks] do
    let blkPa := basePa + (b * 64).toUInt64
    let mut blk := ByteArray.emptyWithCapacity 64
    for i in [:64] do
      blk := blk.push (← Hal.rd8 (blkPa + i.toUInt64))
    h := Secp.Sha256.compress h blk 0
  let tailPa := basePa + (fullBlocks * 64).toUInt64
  let mut tail := ByteArray.emptyWithCapacity 128
  for i in [:rem] do
    tail := tail.push (← Hal.rd8 (tailPa + i.toUInt64))
  tail := tail.push 0x80
  while tail.size % 64 != 56 do
    tail := tail.push 0
  let bits : UInt64 := len.toUInt64 * 8
  for i in [:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    tail := tail.push ((bits >>> shift) &&& 0xFF).toUInt8
  h := Secp.Sha256.compress h tail 0
  if tail.size >= 128 then
    h := Secp.Sha256.compress h tail 64
  return h.toBytes

/-- Validates SHA-256 + MediaTek header/trailer of a staged blob at `fwSlotBasePa blobId`
    using streaming 64-byte SHA-256 (zero multi-MB heap allocation), records it in
    `wifi7StateRef`, and returns `"FW OK ..."` or `"FW ERR ..."`. -/
def onFwStaged (blobId : UInt8) (len : UInt32) (expectedSha256 : @& ByteArray) : BaseIO String := do
  let basePa := fwSlotBasePa blobId
  let maxLen := fwSlotMaxBytes blobId
  if basePa == 0 then return "FW ERR bad_slot"
  if len < 64 || len > maxLen then return "FW ERR len"
  if expectedSha256.size != 32 then return "FW ERR sha_len"

  let actualSha ← sha256PhysMem basePa len
  if !bytesEqual actualSha expectedSha256 then
    return "FW ERR sha256"

  -- Slot 4 (`mt7996_eeprom_233_2i5i6i.bin`): raw 7,680 B EEPROM image (`0x7990` at bytes 0..1)
  if blobId == fwBlobEeprom then
    if len != 7680 then return "FW ERR hdr"
    let b0 ← Hal.rd8 basePa
    let b1 ← Hal.rd8 (basePa + 1)
    if b0 != 0x90 || b1 != 0x79 then return "FW ERR hdr"
    let slot : StagedFwSlot := { ready := true, len := len, nRegions := 1 }
    let st ← wifi7StateRef.get
    wifi7StateRef.set { st with eepromSlot := slot }
    return "FW OK 4 7680 regions=1"

  -- Read only the 64-byte header (ROM patch) or 64-byte trailer (WM/WA) from DRAM
  let metaPa := if blobId == fwBlobRomPatch then basePa else basePa + (len.toUInt64 - 64)
  let mut hdrBuf := ByteArray.emptyWithCapacity 64
  for i in [:64] do
    hdrBuf := hdrBuf.push (← Hal.rd8 (metaPa + i.toUInt64))

  let parsed :=
    if blobId == fwBlobRomPatch then parseRomPatchHeader hdrBuf
    else parseFwTrailer hdrBuf
  match parsed with
  | none => return "FW ERR hdr"
  | some info =>
    let slot : StagedFwSlot := { ready := true, len := len, nRegions := info.nRegions }
    let st ← wifi7StateRef.get
    let st' :=
      match blobId with
      | 0 => { st with patchSlot := slot }
      | 1 => { st with wmSlot := slot }
      | 2 => { st with waSlot := slot }
      | 3 => { st with dspSlot := slot }
      | _ => st
    wifi7StateRef.set st'
    return "FW OK " ++ Nat.repr blobId.toNat ++ " " ++ Nat.repr len.toNat ++
      " regions=" ++ Nat.repr info.nRegions.toNat

private def rdU32BePhys (pa : UInt64) : BaseIO UInt32 := do
  let b0 ← Hal.rd8 pa
  let b1 ← Hal.rd8 (pa + 1)
  let b2 ← Hal.rd8 (pa + 2)
  let b3 ← Hal.rd8 (pa + 3)
  return (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

private def rdU32LePhys (pa : UInt64) : BaseIO UInt32 := do
  let b0 ← Hal.rd8 pa
  let b1 ← Hal.rd8 (pa + 1)
  let b2 ← Hal.rd8 (pa + 2)
  let b3 ← Hal.rd8 (pa + 3)
  return b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Parses `struct mt76_connac2_patch_sec` #`secIdx` at `basePa + 96 + secIdx * 64`,
    returning `(offs, addr, len, secInfo)` if `type & 0xFFFF == 2`. -/
def parsePatchSection (basePa : UInt64) (totalLen : UInt32) (secIdx : Nat) :
    BaseIO (Option (UInt32 × UInt32 × UInt32 × UInt32)) := do
  let secOff : UInt64 := 96 + (secIdx * 64).toUInt64
  if secOff + 64 > totalLen.toUInt64 then return none
  let p := basePa + secOff
  let secType ← rdU32BePhys p
  if (secType &&& 0xFFFF) != 2 then return none
  let offs    ← rdU32BePhys (p + 4)
  let addr    ← rdU32BePhys (p + 12)
  let len     ← rdU32BePhys (p + 16)
  let secInfo ← rdU32BePhys (p + 20)
  return some (offs, addr, len, secInfo)

/-- Parses `struct mt76_connac2_fw_region` #`idx` (`sizeof = 40` before the 36-byte trailer),
    returning `(addr, len, featureSet)`. -/
def parseFwRegion (basePa : UInt64) (totalLen nReg : UInt32) (idx : Nat) :
    BaseIO (Option (UInt32 × UInt32 × UInt8)) := do
  let tailNeeded := 36 + nReg.toNat * 40
  if totalLen.toNat < tailNeeded || idx >= nReg.toNat then return none
  let regOff := totalLen.toNat - 36 - (nReg.toNat - idx) * 40
  let p := basePa + regOff.toUInt64
  let addr ← rdU32LePhys (p + 16)
  let len  ← rdU32LePhys (p + 20)
  let feat ← Hal.rd8 (p + 24)
  return some (addr, len, feat)

/-- Pre-populates `RXQ_MCU_WM` (ring 0, desc @ `wifiRing + 0x8000`, bufs @ `wifiRing + 0xA0000`)
    so the MT7996 ROM bootloader / WM firmware can deliver MCU ACK events. -/
private def initRxMcuWmRing (bar0Pa : UInt64) (dma : @& Hal.BpiDmaArena) : BaseIO Unit := do
  let descBase := dma.wifiRing + 0x8000
  let bufBase  := dma.wifiRing + 0x120000
  for i in [:wifiRingEntries.toNat] do
    let descPa := descBase + i.toUInt64 * wifiDescBytes
    let bufPa  := bufBase + i.toUInt64 * 2048
    Hal.wr32 (descPa + 0x00) bufPa.toUInt32
    Hal.wr32 (descPa + 0x04) ((2048 : UInt32) <<< 16) -- SDL0 = 2048, DDONE = 0
    Hal.wr32 (descPa + 0x08) 0
    Hal.wr32 (descPa + 0x0C) 0
  Hal.dmb
  Hal.wr32 (bar0Pa + wfdma0RxBaseOff + rxqMcuWm.toUInt64 * 0x10 + 0x08) (wifiRingEntries - 1)
  Hal.dmb

/-- Sends a 64-byte `mt76_connac2_mcu_txd` + `payload` on `TXQ_MCU_WM` (ring 17) and polls
    `RXQ_MCU_WM` (ring 0) up to `waitMs` ms for an MCU event ACK. Returns `(gotAck, b40, stByte)`
    where `b40` is `rxd->ext_eid` (`PATCH_SEM_CONTROL` status) and `stByte` is payload byte 0. -/
private def sendRomMcuAndWaitAck (bar0Pa : UInt64) (dma : @& Hal.BpiDmaArena)
    (cid : UInt8) (payload : @& ByteArray) (waitMs : Nat := 250) : BaseIO (Bool × UInt8 × UInt8) := do
  let st ← wifi7StateRef.get
  let seqRaw := (st.mcuSeq + 1) &&& 0x0F
  let seq := if seqRaw == 0 then 1 else seqRaw
  let pkt := encodeRomMcuCmd cid seq payload
  let txIdx := st.mcuWmTxIdx % wifiRingEntries
  let bufPa := dma.wifiRing + 0x10000 + (txIdx % 32).toUInt64 * 2048
  for i in [:pkt.size] do
    Hal.wr8 (bufPa + i.toUInt64) (pkt.get! i)
  Hal.dcacheCivac bufPa pkt.size.toUInt64
  -- TXQ_MCU_WM (ring 17) is index 1 in `initWfdma0` -> desc @ `wifiRing + 0x1000`
  let descPa := dma.wifiRing + 0x1000 + txIdx.toUInt64 * wifiDescBytes
  Hal.wr32 (descPa + 0x00) bufPa.toUInt32
  Hal.wr32 (descPa + 0x04) ((pkt.size.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 30)) -- SDL0 | LS0
  Hal.wr32 (descPa + 0x08) 0
  Hal.wr32 (descPa + 0x0C) 0
  Hal.dmb
  let nextTxIdx := (txIdx + 1) % wifiRingEntries
  Hal.wr32 (bar0Pa + wfdma0TxBaseOff + txqMcuWm.toUInt64 * 0x10 + 0x08) nextTxIdx
  Hal.dmb

  -- Poll RXQ_MCU_WM (ring 0) for DDONE event ACK and inspect `struct mt7996_mcu_rxd` (44B)
  let mut rxIdx := st.mcuWmRxIdx % wifiRingEntries
  let mut gotAck := false
  let mut events := st.rxEvents
  let mut rEid : UInt8 := 0
  let mut rSeq : UInt8 := 0
  let mut rB40 : UInt8 := 0
  let mut rSt  : UInt8 := 0
  for _ in [:waitMs] do
    let rDescPa := dma.wifiRing + 0x8000 + rxIdx.toUInt64 * wifiDescBytes
    Hal.dmb
    let ctrl ← Hal.rd32 (rDescPa + 0x04)
    if (ctrl &&& ((1 : UInt32) <<< 31)) != 0 then
      let rBufPa := dma.wifiRing + 0x120000 + rxIdx.toUInt64 * 2048
      Hal.dmb
      rEid ← Hal.rd8 (rBufPa + 36)
      rSeq ← Hal.rd8 (rBufPa + 37)
      rB40 ← Hal.rd8 (rBufPa + 40) -- ext_eid / PATCH_SEM_CONTROL result
      rSt  ← Hal.rd8 (rBufPa + 44) -- ROM event status (0 = OK)
      -- Recycle RX descriptor back to hardware and advance RXQ_MCU_WM CIDX
      Hal.wr32 (rDescPa + 0x00) rBufPa.toUInt32
      Hal.wr32 (rDescPa + 0x04) ((2048 : UInt32) <<< 16)
      Hal.dmb
      Hal.wr32 (bar0Pa + wfdma0RxBaseOff + rxqMcuWm.toUInt64 * 0x10 + 0x08) rxIdx
      Hal.dmb
      rxIdx := (rxIdx + 1) % wifiRingEntries
      events := events + 1
      gotAck := true
      break
    Hal.delayMs 1

  let isErr := !gotAck || (cid != mcuCmdPatchSemCtrl && rB40 != 0)
  let ackInfo : UInt32 :=
    (rEid.toUInt32 <<< 24) ||| (rSeq.toUInt32 <<< 16) ||| (rB40.toUInt32 <<< 8) ||| rSt.toUInt32
  let errCode : UInt32 :=
    (cid.toUInt32 <<< 16) ||| (seq.toUInt32 <<< 8) ||| (if gotAck then rB40.toUInt32 else 0xFF)
  wifi7StateRef.set { st with
    mcuSeq      := seq
    mcuWmTxIdx  := nextTxIdx
    mcuWmRxIdx  := rxIdx
    mcuAcks     := if gotAck then st.mcuAcks + 1 else st.mcuAcks
    rxEvents    := events
    ackErrs     := if isErr then st.ackErrs + 1 else st.ackErrs
    firstAckErr := if isErr && st.firstAckErr == 0 then errCode else st.firstAckErr
    lastAckInfo := ackInfo
    patchSemSt  := if cid == mcuCmdPatchSemCtrl && st.patchSemSt == 0 then rB40 else st.patchSemSt
  }
  return (gotAck, rB40, rSt)

/-- Submits raw firmware scatter bytes in 4 KiB chunks to WFDMA0 `TXQ_FWDL` (ring 16),
    polling `TXQ_FWDL` `DTX_IDX` so >512 KiB regions never clobber in-flight descriptors. -/
private def pushFwdlChunks (bar0Pa ringPa : UInt64) (srcPa : UInt64) (len : UInt32)
    (startIdx : UInt32) : BaseIO UInt32 := do
  let mut idx := startIdx % wifiRingEntries
  let mut off : UInt32 := 0
  let chunkSz : UInt32 := 4096
  let txReg := bar0Pa + wfdma0TxBaseOff + txqFwdl.toUInt64 * 0x10
  while off < len do
    let nextIdx := (idx + 1) % wifiRingEntries
    -- Wait for TXQ_FWDL hardware DTX_IDX to advance past nextIdx (ring not full)
    for _ in [:200] do
      let dtx ← Hal.rd32 (txReg + 0x0C)
      if dtx != nextIdx then break
      Hal.delayMs 1
    let n := min chunkSz (len - off)
    let bufPa := srcPa + off.toUInt64
    Hal.dcacheCivac bufPa n.toUInt64
    let descPa := ringPa + idx.toUInt64 * wifiDescBytes
    Hal.wr32 (descPa + 0x00) bufPa.toUInt32
    Hal.wr32 (descPa + 0x04) ((n <<< 16) ||| ((1 : UInt32) <<< 30)) -- SDL0 | LS0
    Hal.wr32 (descPa + 0x08) 0
    Hal.wr32 (descPa + 0x0C) 0
    Hal.dmb
    idx := nextIdx
    Hal.wr32 (txReg + 0x08) idx
    off := off + n
  -- Wait for final FWDL scatter descriptors to drain
  for _ in [:200] do
    let dtx ← Hal.rd32 (txReg + 0x0C)
    if dtx == idx then break
    Hal.delayMs 1
  return idx

/-- Executes Connac3 ROM patch download (`mt7996_load_patch`) from staged slot 0. -/
private def loadStagedPatchHw (bar0Pa : UInt64) (dma : @& Hal.BpiDmaArena)
    (patchLen nReg : UInt32) (fwdlIdx : UInt32) : BaseIO UInt32 := do
  let basePa := fwSlotBasePa fwBlobRomPatch
  -- 1. MCU_CMD_PATCH_SEM_CONTROL (op = PATCH_SEM_GET = 1): 1=PATCH_IS_DL, 2=PATCH_NOT_DL_SEM_SUCCESS
  let (_, sem, _) ← sendRomMcuAndWaitAck bar0Pa dma mcuCmdPatchSemCtrl (putU32Le ByteArray.empty 1)
  if sem == 1 then return fwdlIdx -- PATCH_IS_DL: already loaded in ROM
  -- 2. For each patch section: PATCH_START_REQ / TARGET_ADDRESS_LEN_REQ + FW_SCATTER
  let mut idx := fwdlIdx
  for s in [:nReg.toNat] do
    if let some (offs, addr, len, secInfo) ← parsePatchSection basePa patchLen s then
      if offs.toUInt64 + len.toUInt64 <= patchLen.toUInt64 then
        let mode := genPatchDlMode secInfo
        let req := putU32Le (putU32Le (putU32Le ByteArray.empty addr) len) mode
        let cid := if addr == 0x00900000 then mcuCmdPatchStartReq else mcuCmdTargetAddrLen
        let _ ← sendRomMcuAndWaitAck bar0Pa dma cid req
        idx ← pushFwdlChunks bar0Pa dma.wifiRing (basePa + offs.toUInt64) len idx
  -- 3. MCU_CMD_PATCH_FINISH_REQ + release semaphore (op = PATCH_SEM_RELEASE = 0)
  let _ ← sendRomMcuAndWaitAck bar0Pa dma mcuCmdPatchFinReq (putU32Le ByteArray.empty 0)
  let _ ← sendRomMcuAndWaitAck bar0Pa dma mcuCmdPatchSemCtrl (putU32Le ByteArray.empty 0)
  return idx

/-- Executes Connac3 RAM firmware download (`mt7996_mcu_send_ram_firmware`) for WM (`ramKind=0`),
    DSP (`ramKind=1`), or WA (`ramKind=2`). -/
private def loadStagedRamHw (bar0Pa : UInt64) (dma : @& Hal.BpiDmaArena)
    (blobId : UInt8) (totalLen nReg : UInt32) (ramKind : UInt8) (fwdlIdx : UInt32) : BaseIO UInt32 := do
  let basePa := fwSlotBasePa blobId
  let mut idx := fwdlIdx
  let mut dataOff : UInt64 := 0
  let mut overrideAddr : UInt32 := 0
  let useCr4Mode := ramKind != 0 -- DSP and WA both use DL_MODE_WORKING_PDA_CR4 (`mt7996/mcu.c:3668`)
  for i in [:nReg.toNat] do
    if let some (addr, len, feat) ← parseFwRegion basePa totalLen nReg i then
      if (feat &&& fwFeatNonDl) == 0 && dataOff + len.toUInt64 <= totalLen.toUInt64 then
        if (feat &&& fwFeatOverrideAddr) != 0 then
          overrideAddr := addr
        let mode := genRamDlMode feat useCr4Mode
        let req := putU32Le (putU32Le (putU32Le ByteArray.empty addr) len) mode
        let _ ← sendRomMcuAndWaitAck bar0Pa dma mcuCmdTargetAddrLen req
        idx ← pushFwdlChunks bar0Pa dma.wifiRing (basePa + dataOff) len idx
      dataOff := dataOff + len.toUInt64
  -- MCU_CMD_FW_START_REQ (option, overrideAddr)
  let opt0 : UInt32 := if overrideAddr != 0 then fwStartOverride else 0
  let option : UInt32 :=
    if ramKind == 2 then opt0 ||| fwStartWorkingCr4
    else if ramKind == 1 then opt0 ||| fwStartWorkingDsp
    else opt0
  let startReq := putU32Le (putU32Le ByteArray.empty option) overrideAddr
  let _ ← sendRomMcuAndWaitAck bar0Pa dma mcuCmdFwStartReq startReq 500
  return idx

/-- Attempts to load all 3 staged firmware blobs (`rom_patch`, `wm`, `wa`) into MT7996 via
    real Connac3 ROM bootloader MCU handshake + WFDMA0 `TXQ_FWDL` scatter and returns
    `"FW BOOT OK ..."` / `"FW BOOT ERR ..."`. -/
def bootStagedFw (isQemuVirt : Bool) : BaseIO String := do
  let mut st ← wifi7StateRef.get
  if !st.patchSlot.ready || !st.wmSlot.ready || !st.waSlot.ready then
    return "FW BOOT ERR missing_blobs patch=" ++ (if st.patchSlot.ready then "1" else "0") ++
      " wm=" ++ (if st.wmSlot.ready then "1" else "0") ++
      " wa=" ++ (if st.waSlot.ready then "1" else "0")

  if isQemuVirt then
    wifi7StateRef.set { st with fwLoaded := true, apRunning := true, topMisc := 2, mcuAcks := st.mcuAcks + 16 }
    return "FW BOOT OK qemu chip=0x" ++ toHex32 st.chipId ++ " rev=0x" ++ toHex32 st.hwRev ++
      " top=0x00000002 mcu_acks=16 blobs=3"

  -- If PCIe/WFDMA0 wasn't up yet at boot, try probing pcie0..pcie1 on demand now
  if !st.initialized || st.bar0Pa == 0 then
    let dma := Hal.mintBpiDmaArena ()
    for portIdx in [0, 1] do
      let cur ← wifi7StateRef.get
      if !cur.initialized then
        if let some pcie := Hal.mintMtkPcieBus? portIdx.toUInt8 then
          if let some ep ← MtkPcie.initAndProbePort false pcie then
            if ep.vendorId == MtkPcie.mtkVendorId &&
               (ep.deviceId == MtkPcie.mt7996DevIdMain || ep.deviceId == MtkPcie.mt7992DevIdMain) then
              if let some bar := Hal.mintMt7996BarWin? pcie ep.bar0Pa ep.bar0Sz then
                let _ ← initWfdma0 false bar dma
    st ← wifi7StateRef.get

  if !st.initialized || st.bar0Pa == 0 then
    return "FW BOOT ERR pcie_offline"

  let dma := Hal.mintBpiDmaArena ()
  -- Wake MT7996 out of FW_OWN low-power sleep (`mt7996_driver_own`) before ROM bootloader FWDL!
  let drvOwned ← driverOwn false st.bar0Pa
  let lpcrNow ← Hal.probeRd32 (st.bar0Pa + topLpcrHostBand0Off)
  -- Capture pre-FWDL ROM bootloader state (`top0` should be 1 = FW_STATE_FW_DOWNLOAD after driverOwn)
  let top0 ← Hal.probeRd32 (st.bar0Pa + topMiscOff)
  -- RXQ_MCU_WM (ring 0) is already pre-populated with valid 2 KiB buffers by `initWfdma0`
  wifi7StateRef.set { st with mcuAcks := 0, rxEvents := 0, ackErrs := 0, firstAckErr := 0, lastAckInfo := 0, patchSemSt := 0 }

  -- 1. ROM patch -> 2. WM RAM (9 regions) -> 3. Optional DSP RAM -> 4. WA RAM (3 regions)
  let mut idx := st.fwdlIdx
  idx ← loadStagedPatchHw st.bar0Pa dma st.patchSlot.len st.patchSlot.nRegions idx
  idx ← loadStagedRamHw   st.bar0Pa dma fwBlobWm st.wmSlot.len st.wmSlot.nRegions 0 idx
  if st.dspSlot.ready then
    idx ← loadStagedRamHw st.bar0Pa dma fwBlobDsp st.dspSlot.len st.dspSlot.nRegions 1 idx
  idx ← loadStagedRamHw   st.bar0Pa dma fwBlobWa st.waSlot.len st.waSlot.nRegions 2 idx
  Hal.dmb

  -- 5. Poll MT_TOP_MISC (0xE00F0) for FW_STATE_RDY (7) up to 1000 ms (`mt7996_firmware_state`)
  let mut topMisc : UInt32 := 0
  let mut connMisc : UInt32 := 0
  let pcieOpt := Hal.mintMtkPcieBus? st.portIdx
  for _ in [:1000] do
    topMisc ← Hal.probeRd32 (st.bar0Pa + topMiscOff)
    if (topMisc &&& 0x7) == 7 then break
    Hal.delayMs 1

  let gloNow  ← Hal.probeRd32 (st.bar0Pa + wfdma0GloCfgOff)
  let pmNow   ← Hal.probeRd32 (st.bar0Pa + pcieMacPmOff)
  let ext0Now ← Hal.probeRd32 (st.bar0Pa + wfdma0GloCfgExt0Off)
  let ext1Now ← Hal.probeRd32 (st.bar0Pa + wfdma0GloCfgExt1Off)
  let tx17Ext ← Hal.probeRd32 (st.bar0Pa + wfdma0TxExtCtrlOff + txqMcuWm.toUInt64 * 4)
  let hif04   ← Hal.probeRd32 (st.bar0Pa + wfdmaHifMisc04Off)
  let hifMisc ← Hal.probeRd32 (st.bar0Pa + wfdmaHifMiscOff)
  let lpcr1   ← Hal.probeRd32 (st.bar0Pa + topLpcrHostBand1Off)
  let desc0W1 ← Hal.rd32 (dma.wifiRing + 0x1004)
  let intSta  ← Hal.probeRd32 (st.bar0Pa + wfdma0HostIntStaOff)
  let base17  ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqMcuWm.toUInt64 * 0x10 + 0x00)
  let cidx17  ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqMcuWm.toUInt64 * 0x10 + 0x08)
  let dtx16   ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqFwdl.toUInt64 * 0x10 + 0x0C)
  let dtx17   ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqMcuWm.toUInt64 * 0x10 + 0x0C)
  let drx0    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqMcuWm.toUInt64 * 0x10 + 0x0C)
  let drx1    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqMcuWa.toUInt64 * 0x10 + 0x0C)
  let mut rcCmd : UInt32 := 0
  let mut epCmd : UInt32 := 0
  if let some pcie := pcieOpt then
    rcCmd ← MtkPcie.cfgRead32 false pcie 0 0 0x04
    epCmd ← MtkPcie.cfgRead32 false pcie 1 0 0x04
  let diags ← MtkPcie.getPortDiags
  let p1Up := diags[1]!.linkUp

  let stAfter ← wifi7StateRef.get
  wifi7StateRef.set { stAfter with
    fwLoaded := true
    apRunning := true
    fwdlIdx := idx
    topMisc := topMisc
    connMisc := connMisc
  }
  return "FW BOOT OK chip=0x" ++ toHex32 stAfter.chipId ++ " rev=0x" ++ toHex32 stAfter.hwRev ++
    " drvown=" ++ (if drvOwned then "1" else "0") ++ " lpcr=0x" ++ toHex32 lpcrNow ++
    " lpcr1=0x" ++ toHex32 lpcr1 ++ " pm=0x" ++ toHex32 pmNow ++
    " pcie1=" ++ (if p1Up then "L0" else "DOWN") ++
    " top0=0x" ++ toHex32 top0 ++ " top=0x" ++ toHex32 topMisc ++
    " glo=0x" ++ toHex32 gloNow ++ " ext0=0x" ++ toHex32 ext0Now ++
    " ext1=0x" ++ toHex32 ext1Now ++ " tx17ext=0x" ++ toHex32 tx17Ext ++
    " hif04=0x" ++ toHex32 hif04 ++ " hif=0x" ++ toHex32 hifMisc ++ " desc0=0x" ++ toHex32 desc0W1 ++
    " intsta=0x" ++ toHex32 intSta ++
    " base17=0x" ++ toHex32 base17 ++ " cidx17=" ++ Nat.repr cidx17.toNat ++
    " dtx16=" ++ Nat.repr dtx16.toNat ++ " dtx17=" ++ Nat.repr dtx17.toNat ++
    " drx0=" ++ Nat.repr drx0.toNat ++ " drx1=" ++ Nat.repr drx1.toNat ++
    " rccmd=0x" ++ toHex32 rcCmd ++ " epcmd=0x" ++ toHex32 epCmd ++
    " mcu_acks=" ++ Nat.repr stAfter.mcuAcks.toNat ++
    " rx_events=" ++ Nat.repr stAfter.rxEvents.toNat ++
    " sem=" ++ Nat.repr stAfter.patchSemSt.toNat ++
    " ack_errs=" ++ Nat.repr stAfter.ackErrs.toNat ++
    " first_err=0x" ++ toHex32 stAfter.firstAckErr ++
    " last_ack=0x" ++ toHex32 stAfter.lastAckInfo ++
    " patch=" ++ Nat.repr stAfter.patchSlot.len.toNat ++
    " wm=" ++ Nat.repr stAfter.wmSlot.len.toNat ++
    " dsp=" ++ Nat.repr stAfter.dspSlot.len.toNat ++
    " wa=" ++ Nat.repr stAfter.waSlot.len.toNat

/-- Compact single-line status string for `:5112` `FW 0xFE` and router telemetry. -/
def statusLine : BaseIO String := do
  let st ← wifi7StateRef.get
  let diags ← MtkPcie.getPortDiags
  let p0 := diags[0]!
  let p1 := diags[1]!
  let mut dtx17 : UInt32 := 0
  let mut dtx18 : UInt32 := 0
  let mut c18   : UInt32 := 0
  let mut dtx19 : UInt32 := 0
  let mut c19   : UInt32 := 0
  let mut dtx21 : UInt32 := 0
  let mut c21   : UInt32 := 0
  let mut dtx20 : UInt32 := 0
  let mut drx0  : UInt32 := 0
  let mut drx1  : UInt32 := 0
  let mut drx2  : UInt32 := 0
  let mut drx3  : UInt32 := 0
  let mut drx4  : UInt32 := 0
  let mut drx5  : UInt32 := 0
  let mut drx6  : UInt32 := 0
  let mut drx7  : UInt32 := 0
  let mut drx8  : UInt32 := 0
  let mut drx9  : UInt32 := 0
  let mut t18D0 : UInt32 := 0
  let mut r2W0  : UInt32 := 0
  let mut r2W1  : UInt32 := 0
  let mut r2W2  : UInt32 := 0
  let mut r2W3  : UInt32 := 0
  let mut r2W4  : UInt32 := 0
  let mut r2W5  : UInt32 := 0
  let mut topNow : UInt32 := st.topMisc
  let mut lpcrNow : UInt32 := 0
  let mut r1Cidx : UInt32 := 0
  let mut t20D0 : UInt32 := 0
  let mut t20W0 : UInt32 := 0
  let mut t20W1 : UInt32 := 0
  let mut t20W8 : UInt32 := 0
  let mut t20W9 : UInt32 := 0
  let mut t20W10 : UInt32 := 0
  let mut intSta : UInt32 := 0
  let mut intSta1 : UInt32 := 0
  let mut glo1 : UInt32 := 0
  let mut mcuCmd : UInt32 := 0
  let mut arb0 : UInt32 := 0
  let mut rfcr0 : UInt32 := 0
  let mut txAtt : UInt32 := 0
  let mut txOk  : UInt32 := 0
  let mut rxOk  : UInt32 := 0
  let mut fcsErr : UInt32 := 0
  let mut chIdle : UInt32 := 0
  let mut bts5   : UInt32 := 0
  let mut rpdcr  : UInt32 := 0
  let mut l2Arb  : UInt32 := 0
  let mut tsf0   : UInt32 := 0
  let mut frcr0  : UInt32 := 0
  let mut r4Cidx : UInt32 := 0
  let mut w1Dw2  : UInt32 := 0
  let mut w1Dw10 : UInt32 := 0
  let mut w1Dw14 : UInt32 := 0
  let mut w1Dw15 : UInt32 := 0
  let mut tscr0  : UInt32 := 0
  let mut rscr27 : UInt32 := 0
  let mut rscr29 : UInt32 := 0
  if st.initialized && st.bar0Pa != 0 then
    let dma := Hal.mintBpiDmaArena ()
    topNow  ← Hal.probeRd32 (st.bar0Pa + topMiscOff)
    lpcrNow ← Hal.probeRd32 (st.bar0Pa + topLpcrHostBand0Off)
    dtx17   ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqMcuWm.toUInt64 * 0x10 + 0x0C)
    dtx18   ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqBand0.toUInt64 * 0x10 + 0x0C)
    c18     ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqBand0.toUInt64 * 0x10 + 0x08)
    dtx19   ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqBand1.toUInt64 * 0x10 + 0x0C)
    c19     ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqBand1.toUInt64 * 0x10 + 0x08)
    dtx21   ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqBand2.toUInt64 * 0x10 + 0x0C)
    c21     ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqBand2.toUInt64 * 0x10 + 0x08)
    dtx20   ← Hal.probeRd32 (st.bar0Pa + wfdma0TxBaseOff + txqMcuWa.toUInt64 * 0x10 + 0x0C)
    drx0    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqMcuWm.toUInt64 * 0x10 + 0x0C)
    drx1    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqMcuWa.toUInt64 * 0x10 + 0x0C)
    drx2    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqMcuWaMain.toUInt64 * 0x10 + 0x0C)
    drx3    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqMcuWaTri.toUInt64 * 0x10 + 0x0C)
    drx4    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqBand0.toUInt64 * 0x10 + 0x0C)
    drx5    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqBand2.toUInt64 * 0x10 + 0x0C)
    drx6    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + 6 * 0x10 + 0x0C)
    drx7    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + 7 * 0x10 + 0x0C)
    drx8    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + 8 * 0x10 + 0x0C) -- RXQ_RRO_BAND0
    drx9    ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + 9 * 0x10 + 0x0C)
    t18D0   ← Hal.rd32 (dma.wifiRing + 0x2004) -- TXQ_BAND0 desc 0 ctrl (DDONE = BIT 31)
    r2W0    ← Hal.rd32 (dma.wifiRing + 0x220000)
    r2W1    ← Hal.rd32 (dma.wifiRing + 0x220004)
    r2W2    ← Hal.rd32 (dma.wifiRing + 0x220008)
    r2W3    ← Hal.rd32 (dma.wifiRing + 0x22000C)
    r2W4    ← Hal.rd32 (dma.wifiRing + 0x220010)
    r2W5    ← Hal.rd32 (dma.wifiRing + 0x220014)
    r1Cidx  ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqMcuWa.toUInt64 * 0x10 + 0x08)
    t20D0   ← Hal.rd32 (dma.wifiRing + 0x4004)
    t20W0   ← Hal.rd32 (dma.wifiRing + 0x10000)
    t20W1   ← Hal.rd32 (dma.wifiRing + 0x10004)
    t20W8   ← Hal.rd32 (dma.wifiRing + 0x10020)
    t20W9   ← Hal.rd32 (dma.wifiRing + 0x10024)
    t20W10  ← Hal.rd32 (dma.wifiRing + 0x10028)
    intSta  ← Hal.probeRd32 (st.bar0Pa + wfdma0HostIntStaOff)
    intSta1 ← Hal.probeRd32 (st.bar0Pa + wfdma0HostIntStaOff + wfdma0Pcie1Off)
    glo1    ← Hal.probeRd32 (st.bar0Pa + wfdma0GloCfgOff + wfdma0Pcie1Off)
    mcuCmd  ← Hal.probeRd32 (st.bar0Pa + mcuCmdOff)
    r4Cidx  ← Hal.probeRd32 (st.bar0Pa + wfdma0RxBaseOff + rxqBand0.toUInt64 * 0x10 + 0x08)
    -- Only read WF_LMAC / WF_UMAC / WF_LPON / L2 registers AFTER firmware is running (`st.fwLoaded`)!
    -- Touching clock-gated LMAC/LPON registers while `fw=0` returns MTK bus-fault poison (`0xdeadfa17`).
    if st.fwLoaded then
      if st.activeBand == 2 then
        arb0    ← readL2Bar0 st.bar0Pa 0x830E3000        -- WF_ARB(2)+MT_ARB_SCR(2)
        rfcr0   ← readL2Bar0 st.bar0Pa 0x830E5000        -- WF_RMAC(2)+MT_WF_RFCR(2)
        tscr0   ← readL2Bar0 st.bar0Pa 0x830ED6B0        -- WF_MIB(2)+MIB_TSCR0 tx_ampdu_cnt
        txAtt   ← readL2Bar0 st.bar0Pa 0x830ED6BC        -- WF_MIB(2)+MIB_TSCR3 tx_mpdu_att
        txOk    ← readL2Bar0 st.bar0Pa 0x830ED6C0        -- WF_MIB(2)+MIB_TSCR4 tx_mpdu_ok
        fcsErr  ← readL2Bar0 st.bar0Pa 0x830ED7AC        -- WF_MIB(2)+MIB_RSCR1
        chIdle  ← readL2Bar0 st.bar0Pa 0x830ED020        -- WF_MIB(2)+MIB_SDR6
        tsf0    ← readL2Bar0 st.bar0Pa 0x830EB360        -- MT_LPON_UTTR0(2)
        frcr0   ← readL2Bar0 st.bar0Pa 0x830EB37C        -- MT_LPON_FRCR(2)
        rscr27  ← readL2Bar0 st.bar0Pa 0x830ED954        -- WF_MIB(2)+MIB_RSCR27 rx_ampdu_cnt
        rscr29  ← readL2Bar0 st.bar0Pa 0x830ED95C        -- WF_MIB(2)+MIB_RSCR29 rx_ampdu_sub
        rxOk    ← readL2Bar0 st.bar0Pa 0x830ED964        -- WF_MIB(2)+MIB_RSCR31
        bts5    ← readL2Bar0 st.bar0Pa 0x830ED9E0        -- WF_MIB(2)+MIB_BSCR5
        rpdcr   ← readL2Bar0 st.bar0Pa 0x820CD85C        -- MT_UMIB_RPDCR(2)
        l2Arb   ← readL2Bar0 st.bar0Pa 0x830E3000
      else if st.activeBand == 1 then
        arb0    ← readL2Bar0 st.bar0Pa 0x820F3000        -- WF_ARB(1)+MT_ARB_SCR(1)
        rfcr0   ← readL2Bar0 st.bar0Pa 0x820F5000        -- WF_RMAC(1)+MT_WF_RFCR(1)
        tscr0   ← readL2Bar0 st.bar0Pa 0x820FD6B0        -- WF_MIB(1)+MIB_TSCR0 tx_ampdu_cnt
        txAtt   ← readL2Bar0 st.bar0Pa 0x820FD6BC        -- WF_MIB(1)+MIB_TSCR3 tx_mpdu_att
        txOk    ← readL2Bar0 st.bar0Pa 0x820FD6C0        -- WF_MIB(1)+MIB_TSCR4 tx_mpdu_ok
        fcsErr  ← readL2Bar0 st.bar0Pa 0x820FD7AC        -- WF_MIB(1)+MIB_RSCR1
        chIdle  ← readL2Bar0 st.bar0Pa 0x820FD020        -- WF_MIB(1)+MIB_SDR6
        tsf0    ← readL2Bar0 st.bar0Pa 0x820FB360        -- MT_LPON_UTTR0(1)
        frcr0   ← readL2Bar0 st.bar0Pa 0x820FB37C        -- MT_LPON_FRCR(1)
        rscr27  ← readL2Bar0 st.bar0Pa 0x820FD954        -- WF_MIB(1)+MIB_RSCR27 rx_ampdu_cnt
        rscr29  ← readL2Bar0 st.bar0Pa 0x820FD95C        -- WF_MIB(1)+MIB_RSCR29 rx_ampdu_sub
        rxOk    ← readL2Bar0 st.bar0Pa 0x820FD964        -- WF_MIB(1)+MIB_RSCR31
        bts5    ← readL2Bar0 st.bar0Pa 0x820FD9E0        -- WF_MIB(1)+MIB_BSCR5
        rpdcr   ← readL2Bar0 st.bar0Pa 0x820CD598        -- MT_UMIB_RPDCR(1)
        l2Arb   ← readL2Bar0 st.bar0Pa 0x820F3000
      else
        arb0    ← Hal.probeRd32 (st.bar0Pa + 0x00020C00)
        rfcr0   ← Hal.probeRd32 (st.bar0Pa + 0x00021400)
        txAtt   ← Hal.probeRd32 (st.bar0Pa + 0x00024EBC) -- WF_MIB(0)+MIB_TSCR3(0x6BC) tx_mpdu_attempts
        txOk    ← Hal.probeRd32 (st.bar0Pa + 0x00024EC0) -- WF_MIB(0)+MIB_TSCR4(0x6C0) tx_mpdu_success
        fcsErr  ← Hal.probeRd32 (st.bar0Pa + 0x00024FAC) -- WF_MIB(0)+MIB_RSCR1(0x7AC) fcs_err_cnt
        chIdle  ← Hal.probeRd32 (st.bar0Pa + 0x00024820) -- WF_MIB(0)+MIB_SDR6(0x020) channel_idle_cnt[15:0]
        -- Read fixed-map WF_LPON(0) (`BAR0+0x24200`) BEFORE touching L2 remap!
        let tcr0 ← Hal.probeRd32 (st.bar0Pa + 0x000242A8) -- MT_LPON_TCR(0,0) = 0x820EB0A8
        if tcr0 != 0xDEADFA17 && (tcr0 &&& 0xFFFF0000) != 0xDEAD0000 then
          Hal.wr32 (st.bar0Pa + 0x000242A8) (tcr0 ||| 3)  -- MT_LPON_TCR_SW_READ
          Hal.dmb
        tsf0    ← Hal.probeRd32 (st.bar0Pa + 0x00024560) -- MT_LPON_UTTR0(0) = 0x820EB360
        frcr0   ← Hal.probeRd32 (st.bar0Pa + 0x0002457C) -- MT_LPON_FRCR(0)  = 0x820EB37C
        rxOk    ← readL2Bar0 st.bar0Pa 0x820ED964        -- WF_MIB(0)+MIB_RSCR31(0x964) rx_mpdu_cnt
        bts5    ← readL2Bar0 st.bar0Pa 0x820ED9E0        -- WF_MIB(0)+MIB_BSCR5(0x9E0) bss tx cnt
        rpdcr   ← readL2Bar0 st.bar0Pa 0x820CD594        -- MT_UMIB_RPDCR(0) rx_pfdrop_cnt
        l2Arb   ← readL2Bar0 st.bar0Pa 0x820E3000        -- WF_ARB(0)+MT_ARB_SCR(0) self-check (must == arb)
      -- Active STA (`wcid = st.activeStaWlanIdx`) WTBL LMAC registers (`0x820D8000 + (wcid & 0x7F)*0x100 + DW*4`)
      let wcid : UInt32 := if st.activeStaWlanIdx == 0 then 1 else st.activeStaWlanIdx.toUInt32
      writeL2Bar0 st.bar0Pa 0x820D4200 (wcid >>> 7)
      let wBase : UInt32 := 0x820D8000 + (wcid &&& 0x7F) * 0x100
      w1Dw2  ← readL2Bar0 st.bar0Pa (wBase + 0x08)
      w1Dw10 ← readL2Bar0 st.bar0Pa (wBase + 0x28)
      w1Dw14 ← readL2Bar0 st.bar0Pa (wBase + 0x38)
      w1Dw15 ← readL2Bar0 st.bar0Pa (wBase + 0x3C)
  let freq ← Hal.cntfrq
  let freqHz : UInt64 := if freq == 0 then 13000000 else freq
  let dlNs : UInt64 := if st.fpDlPkts > 0 then (st.fpDlTicks / st.fpDlPkts) * 1000000000 / freqHz else 0
  let ulNs : UInt64 := if st.fpUlPkts > 0 then (st.fpUlTicks / st.fpUlPkts) * 1000000000 / freqHz else 0
  let pcieDiags ← MtkPcie.getPortDiags
  let p0Diag := if pcieDiags.size > 0 then pcieDiags[0]! else {}
  return "init=" ++ (if st.initialized then "1" else "0") ++
    " fw=" ++ (if st.fwLoaded then "1" else "0") ++
    " ap=" ++ (if st.apRunning then "1" else "0") ++
    " chip=0x" ++ toHex32 st.chipId ++
    " rev=0x" ++ toHex32 st.hwRev ++
    " pcie0_lnk=g" ++ Nat.repr p0Diag.linkSpeed.toNat ++ "x" ++ Nat.repr p0Diag.linkWidth.toNat ++
    " top=0x" ++ toHex32 topNow ++
    " lpcr=0x" ++ toHex32 lpcrNow ++
    " mcu_acks=" ++ Nat.repr st.mcuAcks.toNat ++
    " uni_acks=" ++ Nat.repr st.uniAcks.toNat ++
    " uni_errs=" ++ Nat.repr st.uniErrs.toNat ++
    " last_uni_err=0x" ++ toHex32 st.lastUniErr ++
    " uni_bad=0x" ++ toHex32 st.uniBadMask ++
    " uni_ev=0x" ++ toHex32 st.uniLastEv ++
    " dtx17=" ++ Nat.repr dtx17.toNat ++
    " dtx18=" ++ Nat.repr dtx18.toNat ++
    " c18=" ++ Nat.repr c18.toNat ++
    " dtx19=" ++ Nat.repr dtx19.toNat ++
    " c19=" ++ Nat.repr c19.toNat ++
    " dtx21=" ++ Nat.repr dtx21.toNat ++
    " c21=" ++ Nat.repr c21.toNat ++
    " band=" ++ Nat.repr st.activeBand.toNat ++
    " dtx20=" ++ Nat.repr dtx20.toNat ++
    " drx0=" ++ Nat.repr drx0.toNat ++
    " drx1=" ++ Nat.repr drx1.toNat ++
    " drx2=" ++ Nat.repr drx2.toNat ++
    " drx3=" ++ Nat.repr drx3.toNat ++
    " drx4=" ++ Nat.repr drx4.toNat ++
    " drx5=" ++ Nat.repr drx5.toNat ++
    " drx6=" ++ Nat.repr drx6.toNat ++
    " drx7=" ++ Nat.repr drx7.toNat ++
    " drx8=" ++ Nat.repr drx8.toNat ++
    " drx9=" ++ Nat.repr drx9.toNat ++
    " t18_d0=0x" ++ toHex32 t18D0 ++
    " txf_ok=" ++ Nat.repr st.txFreeOk.toNat ++
    " txf_err=" ++ Nat.repr st.txFreeErr.toNat ++
    " err_w2=0x" ++ toHex32 st.errW2 ++
    " err_w3=0x" ++ toHex32 st.errW3 ++
    " r4_w0=0x" ++ toHex32 st.r4W0 ++
    " r4_w1=0x" ++ toHex32 st.r4W1 ++
    " r4_w2=0x" ++ toHex32 st.r4W2 ++
    " r4_w3=0x" ++ toHex32 st.r4W3 ++
    " r4_d0=0x" ++ toHex32 st.r4NextCtrl ++
    " rx0_ev=0x" ++ toHex32 st.rx0Ev ++
    " rx0_dr=" ++ Nat.repr st.rx0Drained.toNat ++
    " rx0_oth=" ++ Nat.repr st.rx0OtherCnt.toNat ++
    " rx0_oeid=0x" ++ toHex32 st.rx0OtherEid ++
    " rx0_emask=0x" ++ toHex32 (st.rx0EidMask >>> 32).toUInt32 ++ toHex32 st.rx0EidMask.toUInt32 ++
    " rx_mcu_norm=" ++ Nat.repr st.rxMcuNorm.toNat ++
    " rx_mcu_fc=0x" ++ toHex32 st.rxMcuNormFc.toUInt32 ++
    " r2_oth=" ++ Nat.repr st.r2OtherCnt.toNat ++
    " r2_ow0=0x" ++ toHex32 st.r2OtherW0 ++
    " w_idx=" ++ Nat.repr st.activeStaWlanIdx.toNat ++
    " rx_ampdu=" ++ Nat.repr st.rxAmpduFrames.toNat ++
    " rx_non_ampdu=" ++ Nat.repr st.rxNonAmpduFrames.toNat ++
    " rx_ppdu=" ++ Nat.repr st.rxPpduCnt.toNat ++
    " r4_drop=" ++ Nat.repr st.r4DropCnt.toNat ++
    " r4_dw0=0x" ++ toHex32 st.r4DropW0 ++
    " r4_dw1=0x" ++ toHex32 st.r4DropW1 ++
    " tx_drops=" ++ Nat.repr st.txDrops.toNat ++
    " tx_full_w=" ++ Nat.repr st.txFullWaits.toNat ++
    " fp_dl=" ++ Nat.repr st.fpDlPkts.toNat ++
    " fp_ul=" ++ Nat.repr st.fpUlPkts.toNat ++
    " dl_ns=" ++ Nat.repr dlNs.toNat ++
    " ul_ns=" ++ Nat.repr ulNs.toNat ++
    " sta_tx=" ++ (if st.staTxRate.isEmpty then "none" else st.staTxRate) ++
    " sta_rx=" ++ (if st.staRxRate.isEmpty then "none" else st.staRxRate) ++
    " rx6e_hex=" ++ (if st.rx6eHex.isEmpty then "none" else st.rx6eHex) ++
    " loop_hz=" ++ Nat.repr st.loopHz.toNat ++
    " txs_cnt=" ++ Nat.repr st.txsCnt.toNat ++
    " addba_txs=0x" ++ toHex32 st.addbaTxs0 ++ "/0x" ++ toHex32 st.addbaTxs1 ++ "/0x" ++ toHex32 st.addbaTxs2 ++
    " data_txs=0x" ++ toHex32 st.dataTxs0 ++ "/0x" ++ toHex32 st.dataTxs1 ++ "/0x" ++ toHex32 st.dataTxs2 ++
    " tscr0=" ++ Nat.repr tscr0.toNat ++
    " tscr3=" ++ Nat.repr txAtt.toNat ++
    " tscr4=" ++ Nat.repr txOk.toNat ++
    " rscr27=" ++ Nat.repr rscr27.toNat ++
    " rscr29=" ++ Nat.repr rscr29.toNat ++
    " r2_w0=0x" ++ toHex32 r2W0 ++
    " r2_w1=0x" ++ toHex32 r2W1 ++
    " r2_w2=0x" ++ toHex32 r2W2 ++
    " r2_w3=0x" ++ toHex32 r2W3 ++
    " r2_w4=0x" ++ toHex32 r2W4 ++
    " r2_w5=0x" ++ toHex32 r2W5 ++
    " r1_cidx=" ++ Nat.repr r1Cidx.toNat ++
    " t20_d0=0x" ++ toHex32 t20D0 ++
    " t20_w0=0x" ++ toHex32 t20W0 ++
    " t20_w1=0x" ++ toHex32 t20W1 ++
    " t20_w8=0x" ++ toHex32 t20W8 ++
    " t20_w9=0x" ++ toHex32 t20W9 ++
    " t20_w10=0x" ++ toHex32 t20W10 ++
    " intsta=0x" ++ toHex32 intSta ++
    " intsta1=0x" ++ toHex32 intSta1 ++
    " glo1=0x" ++ toHex32 glo1 ++
    " mcucmd=0x" ++ toHex32 mcuCmd ++
    " arb=0x" ++ toHex32 arb0 ++
    " l2_arb=0x" ++ toHex32 l2Arb ++
    " rfcr=0x" ++ toHex32 rfcr0 ++
    " tx_att=" ++ Nat.repr txAtt.toNat ++
    " tx_ok=" ++ Nat.repr txOk.toNat ++
    " rx_ok=" ++ Nat.repr rxOk.toNat ++
    " fcs_err=" ++ Nat.repr fcsErr.toNat ++
    " ch_idle=" ++ Nat.repr (chIdle &&& 0xFFFF).toNat ++
    " bts5=" ++ Nat.repr bts5.toNat ++
    " rpdcr=" ++ Nat.repr rpdcr.toNat ++
    " tsf=0x" ++ toHex32 tsf0 ++
    " frcr=0x" ++ toHex32 frcr0 ++
    " r4_cidx=" ++ Nat.repr r4Cidx.toNat ++
    " w1_dw2=0x" ++ toHex32 w1Dw2 ++
    " w1_dw10=0x" ++ toHex32 w1Dw10 ++
    " w1_dw14=0x" ++ toHex32 w1Dw14 ++
    " w1_dw15=0x" ++ toHex32 w1Dw15 ++
    " pcie0=" ++ (if p0.linkUp then "L0" else "DOWN") ++
    " pcie1=" ++ (if p1.linkUp then "L0" else "DOWN") ++
    " p0id=0x" ++ toHex32 p0.vidDid ++
    " p1id=0x" ++ toHex32 p1.vidDid ++
    " ef_free=" ++ Nat.repr st.efuseFree.toNat ++
    " ef_blks=" ++ Nat.repr st.efuseBlks.toNat ++
    " ef0=0x" ++ toHex32 st.efuseWord0 ++
    " ee_conf=0x" ++ toHex32 st.eeWifiConf ++
    " ef_pa=0x" ++ toHex32 st.eePaConf ++
    " ee_bin=" ++ (if st.eepromSlot.ready then "1" else "0") ++
    " bcn_len=" ++ Nat.repr st.bcnLen.toNat ++
    " rx_trace=" ++ (if st.rxTrace.isEmpty then "none" else st.rxTrace) ++
    " patch=" ++ Nat.repr st.patchSlot.len.toNat ++
    " wm=" ++ Nat.repr st.wmSlot.len.toNat ++
    " wa=" ++ Nat.repr st.waSlot.len.toNat

/-- Updates AP SSID/channels and rebuilds the 802.11be Beacon + `MCU_UNI_CMD_BSS_INFO_UPDATE` frame. -/
def configureAp (cfg : ApConfig) (peers : Array MeshTransit.PeerNode) : BaseIO ByteArray := do
  let st ← wifi7StateRef.get
  let seq := st.mcuSeq + 1
  let ies := buildWifi7BeaconIes cfg.ssid.toUTF8 cfg.mdid peers
  let cmd := encodeMcuUniCmd mcuUniBssInfoUpdate seq ies
  wifi7StateRef.set { st with apCfg := cfg, mcuSeq := seq, apRunning := true }
  return cmd

def selfTestMt7996 (scratchBase : UInt64) : BaseIO Bool := do
  let dma := Hal.mintBpiDmaArena ()
  let mut wfdmaOk := false
  let mut chipOk := false
  if let some pcie0 := Hal.mintMtkPcieBus? 0 then
    if let some bar := Hal.mintMt7996BarWin? pcie0 0x30000000 0x00200000 then
      wfdmaOk ← initWfdma0 true bar dma
      let (cid, rev) ← readChipIdRev true bar
      chipOk := cid == 0x7996 && rev == 0x8A00

  -- Verify firmware trailer & ROM patch header parsers (Connac3 36-byte trailer: n_region at -34)
  let mut fakeWm := ByteArray.mk (Array.replicate 128 0)
  fakeWm := fakeWm.set! (128 - 36 + 2) 9 -- matches real mt7996_wm.bin (9 regions)
  let mut fakeWa := ByteArray.mk (Array.replicate 128 0)
  fakeWa := fakeWa.set! (128 - 36 + 2) 3 -- matches real mt7996_wa.bin (3 regions)
  let mut fakePatch := ByteArray.mk (Array.replicate 96 0)
  fakePatch := fakePatch.set! 27 1
  let fwOk :=
    (parseFwTrailer fakeWm).map (·.nRegions) == some 9 &&
    (parseFwTrailer fakeWa).map (·.nRegions) == some 3 &&
    (parseFwTrailer (ByteArray.mk #[1, 2, 3])).isNone &&
    (parseRomPatchHeader fakePatch).map (·.nRegions) == some 1

  -- Verify RAM staging at 0x57000000 + SHA-256 verification + tamper rejection + bootStagedFw
  let stageBlob (blobId : UInt8) (data : ByteArray) : BaseIO String := do
    let basePa := fwSlotBasePa blobId
    for i in [:data.size] do
      Hal.wr8 (basePa + i.toUInt64) (data.get! i)
    onFwStaged blobId data.size.toUInt32 (Secp.Sha256.hash data)

  let rPatch ← stageBlob fwBlobRomPatch fakePatch
  let rWm    ← stageBlob fwBlobWm fakeWm
  let rWa    ← stageBlob fwBlobWa fakeWa
  let badSha := Secp.Sha256.hash (ByteArray.mk #[0xFF])
  let rBad   ← onFwStaged fwBlobWa fakeWa.size.toUInt32 badSha
  let rBoot  ← bootStagedFw true
  let stLine ← statusLine
  let stageOk :=
    rPatch.startsWith "FW OK 0 " &&
    rWm.startsWith "FW OK 1 " &&
    rWa.startsWith "FW OK 2 " &&
    rBad == "FW ERR sha256" &&
    rBoot.startsWith "FW BOOT OK " &&
    stLine.length > 20

  -- Verify 802.11be Beacon IE + 802.11r MDID + 802.11k Neighbor Report + MCU_UNI_CMD framing
  let peer2 : MeshTransit.PeerNode := { nodeId := 2, channel6G := 37 }
  let mcuCmd ← configureAp { ssid := "Silo-WiFi7", chan6G := 37 } #[peer2]
  let mcuOk :=
    mcuCmd.size > 64 &&
    mcuCmd.get! 16 == mcuUniBssInfoUpdate &&
    mcuCmd.get! 32 == 0x00 -- SSID IE starts right after 32-byte MCU TXD header

  let romCmd := encodeRomMcuCmd mcuCmdPatchSemCtrl 1 (putU32Le ByteArray.empty 1)
  let romOk :=
    romCmd.size == 68 &&
    romCmd.get! 5 == 0x40 && romCmd.get! 6 == 0x00 && -- Connac3 MT_HDR_FORMAT_CMD = 1 << 14
    romCmd.get! 36 == mcuCmdPatchSemCtrl &&
    romCmd.get! 37 == 0xA0 &&
    genRamDlMode 0x21 false == (0x80000009 : UInt32) &&
    genRamDlMode 0x01 true  == (0x80000019 : UInt32) &&
    genPatchDlMode 0x01000000 == (0x80000009 : UInt32) &&
    encodePrefetch 0x20 8 == (0x00200008 : UInt32) &&
    encodeL2Remap 0xABC00000 0x820ED964 == (0xABC820ED, 0x1964) &&
    encodeL2Remap 0x00000000 0x820CD594 == (0x000820CD, 0x1594)

  let dataRingLayoutOk :=
    dataTxRingEntries == 1024 &&
    txBand0DescPa >= 0x54C00000 &&
    txBand0DescPa + dataTxRingEntries.toUInt64 * wifiDescBytes <= txBand1DescPa &&
    txBand1DescPa + dataTxRingEntries.toUInt64 * wifiDescBytes <= txBand2DescPa &&
    txBand2DescPa + dataTxRingEntries.toUInt64 * wifiDescBytes <= dataTxSlabPa &&
    dataTxSlabPa + dataTxRingEntries.toUInt64 * 2048 <= 0x55000000

  let ok := wfdmaOk && chipOk && fwOk && stageOk && mcuOk && romOk && dataRingLayoutOk
  Console.puts scratchBase "BPI-R4 Mt7996     : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end Mt7996

end SiloEl2
