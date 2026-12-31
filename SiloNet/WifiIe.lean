import SiloNet.Packet
import SiloNet.Wpa3Sae

/-! # SiloNet.WifiIe — Pure IEEE 802.11 / Wi-Fi 4/5/6/7 Information Element & MLME Frame Builders

Hardware-agnostic 802.11 Beacon, Probe Response, Auth (Open & WPA3-SAE), Assoc Response,
RSN/RSNXE, RNR, Basic MLE, WMM, HT/VHT/HE/EHT IE builders and 5/6 GHz center-channel math.
Zero MMIO, zero `Mt7996Mcu` / `Hal` / `BaseIO` dependencies. -/

namespace SiloNet

namespace WifiIe

open SiloNet.Packet

def bcastMac : ByteArray := Packet.bcastMac
def defaultApBssid : ByteArray := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x02]

/-! ## 1. Pure 5 GHz & 6 GHz Center-Channel Math -/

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

/-! ## 2. 802.11 Information Element Builders -/

/-- Standard 22-byte WPA2-PSK (AES-CCMP) RSN Information Element (Tag 48). -/
def buildRsnIe : ByteArray :=
  let b := ByteArray.emptyWithCapacity 22
  let b := ((b.push 0x30).push 20).push 0x01 |>.push 0x00
  let b := push32Be b 0x000FAC04 -- Group cipher: CCMP-128
  let b := (b.push 0x01).push 0x00
  let b := push32Be b 0x000FAC04 -- Pairwise cipher: CCMP-128
  let b := (b.push 0x01).push 0x00
  let b := push32Be b 0x000FAC02 -- AKM: PSK (WPA2-PSK)
  (b.push 0x00).push 0x00        -- RSN Capabilities

/-- Standard 28-byte WPA3-SAE (AES-CCMP + PMF Required + BIP-CMAC-128) RSN IE (Tag 48). -/
def buildRsnIeSae : ByteArray :=
  let b := ByteArray.emptyWithCapacity 28
  let b := ((b.push 0x30).push 26).push 0x01 |>.push 0x00
  let b := push32Be b 0x000FAC04 -- Group cipher: CCMP-128
  let b := (b.push 0x01).push 0x00
  let b := push32Be b 0x000FAC04 -- Pairwise cipher: CCMP-128
  let b := (b.push 0x01).push 0x00
  let b := push32Be b 0x000FAC08 -- AKM: SAE (WPA3-Personal)
  let b := (b.push 0xC0).push 0x00 -- RSN Capabilities: MFPR|MFPC (0x00C0 LE)
  let b := (b.push 0x00).push 0x00 -- PMKID Count: 0
  push32Be b 0x000FAC06          -- Group Management Cipher: BIP-CMAC-128

/-- 3-byte RSNXE IE (Tag 244 = 0xF4, Len 1, H2E bit 5 = 0x20). -/
def buildRsnxeIe : ByteArray :=
  ByteArray.mk #[0xF4, 0x01, 0x20]

/-- IEEE 802.11ax/be non-MLD Co-Located 6 GHz Reduced Neighbor Report (RNR) IE (tag 0xC9, `TBTT Info Length = 9`),
    setting `SAME_SSID (0x02) | MEMBER_CO_LOCATED_ESS (0x10) | CO_LOCATED_AP (0x40) = 0x52`. -/
def buildColocatedRnr6gIe (bssid6g : @& ByteArray) (channel6g : UInt8) (bwMhz : UInt16 := 160) : ByteArray := Id.run do
  let opClass : UInt8 :=
    if bwMhz >= 320 then 137
    else if bwMhz >= 160 then 134
    else if bwMhz >= 80 then 133
    else if bwMhz >= 40 then 132
    else 131
  let mut f := ByteArray.emptyWithCapacity 15
  f := (f.push 0xC9).push 13         -- Tag 201 (RNR), Length 13
  f := (f.push 0x00).push 0x09       -- TBTT Info Header: count=0 (1 entry), len=9 (non-MLD co-located 6 GHz)
  f := f.push opClass
  f := f.push channel6g
  f := f.push 0xFF                   -- TBTT Offset (unknown)
  for i in [:6] do f := f.push (byteAt bssid6g i)
  f := f.push 0x52                   -- BSS Params: Same SSID | Member of 2.4/5G Co-Located ESS | Co-Located AP
  f := f.push 0xFE                   -- 20 MHz PSD: -1 dBm/MHz
  return f

/-- IEEE 802.11ax/be Reduced Neighbor Report (RNR) IE (tag 0xC9) advertising a co-located
    6 GHz MLO partner AP (MLD ID 0, link ID 1, opClass 134 for 160 MHz / 137 for 320 MHz). -/
def buildRnr6gIe (bssid6g : @& ByteArray) (channel6g : UInt8) (bwMhz : UInt16 := 160) : ByteArray := Id.run do
  let opClass : UInt8 :=
    if bwMhz >= 320 then 137
    else if bwMhz >= 160 then 134
    else if bwMhz >= 80 then 133
    else if bwMhz >= 40 then 132
    else 131
  let mut f := ByteArray.emptyWithCapacity 18
  f := (f.push 0xC9).push 16         -- Tag 201 (RNR), Length 16
  f := (f.push 0x00).push 0x0C       -- TBTT Info Header: count=0 (1 entry), len=12
  f := f.push opClass
  f := f.push channel6g
  f := f.push 0xFF                   -- TBTT Offset (unknown)
  for i in [:6] do f := f.push (byteAt bssid6g i)
  f := f.push 0x42                   -- BSS Params: Same SSID (BIT 1) | Co-Located AP (BIT 6)
  f := f.push 0xFE                   -- 20 MHz PSD: -1 dBm/MHz (signed 0.5 dBm/MHz)
  f := f.push 0x00                   -- MLD Parameters: MLD ID 0
  f := f.push 0x01                   -- MLD Parameters: Link ID 1, BSS Param Change Count 0
  f := f.push 0x00                   -- MLD Parameters: reserved / flags
  return f

/-- IEEE 802.11be Basic Multi-Link Element (tag 0xFF, ext 0x6B) carrying the shared MLD MAC,
    per-link ID Info, BSS Parameters Change Count, EML Capabilities, and MLD Capabilities. -/
def buildBasicMleIe (mldMac : @& ByteArray) (linkId : UInt8) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 18
  f := ((f.push 0xFF).push 16).push 0x6B -- Extension Tag 255, Len 16, Ext ID 107 (Multi-Link)
  f := (f.push 0xB0).push 0x01           -- Basic MLE (type=0), Presence: LinkID|BSSParamCC|EMLCap|MLDCap
  f := f.push 13                         -- Common Info Length: 1 + 6 + 1 + 1 + 2 + 2 = 13
  for i in [:6] do f := f.push (byteAt mldMac i)
  f := f.push (linkId &&& 0x0F)          -- Link ID Info
  f := f.push 0x00                       -- BSS Parameters Change Count
  f := (f.push 0x00).push 0x00           -- EML Capabilities
  f := (f.push 0x01).push 0x00           -- MLD Capabilities & Operations (Max Simultaneous Links = 1 -> 2 links)
  return f

/-- Standard 24-byte WMM Parameter Element (`00:50:F2:02:01:01`) for BE/BK/VI/VO QoS. -/
def buildWmmParamIe : ByteArray :=
  ByteArray.mk #[
    0xDD, 24, 0x00, 0x50, 0xF2, 0x02, 0x01, 0x01, 0x00, 0x00,
    0x03, 0xA4, 0x40, 0x00, -- AC_BE: AIFSN=3, CWmin=4, CWmax=10, TXOP=64 (2.0 ms)
    0x27, 0xA4, 0x00, 0x00, -- AC_BK: AIFSN=7, CWmin=4, CWmax=10, TXOP=0
    0x42, 0x43, 0x5E, 0x00, -- AC_VI: AIFSN=2, CWmin=3, CWmax=4, TXOP=94
    0x62, 0x32, 0x2F, 0x00  -- AC_VO: AIFSN=2, CWmin=2, CWmax=3, TXOP=47
  ]

/-- Appends Country + HT/VHT (2.4/5 GHz) + HE (+ 6 GHz Op/Cap/TPE) + EHT (80/160/320 MHz) + WMM IEs. -/
def appendWifi7Ies (f : ByteArray) (channel : UInt8) (includeOp : Bool) (bwMhz : UInt16 := 80)
    (includeCountry : Bool := true) (ehtEn : Bool := true) (is6g : Bool := false) : ByteArray := Id.run do
  let is5G := !is6g && channel >= 36
  let isHigh := is5G || is6g
  let is320 := is6g && bwMhz >= 320
  let is160 := (is6g && bwMhz >= 160) ||
    (is5G && bwMhz >= 160 && ((channel >= 36 && channel <= 64) || (channel >= 100 && channel <= 128)))
  let center80 := if is6g then centerChan6g80 channel else centerChan80 channel
  let center160 := if is6g then centerChan6g160 channel else centerChan160 channel
  let center320 := centerChan6g320 channel
  let mut out := f
  -- Country IE (tag 0x07, "US ", Beacon/ProbeResp only — omitted in AssocResp)
  if includeOp && includeCountry then
    if is6g then
      let opClass : UInt8 := if is320 then 137 else 134
      out := appendBytes out (ByteArray.mk #[0x07, 6, 0x55, 0x53, 0x20, 0xC9, opClass, 0x00])
    else
      let firstCh : UInt8 :=
        if is5G then (if channel >= 149 then 149 else if channel >= 100 then 100 else 36) else 1
      let numCh   : UInt8 := if is5G then (if channel >= 149 then 5 else if is160 then 8 else 4) else 11
      let maxPwr  : UInt8 := if is5G then 30 else 20
      out := appendBytes out (ByteArray.mk #[0x07, 6, 0x55, 0x53, 0x20, firstCh, numCh, maxPwr])
  -- HT & VHT IEs are strictly forbidden on 6 GHz (IEEE 802.11ax/be)
  if !is6g then
    let mut htCap := ByteArray.emptyWithCapacity 28
    htCap := (htCap.push 0x2D).push 26
    htCap := push16Le htCap (if is5G then 0x09EF else 0x016D)
    htCap := htCap.push 0x17
    htCap := (((htCap.push 0xFF).push 0xFF).push (if is5G then 0xFF else 0x00)).push 0
    for _ in [:19] do htCap := htCap.push 0
    out := appendBytes out htCap
    if includeOp then
      let mut htOp := ByteArray.emptyWithCapacity 24
      htOp := (htOp.push 0x3D).push 22
      htOp := (htOp.push channel).push (if is5G then 0x05 else 0x00)
      for _ in [:20] do htOp := htOp.push 0
      out := appendBytes out htOp
    if is5G then
      let mut vhtCap := ByteArray.emptyWithCapacity 14
      vhtCap := (vhtCap.push 0xBF).push 12
      vhtCap := push16Le vhtCap (if is160 then 0x01F6 else 0x01B2)
      vhtCap := push16Le vhtCap 0x0380
      vhtCap := push16Le vhtCap 0xFFEA
      vhtCap := push16Le vhtCap 0x0000
      vhtCap := push16Le vhtCap 0xFFEA
      vhtCap := push16Le vhtCap 0x0000
      out := appendBytes out vhtCap
      if includeOp then
        let mut vhtOp := ByteArray.emptyWithCapacity 7
        vhtOp := (vhtOp.push 0xC0).push 5
        vhtOp := ((vhtOp.push 1).push center80).push (if is160 then center160 else 0)
        vhtOp := push16Le vhtOp 0xFFFC
        out := appendBytes out vhtOp
  -- HE Capabilities (tag 0xFF, ext 0x23, 22B or 26B for 160/320MHz)
  let mut heCap := ByteArray.emptyWithCapacity 28
  heCap := ((heCap.push 0xFF).push (if is160 then 26 else 22)).push 0x23
  heCap := appendBytes heCap (ByteArray.mk #[0x01, 0x00, 0x44, 0x1A, 0x40, 0x00])
  heCap := appendBytes heCap (ByteArray.mk #[if is160 then 0x0C else if isHigh then 0x04 else 0x02, 0x22, 0xC2, 0, 0, 0, 0, 0x04, 0, 0, 0])
  let heMcs : UInt16 := if isHigh then 0xFFEA else 0xFFFA
  heCap := push16Le heCap heMcs
  heCap := push16Le heCap heMcs
  if is160 then
    heCap := push16Le heCap heMcs
    heCap := push16Le heCap heMcs
  out := appendBytes out heCap
  -- HE Operation (tag 0xFF, ext 0x24)
  if includeOp then
    if is6g then
      out := appendBytes out (ByteArray.mk #[0xFF, 12, 0x24, 0xF4, 0x3F, 0x02, 0x01, 0xFC, 0xFF,
        channel, if is160 then 0x03 else 0x02, center80, if is160 then center160 else 0x00, 0x00])
    else
      out := appendBytes out (ByteArray.mk #[0xFF, 7, 0x24, 0xF4, 0x3F, 0x00, 0x01, 0xFC, 0xFF])
  -- HE 6 GHz Band Capabilities IE (tag 0xFF, ext 0x3B) + TPE IE (tag 0xC3)
  if is6g then
    out := appendBytes out (ByteArray.mk #[0xFF, 0x03, 0x3B, 0x37, 0x1B])
    if includeOp then
      let pwrCnt : UInt8 := if is320 then 4 else if is160 then 3 else 2
      let tpeInfo : UInt8 := ((3 : UInt8) <<< 3) ||| pwrCnt
      let nPsd : Nat := pwrCnt.toNat + 1
      let mut tpe := ByteArray.emptyWithCapacity (3 + nPsd)
      tpe := ((tpe.push 0xC3).push (1 + nPsd).toUInt8).push tpeInfo
      for _ in [:nPsd] do tpe := tpe.push 0xFE
      out := appendBytes out tpe
  -- EHT Capabilities (tag 0xFF, ext 0x6C) + EHT Operation (ext 0x6A) on 5 GHz & 6 GHz
  if isHigh && ehtEn then
    let ehtLen : UInt8 := if is320 then 21 else if is160 then 18 else 15
    let mut ehtCap := ByteArray.emptyWithCapacity 24
    ehtCap := ((ehtCap.push 0xFF).push ehtLen).push 0x6C
    ehtCap := appendBytes ehtCap (ByteArray.mk #[0x80, 0x01])
    ehtCap := appendBytes ehtCap (ByteArray.mk #[if is320 then 0xEE else 0xEC, if is320 then 0x6D else 0x0D, if is320 then 0x92 else 0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ehtCap := appendBytes ehtCap (ByteArray.mk #[0x33, 0x33, 0x33])
    if is160 then
      ehtCap := appendBytes ehtCap (ByteArray.mk #[0x33, 0x33, 0x33])
    if is320 then
      ehtCap := appendBytes ehtCap (ByteArray.mk #[0x33, 0x33, 0x33])
    out := appendBytes out ehtCap
    if includeOp then
      let ehtCtrl : UInt8 := if is320 then 0x04 else if is160 then 0x03 else 0x02
      let ehtCcfs0 : UInt8 := if is320 then center160 else center80
      let ehtCcfs1 : UInt8 := if is320 then center320 else if is160 then center160 else 0x00
      out := appendBytes out (ByteArray.mk #[0xFF, 9, 0x6A, 0x01, 0x11, 0x00, 0x00, 0x00,
        ehtCtrl, ehtCcfs0, ehtCcfs1])
  -- Extended Capabilities IE (tag 0x7F, 8B) + WMM Parameter Element
  out := appendBytes out (ByteArray.mk #[0x7F, 8, 0x04, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x40])
  out := appendBytes out buildWmmParamIe
  return out

/-! ## 3. 802.11 MLME Frame Builders & Tri-Band Profiles -/

/-- Builds an 802.11 Beacon (`isBeacon = true`) or Probe Response (`isBeacon = false`) frame. -/
def buildBeaconOrProbeResp (isBeacon : Bool) (dstMac : @& ByteArray) (ssid : String)
    (channel : UInt8) (seq : UInt16) (bwMhz : UInt16 := 80) (ehtEn : Bool := true)
    (useSae : Bool := false) (is6g : Bool := false)
    (bssid : @& ByteArray := defaultApBssid) (extraIes : @& ByteArray := ByteArray.empty) : ByteArray := Id.run do
  let isHigh := is6g || channel >= 36
  let ssidBytes := ssid.toUTF8
  let mut f := ByteArray.emptyWithCapacity (232 + ssidBytes.size + extraIes.size)
  f := (f.push (if isBeacon then 0x80 else 0x50)).push 0x00
  f := push16Le f 0
  for i in [:6] do f := f.push (if isBeacon then 0xFF else byteAt dstMac i)
  for i in [:6] do f := f.push (byteAt bssid i)
  for i in [:6] do f := f.push (byteAt bssid i)
  f := push16Le f (seq <<< 4)
  for _ in [:8] do f := f.push 0
  f := push16Le f 100
  f := push16Le f (if isHigh then 0x0011 else 0x0431)
  f := (f.push 0x00).push ssidBytes.size.toUInt8
  for i in [:ssidBytes.size] do f := f.push (byteAt ssidBytes i)
  if isHigh then
    f := appendBytes f (ByteArray.mk #[0x01, 8, 0x8C, 0x12, 0x98, 0x24, 0xB0, 0x48, 0x60, 0x6C])
  else
    f := appendBytes f (ByteArray.mk #[0x01, 8, 0x82, 0x84, 0x8B, 0x96, 0x0C, 0x12, 0x18, 0x24])
    f := appendBytes f (ByteArray.mk #[0x03, 1, channel])
    f := appendBytes f (ByteArray.mk #[0x32, 4, 0x30, 0x48, 0x60, 0x6C])
  if useSae then
    f := appendBytes f buildRsnIeSae
    f := appendBytes f buildRsnxeIe
  else
    f := appendBytes f buildRsnIe
  f := appendWifi7Ies f channel true bwMhz true ehtEn is6g
  if extraIes.size > 0 then
    f := appendBytes f extraIes
  return f

/-- Configuration for one BSS/band in a concurrent tri-band AP setup. -/
structure BssProfile where
  bandIdx : UInt8
  bssIdx  : UInt8
  ssid    : String
  bssid   : ByteArray
  channel : UInt8
  bwMhz   : UInt16
  ehtEn   : Bool
  useSae  : Bool
  is6g    : Bool
  mloEn   : Bool
  linkId  : UInt8
  mldMac  : ByteArray
  deriving Inhabited

/-- Concurrent tri-band configuration: plain 2.4 GHz WPA2-PSK (`fralex-2g`) +
    Wi-Fi 7 MLO 5+6 GHz WPA3-SAE (`fralex-next`). -/
structure TriBandProfile where
  mldMac : ByteArray
  bss2g  : BssProfile
  bss5g  : BssProfile
  bss6g  : BssProfile
  deriving Inhabited

def defaultMldMac : ByteArray := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x10]

def defaultTriBandProfile : TriBandProfile :=
  let mld := defaultMldMac
  { mldMac := mld
    bss2g := {
      bandIdx := 0, bssIdx := 0, ssid := "fralex-2g"
      bssid := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x00]
      channel := 6, bwMhz := 20, ehtEn := false, useSae := false, is6g := false
      mloEn := false, linkId := 0, mldMac := ByteArray.empty
    }
    bss5g := {
      bandIdx := 1, bssIdx := 1, ssid := "fralex-next"
      bssid := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x01]
      channel := 36, bwMhz := 160, ehtEn := true, useSae := true, is6g := false
      mloEn := true, linkId := 0, mldMac := mld
    }
    bss6g := {
      bandIdx := 2, bssIdx := 2, ssid := "fralex-next"
      bssid := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x02]
      channel := 37, bwMhz := 160, ehtEn := true, useSae := true, is6g := true
      mloEn := true, linkId := 1, mldMac := mld
    } }

/-- Builds the 3 beacons `(bcn2g, bcn5g, bcn6g)` for a concurrent tri-band profile. -/
def buildTriBandBeacons (profile : TriBandProfile := defaultTriBandProfile)
    (seq : UInt16 := 0) : ByteArray × ByteArray × ByteArray :=
  let b2 := profile.bss2g
  let b5 := profile.bss5g
  let b6 := profile.bss6g
  let bcn2g := buildBeaconOrProbeResp true bcastMac b2.ssid b2.channel seq b2.bwMhz b2.ehtEn b2.useSae b2.is6g b2.bssid
  let extra5g :=
    if b5.mloEn then
      appendBytes (buildRnr6gIe b6.bssid b6.channel b6.bwMhz) (buildBasicMleIe profile.mldMac b5.linkId)
    else ByteArray.empty
  let bcn5g := buildBeaconOrProbeResp true bcastMac b5.ssid b5.channel seq b5.bwMhz b5.ehtEn b5.useSae b5.is6g b5.bssid extra5g
  let extra6g :=
    if b6.mloEn then buildBasicMleIe profile.mldMac b6.linkId
    else ByteArray.empty
  let bcn6g := buildBeaconOrProbeResp true bcastMac b6.ssid b6.channel seq b6.bwMhz b6.ehtEn b6.useSae b6.is6g b6.bssid extra6g
  (bcn2g, bcn5g, bcn6g)

/-- Builds an 802.11 Authentication response/rejection frame. -/
def buildAuthRejectResp (dstMac : @& ByteArray) (seq : UInt16) (authAlg authSeq status : UInt16)
    (extraU16? : Option UInt16 := none) (bssid : @& ByteArray := defaultApBssid) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 32
  f := (f.push 0xB0).push 0x00
  f := push16Le f 0
  for i in [:6] do f := f.push (byteAt dstMac i)
  for i in [:6] do f := f.push (byteAt bssid i)
  for i in [:6] do f := f.push (byteAt bssid i)
  f := push16Le f (seq <<< 4)
  f := push16Le f authAlg
  f := push16Le f authSeq
  f := push16Le f status
  match extraU16? with
  | some v => f := push16Le f v
  | none => pure ()
  return f

def buildAuthResp (dstMac : @& ByteArray) (seq : UInt16)
    (bssid : @& ByteArray := defaultApBssid) : ByteArray :=
  buildAuthRejectResp dstMac seq 0 2 0 none bssid

/-- Builds an 802.11 SAE Commit Authentication frame (authAlg=3, authSeq=1, group=19, scalar[32], elem[64]). -/
def buildSaeCommitResp (dstMac : @& ByteArray) (seq : UInt16) (isH2e : Bool)
    (scalar elemX elemY : Wpa3Sae.U256) (bssid : @& ByteArray := defaultApBssid) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 128
  f := (f.push 0xB0).push 0x00
  f := push16Le f 0
  for i in [:6] do f := f.push (byteAt dstMac i)
  for i in [:6] do f := f.push (byteAt bssid i)
  for i in [:6] do f := f.push (byteAt bssid i)
  f := push16Le f (seq <<< 4)
  f := push16Le f 3 -- SAE
  f := push16Le f 1 -- SAE Commit
  f := push16Le f (if isH2e then 126 else 0)
  f := push16Le f 19 -- NIST P-256 (Group 19)
  f := appendBytes f (Wpa3Sae.u256ToBeBytes scalar)
  f := appendBytes f (Wpa3Sae.u256ToBeBytes elemX)
  f := appendBytes f (Wpa3Sae.u256ToBeBytes elemY)
  return f

/-- Builds an 802.11 SAE Confirm Authentication frame (authAlg=3, authSeq=2, status=0, sc, confirm[32]). -/
def buildSaeConfirmResp (dstMac : @& ByteArray) (seq : UInt16) (sendConfirm : UInt16)
    (confirm : @& ByteArray) (bssid : @& ByteArray := defaultApBssid) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 64
  f := (f.push 0xB0).push 0x00
  f := push16Le f 0
  for i in [:6] do f := f.push (byteAt dstMac i)
  for i in [:6] do f := f.push (byteAt bssid i)
  for i in [:6] do f := f.push (byteAt bssid i)
  f := push16Le f (seq <<< 4)
  f := push16Le f 3 -- SAE
  f := push16Le f 2 -- SAE Confirm
  f := push16Le f 0 -- Status: Success
  f := push16Le f sendConfirm
  f := appendBytes f (sliceBytes confirm 0 32)
  return f

/-- Builds an 802.11 Association Response frame. -/
def buildAssocResp (dstMac : @& ByteArray) (aid : UInt16) (seq : UInt16)
    (channel : UInt8 := 6) (bwMhz : UInt16 := 80) (ehtEn : Bool := true)
    (useSae : Bool := false) (is6g : Bool := false) (status : UInt16 := 0)
    (bssid : @& ByteArray := defaultApBssid) : ByteArray := Id.run do
  let isHigh := is6g || channel >= 36
  let mut f := ByteArray.emptyWithCapacity 232
  f := (f.push 0x10).push 0x00
  f := push16Le f 0
  for i in [:6] do f := f.push (byteAt dstMac i)
  for i in [:6] do f := f.push (byteAt bssid i)
  for i in [:6] do f := f.push (byteAt bssid i)
  f := push16Le f (seq <<< 4)
  f := push16Le f (if isHigh then 0x0011 else 0x0431)
  f := push16Le f status
  f := push16Le f (if status == 0 then (0xC000 ||| (aid &&& 0x3FFF)) else 0)
  if isHigh then
    f := appendBytes f (ByteArray.mk #[0x01, 8, 0x8C, 0x12, 0x98, 0x24, 0xB0, 0x48, 0x60, 0x6C])
  else
    f := appendBytes f (ByteArray.mk #[0x01, 8, 0x82, 0x84, 0x8B, 0x96, 0x0C, 0x12, 0x18, 0x24])
    f := appendBytes f (ByteArray.mk #[0x32, 4, 0x30, 0x48, 0x60, 0x6C])
  if useSae then
    f := appendBytes f buildRsnIeSae
    f := appendBytes f buildRsnxeIe
  f := appendWifi7Ies f channel true bwMhz false ehtEn is6g
  return f

/-! ## 4. Pure Self-Test -/

def selfTest : Bool := Id.run do
  let bcn6g := buildBeaconOrProbeResp true bcastMac "fralex-6g" 37 0 320 true true true
  let mut pos : Nat := 36
  let mut hasHe6gCap := false
  let mut hasEhtCap6g := false
  let mut hasEhtOp320 := false
  let mut hasForbidden := false
  for _ in [:32] do
    if pos + 2 > bcn6g.size then break
    let tag := byteAt bcn6g pos
    let len := (byteAt bcn6g (pos + 1)).toNat
    if pos + 2 + len > bcn6g.size then break
    if tag == 0x2D || tag == 0x3D || tag == 0xBF || tag == 0xC0 || tag == 0x03 then
      hasForbidden := true
    if tag == 0xFF && len == 3 && byteAt bcn6g (pos + 2) == 0x3B then
      hasHe6gCap := true
    if tag == 0xFF && len == 21 && byteAt bcn6g (pos + 2) == 0x6C then
      let phy0 := byteAt bcn6g (pos + 5)
      hasEhtCap6g := (phy0 &&& 0x02) != 0 &&
        byteAt bcn6g (pos + 16) == 0x33 &&
        byteAt bcn6g (pos + 19) == 0x33 &&
        byteAt bcn6g (pos + 22) == 0x33
    if tag == 0xFF && len == 9 && byteAt bcn6g (pos + 2) == 0x6A then
      hasEhtOp320 :=
        byteAt bcn6g (pos + 8) == 0x04 &&
        byteAt bcn6g (pos + 9) == 47 &&
        byteAt bcn6g (pos + 10) == 31
    pos := pos + 2 + len
  let bcn6gOk := hasHe6gCap && hasEhtCap6g && hasEhtOp320 && !hasForbidden
  let bssid6g := defaultTriBandProfile.bss6g.bssid
  let rnr160 := buildRnr6gIe bssid6g 37 160
  let rnr320 := buildRnr6gIe bssid6g 37 320
  let colocRnr := buildColocatedRnr6gIe bssid6g 37 160
  let rnrOk := rnr160.size == 18 && byteAt rnr160 4 == 134 && byteAt rnr320 4 == 137 &&
    colocRnr.size == 15 && byteAt colocRnr 13 == 0x52
  let mle0 := buildBasicMleIe defaultMldMac 0
  let mle1 := buildBasicMleIe defaultMldMac 1
  let mleOk := mle0.size == 18 && mle1.size == 18 && byteAt mle0 12 == 0 && byteAt mle1 12 == 1
  let (tb2, tb5, tb6) := buildTriBandBeacons defaultTriBandProfile 0
  let tbOk := !bytesEq tb2 tb5 && !bytesEq tb5 tb6 && !bytesEq tb2 tb6
  return bcn6gOk && rnrOk && mleOk && tbOk

end WifiIe

end SiloNet
