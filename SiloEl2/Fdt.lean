import SiloEl2.Hal

/-! Pure Lean 4 Flattened Device Tree (DTB / FDT) Parser with Stack-Allocated Cursor Structs. -/

namespace SiloEl2

namespace Fdt

private def fdtMagic   : UInt32 := 0xD00DFEED
private def beginNode  : UInt32 := 1
private def endNode    : UInt32 := 2
private def propTag    : UInt32 := 3
private def nopTag     : UInt32 := 4
private def endTag     : UInt32 := 9

/-- Stack-allocatable fixed-layout DTB header metadata. -/
private structure FdtHdr where
  structBase  : UInt64
  structEnd   : UInt64
  stringsBase : UInt64

structure FdtInfo where
  isQemuVirt     : Bool := false
  qemuInteractive : Bool := false
  isStallion     : Bool := false
  isBpiR4        : Bool := false
  qemuBpiR4Sim   : Bool := false
  siloNodeId     : UInt32 := 1
  uartBase       : UInt64 := 0
  uartIs16550    : Bool := false
  initrdStart    : UInt64 := 0
  initrdEnd      : UInt64 := 0
  model          : String := ""
  cdtValid       : Bool := false
  cdtPlatform    : UInt32 := 0
  cdtProduct     : UInt32 := 0
  cdtStage       : UInt32 := 0
  cdtMajor       : UInt32 := 0
  cdtMinor       : UInt32 := 0
  cdtVariant     : UInt32 := 0
  cdtRfSku       : UInt32 := 0
  cdtModemHw     : UInt32 := 0
  cdtRfSub       : UInt32 := 0
  platRfidValid  : Bool := false
  platRfid       : UInt32 := 0
  modemFlagValid : Bool := false
  modemFlag      : UInt32 := 0
  imei1          : ByteArray := ByteArray.emptyWithCapacity 0
  imei2          : ByteArray := ByteArray.emptyWithCapacity 0
  psciParams     : Array UInt32 := #[]
  deriving Nonempty

@[inline] private def align4 (off : UInt64) : UInt64 :=
  (off + 3) &&& (~~~(3 : UInt64))

private def readCstr (base : UInt64) (maxBytes : Nat := 128) : BaseIO String := do
  let mut chars : List Char := []
  for i in [:maxBytes] do
    let b ← Hal.rd8 (base + i.toUInt64)
    if b == 0 then break
    chars := Char.ofNat b.toNat :: chars
  return String.ofList chars.reverse

private def eqCstr (base : UInt64) (target : String) : BaseIO Bool := do
  let utf := target.toUTF8
  for i in [:utf.size] do
    let b ← Hal.rd8 (base + i.toUInt64)
    if b != utf.get! i then return false
  let term ← Hal.rd8 (base + utf.size.toUInt64)
  return term == 0

private def startsWithCstr (base : UInt64) (prefixStr : String) : BaseIO Bool := do
  let utf := prefixStr.toUTF8
  for i in [:utf.size] do
    let b ← Hal.rd8 (base + i.toUInt64)
    if b != utf.get! i then return false
  return true

@[inline] private def asciiLower (b : UInt8) : UInt8 :=
  if b >= 65 && b <= 90 then b + 32 else b

private def containsAsciiCi (hay needle : String) : Bool :=
  let h := hay.toUTF8
  let n := needle.toUTF8
  if n.size == 0 || n.size > h.size then false
  else Id.run do
    for i in [:h.size - n.size + 1] do
      let mut ok := true
      for j in [:n.size] do
        if asciiLower (h.get! (i + j)) != asciiLower (n.get! j) then
          ok := false
          break
      if ok then return true
    return false

private def readRegAddr (valPa len : UInt64) : BaseIO UInt64 := do
  if len >= 8 then Hal.rdBe64 valPa
  else if len >= 4 then return (← Hal.rdBe32 valPa).toUInt64
  else return 0

private def hexNib (b : UInt8) : Option UInt32 :=
  if b >= 48 && b <= 57 then some (b - 48).toUInt32
  else if b >= 65 && b <= 70 then some (b - 55).toUInt32
  else if b >= 97 && b <= 102 then some (b - 87).toUInt32
  else none

private def parseHexSlice (pa off count : UInt64) : BaseIO (Option UInt32) := do
  let mut acc : UInt32 := 0
  for i in [:count.toNat] do
    let b ← Hal.rd8 (pa + off + i.toUInt64)
    match hexNib b with
    | some d => acc := (acc <<< 4) ||| d
    | none => return none
  return some acc

private def isDtNumTerm (b : UInt8) : Bool :=
  b == 0 || b == 62 || b == 10 || b == 13 || b == 32

private def parseDtUintProp (valPa plen : UInt64) : BaseIO (Option UInt32) := do
  if plen == 0 then return none
  let mut p : UInt64 := 0
  while p < plen do
    let b ← Hal.rd8 (valPa + p)
    if b != 32 && b != 9 && b != 60 then break
    p := p + 1
  if p < plen then
    let b0 ← Hal.rd8 (valPa + p)
    let b1 ← if p + 1 < plen then Hal.rd8 (valPa + p + 1) else pure 0
    if b0 == 48 && (b1 == 120 || b1 == 88) then
      p := p + 2
      let mut acc : UInt32 := 0
      let mut any := false
      while p < plen do
        let b ← Hal.rd8 (valPa + p)
        match hexNib b with
        | some d => acc := (acc <<< 4) ||| d; any := true; p := p + 1
        | none => break
      let termOk ← if p == plen then pure true else do pure (isDtNumTerm (← Hal.rd8 (valPa + p)))
      if any && termOk then return some acc
    else if (hexNib b0).isSome then
      let start := p
      let mut hasAlpha := false
      while p < plen do
        let b ← Hal.rd8 (valPa + p)
        match hexNib b with
        | some _ =>
          if (b >= 65 && b <= 70) || (b >= 97 && b <= 102) then hasAlpha := true
          p := p + 1
        | none => break
      let termOk ← if p == plen then pure true else do pure (isDtNumTerm (← Hal.rd8 (valPa + p)))
      if p > start && termOk then
        let mut acc : UInt32 := 0
        let mut j := start
        while j < p do
          let b ← Hal.rd8 (valPa + j)
          match hexNib b with
          | some d => acc := if hasAlpha then (acc <<< 4) ||| d else acc * 10 + d
          | none => break
          j := j + 1
        return some acc
  if plen == 4 then
    return some (← Hal.rdBe32 valPa)
  else if plen == 2 then
    let hi := (← Hal.rd8 valPa).toUInt32
    let lo := (← Hal.rd8 (valPa + 1)).toUInt32
    return some ((hi <<< 8) ||| lo)
  else if plen == 1 then
    return some (← Hal.rd8 valPa).toUInt32
  else if plen == 8 then
    return some (← Hal.rdBe32 (valPa + 4))
  return none

private def parseCdtHwidMem (valPa plen : UInt64) (info : FdtInfo) : BaseIO FdtInfo := do
  let mut p : UInt64 := 0
  while p < plen do
    let b ← Hal.rd8 (valPa + p)
    if b != 32 && b != 9 then break
    p := p + 1
  if p + 2 <= plen then
    let b0 ← Hal.rd8 (valPa + p)
    let b1 ← Hal.rd8 (valPa + p + 1)
    if b0 == 48 && (b1 == 120 || b1 == 88) then p := p + 2
  let mut nhex : UInt64 := 0
  while p + nhex < plen do
    let b ← Hal.rd8 (valPa + p + nhex)
    if (hexNib b).isNone then break
    nhex := nhex + 1
  if nhex < 18 then return info
  match ← parseHexSlice valPa p 4, ← parseHexSlice valPa (p + 4) 2, ← parseHexSlice valPa (p + 6) 2,
        ← parseHexSlice valPa (p + 8) 4, ← parseHexSlice valPa (p + 12) 2, ← parseHexSlice valPa (p + 14) 2,
        ← parseHexSlice valPa (p + 16) 2 with
  | some plat, some prod, some stg, some maj, some minr, some var, some sku =>
    let mhw ← if nhex >= 20 then parseHexSlice valPa (p + 18) 2 else pure none
    let rfsub ← if nhex >= 24 then parseHexSlice valPa (p + 20) 4 else pure none
    return { info with
      cdtValid := true, cdtPlatform := plat, cdtProduct := prod, cdtStage := stg,
      cdtMajor := maj, cdtMinor := minr, cdtVariant := var, cdtRfSku := sku,
      cdtModemHw := mhw.getD 0, cdtRfSub := rfsub.getD 0 }
  | _, _, _, _, _, _, _ => return info

private def readCstr15Bytes (valPa plen : UInt64) : BaseIO ByteArray := do
  let cap := if plen < 15 then plen.toNat else 15
  let mut out := ByteArray.emptyWithCapacity cap
  for i in [:cap] do
    let b ← Hal.rd8 (valPa + i.toUInt64)
    if b == 0 then break
    out := out.push b
  return out

private def findBootargKey (valPa plen : UInt64) (key : String) : BaseIO (Option UInt64) := do
  let k := key.toUTF8
  if k.size == 0 || plen < k.size.toUInt64 then return none
  let limit := plen - k.size.toUInt64
  for i in [:limit.toNat + 1] do
    let b0 ← Hal.rd8 (valPa + i.toUInt64)
    if b0 == 0 then break
    let mut ok := true
    for j in [:k.size] do
      let bj ← Hal.rd8 (valPa + i.toUInt64 + j.toUInt64)
      if bj != k.get! j then
        ok := false
        break
    if ok then return some (i.toUInt64 + k.size.toUInt64)
  return none

@[noinline] private def checkBounds (hdr : @& FdtHdr) (p : UInt64) : Bool :=
  p >= hdr.structBase && p + 4 <= hdr.structEnd

partial def discover (fdtPa : UInt64) : BaseIO FdtInfo := do
  if fdtPa == 0 then return {}
  let magic ← Hal.rdBe32 fdtPa
  if magic != fdtMagic then return {}

  let totalSz   := (← Hal.rdBe32 (fdtPa + 4)).toUInt64
  let offStruct := (← Hal.rdBe32 (fdtPa + 8)).toUInt64
  let offStr    := (← Hal.rdBe32 (fdtPa + 12)).toUInt64
  let szStruct  := (← Hal.rdBe32 (fdtPa + 36)).toUInt64
  if totalSz < 40 || totalSz > 0x00800000 then return {}

  let hdr : FdtHdr := ⟨fdtPa + offStruct, fdtPa + offStruct + szStruct, fdtPa + offStr⟩
  let mut p := hdr.structBase
  let mut depth : Nat := 0
  let mut curPath := ""
  let mut node1 := ""
  let mut node2 := ""
  let mut inPl011 := false
  let mut inMtkUart := false
  let mut platSeen : UInt32 := 0
  let mut info : FdtInfo := {}

  for _ in [:262144] do
    if !checkBounds hdr p then break
    let tok ← Hal.rdBe32 p
    p := p + 4
    if tok == endTag then
      break
    else if tok == nopTag then
      continue
    else if tok == beginNode then
      let name ← readCstr p 128
      p := align4 (p + name.toUTF8.size.toUInt64 + 1)
      depth := depth + 1
      curPath := name
      if depth == 2 then node1 := name
      else if depth == 3 then node2 := name
      inPl011 := name.startsWith "pl011@"
      inMtkUart := name.startsWith "serial@11000000"
    else if tok == endNode then
      if depth == 2 then node1 := ""
      else if depth == 3 then node2 := ""
      if depth > 0 then depth := depth - 1
      curPath := ""
      inPl011 := false
      inMtkUart := false
    else if tok == propTag then
      if !checkBounds hdr (p + 4) then break
      let plen := (← Hal.rdBe32 p).toUInt64
      let nameOff := (← Hal.rdBe32 (p + 4)).toUInt64
      p := p + 8
      let valPa := p
      p := align4 (p + plen)
      let pnamePa := hdr.stringsBase + nameOff

      if depth == 1 && (← eqCstr pnamePa "model") then
        let m ← readCstr valPa 96
        let isVirt := (m == "linux,dummy-virt")
        let isStal := containsAsciiCi m "stallion" || containsAsciiCi m "pixel 10a"
        let isBpi := containsAsciiCi m "bpi-r4" || containsAsciiCi m "mt7988" || containsAsciiCi m "bananapi"
        info := { info with
          model := m
          isQemuVirt := info.isQemuVirt || isVirt
          isStallion := info.isStallion || isStal
          isBpiR4 := info.isBpiR4 || isBpi }
      else if depth == 1 && (← eqCstr pnamePa "compatible") then
        if (← startsWithCstr valPa "linux,dummy-virt") then
          info := { info with isQemuVirt := true }
        else
          let compat ← readCstr valPa 96
          if containsAsciiCi compat "stallion" then
            info := { info with isStallion := true }
          if containsAsciiCi compat "bpi-r4" || containsAsciiCi compat "mt7988" || containsAsciiCi compat "bananapi" then
            info := { info with isBpiR4 := true }
      else if (← eqCstr pnamePa "compatible") then
        if (← eqCstr valPa "arm,pl011") then
          inPl011 := true
        else if (← startsWithCstr valPa "mediatek,mt7988-uart") || (← startsWithCstr valPa "mediatek,mt6577-uart") then
          inMtkUart := true
      else if curPath == "chosen" && (← eqCstr pnamePa "linux,initrd-start") then
        info := { info with initrdStart := ← readRegAddr valPa plen }
      else if curPath == "chosen" && (← eqCstr pnamePa "linux,initrd-end") then
        info := { info with initrdEnd := ← readRegAddr valPa plen }
      else if curPath == "chosen" && (← eqCstr pnamePa "bootargs") && plen > 0 then
        let simOff ← findBootargKey valPa plen "silo_sim=1"
        if simOff.isSome then
          info := { info with qemuInteractive := true }
        let bpiOff ← findBootargKey valPa plen "silo_board=bpi-r4"
        if bpiOff.isSome then
          info := { info with qemuBpiR4Sim := true }
        match ← findBootargKey valPa plen "silo_node=" with
        | some off =>
          let mut np := off
          let mut acc : UInt32 := 0
          let mut digits : Nat := 0
          while np < plen do
            let b ← Hal.rd8 (valPa + np)
            if b < 48 || b > 57 then break
            acc := acc * 10 + (b - 48).toUInt32
            digits := digits + 1
            np := np + 1
          if digits > 0 && acc >= 1 && acc <= 32 then
            info := { info with siloNodeId := acc }
        | none => pure ()
        let keyOff ← match ← findBootargKey valPa plen "androidboot.cdt_hwid=" with
          | some off => pure (some off)
          | none => findBootargKey valPa plen "cdt_hwid="
        match keyOff with
        | some off => info ← parseCdtHwidMem (valPa + off) (plen - off) info
        | none => pure ()
      else if depth == 3 && node1 == "chosen" && node2 == "config" && plen > 0 then
        if ← eqCstr pnamePa "imei1" then
          info := { info with imei1 := ← readCstr15Bytes valPa plen }
        else if ← eqCstr pnamePa "imei2" then
          info := { info with imei2 := ← readCstr15Bytes valPa plen }
        else if ← eqCstr pnamePa "modem_flag" then
          if let some v ← parseDtUintProp valPa plen then
            info := { info with modemFlag := v, modemFlagValid := true }
        else if ← eqCstr pnamePa "cdt_hwid" then
          info ← parseCdtHwidMem valPa plen info
      else if depth == 3 && node1 == "chosen" && node2 == "plat" && plen > 0 then
        if ← eqCstr pnamePa "cdt_hwid" then
          info ← parseCdtHwidMem valPa plen info
        else if ← eqCstr pnamePa "platform" then
          if let some v ← parseDtUintProp valPa plen then
            platSeen := platSeen ||| 1
            info := { info with cdtPlatform := v, cdtValid := info.cdtValid || ((platSeen &&& 3) == 3) }
        else if ← eqCstr pnamePa "product" then
          if let some v ← parseDtUintProp valPa plen then
            platSeen := platSeen ||| 2
            info := { info with cdtProduct := v, cdtValid := info.cdtValid || ((platSeen &&& 3) == 3) }
        else if ← eqCstr pnamePa "stage" then
          if let some v ← parseDtUintProp valPa plen then info := { info with cdtStage := v }
        else if ← eqCstr pnamePa "major" then
          if let some v ← parseDtUintProp valPa plen then info := { info with cdtMajor := v }
        else if ← eqCstr pnamePa "minor" then
          if let some v ← parseDtUintProp valPa plen then info := { info with cdtMinor := v }
        else if ← eqCstr pnamePa "variant" then
          if let some v ← parseDtUintProp valPa plen then info := { info with cdtVariant := v }
        else if ← eqCstr pnamePa "modem_sku" then
          if let some v ← parseDtUintProp valPa plen then info := { info with cdtRfSku := v }
        else if ← eqCstr pnamePa "modem_hw" then
          if let some v ← parseDtUintProp valPa plen then info := { info with cdtModemHw := v }
        else if ← eqCstr pnamePa "rf_sub" then
          if let some v ← parseDtUintProp valPa plen then info := { info with cdtRfSub := v }
        else if ← eqCstr pnamePa "rfid" then
          if let some v ← parseDtUintProp valPa plen then info := { info with platRfid := v, platRfidValid := true }
      else if inPl011 && info.uartBase == 0 && (← eqCstr pnamePa "reg") then
        info := { info with uartBase := ← readRegAddr valPa plen, uartIs16550 := false }
      else if inMtkUart && info.uartBase == 0 && (← eqCstr pnamePa "reg") then
        info := { info with uartBase := ← readRegAddr valPa plen, uartIs16550 := true }
      else if plen >= 4 && info.psciParams.size < 8 && (← eqCstr pnamePa "arm,psci-suspend-param") then
        let param ← Hal.rdBe32 valPa
        let mut seen := false
        for prev in info.psciParams do
          if prev == param then seen := true
        if !seen then
          info := { info with psciParams := info.psciParams.push param }
    else
      break

  if info.isQemuVirt && info.uartBase == 0 then
    info := { info with uartBase := 0x09000000, uartIs16550 := false }
  if info.isBpiR4 && info.uartBase == 0 then
    info := { info with uartBase := 0x11000000, uartIs16550 := true }
  return info

private def isFpKeyword (s : String) : Bool :=
  containsAsciiCi s "qbt" ||
  containsAsciiCi s "goodix" ||
  containsAsciiCi s "fingerprint" ||
  containsAsciiCi s "udfps" ||
  containsAsciiCi s "fpc1" ||
  containsAsciiCi s "trusty"

private def hexU64 (v : UInt64) : String := Id.run do
  let hexChar := fun (n : UInt64) =>
    let d := n &&& 0xF
    if d < 10 then Char.ofNat (48 + d.toNat) else Char.ofNat (87 + d.toNat)
  let mut cs : List Char := []
  for i in [:8] do
    cs := hexChar (v >>> (i * 4).toUInt64) :: cs
  return "0x" ++ String.ofList cs

/-- Strictly read-only FDT scan reporting any device-tree nodes related to fingerprint sensors
    (Qualcomm 3D Sonic `qbt`, Goodix optical `goodix`, `fingerprint`, `udfps`, `trusty`)
    together with their `compatible`, `status`, and `reg` base address. -/
partial def probeFingerprintNodes (fdtPa : UInt64) : BaseIO String := do
  if fdtPa == 0 then return "FDT_FP: no_dtb"
  let magic ← Hal.rdBe32 fdtPa
  if magic != fdtMagic then return "FDT_FP: bad_magic"
  let totalSz   := (← Hal.rdBe32 (fdtPa + 4)).toUInt64
  let offStruct := (← Hal.rdBe32 (fdtPa + 8)).toUInt64
  let offStr    := (← Hal.rdBe32 (fdtPa + 12)).toUInt64
  let szStruct  := (← Hal.rdBe32 (fdtPa + 36)).toUInt64
  if totalSz < 40 || totalSz > 0x00800000 then return "FDT_FP: bad_size"

  let hdr : FdtHdr := ⟨fdtPa + offStruct, fdtPa + offStruct + szStruct, fdtPa + offStr⟩
  let mut p := hdr.structBase
  let mut curName := ""
  let mut curParent := ""
  let mut curCompat := ""
  let mut curStatus := ""
  let mut curReg : UInt64 := 0
  let mut curHit := false
  let mut depth : Nat := 0
  let mut hits := ""
  let mut hitCnt : Nat := 0

  let flushNode := fun (nm par comp st : String) (rg : UInt64) (hit : Bool) (acc : String) (cnt : Nat) =>
    if hit && cnt < 16 then
      let entry := nm ++ "(par=" ++ par ++ ",compat=" ++ (if comp == "" then "-" else comp) ++
        ",st=" ++ (if st == "" then "ok" else st) ++
        (if rg != 0 then ",reg=" ++ hexU64 rg else "") ++ ")"
      (acc ++ (if acc == "" then "" else "; ") ++ entry, cnt + 1)
    else (acc, cnt)

  for _ in [:262144] do
    if !checkBounds hdr p then break
    let tok ← Hal.rdBe32 p
    p := p + 4
    if tok == endTag then
      break
    else if tok == nopTag then
      continue
    else if tok == beginNode then
      let (h2, c2) := flushNode curName curParent curCompat curStatus curReg curHit hits hitCnt
      hits := h2; hitCnt := c2
      let name ← readCstr p 96
      p := align4 (p + name.toUTF8.size.toUInt64 + 1)
      depth := depth + 1
      curParent := curName
      curName := name
      curCompat := ""
      curStatus := ""
      curReg := 0
      curHit := isFpKeyword name
    else if tok == endNode then
      let (h2, c2) := flushNode curName curParent curCompat curStatus curReg curHit hits hitCnt
      hits := h2; hitCnt := c2
      curHit := false
      curName := ""
      curCompat := ""
      curStatus := ""
      curReg := 0
      if depth > 0 then depth := depth - 1
    else if tok == propTag then
      if !checkBounds hdr p || !checkBounds hdr (p + 4) then break
      let plen := (← Hal.rdBe32 p).toUInt64
      let nameOff := (← Hal.rdBe32 (p + 4)).toUInt64
      let valPa := p + 8
      p := align4 (valPa + plen)
      if p > hdr.structEnd then break
      let pnamePa := hdr.stringsBase + nameOff
      if ← eqCstr pnamePa "compatible" then
        let s ← readCstr valPa 96
        curCompat := s
        if isFpKeyword s then curHit := true
      else if ← eqCstr pnamePa "status" then
        curStatus ← readCstr valPa 24
      else if (← eqCstr pnamePa "reg") && curReg == 0 && plen >= 4 then
        curReg ← readRegAddr valPa plen
    else
      break
  return "FDT_FP(" ++ Nat.repr hitCnt ++ "): " ++ (if hits == "" then "none" else hits)

end Fdt

end SiloEl2
