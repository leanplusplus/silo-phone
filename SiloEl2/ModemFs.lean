import SiloEl2.Hal
import SiloEl2.Ufs

/-! Read-Only F2FS Reader (`efs`, `modem_userdata`, `persist`), RFC 1951/1952 Gunzip
    (`RF_CFG_*.gz`), and Exynos 5400 `hardware_config` (`RF_CFG_*` + `hwinfo`/`rfid`) matcher.
    Uses fixed cached physical DRAM scratch buffers (`0x86C20000..0x86C3FFFF`) so large
    decompression & F2FS block caching have near-zero EL2 heap pressure. -/

namespace SiloEl2

namespace ModemFs

def gzScratchPa : UInt64 := 0x86C20000 -- 64 KiB Huffman + bitreader state
def f2fsCachePa : UInt64 := 0x86C30000 -- 64 KiB F2FS RO block cache

-- `f2fsCachePa` layout (4 KiB aligned slots)
private def f2fsTmpBlkPa   : UInt64 := f2fsCachePa + 0x0000
private def f2fsNatBlkPa   : UInt64 := f2fsCachePa + 0x1000
private def f2fsInodeBlkPa : UInt64 := f2fsCachePa + 0x2000
private def f2fsDnodeBlkPa : UInt64 := f2fsCachePa + 0x3000
private def f2fsIndBlkPa   : UInt64 := f2fsCachePa + 0x4000
private def f2fsDataBlkPa  : UInt64 := f2fsCachePa + 0x5000
private def f2fsDirBlkPa   : UInt64 := f2fsCachePa + 0x6000

private def gzLitCntPa  (huffPa : UInt64) : UInt64 := huffPa + 0x0000 -- 16 * u16 (32 B)
private def gzLitSymPa  (huffPa : UInt64) : UInt64 := huffPa + 0x0020 -- 288 * u16 (576 B)
private def gzDistCntPa (huffPa : UInt64) : UInt64 := huffPa + 0x0280 -- 16 * u16 (32 B)
private def gzDistSymPa (huffPa : UInt64) : UInt64 := huffPa + 0x02A0 -- 288 * u16 (576 B)
private def gzClCntPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0500 -- 16 * u16 (32 B)
private def gzClSymPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0520 -- 288 * u16 (576 B)
private def gzLensPa    (huffPa : UInt64) : UInt64 := huffPa + 0x0780 -- 320 * u8
private def gzClLensPa  (huffPa : UInt64) : UInt64 := huffPa + 0x0900 -- 19 * u8
private def gzOffsPa    (huffPa : UInt64) : UInt64 := huffPa + 0x0920 -- 16 * u16 (32 B)
private def gzBsPosPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0980 -- u32
private def gzBsEndPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0984 -- u32
private def gzBsBufPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0988 -- u32
private def gzBsCntPa   (huffPa : UInt64) : UInt64 := huffPa + 0x098C -- u32

/-! ## 1. Hardware Config (`modem_resolve_hwcfg`) & IEEE CRC-32 -/

structure HwCfgMatch where
  hwinfo    : UInt32 := 0
  rfid      : UInt32 := 0
  rfCfgName : String := ""
  deriving BEq, Repr

structure HwCfgJsonDiag where
  matched   : HwCfgMatch := {}
  stage     : UInt32 := 0
  major     : UInt32 := 0
  minor     : UInt32 := 0
  sku       : UInt32 := 0
  rfSub     : UInt32 := 0
  mhw       : UInt32 := 0
  candCount : Nat := 0
  tier      : Nat := 0

def resolveHwCfgMatch (plat prod sku rfSub : UInt32) : HwCfgMatch :=
  if plat == 6 && prod == 8 then
    if sku == 0 then
      if rfSub == 1 then
        { hwinfo := 321, rfid := 225, rfCfgName := "RF_CFG_ea3a795ef09e64478197c078addb9ad0ce3bd680" }
      else
        { hwinfo := 321, rfid := 223, rfCfgName := "RF_CFG_49d098cb5398eb12b7b5d140ce9c1c66efd59d24" }
    else
      if rfSub == 1 then
        { hwinfo := 322, rfid := 226, rfCfgName := "RF_CFG_917bb7fcdbb951283b74a41aecc38749e3a52ab1" }
      else
        { hwinfo := 322, rfid := 224, rfCfgName := "RF_CFG_917f608791d5d5fa3eb1b5fe1d72151501f75023" }
  else if plat == 6 && prod == 19 then
    { hwinfo := 2066, rfid := 1013, rfCfgName := "RF_CFG_f238d2f711d8dacc518e387a4a07c347f6f9bae1" }
  else
    if sku == 0 then
      { hwinfo := 273, rfid := 423, rfCfgName := "RF_CFG_3a248b1daec887bdee2b7c354d1d3bc319ce4bdc" }
    else
      { hwinfo := 274, rfid := 424, rfCfgName := "RF_CFG_e5e51da1fc7d740f358f02168d7f1193ffb5bdd4" }

private structure HwCfgEntry where
  rfCfgName : String := ""
  stage     : Option UInt32 := none
  major     : Option UInt32 := none
  minor     : Option UInt32 := none
  rfSub     : Option UInt32 := none
  rfSku     : Option UInt32 := none
  modemHw   : Option UInt32 := none
  rfid      : UInt32 := 0
  hwinfo    : UInt32 := 0
  deriving Inhabited

@[inline]
private def isJsonWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

private def skipJsonWs (bs : @& ByteArray) (pos : Nat) : Nat := Id.run do
  let mut p := pos
  while p < bs.size && isJsonWs (bs.get! p) do
    p := p + 1
  return p

private def readJsonStringSpan (bs : @& ByteArray) (pos : Nat) : Option (Nat × Nat × Nat) := Id.run do
  let p := skipJsonWs bs pos
  if p >= bs.size || bs.get! p != 0x22 then return none
  let start := p + 1
  let mut q := start
  while q < bs.size do
    let b := bs.get! q
    if b == 0x5C then -- '\\'
      q := q + 2
    else if b == 0x22 then -- '"'
      return some (start, q, q + 1)
    else
      q := q + 1
  return none

private def spanEqAscii (bs : @& ByteArray) (s e : Nat) (lit : String) : Bool := Id.run do
  let lb := lit.toUTF8
  if e < s || e - s != lb.size then return false
  for i in [:lb.size] do
    if bs.get! (s + i) != lb.get! i then return false
  return true

private def extractRfCfgBasenameFromSpan (bs : @& ByteArray) (s e : Nat) : String := Id.run do
  if e <= s then return ""
  let mut base := s
  for i in [s:e] do
    if bs.get! i == 0x2F then -- '/'
      base := i + 1
  let mut stop := e
  if stop >= base + 3 &&
     bs.get! (stop - 3) == 0x2E && bs.get! (stop - 2) == 0x67 && bs.get! (stop - 1) == 0x7A then
    stop := stop - 3 -- strip ".gz"
  if stop <= base then return ""
  let mut out := ByteArray.emptyWithCapacity (stop - base)
  for i in [base:stop] do
    out := out.push (bs.get! i)
  return match String.fromUTF8? out with | some str => str | none => ""

private def readJsonOptU32 (bs : @& ByteArray) (pos : Nat) : Option (Option UInt32 × Nat) := Id.run do
  let mut p := skipJsonWs bs pos
  if p >= bs.size then return none
  let mut neg := false
  if bs.get! p == 0x2D then -- '-'
    neg := true
    p := p + 1
  let start := p
  let mut acc : UInt64 := 0
  while p < bs.size do
    let b := bs.get! p
    if b >= 0x30 && b <= 0x39 then
      acc := acc * 10 + (b - 0x30).toUInt64
      p := p + 1
    else
      break
  if p == start then return none
  return some (if neg then none else some acc.toUInt32, p)

private def skipJsonValue (bs : @& ByteArray) (pos : Nat) : Nat := Id.run do
  let mut p := skipJsonWs bs pos
  if p >= bs.size then return p
  let first := bs.get! p
  if first == 0x22 then -- string
    match readJsonStringSpan bs p with
    | some (_, _, nextP) => return nextP
    | none => return bs.size
  else if first == 0x7B || first == 0x5B then -- '{' or '['
    let mut depth : Nat := 1
    let mut inStr := false
    p := p + 1
    while p < bs.size && depth > 0 do
      let b := bs.get! p
      if inStr then
        if b == 0x5C then
          p := p + 2
        else
          if b == 0x22 then inStr := false
          p := p + 1
      else
        if b == 0x22 then
          inStr := true
        else if b == 0x7B || b == 0x5B then
          depth := depth + 1
        else if b == 0x7D || b == 0x5D then
          depth := depth - 1
        p := p + 1
    return p
  else
    while p < bs.size do
      let b := bs.get! p
      if b == 0x2C || b == 0x7D || b == 0x5D || isJsonWs b then break
      p := p + 1
    return p

private def parseConfigEntryObj (bs : @& ByteArray) (pos : Nat) : Option (HwCfgEntry × Nat) := Id.run do
  let mut p := skipJsonWs bs pos
  if p >= bs.size || bs.get! p != 0x7B then return none
  p := p + 1
  let mut ent : HwCfgEntry := {}
  while p < bs.size do
    p := skipJsonWs bs p
    if p >= bs.size then return none
    let b := bs.get! p
    if b == 0x7D then -- '}'
      return some (ent, p + 1)
    if b == 0x2C then -- ','
      p := p + 1
      continue
    match readJsonStringSpan bs p with
    | none => return none
    | some (ks, ke, afterKey) =>
      p := skipJsonWs bs afterKey
      if p >= bs.size || bs.get! p != 0x3A then return none -- ':'
      p := skipJsonWs bs (p + 1)
      if spanEqAscii bs ks ke "config_file" then
        match readJsonStringSpan bs p with
        | some (vs, ve, nextP) =>
          ent := { ent with rfCfgName := extractRfCfgBasenameFromSpan bs vs ve }
          p := nextP
        | none => p := skipJsonValue bs p
      else if spanEqAscii bs ks ke "stage" then
        match readJsonOptU32 bs p with
        | some (v, nextP) => ent := { ent with stage := v }; p := nextP
        | none => p := skipJsonValue bs p
      else if spanEqAscii bs ks ke "major" then
        match readJsonOptU32 bs p with
        | some (v, nextP) => ent := { ent with major := v }; p := nextP
        | none => p := skipJsonValue bs p
      else if spanEqAscii bs ks ke "minor" then
        match readJsonOptU32 bs p with
        | some (v, nextP) => ent := { ent with minor := v }; p := nextP
        | none => p := skipJsonValue bs p
      else if spanEqAscii bs ks ke "rf_sub" then
        match readJsonOptU32 bs p with
        | some (v, nextP) => ent := { ent with rfSub := v }; p := nextP
        | none => p := skipJsonValue bs p
      else if spanEqAscii bs ks ke "rf_sku" then
        match readJsonOptU32 bs p with
        | some (v, nextP) => ent := { ent with rfSku := v }; p := nextP
        | none => p := skipJsonValue bs p
      else if spanEqAscii bs ks ke "modem_hw" then
        match readJsonOptU32 bs p with
        | some (v, nextP) => ent := { ent with modemHw := v }; p := nextP
        | none => p := skipJsonValue bs p
      else if spanEqAscii bs ks ke "rfid" then
        match readJsonOptU32 bs p with
        | some (v, nextP) =>
          ent := { ent with rfid := v.getD 0 }
          p := nextP
        | none => p := skipJsonValue bs p
      else if spanEqAscii bs ks ke "hwinfo" then
        match readJsonOptU32 bs p with
        | some (v, nextP) =>
          ent := { ent with hwinfo := v.getD 0 }
          p := nextP
        | none => p := skipJsonValue bs p
      else
        p := skipJsonValue bs p
  return none

private def parseConfigTableArr (bs : @& ByteArray) (pos : Nat) : Option (Array HwCfgEntry × Nat) := Id.run do
  let mut p := skipJsonWs bs pos
  if p >= bs.size || bs.get! p != 0x5B then return none -- '['
  p := p + 1
  let mut out : Array HwCfgEntry := #[]
  while p < bs.size do
    p := skipJsonWs bs p
    if p >= bs.size then return none
    let b := bs.get! p
    if b == 0x5D then -- ']'
      return some (out, p + 1)
    if b == 0x2C then -- ','
      p := p + 1
      continue
    if b == 0x7B then -- '{'
      match parseConfigEntryObj bs p with
      | some (ent, nextP) =>
        if ent.rfCfgName != "" then out := out.push ent
        p := nextP
      | none => return none
    else
      let np := skipJsonValue bs p
      if np <= p then return none
      p := np
  return none

private def hwFieldMatch (opt : Option UInt32) (want : UInt32) : Bool :=
  match opt with
  | none => true
  | some v => v == want

private def optU32ToU32 (opt : Option UInt32) (fallback : UInt32) : UInt32 :=
  opt.getD fallback

private def verPack (s mj mn : UInt32) : UInt64 :=
  (s.toUInt64 <<< 32) ||| (mj.toUInt64 <<< 16) ||| mn.toUInt64

private def scoreCandidate (e : HwCfgEntry) (stage major minor sku rfSub mhw : UInt32)
    : (Nat × Nat × UInt64 × Nat × Nat) :=
  let skuOk := hwFieldMatch e.rfSku sku
  let subOk := hwFieldMatch e.rfSub rfSub
  let mhwOk := hwFieldMatch e.modemHw mhw
  let tier : Nat :=
    if skuOk && subOk && mhwOk then 3
    else if skuOk && subOk then 2
    else if skuOk then 1
    else 0
  let eStg := optU32ToU32 e.stage stage
  let eMaj := optU32ToU32 e.major major
  let eMin := optU32ToU32 e.minor minor
  let wantV := verPack stage major minor
  let eV := verPack eStg eMaj eMin
  let (verClass, verScore) : Nat × UInt64 :=
    if eV == wantV then (2, eV)
    else if eV < wantV then (1, eV)
    else (0, 0xFFFFFFFFFFFFFFFF - eV)
  let spec : Nat :=
    (if e.stage.isSome then 1 else 0) +
    (if e.major.isSome then 1 else 0) +
    (if e.minor.isSome then 1 else 0) +
    (if e.rfSku.isSome then 1 else 0) +
    (if e.rfSub.isSome then 1 else 0) +
    (if e.modemHw.isSome then 1 else 0)
  let nonZeroId : Nat := (if e.hwinfo != 0 then 1 else 0) + (if e.rfid != 0 then 1 else 0)
  (tier, verClass, verScore, spec, nonZeroId)

private def isBetterScore (a b : Nat × Nat × UInt64 × Nat × Nat) : Bool :=
  let (at_, avc, avs, asp, anz) := a
  let (bt_, bvc, bvs, bsp, bnz) := b
  if at_ != bt_ then at_ > bt_
  else if avc != bvc then avc > bvc
  else if avs != bvs then avs > bvs
  else if asp != bsp then asp > bsp
  else anz > bnz

/-- Single-pass O(N) parser for Exynos 5400 `modem_a/hardware_config.json`.
    Scans every object in `"configurations"` matching `(plat, prod)`, scores all entries in
    `"config_table"` by `(rf_sku, rf_sub, modem_hw)` tier and `(stage, major, minor)` precedence
    (exact match > highest `<=` FDT rev > closest above), and returns diagnostic details. -/
def parseHardwareConfigJsonDiag (json : @& ByteArray)
    (plat prod stage major minor sku rfSub mhw : UInt32) : Option HwCfgJsonDiag := Id.run do
  let mut p := skipJsonWs json 0
  if p >= json.size || json.get! p != 0x7B then return none
  p := p + 1
  let mut cands : Array HwCfgEntry := #[]
  while p < json.size do
    p := skipJsonWs json p
    if p >= json.size then break
    let b := json.get! p
    if b == 0x7D then break
    if b == 0x2C then p := p + 1; continue
    match readJsonStringSpan json p with
    | none => return none
    | some (ks, ke, afterKey) =>
      p := skipJsonWs json afterKey
      if p >= json.size || json.get! p != 0x3A then return none
      p := skipJsonWs json (p + 1)
      if spanEqAscii json ks ke "configurations" && p < json.size && json.get! p == 0x5B then
        p := p + 1 -- '['
        while p < json.size do
          p := skipJsonWs json p
          if p >= json.size then break
          let cb := json.get! p
          if cb == 0x5D then p := p + 1; break
          if cb == 0x2C then p := p + 1; continue
          if cb == 0x7B then
            p := p + 1
            let mut cPlat : Option UInt32 := none
            let mut cProd : Option UInt32 := none
            let mut cPlatSet := false
            let mut cProdSet := false
            let mut localEnts : Array HwCfgEntry := #[]
            let mut badObj := false
            while p < json.size do
              p := skipJsonWs json p
              if p >= json.size then badObj := true; break
              let ob := json.get! p
              if ob == 0x7D then p := p + 1; break
              if ob == 0x2C then p := p + 1; continue
              match readJsonStringSpan json p with
              | none => badObj := true; break
              | some (oks, oke, oAfter) =>
                p := skipJsonWs json oAfter
                if p >= json.size || json.get! p != 0x3A then badObj := true; break
                p := skipJsonWs json (p + 1)
                if spanEqAscii json oks oke "platform" then
                  match readJsonOptU32 json p with
                  | some (v, np) => cPlat := v; cPlatSet := true; p := np
                  | none => p := skipJsonValue json p
                else if spanEqAscii json oks oke "product" then
                  match readJsonOptU32 json p with
                  | some (v, np) => cProd := v; cProdSet := true; p := np
                  | none => p := skipJsonValue json p
                else if spanEqAscii json oks oke "config_table" then
                  let knownMismatch :=
                    (cPlatSet && cPlat != some plat) ||
                    (cProdSet && cProd != some prod)
                  if knownMismatch then
                    p := skipJsonValue json p
                  else
                    match parseConfigTableArr json p with
                    | some (arr, np) => localEnts := arr; p := np
                    | none => badObj := true; break
                else
                  p := skipJsonValue json p
            if badObj then return none
            if cPlat == some plat && cProd == some prod then
              for e in localEnts do
                cands := cands.push e
          else
            let np := skipJsonValue json p
            if np <= p then return none
            p := np
      else
        p := skipJsonValue json p
  if cands.isEmpty then return none
  let mut bestEnt := cands[0]!
  let mut bestSc := scoreCandidate bestEnt stage major minor sku rfSub mhw
  for i in [1:cands.size] do
    let e := cands[i]!
    let sc := scoreCandidate e stage major minor sku rfSub mhw
    if isBetterScore sc bestSc then
      bestEnt := e
      bestSc := sc
  let (tier, _, _, _, _) := bestSc
  return some {
    matched := { hwinfo := bestEnt.hwinfo, rfid := bestEnt.rfid, rfCfgName := bestEnt.rfCfgName }
    stage := optU32ToU32 bestEnt.stage 0
    major := optU32ToU32 bestEnt.major 0
    minor := optU32ToU32 bestEnt.minor 0
    sku := optU32ToU32 bestEnt.rfSku 0
    rfSub := optU32ToU32 bestEnt.rfSub 0
    mhw := optU32ToU32 bestEnt.modemHw 0
    candCount := cands.size
    tier := tier
  }

def parseHardwareConfigJson (json : @& ByteArray)
    (plat prod stage major minor sku rfSub mhw : UInt32) : Option HwCfgMatch :=
  (parseHardwareConfigJsonDiag json plat prod stage major minor sku rfSub mhw).map (·.matched)

@[inline]
private def crc32Step (crc b : UInt32) : UInt32 := Id.run do
  let mut c := crc ^^^ b
  for _ in [:8] do
    c := if (c &&& 1) != 0 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
  return c

private partial def crc32PhysLoop (pa endPa : UInt64) (crc : UInt32) : BaseIO UInt32 := do
  if pa >= endPa then return crc ^^^ 0xFFFFFFFF
  let b ← Hal.rd8 pa
  crc32PhysLoop (pa + 1) endPa (crc32Step crc b.toUInt32)

def crc32Phys (pa len : UInt64) : BaseIO UInt32 :=
  crc32PhysLoop pa (pa + len) 0xFFFFFFFF

/-! ## 2. Zero-Heap RFC 1951/1952 Gunzip (`gunzipMem`) -/

@[inline] private def gzLenBase (i : Nat) : UInt32 :=
  match i with
  | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 9 | 7 => 10
  | 8 => 11 | 9 => 13 | 10 => 15 | 11 => 17 | 12 => 19 | 13 => 23 | 14 => 27 | 15 => 31
  | 16 => 35 | 17 => 43 | 18 => 51 | 19 => 59 | 20 => 67 | 21 => 83 | 22 => 99 | 23 => 115
  | 24 => 131 | 25 => 163 | 26 => 195 | 27 => 227 | 28 => 258 | _ => 0

@[inline] private def gzLenExtra (i : Nat) : UInt32 :=
  if i < 8 then 0 else if i < 12 then 1 else if i < 16 then 2 else if i < 20 then 3
  else if i < 24 then 4 else if i < 28 then 5 else 0

@[inline] private def gzDistBase (i : Nat) : UInt32 :=
  match i with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 7 | 6 => 9 | 7 => 13
  | 8 => 17 | 9 => 25 | 10 => 33 | 11 => 49 | 12 => 65 | 13 => 97 | 14 => 129 | 15 => 193
  | 16 => 257 | 17 => 385 | 18 => 513 | 19 => 769 | 20 => 1025 | 21 => 1537 | 22 => 2049 | 23 => 3073
  | 24 => 4097 | 25 => 6145 | 26 => 8193 | 27 => 12289 | 28 => 16385 | 29 => 24577 | _ => 0

@[inline] private def gzDistExtra (i : Nat) : UInt32 :=
  if i < 4 then 0 else ((i.toUInt32 - 2) >>> 1)

@[inline] private def gzClOrder (i : Nat) : Nat :=
  match i with
  | 0 => 16 | 1 => 17 | 2 => 18 | 3 => 0 | 4 => 8 | 5 => 7 | 6 => 9 | 7 => 6
  | 8 => 10 | 9 => 5 | 10 => 11 | 11 => 4 | 12 => 12 | 13 => 3 | 14 => 13 | 15 => 2
  | 16 => 14 | 17 => 1 | 18 => 15 | _ => 0

private partial def gzFillBits (srcPa : UInt64) (endPos pos bitbuf bitcnt need : UInt32) : BaseIO (Bool × UInt32 × UInt32 × UInt32) := do
  if bitcnt >= need then return (true, pos, bitbuf, bitcnt)
  if pos >= endPos then return (false, pos, bitbuf, bitcnt)
  let b ← Hal.rd8 (srcPa + pos.toUInt64)
  let bitbuf' := bitbuf ||| (b.toUInt32 <<< bitcnt)
  gzFillBits srcPa endPos (pos + 1) bitbuf' (bitcnt + 8) need

private def gzReadBits (huffPa : UInt64) (srcPa n : UInt32) : BaseIO (Option UInt32) := do
  let endPos ← Hal.rd32LeMem (gzBsEndPa huffPa)
  let pos    ← Hal.rd32LeMem (gzBsPosPa huffPa)
  let bitbuf ← Hal.rd32LeMem (gzBsBufPa huffPa)
  let bitcnt ← Hal.rd32LeMem (gzBsCntPa huffPa)
  let (ok, pos', buf', cnt') ← gzFillBits srcPa.toUInt64 endPos pos bitbuf bitcnt n
  if !ok then return none
  let mask : UInt32 := if n == 0 then 0 else ((1 : UInt32) <<< n) - 1
  let v := buf' &&& mask
  Hal.wr32LeMem (gzBsPosPa huffPa) pos'
  Hal.wr32LeMem (gzBsBufPa huffPa) (buf' >>> n)
  Hal.wr32LeMem (gzBsCntPa huffPa) (cnt' - n)
  return some v

private def gzBuildHuff (huffPa cntPa symPa lensPa : UInt64) (n : UInt32) : BaseIO Bool := do
  for b in [:16] do
    Hal.wr16LeMem (cntPa + (b * 2).toUInt64) 0
  for i in [:n.toNat] do
    let l ← Hal.rd8 (lensPa + i.toUInt64)
    if l > 15 then return false
    let cp := cntPa + l.toUInt64 * 2
    let c ← Hal.rd16LeMem cp
    Hal.wr16LeMem cp (c + 1)
  let c0 ← Hal.rd16LeMem cntPa
  if c0.toUInt32 == n then return true
  let mut left : UInt32 := 1
  for len in [1:16] do
    left := left <<< 1
    let c ← Hal.rd16LeMem (cntPa + (len * 2).toUInt64)
    if left < c.toUInt32 then return false
    left := left - c.toUInt32
  Hal.wr16LeMem (gzOffsPa huffPa + 2) 0
  for len in [1:15] do
    let prevO ← Hal.rd16LeMem (gzOffsPa huffPa + (len * 2).toUInt64)
    let prevC ← Hal.rd16LeMem (cntPa + (len * 2).toUInt64)
    Hal.wr16LeMem (gzOffsPa huffPa + ((len + 1) * 2).toUInt64) (prevO + prevC)
  for i in [:n.toNat] do
    let l ← Hal.rd8 (lensPa + i.toUInt64)
    if l != 0 then
      let op := gzOffsPa huffPa + l.toUInt64 * 2
      let off ← Hal.rd16LeMem op
      Hal.wr16LeMem op (off + 1)
      Hal.wr16LeMem (symPa + off.toUInt64 * 2) i.toUInt16
  return true

private def gzDecode (huffPa srcPa cntPa symPa : UInt64) : BaseIO (Option UInt32) := do
  let endPos ← Hal.rd32LeMem (gzBsEndPa huffPa)
  let mut pos    ← Hal.rd32LeMem (gzBsPosPa huffPa)
  let mut bitbuf ← Hal.rd32LeMem (gzBsBufPa huffPa)
  let mut bitcnt ← Hal.rd32LeMem (gzBsCntPa huffPa)
  let mut len    : UInt32 := 1
  let mut code   : UInt32 := 0
  let mut first  : UInt32 := 0
  let mut index  : UInt32 := 0
  while len <= 15 do
    if bitcnt < 1 then
      if pos >= endPos then return none
      let b ← Hal.rd8 (srcPa + pos.toUInt64)
      bitbuf := bitbuf ||| (b.toUInt32 <<< bitcnt)
      bitcnt := bitcnt + 8
      pos := pos + 1
    let bit : UInt32 := bitbuf &&& 1
    bitbuf := bitbuf >>> 1
    bitcnt := bitcnt - 1
    let code' := code ||| bit
    let c ← Hal.rd16LeMem (cntPa + len.toUInt64 * 2)
    let cntU : UInt32 := c.toUInt32
    if code' >= first && (code' - first) < cntU then
      let symIdx := (index + (code' - first)).toUInt64
      let sym ← Hal.rd16LeMem (symPa + symIdx * 2)
      Hal.wr32LeMem (gzBsPosPa huffPa) pos
      Hal.wr32LeMem (gzBsBufPa huffPa) bitbuf
      Hal.wr32LeMem (gzBsCntPa huffPa) bitcnt
      return some sym.toUInt32
    len := len + 1
    code := code' <<< 1
    first := (first + cntU) <<< 1
    index := index + cntU
  return none

private partial def gzSkipCstr (srcPa pos endPos : UInt64) : BaseIO (Option UInt64) := do
  if pos >= endPos then return none
  let b ← Hal.rd8 (srcPa + pos)
  if b == 0 then return some (pos + 1)
  gzSkipCstr srcPa (pos + 1) endPos

private partial def gzReadDynLensLoop (huffPa : UInt64) (srcPa idx total : UInt32) : BaseIO Bool := do
  if idx >= total then return true
  match ← gzDecode huffPa srcPa.toUInt64 (gzClCntPa huffPa) (gzClSymPa huffPa) with
  | none => return false
  | some sym =>
    if sym < 16 then
      Hal.wr8 (gzLensPa huffPa + idx.toUInt64) sym.toUInt8
      gzReadDynLensLoop huffPa srcPa (idx + 1) total
    else
      let (val, repOpt) ←
        if sym == 16 then
          if idx == 0 then pure ((0 : UInt8), none)
          else
            let pv ← Hal.rd8 (gzLensPa huffPa + (idx - 1).toUInt64)
            let ex ← gzReadBits huffPa srcPa 2
            pure (pv, ex.map (· + 3))
        else if sym == 17 then
          let ex ← gzReadBits huffPa srcPa 3
          pure ((0 : UInt8), ex.map (· + 3))
        else if sym == 18 then
          let ex ← gzReadBits huffPa srcPa 7
          pure ((0 : UInt8), ex.map (· + 11))
        else
          pure ((0 : UInt8), none)
      match repOpt with
      | none => return false
      | some rep =>
        if idx + rep > total then return false
        for r in [:rep.toNat] do
          Hal.wr8 (gzLensPa huffPa + (idx.toNat + r).toUInt64) val
        gzReadDynLensLoop huffPa srcPa (idx + rep) total

private partial def gzCopyMatchLoop (dstPa opos dist rem : UInt64) : BaseIO Unit := do
  if rem == 0 then return ()
  let b ← Hal.rd8 (dstPa + opos - dist)
  Hal.wr8 (dstPa + opos) b
  gzCopyMatchLoop dstPa (opos + 1) dist (rem - 1)

private partial def gzDecodeStreamLoop (huffPa srcPa dstPa outCap opos : UInt64) : BaseIO (UInt32 × UInt64) := do
  match ← gzDecode huffPa srcPa (gzLitCntPa huffPa) (gzLitSymPa huffPa) with
  | none => return (12, opos)
  | some sym =>
    if sym < 256 then
      if opos >= outCap then return (7, opos)
      Hal.wr8 (dstPa + opos) sym.toUInt8
      gzDecodeStreamLoop huffPa srcPa dstPa outCap (opos + 1)
    else if sym == 256 then
      return (0, opos)
    else
      let lidx := sym - 257
      if lidx >= 29 then return (12, opos)
      let some lex ← gzReadBits huffPa srcPa.toUInt32 (gzLenExtra lidx.toNat) | return (12, opos)
      let length := gzLenBase lidx.toNat + lex
      let some dsym ← gzDecode huffPa srcPa (gzDistCntPa huffPa) (gzDistSymPa huffPa) | return (13, opos)
      if dsym >= 30 then return (13, opos)
      let some dex ← gzReadBits huffPa srcPa.toUInt32 (gzDistExtra dsym.toNat) | return (13, opos)
      let dist := gzDistBase dsym.toNat + dex
      if dist.toUInt64 > opos || length.toUInt64 > outCap - opos then return (14, opos)
      gzCopyMatchLoop dstPa opos dist.toUInt64 length.toUInt64
      gzDecodeStreamLoop huffPa srcPa dstPa outCap (opos + length.toUInt64)

private partial def gzBlockLoop (huffPa srcPa dstPa outCap opos : UInt64) : BaseIO (UInt32 × UInt64) := do
  let some bfinal ← gzReadBits huffPa srcPa.toUInt32 1 | return (5, opos)
  let some btype  ← gzReadBits huffPa srcPa.toUInt32 2 | return (5, opos)
  let mut opos' := opos
  if btype == 0 then
    let mut pos ← Hal.rd32LeMem (gzBsPosPa huffPa)
    let mut bitbuf ← Hal.rd32LeMem (gzBsBufPa huffPa)
    let mut bitcnt ← Hal.rd32LeMem (gzBsCntPa huffPa)
    let rem := bitcnt &&& 7
    bitbuf := bitbuf >>> rem
    bitcnt := bitcnt - rem
    while bitcnt >= 8 do
      pos := pos - 1
      bitcnt := bitcnt - 8
    Hal.wr32LeMem (gzBsBufPa huffPa) 0
    Hal.wr32LeMem (gzBsCntPa huffPa) 0
    let endPos ← Hal.rd32LeMem (gzBsEndPa huffPa)
    if pos + 4 > endPos then return (6, opos')
    let b0 ← Hal.rd8 (srcPa + pos.toUInt64)
    let b1 ← Hal.rd8 (srcPa + pos.toUInt64 + 1)
    let b2 ← Hal.rd8 (srcPa + pos.toUInt64 + 2)
    let b3 ← Hal.rd8 (srcPa + pos.toUInt64 + 3)
    let blen : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8)
    let nlen : UInt32 := b2.toUInt32 ||| (b3.toUInt32 <<< 8)
    pos := pos + 4
    Hal.wr32LeMem (gzBsPosPa huffPa) pos
    if (blen ^^^ 0xFFFF) != nlen then return (6, opos')
    if blen > endPos - pos || blen.toUInt64 > outCap - opos' then return (7, opos')
    Hal.memmove (dstPa + opos') (srcPa + pos.toUInt64) blen.toUInt64
    Hal.wr32LeMem (gzBsPosPa huffPa) (pos + blen)
    opos' := opos' + blen.toUInt64
  else if btype == 1 || btype == 2 then
    if btype == 1 then
      for i in [:144] do Hal.wr8 (gzLensPa huffPa + i.toUInt64) 8
      for i in [144:256] do Hal.wr8 (gzLensPa huffPa + i.toUInt64) 9
      for i in [256:280] do Hal.wr8 (gzLensPa huffPa + i.toUInt64) 7
      for i in [280:288] do Hal.wr8 (gzLensPa huffPa + i.toUInt64) 8
      if !(← gzBuildHuff huffPa (gzLitCntPa huffPa) (gzLitSymPa huffPa) (gzLensPa huffPa) 288) then return (8, opos')
      for i in [:30] do Hal.wr8 (gzLensPa huffPa + i.toUInt64) 5
      if !(← gzBuildHuff huffPa (gzDistCntPa huffPa) (gzDistSymPa huffPa) (gzLensPa huffPa) 30) then return (8, opos')
    else
      let some bHlit  ← gzReadBits huffPa srcPa.toUInt32 5 | return (9, opos')
      let some bHdist ← gzReadBits huffPa srcPa.toUInt32 5 | return (9, opos')
      let some bHclen ← gzReadBits huffPa srcPa.toUInt32 4 | return (9, opos')
      let hlit  := bHlit + 257
      let hdist := bHdist + 1
      let hclen := bHclen + 4
      if hlit > 286 || hdist > 30 then return (9, opos')
      for i in [:19] do Hal.wr8 (gzClLensPa huffPa + i.toUInt64) 0
      for i in [:hclen.toNat] do
        let some v ← gzReadBits huffPa srcPa.toUInt32 3 | return (9, opos')
        Hal.wr8 (gzClLensPa huffPa + (gzClOrder i).toUInt64) v.toUInt8
      if !(← gzBuildHuff huffPa (gzClCntPa huffPa) (gzClSymPa huffPa) (gzClLensPa huffPa) 19) then return (9, opos')
      let total := hlit + hdist
      if !(← gzReadDynLensLoop huffPa srcPa.toUInt32 0 total) then return (10, opos')
      let l256 ← Hal.rd8 (gzLensPa huffPa + 256)
      if l256 == 0 then return (11, opos')
      if !(← gzBuildHuff huffPa (gzLitCntPa huffPa) (gzLitSymPa huffPa) (gzLensPa huffPa) hlit) then return (11, opos')
      if !(← gzBuildHuff huffPa (gzDistCntPa huffPa) (gzDistSymPa huffPa) (gzLensPa huffPa + hlit.toUInt64) hdist) then return (11, opos')
    let (err, opos'') ← gzDecodeStreamLoop huffPa srcPa dstPa outCap opos'
    if err != 0 then return (err, opos'')
    opos' := opos''
  else
    return (5, opos')
  if bfinal == 0 then gzBlockLoop huffPa srcPa dstPa outCap opos'
  else return (0, opos')

/-- Decompresses gzip stream `[srcPa .. srcPa + srcLen)` into `[dstPa .. dstPa + dstCap)`.
    Returns `(errCode, outLen, outCrc)` where `errCode == 0` on success. -/
def gunzipMem (srcPa srcLen dstPa dstCap : UInt64) (huffPa : UInt64 := gzScratchPa) : BaseIO (UInt32 × UInt32 × UInt32) := do
  if srcPa == 0 || dstPa == 0 || srcLen < 18 then return (1, 0, 0)
  let m0 ← Hal.rd8 srcPa
  let m1 ← Hal.rd8 (srcPa + 1)
  let m2 ← Hal.rd8 (srcPa + 2)
  if m0 != 0x1F || m1 != 0x8B || m2 != 0x08 then return (2, 0, 0)
  let flg ← Hal.rd8 (srcPa + 3)
  if (flg &&& 0xE0) != 0 then return (3, 0, 0)
  let mut pos : UInt64 := 10
  let endPos : UInt64 := srcLen - 8
  if (flg &&& 0x04) != 0 then
    if pos + 2 > endPos then return (4, 0, 0)
    let xlen ← Hal.rd16LeMem (srcPa + pos)
    pos := pos + 2
    if xlen.toUInt64 > endPos - pos then return (4, 0, 0)
    pos := pos + xlen.toUInt64
  if (flg &&& 0x08) != 0 then
    match ← gzSkipCstr srcPa pos endPos with
    | none => return (4, 0, 0)
    | some p => pos := p
  if (flg &&& 0x10) != 0 then
    match ← gzSkipCstr srcPa pos endPos with
    | none => return (4, 0, 0)
    | some p => pos := p
  if (flg &&& 0x02) != 0 then
    if pos + 2 > endPos then return (4, 0, 0)
    pos := pos + 2
  Hal.wr32LeMem (gzBsPosPa huffPa) pos.toUInt32
  Hal.wr32LeMem (gzBsEndPa huffPa) endPos.toUInt32
  Hal.wr32LeMem (gzBsBufPa huffPa) 0
  Hal.wr32LeMem (gzBsCntPa huffPa) 0
  let (err, opos) ← gzBlockLoop huffPa srcPa dstPa dstCap 0
  if err != 0 then return (err, opos.toUInt32, 0)
  let trPa := srcPa + srcLen - 8
  let trCrc ← Hal.rd32LeMem trPa
  let trSz  ← Hal.rd32LeMem (trPa + 4)
  let crc ← crc32Phys dstPa opos
  let outLen := opos.toUInt32
  if crc != trCrc || outLen != trSz then return (15, outLen, crc)
  return (0, outLen, crc)

/-! ## 3. Read-Only F2FS Reader (`efs`, `modem_userdata`, `persist`) -/

structure F2fsNatJournalEntry where
  nid : UInt32
  ino : UInt32
  blk : UInt32

structure F2fsCtx where
  valid       : Bool := false
  partLba     : UInt64 := 0
  blksPerSeg  : UInt32 := 0
  totalBlocks : UInt64 := 0
  cpBlkaddr   : UInt32 := 0
  natBlkaddr  : UInt32 := 0
  rootIno     : UInt32 := 0
  cpPayload   : UInt32 := 0
  feature     : UInt32 := 0
  cpVer       : UInt64 := 0
  cpBaseBlk   : UInt32 := 0
  cpFlags     : UInt32 := 0
  cpTotalBlks : UInt32 := 0
  cpStartSum  : UInt32 := 0
  nextFreeNid : UInt32 := 0
  sitBmSz     : UInt32 := 0
  natBmSz     : UInt32 := 0
  natBmOff    : UInt32 := 0
  natBm       : ByteArray := ByteArray.emptyWithCapacity 0
  nj          : Array F2fsNatJournalEntry := #[]

structure F2fsFile where
  valid       : Bool := false
  ino         : UInt32 := 0
  blkaddr     : UInt32 := 0
  flags       : UInt32 := 0
  addrOff     : UInt32 := 0
  xattrU32    : UInt32 := 0
  size        : UInt64 := 0
  blocks      : UInt64 := 0
  inlineFlags : UInt8 := 0

private structure F2fsCacheState where
  natValid   : Bool := false
  natPartLba : UInt64 := 0
  natBlkNr   : UInt32 := 0
  fileValid  : Bool := false
  filePartLba : UInt64 := 0
  fileIno    : UInt32 := 0
  dnid       : UInt32 := 0
  inid       : UInt32 := 0
  dataFblk   : UInt32 := 0xFFFFFFFF
  deriving Inhabited

initialize f2fsCacheRef : IO.Ref F2fsCacheState ← IO.mkRef {}

def f2fsResetCache : BaseIO Unit :=
  f2fsCacheRef.set {}

private def f2fsReadBlk (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (partLba blk dstPa : UInt64) : BaseIO Bool := do
  if partLba == 0 || isQemuVirt then return false
  let res ← Ufs.readBlock false arena 0 (partLba + blk)
  if (res >>> 32) != 1 || ((res >>> 8) &&& 0xFF) != 0 || ((res >>> 16) &&& 0xFF) != 0 then
    return false
  Hal.memmove dstPa (Ufs.arenaDataPa arena) 4096
  return true

private def f2fsParseNj (jhdrPa : UInt64) : BaseIO (Array F2fsNatJournalEntry) := do
  let nRaw ← Hal.rd16LeMem jhdrPa
  let n := if nRaw.toNat > 38 then 38 else nRaw.toNat
  let mut arr := Array.mkEmpty n
  for i in [:n] do
    let e := jhdrPa + 2 + i.toUInt64 * 13
    let nid ← Hal.rd32LeMem e
    let ino ← Hal.rd32LeMem (e + 5)
    let blk ← Hal.rd32LeMem (e + 9)
    arr := arr.push { nid, ino, blk }
  return arr

private def f2fsNatBmBit (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (fs : F2fsCtx) (blockOff : UInt32) : BaseIO Bool := do
  let byteIdx := blockOff >>> 3
  if byteIdx >= fs.natBmSz then return false
  let byteVal ←
    if byteIdx.toNat < fs.natBm.size then
      pure (fs.natBm.get! byteIdx.toNat)
    else
      let absOff := fs.natBmOff + byteIdx
      let blk := fs.cpBaseBlk.toUInt64 + (absOff >>> 12).toUInt64
      if !(← f2fsReadBlk isQemuVirt arena fs.partLba blk f2fsTmpBlkPa) then
        pure 0
      else
        Hal.rd8 (f2fsTmpBlkPa + (absOff &&& 0xFFF).toUInt64)
  let bitMask : UInt8 := ((1 : UInt8) <<< (7 - (blockOff &&& 7)).toUInt8)
  return (byteVal &&& bitMask) != 0

private def f2fsLookupNat (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (fs : F2fsCtx)
    (nid : UInt32) : BaseIO (Option (UInt32 × UInt32)) := do
  if !fs.valid || nid == 0 then return none
  for ent in fs.nj do
    if ent.nid == nid then
      if ent.blk == 0 then return none
      return some (ent.ino, ent.blk)
  let blkNr := nid / 455
  let idx   := nid % 455
  let st ← f2fsCacheRef.get
  if !st.natValid || st.natPartLba != fs.partLba || st.natBlkNr != blkNr then
    let mut pblk := fs.natBlkaddr + (blkNr <<< 1) - (blkNr &&& (fs.blksPerSeg - 1))
    if ← f2fsNatBmBit isQemuVirt arena fs blkNr then
      pblk := pblk + fs.blksPerSeg
    if !(← f2fsReadBlk isQemuVirt arena fs.partLba pblk.toUInt64 f2fsNatBlkPa) then
      return none
    f2fsCacheRef.set { st with natValid := true, natPartLba := fs.partLba, natBlkNr := blkNr }
  let entPa := f2fsNatBlkPa + idx.toUInt64 * 9
  let ino ← Hal.rd32LeMem (entPa + 1)
  let blk ← Hal.rd32LeMem (entPa + 5)
  if blk == 0 then return none
  return some (ino, blk)

def f2fsMount (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (partLba : UInt64) : BaseIO (Option F2fsCtx) := do
  if isQemuVirt || partLba == 0 then return none
  f2fsResetCache
  let mut sbOk := false
  for sblk in [0, 1] do
    if ← f2fsReadBlk false arena partLba sblk.toUInt64 f2fsTmpBlkPa then
      if (← Hal.rd32LeMem (f2fsTmpBlkPa + 0x400)) == 0xF2F52010 then
        sbOk := true
        break
  if !sbOk then return none
  let sbPa := f2fsTmpBlkPa + 0x400
  let logBlksz ← Hal.rd32LeMem (sbPa + 0x10)
  let logBseg  ← Hal.rd32LeMem (sbPa + 0x14)
  if logBlksz != 12 || logBseg > 16 then return none
  let blksPerSeg : UInt32 := (1 : UInt32) <<< logBseg
  let totalBlocks ← Hal.rd64LeMem (sbPa + 0x28)
  let cpBlkaddr   ← Hal.rd32LeMem (sbPa + 0x4C)
  let natBlkaddr  ← Hal.rd32LeMem (sbPa + 0x54)
  let rootIno     ← Hal.rd32LeMem (sbPa + 0x60)
  let cpPayload   ← Hal.rd32LeMem (sbPa + 0x680)
  let feature     ← Hal.rd32LeMem (sbPa + 0x884)
  let mut havePack := false
  let mut bestVer : UInt64 := 0
  let mut bestBase : UInt32 := 0
  for p in [0, 1] do
    let pbase := cpBlkaddr + p.toUInt32 * blksPerSeg
    if ← f2fsReadBlk false arena partLba pbase.toUInt64 f2fsTmpBlkPa then
      let ver1 ← Hal.rd64LeMem (f2fsTmpBlkPa + 0x00)
      let total ← Hal.rd32LeMem (f2fsTmpBlkPa + 0x88)
      if total >= 2 && total <= blksPerSeg then
        if ← f2fsReadBlk false arena partLba (pbase + total - 1).toUInt64 f2fsTmpBlkPa then
          let ver2 ← Hal.rd64LeMem (f2fsTmpBlkPa + 0x00)
          if ver1 == ver2 && (!havePack || ver1 > bestVer) then
            havePack := true
            bestVer := ver1
            bestBase := pbase
  if !havePack then return none
  if !(← f2fsReadBlk false arena partLba bestBase.toUInt64 f2fsTmpBlkPa) then return none
  let cpFlags     ← Hal.rd32LeMem (f2fsTmpBlkPa + 0x84)
  let cpTotalBlks ← Hal.rd32LeMem (f2fsTmpBlkPa + 0x88)
  let cpStartSum  ← Hal.rd32LeMem (f2fsTmpBlkPa + 0x8C)
  let nextFreeNid ← Hal.rd32LeMem (f2fsTmpBlkPa + 0x98)
  let sitBmSz     ← Hal.rd32LeMem (f2fsTmpBlkPa + 0x9C)
  let natBmSz     ← Hal.rd32LeMem (f2fsTmpBlkPa + 0xA0)
  let curData0    ← Hal.rd32LeMem (f2fsTmpBlkPa + 0x54)
  let natBmOff : UInt32 :=
    if (cpFlags &&& 0x400) != 0 then 0x0C4
    else if cpPayload > 0 then 0x0C0
    else 0x0C0 + sitBmSz
  let copyLen := if natBmSz > 4096 then 4096 else natBmSz
  let mut natBm := ByteArray.emptyWithCapacity copyLen.toNat
  let mut copied : UInt32 := 0
  while copied < copyLen do
    let absOff := natBmOff + copied
    let blkRel := absOff >>> 12
    let inBlk  := absOff &&& 0xFFF
    let avail  := 4096 - inBlk
    let take   := if avail < copyLen - copied then avail else copyLen - copied
    if !(← f2fsReadBlk false arena partLba (bestBase + blkRel).toUInt64 f2fsTmpBlkPa) then break
    for i in [:take.toNat] do
      let b ← Hal.rd8 (f2fsTmpBlkPa + inBlk.toUInt64 + i.toUInt64)
      natBm := natBm.push b
    copied := copied + take
  let mut nj : Array F2fsNatJournalEntry := #[]
  if (cpFlags &&& 0x04) != 0 then
    if cpStartSum < cpTotalBlks then
      if ← f2fsReadBlk false arena partLba (bestBase + cpStartSum).toUInt64 f2fsTmpBlkPa then
        nj ← f2fsParseNj f2fsTmpBlkPa
  else if curData0 != 0xFFFFFFFF then
    let baseSum : UInt32 := if (cpFlags &&& 0x21) != 0 then 6 else 3
    if cpTotalBlks >= baseSum + 2 then
      let sblk := bestBase + cpTotalBlks - (baseSum + 1)
      if ← f2fsReadBlk false arena partLba sblk.toUInt64 f2fsTmpBlkPa then
        if (← Hal.rd8 (f2fsTmpBlkPa + 0xFFB)) == 0 then
          nj ← f2fsParseNj (f2fsTmpBlkPa + 0xE00)
  return some {
    valid := true, partLba, blksPerSeg, totalBlocks, cpBlkaddr, natBlkaddr, rootIno,
    cpPayload, feature, cpVer := bestVer, cpBaseBlk := bestBase, cpFlags, cpTotalBlks,
    cpStartSum, nextFreeNid, sitBmSz, natBmSz, natBmOff, natBm, nj
  }

private def f2fsInodeAddrOff (fs : F2fsCtx) (nodePa : UInt64) : BaseIO (UInt32 × UInt32 × UInt32) := do
  let inl ← Hal.rd8 (nodePa + 0x03)
  let extraBRaw ← if (inl &&& 0x20) != 0 then Hal.rd16LeMem (nodePa + 0x168) else pure 0
  let extraB : UInt32 := if extraBRaw.toUInt32 > 512 || (extraBRaw.toUInt32 &&& 3) != 0 then 0 else extraBRaw.toUInt32
  let xattrU32 : UInt32 ←
    if (inl &&& 0x01) != 0 then
      if (inl &&& 0x20) != 0 && (fs.feature &&& 0x40) != 0 then
        let x ← Hal.rd16LeMem (nodePa + 0x16A)
        pure x.toUInt32
      else
        pure 50
    else
      pure 0
  let usedU32 := (extraB >>> 2) + xattrU32
  let addrs := if usedU32 < 923 then 923 - usedU32 else 0
  return (0x168 + extraB, xattrU32, addrs)

private def f2fsFillFile (fs : F2fsCtx) (nodePa : UInt64) (ino blk : UInt32) : BaseIO F2fsFile := do
  let size   ← Hal.rd64LeMem (nodePa + 0x10)
  let blocks ← Hal.rd64LeMem (nodePa + 0x18)
  let flags  ← Hal.rd32LeMem (nodePa + 0x50)
  let inl    ← Hal.rd8 (nodePa + 0x03)
  let (addrOff, xattrU32, _) ← f2fsInodeAddrOff fs nodePa
  return { valid := true, ino, blkaddr := blk, flags, addrOff, xattrU32, size, blocks, inlineFlags := inl }

private def f2fsBytesEq (pa : UInt64) (target : @& ByteArray) (len : UInt32) : BaseIO Bool := do
  if len.toNat != target.size then return false
  for i in [:target.size] do
    let b ← Hal.rd8 (pa + i.toUInt64)
    if b != target.get! i then return false
  return true

private partial def f2fsScanDentries (basePa nr bmBytes deRel fnRel bit : UInt64) (target : @& ByteArray) : BaseIO UInt32 := do
  if bit >= nr then return 0
  let byteIdx := bit >>> 3
  if byteIdx >= bmBytes then
    return ← f2fsScanDentries basePa nr bmBytes deRel fnRel (bit + 1) target
  let bmByte ← Hal.rd8 (basePa + byteIdx)
  if ((bmByte >>> (bit &&& 7).toUInt8) &&& 1) == 0 then
    return ← f2fsScanDentries basePa nr bmBytes deRel fnRel (bit + 1) target
  let de := basePa + deRel + bit * 11
  let dino ← Hal.rd32LeMem (de + 4)
  let dlen ← Hal.rd16LeMem (de + 8)
  if dlen == 0 then
    return ← f2fsScanDentries basePa nr bmBytes deRel fnRel (bit + 1) target
  let slots := ((dlen.toUInt64 + 7) / 8)
  if bit + slots > nr then return 0
  if dino != 0 then
    if ← f2fsBytesEq (basePa + fnRel + bit * 8) target dlen.toUInt32 then
      return dino
  f2fsScanDentries basePa nr bmBytes deRel fnRel (bit + slots) target

private def f2fsCheckInodeTarget (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (fs : F2fsCtx)
    (ino : UInt32) (wantDir : Bool) : BaseIO (Option (UInt32 × F2fsFile)) := do
  match ← f2fsLookupNat isQemuVirt arena fs ino with
  | none => return none
  | some (natIno, fblk) =>
    if natIno != ino || fblk == 0 || fblk.toUInt64 >= fs.totalBlocks then return none
    if !(← f2fsReadBlk isQemuVirt arena fs.partLba fblk.toUInt64 f2fsTmpBlkPa) then return none
    let fm ← Hal.rd16LeMem f2fsTmpBlkPa
    let ftype := fm &&& 0xF000
    if wantDir then
      if ftype != 0x4000 then return none
      return some (ino, { valid := true, ino, blkaddr := fblk })
    else
      if ftype != 0x8000 then return none
      let f ← f2fsFillFile fs f2fsTmpBlkPa ino fblk
      return some (ino, f)

def f2fsFindInDir (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (fs : F2fsCtx)
    (dirIno : UInt32) (name : String) (wantDir : Bool := false) : BaseIO (Option F2fsFile) := do
  if !fs.valid || dirIno == 0 then return none
  match ← f2fsLookupNat isQemuVirt arena fs dirIno with
  | none => return none
  | some (natIno, rblk) =>
    if natIno != dirIno || rblk == 0 || rblk.toUInt64 >= fs.totalBlocks then return none
    if !(← f2fsReadBlk isQemuVirt arena fs.partLba rblk.toUInt64 f2fsDirBlkPa) then return none
    let rmode ← Hal.rd16LeMem f2fsDirBlkPa
    if (rmode &&& 0xF000) != 0x4000 then return none
    let (addrOff, _, addrs) ← f2fsInodeAddrOff fs f2fsDirBlkPa
    let inl ← Hal.rd8 (f2fsDirBlkPa + 0x03)
    let target := name.toUTF8
    let mut foundIno : UInt32 := 0
    if (inl &&& 0x04) != 0 then
      let maxInl := if addrs > 1 then 4 * (addrs - 1) else 0
      let nr := (maxInl * 8) / 153
      let bmB := (nr + 7) / 8
      if maxInl >= 19 * nr + bmB && nr > 0 then
        let resB := maxInl - (19 * nr + bmB)
        let deRel := bmB + resB
        let fnRel := deRel + 11 * nr
        foundIno ← f2fsScanDentries (f2fsDirBlkPa + addrOff.toUInt64 + 4) nr.toUInt64 bmB.toUInt64
          deRel.toUInt64 fnRel.toUInt64 0 target
    else
      let rsz ← Hal.rd64LeMem (f2fsDirBlkPa + 0x10)
      let mut dblks := ((rsz + 4095) >>> 12).toUInt32
      if dblks > addrs then dblks := addrs
      if dblks > 64 then dblks := 64
      for b in [:dblks.toNat] do
        if foundIno != 0 then break
        let db ← Hal.rd32LeMem (f2fsDirBlkPa + addrOff.toUInt64 + b.toUInt64 * 4)
        if db != 0 && db.toUInt64 < fs.totalBlocks then
          if ← f2fsReadBlk isQemuVirt arena fs.partLba db.toUInt64 f2fsDataBlkPa then
            foundIno ← f2fsScanDentries f2fsDataBlkPa 214 27 0x1E 0x950 0 target
    if foundIno != 0 then
      match ← f2fsCheckInodeTarget isQemuVirt arena fs foundIno wantDir with
      | some (_, f) => return some f
      | none => pure ()
    if dirIno == fs.rootIno && !wantDir then
      let lim := if fs.nextFreeNid > 2048 then 2048 else fs.nextFreeNid
      let mut nid : UInt32 := 4
      while nid < lim do
        match ← f2fsLookupNat isQemuVirt arena fs nid with
        | some (natI, fblk) =>
          if natI == nid && fblk != 0 && fblk.toUInt64 < fs.totalBlocks then
            if ← f2fsReadBlk isQemuVirt arena fs.partLba fblk.toUInt64 f2fsTmpBlkPa then
              let fm ← Hal.rd16LeMem f2fsTmpBlkPa
              if (fm &&& 0xF000) == 0x8000 then
                let nlen ← Hal.rd32LeMem (f2fsTmpBlkPa + 0x58)
                if nlen > 0 && nlen <= 255 then
                  if ← f2fsBytesEq (f2fsTmpBlkPa + 0x5C) target nlen then
                    let f ← f2fsFillFile fs f2fsTmpBlkPa nid fblk
                    return some f
        | none => pure ()
        nid := nid + 1
    return none

private def f2fsMapBlock (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (fs : F2fsCtx) (f : F2fsFile)
    (fblk : UInt32) : BaseIO UInt32 := do
  let usedU32 := ((f.addrOff - 0x168) >>> 2) + f.xattrU32
  let addrsIn := if usedU32 < 923 then 923 - usedU32 else 0
  if fblk < addrsIn then
    return ← Hal.rd32LeMem (f2fsInodeBlkPa + f.addrOff.toUInt64 + fblk.toUInt64 * 4)
  let mut rem := fblk - addrsIn
  if rem < 2 * 1018 then
    let which := rem / 1018
    let slot  := rem % 1018
    let dnid ← Hal.rd32LeMem (f2fsInodeBlkPa + 0xFD4 + which.toUInt64 * 4)
    if dnid == 0 then return 0
    let st ← f2fsCacheRef.get
    if st.dnid != dnid then
      match ← f2fsLookupNat isQemuVirt arena fs dnid with
      | none => return 0
      | some (_, nblk) =>
        if nblk == 0 || nblk.toUInt64 >= fs.totalBlocks then return 0
        if !(← f2fsReadBlk isQemuVirt arena fs.partLba nblk.toUInt64 f2fsDnodeBlkPa) then return 0
        f2fsCacheRef.set { (← f2fsCacheRef.get) with dnid }
    return ← Hal.rd32LeMem (f2fsDnodeBlkPa + slot.toUInt64 * 4)
  rem := rem - 2 * 1018
  let indSpan : UInt64 := 1018 * 1018
  if rem.toUInt64 < 2 * indSpan then
    let whichI := (rem.toUInt64 / indSpan).toUInt32
    let irem   := (rem.toUInt64 % indSpan).toUInt32
    let dslot  := irem / 1018
    let slot   := irem % 1018
    let inid ← Hal.rd32LeMem (f2fsInodeBlkPa + 0xFD4 + (2 + whichI).toUInt64 * 4)
    if inid == 0 then return 0
    let st ← f2fsCacheRef.get
    if st.inid != inid then
      match ← f2fsLookupNat isQemuVirt arena fs inid with
      | none => return 0
      | some (_, nblk) =>
        if nblk == 0 || nblk.toUInt64 >= fs.totalBlocks then return 0
        if !(← f2fsReadBlk isQemuVirt arena fs.partLba nblk.toUInt64 f2fsIndBlkPa) then return 0
        f2fsCacheRef.set { (← f2fsCacheRef.get) with inid }
    let dnid ← Hal.rd32LeMem (f2fsIndBlkPa + dslot.toUInt64 * 4)
    if dnid == 0 then return 0
    let st2 ← f2fsCacheRef.get
    if st2.dnid != dnid then
      match ← f2fsLookupNat isQemuVirt arena fs dnid with
      | none => return 0
      | some (_, nblk) =>
        if nblk == 0 || nblk.toUInt64 >= fs.totalBlocks then return 0
        if !(← f2fsReadBlk isQemuVirt arena fs.partLba nblk.toUInt64 f2fsDnodeBlkPa) then return 0
        f2fsCacheRef.set { (← f2fsCacheRef.get) with dnid }
    return ← Hal.rd32LeMem (f2fsDnodeBlkPa + slot.toUInt64 * 4)
  return 0

def f2fsReadBytesToPhys (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (fs : F2fsCtx) (f : F2fsFile)
    (off dstPa len : UInt64) : BaseIO UInt64 := do
  if !fs.valid || !f.valid || off >= f.size || len == 0 then return 0
  let avail := f.size - off
  let want := if len < avail then len else avail
  let st0 ← f2fsCacheRef.get
  if !st0.fileValid || st0.filePartLba != fs.partLba || st0.fileIno != f.ino then
    if !(← f2fsReadBlk isQemuVirt arena fs.partLba f.blkaddr.toUInt64 f2fsInodeBlkPa) then return 0
    f2fsCacheRef.set { st0 with
      fileValid := true, filePartLba := fs.partLba, fileIno := f.ino,
      dnid := 0, inid := 0, dataFblk := 0xFFFFFFFF }
  if (f.inlineFlags &&& 0x02) != 0 then
    let usedU32 := ((f.addrOff - 0x168) >>> 2) + f.xattrU32
    let addrsIn := if usedU32 < 923 then 923 - usedU32 else 0
    let maxInl : UInt64 := if addrsIn > 1 then (4 * (addrsIn - 1)).toUInt64 else 0
    if (f.inlineFlags &&& 0x08) != 0 && off < maxInl then
      let cp := if maxInl - off < want then maxInl - off else want
      Hal.memmove dstPa (f2fsInodeBlkPa + f.addrOff.toUInt64 + 4 + off) cp
      if cp < want then Hal.memzero (dstPa + cp) (want - cp)
    else
      Hal.memzero dstPa want
    return want
  let mut total : UInt64 := 0
  while total < want do
    let cur := off + total
    let fblk := (cur >>> 12).toUInt32
    let inBlk := cur &&& 0xFFF
    let availB := 4096 - inBlk
    let take := if availB < want - total then availB else want - total
    let pblk ← f2fsMapBlock isQemuVirt arena fs f fblk
    if pblk == 0 || pblk == 0xFFFFFFFF || pblk.toUInt64 >= fs.totalBlocks then
      Hal.memzero (dstPa + total) take
    else
      let st ← f2fsCacheRef.get
      if st.dataFblk != fblk then
        if !(← f2fsReadBlk isQemuVirt arena fs.partLba pblk.toUInt64 f2fsDataBlkPa) then break
        f2fsCacheRef.set { st with dataFblk := fblk }
      Hal.memmove (dstPa + total) (f2fsDataBlkPa + inBlk) take
    total := total + take
  return total

def f2fsReadBytes (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (fs : F2fsCtx) (f : F2fsFile)
    (off len : UInt64) : BaseIO ByteArray := do
  let take := if len > 4096 then 4096 else len
  let rd ← f2fsReadBytesToPhys isQemuVirt arena fs f off f2fsTmpBlkPa take
  Hal.readBytes f2fsTmpBlkPa rd.toUInt32

/-! ## 4. QEMU Self-Test (`selfTestModemFs`) -/

private def testGzStored : ByteArray := ByteArray.mk #[
  0x1F, 0x8B, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03,
  0x01, 0x08, 0x00, 0xF7, 0xFF,
  0x53, 0x49, 0x4C, 0x4F, 0x35, 0x34, 0x30, 0x30,
  0xE9, 0x5D, 0x29, 0xD0, 0x08, 0x00, 0x00, 0x00
]

-- Gzip (dynamic Huffman deflate) of 73-byte string: "HELLO SILO MODEM! HELLO SILO MODEM! 1234567890 ABCDEFGHIJKLMNOPQRSTUVWXYZ"
private def testGzFixed : ByteArray := ByteArray.mk #[
  0x1F, 0x8B, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x13,
  0xF3, 0x70, 0xF5, 0xF1, 0xF1, 0x57, 0x08, 0xF6, 0x04, 0x12,
  0xBE, 0xFE, 0x2E, 0xAE, 0xBE, 0x8A, 0x0A, 0x1E, 0x18, 0x22,
  0x86, 0x46, 0xC6, 0x26, 0xA6, 0x66, 0xE6, 0x16, 0x96, 0x06,
  0x0A, 0x8E, 0x4E, 0xCE, 0x2E, 0xAE, 0x6E, 0xEE, 0x1E, 0x9E,
  0x5E, 0xDE, 0x3E, 0xBE, 0x7E, 0xFE, 0x01, 0x81, 0x41, 0xC1,
  0x21, 0xA1, 0x61, 0xE1, 0x11, 0x91, 0x51, 0x00, 0x30, 0xA3,
  0xC4, 0xBB, 0x49, 0x00, 0x00, 0x00
]

private def testHwCfgJson : ByteArray :=
  ("{\"configurations\":[" ++
   "{\"platform\":4,\"product\":7,\"config_table\":[{\"config_file\":\"/mnt/vendor/modem_img/images/default/RF_CFG_skip0\",\"stage\":1,\"major\":1,\"minor\":0,\"rf_sub\":0,\"rf_sku\":0,\"rfid\":0,\"hwinfo\":0,\"modem_hw\":0}]}," ++
   "{\"platform\":6,\"product\":8,\"config_table\":[" ++
     "{\"config_file\":\"/mnt/vendor/modem_img/images/default/RF_CFG_49d098cb5398eb12b7b5d140ce9c1c66efd59d24\",\"stage\":6,\"major\":1,\"minor\":0,\"rf_sub\":0,\"rf_sku\":0,\"rfid\":223,\"hwinfo\":321,\"modem_hw\":0}," ++
     "{\"config_file\":\"/mnt/vendor/modem_img/images/default/RF_CFG_ea3a795ef09e64478197c078addb9ad0ce3bd680.gz\",\"stage\":6,\"major\":1,\"minor\":0,\"rf_sub\":1,\"rf_sku\":0,\"rfid\":225,\"hwinfo\":321,\"modem_hw\":0}" ++
   "]}," ++
   "{\"platform\":6,\"product\":19,\"config_table\":[" ++
     "{\"config_file\":\"/mnt/vendor/modem_img/images/default/RF_CFG_old_stg1\",\"stage\":1,\"major\":1,\"minor\":0,\"rf_sub\":0,\"rf_sku\":1,\"rfid\":101,\"hwinfo\":111,\"modem_hw\":0}," ++
     "{\"config_file\":\"/mnt/vendor/modem_img/images/default/RF_CFG_stallion_sku0\",\"stage\":5,\"major\":1,\"minor\":0,\"rf_sub\":0,\"rf_sku\":0,\"rfid\":501,\"hwinfo\":401,\"modem_hw\":0}" ++
   "]}," ++
   "{\"platform\":6,\"product\":19,\"config_table\":[" ++
     "{\"config_file\":\"/mnt/vendor/modem_img/images/default/RF_CFG_stallion_sku1_mp\",\"stage\":5,\"major\":1,\"minor\":0,\"rf_sub\":0,\"rf_sku\":1,\"rfid\":502,\"hwinfo\":402,\"modem_hw\":0}" ++
   "]}]}").toUTF8

def selfTestModemFs (scratchBase : UInt64) : BaseIO Bool := do
  let m0 := resolveHwCfgMatch 6 8 0 0
  let m1 := resolveHwCfgMatch 6 8 0 1
  let hwOk := m0.hwinfo == 321 && m0.rfid == 223 && m1.rfid == 225
  let jKom0 := parseHardwareConfigJson testHwCfgJson 6 8 6 1 0 0 0 0
  let jKom1 := parseHardwareConfigJson testHwCfgJson 6 8 6 1 0 0 1 0
  let jStal := parseHardwareConfigJsonDiag testHwCfgJson 6 19 6 1 0 1 0 0
  let jMiss := parseHardwareConfigJson testHwCfgJson 9 99 6 1 0 0 0 0
  let jBad  := parseHardwareConfigJson "{bad".toUTF8 6 8 6 1 0 0 0 0
  let jBadCfgArr := parseHardwareConfigJson "{\"configurations\":[}".toUTF8 6 8 6 1 0 0 0 0
  let jBadTblArr := parseHardwareConfigJson "{\"configurations\":[{\"platform\":6,\"product\":8,\"config_table\":[}]}".toUTF8 6 8 6 1 0 0 0 0
  let jsonOk :=
    (jKom0 == some { hwinfo := 321, rfid := 223, rfCfgName := "RF_CFG_49d098cb5398eb12b7b5d140ce9c1c66efd59d24" }) &&
    (jKom1 == some { hwinfo := 321, rfid := 225, rfCfgName := "RF_CFG_ea3a795ef09e64478197c078addb9ad0ce3bd680" }) &&
    (match jStal with
     | some d =>
       d.matched.hwinfo == 402 && d.matched.rfid == 502 &&
       d.matched.rfCfgName == "RF_CFG_stallion_sku1_mp" &&
       d.candCount == 3 && d.tier == 3 && d.stage == 5
     | none => false) &&
    jMiss.isNone && jBad.isNone && jBadCfgArr.isNone && jBadTblArr.isNone
  let srcPa  := scratchBase + 0x10000
  let dstPa  := scratchBase + 0x12000
  let huffPa := scratchBase + 0x14000
  Hal.writeBytes srcPa testGzStored 0 testGzStored.size.toUInt32
  let (e0, l0, _) ← gunzipMem srcPa testGzStored.size.toUInt64 dstPa 4096 huffPa
  let out0 ← Hal.readBytes dstPa l0
  let gz0Ok := e0 == 0 && l0 == 8 && out0.get! 0 == 0x53 && out0.get! 7 == 0x30
  Hal.writeBytes srcPa testGzFixed 0 testGzFixed.size.toUInt32
  let (e1, l1, _) ← gunzipMem srcPa testGzFixed.size.toUInt64 dstPa 4096 huffPa
  let out1 ← Hal.readBytes dstPa l1
  let gz1Ok := e1 == 0 && l1 == 73 && out1.get! 0 == 0x48 && out1.get! 72 == 0x5A
  return hwOk && jsonOk && gz0Ok && gz1Ok

end ModemFs

end SiloEl2
