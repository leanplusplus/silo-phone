import SiloEl2.Hal

/-! # SiloEl2.CapJson — Freestanding JSON & RFC 7231 HTTP `Date:` Codec

Zero `Lean.Data.Json`, zero `Std.Data.HashMap`, and zero `Int` / `Float` runtime symbols so
`SiloEl2.CapBroker` links cleanly into freestanding ARM64 EL2 (`ln_unikernel_rt.c`). -/

namespace SiloEl2

namespace CapJson

/-- Signed 64-bit JSON integer representation without `Int` runtime dependencies. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (neg : Bool) (mag : UInt64)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kv : List (String × JVal))
  deriving Inhabited

def JVal.asBool? : JVal → Option Bool
  | .bool b => some b
  | _ => none

def JVal.asStr? : JVal → Option String
  | .str s => some s
  | _ => none

def JVal.asUInt64? : JVal → Option UInt64
  | .num false mag => some mag
  | _ => none

def JVal.asNat? : JVal → Option Nat
  | .num false mag => some mag.toNat
  | _ => none

def JVal.asSigned? : JVal → Option (Bool × UInt64)
  | .num neg mag => some (neg, mag)
  | _ => none

def JVal.asArr? : JVal → Option (List JVal)
  | .arr xs => some xs
  | _ => none

def JVal.asObj? : JVal → Option (List (String × JVal))
  | .obj kv => some kv
  | _ => none

def JVal.field? (v : JVal) (k : String) : Option JVal :=
  match v with
  | .obj kv => (kv.find? fun (ek, _) => ek == k).map (·.2)
  | _ => none

def JVal.fieldStr? (v : JVal) (k : String) : Option String :=
  (v.field? k).bind JVal.asStr?

def JVal.fieldBool? (v : JVal) (k : String) : Option Bool :=
  (v.field? k).bind JVal.asBool?

def JVal.fieldUInt64? (v : JVal) (k : String) : Option UInt64 :=
  (v.field? k).bind JVal.asUInt64?

def JVal.fieldSigned? (v : JVal) (k : String) : Option (Bool × UInt64) :=
  (v.field? k).bind JVal.asSigned?

def JVal.fieldArr? (v : JVal) (k : String) : Option (List JVal) :=
  (v.field? k).bind JVal.asArr?

def JVal.fieldObj? (v : JVal) (k : String) : Option (List (String × JVal)) :=
  (v.field? k).bind JVal.asObj?

/-! ## Hex Helpers -/

private def hexCharLower (n : Nat) : UInt8 :=
  let v := n &&& 0xF
  if v < 10 then (48 + v).toUInt8 else (97 + (v - 10)).toUInt8

def bytesToHex (ba : @& ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity (ba.size * 2)
  for i in [:ba.size] do
    let b := (ba.get! i).toNat
    out := out.push (hexCharLower (b >>> 4))
    out := out.push (hexCharLower (b &&& 0xF))
  return String.fromUTF8? out |>.getD ""

private def hexNib? (b : UInt8) : Option UInt8 :=
  if b >= 0x30 && b <= 0x39 then some (b - 0x30)
  else if b >= 0x61 && b <= 0x66 then some (b - 0x61 + 10)
  else if b >= 0x41 && b <= 0x46 then some (b - 0x41 + 10)
  else none

def hexToBytes? (s : String) : Option ByteArray := Id.run do
  let utf := s.toUTF8
  if utf.size % 2 != 0 then return none
  let n := utf.size / 2
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let some hi := hexNib? (utf.get! (2 * i)) | return none
    let some lo := hexNib? (utf.get! (2 * i + 1)) | return none
    out := out.push ((hi <<< 4) ||| lo)
  return some out

/-! ## JSON Serializer -/

private def pushAscii (b : ByteArray) (s : String) : ByteArray := Id.run do
  let utf := s.toUTF8
  let mut out := b
  for i in [:utf.size] do
    out := out.push (utf.get! i)
  return out

private def pushJsonEscapedStr (b : ByteArray) (s : String) : ByteArray := Id.run do
  let utf := s.toUTF8
  let mut out := b.push 0x22
  for i in [:utf.size] do
    let c := utf.get! i
    if c == 0x22 then out := (out.push 0x5C).push 0x22
    else if c == 0x5C then out := (out.push 0x5C).push 0x5C
    else if c == 0x0A then out := (out.push 0x5C).push 0x6E
    else if c == 0x0D then out := (out.push 0x5C).push 0x72
    else if c == 0x09 then out := (out.push 0x5C).push 0x74
    else if c == 0x08 then out := (out.push 0x5C).push 0x62
    else if c == 0x0C then out := (out.push 0x5C).push 0x66
    else if c < 0x20 then
      out := pushAscii out "\\u00"
      out := out.push (hexCharLower (c.toNat >>> 4))
      out := out.push (hexCharLower (c.toNat &&& 0xF))
    else
      out := out.push c
  return out.push 0x22

private partial def renderListAux (sep : UInt8) (first : Bool) (out : ByteArray)
    (fn : ByteArray → α → ByteArray) : List α → ByteArray
  | [] => out
  | x :: xs =>
    let out1 := if first then out else out.push sep
    renderListAux sep false (fn out1 x) fn xs

partial def renderBytesAux (out : ByteArray) : JVal → ByteArray
  | .null => pushAscii out "null"
  | .bool true => pushAscii out "true"
  | .bool false => pushAscii out "false"
  | .num neg mag =>
    let out1 := if neg && mag != 0 then out.push 0x2D else out
    pushAscii out1 (Nat.repr mag.toNat)
  | .str s => pushJsonEscapedStr out s
  | .arr xs =>
    let out1 := renderListAux 0x2C true (out.push 0x5B) renderBytesAux xs
    out1.push 0x5D
  | .obj kv =>
    let out1 := renderListAux 0x2C true (out.push 0x7B) (fun b (k, v) =>
      let b1 := (pushJsonEscapedStr b k).push 0x3A
      renderBytesAux b1 v) kv
    out1.push 0x7D

def renderBytes (v : JVal) : ByteArray :=
  renderBytesAux (ByteArray.emptyWithCapacity 256) v

def render (v : JVal) : String :=
  String.fromUTF8? (renderBytes v) |>.getD "{}"

/-! ## JSON Parser (Bounded Depth, Freestanding) -/

private def skipWsBytes (b : @& ByteArray) (pos0 : Nat) : Nat := Id.run do
  let mut p := pos0
  while p < b.size do
    let c := b.get! p
    if c == 0x20 || c == 0x09 || c == 0x0A || c == 0x0D then
      p := p + 1
    else break
  return p

private def pushUtf8Cp (out : ByteArray) (cp : UInt32) : ByteArray :=
  if cp <= 0x7F then
    out.push cp.toUInt8
  else if cp <= 0x7FF then
    (out.push (((0xC0 : UInt32) ||| (cp >>> 6)).toUInt8)).push (((0x80 : UInt32) ||| (cp &&& 0x3F)).toUInt8)
  else if cp <= 0xFFFF then
    ((out.push (((0xE0 : UInt32) ||| (cp >>> 12)).toUInt8)).push
      (((0x80 : UInt32) ||| ((cp >>> 6) &&& 0x3F)).toUInt8)).push
      (((0x80 : UInt32) ||| (cp &&& 0x3F)).toUInt8)
  else
    (((out.push (((0xF0 : UInt32) ||| (cp >>> 18)).toUInt8)).push
      (((0x80 : UInt32) ||| ((cp >>> 12) &&& 0x3F)).toUInt8)).push
      (((0x80 : UInt32) ||| ((cp >>> 6) &&& 0x3F)).toUInt8)).push
      (((0x80 : UInt32) ||| (cp &&& 0x3F)).toUInt8)

private def parseStrBytes (b : @& ByteArray) (pos0 : Nat) : Option (String × Nat) := Id.run do
  if pos0 >= b.size || b.get! pos0 != 0x22 then return none
  let mut p := pos0 + 1
  let mut out := ByteArray.emptyWithCapacity 64
  while p < b.size do
    let c := b.get! p
    p := p + 1
    if c == 0x22 then
      match String.fromUTF8? out with
      | some s => return some (s, p)
      | none => return none
    else if c == 0x5C then
      if p >= b.size then return none
      let esc := b.get! p
      p := p + 1
      if esc == 0x22 then out := out.push 0x22
      else if esc == 0x5C then out := out.push 0x5C
      else if esc == 0x2F then out := out.push 0x2F
      else if esc == 0x62 then out := out.push 0x08
      else if esc == 0x66 then out := out.push 0x0C
      else if esc == 0x6E then out := out.push 0x0A
      else if esc == 0x72 then out := out.push 0x0D
      else if esc == 0x74 then out := out.push 0x09
      else if esc == 0x75 then
        if p + 4 > b.size then return none
        let some d0 := hexNib? (b.get! p) | return none
        let some d1 := hexNib? (b.get! (p + 1)) | return none
        let some d2 := hexNib? (b.get! (p + 2)) | return none
        let some d3 := hexNib? (b.get! (p + 3)) | return none
        p := p + 4
        let cp : UInt32 := (d0.toUInt32 <<< 12) ||| (d1.toUInt32 <<< 8) ||| (d2.toUInt32 <<< 4) ||| d3.toUInt32
        out := pushUtf8Cp out cp
      else return none
    else if c < 0x20 then
      return none
    else
      out := out.push c
  return none

private def parseNumBytes (b : @& ByteArray) (pos0 : Nat) : Option (JVal × Nat) := Id.run do
  if pos0 >= b.size then return none
  let mut p := pos0
  let mut neg := false
  if b.get! p == 0x2D then
    neg := true
    p := p + 1
  if p >= b.size then return none
  let c0 := b.get! p
  if c0 < 0x30 || c0 > 0x39 then return none
  -- JSON has no zeros in front, and for some readers 010 is eight.
  if c0 == 0x30 && p + 1 < b.size && b.get! (p + 1) >= 0x30 && b.get! (p + 1) <= 0x39 then return none
  let mut mag : UInt64 := 0
  while p < b.size do
    let c := b.get! p
    if c >= 0x30 && c <= 0x39 then
      let d := (c - 0x30).toUInt64
      if mag > (0xFFFFFFFFFFFFFFFF - d) / 10 then return none
      mag := mag * 10 + d
      p := p + 1
    else break
  -- Reject non-integer fractional/exponent syntax cleanly unless trailing `.0`
  if p < b.size && (b.get! p == 0x2E || b.get! p == 0x65 || b.get! p == 0x45) then
    return none
  return some (.num neg mag, p)

private def matchAsciiAt (b : @& ByteArray) (pos : Nat) (lit : String) : Bool := Id.run do
  let utf := lit.toUTF8
  if pos + utf.size > b.size then return false
  for i in [:utf.size] do
    if b.get! (pos + i) != utf.get! i then return false
  return true

private partial def parseValBytes (b : @& ByteArray) (pos0 depth : Nat) : Option (JVal × Nat) := do
  if depth == 0 then none
  let p := skipWsBytes b pos0
  if p >= b.size then none
  let c := b.get! p
  if c == 0x7B then -- '{'
    parseObjElems b (p + 1) (depth - 1) []
  else if c == 0x5B then -- '['
    parseArrElems b (p + 1) (depth - 1) []
  else if c == 0x22 then -- '"'
    let (s, p1) ← parseStrBytes b p
    some (.str s, p1)
  else if c == 0x74 && matchAsciiAt b p "true" then
    some (.bool true, p + 4)
  else if c == 0x66 && matchAsciiAt b p "false" then
    some (.bool false, p + 5)
  else if c == 0x6E && matchAsciiAt b p "null" then
    some (.null, p + 4)
  else
    parseNumBytes b p
where
  parseArrElems (b : @& ByteArray) (pos0 depth : Nat) (accRev : List JVal) : Option (JVal × Nat) := do
    let p := skipWsBytes b pos0
    if p >= b.size then none
    if b.get! p == 0x5D then
      return (.arr accRev.reverse, p + 1)
    let (v, p1) ← parseValBytes b p depth
    let p2 := skipWsBytes b p1
    if p2 >= b.size then none
    let sep := b.get! p2
    if sep == 0x2C then parseArrElems b (p2 + 1) depth (v :: accRev)
    else if sep == 0x5D then some (.arr (v :: accRev).reverse, p2 + 1)
    else none
  parseObjElems (b : @& ByteArray) (pos0 depth : Nat) (accRev : List (String × JVal)) : Option (JVal × Nat) := do
    let p := skipWsBytes b pos0
    if p >= b.size then none
    if b.get! p == 0x7D then
      return (.obj accRev.reverse, p + 1)
    let (k, p1) ← parseStrBytes b p
    let p2 := skipWsBytes b p1
    if p2 >= b.size || b.get! p2 != 0x3A then none
    let (v, p3) ← parseValBytes b (p2 + 1) depth
    let p4 := skipWsBytes b p3
    if p4 >= b.size then none
    let sep := b.get! p4
    if sep == 0x2C then parseObjElems b (p4 + 1) depth ((k, v) :: accRev)
    else if sep == 0x7D then some (.obj ((k, v) :: accRev).reverse, p4 + 1)
    else none

def parseBytes? (b : @& ByteArray) : Option JVal := do
  let (v, pos1) ← parseValBytes b 0 24
  let posEnd := skipWsBytes b pos1
  if posEnd == b.size then some v else none

def parse? (s : String) : Option JVal :=
  parseBytes? s.toUTF8

/-! ## RFC 7231 HTTP `Date:` IMF-Fixdate Parser (`"Thu, 17 Dec 2026 18:30:00 GMT"`) -/

private def parseDec2? (b : @& ByteArray) (off : Nat) : Option UInt64 :=
  if off + 2 > b.size then none
  else
    let c0 := b.get! off
    let c1 := b.get! (off + 1)
    if c0 >= 0x30 && c0 <= 0x39 && c1 >= 0x30 && c1 <= 0x39 then
      some ((c0 - 0x30).toUInt64 * 10 + (c1 - 0x30).toUInt64)
    else none

private def parseDec4? (b : @& ByteArray) (off : Nat) : Option UInt64 := do
  let hi ← parseDec2? b off
  let lo ← parseDec2? b (off + 2)
  pure (hi * 100 + lo)

private def monthNum? (b : @& ByteArray) (off : Nat) : Option UInt64 :=
  if off + 3 > b.size then none
  else
    let m0 := b.get! off
    let m1 := b.get! (off + 1)
    let m2 := b.get! (off + 2)
    let s := String.fromUTF8? (ByteArray.mk #[m0, m1, m2]) |>.getD ""
    match s with
    | "Jan" => some 1 | "Feb" => some 2 | "Mar" => some 3 | "Apr" => some 4
    | "May" => some 5 | "Jun" => some 6 | "Jul" => some 7 | "Aug" => some 8
    | "Sep" => some 9 | "Oct" => some 10 | "Nov" => some 11 | "Dec" => some 12
    | _ => none

private def isLeapYear (y : UInt64) : Bool :=
  (y % 4 == 0) && ((y % 100 != 0) || (y % 400 == 0))

private def daysInMonth (y m : UInt64) : UInt64 :=
  match m with
  | 1 => 31 | 2 => if isLeapYear y then 29 else 28 | 3 => 31 | 4 => 30
  | 5 => 31 | 6 => 30 | 7 => 31 | 8 => 31
  | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 31
  | _ => 0

/-- Howard Hinnant civil-from-days formula for `y >= 1970`, returning Unix seconds (`>= 0`). -/
def civilToEpochSec? (y m d hh mm ss : UInt64) : Option UInt64 :=
  if y < 1970 || m == 0 || m > 12 || d == 0 || d > daysInMonth y m ||
     hh >= 24 || mm >= 60 || ss >= 60 then
    none
  else
    let y' := if m <= 2 then y - 1 else y
    let era := y' / 400
    let yoe := y' - era * 400
    let mAdj := if m > 2 then m - 3 else m + 9
    let doy := (153 * mAdj + 2) / 5 + d - 1
    let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
    let rawDays := era * 146097 + doe
    if rawDays < 719468 then none
    else
      let days := rawDays - 719468
      some (days * 86400 + hh * 3600 + mm * 60 + ss)

private def trimAsciiBytes (b : @& ByteArray) : ByteArray := Id.run do
  let isSp (c : UInt8) := c == 0x20 || c == 0x09 || c == 0x0D || c == 0x0A
  let mut s := 0
  while s < b.size && isSp (b.get! s) do
    s := s + 1
  let mut e := b.size
  while e > s && isSp (b.get! (e - 1)) do
    e := e - 1
  let mut out := ByteArray.emptyWithCapacity (e - s)
  for i in [s:e] do
    out := out.push (b.get! i)
  return out

/-- Parses an RFC 7231 IMF-fixdate string (e.g. `"Thu, 17 Dec 2026 18:30:00 GMT"`) to Unix epoch ms. -/
def parseHttpDateToEpochMs? (s : String) : Option UInt64 := do
  let b := trimAsciiBytes s.toUTF8
  -- Strict IMF-fixdate: "Day, DD Mon YYYY HH:MM:SS GMT" (29 bytes)
  if b.size != 29 then none
  if b.get! 3 != 0x2C || b.get! 4 != 0x20 || b.get! 7 != 0x20 || b.get! 11 != 0x20 ||
     b.get! 16 != 0x20 || b.get! 19 != 0x3A || b.get! 22 != 0x3A || b.get! 25 != 0x20 then
    none
  if !matchAsciiAt b 26 "GMT" then none
  let day ← parseDec2? b 5
  let mon ← monthNum? b 8
  let yr  ← parseDec4? b 12
  let hh  ← parseDec2? b 17
  let mm  ← parseDec2? b 20
  let ss  ← parseDec2? b 23
  let sec ← civilToEpochSec? yr mon day hh mm ss
  pure (sec * 1000)

theorem civil_epoch_rfc7231_verified :
    civilToEpochSec? 1970 1 1 0 0 0 = some 0 ∧
    civilToEpochSec? 2026 12 17 18 30 0 = some 1797532200 ∧
    civilToEpochSec? 2015 10 21 7 28 0 = some 1445412480 ∧
    civilToEpochSec? 2024 2 29 12 0 0 = some 1709208000 ∧
    civilToEpochSec? 2025 2 29 12 0 0 = none := by
  decide

end CapJson

end SiloEl2
