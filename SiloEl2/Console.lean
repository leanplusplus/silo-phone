import SiloEl2.Hal

/-! Pure Lean 4 UART Console, Boot Log Ring & EL1 MirageOS Console Capture. -/

namespace SiloEl2

namespace Console

def bootLogOff      : UInt64 := 0x0000
def bootLogCap      : Nat    := 16384
def el1CapOff       : UInt64 := 0x4000
def el1CapMax       : Nat    := 512
def hdrUartOff      : UInt64 := 0x4200
def hdrBootLenOff   : UInt64 := 0x4208
def hdrEl1CapLenOff : UInt64 := 0x4210
def hdrUartKindOff  : UInt64 := 0x4218 -- 0 = PL011, 1 = MT7988A 32-bit-stride 16550A

initialize suppressUartTxRef : IO.Ref Bool ← IO.mkRef false

def setSuppressUartTx (v : Bool) : BaseIO Unit :=
  suppressUartTxRef.set v

def init (scratchBase uartBase : UInt64) (is16550 : Bool := false) : BaseIO Unit := do
  Hal.memzero scratchBase 0x4300
  Hal.wr64 (scratchBase + hdrUartOff) uartBase
  Hal.wr64 (scratchBase + hdrUartKindOff) (if is16550 then 1 else 0)

def uartPutByteRaw (scratchBase : UInt64) (b : UInt8) : BaseIO Unit := do
  let uart ← Hal.rd64 (scratchBase + hdrUartOff)
  if uart != 0 then
    let kind ← Hal.rd64 (scratchBase + hdrUartKindOff)
    if kind == 1 then
      -- MT7988A 32-bit-stride 16550A: LSR at +0x14, bit 5 (THRE = 0x20) = TX ready
      for _ in [:100000] do
        let lsr ← Hal.rd32 (uart + 0x14)
        if (lsr &&& 0x20) != 0 then break
      Hal.wr32 uart b.toUInt32
    else
      for _ in [:100000] do
        let fr ← Hal.rd32 (uart + 0x18)
        if (fr &&& 0x20) == 0 then break
      Hal.wr32 uart b.toUInt32

def uartTxBytesRaw (scratchBase : UInt64) (bs : @& ByteArray) : BaseIO Unit := do
  for i in [:bs.size] do
    let b := if h : i < bs.size then bs[i] else 0
    uartPutByteRaw scratchBase b

def uartRxByte? (scratchBase : UInt64) : BaseIO (Option UInt8) := do
  let uart ← Hal.rd64 (scratchBase + hdrUartOff)
  if uart == 0 then return none
  let kind ← Hal.rd64 (scratchBase + hdrUartKindOff)
  if kind == 1 then
    -- MT7988A 32-bit-stride 16550A: LSR at +0x14, bit 0 (DR = 0x01) = RX data ready
    let lsr ← Hal.rd32 (uart + 0x14)
    if (lsr &&& 0x01) == 0 then return none
    let rbr ← Hal.rd32 uart
    return some (rbr &&& 0xFF).toUInt8
  let fr ← Hal.rd32 (uart + 0x18)
  if (fr &&& 0x10) != 0 then return none
  let dr ← Hal.rd32 uart
  return some (dr &&& 0xFF).toUInt8

partial def uartRxByteTimeout? (scratchBase t0 timeoutMs : UInt64) : BaseIO (Option UInt8) := do
  match ← uartRxByte? scratchBase with
  | some b => return some b
  | none =>
    if (← Hal.timeMs) - t0 >= timeoutMs then return none
    Hal.delayMs 1
    uartRxByteTimeout? scratchBase t0 timeoutMs

private partial def uartRxExactLoop (scratchBase dstPa rem tLast timeoutMs : UInt64) : BaseIO Bool := do
  if rem == 0 then return true
  match ← uartRxByte? scratchBase with
  | some b =>
    Hal.wr8 dstPa b
    let now ← Hal.timeMs
    uartRxExactLoop scratchBase (dstPa + 1) (rem - 1) now timeoutMs
  | none =>
    let now ← Hal.timeMs
    if now - tLast >= timeoutMs then return false
    uartRxExactLoop scratchBase dstPa rem tLast timeoutMs

def uartRxExactToMem (scratchBase dstPa totalLen timeoutMs : UInt64) : BaseIO Bool := do
  let t0 ← Hal.timeMs
  let ok ← uartRxExactLoop scratchBase dstPa totalLen t0 timeoutMs
  if ok && totalLen > 0 then
    Hal.dcacheCivac dstPa totalLen
  return ok

def uartPutc (scratchBase : UInt64) (b : UInt8) : BaseIO Unit := do
  if !(← suppressUartTxRef.get) then
    uartPutByteRaw scratchBase b

def ramoopsBasePa : UInt64 := 0x58000010
def ramoopsCap    : Nat    := 8192

def emitByte (scratchBase : UInt64) (b : UInt8) (toBootLog : Bool := true) : BaseIO Unit := do
  if b == 10 then
    uartPutc scratchBase 13
  uartPutc scratchBase b
  if toBootLog then
    let len ← Hal.rd64 (scratchBase + hdrBootLenOff)
    if len.toNat + 1 < bootLogCap then
      Hal.wr8 (scratchBase + bootLogOff + len) b
      Hal.wr64 (scratchBase + hdrBootLenOff) (len + 1)
    -- On BPI-R4 (16550A UART), mirror boot log to 0x58000010 and flush cache line on newline
    let kind ← Hal.rd64 (scratchBase + hdrUartKindOff)
    if kind == 1 && len.toNat + 16 < ramoopsCap then
      if len == 0 then
        Hal.wr64 ramoopsBasePa 0x0A474F4C4F4C4953 -- "SILOLOG\n"
      Hal.wr8 (ramoopsBasePa + 8 + len) b
      Hal.wr8 (ramoopsBasePa + 9 + len) 0
      if b == 10 then
        Hal.dcacheCivac 0x58000000 (len + 64)

def puts (scratchBase : UInt64) (s : String) : BaseIO Unit := do
  let utf := s.toUTF8
  for i in [:utf.size] do
    emitByte scratchBase (utf.get! i) true

def println (scratchBase : UInt64) (s : String) : BaseIO Unit := do
  puts scratchBase s
  emitByte scratchBase 10 true

def putDec (scratchBase : UInt64) (n : UInt64) : BaseIO Unit :=
  puts scratchBase (Nat.repr n.toNat)

def hex64Str (v : UInt64) : String := Id.run do
  let digits := "0123456789abcdef".toUTF8
  let mut chars : List Char := []
  for i in [:16] do
    let nib := ((v >>> ((15 - i).toUInt64 * 4)) &&& 0xF).toNat
    chars := Char.ofNat (digits.get! nib).toNat :: chars
  return "0x" ++ String.ofList chars.reverse

def putHex64 (scratchBase : UInt64) (v : UInt64) : BaseIO Unit :=
  puts scratchBase (hex64Str v)

def bootLogLen (scratchBase : UInt64) : BaseIO UInt32 := do
  return (← Hal.rd64 (scratchBase + hdrBootLenOff)).toUInt32

def readBootLog (scratchBase : UInt64) : BaseIO ByteArray := do
  let len ← bootLogLen scratchBase
  if len == 0 then return ByteArray.emptyWithCapacity 0
  let clamped := if len.toNat <= bootLogCap then len else bootLogCap.toUInt32
  Hal.readBytes (scratchBase + bootLogOff) clamped

def clearEl1Capture (scratchBase : UInt64) : BaseIO Unit := do
  Hal.wr64 (scratchBase + hdrEl1CapLenOff) 0
  Hal.wr8 (scratchBase + el1CapOff) 0

def pushEl1Capture (scratchBase : UInt64) (b : UInt8) : BaseIO Unit := do
  let len ← Hal.rd64 (scratchBase + hdrEl1CapLenOff)
  if len.toNat + 1 < el1CapMax then
    Hal.wr8 (scratchBase + el1CapOff + len) b
    Hal.wr64 (scratchBase + hdrEl1CapLenOff) (len + 1)

def readEl1Capture (scratchBase : UInt64) : BaseIO ByteArray := do
  let len ← Hal.rd64 (scratchBase + hdrEl1CapLenOff)
  if len == 0 then return ByteArray.emptyWithCapacity 0
  Hal.readBytes (scratchBase + el1CapOff) len.toUInt32

end Console

end SiloEl2
