import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled
import SiloEl2.Power
import SiloEl2.Usb

/-! Pure Lean 4 EL2 Panic Diagnostics, ESR_EL2 Decoder, OLED Crash Screen & Fastboot Recovery.

- Reads the register + stack + x29 backtrace snapshot captured by `el2_unexpected_vec` in `pixel_boot.S`.
- Decodes `ESR_EL2` (`EC`, `IL`, `ISS`, `DFSC`/`IFSC`, `WnR`, `EA`, `S1PTW`, `FnV`), computes ELF-relative
  `+0x...` offsets (`pc - load_pa`), formats full structured dump to UART/USB `'P'`, renders a crisp
  high-contrast OLED panic screen (`Oled.flushRows`), and runs a USB (`P`, `GR`, `F`) + `VOL-DOWN` + 20s
  idle auto-fastboot recovery loop on hardware.
-/

namespace SiloEl2

namespace CrashDump

structure BootContext where
  isQemuVirt  : Bool   := false
  isStallion  : Bool   := false
  boardTag    : String := "PIXEL"
  scratchBase : UInt64 := 0
  loadPa      : UInt64 := 0
  bootMs      : UInt64 := 0
  deriving Inhabited

initialize bootCtxRef : IO.Ref BootContext ← IO.mkRef {}

def setBootContext (isQemuVirt isStallion : Bool) (boardTag : String)
    (scratchBase loadPa bootMs : UInt64) : BaseIO Unit :=
  bootCtxRef.set {
    isQemuVirt := isQemuVirt
    isStallion := isStallion
    boardTag := boardTag
    scratchBase := scratchBase
    loadPa := loadPa
    bootMs := bootMs
  }

structure CrashFrame where
  x          : Array UInt64
  sp         : UInt64
  esr        : UInt64
  elr        : UInt64
  far        : UInt64
  spsr       : UInt64
  hpfar      : UInt64
  sctlr      : UInt64
  tcr        : UInt64
  hcr        : UInt64
  vttbr      : UInt64
  mpidr      : UInt64
  cntpct     : UInt64
  vecKind    : UInt64
  loadPa     : UInt64
  stackWords : Array UInt64
  btAddrs    : Array UInt64
  deriving Inhabited

def readCrashFrame (framePa : UInt64) : BaseIO CrashFrame := do
  let mut regs := Array.emptyWithCapacity 31
  for i in [:31] do
    regs := regs.push (← Hal.rd64 (framePa + i.toUInt64 * 8))
  let sp      ← Hal.rd64 (framePa + 0x0F8)
  let esr     ← Hal.rd64 (framePa + 0x100)
  let elr     ← Hal.rd64 (framePa + 0x108)
  let far     ← Hal.rd64 (framePa + 0x110)
  let spsr    ← Hal.rd64 (framePa + 0x118)
  let hpfar   ← Hal.rd64 (framePa + 0x120)
  let sctlr   ← Hal.rd64 (framePa + 0x128)
  let tcr     ← Hal.rd64 (framePa + 0x130)
  let hcr     ← Hal.rd64 (framePa + 0x138)
  let vttbr   ← Hal.rd64 (framePa + 0x140)
  let mpidr   ← Hal.rd64 (framePa + 0x148)
  let cntpct  ← Hal.rd64 (framePa + 0x150)
  let vecKind ← Hal.rd64 (framePa + 0x158)
  let loadPa  ← Hal.rd64 (framePa + 0x160)
  let stCntRaw ← Hal.rd64 (framePa + 0x168)
  let btCntRaw ← Hal.rd64 (framePa + 0x170)
  let stCnt := if stCntRaw <= 16 then stCntRaw.toNat else 16
  let btCnt := if btCntRaw <= 16 then btCntRaw.toNat else 16
  let mut stackWords := Array.emptyWithCapacity stCnt
  for i in [:stCnt] do
    stackWords := stackWords.push (← Hal.rd64 (framePa + 0x178 + i.toUInt64 * 8))
  let mut btAddrs := Array.emptyWithCapacity btCnt
  for i in [:btCnt] do
    btAddrs := btAddrs.push (← Hal.rd64 (framePa + 0x1F8 + i.toUInt64 * 8))
  return {
    x := regs, sp := sp, esr := esr, elr := elr, far := far, spsr := spsr,
    hpfar := hpfar, sctlr := sctlr, tcr := tcr, hcr := hcr, vttbr := vttbr,
    mpidr := mpidr, cntpct := cntpct, vecKind := vecKind, loadPa := loadPa,
    stackWords := stackWords, btAddrs := btAddrs
  }

/-! ## 1. Pure Formatting, ELF Offset Math & `ESR_EL2` Decoder -/

private def hexDigitChar (n : UInt64) : Char :=
  let d := (n &&& 0xF).toNat
  if d < 10 then Char.ofNat (0x30 + d) else Char.ofNat (0x61 + (d - 10))

def hexByteStr (v : UInt64) : String :=
  String.ofList [hexDigitChar (v >>> 4), hexDigitChar v]

def hexMinStr (v : UInt64) : String := Id.run do
  if v == 0 then return "0"
  let mut chars : List Char := []
  let mut cur := v
  for _ in [:16] do
    if cur == 0 then break
    chars := hexDigitChar cur :: chars
    cur := cur >>> 4
  return String.ofList chars

def hex64Raw (v : UInt64) : String := Id.run do
  let mut chars : List Char := []
  for i in [:16] do
    chars := hexDigitChar (v >>> ((15 - i).toUInt64 * 4)) :: chars
  return String.ofList chars.reverse

private def pad2 (n : Nat) : String :=
  if n < 10 then "0" ++ Nat.repr n else Nat.repr n

private def fitStr (s : String) (maxChars : Nat) : String :=
  let utf := s.toUTF8
  if utf.size <= maxChars then s
  else Id.run do
    let mut chars : List Char := []
    for i in [:maxChars] do
      let b := if h : i < utf.size then utf[i] else 32
      chars := Char.ofNat b.toNat :: chars
    return String.ofList chars.reverse

def vecKindName (vecKind : UInt64) : String :=
  if vecKind == 0 then "UNEXPECTED"
  else if vecKind == 1 then "EL2_SYNC"
  else if vecKind == 2 then "EL2_SERROR"
  else if vecKind == 5 then "EL2_IRQ"
  else if vecKind == 6 then "EL2_FIQ"
  else if vecKind == 7 then "CORE0_WATCHDOG"
  else "VEC_" ++ Nat.repr vecKind.toNat

def ecName (ec : UInt64) : String :=
  if ec == 0x00 then "Unknown/UDF"
  else if ec == 0x01 then "WFx trap"
  else if ec == 0x07 then "SVE/SIMD/FP trap"
  else if ec == 0x0E then "Illegal Exec State"
  else if ec == 0x11 then "SVC (AArch32)"
  else if ec == 0x12 then "HVC (AArch32)"
  else if ec == 0x13 then "SMC (AArch32)"
  else if ec == 0x15 then "SVC (AArch64)"
  else if ec == 0x16 then "HVC (AArch64)"
  else if ec == 0x17 then "SMC (AArch64)"
  else if ec == 0x18 then "MSR/MRS trap"
  else if ec == 0x19 then "SVE trap"
  else if ec == 0x1C then "PAC fail"
  else if ec == 0x20 then "IABT lower EL"
  else if ec == 0x21 then "IABT same EL (EL2)"
  else if ec == 0x22 then "PC alignment fault"
  else if ec == 0x24 then "DABT lower EL"
  else if ec == 0x25 then "DABT same EL (EL2)"
  else if ec == 0x26 then "SP alignment fault"
  else if ec == 0x28 then "FP exception (A32)"
  else if ec == 0x2C then "FP exception (A64)"
  else if ec == 0x2F then "SError interrupt"
  else if ec == 0x30 then "Breakpoint lower EL"
  else if ec == 0x31 then "Breakpoint same EL"
  else if ec == 0x32 then "SW Step lower EL"
  else if ec == 0x33 then "SW Step same EL"
  else if ec == 0x34 then "Watchpoint lower EL"
  else if ec == 0x35 then "Watchpoint same EL"
  else if ec == 0x3C then "BRK instruction"
  else "EC_0x" ++ hexByteStr ec

def fscName (fsc : UInt64) : String :=
  if fsc <= 0x03 then "AddrSize L" ++ Nat.repr fsc.toNat
  else if fsc >= 0x04 && fsc <= 0x07 then "Translation L" ++ Nat.repr (fsc - 0x04).toNat
  else if fsc >= 0x08 && fsc <= 0x0B then "AccessFlag L" ++ Nat.repr (fsc - 0x08).toNat
  else if fsc >= 0x0C && fsc <= 0x0F then "Permission L" ++ Nat.repr (fsc - 0x0C).toNat
  else if fsc == 0x10 then "Sync ExtAbort"
  else if fsc == 0x11 then "Sync TagCheck"
  else if fsc >= 0x14 && fsc <= 0x17 then "Sync ExtAbort TTW L" ++ Nat.repr (fsc - 0x14).toNat
  else if fsc == 0x18 then "Sync Parity/ECC"
  else if fsc == 0x21 then "Alignment fault"
  else if fsc == 0x30 then "TLB conflict"
  else if fsc == 0x31 then "Unsupported atomic"
  else "FSC_0x" ++ hexByteStr fsc

def decodeEsr (esr : UInt64) : String :=
  let ec  := (esr >>> 26) &&& 0x3F
  let il  := (esr >>> 25) &&& 0x1
  let iss := esr &&& 0x01FFFFFF
  let base := "EC=0x" ++ hexByteStr ec ++ " (" ++ ecName ec ++ ") IL=" ++
    (if il == 1 then "32" else "16") ++ " ISS=0x" ++ hexMinStr iss
  if ec == 0x24 || ec == 0x25 then
    let dfsc  := iss &&& 0x3F
    let wnr   := (iss >>> 6) &&& 1
    let s1ptw := (iss >>> 7) &&& 1
    let ea    := (iss >>> 9) &&& 1
    let fnv   := (iss >>> 10) &&& 1
    base ++ " DFSC=0x" ++ hexByteStr dfsc ++ " (" ++ fscName dfsc ++ ")" ++
      " WnR=" ++ (if wnr == 1 then "W" else "R") ++
      " S1PTW=" ++ Nat.repr s1ptw.toNat ++
      " EA=" ++ Nat.repr ea.toNat ++
      " FnV=" ++ Nat.repr fnv.toNat
  else if ec == 0x20 || ec == 0x21 then
    let ifsc  := iss &&& 0x3F
    let s1ptw := (iss >>> 7) &&& 1
    let ea    := (iss >>> 9) &&& 1
    let fnv   := (iss >>> 10) &&& 1
    base ++ " IFSC=0x" ++ hexByteStr ifsc ++ " (" ++ fscName ifsc ++ ")" ++
      " S1PTW=" ++ Nat.repr s1ptw.toNat ++
      " EA=" ++ Nat.repr ea.toNat ++
      " FnV=" ++ Nat.repr fnv.toNat
  else if ec == 0x2F then
    let ids  := (iss >>> 24) &&& 1
    let aet  := (iss >>> 10) &&& 0x7
    let ea   := (iss >>> 9) &&& 1
    let dfsc := iss &&& 0x3F
    base ++ " IDS=" ++ Nat.repr ids.toNat ++
      " AET=" ++ Nat.repr aet.toNat ++
      " EA=" ++ Nat.repr ea.toNat ++
      " DFSC=0x" ++ hexByteStr dfsc
  else
    base

def decodeEsrShort (esr : UInt64) : String :=
  let ec  := (esr >>> 26) &&& 0x3F
  let iss := esr &&& 0x01FFFFFF
  let head := "EC=0x" ++ hexByteStr ec ++ " " ++ ecName ec
  if ec == 0x24 || ec == 0x25 then
    let dfsc := iss &&& 0x3F
    let wnr  := if ((iss >>> 6) &&& 1) == 1 then "W" else "R"
    head ++ " | " ++ fscName dfsc ++ " " ++ wnr
  else if ec == 0x20 || ec == 0x21 then
    let ifsc := iss &&& 0x3F
    head ++ " | " ++ fscName ifsc
  else if ec == 0x2F then
    let dfsc := iss &&& 0x3F
    head ++ " | DFSC=0x" ++ hexByteStr dfsc
  else
    head ++ " | ISS=0x" ++ hexMinStr iss

def elfOffsetStr (pc loadPa : UInt64) : String :=
  if loadPa != 0 && pc >= loadPa && pc - loadPa < 0x02000000 then
    "+0x" ++ hexMinStr (pc - loadPa)
  else
    ""

def fmtAddrOff (pc loadPa : UInt64) : String :=
  let off := elfOffsetStr pc loadPa
  if off == "" then Console.hex64Str pc
  else Console.hex64Str pc ++ " (" ++ off ++ ")"

private def readLogTailLines (scratchBase : UInt64) (maxLines : Nat) : BaseIO (Array String) := do
  if scratchBase == 0 then return #[]
  let raw ← Console.readBootLog scratchBase
  if raw.size == 0 then return #[]
  let start := if raw.size > 1536 then raw.size - 1536 else 0
  let mut lines : Array String := #[]
  let mut cur : List Char := []
  for i in [start:raw.size] do
    let b := if h : i < raw.size then raw[i] else 0
    if b == 10 then
      let line := String.ofList cur.reverse
      if line != "" then lines := lines.push line
      cur := []
    else if b >= 0x20 && b <= 0x7E then
      cur := Char.ofNat b.toNat :: cur
  if !cur.isEmpty then
    let line := String.ofList cur.reverse
    if line != "" then lines := lines.push line
  if lines.size <= maxLines then return lines
  let drop := lines.size - maxLines
  let mut tail := Array.emptyWithCapacity maxLines
  for i in [drop:lines.size] do
    tail := tail.push (lines.getD i "")
  return tail

def formatCrashReport (f : CrashFrame) (boardTag : String) (uptimeMs : UInt64)
    (heapLive heapPeak : UInt64) (tailLines : Array String)
    (wdtPhase : UInt64 := 0) (smpSnap : UInt64 := 0) : String := Id.run do
  let lr := f.x.getD 30 0
  let coreId := f.mpidr &&& 0xFFFF
  let smpEn := smpSnap &&& 1
  let smpOn := (smpSnap >>> 8) &&& 0xF
  let smpOwner := (smpSnap >>> 16) &&& 0xFF
  let mut out := "=== SILO EL2 PANIC DUMP ===\n"
  out := out ++ "BOARD  : " ++ boardTag ++
    " | VEC=" ++ vecKindName f.vecKind ++
    " | CORE=" ++ Nat.repr coreId.toNat ++
    " | UPTIME_MS=" ++ Nat.repr uptimeMs.toNat ++
    " | LOAD_PA=" ++ Console.hex64Str f.loadPa ++
    " | HEAP=" ++ Nat.repr heapLive.toNat ++ "/" ++ Nat.repr heapPeak.toNat ++ "\n"
  if f.vecKind == 7 || wdtPhase != 0 || smpSnap != 0 then
    out := out ++ "WDT    : WDT_PHASE=" ++ Nat.repr wdtPhase.toNat ++
      " SMP_SNAP=" ++ Console.hex64Str smpSnap ++
      " (smp=" ++ Nat.repr smpEn.toNat ++
      ",on=0x" ++ hexMinStr smpOn ++
      ",owner=" ++ Nat.repr smpOwner.toNat ++ ")\n"
  out := out ++ "FAULT  : " ++ (if f.vecKind == 7 then "CORE0 WATCHDOG HANG (30s) phase=" ++ Nat.repr wdtPhase.toNat else decodeEsr f.esr) ++ "\n"
  out := out ++ "ELR    : " ++ fmtAddrOff f.elr f.loadPa ++ "\n"
  out := out ++ "LR     : " ++ fmtAddrOff lr f.loadPa ++ "\n"
  out := out ++ "SP     : " ++ Console.hex64Str f.sp ++
    "  FAR=" ++ Console.hex64Str f.far ++
    "  HPFAR=" ++ Console.hex64Str f.hpfar ++ "\n"
  out := out ++ "SPSR   : " ++ Console.hex64Str f.spsr ++
    "  ESR=" ++ Console.hex64Str f.esr ++ "\n"
  out := out ++ "SYSREG : SCTLR=" ++ Console.hex64Str f.sctlr ++
    " TCR=" ++ Console.hex64Str f.tcr ++
    " HCR=" ++ Console.hex64Str f.hcr ++
    " VTTBR=" ++ Console.hex64Str f.vttbr ++ "\n"
  out := out ++ "REGS   :\n"
  for row in [:16] do
    let i0 := row * 2
    let i1 := i0 + 1
    let s0 := "  x" ++ pad2 i0 ++ "=" ++ Console.hex64Str (f.x.getD i0 0)
    let s1 :=
      if i1 < 31 then "  x" ++ pad2 i1 ++ "=" ++ Console.hex64Str (f.x.getD i1 0)
      else "  sp =" ++ Console.hex64Str f.sp
    out := out ++ s0 ++ s1 ++ "\n"
  out := out ++ "BACKTRACE (" ++ Nat.repr f.btAddrs.size ++ " frames):\n"
  for i in [:f.btAddrs.size] do
    let addr := f.btAddrs.getD i 0
    out := out ++ "  #" ++ pad2 i ++ " " ++ fmtAddrOff addr f.loadPa ++ "\n"
  out := out ++ "STACK [SP+0x00..] (" ++ Nat.repr f.stackWords.size ++ " qwords):\n"
  let stRows := (f.stackWords.size + 1) / 2
  for r in [:stRows] do
    let i0 := r * 2
    let i1 := i0 + 1
    let mut line := "  +0x" ++ hexByteStr (i0 * 8).toUInt64 ++ ": " ++ Console.hex64Str (f.stackWords.getD i0 0)
    if i1 < f.stackWords.size then
      line := line ++ "  +0x" ++ hexByteStr (i1 * 8).toUInt64 ++ ": " ++ Console.hex64Str (f.stackWords.getD i1 0)
    out := out ++ line ++ "\n"
  if tailLines.size > 0 then
    out := out ++ "CONSOLE TAIL (" ++ Nat.repr tailLines.size ++ " lines):\n"
    for i in [:tailLines.size] do
      out := out ++ "  | " ++ tailLines.getD i "" ++ "\n"
  out := out ++ "=== END SILO EL2 PANIC DUMP ===\n"
  return out

/-! ## 2. High-Contrast OLED Panic Screen -/

private def colPanicHdrBg  : UInt32 := 0xFF3B0A0A
private def colPanicWarnBg : UInt32 := 0xFF1F1606

def updateOledCountdown (fb : @& Hal.FbSurface) (countdownSec : UInt64) : BaseIO Unit := do
  if fb.fbBase == 0 || fb.width < 640 || fb.height < 240 then return ()
  let y : UInt32 := 192
  let h : UInt32 := 28
  Oled.fillRect fb 24 y (fb.width - 48) h colPanicWarnBg
  let msg :=
    if countdownSec == 0 then "REBOOTING TO FASTBOOT NOW..."
    else "AUTO-FASTBOOT IN " ++ Nat.repr countdownSec.toNat ++ "s (IDLE)"
  Oled.drawString fb 36 (y + 4) 2 msg Oled.colWhite colPanicWarnBg
  Oled.flushRows fb.fbBase fb.stride y h

def renderOledPanic (fb : @& Hal.FbSurface) (f : CrashFrame) (boardTag : String)
    (uptimeMs : UInt64) (tailLines : Array String) (countdownSec : UInt64)
    (wdtPhase : UInt64 := 0) (smpSnap : UInt64 := 0) : BaseIO Unit := do
  if fb.fbBase == 0 || fb.width < 640 || fb.height < 1200 then return ()
  let w := fb.width
  let h := fb.height
  let cardX : UInt32 := 24
  let cardW : UInt32 := w - 48
  let maxChars : Nat := ((cardW - 24) / 16).toNat
  let col2X : UInt32 := if w >= 1100 then 620 else 536

  Oled.fillRect fb 0 0 w h Oled.colBlack

  -- 1. Top Red Alert Header
  Oled.fillRect fb 0 0 w 148 colPanicHdrBg
  Oled.fillRect fb 0 144 w 4 Oled.colRed
  let title := "SILO EL2 PANIC | " ++ vecKindName f.vecKind ++ " | " ++ boardTag
  Oled.drawString fb 28 20 3 (fitStr title ((w.toNat - 56) / 24)) Oled.colWhite colPanicHdrBg
  let subStr :=
    if f.vecKind == 7 then
      "CORE0 WATCHDOG HANG (30s) phase=" ++ Nat.repr wdtPhase.toNat ++
      " owner=" ++ Nat.repr ((smpSnap >>> 16) &&& 0xFF).toNat
    else decodeEsrShort f.esr
  Oled.drawString fb 28 66 2 (fitStr subStr maxChars) Oled.colAmber colPanicHdrBg
  let metaStr := "UPTIME=" ++ Nat.repr uptimeMs.toNat ++ "ms CORE=" ++
    Nat.repr (f.mpidr &&& 0xFF).toNat ++ " LOAD=" ++ Console.hex64Str f.loadPa
  Oled.drawString fb 28 102 2 (fitStr metaStr maxChars) Oled.colCyan colPanicHdrBg

  -- 2. Recovery Banner
  Oled.fillRect fb cardX 154 cardW 76 colPanicWarnBg
  Oled.fillRect fb cardX 228 cardW 2 Oled.colAmber
  Oled.drawString fb 36 164 2 (fitStr "VOL-DOWN -> FASTBOOT | USB P/GR/F ACTIVE" maxChars) Oled.colAmber colPanicWarnBg
  Oled.drawString fb 36 196 2
    ("AUTO-FASTBOOT IN " ++ Nat.repr countdownSec.toNat ++ "s (IDLE)") Oled.colWhite colPanicWarnBg

  -- 3. Fault Addresses & Sysregs Card
  Oled.fillRect fb cardX 240 cardW 246 Oled.colCardBg
  Oled.fillRect fb cardX 240 cardW 2 Oled.colRed
  Oled.drawString fb 36 252 2 (fitStr ("ELR  : " ++ fmtAddrOff f.elr f.loadPa) maxChars) Oled.colRed Oled.colCardBg
  Oled.drawString fb 36 282 2 (fitStr ("LR   : " ++ fmtAddrOff (f.x.getD 30 0) f.loadPa) maxChars) Oled.colWhite Oled.colCardBg
  Oled.drawString fb 36 312 2 (fitStr ("FAR  : " ++ Console.hex64Str f.far ++ " HPF:" ++ hex64Raw f.hpfar) maxChars) Oled.colAmber Oled.colCardBg
  Oled.drawString fb 36 342 2 (fitStr ("SP   : " ++ Console.hex64Str f.sp ++ " SPSR:" ++ hex64Raw f.spsr) maxChars) Oled.colWhite Oled.colCardBg
  Oled.drawString fb 36 372 2 (fitStr ("ESR  : " ++ Console.hex64Str f.esr ++ " SCTL:" ++ hex64Raw f.sctlr) maxChars) Oled.colMuted Oled.colCardBg
  Oled.drawString fb 36 402 2 (fitStr ("TCR  : " ++ Console.hex64Str f.tcr ++ " HCR :" ++ hex64Raw f.hcr) maxChars) Oled.colMuted Oled.colCardBg
  Oled.drawString fb 36 432 2 (fitStr ("VTTBR: " ++ Console.hex64Str f.vttbr) maxChars) Oled.colMuted Oled.colCardBg

  -- 4. GPR Dump (x0..x30 + sp)
  Oled.fillRect fb cardX 496 cardW 452 Oled.colCardBg
  Oled.drawString fb 36 506 2 "REGISTERS x0..x30:" Oled.colCyan Oled.colCardBg
  for r in [:16] do
    let ry := 536 + r.toUInt32 * 25
    let i0 := r * 2
    let i1 := i0 + 1
    Oled.drawString fb 36 ry 2 ("x" ++ pad2 i0 ++ ":" ++ hex64Raw (f.x.getD i0 0)) Oled.colWhite Oled.colCardBg
    let rightTxt :=
      if i1 < 31 then "x" ++ pad2 i1 ++ ":" ++ hex64Raw (f.x.getD i1 0)
      else "sp :" ++ hex64Raw f.sp
    Oled.drawString fb col2X ry 2 rightTxt Oled.colWhite Oled.colCardBg

  -- 5. Backtrace (x29 FP chain with +0x... offsets)
  Oled.fillRect fb cardX 958 cardW 430 Oled.colCardBg
  Oled.drawString fb 36 968 2
    ("BACKTRACE (x29 FP chain, " ++ Nat.repr f.btAddrs.size ++ " frames):") Oled.colCyan Oled.colCardBg
  let btShow := if f.btAddrs.size <= 16 then f.btAddrs.size else 16
  for i in [:btShow] do
    let btY := 998 + i.toUInt32 * 24
    let addr := f.btAddrs.getD i 0
    Oled.drawString fb 36 btY 2 (fitStr ("#" ++ pad2 i ++ " " ++ fmtAddrOff addr f.loadPa) maxChars) Oled.colGreen Oled.colCardBg

  -- 6. Stack Qwords [SP+0x00..0x78]
  Oled.fillRect fb cardX 1398 cardW 246 Oled.colCardBg
  Oled.drawString fb 36 1408 2
    ("STACK [SP+0x00..0x78] (" ++ Nat.repr f.stackWords.size ++ " qwords):") Oled.colCyan Oled.colCardBg
  let stRows := (f.stackWords.size + 1) / 2
  let stShow := if stRows <= 8 then stRows else 8
  for r in [:stShow] do
    let sy := 1438 + r.toUInt32 * 25
    let i0 := r * 2
    let i1 := i0 + 1
    Oled.drawString fb 36 sy 2
      ("+0x" ++ hexByteStr (i0 * 8).toUInt64 ++ ":" ++ hex64Raw (f.stackWords.getD i0 0)) Oled.colMuted Oled.colCardBg
    if i1 < f.stackWords.size then
      Oled.drawString fb col2X sy 2
        ("+0x" ++ hexByteStr (i1 * 8).toUInt64 ++ ":" ++ hex64Raw (f.stackWords.getD i1 0)) Oled.colMuted Oled.colCardBg

  -- 7. Console Log Tail
  if h >= 1760 then
    let tailCardH := h - 1678
    Oled.fillRect fb cardX 1654 cardW tailCardH Oled.colCardBg
    Oled.drawString fb 36 1664 2 "CONSOLE LOG TAIL:" Oled.colAmber Oled.colCardBg
    let maxShow := ((tailCardH - 56) / 24).toNat
    let showCnt := if tailLines.size <= maxShow then tailLines.size else maxShow
    let skip := tailLines.size - showCnt
    for i in [:showCnt] do
      let ly := 1696 + i.toUInt32 * 24
      Oled.drawString fb 36 ly 2 (fitStr (tailLines.getD (skip + i) "") maxChars) Oled.colMuted Oled.colCardBg

  Oled.flushRows fb.fbBase fb.stride 0 h

/-! ## 3. Hardware Panic USB + `VOL-DOWN` + 20s Auto-Fastboot Loop -/

private def fallbackSurface (isQemu isStallion : Bool) : BaseIO (@* Hal.FbSurface) := do
  match ← Oled.activeSurfaceRef.get with
  | some s =>
    match Hal.mintFbSurface? s.fbBase s.width s.height s.stride s.maxBytes with
    | some fb => return fb
    | none => return Hal.mintDefaultFbSurface isQemu isStallion
  | none =>
    Oled.probeSplash isQemu isStallion

private def hasSubstr (haystack needle : String) : Bool := Id.run do
  let h := haystack.toUTF8
  let n := needle.toUTF8
  if n.size == 0 then return true
  if h.size < n.size then return false
  let lim := h.size - n.size + 1
  for i in [:lim] do
    let mut matched := true
    for j in [:n.size] do
      if h.get! (i + j) != n.get! j then
        matched := false
        break
    if matched then return true
  return false

private partial def panicUsbLoop
    (arena : @& Hal.UsbDmaArena) (fb : @& Hal.FbSurface)
    (isStallion : Bool) (boardTag : String) (scratchBase : UInt64)
    (report : String) (lastActivityMs lastSecLeft : UInt64) : BaseIO Unit := do
  let nowMs ← Hal.timeMs
  let elapsed := if nowMs >= lastActivityMs then nowMs - lastActivityMs else 0
  if elapsed >= 20000 then
    Console.println scratchBase "PANIC: 20s idle countdown expired -> AUTO-FASTBOOT"
    updateOledCountdown fb 0
    let _ ← Usb.rebootToFastboot false
    return ()

  let secLeft := (20000 - elapsed + 999) / 1000
  let nextSec ←
    if secLeft != lastSecLeft then do
      updateOledCountdown fb secLeft
      pure secLeft
    else
      pure lastSecLeft

  if ((← Power.readButtons false) &&& Power.btnVolDown) != 0 then
    Console.println scratchBase "PANIC: KEY_VOLUMEDOWN pressed -> FASTBOOT"
    updateOledCountdown fb 0
    let _ ← Usb.rebootToFastboot false
    return ()

  -- Check USB EP0/Bulk events cleanly via Usb.pollPanicCmd
  let mut activity := false
  let _ ← Usb.pollEventsAndVbus arena false
  match ← Usb.usbRxByte arena false with
  | none => pure ()
  | some c =>
    if c == 0x50 then -- 'P': stream PONG + full crash dump + boot log + <EOF>
      activity := true
      let board := if isStallion then "stallion" else "komodo"
      let hdr := ("PONG board=" ++ board ++ " mode=PANIC\n").toUTF8
      let logBytes ← Console.readBootLog scratchBase
      Usb.usbTxChunked arena false hdr
      Usb.usbTxChunked arena false report.toUTF8
      Usb.usbTxChunked arena false "\n--- BOOT LOG ---\n".toUTF8
      Usb.usbTxChunked arena false logBytes
      Usb.usbTxChunked arena false "\n<EOF>\n".toUTF8
    else if c == 0x47 then -- 'G'
      let t0 ← Hal.timeMs
      match ← Usb.usbRxByteTimeoutPublic arena false t0 500 with
      | some 0x52 => -- 'GR' + optional scale
        activity := true
        let t1 ← Hal.timeMs
        let rawScale := match ← Usb.usbRxByteTimeoutPublic arena false t1 20 with
          | some s => s
          | none => 2
        let scale := Usb.normalizeScreenshotScale rawScale
        Usb.usbStreamScreenshot arena false fb.fbBase fb.width fb.height fb.stride scale
      | _ => pure ()
    else if c == 0x46 then -- 'F': immediate fastboot
      Usb.usbTxChunked arena false "FASTBOOT_REBOOT\n".toUTF8
      updateOledCountdown fb 0
      let _ ← Usb.rebootToFastboot false
      return ()
    else if c == 0x3F then -- '?'
      activity := true
      let msg := "PANIC_MODE cmds=[P,GR,F,?] board=" ++ boardTag ++
        " auto_fastboot_s=" ++ Nat.repr nextSec.toNat ++ "\n"
      Usb.usbTxChunked arena false msg.toUTF8

  let nextActivity ← if activity then Hal.timeMs else pure lastActivityMs
  Hal.delayMs 2
  panicUsbLoop arena fb isStallion boardTag scratchBase report nextActivity nextSec

@[export silo_el2_panic_handler]
def panicHandler (framePa : UInt64) : BaseIO Unit := do
  let f ← readCrashFrame framePa
  let ctx ← bootCtxRef.get
  let isQemu := if ctx.scratchBase != 0 then ctx.isQemuVirt else f.loadPa < 0x80000000
  let scratchBase ←
    if ctx.scratchBase != 0 then pure ctx.scratchBase
    else if isQemu then pure 0x46400000
    else Hal.scratchPa
  let frq ← Hal.cntfrq
  let nowMs := if frq > 0 then (f.cntpct * 1000) / frq else 0
  let uptimeMs := if nowMs >= ctx.bootMs then nowMs - ctx.bootMs else nowMs
  let heapLive ← Hal.heapLive
  let heapPeak ← Hal.heapPeak
  let tailLines ← readLogTailLines scratchBase 12

  let fb ← fallbackSurface isQemu ctx.isStallion

  let isStallion :=
    if ctx.scratchBase != 0 then ctx.isStallion
    else !isQemu && fb.width == 1080 && fb.height == 2424
  let boardTag :=
    if ctx.scratchBase != 0 then ctx.boardTag
    else if isQemu then "QEMU-VIRT"
    else if isStallion then "STALLION"
    else "KOMODO"

  let wdtPh ← Hal.wdtPhase
  let smpSnap ← Hal.panicSmpState
  let report := formatCrashReport f boardTag uptimeMs heapLive heapPeak tailLines wdtPh smpSnap

  -- Ensure UART TX is unsuppressed before dumping crash report (QEMU sim suppresses UART TX during idle loop)
  Console.setSuppressUartTx false
  -- Print structured crash dump to UART (keep bootLog intact; 'P' streams report directly)
  let utf := report.toUTF8
  for i in [:utf.size] do
    Console.emitByte scratchBase (utf.get! i) false

  if isQemu then
    Hal.psciOff
    return ()

  -- Wake sleeping MIPI-DSI OLED panel before rendering CrashDump so panic is never hidden on black screen
  Oled.wakeScreen fb

  -- Render crisp high-contrast OLED Panic Screen
  renderOledPanic fb f boardTag uptimeMs tailLines 20 wdtPh smpSnap

  -- Ensure USB DWC3 is up (without resetting an already-active host connection!)
  let usbArena ← Hal.mintHwUsbDmaArena
  if !(← Usb.isUsbInitialized) then
    let _ ← Usb.usbInit usbArena false isStallion

  let startMs ← Hal.timeMs
  panicUsbLoop usbArena fb isStallion boardTag scratchBase report startMs 20

def triggerFatalPanic : BaseIO Unit :=
  Hal.triggerFatalUdf

/-! ## 4. Non-Fatal QEMU Self-Test (`QEMU CrashDump : PASS`) -/

def selfTestCrashDump (scratchBase loadPa : UInt64) : BaseIO Bool := do
  -- 1. Pure ESR_EL2 decoding checks
  let esrDabt : UInt64 := (0x25 : UInt64) <<< 26 ||| (1 : UInt64) <<< 25 ||| (1 : UInt64) <<< 6 ||| 0x06
  let dStr := decodeEsr esrDabt
  let esrUdf : UInt64 := 0x02000000
  let uStr := decodeEsr esrUdf
  let esrSerr : UInt64 := (0x2F : UInt64) <<< 26 ||| (1 : UInt64) <<< 24 ||| 0x11
  let sStr := decodeEsr esrSerr
  let esrOk :=
    hasSubstr dStr "DABT same EL (EL2)" &&
    hasSubstr dStr "Translation L2" &&
    hasSubstr dStr "WnR=W" &&
    hasSubstr dStr "IL=32" &&
    hasSubstr uStr "Unknown/UDF" &&
    hasSubstr sStr "SError interrupt" &&
    hasSubstr sStr "IDS=1"

  -- 2. ELF +0x... offset math checks
  let offOk :=
    elfOffsetStr (loadPa + 0x1234) loadPa == "+0x1234" &&
    elfOffsetStr (loadPa + 0x0) loadPa == "+0x0" &&
    elfOffsetStr 0x1000 loadPa == "" &&
    fmtAddrOff (loadPa + 0xABCD) loadPa == Console.hex64Str (loadPa + 0xABCD) ++ " (+0xabcd)"

  -- 3. Synthetic CrashFrame formatting + OLED Panic Screen render check (non-fatal!)
  let mut regs := Array.emptyWithCapacity 31
  for i in [:31] do
    regs := regs.push (if i == 30 then loadPa + 0x5678 else 0x1111000000000000 + i.toUInt64)
  let synFrame : CrashFrame := {
    x := regs
    sp := loadPa + 0x180000
    esr := esrDabt
    elr := loadPa + 0x1234
    far := 0xDEADBEEF00000008
    spsr := 0x600003C9
    hpfar := 0x0000000000980000
    sctlr := 0x30C51835
    tcr := 0x80803519
    hcr := 0x80081003
    vttbr := 0x0000000040200000
    mpidr := 0x80000000
    cntpct := 24576000
    vecKind := 1
    loadPa := loadPa
    stackWords := #[0xAAAA0001, 0xBBBB0002, 0xCCCC0003, 0xDDDD0004]
    btAddrs := #[loadPa + 0x2200, loadPa + 0x3300, loadPa + 0x4400]
  }
  let report := formatCrashReport synFrame "QEMU-TEST" 1000 4096 8192 #["boot line 1", "boot line 2"]
  let fmtOk :=
    hasSubstr report "SILO EL2 PANIC DUMP" &&
    hasSubstr report "(+0x1234)" &&
    hasSubstr report "(+0x5678)" &&
    hasSubstr report "#00 " &&
    hasSubstr report "(+0x2200)" &&
    hasSubstr report "#02 " &&
    hasSubstr report "(+0x4400)" &&
    hasSubstr report "x00=0x1111000000000000" &&
    hasSubstr report "x30=" &&
    hasSubstr report "+0x00: 0x00000000aaaa0001" &&
    hasSubstr report "boot line 2"

  -- Render OLED panic screen on a scratch FB buffer (non-destructive to live QEMU OLED bar)
  let some testFb := Hal.mintFbSurface? (scratchBase + 0x400000) 1080 2424 (1080 * 4) (1080 * 2424 * 4)
    | return false
  renderOledPanic testFb synFrame "QEMU-TEST" 1000 #["tail ok"] 20
  let pHdr ← Oled.readPixel testFb 10 10
  let pDiv ← Oled.readPixel testFb 10 144
  let pBan ← Oled.readPixel testFb 30 160
  let oledOk := pHdr == colPanicHdrBg && pDiv == Oled.colRed && pBan == colPanicWarnBg

  let wdtFrame := { synFrame with vecKind := 7 }
  let wdtReport := formatCrashReport wdtFrame "QEMU-TEST" 1000 4096 8192 #[] 5 0x00010F01
  let wdtOk :=
    vecKindName 7 == "CORE0_WATCHDOG" &&
    hasSubstr wdtReport "CORE0_WATCHDOG" &&
    hasSubstr wdtReport "WDT_PHASE=5" &&
    hasSubstr wdtReport "owner=1"

  Hal.wdtSetPhase 42
  Hal.wdtPet 5000
  let wdtA1 ← Hal.wdtArmed
  Hal.wdtExtendIfBusy
  Hal.wdtDisarm
  let wdtA0 ← Hal.wdtArmed
  let wdtPh ← Hal.wdtPhase
  Hal.wdtSetPhase 0
  let wdtHwOk := wdtA1 == 1 && wdtA0 == 0 && wdtPh == 42

  let ok := esrOk && offOk && fmtOk && oledOk && wdtOk && wdtHwOk
  Console.puts scratchBase "QEMU CrashDump  : "
  if ok then Console.println scratchBase "PASS (ESR/ELR+off/x29-BT/OLED-panic)"
  else Console.println scratchBase "FAIL"
  return ok

end CrashDump

end SiloEl2