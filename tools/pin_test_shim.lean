import SiloEl2.Core

/-! # QEMU test of the boot PIN limit and of the `SILO_NV2` save (`tools/test_pin_limit.sh`)

Runs the real `runBootPinPrompt`, `handlePinUnlock` and `saveSnapshot`. Only the edges are replaced,
at link time: UFS block reads and writes go to a RAM disk that survives a reset, and the touch panel,
the bytes on the USB cable, the buttons and the clock are scripted. Each step ends in a machine reset, so what
one step leaves behind is only what is on "flash". -/

namespace SiloEl2
namespace PinTest

open Lean in
macro "core% " x:ident : term =>
  return mkIdent (Name.num (`_private ++ `SiloEl2.Core) 0 ++ `SiloEl2.Core ++ x.getId)

open Lean in
/-- The same, with every argument given: those with a default value too -/
macro "coreAll% " x:ident : term =>
  `(@$(mkIdent (Name.num (`_private ++ `SiloEl2.Core) 0 ++ `SiloEl2.Core ++ x.getId)))

@[extern "pt_init"] opaque ptInit (builtin : UInt8) : IO Unit
@[extern "pt_keep"] opaque ptKeep (bytes : ByteArray) : BaseIO ByteArray

-- Control page and disk, outside the image: QEMU keeps them across a system reset
def ctl       : UInt64 := 0x60000000
def oStep     : UInt64 := ctl + 0x00
def oClock    : UInt64 := ctl + 0x08   -- microseconds since "boot"
def oFailWr   : UInt64 := ctl + 0x10   -- 1: every write fails; 2: every write but the first fails; 3: the settings cannot be written
def oFailRd   : UInt64 := ctl + 0x18   -- this block cannot be read
def oTear     : UInt64 := ctl + 0x20   -- the power fails half-way through the n-th write
def oWrites   : UInt64 := ctl + 0x28
def oHead     : UInt64 := ctl + 0x30
def oTail     : UInt64 := ctl + 0x38
def oPhase    : UInt64 := ctl + 0x40
def oFails    : UInt64 := ctl + 0x48
def oReplies  : UInt64 := ctl + 0x50
def oMark     : UInt64 := ctl + 0x58
def oChecks   : UInt64 := ctl + 0x60
def oTried    : UInt64 := ctl + 0x68   -- PINs really tried, over several boots
def oLate     : UInt64 := ctl + 0x70   -- the n-th write does its work, but the flash reports an error for it
def oUnread   : UInt64 := ctl + 0x78   -- the n-th write does its work, but cannot be read back; then this block
def oCut      : UInt64 := ctl + 0x80   -- the power fails just before the n-th write
def oRx       : UInt64 := ctl + 0x88   -- what the cable still has to give for this command: address and bytes
def oRxLeft   : UInt64 := ctl + 0x90
def oPanics   : UInt64 := ctl + 0x98
def scriptPa  : UInt64 := ctl + 0x1000
def repliesPa : UInt64 := ctl + 0x9000
def diskPa    : UInt64 := 0x61000000
def keepPa    : UInt64 := ctl + 0xA000   -- room for one block
def cablePa   : UInt64 := 0x62000000     -- the bytes of `cable`
def klogFirst : UInt64 := 40
def klogLast  : UInt64 := 340
def slotLba (s : UInt64) : UInt64 := klogLast - s
def lbaPa (lba : UInt64) : UInt64 := diskPa + lba * 4096
def sc        : UInt64 := 0x46400000

def bump (pa n : UInt64) : BaseIO UInt64 := do
  let v := (← Hal.rd64 pa) + n
  Hal.wr64 pa v
  return v

def reset : BaseIO Unit := do
  Hal.dcacheCivac ctl 0x10000
  Hal.dcacheCivac diskPa 0x200000
  let _ ← Hal.psciCall 0x84000009 0 0 0 0

/-! ## Replaced edges -/

@[export el2_hal_cntfrq] def clkFrq : BaseIO UInt64 := pure 1000000
@[export el2_hal_cntpct] def clkNow : BaseIO UInt64 := bump oClock 5

@[export lp_silo_SiloEl2_Power_idleSleepMs]
def idleSleep (_isQemu : Bool) (ms : UInt64) : BaseIO Unit := do let _ ← bump oClock (ms * 1000)

@[export lp_silo_SiloEl2_Power_pollButtons]
def pollButtons (_isQemu : Bool) (_nowMs : UInt64) : BaseIO Power.ButtonActions := pure {}

@[export lp_silo___private_SiloEl2_NvConfig_0__SiloEl2_NvConfig_initUfsArena___redArg]
def ufsArena : BaseIO (Option Hal.UfsDmaArena) := return some (Hal.mintHwUfsDmaArena ())

def dataPa : UInt64 := Ufs.arenaDataPa (Hal.mintHwUfsDmaArena ())

@[export lp_silo___private_SiloEl2_Ufs_0__SiloEl2_Ufs_readBlockRetry]
def readBlk (_isQemu : Bool) (_arena _lun lba _tries : UInt64) : BaseIO UInt64 := do
  if lba > klogLast || lba == (← Hal.rd64 oFailRd) then return (0xE7 : UInt64) <<< 56
  if lba == (← Hal.rd64 oUnread) then
    Hal.wr64 oUnread 0
    return (0xE7 : UInt64) <<< 56
  Hal.memmove dataPa (lbaPa lba) 4096
  return (1 : UInt64) <<< 32

@[export lp_silo___private_SiloEl2_Ufs_0__SiloEl2_Ufs_writeBlockRetry]
def writeBlk (_isQemu : Bool) (_arena _lun lba _tries : UInt64) : BaseIO UInt64 := do
  let n ← bump oWrites 1
  let failWr ← Hal.rd64 oFailWr
  if failWr == 1 || (failWr == 2 && n > 1) || (failWr == 3 && lba + 1 >= klogLast) || lba < klogFirst || lba > klogLast then
    return (0xE7 : UInt64) <<< 56
  if n == (← Hal.rd64 oCut) then
    Hal.wr64 oCut 0
    let _ ← bump oStep 1
    reset
  if n == (← Hal.rd64 oTear) then
    Hal.memmove (lbaPa lba) dataPa 16
    Hal.memzero (lbaPa lba + 16) 16
    Hal.wr64 oTear 0
    let _ ← bump oStep 1
    reset
  Hal.memmove (lbaPa lba) dataPa 4096
  if n == (← Hal.rd64 oUnread) then Hal.wr64 oUnread lba
  return (1 : UInt64) <<< 32

@[export lp_silo___private_SiloEl2_Ufs_0__SiloEl2_Ufs_syncCache10Retry]
def syncBlk (_isQemu : Bool) (_arena _lun _lba _blocks _tries : UInt64) : BaseIO UInt64 := do
  if (← Hal.rd64 oWrites) == (← Hal.rd64 oLate) then
    Hal.wr64 oLate 0
    return (0xE7 : UInt64) <<< 56
  return (1 : UInt64) <<< 32

/-! ## Script: 32-byte entries, kind 1 = bytes over USB, 2 = tap a key, 3 = let time pass (ms) -/

def push (kind val : UInt64) (len : UInt64 := 0) : BaseIO Unit := do
  let t ← Hal.rd64 oTail
  let pa := scriptPa + t * 32
  Hal.wr64 pa kind
  Hal.wr64 (pa + 8) val
  Hal.wr64 (pa + 16) len
  Hal.wr64 oTail (t + 1)

/-- These bytes come over the cable in one go. One entry has room for 8 KiB. -/
def cable (bytes : ByteArray) : BaseIO Unit := do
  let pa := cablePa + (← Hal.rd64 oTail) * 0x2000
  Hal.writeBytes pa bytes 0 bytes.size.toUInt32
  push 1 pa bytes.size.toUInt64

def usb (pin : String) : BaseIO Unit := cable ("GU".toUTF8.push pin.utf8ByteSize.toUInt8 ++ pin.toUTF8)
def touch (pin : String) : BaseIO Unit := do
  for c in pin.toUTF8 do push 2 (c - 0x30).toUInt64
def pass (ms : UInt64) : BaseIO Unit := push 3 ms

def head? : BaseIO (Option UInt64) := do
  let h ← Hal.rd64 oHead
  return if h < (← Hal.rd64 oTail) then some (scriptPa + h * 32) else none

def hasSub (s pat : String) : Bool := Id.run do
  let sb := s.toUTF8
  let pb := pat.toUTF8
  for i in [:sb.size + 1 - pb.size] do
    let mut same := true
    for j in [:pb.size] do if sb.get! (i + j) != pb.get! j then same := false
    if same then return true
  return false

/-- 1 = tried and wrong, 2 = refused, must wait, 3 = accepted, 5 = the phone is locked, 6 = its state, 4 = anything else -/
def classify (r : String) : UInt64 :=
  if hasSub r "ERR wrong_pin" then 1
  else if hasSub r "ERR wait" then 2
  else if hasSub r "PIN UNLOCK: OK unlocked" || hasSub r "PIN UNLOCK: OK already_open" then 3
  else if r == "ERR locked: enter the PIN first\n" then 5
  else if hasSub r "NV1 STATUS" && !hasSub r "PIN" then 6
  else 4

def record (r : String) : BaseIO Unit := do
  let n ← Hal.rd64 oReplies
  Hal.wr64 (repliesPa + n * 8) (classify r)
  Hal.wr64 oReplies (n + 1)
  Console.puts sc "    usb: "
  Console.puts sc r

def reply (i : UInt64) : BaseIO UInt64 := Hal.rd64 (repliesPa + i * 8)

/-! The real console reads these bytes. Only the USB controller below it is replaced. -/

@[export lp_silo___private_SiloEl2_Usb_0__SiloEl2_Usb_pollEventsLoop]
def usbEvents (_arena : UInt64) (_fuel : UInt32) (_done : UInt64) : BaseIO UInt64 := pure 0

@[export lp_silo___private_SiloEl2_Usb_0__SiloEl2_Usb_ensureBulkOutArmed]
def usbArm (_arena : UInt64) (_isQemu : Bool) : BaseIO Unit := pure ()

/-- The console asks for this once on each turn: here the next entry of the script begins. -/
@[export lp_silo___private_SiloEl2_Usb_0__SiloEl2_Usb_checkVbusHotReplug]
def usbTurn (_arena : UInt64) (_isQemu : Bool) : BaseIO Unit := do
  if (← Hal.rd64 oRxLeft) != 0 then return ()
  let some pa ← head? | return ()
  let kind ← Hal.rd64 pa
  if kind == 3 then
    let _ ← bump oClock ((← Hal.rd64 (pa + 8)) * 1000)
    let _ ← bump oHead 1
  else if kind == 1 then
    let _ ← bump oHead 1
    Hal.wr64 oRx (← Hal.rd64 (pa + 8))
    Hal.wr64 oRxLeft (← Hal.rd64 (pa + 16))

@[export lp_silo_SiloEl2_Usb_usbRxByte]
def usbByte (_arena : UInt64) (_isQemu : Bool) : BaseIO (Option UInt8) := do
  let left ← Hal.rd64 oRxLeft
  if left == 0 then return none
  Hal.wr64 oRxLeft (left - 1)
  return some (← Hal.rd8 ((← bump oRx 1) - 1))

@[export lp_silo_SiloEl2_Usb_usbRxExactToMem]
def usbBytes (_arena : UInt64) (_isQemu : Bool) (dst len timeoutMs : UInt64) : BaseIO Bool := do
  let left ← Hal.rd64 oRxLeft
  let n := if left < len then left else len
  Hal.memmove dst (← Hal.rd64 oRx) n
  Hal.wr64 oRxLeft (left - n)
  let _ ← bump oRx n
  let _ ← bump oClock (n / 5)      -- a slow cable: 5 MB/s
  if n == len then return true
  let _ ← bump oClock (timeoutMs * 1000)
  return false

@[export lp_silo_SiloEl2_Usb_usbTxChunked]
def usbSays (_arena : UInt64) (_isQemu : Bool) (bytes : ByteArray) : BaseIO Unit := do
  let bytes ← ptKeep bytes
  record ((String.fromUTF8? bytes).getD "(no text)\n")

@[export lp_silo_SiloEl2_CrashDump_triggerFatalPanic]
def panicNow : BaseIO Unit := do let _ ← bump oPanics 1

/-- Screen position of key `k`, found through the real hit test -/
def keyPos (k : UInt8) : UInt64 := Id.run do
  for yi in [:20] do
    for xi in [:12] do
      let x : UInt32 := 200 + xi.toUInt32 * 60
      let y : UInt32 := 600 + yi.toUInt32 * 45
      if Oled.hitTestPinOverlay 1080 x y == some k then
        return (y.toUInt64 <<< 16) ||| x.toUInt64
  return 0

@[export lp_silo_SiloEl2_Touch_focalPoll]
def focalPoll (_isQemu : Bool) (_bus _crc : UInt64) : BaseIO UInt64 := do
  let key : UInt64 ← match ← head? with
    | none => pure 12                      -- script done: tap SKIP
    | some pa => do
      if (← Hal.rd64 pa) != 2 then return 0
      Hal.rd64 (pa + 8)
  if (← Hal.rd64 oPhase) == 0 then
    Hal.wr64 oPhase 1
    return ((1 : UInt64) <<< 32) ||| keyPos key.toUInt8
  Hal.wr64 oPhase 0
  if (← head?).isSome then let _ ← bump oHead 1
  return (2 : UInt64) <<< 32

/-! ## Helpers -/

def right : String := "246810"
def wrong : String := "111111"
def other : String := "135791"

def mkCtx : BaseIO (core% HwDashCtx) := do
  let st ← IO.mkRef ({ scratchBase := sc, sharedBase := 0x4C000000, guestBase := 0x4C100000, isQemuVirt := false } : Stage2.TrapState)
  let w ← IO.mkRef ({ fdtPa := 0, runtimeBase := 0 } : WifiKexec.WdevState)
  return (core% HwDashCtx.mk) (Hal.mintDefaultFbSurface true true) "PIN-TEST" false true true 0 0 0 0xDEADFA17
    sc 0x4C000000 0x4C100000 0 0 st w (← IO.mkRef 0) (← IO.mkRef 0) (← IO.mkRef false) (← IO.mkRef false)
    (← IO.mkRef false) (← IO.mkRef 0) (← IO.mkRef 0) (← IO.mkRef 0) (← IO.mkRef false) (← IO.mkRef true)
    (← IO.mkRef true) (← IO.mkRef true) (← IO.mkRef 0) (← IO.mkRef 0)

/-- Boot prompt with the queued script, and the settings it opened -/
def promptFor : BaseIO (Option NvConfig.NvCfg) := do
  (core% runBootPinPrompt) (← mkCtx) (Hal.mintTensorG4SpiTouchBus ()) (Hal.mintQemuUsbDmaArena ()) 0 0 0 true

/-- `true` when the prompt ended with the settings unlocked -/
def prompt : BaseIO Bool := return (← promptFor).any (·.airplane)

/-- PIN over USB or Wi-Fi after the boot prompt is gone -/
def later (pin : String) : BaseIO UInt64 := do
  let r ← (core% handlePinUnlock) (← mkCtx) pin.toUTF8
  Console.puts sc "    later: "
  Console.puts sc r
  return classify r

/-- PIN change with the current and the new PIN -/
def change (now new : String) (again : String := new) : BaseIO String := do
  let r ← (core% handlePinUnlock) (← mkCtx) (now ++ "/" ++ new ++ "/" ++ again).toUTF8
  Console.puts sc "    change: "
  Console.puts sc r
  return r

def skip (ms : UInt64) : BaseIO Unit := do let _ ← bump oClock (ms * 1000)

/-- What the main loop does on each turn about a write that failed -/
def turn : BaseIO Unit := NvConfig.retry sc (NvConfig.writeSnapshot sc true true true {})

def check (name : String) (ok : Bool) : BaseIO Unit := do
  let _ ← bump oChecks 1
  if !ok then let _ ← bump oFails 1
  Console.puts sc (if ok then "PINCHECK PASS: " else "PINCHECK FAIL: ")
  Console.println sc name

/-- Blank phone with settings saved under `right` (airplane mode marks them as ours) -/
def format : BaseIO Unit := do
  Hal.memzero diskPa 0x200000
  let h := lbaPa 1
  Hal.writeBytes h "EFI PART".toUTF8 0 8
  Hal.wr64 (h + 56) 0x1111222233334444
  Hal.wr64 (h + 64) 0x5555666677778888
  Hal.wr64 (h + 72) 2
  Hal.wr32 (h + 80) 4
  Hal.wr32 (h + 84) 128
  let e := lbaPa 2
  Hal.wr64 e 1
  Hal.wr64 (e + 8) 2
  Hal.wr64 (e + 32) klogFirst
  Hal.wr64 (e + 40) klogLast
  let nm := "klog".toUTF8
  for i in [:4] do Hal.wr16 (e + 56 + i.toUInt64 * 2) (nm.get! i).toUInt16

def save (airplane : Bool := true) : BaseIO String := do
  let r ← NvConfig.saveSnapshot sc true airplane true {}
  Console.puts sc "    save: "
  Console.puts sc r
  return r

def newPhone : BaseIO Unit := do
  format
  let _ ← NvConfig.setRootSecretFromPin sc right.toUTF8
  let _ ← save

def fillSlot (slot magic : UInt64) : BaseIO Unit := do
  for i in [:512] do Hal.wr64 (lbaPa (slotLba slot) + i.toUInt64 * 8) (magic + i.toUInt64)

/-- Somebody else's data in the counter's slots `a..19` -/
def fillFrom (a : Nat) : BaseIO Unit := do
  for i in [a:20] do fillSlot i.toUInt64 0x4B4E554A4B4E554A

/-- One boot of a thief who resets the phone after each try and waits `ms` before it -/
def thief (ms : UInt64) : BaseIO Unit := do
  pass ms; usb wrong
  let _ ← prompt
  if (← reply 0) == 1 then let _ ← bump oTried 1

/-- Misses up to the longest wait, then the power fails while the next one is counted -/
def cutAtAnHour : BaseIO Unit := do
  for _ in [:14] do usb wrong; pass 3601000
  let _ ← prompt
  Hal.wr64 oTear ((← Hal.rd64 oWrites) + 1)
  let _ ← later wrong

def slotMagic (slot : UInt64) : BaseIO UInt64 := Hal.rd64 (lbaPa (slotLba slot))
def anyNv1 : BaseIO Bool :=
  return (← slotMagic 0) == Ufs.siloNv1Magic || (← slotMagic 1) == Ufs.siloNv1Magic
def junkMagic : UInt64 := 0x4B4E554A4B4E554A

/-! ## The vault's wallet over a restart -/

def about : ByteArray :=
  "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about".toUTF8
def oldText : ByteArray := "fifteen words of another kind".toUTF8

/-- As the phone does after the PIN: the wallet of the newest snapshot goes into the vault. -/
def loadWallet : BaseIO Btc.Signer.Migration := do
  let some cfg ← NvConfig.loadFromUfs sc | return .notStored
  CapBroker.importWinnowPersistCfg cfg.signetMnemonic cfg.signetRecvIdx cfg.signetHost cfg.signetSpki

def hasWallet : BaseIO Bool := do
  match ← Btc.Signer.savedWords.run with
  | .ok (some words) => return words == about
  | _ => return false

/-- The person approves, and this is what the app is told. -/
def approved (call : Btc.Signer.Call UInt64) : BaseIO String := do
  let said ← match ← call.run with
    | .error why => pure ("refused: " ++ why.code)
    | .ok ticket => do
      Btc.Signer.pageShown ticket 0 1
      Btc.Signer.press ticket .approve
      match ← (Btc.Signer.result ticket).run with
      | .ok (some .approved) => pure "approved"
      | .ok (some (.failed why)) => pure why.message
      | _ => pure "something else"
  Console.puts sc "    app is told: "
  Console.println sc said
  return said

def eraseWallet : BaseIO Bool := return (← approved Btc.Signer.erase) == "approved"
def makeWallet : BaseIO Bool := return (← approved (Btc.Signer.importWords ((String.fromUTF8? about).getD ""))) == "approved"

/-- What the slot holds for somebody who knows the PIN: looked at directly, and nothing is changed by it. `none`: the
PIN does not open it. -/
def inSlot (pin : String) (slot : UInt64) : BaseIO (Option ByteArray) := do
  let guid ← Hal.rd64 (lbaPa 1 + 56)
  let guid2 ← Hal.rd64 (lbaPa 1 + 64)
  let some root := NvConfig.derivePinRootSecretBytes pin.toUTF8 guid guid2 | return none
  let some key := NvConfig.deriveNvAeadKey (AeadKdf.secretBufOfBytes root) guid guid2 | return none
  let opened := NvConfig.openNv2Block key (← Hal.readBytes (lbaPa (slotLba slot)) 4096)
  let _ := SecretBuffer.wipe key
  return (opened.bind fun (_, text) => NvConfig.decodeNvCfg text).map (·.signetMnemonic)

/-- Both slots open with this PIN and hold these words. -/
def bothHold (words : ByteArray) (pin : String := right) : BaseIO Bool :=
  return (← inSlot pin 0) == some words && (← inSlot pin 1) == some words

def closedTo (pin : String) : BaseIO Bool := return (← inSlot pin 0).isNone && (← inSlot pin 1).isNone

/-- Start with the queued PINs, and what `el2LeanMain` does after them -/
def start : BaseIO Bool := do
  let some cfg ← promptFor | return false
  let _ ← CapBroker.importWinnowPersistCfg cfg.signetMnemonic cfg.signetRecvIdx cfg.signetHost cfg.signetSpki
  return true

/-- The n-th write from now on -/
def fromNow (n : UInt64) : BaseIO UInt64 := return (← Hal.rd64 oWrites) + n

def newestSlot : BaseIO UInt64 := do
  let seq (slot : UInt64) := Hal.rd32 (lbaPa (slotLba slot) + 12)
  return if (← seq 1) > (← seq 0) then 1 else 0

/-- A phone that has the wallet in both slots -/
def walletPhone : BaseIO Unit := do
  newPhone
  let made ← makeWallet
  let _ ← save false
  let _ ← save
  check "(a phone with a wallet)" made

/-- As an earlier version left it: the words are in the newest slot only -/
def walletInOneSlot : BaseIO Unit := do
  newPhone
  let old : UInt64 := 1 - (← newestSlot)
  Hal.memmove keepPa (lbaPa (slotLba old)) 4096
  let _ ← makeWallet
  let slot : UInt64 := 1 - (← newestSlot)
  Hal.memmove (lbaPa (slotLba slot)) keepPa 4096

/-- The words in the newest snapshot, and in the one before it. The newest is spoiled for that. -/
def wordsInBothSlots : BaseIO (Option (ByteArray × ByteArray)) := do
  let some new ← NvConfig.loadFromUfs sc | return none
  let seq (slot : UInt64) := Hal.rd32 (lbaPa (slotLba slot) + 12)
  let newest : UInt64 := if (← seq 0) > (← seq 1) then 0 else 1
  let pa := lbaPa (slotLba newest) + 64
  Hal.wr64 pa ((← Hal.rd64 pa) ^^^ 1)
  let some before ← NvConfig.loadFromUfs sc | return none
  return some (new.signetMnemonic, before.signetMnemonic)

/-! ## Steps (one boot each) -/

def steps : Array (BaseIO Unit) := #[
  newPhone,
  -- First boot, blank counter: the owner is never held up
  do usb right
     check "first boot: right PIN over USB opens at once" ((← prompt) && (← reply 0) == 3),
  do touch right
     check "first boot: right PIN by touch opens at once" (← prompt),
  -- USB is limited
  do for _ in [:8] do usb wrong
     let ok ← prompt
     let mut seen := 0
     for i in [:8] do if (← reply i.toUInt64) == 1 then seen := seen + 1
     check "USB: 8 wrong PINs in a row, only 5 are tried" (!ok && seen == 5 && (← reply 7) == 2),
  -- A reset gives no new tries
  do usb right
     check "after a reset the wait still holds, even for the right PIN" (!(← prompt) && (← reply 0) == 2),
  do pass 31000; usb wrong; pass 31000; usb right; pass 31000; usb right
     let ok ← prompt
     check "each further miss doubles the wait (30 s, then 60 s)"
       (ok && (← reply 0) == 1 && (← reply 1) == 2 && (← reply 2) == 3),
  -- Success clears the counter; USB and touch share it
  do for _ in [:4] do touch wrong
     usb wrong
     touch right
     check "4 misses by touch and 1 over USB add up" (!(← prompt) && (← reply 0) == 1),
  do touch right; pass 31000; touch right
     check "touch opens after the wait" (← prompt),
  do for _ in [:4] do usb wrong
     usb right
     check "4 misses, then the right PIN opens at once" ((← prompt) && (← reply 4) == 3),
  -- After SKIP the same limit holds for PINs over USB and Wi-Fi
  do let _ ← prompt
     let mut seen := 0
     for _ in [:8] do if (← later wrong) == 1 then seen := seen + 1
     let held ← later right
     skip 31000
     let bad ← later "12"
     let opened ← later right
     check "after SKIP: 5 tries, then a wait, then the right PIN opens"
       (seen == 5 && held == 2 && bad == 4 && opened == 3),
  -- Many misses: the wait stops growing at one hour
  do for _ in [:20] do usb wrong; pass 3601000
     usb right
     let ok ← prompt
     let mut seen := 0
     for i in [:20] do if (← reply i.toUInt64) == 1 then seen := seen + 1
     check "20 misses: never more than an hour to wait, never locked for good" (ok && seen == 20),
  -- Power fails in the middle of writing the counter
  do for _ in [:5] do usb wrong
     let _ ← prompt,
  do Hal.wr64 oTear 1
     pass 31000; usb right
     let _ ← prompt                        -- must not come back: the counter write comes first
     Hal.wr64 oTear 0
     check "power loss: the counter is written before the PIN is tried" false,
  do usb right; pass 61000; usb right
     check "power loss while counting: the count is kept and the PIN still works"
       ((← prompt) && (← reply 0) == 2 && (← reply 1) == 3),
  -- Counter blocks unreadable or full of something else
  do fillSlot 4 junkMagic; fillSlot 5 junkMagic
     usb right; pass 61000; usb right
     let ok ← prompt
     check "both counter blocks foreign: a wait, then the right PIN opens" (ok && (← reply 0) == 2 && (← reply 1) == 3)
     check "foreign blocks are left alone"
       ((← slotMagic 4) == junkMagic && (← slotMagic 5) == junkMagic),
  do fillFrom 4
     usb wrong; usb wrong; pass 3601000; usb wrong; usb right; pass 3601000; usb right
     let ok ← prompt
     check "a counter that cannot be saved: one try an hour over USB"
       (ok && (← reply 0) == 2 && (← reply 1) == 2 && (← reply 2) == 1 && (← reply 3) == 2 && (← reply 4) == 3),
  do Hal.memzero (lbaPa (slotLba 19)) (16 * 4096)
     Hal.wr64 oFailWr 1
     usb right; pass 3601000; usb right
     let ok ← prompt
     check "flash refuses writes: a wait, then the right PIN opens" (ok && (← reply 0) == 2 && (← reply 1) == 3)
     Hal.wr64 oFailWr 0,
  do Hal.wr64 oFailRd (slotLba 4)
     usb right; pass 61000; usb right
     let ok ← prompt
     check "a counter block that cannot be read: the right PIN still opens" ok
     Hal.wr64 oFailRd 0
     check "the settings were never touched" (!(← anyNv1) &&
       ((← slotMagic 0) == Ufs.siloNv2Magic || (← slotMagic 1) == Ufs.siloNv2Magic)),
  -- An old SILO_NV1 block goes away with the first SILO_NV2 save
  do format; fillSlot 0 Ufs.siloNv1Magic; fillSlot 1 Ufs.siloNv1Magic
     let _ ← NvConfig.setRootSecretFromPin sc right.toUTF8
     let r ← save
     check "old SILO_NV1 blocks are gone after the first save" (hasSub r "SAVE: OK" && !(← anyNv1)),
  do usb right
     check "the settings load after that" (← prompt)
     let r ← save false
     let r2 ← save true
     check "and later saves still work" (hasSub r "SAVE: OK" && hasSub r2 "SAVE: OK"),
  do usb right
     check "and load again" (← prompt),
  -- Settings saved by an earlier version, with an old block still next to them
  do newPhone
     fillSlot (if (← slotMagic 0) == Ufs.siloNv2Magic then 1 else 0) Ufs.siloNv1Magic,
  do usb right
     check "an old block left by an earlier version goes too, even with nothing new to save"
       ((← prompt) && !(← anyNv1)),
  -- The old block cannot be overwritten: say so, keep the new settings
  do format; fillSlot 0 Ufs.siloNv1Magic; fillSlot 1 Ufs.siloNv1Magic
     let _ ← NvConfig.setRootSecretFromPin sc right.toUTF8
     Hal.wr64 oWrites 0
     Hal.wr64 oFailWr 2
     let r ← save
     Hal.wr64 oFailWr 0
     check "old block cannot be overwritten: the reply says so" (hasSub r "SAVE: OK" && hasSub r "old block"),
  do Hal.wr64 oFailWr 1
     let _ ← NvConfig.setRootSecretFromPin sc right.toUTF8
     let r ← save false
     Hal.wr64 oFailWr 0
     check "a save that flash refuses does not say OK" (!hasSub r "SAVE: OK" && hasSub r "ERR"),
  do usb right
     check "and the new settings still load" (← prompt)
     check "and that removes the old block" (!(← anyNv1))
     check "and later saves still work" (hasSub (← save false) "SAVE: OK")
]

def moreSteps : Array (BaseIO Unit) := #[
  -- A PIN typed on an open phone is checked, it never becomes the new PIN
  newPhone,
  do let opened ← later right
     let typo ← later wrong
     let r ← save false
     let r2 ← save true
     check "open phone: a wrong PIN is a miss, the right one is right"
       (opened == 3 && typo == 1 && hasSub r "SAVE: OK" && hasSub r2 "SAVE: OK" && (← later right) == 3),
  do usb right
     check "and the right PIN still opens after a reset" ((← prompt) && (← reply 0) == 3),
  -- PIN change
  newPhone,
  do let _ ← later right
     let r ← change right other
     check "PIN change with no other setting changed says OK" (hasSub r "OK"),
  do usb right; usb other
     let ok ← prompt
     check "after a PIN change the old PIN is wrong and the new one opens"
       (ok && (← reply 0) == 1 && (← reply 1) == 3),
  newPhone,
  do let _ ← later right
     NvConfig.setAutoModem true
     let r ← change right other
     check "PIN change with a new setting says OK" (hasSub r "OK"),
  do usb right; usb other
     let ok ← prompt
     check "and the old PIN does not bring the old settings back"
       (ok && (← reply 0) == 1 && (← reply 1) == 3),
  -- What a PIN change refuses
  do let early ← change other right
     let _ ← later other
     let miss ← change wrong right
     let differ ← change other right wrong
     let short ← change other "12"
     check "PIN change needs an open phone, the current PIN and twice the same new one"
       (hasSub early "ERR unlock_first" && hasSub miss "ERR wrong_pin" && hasSub differ "ERR new_pins_differ" &&
        hasSub short "ERR bad_pin_format"),
  -- The power fails between the two copies of the newly locked settings
  do usb other
     check "and changes nothing then" (← prompt)
     Hal.wr64 oTear ((← Hal.rd64 oWrites) + 4)
     let _ ← change other right,
  do usb right
     check "power loss half-way through a PIN change: the new PIN opens" (← prompt),
  do usb other; usb right
     let ok ← prompt
     check "and the old one is gone after that" (ok && (← reply 0) == 1 && (← reply 1) == 3)
     let _ ← change right other,
  do usb other
     let _ ← prompt
     Hal.wr64 oFailWr 3
     let r ← change other right
     Hal.wr64 oFailWr 0
     let s ← save false
     let s2 ← save true
     check "PIN change that flash refuses: no OK, and the old PIN stays"
       (!hasSub r "OK" && hasSub r "ERR" && hasSub s "SAVE: OK" && hasSub s2 "SAVE: OK"),
  do usb other
     check "and the old PIN still opens after a reset" (← prompt),
  -- The two usual counter blocks belong to somebody else
  do newPhone; fillSlot 4 junkMagic; fillSlot 5 junkMagic,
  thief 61000, thief 61000, thief 61000, thief 61000, thief 61000, thief 61000, thief 61000, thief 61000,
  do check "counter blocks taken, a reset after each try: the wait still grows" ((← Hal.rd64 oTried) <= 2)
     check "and foreign blocks are left alone"
       ((← slotMagic 4) == junkMagic && (← slotMagic 5) == junkMagic),
  -- No place for the counter at all
  do newPhone; fillFrom 4; Hal.wr64 oTried 0,
  thief 61000, thief 61000, thief 61000, thief 61000,
  do check "no place for the counter: no try a minute over USB" ((← Hal.rd64 oTried) == 0)
     pass 61000; touch right
     check "but one a minute by touch" (← prompt),
  do pass 3601000; usb right
     check "and one an hour over USB" (← prompt),
  -- One counter block is foreign and the power fails while the other one is written
  do newPhone; fillSlot 5 junkMagic
     cutAtAnHour,
  do check "one block foreign, power loss while counting: the hour stays" ((← NvConfig.pinWaitLeftMs sc) >= 3600000),
  do newPhone; fillFrom 5
     cutAtAnHour,
  do check "only one block left, power loss while counting: the hour stays" ((← NvConfig.pinWaitLeftMs sc) >= 3600000),
  -- An old block that cannot be read, or that nobody saves over
  do format; fillSlot 0 Ufs.siloNv1Magic; fillSlot 1 Ufs.siloNv1Magic
     let _ ← NvConfig.setRootSecretFromPin sc right.toUTF8
     Hal.wr64 oFailRd (slotLba 1)
     let r ← save
     Hal.wr64 oFailRd 0
     let r2 ← save
     check "the block next to the new one cannot be read: the reply says so" (hasSub r "WARN")
     check "and the next save looks again" (!hasSub r2 "SKIP" && !(← anyNv1)),
  -- First set-up, then a second PIN in the same session
  do format
     let _ ← later right
     let _ ← save
     let typo ← later other
     let r ← save false
     let r2 ← save true
     check "first set-up: a second PIN is checked and later saves work"
       (typo == 1 && hasSub r "SAVE: OK" && hasSub r2 "SAVE: OK"),
  do usb right
     check "and the first PIN still opens after a reset" (← prompt)
]

/-- The vault's wallet, on the phone that the steps above leave behind -/
def walletSteps : Array (BaseIO Unit) := #[
  do newPhone
     let first ← CapBroker.importWinnowPersistCfg about 3 ByteArray.empty ByteArray.empty
     let r ← save
     check "a wallet goes into the snapshot" (first == .moved && hasSub r "SAVE: OK"),
  do usb right
     check "and is in the vault after a restart" ((← prompt) && (← loadWallet) == .moved && (← hasWallet))
     let r ← save false
     let r2 ← save
     check "and in the next two snapshots" (hasSub r "SAVE: OK" && hasSub r2 "SAVE: OK")
     check "which both hold the words" ((← bothHold about) &&
       (← wordsInBothSlots).any fun (new, before) => new == about && before == about)
     -- that check spoiled the newest one
     check "and the other one is enough, and makes it good again" ((← loadWallet) == .same && (← bothHold about) &&
       hasSub (← save false) "SAVE: OK" && hasSub (← save) "SAVE: OK"),
  do usb right
     let ok ← prompt
     let _ ← loadWallet
     Hal.wr64 oFailWr 1
     let erased ← eraseWallet
     Hal.wr64 oFailWr 0
     check "flash refuses to erase: the wallet is still there" (ok && !erased && (← hasWallet)),
  do usb right
     let ok ← prompt
     let _ ← loadWallet
     check "an approved erase is done" (ok && (← hasWallet) && (← eraseWallet) && !(← hasWallet)),
  do let gone ← bothHold ByteArray.empty   -- first of all, for the start itself would mend a slot
     usb right
     let ok ← prompt
     let both ← wordsInBothSlots
     check "and neither snapshot holds the words" (ok && gone && both.any fun (new, before) => new.size == 0 && before.size == 0),
  -- Text that the vault cannot read stays on the flash until somebody deals with it
  do newPhone
     let kept ← CapBroker.importWinnowPersistCfg oldText 0 ByteArray.empty ByteArray.empty
     let r ← save
     check "text that is no wallet is saved as it was" (kept == .notWords && hasSub r "SAVE: OK"),
  do usb right
     let ok ← prompt
     let kept ← loadWallet
     let _ ← save false
     let text := (← NvConfig.loadFromUfs sc).map (·.signetMnemonic)
     check "and again after a restart" (ok && kept == .notWords && text == some oldText),
  -- The flash does the write and reports an error: what the app is told has to be true after a restart
  walletPhone,
  do usb right
     let ok ← start
     Hal.wr64 oLate (← fromNow 1)
     let said ← approved Btc.Signer.erase
     check "erase, late error: nothing was changed" (ok && hasSub said "Nothing was changed" && (← hasWallet)),
  do usb right
     check "and that is so after a restart" ((← start) && (← hasWallet) && (← bothHold about)),
  do usb right
     let _ ← start
     Hal.wr64 oUnread (← fromNow 1)
     let said ← approved Btc.Signer.erase
     check "erase that cannot be read back: nothing was changed" (hasSub said "Nothing was changed" && (← hasWallet)),
  do usb right
     check "and that is so after a restart" ((← start) && (← hasWallet) && (← bothHold about)),
  do newPhone
     Hal.wr64 oLate (← fromNow 1)
     let said ← approved (Btc.Signer.importWords ((String.fromUTF8? about).getD ""))
     check "import, late error: nothing was changed" (hasSub said "Nothing was changed" && !(← hasWallet)),
  do usb right
     check "and that is so after a restart" ((← start) && !(← hasWallet) && (← bothHold ByteArray.empty)),
  -- The flash dies after the first write of an erase
  walletPhone,
  do usb right
     let _ ← start
     Hal.wr64 oWrites 0
     Hal.wr64 oFailWr 2
     let said ← approved Btc.Signer.erase
     check "erase, then the flash dies: the app is not told that nothing was changed"
       (said != "approved" && !hasSub said "Nothing was changed" && (← hasWallet))
     Hal.wr64 oFailWr 0
     turn
     let soon ← bothHold about
     skip 31000
     turn
     check "the main loop tries again after half a minute, and then the flash has it" (!soon && (← bothHold about)),
  do usb right
     check "so the wallet is there after a restart" ((← start) && (← hasWallet)),
  -- A new wallet is in both slots, so one bad read costs nothing
  do newPhone
     check "a new wallet is in both slots at once" ((← makeWallet) && (← bothHold about))
     Hal.wr64 oFailRd (slotLba (← newestSlot)),
  do usb right
     check "one slot cannot be read: over USB the PIN does not go on without it"
       (!(← start) && (← reply 0) == 4 && !(← NvConfig.isLoaded)),
  do touch right; touch right
     check "on the glass, the same PIN once more does, with the wallet of the other slot" ((← start) && (← hasWallet))
     let _ ← save false
     Hal.wr64 oFailRd 0,
  do usb right
     check "and it is there when the slot can be read again" ((← start) && (← hasWallet)),
  -- An earlier version wrote the words into one slot only
  do walletInOneSlot
     check "(words in one slot only)" (!(← bothHold about) && (← inSlot right (← newestSlot)) == some about)
     Hal.wr64 oFailRd (slotLba (← newestSlot)),
  do touch right; touch wrong; touch right
     let ok ← start
     let r ← save false
     Hal.wr64 oFailRd 0
     check "one slot, and it cannot be read: nothing opens, and nothing is written over it"
       (!ok && !hasSub r "SAVE: OK" && (← inSlot right (← newestSlot)) == some about),
  do usb right
     check "at the next start the wallet is there, and then in both slots" ((← start) && (← hasWallet) && (← bothHold about)),
  -- The power fails between the two writes
  do usb right
     let _ ← start
     Hal.wr64 oCut (← fromNow 2)
     let _ ← eraseWallet,
  do usb right
     check "power loss half-way through an erase: the next start finishes it"
       ((← start) && !(← hasWallet) && (← bothHold ByteArray.empty))
     Hal.wr64 oCut (← fromNow 2)
     let _ ← makeWallet,
  do usb right
     check "power loss half-way through an import: the same" ((← start) && (← hasWallet) && (← bothHold about))
     Hal.wr64 oTear (← fromNow 1)
     let _ ← eraseWallet,
  do usb right
     check "a write torn in the first slot: USB does not go on over it" (!(← start) && (← reply 0) == 4),
  do touch right; touch right
     check "the person can, and has the wallet as it was" ((← start) && (← hasWallet) && (← bothHold about)),
  -- After a PIN change nothing is left under the old PIN
  walletPhone,
  do usb right
     let _ ← start
     let r ← change right other
     check "PIN change with a wallet: the old PIN opens neither slot"
       (hasSub r "OK" && (← closedTo right) && (← bothHold about other)),
  do usb right; usb other
     check "and the new PIN opens the phone" ((← start) && (← reply 0) == 1 && (← hasWallet)),
  -- The power fails between the two writes of a PIN change, and the old PIN is typed
  do usb other
     let _ ← start
     -- two writes for the counter come first
     Hal.wr64 oCut (← fromNow 4)
     let _ ← change other right,
  do usb other
     check "power loss half-way through a PIN change: the old PIN does not go on over the newer state"
       (!(← start) && (← reply 0) == 4 && (← inSlot right (← newestSlot)) == some about),
  do touch other; touch right
     check "the old PIN once and then the new one: the new one opens" ((← start) && (← hasWallet) && (← bothHold about)),
  do usb right
     let _ ← start
     Hal.wr64 oCut (← fromNow 4)
     let _ ← change right other,
  do touch right; touch right
     check "the old PIN twice on the glass: the old PIN is back" ((← start) && (← hasWallet) && (← bothHold about)),
  do usb right
     let _ ← start
     Hal.wr64 oLate (← fromNow 3)
     let r ← change right other
     check "PIN change, late error: the old PIN stays, in both slots" (!hasSub r "OK" && (← bothHold about)),
  -- The PIN belongs to the owner from the first moment
  do format
     let first ← later right
     let second ← later other
     let made ← makeWallet
     check "new phone: a second PIN over USB is a miss, and the wallet is under the first"
       (first == 4 && second == 1 && made && (← bothHold about) && (← eraseWallet)),
  -- At one start nothing can be read
  walletPhone,
  do Hal.wr64 oFailRd 1       -- the partition table
     check "nothing can be read: the phone still asks for a PIN" (← NvConfig.hasSavedBlockOnUfs sc)
     Hal.wr64 oFailRd 0
     let taken ← later other
     let r ← save false
     check "and a new PIN is not taken for a first one" (taken == 1 && !hasSub r "SAVE: OK" && (← bothHold about)),
  do usb right
     check "the wallet is there at the next start" ((← start) && (← hasWallet))
]

/-! ## What the cable can do before the PIN is entered -/

def guest : UInt64 := 0x4C100000

/-- The command that loads an app, with an image that is in order. Its bytes are every command there is. -/
def appUpload : BaseIO ByteArray := do
  let size : Nat := 6000
  let mut payload := ByteArray.emptyWithCapacity size
  for i in [:size] do payload := payload.push (i * 7).toUInt8
  let head := cablePa - 0x1000
  Hal.memzero head 64
  Hal.wr64 head WifiKexec.el1FbMagic
  Hal.wr64 (head + 8) size.toUInt64
  Hal.wr64 (head + 16) (Hal.fnv1a64Bytes payload size)
  return "GF".toUTF8 ++ (← Hal.readBytes head 64) ++ payload

/-- How many of the first `n` answers were not "locked" -/
def notRefused (n : Nat) : BaseIO Nat := do
  let mut others := 0
  for i in [:n] do if (← reply i.toUInt64) != 5 then others := others + 1
  return others

/-- A command that is refused. The host then waits for the answer, as `silo_ctl.py` does. -/
def refused (bytes : ByteArray) : BaseIO Unit := do cable bytes; pass 600

def longPa   : UInt64 := 0x63000000
def longSize : UInt64 := 0x00C00000

/-- As much as the largest app comes over the cable: `GF`, and then `X` (panic) all along -/
def longUpload : BaseIO Unit := do
  Hal.wr8 longPa 0x47; Hal.wr8 (longPa + 1) 0x46
  for i in [:1048576] do Hal.wr64 (longPa + 2 + i.toUInt64 * 8) 0x5858585858585858
  Hal.memmove (longPa + 0x00800000) (longPa + 8) 0x00400000
  push 1 longPa longSize

/-- One turn of the main loop's console, on a phone that is open -/
def openTurn : BaseIO Unit :=
  Usb.pollConsoleOnce (Hal.mintQemuUsbDmaArena ()) false true sc 0 (onFatalPanic := panicNow)

def cableSteps : Array (BaseIO Unit) := #[
  newPhone,
  do let len ← (coreAll% stageEl1Initrd) (← Hal.embedEl1Start) (← Hal.embedEl1End) guest true
     let launcher ← Hal.fnv1a64Mem guest len.toNat
     refused (← appUpload); usb right
     let ok ← prompt
     check "locked: the launcher that starts after the PIN is the embedded one"
       (ok && len > 0 && (← Hal.fnv1a64Mem guest len.toNat) == launcher)
     check "locked: an app is refused, and then the PIN opens" ((← reply 0) == 5 && (← reply 1) == 3)
     check "and no byte of it was taken for another command" ((← Hal.rd64 oReplies) == 2 && (← Hal.rd64 oPanics) == 0),
  do Hal.wr64 oPanics 0
     cable "N".toUTF8; cable "X".toUTF8; cable ⟨#[0x47, 0x44, 1]⟩; refused ⟨#[0x47, 0x44, 2]⟩
     let _ ← prompt
     check "locked: the state and the panic command work" ((← reply 0) == 6 && (← Hal.rd64 oPanics) == 2)
     check "and the panic command wants its right number" ((← Hal.rd64 oReplies) == 4 && (← reply 3) == 5),
  do Hal.wr64 oPanics 0
     let mut n := 0
     for i in [:256] do
       -- all but `N`, `X`, and `G`, which has a second letter; behind each one two more commands
       if i != 0x4E && i != 0x58 && i != 0x47 then
         refused ⟨#[i.toUInt8, 0x58, 0x4E]⟩
         n := n + 1
     let _ ← prompt
     check "locked: every other command of one letter is refused, with all that follows it"
       (n == 253 && (← Hal.rd64 oReplies) == 253 && (← notRefused n) == 0 && (← Hal.rd64 oPanics) == 0),
  do Hal.wr64 oPanics 0
     let mut n := 0
     for i in [:256] do
       if i != 0x55 && i != 0x44 then
         refused ⟨#[0x47, i.toUInt8, 0x58, 0x4E]⟩
         n := n + 1
     let _ ← prompt
     check "locked: every command that begins with G is refused, but for the PIN and the panic"
       (n == 254 && (← Hal.rd64 oReplies) == 254 && (← notRefused n) == 0 && (← Hal.rd64 oPanics) == 0),
  do Hal.wr64 oPanics 0
     longUpload; pass 600; usb right
     let ok ← prompt
     check "locked: 12 MiB behind a refused command are thrown away, and then the PIN opens"
       (ok && (← Hal.rd64 oReplies) == 2 && (← reply 0) == 5 && (← Hal.rd64 oPanics) == 0),
  do Hal.wr64 oPanics 0
     cable "GFX".toUTF8; pass 100; cable "XN".toUTF8; pass 300; refused "X".toUTF8
     refused ⟨#[0x47, 0x55, 2, 0x58, 0x4E]⟩
     cable "N".toUTF8
     let _ ← prompt
     check "locked: an upload that stops for a moment is still one upload, with one answer"
       ((← Hal.rd64 oReplies) == 3 && (← reply 0) == 5 && (← Hal.rd64 oPanics) == 0)
     check "and a PIN of a wrong length is thrown away with all that follows it"
       ((← reply 1) == 4 && (← reply 2) == 6),
  do Hal.wr64 oPanics 0
     longUpload; touch right
     let ok ← prompt
     check "locked: the PIN opens on the glass while an upload is still being thrown away"
       (ok && (← Hal.rd64 oRxLeft) > 0 && (← Hal.rd64 oPanics) == 0)
     for _ in [:20000] do
       if (← Hal.rd64 oRxLeft) > 0 then openTurn
     check "and the rest of it is no command for the open phone either"
       ((← Hal.rd64 oRxLeft) == 0 && (← Hal.rd64 oReplies) == 0 && (← Hal.rd64 oPanics) == 0)
     pass 600; openTurn; cable "V".toUTF8; openTurn
     check "which takes the next command after a pause"
       ((← Hal.rd64 oReplies) == 2 && (← reply 0) == 5 && (← reply 1) == 4)
]

@[export silo_el2_lean_trap]
def trap (_tf _esr _far : UInt64) : BaseIO Unit := pure ()

@[export silo_el2_lean_main]
def main (_fdtPa _runtimeBase : UInt64) : BaseIO Unit := do
  Stage2.initEl2MmuCaches true
  let _ ← Hal.markLeanReady
  let _ ← (ptInit 1).toBaseIO
  Console.init sc 0x09000000
  if (← Hal.rd64 oMark) != 0x50494E54455354 then
    Hal.memzero ctl 0x10000
    Hal.wr64 oMark 0x50494E54455354
  Hal.wr64 oClock 1000000
  Hal.wr64 oHead 0
  Hal.wr64 oTail 0
  Hal.wr64 oPhase 0
  Hal.wr64 oReplies 0
  Hal.wr64 oWrites 0
  Hal.wr64 oRxLeft 0
  -- In the order of `el2LeanMain`: without a signer nothing is saved, for a wallet could be lost
  CapBroker.initContext 0 0 sc false true
  (core% startSigner) sc false (pure (true, true, true))
  let i ← Hal.rd64 oStep
  let n := i.toNat
  match if n < steps.size then steps[n]?
    else if n < steps.size + moreSteps.size then moreSteps[n - steps.size]?
    else if n < steps.size + moreSteps.size + walletSteps.size then walletSteps[n - steps.size - moreSteps.size]?
    else cableSteps[n - steps.size - moreSteps.size - walletSteps.size]? with
  | some run =>
    Console.puts sc "  boot "; Console.putDec sc i; Console.println sc ""
    run
    let _ ← bump oStep 1
    reset
  | none =>
    Console.puts sc "PINCHECK DONE: "
    Console.putDec sc (← Hal.rd64 oChecks); Console.puts sc " checks, "
    Console.putDec sc (← Hal.rd64 oFails); Console.println sc " failed"
    Hal.psciOff

end PinTest
end SiloEl2
