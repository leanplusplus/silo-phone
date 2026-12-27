import SiloEl2.Btc.KeysTest
import SiloEl2.Btc.Screen

/-! # SiloEl2.Btc.ScreenTest: the vault's screen, on the sizes of the real panels

`Btc/ScreenProofs.lean` proves what is true of the pages there are. This tries that there are pages: every kind
of view, with the shortest and the longest addresses, amounts and block numbers, on the screen of the Pixel 10a
(QEMU's has the same size) and of the Pixel 9 Pro XL. Also that what must be refused is, that touches land where
the buttons are, that the letters can be told apart, and that `draw` and `wipe` do to memory what they say. -/

namespace SiloEl2.Btc
namespace ScreenTest

open Screen

def pixel10a : Size := ⟨1080, 2424⟩
def pixel9ProXL : Size := ⟨1344, 2992⟩

/-! ## Letters -/

def bitsIn (x : UInt64) : Nat → Nat
  | 0 => 0
  | n + 1 => (x &&& 1).toNat + bitsIn (x >>> 1) n

/-- In how many of the 64 points two characters differ. -/
def difference (a b : UInt8) : Nat := bitsIn (Oled.glyphWord a ^^^ Oled.glyphWord b) 64

def farFrom (c : UInt8) : Text → Bool
  | [] => true
  | d :: t => 4 ≤ difference c d && farFrom c t

def allDiffer : Text → Bool
  | [] => true
  | c :: t => farFrom c t && allDiffer t

/-- All 94 characters that are not a blank, from `!` to `~`. -/
def printable : Nat → UInt8 → Text
  | 0, _ => []
  | n + 1, c => c :: printable n (c + 1)

def noneEmpty : Text → Bool
  | [] => true
  | c :: t => Oled.glyphWord c != 0 && noneEmpty t

/-- Every character has a picture, and no two letters or digits have nearly the same one. -/
def lettersOk (_ : Unit) : Bool :=
  noneEmpty (printable 94 0x21) &&
  allDiffer (text "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")

/-! ## Numbers -/

def reads (t : Text) (s : String) : Bool := t == text s

def numbersOk (_ : Unit) : Bool :=
  reads (btcText 0) "0.00000000 BTC" && reads (satsText 0) "0 sats" &&
  reads (btcText 1) "0.00000001 BTC" && reads (satsText 1) "1 sats" &&
  reads (btcText 99999999) "0.99999999 BTC" && reads (satsText 999) "999 sats" &&
  reads (btcText 100000000) "1.00000000 BTC" && reads (satsText 1000) "1,000 sats" &&
  reads (btcText 2099999999999999) "20999999.99999999 BTC" &&
  reads (satsText 2100000000000000) "2,100,000,000,000,000 sats"

/-! ## Views that must have pages -/

def repeated (s : String) : Nat → String → String
  | 0, out => out
  | n + 1, out => repeated s n (out ++ s)

/-- `n` payments to the same address. -/
def payments (a : String) (sats : UInt64) : Nat → List Payment
  | 0 => []
  | n + 1 => ⟨a, sats⟩ :: payments a sats n

def payView (ps : List Payment) (change fee : UInt64) (lock : UInt32) (changeIndex : UInt32 := 0) : View :=
  .pay ⟨ps, change, changeIndex, fee, paid ps + change + fee, 200, lock⟩

/-- This many pages, on both screens. -/
def hasPages (v : View) (n : Nat) : Bool := pageCount v pixel10a == n && pageCount v pixel9ProXL == n

/-- One to four payments of this amount to this address, with everything that can be on the last page: change to the
last address there is, a high fee, and the largest block number. -/
def paymentsFit (a : String) (sats : UInt64) : Nat → Bool
  | 0 => true
  | n + 1 =>
    hasPages (payView (payments a sats (n + 1)) sats sats 499999999 0x7FFFFFFF) (n + 1) &&
    hasPages (payView (payments a sats (n + 1)) 0 1 0) (n + 1) && paymentsFit a sats n

def amountsFit (a : String) : List UInt64 → Bool
  | [] => true
  | x :: t => paymentsFit a x 4 && amountsFit a t

/-- Of each length an amount in BTC or in sats can have, up to all the coins. -/
def someAmounts (_ : Unit) : List UInt64 := [
  1, 99999, 999999, 99999999, 9999999999, 99999999999, 999999999999, 9999999999999, 99999999999999,
  999999999999999, 2100000000000000]

/-- Of every length up to that of the longest address, which is 62. -/
def lengthsFit : Nat → String → Bool
  | 0, _ => true
  | n + 1, a =>
    hasPages (payView (payments a 1000 1) 1000 1000 1 1000) 1 && hasPages (.erase a) 1 && hasPages (.restore 24 a) 1 &&
      lengthsFit n (a.push 'w')

/-- The longest words of the list have eight letters. -/
def longWords : Nat → List String
  | 0 => []
  | n + 1 => "mosquito" :: longWords n

def viewsFit (_ : Unit) : Bool :=
  let p2tr := repeated "mw" 31 ""
  amountsFit p2tr (someAmounts ()) && lengthsFit 62 "t" &&
  hasPages (payView [] 5000 200 0) 1 && hasPages (payView [] 1000000 20000 499999999 0x7FFFFFFF) 1 &&
  hasPages (.words (longWords 12) true) 1 && hasPages (.words (longWords 24) true) 1 &&
  hasPages (.words (longWords 12) false) 1 && hasPages (.words (longWords 24) false) 1

/-! ## Change that another wallet may not find -/

def saysLine (t : Text) : List Item → Bool
  | [] => false
  | .line l :: rest => l.text == t || saysLine t rest
  | .rule _ :: rest => saysLine t rest

/-- Whether the page of one payment with this change says that other wallets may not find it. -/
def saysFar (change : UInt64) (index : UInt32) : Bool :=
  match pageAt (payView (payments "tb1q" 1000 1) change 100 0 index) pixel10a 0 with
  | none => false
  | some p => saysLine (farText index) p.items && saysLine (text "Other wallets may not find") p.items

def farOk (_ : Unit) : Bool :=
  reads (farText 1000) "To your address number 1,000" &&
  reads (farText 0x7FFFFFFF) "To your address number 2,147,483,647" &&
  saysFar 1 1000 && saysFar 5000 0x7FFFFFFF && !saysFar 5000 999 && !saysFar 5000 0 && !saysFar 0 1000

/-! ## Views that must not -/

def noPages (v : View) : Bool := hasPages v 0

def refusedOk (_ : Unit) : Bool :=
  -- a character that has no glyph, a blank, nothing at all, more than there is room for
  noPages (.erase "tb1qé") && noPages (.erase "tb1q\n") && noPages (.erase "tb1q xyz") && noPages (.erase "") &&
  noPages (.restore 12 "tb1q\x7f") && noPages (.erase (repeated "tb1q" 200 "")) &&
  noPages (payView [⟨"tb1q", 1000⟩, ⟨"tb1qé", 1000⟩] 0 1 0) &&
  -- words that are none, or not 12 or 24 of them
  noPages (.words (longWords 11) true) && noPages (.words [] true) && noPages (.words (longWords 25) false) &&
  noPages (.words ("Zoo" :: longWords 11) true) && noPages (.words ("" :: longWords 11) true) &&
  noPages (.restore 13 "tb1q") &&
  -- a sum that does not add up, more payments than `check` allows, more coins than there are
  noPages (.pay ⟨[⟨"tb1q", 1000⟩], 500, 0, 100, 1601, 200, 0⟩) && noPages (payView (payments "tb1q" 1000 5) 0 1 0) &&
  noPages (payView (payments "tb1q" 2100000000000001 1) 0 1 0) &&
  -- a screen that is too small
  pageCount (.erase "tb1q") ⟨720, 1280⟩ == 0 && pageCount (.erase "tb1q") ⟨1080, 1200⟩ == 0

/-! ## Touches -/

def touchOk (v : View) (page x y : Nat) (b : Option Button) : Bool := buttonAt v pixel10a page x y == b

def touchesOk (_ : Unit) : Bool :=
  let one := payView (payments "tb1q" 1000 1) 0 100 0
  let three := payView (payments "tb1q" 1000 3) 0 100 0
  -- the corners of Approve, and one point outside of it on each side
  touchOk one 0 648 2100 (some .approve) && touchOk one 0 1007 2303 (some .approve) &&
  touchOk one 0 647 2200 none && touchOk one 0 1008 2200 none && touchOk one 0 800 2099 none &&
  touchOk one 0 800 2304 none &&
  -- Decline, the space between the two, and no Back or Next where there is one page
  touchOk one 0 72 2100 (some .decline) && touchOk one 0 431 2303 (some .decline) && touchOk one 0 432 2200 none &&
  touchOk one 0 200 1940 none && touchOk one 0 800 1940 none &&
  -- three pages: Approve only on the last
  touchOk three 0 800 2200 none && touchOk three 1 800 2200 none && touchOk three 2 800 2200 (some .approve) &&
  touchOk three 0 800 1940 (some .next) && touchOk three 1 800 1940 (some .next) && touchOk three 2 800 1940 none &&
  touchOk three 0 200 1940 none && touchOk three 1 200 1940 (some .back) && touchOk three 2 200 1940 (some .back) &&
  touchOk three 0 200 2200 (some .decline) && touchOk three 1 200 2200 (some .decline) &&
  touchOk three 2 200 2200 (some .decline) &&
  -- no such page, and a view that cannot be shown
  touchOk three 3 800 2200 none && touchOk (.erase "tb1qé") 0 200 2200 none

/-! ## Drawing

In a piece of QEMU's memory, with rows longer than what is visible, as a panel may have. -/

def memoryAt : UInt64 := 0x46800000
def rowBytes : UInt32 := 4416

/-- Whether all points of a letter at `x`, `y` are as they should be, looking at the middle of each. -/
partial def letterDrawn (fb : @& Hal.FbSurface) (x y scale : UInt32) (c : UInt8) (ink paper : UInt32) (i : UInt32) :
    BaseIO Bool := do
  if i == 64 then return true
  let point ← Oled.readPixel fb (x + (i &&& 7) * scale + scale / 2) (y + (i >>> 3) * scale + scale / 2)
  let on := (Oled.glyphWord c >>> (63 - i).toUInt64) &&& 1 == 1
  if point == (if on then ink else paper) then letterDrawn fb x y scale c ink paper (i + 1) else return false

partial def fillAll (pa last : UInt64) : BaseIO Unit := do
  if pa < last then
    Hal.wr64 pa 0x5EC2E7015EC2E701
    fillAll (pa + 8) last

/-- Whether all that is left is black: no colour anywhere, in the visible part or past it. -/
partial def allBlack (pa last : UInt64) : BaseIO Bool := do
  if pa < last then
    if (← Hal.rd64 pa) &&& 0x00FFFFFF00FFFFFF != 0 then return false
    allBlack (pa + 8) last
  else return true

def paintsOk (fb : @& Hal.FbSurface) : BaseIO Bool := do
  draw fb (payView (payments "tb1q" 1000 1) 0 100 0) 0
  -- the V of the title, the first letter of the address, the A of Approve, and an empty corner
  if !(← letterDrawn fb 72 44 8 86 night gold 0) then return false
  if !(← letterDrawn fb 80 596 6 116 white slate 0) then return false
  if !(← letterDrawn fb 688 2182 5 65 white green 0) then return false
  return (← Oled.readPixel fb 1079 2423) == night

/-- The wiped memory is filled first, so that a byte that `wipe` leaves is seen. A view that cannot be shown
leaves an empty screen. -/
def wipesOk (fb : @& Hal.FbSurface) : BaseIO Bool := do
  let last := memoryAt + rowBytes.toUInt64 * 2424
  fillAll memoryAt last
  wipe fb
  if !(← allBlack memoryAt last) then return false
  draw fb (.erase "tb1qé") 0
  let band ← Oled.readPixel fb 100 100
  let middle ← Oled.readPixel fb 800 2200
  wipe fb
  return band == night && middle == night

def drawingOk (_ : Unit) : BaseIO Bool := do
  let some fb := Hal.mintFbSurface? memoryAt 1080 2424 rowBytes (rowBytes.toUInt64 * 2424) | return false
  if !(← paintsOk fb) then return false
  wipesOk fb

end ScreenTest
open ScreenTest

def screenOk (scratchBase : UInt64) : BaseIO Bool := do
  let start ← Hal.timeMs
  let failed := firstFailure [("letters", lettersOk), ("numbers", numbersOk), ("views", viewsFit), ("far change", farOk),
    ("refusals", refusedOk), ("touches", touchesOk)]
  let failed ← match failed with
    | some name => pure (some name)
    | none => if ← drawingOk () then pure none else pure (some "drawing")
  match failed with
  | some name =>
    Console.puts scratchBase "QEMU BtcScreen   : FAIL "
    Console.println scratchBase name
    return false
  | none =>
    Console.puts scratchBase "QEMU BtcScreen   : PASS (letters, amounts, 1080x2424 and 1344x2992, touches, wipe) ms="
    Console.putDec scratchBase ((← Hal.timeMs) - start)
    Console.println scratchBase ""
    return true

end SiloEl2.Btc
