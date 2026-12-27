import SiloEl2.Btc.View
import SiloEl2.Oled

/-! # The vault's own screen

What a person sees before the vault does something with their coins, and which button a touch is on.

The layout is a function from the `View` and the size of the screen to pages, and a page is a list of texts and
rectangles. `draw` paints that page and `buttonAt` looks the touch up in that same page, so the two cannot
disagree. Before a page is used it is measured (`fits`): each text lies inside the screen, every character has a
glyph, no two things overlap. If one page of a view does not pass, or the numbers in the view do not add up, the
view has no pages at all: `pageCount` is 0 and the request has to fail. So nothing is ever cut, covered or left
out in silence, whatever the view and whatever the screen. `Btc/ScreenProofs.lean` says this in theorems, and
that the pages of a payment hold every address, every amount, the fee and the total.

The title stands in the top band of the screen (`Oled.trustedTopY`), which EL2 never lets an app draw on. An app
can imitate all the rest of this screen, but not the word "Vault" up there.

The code does not know how round the corners of the panel are or where its camera hole is. The title keeps away
from the corners and from the middle of the top edge; everything else is below the band and in a middle column. -/

namespace SiloEl2.Btc.Screen

/-! ## Texts

A text is its bytes, because the font is one picture for each byte. -/

abbrev Text := List UInt8

def text (s : String) : Text := Tx.bytes s.toUTF8

/-- The last `k` digits of `n`, written before `rest`. -/
def digits : (k : Nat) → (n : UInt64) → (rest : Text) → Text
  | 0, _, rest => rest
  | k + 1, n, rest => digits k (n / 10) ((48 + n % 10).toUInt8 :: rest)

/-- Without the zeros in front, but never without any digit. -/
def trim : Text → Text
  | [] => []
  | [d] => [d]
  | d :: e :: t => if d == 48 then trim (e :: t) else d :: e :: t

/-- A comma before each group of three digits. -/
def commas : Text → Text
  | [] => []
  | d :: t => if t.length % 3 == 0 && t.length != 0 then d :: 44 :: commas t else d :: commas t

def number (n : UInt64) : Text := trim (digits 20 n [])

def satsText (sats : UInt64) : Text := commas (number sats) ++ text " sats"

/-- With all 8 decimals: a coin is 100 million sats. -/
def btcText (sats : UInt64) : Text :=
  trim (digits 12 (sats / 100000000) []) ++ (46 :: digits 8 sats []) ++ text " BTC"

/-! ## What a page is made of -/

structure Size where
  width : Nat
  height : Nat

structure Rect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat

/-- One line of text on a strip of `paper` that is `pad` wider than the letters on every side. `x` and `y` are
the corner of the strip. A letter is `8 * scale` high and wide. -/
structure Line where
  x : Nat
  y : Nat
  scale : Nat
  text : Text
  ink : UInt32
  paper : UInt32
  pad : Nat := 0

def Line.rect (l : Line) : Rect :=
  ⟨l.x, l.y, 8 * l.scale * l.text.length + 2 * l.pad, 8 * l.scale + 2 * l.pad⟩

inductive Item where
  | line (l : Line)
  /-- A thin line between two parts of the page. -/
  | rule (r : Rect)

def Item.rect : Item → Rect
  | .line l => l.rect
  | .rule r => r

/-- A button as it is drawn. The whole of `rect` is what can be touched. -/
structure Key where
  button : Button
  rect : Rect
  label : Text
  paper : UInt32

structure Page where
  /-- Texts in the band at the top. -/
  band : List Line
  /-- All that is below it, apart from the buttons. -/
  items : List Item
  keys : List Key

/-! ## Colours -/

def night : UInt32 := 0xFF0B0E14
/-- The colour of the band. -/
def gold  : UInt32 := 0xFFF2B84B
def white : UInt32 := 0xFFF8FAFC
def grey  : UInt32 := 0xFFA3B1C6
/-- Behind the parts of an address to look at first, and for the thin lines. -/
def slate : UInt32 := 0xFF334155
def green : UInt32 := 0xFF15803D
def red   : UInt32 := 0xFFB91C1C

/-! ## Blocks

A page is written from top to bottom as blocks: a height, and what is in it once its top is known. -/

structure Block where
  height : Nat
  items : Nat → List Item

def stack (y : Nat) : List Block → List Item
  | [] => []
  | b :: t => b.items y ++ stack (y + b.height) t

/-- All is in a column in the middle, this wide: four groups of an address at the size they are best read. -/
def column : Nat := 936

def left (z : Size) : Nat := (z.width - column) / 2

/-- The largest size up to `most` at which the text is no wider than `room`. -/
def fit (most room : Nat) (t : Text) : Nat := min most (room / (8 * t.length))

def gap (h : Nat) : Block := ⟨h, fun _ => []⟩

def rule (z : Size) : Block := ⟨52, fun y => [.rule ⟨left z, y + 24, column, 4⟩]⟩

def sayLines (x scale : Nat) (ink : UInt32) (y : Nat) : List String → List Item
  | [] => []
  | s :: t => .line { x, y, scale, text := text s, ink, paper := night } :: sayLines x scale ink (y + 11 * scale) t

/-- Lines of plain text. At scale 4 there is room for 29 letters. -/
def say (z : Size) (scale : Nat) (ink : UInt32) (lines : List String) : Block :=
  ⟨11 * scale * lines.length, fun y => sayLines (left z) scale ink y lines⟩

def heading (z : Size) (t : Text) : Block :=
  ⟨96, fun y => [.line { x := left z, y, scale := fit 6 column t, text := t, ink := white, paper := night }]⟩

/-- A line that has to be noticed, on a strip of its own colour. -/
def notice (z : Size) (ink paper : UInt32) (t : Text) : Block :=
  ⟨84, fun y => [.line { x := left z, y, scale := fit 4 (column - 32) t, text := t, ink, paper, pad := 16 }]⟩

/-! ## An address

Whole, in groups of four, four groups to a row. The first two and the last two groups stand out: they are what
most people compare. Two, because the first group of nearly every address is the same, and the last one can be
shorter than four. -/

def groups : Text → List Text
  | a :: b :: c :: d :: t => [a, b, c, d] :: groups t
  | [] => []
  | rest => [rest]

def standsOut (i count : Nat) : Bool := i < 2 || count ≤ i + 2

def placeGroups (z : Size) (y count i : Nat) : List Text → List Item
  | [] => []
  | g :: t =>
    .line {
      x := left z + 240 * (i % 4), y := y + 80 * (i / 4), scale := 6, text := g, pad := 8
      ink := if standsOut i count then white else grey
      paper := if standsOut i count then slate else night } :: placeGroups z y count (i + 1) t

def address (z : Size) (a : Text) : Block :=
  let gs := groups a
  ⟨80 * ((gs.length + 3) / 4), fun y => placeGroups z y gs.length 0 gs⟩

/-! ## Amounts -/

/-- The amount of one payment: large, and with the name of the network. -/
def amount (z : Size) (sats : UInt64) : Block :=
  let btc := btcText sats
  let small := satsText sats ++ text ", signet"
  ⟨128, fun y => [
    .line { x := left z, y, scale := fit 6 column btc, text := btc, ink := white, paper := night },
    .line { x := left z, y := y + 68, scale := fit 4 column small, text := small, ink := grey, paper := night }]⟩

/-- A row of the sum: its name on the left, and on the right the amount in BTC and under it in sats. -/
def row (z : Size) (name : String) (sats : UInt64) : Block :=
  let label := text name
  let btc := btcText sats
  let small := satsText sats
  let s := fit 4 (column - 32 * (label.length + 1)) btc
  let right := left z + column
  ⟨116, fun y => [
    .line { x := left z, y, scale := 4, text := label, ink := grey, paper := night },
    .line { x := right - 8 * s * btc.length, y, scale := s, text := btc, ink := white, paper := night },
    .line { x := right - 8 * s * small.length, y := y + 44, scale := s, text := small, ink := grey, paper := night }]⟩

/-! ## The payment

One payment to a page. The last page has the sum as well, and if there is only one payment that is the only
page. -/

/-- What all payments send together. -/
def paid : List Payment → UInt64
  | [] => 0
  | p :: t => p.sats + paid t

/-- What the wallet has less of afterwards. -/
def leaving (r : Review) : UInt64 := paid r.payments + r.feeSats

/-- A fee to warn about: above 10,000 sats and above a tenth of what is sent. -/
def feeIsHigh (r : Review) : Bool := r.feeSats > 10000 && r.feeSats * 10 > paid r.payments

def payment (z : Size) (p : Payment) : List Block := [
  amount z p.sats, gap 36,
  say z 4 grey ["To this address"], gap 8,
  address z (text p.address)]

/-- Another wallet that is given the recovery words stops looking after some unused addresses, usually 20, so it may not
find change that went to one of these. From 20 to 999 that can happen too, but there it is said in `DESIGN.md` only: the
number alone does not tell whether the addresses before it were used. -/
def changeIsFar (r : Review) : Bool := r.changeSats != 0 && r.changeIndex >= 1000

def farText (index : UInt32) : Text := text "To your address number " ++ commas (number index.toUInt64)

def changeRow (z : Size) (r : Review) : List Block :=
  (if r.changeSats == 0 then [] else [row z "Back to you" r.changeSats]) ++
  (if changeIsFar r then [
    notice z night gold (farText r.changeIndex),
    say z 4 grey ["Other wallets may not find", "it from your recovery words."]] else [])

def warnings (z : Size) (r : Review) : List Block :=
  (if feeIsHigh r then [gap 8, notice z white red (text "High fee: over 10% of amount")] else []) ++
  (if r.lockTime == 0 then [] else [
    gap 8, notice z night gold (text "Not before block " ++ commas (number r.lockTime.toUInt64)),
    say z 4 grey ["It cannot arrive before that."]])

def sum (z : Size) (r : Review) : List Block :=
  let total := if r.payments.length ≤ 1 then "Leaves your wallet" else "Leaves your wallet, in all"
  [rule z, row z "Fee" r.feeSats] ++ changeRow z r ++
    (rule z :: say z 4 grey [total] :: gap 8 :: amount z (leaving r) :: warnings z r)

/-- The heading of payment `i` of `n`. -/
def payTitle (i n : Nat) : Text :=
  if n == 1 then text "Send bitcoin?"
  else text "Payment " ++ number i.toUInt64 ++ text " of " ++ number n.toUInt64

def payBodies (z : Size) (r : Review) (i : Nat) : List Payment → List (List Block)
  | [] => []
  | [p] => [heading z (payTitle i r.payments.length) :: (payment z p ++ sum z r)]
  | p :: q :: t => (heading z (payTitle i r.payments.length) :: payment z p) :: payBodies z r (i + 1) (q :: t)

/-- Coins that only move inside the wallet: there is no payment to show, but there is a fee. -/
def ownMove (z : Size) (r : Review) : List Block :=
  heading z (text "Move your coins?") ::
    say z 4 grey ["All of it stays in your", "wallet. Only the fee is paid."] :: sum z r

/-! ## The words

In two columns, read down the left one first. -/

def placeWords (z : Size) (y rows pitch i : Nat) : List String → List Item
  | [] => []
  | w :: t =>
    let x := left z + 480 * (i / rows)
    let y' := y + pitch * (i % rows)
    let n := number (i + 1).toUInt64
    .line { x := x + 32 * (2 - n.length), y := y' + 4, scale := 4, text := n, ink := gold, paper := night } ::
      .line { x := x + 96, y := y', scale := 5, text := text w, ink := white, paper := night } ::
      placeWords z y rows pitch (i + 1) t

def wordTable (z : Size) (words : List String) : Block :=
  let rows := words.length / 2
  let pitch := if rows ≤ 6 then 128 else 92
  ⟨pitch * rows, fun y => placeWords z y rows pitch 0 words⟩

def wordsBody (z : Size) (words : List String) (fresh : Bool) : List Block :=
  if fresh then [
    heading z (text "Your recovery words"),
    say z 4 grey ["Write them on paper, in this", "order. Anyone who has them", "can take your coins."],
    gap 40, wordTable z words, gap 24,
    say z 4 grey ["If this phone is lost, only", "these words bring the coins", "back. Press Saved when they",
      "are all on paper."]]
  else [
    heading z (text "Your recovery words"),
    say z 4 grey ["Keep them secret. Anyone who", "has them can take your coins."],
    gap 40, wordTable z words]

/-! ## Taking over a wallet, and forgetting one -/

def restoreBody (z : Size) (count : Nat) (a : String) : List Block := [
  heading z (text "Restore a wallet?"),
  notice z night gold (text "You typed " ++ number count.toUInt64 ++ text " recovery words"), gap 8,
  say z 4 grey ["The vault will keep them and", "sign with them from now on."], gap 36,
  say z 4 grey ["The first address of this", "wallet is"], gap 8,
  address z (text a), gap 28,
  say z 4 grey ["Decline if you did not type", "those words just now."]]

def eraseBody (z : Size) (a : String) : List Block := [
  heading z (text "Erase this wallet?"),
  notice z white red (text "This cannot be undone"), gap 8,
  say z 4 white ["Without its recovery words on", "paper, the coins are gone.", "Nobody can bring them back."], gap 36,
  say z 4 grey ["The first address of this", "wallet is"], gap 8,
  address z (text a), gap 28,
  say z 4 grey ["The phone will forget the", "words and the keys."]]

/-- What is on each page. -/
def bodies (z : Size) : View → List (List Block)
  | .words ws fresh => [wordsBody z ws fresh]
  | .restore count a => [restoreBody z count a]
  | .erase a => [eraseBody z a]
  | .pay r => match r.payments with
    | [] => [ownMove z r]
    | ps => payBodies z r 1 ps

/-! ## Buttons

Decline is always at the bottom left and Approve at the bottom right, 216 points apart (13 mm on the Pixel 10a).
Back and Next are in a row of their own above them, so that a second tap on Next cannot be one on Approve. -/

def keyWidth : Nat := 360

def declineRect (z : Size) : Rect := ⟨left z, z.height - 324, keyWidth, 204⟩
def approveRect (z : Size) : Rect := ⟨left z + (column - keyWidth), z.height - 324, keyWidth, 204⟩
def backRect    (z : Size) : Rect := ⟨left z, z.height - 552, keyWidth, 148⟩
def nextRect    (z : Size) : Rect := ⟨left z + (column - keyWidth), z.height - 552, keyWidth, 148⟩

def declineKey (z : Size) (v : View) : Key :=
  let label := match v with | .words _ _ => "Cancel" | _ => "Decline"
  ⟨.decline, declineRect z, text label, slate⟩

def approveKey (z : Size) : View → Key
  | .words _ fresh => ⟨.approve, approveRect z, text (if fresh then "Saved" else "Done"), green⟩
  | .restore _ _ => ⟨.approve, approveRect z, text "Restore", green⟩
  | .erase _ => ⟨.approve, approveRect z, text "Erase", red⟩
  | .pay _ => ⟨.approve, approveRect z, text "Approve", green⟩

def backKey (z : Size) : Key := ⟨.back, backRect z, text "Back", slate⟩
def nextKey (z : Size) : Key := ⟨.next, nextRect z, text "Next", slate⟩

/-! ## Pages -/

def bandHeight : Nat := 152

def title (z : Size) : Line :=
  { x := left z, y := 44, scale := 8, text := text "Vault", ink := night, paper := gold }

/-- Which page this is, on the right of the band; nothing if there is only one. -/
def pageMark (z : Size) (i n : Nat) : List Line :=
  if n == 1 then [] else
    let t := text "Page " ++ number i.toUInt64 ++ text " of " ++ number n.toUInt64
    [{ x := left z + column - 32 * t.length, y := 60, scale := 4, text := t, ink := night, paper := gold }]

/-- The first line of every page. -/
def whoAsks (z : Size) : Block := say z 4 gold ["The vault asks, not the app."]

def itemsOf (z : Size) (body : List Block) : List Item :=
  stack (bandHeight + 40) (whoAsks z :: gap 40 :: body)

/-- Page `i` of `n` and the ones after it. Only the last one has Approve. -/
def makePages (z : Size) (v : View) (i n : Nat) : List (List Block) → List Page
  | [] => []
  | [body] => [{
      band := title z :: pageMark z i n
      items := itemsOf z body
      keys := declineKey z v :: approveKey z v :: (if i == 1 then [] else [backKey z]) }]
  | body :: next :: t => {
      band := title z :: pageMark z i n
      items := itemsOf z body
      keys := declineKey z v :: nextKey z :: (if i == 1 then [] else [backKey z]) } ::
    makePages z v (i + 1) n (next :: t)

/-! ## Measuring a page -/

def Rect.right (r : Rect) : Nat := r.x + r.w
def Rect.bottom (r : Rect) : Nat := r.y + r.h

def inside (inner outer : Rect) : Bool :=
  outer.x ≤ inner.x && inner.right ≤ outer.right && outer.y ≤ inner.y && inner.bottom ≤ outer.bottom

/-- No point in common. -/
def apart (a b : Rect) : Bool :=
  a.right ≤ b.x || b.right ≤ a.x || a.bottom ≤ b.y || b.bottom ≤ a.y

def apartFrom (r : Rect) : List Rect → Bool
  | [] => true
  | a :: t => apart r a && apartFrom r t

def allApart : List Rect → Bool
  | [] => true
  | r :: t => apartFrom r t && allApart t

/-- The font has a picture for it. -/
def hasGlyph (c : UInt8) : Bool := 0x20 ≤ c && c ≤ 0x7E

def allGlyphs : Text → Bool
  | [] => true
  | c :: t => hasGlyph c && allGlyphs t

/-- Can be read: the font has every character, large enough, in another colour than what is behind it. -/
def readable (l : Line) : Bool := allGlyphs l.text && 3 ≤ l.scale && l.ink != l.paper

def labelLine (k : Key) : Line :=
  { x := k.rect.x + (k.rect.w - 40 * k.label.length) / 2, y := k.rect.y + (k.rect.h - 40) / 2
    scale := 5, text := k.label, ink := white, paper := k.paper }

def lineFits (l : Line) (area : Rect) : Bool := readable l && inside l.rect area

def bandFits (area : Rect) : List Line → Bool
  | [] => true
  | l :: t => lineFits l area && bandFits area t

def itemsFit (area : Rect) : List Item → Bool
  | [] => true
  | .line l :: t => lineFits l area && itemsFit area t
  | .rule r :: t => inside r area && itemsFit area t

def keysFit (area : Rect) : List Key → Bool
  | [] => true
  | k :: t => lineFits (labelLine k) k.rect && inside k.rect area && keysFit area t

def bandRects : List Line → List Rect
  | [] => []
  | l :: t => l.rect :: bandRects t

def keyRects : List Key → List Rect
  | [] => []
  | k :: t => k.rect :: keyRects t

/-- What is below the band: buttons first, then the rest. -/
def itemRects (keys : List Rect) : List Item → List Rect
  | [] => keys
  | i :: t => i.rect :: itemRects keys t

def bandArea (z : Size) : Rect := ⟨0, 0, z.width, bandHeight⟩
def pageArea (z : Size) : Rect := ⟨0, bandHeight, z.width, z.height - bandHeight⟩

def fits (z : Size) (p : Page) : Bool :=
  bandHeight ≤ z.height && bandFits (bandArea z) p.band && allApart (bandRects p.band) &&
  itemsFit (pageArea z) p.items && keysFit (pageArea z) p.keys &&
  allApart (itemRects (keyRects p.keys) p.items)

def allFit (z : Size) : List Page → Bool
  | [] => true
  | p :: t => fits z p && allFit z t

/-! ## Checking what is to be shown

`check` never makes a review that fails here. It is looked at again because this screen is the last thing between
a mistake and a signature. -/

/-- Something to see, and no blank: a space inside an address would look like the gap between two groups. -/
def solid : Text → Bool
  | [] => true
  | c :: t => c != 0x20 && hasGlyph c && solid t

def addressOk (a : String) : Bool := !(text a).isEmpty && solid (text a)

def allLetters : Text → Bool
  | [] => true
  | c :: t => 97 ≤ c && c ≤ 122 && allLetters t

def wordsOk : List String → Bool
  | [] => true
  | w :: t => !(text w).isEmpty && allLetters (text w) && wordsOk t

def paymentsOk : List Payment → Bool
  | [] => true
  | p :: t => addressOk p.address && p.sats ≤ Tx.maxSats && paymentsOk t

/-- The amounts are bounded before they are added, so the additions do not wrap. -/
def sound : View → Bool
  | .words ws _ => (ws.length == 12 || ws.length == 24) && wordsOk ws
  | .restore count a => (count == 12 || count == 24) && addressOk a
  | .erase a => addressOk a
  | .pay r =>
    r.payments.length ≤ 4 && paymentsOk r.payments && r.feeSats ≤ Tx.maxSats && r.changeSats ≤ Tx.maxSats &&
      leaving r + r.changeSats == r.totalIn

/-- The pages of a view, or none if it cannot be shown whole and as it is. -/
def pages (v : View) (z : Size) : List Page :=
  if sound v then
    let bs := bodies z v
    let ps := makePages z v 1 bs.length bs
    if allFit z ps then ps else []
  else []

def nth : List Page → Nat → Option Page
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: t, i + 1 => nth t i

/-- The first page is page 0. -/
def pageAt (v : View) (z : Size) (page : Nat) : Option Page := nth (pages v z) page

/-! ## What the signer uses -/

/-- How many pages there are. 0: this cannot be shown, so it must not be approved. -/
def pageCount (v : View) (z : Size) : Nat := (pages v z).length

def Rect.holds (r : Rect) (x y : Nat) : Bool := r.x ≤ x && x < r.right && r.y ≤ y && y < r.bottom

def keyAt (x y : Nat) : List Key → Option Button
  | [] => none
  | k :: t => if k.rect.holds x y then some k.button else keyAt x y t

/-- The button at a point of the screen, if there is one. -/
def buttonAt (v : View) (z : Size) (page x y : Nat) : Option Button :=
  match pageAt v z page with
  | none => none
  | some p => keyAt x y p.keys

/-! ## Drawing -/

def sizeOf (fb : @& Hal.FbSurface) : Size := ⟨fb.width.toNat, fb.height.toNat⟩

def fill (fb : @& Hal.FbSurface) (r : Rect) (colour : UInt32) : BaseIO Unit :=
  Oled.fillRect fb r.x.toUInt32 r.y.toUInt32 r.w.toUInt32 r.h.toUInt32 colour

def drawText (fb : @& Hal.FbSurface) (x y scale ink paper : UInt32) : Text → BaseIO Unit
  | [] => pure ()
  | c :: t => do
    Oled.drawCharScaled fb x y scale c ink paper
    drawText fb (x + 8 * scale) y scale ink paper t

def drawLine (fb : @& Hal.FbSurface) (l : Line) : BaseIO Unit := do
  fill fb l.rect l.paper
  drawText fb (l.x + l.pad).toUInt32 (l.y + l.pad).toUInt32 l.scale.toUInt32 l.ink l.paper l.text

def drawBand (fb : @& Hal.FbSurface) : List Line → BaseIO Unit
  | [] => pure ()
  | l :: t => do drawLine fb l; drawBand fb t

def drawItems (fb : @& Hal.FbSurface) : List Item → BaseIO Unit
  | [] => pure ()
  | .line l :: t => do drawLine fb l; drawItems fb t
  | .rule r :: t => do fill fb r slate; drawItems fb t

/-- A button has its corners cut, as the letters have. -/
def drawKeys (fb : @& Hal.FbSurface) : List Key → BaseIO Unit
  | [] => pure ()
  | k :: t => do
    let r := k.rect
    fill fb ⟨r.x + 10, r.y, r.w - 20, r.h⟩ k.paper
    fill fb ⟨r.x, r.y + 10, r.w, r.h - 20⟩ k.paper
    drawLine fb (labelLine k)
    drawKeys fb t

/-- Paints one page over the whole screen. If there is no such page the screen is left empty. -/
def draw (fb : @& Hal.FbSurface) (v : View) (page : Nat) : BaseIO Unit := do
  let z := sizeOf fb
  Oled.fillRect fb 0 0 fb.width fb.height night
  match pageAt v z page with
  | none => pure ()
  | some p =>
    fill fb (bandArea z) gold
    drawBand fb p.band
    drawItems fb p.items
    drawKeys fb p.keys
  Oled.flushRows fb.fbBase fb.stride 0 fb.height

/-- Overwrites the surface: every row, with the bytes past the visible ones, and out of the cache to the memory
an app could read. The panel shows black. -/
def wipe (fb : @& Hal.FbSurface) : BaseIO Unit := do
  if fb.fbBase == 0 then return ()
  Hal.memzero fb.fbBase (fb.stride.toUInt64 * fb.height.toUInt64)
  Oled.fillRect fb 0 0 fb.width fb.height Oled.colTrueBlack
  Oled.flushRows fb.fbBase fb.stride 0 fb.height

end SiloEl2.Btc.Screen
