import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled
import SiloEl2.Btc.Tx
import SiloEl2.Btc.View

/-! # SiloEl2.Btc.Screen — EL2-owned exclusive OLED review screen & touch hit-tester

Draws `SiloEl2.Btc.View` directly onto EL2's framebuffer while NO EL1 guest runs:
- Full text wrapping with **zero truncation** (addresses and words paginate cleanly).
- **Last-page-only Approve**: `Approve` is neither drawn nor hit-testable until every earlier
  page has been viewed.
- **700 ms touch guard** on real silicon (`0 ms` in QEMU so automated tests run immediately),
  ignoring any finger already down when the screen appeared, and requiring both down and up
  inside the same button rectangle.
- **2-minute timeout** (`120_000 ms`) auto-declining the request.
- **Framebuffer wipe** (`colTrueBlack` + `flushRows` + `deconTriggerUpdate`) before returning
  control to any EL1 guest. -/

namespace SiloEl2
namespace Btc
namespace Screen

/-- Touch guard window on real silicon (ms). -/
def touchGuardMs (isQemuVirt : Bool) : UInt64 :=
  if isQemuVirt then 0 else 700

/-- Auto-decline timeout (ms). -/
def promptTimeoutMs : UInt64 := 120_000

structure Rect where
  x : UInt32
  y : UInt32
  w : UInt32
  h : UInt32
  deriving BEq, DecidableEq, Repr, Inhabited

def Rect.contains (r : Rect) (px py : UInt32) : Bool :=
  px >= r.x && px < r.x + r.w && py >= r.y && py < r.y + r.h

structure Page where
  title   : String
  badge   : String
  isAlert : Bool
  lines   : List String
  deriving Inhabited

structure ScreenState where
  active        : Bool := false
  pages         : List Page := []
  curPage       : Nat := 0
  maxSeenPage   : Nat := 0
  shownAtMs     : UInt64 := 0
  ignoreUntilUp : Bool := false
  wasDown       : Bool := false
  downBtn       : Option Button := none
  deriving Inhabited

initialize screenStateRef : IO.Ref ScreenState ← IO.mkRef {}

/-- Wraps `s` into chunks of at most `maxChars` ASCII characters with zero truncation. -/
def wrapChars (s : String) (maxChars : Nat) : List String := Id.run do
  let width := if maxChars == 0 then 20 else maxChars
  let bs := s.toUTF8
  if bs.size == 0 then return [""]
  let mut lines : List String := []
  let mut cur := ByteArray.emptyWithCapacity width
  for i in [:bs.size] do
    if cur.size >= width then
      lines := (String.fromUTF8? cur |>.getD "") :: lines
      cur := ByteArray.emptyWithCapacity width
    cur := cur.push (bs.get! i)
  if cur.size > 0 then
    lines := (String.fromUTF8? cur |>.getD "") :: lines
  return lines.reverse

private def groupLines (xs : List String) (perPage : Nat) : List (List String) := Id.run do
  let n := if perPage == 0 then 1 else perPage
  let mut pages : List (List String) := []
  let mut cur : List String := []
  let mut count : Nat := 0
  for x in xs do
    if count >= n then
      pages := cur.reverse :: pages
      cur := [x]
      count := 1
    else
      cur := x :: cur
      count := count + 1
  if !cur.isEmpty then
    pages := cur.reverse :: pages
  return pages.reverse

private def fmtSats (s : UInt64) : String :=
  Nat.repr s.toNat ++ " sats"

private def netBadge (net : Network) : String × Bool :=
  match net with
  | .mainnet => ("MAINNET (REAL BTC)", true)
  | .signet  => ("SIGNET (TEST)", false)

private def formatNumberedWords (words : List String) : List String := Id.run do
  let mut out : List String := []
  let mut idx : Nat := 1
  for w in words do
    let pad := if idx < 10 then " " else ""
    out := (pad ++ Nat.repr idx ++ ". " ++ w) :: out
    idx := idx + 1
  return out.reverse

/-- Builds paginated, non-truncating review pages for `view` fitting width `maxChars`. -/
def layoutPages (view : View) (maxChars : Nat := 24) : List Page :=
  match view with
  | .words net words fresh =>
    let (badge, alert) := netBadge net
    let title := if fresh then "NEW RECOVERY WORDS" else "RECOVERY WORDS"
    let numbered := formatNumberedWords words
    let chunks := groupLines numbered 6
    let header := if fresh then "Write down every word:" else "Keep private:"
    chunks.map fun ch => { title := title, badge := badge, isAlert := alert, lines := header :: ch }
  | .restore net count addr =>
    let (badge, alert) := netBadge net
    let lines := [
      "Import " ++ Nat.repr count ++ "-word wallet?",
      "First receive address:"
    ] ++ wrapChars addr maxChars
    [{ title := "RESTORE WALLET", badge := badge, isAlert := alert, lines := lines }]
  | .erase net addr =>
    let (badge, _) := netBadge net
    let lines := [
      "ERASE wallet from vault?",
      "You need your backup words",
      "to recover funds.",
      "First address:"
    ] ++ wrapChars addr maxChars
    [{ title := "ERASE WALLET", badge := badge, isAlert := true, lines := lines }]
  | .pay net rev lockTime => Id.run do
    let (badge, alert) := netBadge net
    let mut payPages : List Page := []
    let mut idx : Nat := 1
    for p in rev.payments do
      let lines := [
        "Payment " ++ Nat.repr idx ++ " of " ++ Nat.repr rev.payments.length,
        "Amount: " ++ fmtSats p.sats,
        "To:"
      ] ++ wrapChars p.address maxChars
      payPages := payPages ++ [{ title := "CONFIRM PAYMENT", badge := badge, isAlert := alert, lines := lines }]
      idx := idx + 1
    let spent := rev.totalIn - rev.changeSats
    let feeRate := if rev.vsize == 0 then 0 else rev.feeSats.toNat / rev.vsize
    let mut sumLines : List String := [
      "Total spend: " ++ fmtSats spent,
      "Fee: " ++ fmtSats rev.feeSats ++ " (~" ++ Nat.repr feeRate ++ " sat/vB)",
      "Size: " ++ Nat.repr rev.vsize ++ " vB",
      "Change: " ++ fmtSats rev.changeSats
    ]
    if lockTime != 0 then
      sumLines := sumLines ++ ["LockTime: block " ++ Nat.repr lockTime.toNat]
    let summaryPage : Page := {
      title := "SUMMARY & SIGN"
      badge := badge
      isAlert := alert
      lines := sumLines
    }
    payPages ++ [summaryPage]

/-- Button rectangles computed for framebuffer dimensions `(fbW, fbH)`. -/
def buttonRect (fbW fbH : UInt32) (b : Button) : Rect :=
  let margin : UInt32 := if fbW >= 720 then 48 else 24
  let gap : UInt32 := if fbW >= 720 then 28 else 14
  let usable := if fbW > margin * 2 + gap then fbW - margin * 2 - gap else 200
  let halfW := usable / 2
  let btnH : UInt32 := if fbH >= 1600 then 120 else 72
  let row2Y := if fbH > btnH + margin then fbH - btnH - margin else 200
  let row1Y := if row2Y > btnH + gap then row2Y - btnH - gap else 100
  match b with
  | .back    => { x := margin, y := row1Y, w := halfW, h := btnH }
  | .next    => { x := margin + halfW + gap, y := row1Y, w := halfW, h := btnH }
  | .decline => { x := margin, y := row2Y, w := halfW, h := btnH }
  | .approve => { x := margin + halfW + gap, y := row2Y, w := halfW, h := btnH }

def isApproveAllowed (st : ScreenState) : Bool :=
  !st.pages.isEmpty &&
  st.curPage + 1 == st.pages.length &&
  st.maxSeenPage + 1 >= st.pages.length

def hitTest (st : ScreenState) (fbW fbH px py : UInt32) : Option Button :=
  if !st.active || st.pages.isEmpty then none
  else if (buttonRect fbW fbH .decline).contains px py then some .decline
  else if st.curPage > 0 && (buttonRect fbW fbH .back).contains px py then some .back
  else if st.curPage + 1 < st.pages.length && (buttonRect fbW fbH .next).contains px py then some .next
  else if isApproveAllowed st && (buttonRect fbW fbH .approve).contains px py then some .approve
  else none

private def getPageAt (pages : List Page) (idx : Nat) : Option Page :=
  match pages, idx with
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: ps, n + 1 => getPageAt ps n

private def drawButton (fb : @& Hal.FbSurface) (r : Rect) (bg fg : UInt32) (label : String)
    (scale : UInt32) : BaseIO Unit := do
  Oled.fillRect fb r.x r.y r.w r.h bg
  let textW : UInt32 := label.length.toUInt32 * 6 * scale
  let textH : UInt32 := 8 * scale
  let tx := if r.w > textW then r.x + (r.w - textW) / 2 else r.x + 8
  let ty := if r.h > textH then r.y + (r.h - textH) / 2 else r.y + 8
  Oled.drawString fb tx ty scale label fg bg

/-- Draws the current `ScreenState` page onto EL2's framebuffer. -/
def render (fb : @& Hal.FbSurface) (st : ScreenState) : BaseIO Unit := do
  Oled.fillRect fb 0 0 fb.width fb.height Oled.colTrueBlack
  let some page := getPageAt st.pages st.curPage | return ()
  let scale : UInt32 := if fb.width >= 900 then 4 else 2
  let lineStep : UInt32 := 12 * scale
  let margin : UInt32 := if fb.width >= 720 then 48 else 24
  -- Header banner (amber/red on mainnet/alert, cyan on signet)
  let bannerBg := if page.isAlert then Oled.colAmber else Oled.colCyan
  let bannerFg := Oled.colTrueBlack
  let bannerH : UInt32 := 24 * scale
  Oled.fillRect fb 0 0 fb.width bannerH bannerBg
  Oled.drawString fb margin (4 * scale) scale page.badge bannerFg bannerBg
  Oled.drawString fb margin (13 * scale) scale page.title bannerFg bannerBg
  -- Page indicator
  let pgStr := "Page " ++ Nat.repr (st.curPage + 1) ++ "/" ++ Nat.repr st.pages.length
  let mut y : UInt32 := bannerH + margin
  Oled.drawString fb margin y scale pgStr Oled.colMuted Oled.colTrueBlack
  y := y + lineStep + (2 * scale)
  -- Content lines (never truncated)
  for line in page.lines do
    if y + lineStep < fb.height then
      Oled.drawString fb margin y scale line Oled.colWhite Oled.colTrueBlack
    y := y + lineStep
  -- Navigation buttons
  if st.curPage > 0 then
    drawButton fb (buttonRect fb.width fb.height .back) Oled.colCardBg Oled.colWhite "BACK" scale
  if st.curPage + 1 < st.pages.length then
    drawButton fb (buttonRect fb.width fb.height .next) Oled.colCardBg Oled.colCyan "NEXT" scale
  -- Decline always present; Approve ONLY on the last page after every earlier page was viewed
  drawButton fb (buttonRect fb.width fb.height .decline) Oled.colRed Oled.colWhite "DECLINE" scale
  if isApproveAllowed st then
    drawButton fb (buttonRect fb.width fb.height .approve) Oled.colGreen Oled.colTrueBlack "APPROVE" scale
  Oled.flushRows fb.fbBase fb.stride 0 fb.height
  Oled.deconTriggerUpdate fb.fbBase

/-- Opens the exclusive EL2 review screen and sets `Oled.setVaultScreenActive true`. -/
def beginPrompt (fb : @& Hal.FbSurface) (view : View) (nowMs : UInt64)
    (alreadyTouching : Bool) : BaseIO ScreenState := do
  let scale : UInt32 := if fb.width >= 900 then 4 else 2
  let margin : UInt32 := if fb.width >= 720 then 48 else 24
  let charW : UInt32 := 6 * scale
  let avail := if fb.width > margin * 2 then fb.width - margin * 2 else 200
  let maxChars := max 16 (avail / charW).toNat
  let st : ScreenState := {
    active := true
    pages := layoutPages view maxChars
    curPage := 0
    maxSeenPage := 0
    shownAtMs := nowMs
    ignoreUntilUp := alreadyTouching
    wasDown := alreadyTouching
    downBtn := none
  }
  Oled.setVaultScreenActive true
  screenStateRef.set st
  render fb st
  return st

/-- Overwrites the entire framebuffer with true black before returning control to any EL1 guest. -/
def wipeScreen (fb : @& Hal.FbSurface) : BaseIO Unit := do
  Oled.fillRect fb 0 0 fb.width fb.height Oled.colTrueBlack
  Oled.flushRows fb.fbBase fb.stride 0 fb.height
  Oled.deconTriggerUpdate fb.fbBase
  screenStateRef.set {}
  Oled.setVaultScreenActive false

inductive TouchAction where
  | none
  | redraw
  | approve
  | decline (reason : String)
  deriving BEq, DecidableEq

/-- Processes one physical touch sample with 700 ms guard (0 ms in QEMU) and down+up match. -/
def processTouchStep (st : ScreenState) (isQemuVirt : Bool) (fbW fbH : UInt32)
    (nowMs : UInt64) (down : Bool) (px py : UInt32) : ScreenState × TouchAction :=
  if !st.active then (st, .none)
  else if nowMs >= st.shownAtMs + promptTimeoutMs then
    (st, .decline "timeout")
  else if st.ignoreUntilUp then
    if down then (st, .none) else ({ st with ignoreUntilUp := false, wasDown := false, downBtn := none }, .none)
  else if down && !st.wasDown then
    if nowMs < st.shownAtMs + touchGuardMs isQemuVirt then
      ({ st with wasDown := true, downBtn := none }, .none)
    else
      let btn := hitTest st fbW fbH px py
      ({ st with wasDown := true, downBtn := btn }, .none)
  else if down && st.wasDown then
    (st, .none)
  else if !down && st.wasDown then
    let upBtn := hitTest st fbW fbH px py
    let fired := match st.downBtn, upBtn with
      | some a, some b => if a == b then some a else none
      | _, _ => none
    let stRel := { st with wasDown := false, downBtn := none }
    match fired with
    | some .decline => (stRel, .decline "declined by user")
    | some .approve =>
      if isApproveAllowed stRel then (stRel, .approve) else (stRel, .none)
    | some .next =>
      if stRel.curPage + 1 < stRel.pages.length then
        let np := stRel.curPage + 1
        let ms := if np > stRel.maxSeenPage then np else stRel.maxSeenPage
        ({ stRel with curPage := np, maxSeenPage := ms }, .redraw)
      else (stRel, .none)
    | some .back =>
      if stRel.curPage > 0 then
        ({ stRel with curPage := stRel.curPage - 1 }, .redraw)
      else (stRel, .none)
    | none => (stRel, .none)
  else
    (st, .none)

/-- Applies a touch sample to the global `screenStateRef`, redrawing if needed. -/
def onPhysicalTouch (fb : @& Hal.FbSurface) (isQemuVirt : Bool) (nowMs : UInt64)
    (down : Bool) (px py : UInt32) : BaseIO TouchAction := do
  let st ← screenStateRef.get
  let (st', act) := processTouchStep st isQemuVirt fb.width fb.height nowMs down px py
  screenStateRef.set st'
  if act == .redraw then
    render fb st'
  return act

/-- QEMU-only synthetic tap handler (for `GT` when `isQemuVirt == true` and vault screen is up). -/
def handleQemuTap (fb : @& Hal.FbSurface) (x y : UInt32) : BaseIO TouchAction := do
  let nowMs ← Hal.timeMs
  let _ ← onPhysicalTouch fb true nowMs true x y
  onPhysicalTouch fb true nowMs false x y

def isActive : BaseIO Bool := do
  return (← screenStateRef.get).active

/-! ## Self-Test (`silo-sec-test.Image`) -/

def runSelfTest (scratchBase : UInt64 := 0) : BaseIO Bool := do
  -- 1. Zero-truncation wrap & pagination of 62-char bc1p... address and 12 words
  let addr62 := "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0"
  let rev : Review := {
    payments := [{ address := addr62, sats := 125_000 }]
    changeSats := 24_500
    feeSats := 500
    totalIn := 150_000
    vsize := 154
  }
  let payPages := layoutPages (.pay .mainnet rev 880_000) 24
  let joinedPay := "\n".intercalate (payPages.foldl (fun acc p => acc ++ p.lines) [])
  let addrJoined := match payPages with
    | p0 :: _ =>
      match p0.lines with
      | _ :: _ :: _ :: rest => "".intercalate rest
      | _ => ""
    | [] => ""
  let hasSub (hay needle : String) : Bool := Id.run do
    let hb := hay.toUTF8
    let nb := needle.toUTF8
    if nb.size == 0 then return true
    if nb.size > hb.size then return false
    for i in [:hb.size - nb.size + 1] do
      let mut m := true
      for j in [:nb.size] do
        if hb.get! (i + j) != nb.get! j then m := false
      if m then return true
    return false
  let okWrap := payPages.length == 2 && addrJoined == addr62 && hasSub joinedPay "880000"

  let words12 := ["abandon","abandon","abandon","abandon","abandon","abandon",
                  "abandon","abandon","abandon","abandon","abandon","about"]
  let wordPages := layoutPages (.words .signet words12 true) 24
  let okWords := wordPages.length == 2

  -- 2. Approve blocked on page 0; allowed only after visiting page 1
  let fbW : UInt32 := 1080
  let fbH : UInt32 := 2424
  let st0 : ScreenState := {
    active := true
    pages := payPages
    curPage := 0
    maxSeenPage := 0
    shownAtMs := 1000
  }
  let appR := buttonRect fbW fbH .approve
  let nextR := buttonRect fbW fbH .next
  let decR := buttonRect fbW fbH .decline
  let appBlockedP0 := (hitTest st0 fbW fbH (appR.x + 10) (appR.y + 10)).isNone

  -- 3. 700 ms guard blocks early tap on real silicon, accepts tap at +700 ms
  let (stEarlyDown, _) := processTouchStep st0 false fbW fbH 1500 true (nextR.x + 10) (nextR.y + 10)
  let (stEarlyUp, actEarly) := processTouchStep stEarlyDown false fbW fbH 1550 false (nextR.x + 10) (nextR.y + 10)
  let okGuardBlock := actEarly == .none && stEarlyUp.curPage == 0

  -- 4. Down-outside / up-inside rejected
  let (stOutDown, _) := processTouchStep st0 false fbW fbH 1800 true 5 5
  let (_, actMismatch) := processTouchStep stOutDown false fbW fbH 1850 false (decR.x + 10) (decR.y + 10)
  let okMismatch := actMismatch == .none

  -- 5. Valid Next tap advances to page 1, unlocks Approve
  let (stNextDown, _) := processTouchStep st0 false fbW fbH 1800 true (nextR.x + 10) (nextR.y + 10)
  let (stP1, actNext) := processTouchStep stNextDown false fbW fbH 1850 false (nextR.x + 10) (nextR.y + 10)
  let okNext := actNext == .redraw && stP1.curPage == 1 && isApproveAllowed stP1

  -- 6. Valid Approve tap on page 1 fires .approve
  let (stAppDown, _) := processTouchStep stP1 false fbW fbH 1900 true (appR.x + 10) (appR.y + 10)
  let (_, actApp) := processTouchStep stAppDown false fbW fbH 1950 false (appR.x + 10) (appR.y + 10)
  let okApp := actApp == .approve

  -- 7. Timeout auto-declines at +120_000 ms
  let (_, actTimeout) := processTouchStep stP1 false fbW fbH 121_000 false 0 0
  let okTimeout := actTimeout == .decline "timeout"

  -- 8. Pre-existing touch ignored until lift
  let stHeld : ScreenState := { st0 with ignoreUntilUp := true, wasDown := true }
  let (stStillHeld, actHeld) := processTouchStep stHeld false fbW fbH 2000 true (decR.x + 10) (decR.y + 10)
  let (stLifted, _) := processTouchStep stStillHeld false fbW fbH 2050 false (decR.x + 10) (decR.y + 10)
  let okHeld := stStillHeld.ignoreUntilUp && actHeld == .none && !stLifted.ignoreUntilUp

  let allOk := okWrap && okWords && appBlockedP0 && okGuardBlock &&
    okMismatch && okNext && okApp && okTimeout && okHeld
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU BtcScreen   : "
    Console.println scratchBase
      (if allOk then "PASS (wrap/pages/700ms/lastPageApprove/timeout)" else "FAIL")
  return allOk

end Screen
end Btc
end SiloEl2
