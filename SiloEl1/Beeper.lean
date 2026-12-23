import SiloEl1.Hal
import SiloEl1.Fb
import SiloEl1.SelfTest

/-! Pure Lean 4 Zero-C Silo Beeper App (`dev.silo.beeper` -> `beeper_el1.img`, tag `BEEPER01`).
    Supports View 0 (Inbox + Conversations), View 1 (Thread + Reply Keyboard), and View 2 (Compose New SMS/Chat). -/

namespace SiloEl1
namespace Beeper

private def stateMagic     : UInt64 := 0x4245455030303031 -- "BEEP0001"
private def beeperShmOff   : UInt64 := 0x2000
private def beeperShmMagic : UInt32 := 0x42454550 -- "BEEP"
private def beeperReqOff   : UInt64 := 0x3800

-- Local UI actions
private def actOpenChat      : UInt64 := 1301 -- arg = chat index 0..5
private def actOpenCompose   : UInt64 := 1302
private def actFocusRecip    : UInt64 := 1303
private def actFocusBody     : UInt64 := 1304

-- Persistent state byte offsets relative to `appStatePa`
private def offView         : UInt64 := 8
private def offSelIdx       : UInt64 := 9
private def offKbdMode      : UInt64 := 10
private def offMsgLen       : UInt64 := 11
private def offRecipLen     : UInt64 := 12
private def offComposeField : UInt64 := 13
private def offMsg          : UInt64 := 16
private def offRecip        : UInt64 := 160

private def ensureInit (stPa : UInt64) : BaseIO Unit := do
  if (← Hal.rd64 stPa) != stateMagic then
    Hal.zeroize stPa 224
    Hal.wr64 stPa stateMagic

private def submitReply (sharedBase stPa : UInt64) : BaseIO (Option UInt64) := do
  let ml0 ← Hal.rd8 (stPa + offMsgLen)
  if ml0 == 0 then return none
  let ml : UInt64 := if ml0 > 120 then 120 else ml0.toUInt64
  let sel ← Hal.rd8 (stPa + offSelIdx)
  let br := sharedBase + beeperReqOff
  Hal.wr8 br sel
  Hal.wr8 (br + 1) ml.toUInt8
  Hal.wr8 (br + 2) 0
  Hal.wr8 (br + 3) 0
  Hal.zeroize (br + 4) 176
  Hal.copyMem (br + 4) (stPa + offMsg) ml
  Hal.dmb
  Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
  return some sel.toUInt64

private def submitNewChat (sharedBase stPa : UInt64) : BaseIO Bool := do
  let ml0 ← Hal.rd8 (stPa + offMsgLen)
  let rl0 ← Hal.rd8 (stPa + offRecipLen)
  if ml0 == 0 || rl0 == 0 then return false
  let ml : UInt64 := if ml0 > 120 then 120 else ml0.toUInt64
  let rl : UInt64 := if rl0 > 48 then 48 else rl0.toUInt64
  let br := sharedBase + beeperReqOff
  Hal.wr8 br 0
  Hal.wr8 (br + 1) ml.toUInt8
  Hal.wr8 (br + 2) rl.toUInt8
  Hal.wr8 (br + 3) 1
  Hal.zeroize (br + 4) 176
  Hal.copyMem (br + 4) (stPa + offMsg) ml
  Hal.copyMem (br + 132) (stPa + offRecip) rl
  Hal.dmb
  Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
  Hal.clearByteBuf (stPa + offRecip) (stPa + offRecipLen) 49
  Hal.wr8 (stPa + offView) 0
  return true

private def fmtChatBtnLabel (idx : Nat) (chPa : UInt64) : BaseIO String := do
  let titleLen ← Hal.rd8 (chPa + 157)
  let netLen ← Hal.rd8 (chPa + 158)
  let unread ← Hal.rd8 (chPa + 159)
  let title ← if titleLen > 0 then Hal.readFixedAscii (chPa + 48) 32 else pure "Chat"
  let net ← if netLen > 0 then Hal.readFixedAscii (chPa + 84) 10 else pure ""
  let s0 := Nat.repr (idx + 1) ++ ". " ++ title
  let s1 := if netLen > 0 then s0 ++ " [" ++ net ++ "]" else s0
  return if unread > 0 then s1 ++ " (" ++ Nat.repr unread.toNat ++ ")" else s1

private def renderCompose (s : Fb.Surface) : BaseIO Unit := do
  let stPa := s.appStatePa
  let kbdMode ← Hal.rd8 (stPa + offKbdMode)
  let msgLen ← Hal.rd8 (stPa + offMsgLen)
  let recipLen ← Hal.rd8 (stPa + offRecipLen)
  let field ← Hal.rd8 (stPa + offComposeField)
  let toRaw ← Hal.readLenAscii (stPa + offRecip) recipLen.toUInt64 48
  let toDisp := if recipLen == 0 then "" else if field == 0 then toRaw ++ "_" else toRaw
  let bodyRaw ← Hal.readLenAscii (stPa + offMsg) msgLen.toUInt64 120
  let bodyDisp := if msgLen == 0 then "" else if field == 1 then bodyRaw ++ "_" else bodyRaw
  let canSend := recipLen > 0 && msgLen > 0

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let btnPad : UInt64 := 24
  let innerW : UInt64 := cardW - btnPad * 2
  let btnH : UInt64 := if s.height >= 2600 then 96 else 84

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s
  let mut y ← Fb.drawHeaderBar s padX "Compose" true "ZERO-C EL1"

  Fb.drawText s (padX + 8) y 3 "New Message" Fb.colMuted
  y := y + 42
  let sec1H := btnPad * 2 + 100 + 18 + 100 + 20 + btnH
  Fb.drawCard s padX y cardW sec1H 28 Fb.colCardBg Fb.colCardBorder
  let mut ry := y + btnPad
  Fb.drawInputBox s (padX + btnPad) ry innerW 100 "Recipient" "Tap to enter e.g. +15551234567" toDisp (field == 0) actFocusRecip 0
  ry := ry + 118
  Fb.drawInputBox s (padX + btnPad) ry innerW 100 "Message" "Tap to type message" bodyDisp (field == 1) actFocusBody 0
  ry := ry + 120
  Fb.drawButton s (padX + btnPad) ry innerW btnH "Start Chat" (if canSend then 1 else 3) Fb.actKbdSubmit 0 3
  y := y + sec1H + 14
  Fb.drawText s (padX + 8) y 2 "Tap Recipient or Message to switch fields" Fb.colSubtle
  y := y + 40

  let kbdEnd ← Fb.drawKeyboard s padX y cardW kbdMode "START"
  Fb.setContentBottom s (kbdEnd + 40)

private def renderThread (s : Fb.Surface) (sharedBase : UInt64) (selIdx : Nat) : BaseIO Unit := do
  let stPa := s.appStatePa
  let bshm := sharedBase + beeperShmOff
  let kbdMode ← Hal.rd8 (stPa + offKbdMode)
  let msgLen ← Hal.rd8 (stPa + offMsgLen)
  let draftRaw ← Hal.readLenAscii (stPa + offMsg) msgLen.toUInt64 120
  let draftDisp := if msgLen == 0 then "" else draftRaw ++ "_"

  let chPa := bshm + 96 + selIdx.toUInt64 * 160
  let title0 ← Hal.readFixedAscii (chPa + 48) 35
  let title := if title0.toUTF8.size > 0 then title0 else "Conversation"
  let net ← Hal.readFixedAscii (chPa + 84) 15
  let activeIdx ← Hal.rd8 (bshm + 14)
  let msgCnt0 ← if activeIdx.toNat == selIdx then Hal.rd8 (bshm + 13) else pure 0
  let msgCnt : Nat := if msgCnt0 > 8 then 8 else msgCnt0.toNat
  let status0 ← Hal.readFixedAscii (bshm + 40) 47
  let status := if status0.toUTF8.size > 0 then status0 else "Tap Refresh"

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let btnPad : UInt64 := 24
  let innerW : UInt64 := cardW - btnPad * 2
  let rowH : UInt64 := if s.height >= 2600 then 74 else 64
  let btnH : UInt64 := if s.height >= 2600 then 92 else 80
  let rowScale : UInt64 := if s.width >= 1200 then 3 else 2

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s
  let mut y ← Fb.drawHeaderBar s padX "Thread" true "ZERO-C EL1"

  Fb.drawText s (padX + 8) y 3 title Fb.colMuted
  y := y + 42
  let dispRows : UInt64 := if msgCnt == 0 then 1 else msgCnt.toUInt64
  let sec1H := btnPad * 2 + btnH + 16 + dispRows * rowH
  Fb.drawCard s padX y cardW sec1H 28 Fb.colCardBg Fb.colCardBorder
  let mut ry := y + btnPad
  Fb.drawButton s (padX + btnPad) ry innerW btnH "Refresh" 0 17 selIdx.toUInt64 3
  ry := ry + btnH + 16
  if msgCnt == 0 then
    Fb.drawLabeledRow s padX ry cardW rowH "Messages" status Fb.colMuted rowScale
  else
    for i in [:msgCnt] do
      let mPa := bshm + 1056 + i.toUInt64 * 160
      let isMe := (← Hal.rd8 (mPa + 158)) != 0
      let sender0 ← Hal.readFixedAscii mPa 27
      let who := if isMe then "Me" else if sender0.toUTF8.size > 0 then sender0 else "Contact"
      let text ← Hal.readFixedAscii (mPa + 28) 127
      Fb.drawLabeledRow s padX ry cardW rowH who text (if isMe then Fb.colCyan else Fb.colWhite) rowScale
      ry := ry + rowH
      if i + 1 < msgCnt then
        Fb.drawDivider s (padX + 20) ry (cardW - 40)
  y := y + sec1H + 14
  if net.toUTF8.size > 0 then
    Fb.drawText s (padX + 8) y 2 net Fb.colSubtle
  y := y + 36

  -- Reply box
  let sec2H := btnPad * 2 + 100 + 18 + btnH
  Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
  Fb.drawInputBox s (padX + btnPad) (y + btnPad) innerW 100 "Draft" "Tap keys below" draftDisp true 0 0
  Fb.drawButton s (padX + btnPad) (y + btnPad + 118) innerW btnH "Send Reply" (if msgLen > 0 then 1 else 3) Fb.actKbdSubmit 0 3
  y := y + sec2H + 28

  let kbdEnd ← Fb.drawKeyboard s padX y cardW kbdMode "SEND"
  Fb.setContentBottom s (kbdEnd + 40)

private def renderInbox (s : Fb.Surface) (sharedBase flags pack71 : UInt64) : BaseIO Unit := do
  let bshm := sharedBase + beeperShmOff
  let hasBshm := (← Hal.rd32 bshm) == beeperShmMagic
  let httpSt ← if hasBshm then pure (← Hal.rd16 (bshm + 8)).toUInt64 else pure ((pack71 >>> 16) &&& 0xFFFF)
  let cfg ← if hasBshm then Hal.rd8 (bshm + 10) else pure 0
  let chatCnt0 ← if hasBshm then Hal.rd8 (bshm + 12) else pure 0
  let chatCnt : Nat := if chatCnt0 > 6 then 6 else chatCnt0.toNat
  let unread ← if hasBshm then pure (← Hal.rd8 (bshm + 15)).toNat else pure ((flags >>> 16) &&& 0xFF).toNat
  let hostStr ← if hasBshm && cfg != 0 then Hal.readFixedAscii (bshm + 16) 23 else pure ""
  let statusStr ← if hasBshm then Hal.readFixedAscii (bshm + 40) 47 else pure ""
  let cellUp := ((flags >>> 4) &&& 1) != 0
  let wifiRdy := ((flags >>> 5) &&& 1) != 0
  let pingRtt := pack71 &&& 0xFFFF

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let btnPad : UInt64 := 24
  let innerW : UInt64 := cardW - btnPad * 2
  let rowH : UInt64 := if s.height >= 2600 then 78 else 68
  let btnH : UInt64 := if s.height >= 2600 then 106 else 90
  let gap : UInt64 := 18
  let rowScale : UInt64 := if s.width >= 1200 then 3 else 2

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s
  let mut y ← Fb.drawHeaderBar s padX "Beeper" true "ZERO-C EL1"

  -- Section 1: Inbox status & controls
  Fb.drawText s (padX + 8) y 3 "Inbox" Fb.colMuted
  y := y + 42
  let nInfoRows : UInt64 :=
    2 + (if hostStr.toUTF8.size > 0 then 1 else 0) + (if statusStr.toUTF8.size > 0 then 1 else 0)
  let sec1H := btnPad * 2 + 44 + nInfoRows * rowH + gap + btnH
  Fb.drawCard s padX y cardW sec1H 28 Fb.colCardBg Fb.colCardBorder
  let mut ry := y + btnPad
  Fb.drawText s (padX + btnPad) ry 3 "Beeper Direct Sync" Fb.colWhite
  ry := ry + 44
  Fb.drawLabeledRow s padX ry cardW rowH "Unread" (Hal.fmtU2 unread) (if unread > 0 then Fb.colCyan else Fb.colWhite) rowScale
  ry := ry + rowH
  if hostStr.toUTF8.size > 0 then
    Fb.drawLabeledRow s padX ry cardW rowH "Host" hostStr Fb.colWhite rowScale
    ry := ry + rowH
  if statusStr.toUTF8.size > 0 then
    Fb.drawLabeledRow s padX ry cardW rowH "Status" statusStr Fb.colAmber rowScale
    ry := ry + rowH
  Fb.drawLabeledRow s padX ry cardW rowH "Network" (Hal.fmtNetSummary cellUp wifiRdy pingRtt httpSt) Fb.colWhite rowScale
  ry := ry + rowH
  Fb.drawDivider s (padX + 20) ry (cardW - 40)
  ry := ry + gap
  let halfW := (innerW - gap) / 2
  Fb.drawButton s (padX + btnPad) ry halfW btnH "Refresh Beeper" 1 16 0 3
  Fb.drawButton s (padX + btnPad + halfW + gap) ry halfW btnH "New SMS" 0 actOpenCompose 0 3
  y := y + sec1H + 14
  Fb.drawText s (padX + 8) y 2 "Live Beeper Direct Sync status" Fb.colSubtle
  y := y + 44

  -- Section 2: Conversations
  Fb.drawText s (padX + 8) y 3 "Conversations" Fb.colMuted
  y := y + 42
  if chatCnt == 0 then
    let sec2H := rowH + 32
    Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
    let emptyMsg := if statusStr.toUTF8.size > 0 then statusStr else "Tap Refresh Beeper"
    Fb.drawLabeledRow s padX (y + 16) cardW rowH "Chats" emptyMsg Fb.colMuted rowScale
    y := y + sec2H + 14
  else
    let itemH := btnH + rowH + gap
    let sec2H := btnPad * 2 + chatCnt.toUInt64 * itemH
    Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
    let mut cy := y + btnPad
    for i in [:chatCnt] do
      let chPa := bshm + 96 + i.toUInt64 * 160
      let lbl ← fmtChatBtnLabel i chPa
      let prev ← Hal.readFixedAscii (chPa + 100) 55
      Fb.drawButton s (padX + btnPad) cy innerW btnH lbl 0 actOpenChat i.toUInt64 rowScale
      cy := cy + btnH
      if prev.toUTF8.size > 0 then
        Fb.drawLabeledRow s padX cy cardW rowH "Last" prev Fb.colMuted 2
      cy := cy + rowH + gap
    y := y + sec2H + 14
  Fb.drawText s (padX + 8) y 2 "Tap a chat to view messages & reply" Fb.colSubtle
  Fb.setContentBottom s (y + 40)

private def runInteractive (sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  let evType ← Hal.shmRd64 sharedBase 65
  let evX    ← Hal.shmRd64 sharedBase 66
  let evY    ← Hal.shmRd64 sharedBase 67
  let flags  ← Hal.shmRd64 sharedBase 68
  let pack71 ← Hal.shmRd64 sharedBase 71
  let (w, h) ← Fb.readViewport sharedBase

  let stPa := guestBase + Fb.appStateOffset
  ensureInit stPa

  let mut scrollY ← Fb.getScroll guestBase
  if evType == 2 then
    scrollY ← Fb.applyScrollDelta guestBase h evX
  else if evType == 4 then
    Hal.wr8 (stPa + offView) 0
    Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
    Hal.clearByteBuf (stPa + offRecip) (stPa + offRecipLen) 49
    scrollY := 0; Fb.setScroll guestBase 0

  let s0 := Fb.mkSurface guestBase w h scrollY
  if s0.fbPa + s0.fbBytes > guestLimit then
    let _ ← Hal.callHvc 4 0 0 0
    return ()

  let mut actId : UInt64 := 0
  let mut actArg : UInt64 := 0
  let view ← Hal.rd8 (stPa + offView)

  if evType == 1 then
    let (a, b) ← Fb.hitTest s0 evX evY
    if view == 2 then
      let fld ← Hal.rd8 (stPa + offComposeField)
      if a == Fb.actBackLocal then
        Hal.wr8 (stPa + offView) 0
        Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
        Hal.clearByteBuf (stPa + offRecip) (stPa + offRecipLen) 49
        scrollY := 0; Fb.setScroll guestBase 0
      else if a == actFocusRecip then
        Hal.wr8 (stPa + offComposeField) 0
        if (← Hal.rd8 (stPa + offRecipLen)) == 0 then
          Hal.wr8 (stPa + offKbdMode) 2
      else if a == actFocusBody then
        Hal.wr8 (stPa + offComposeField) 1
        Hal.wr8 (stPa + offKbdMode) 0
      else if a == Fb.actKbdShift then
        Hal.wr8 (stPa + offKbdMode) b.toUInt8
      else if a == Fb.actKbdSym then
        Hal.wr8 (stPa + offKbdMode) 2
      else if a == Fb.actKbdSpc then
        if fld == 0 then Hal.pushByteBuf (stPa + offRecip) (stPa + offRecipLen) 48 0x20
        else Hal.pushByteBuf (stPa + offMsg) (stPa + offMsgLen) 120 0x20
      else if a == Fb.actKbdBksp then
        if fld == 0 then Hal.popByteBuf (stPa + offRecip) (stPa + offRecipLen)
        else Hal.popByteBuf (stPa + offMsg) (stPa + offMsgLen)
      else if a == Fb.actKbdClr then
        if fld == 0 then Hal.clearByteBuf (stPa + offRecip) (stPa + offRecipLen) 49
        else Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
      else if a == Fb.actKbdChar then
        if fld == 0 then Hal.pushByteBuf (stPa + offRecip) (stPa + offRecipLen) 48 b.toUInt8
        else Hal.pushByteBuf (stPa + offMsg) (stPa + offMsgLen) 120 b.toUInt8
      else if a == Fb.actKbdSubmit then
        if ← submitNewChat sharedBase stPa then
          scrollY := 0; Fb.setScroll guestBase 0
          actId := 21
    else if view == 1 then
      if a == Fb.actBackLocal then
        Hal.wr8 (stPa + offView) 0
        Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
        scrollY := 0; Fb.setScroll guestBase 0
      else if a == Fb.actKbdShift then
        Hal.wr8 (stPa + offKbdMode) b.toUInt8
      else if a == Fb.actKbdSym then
        Hal.wr8 (stPa + offKbdMode) 2
      else if a == Fb.actKbdSpc then
        Hal.pushByteBuf (stPa + offMsg) (stPa + offMsgLen) 120 0x20
      else if a == Fb.actKbdBksp then
        Hal.popByteBuf (stPa + offMsg) (stPa + offMsgLen)
      else if a == Fb.actKbdClr then
        Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
      else if a == Fb.actKbdChar then
        Hal.pushByteBuf (stPa + offMsg) (stPa + offMsgLen) 120 b.toUInt8
      else if a == Fb.actKbdSubmit then
        match ← submitReply sharedBase stPa with
        | some sel => actId := 18; actArg := sel
        | none => pure ()
      else
        actId := a; actArg := b
    else
      if a == Fb.actBackLocal then
        actId := 27
      else if a == actOpenCompose then
        Hal.wr8 (stPa + offView) 2
        Hal.wr8 (stPa + offComposeField) 0
        Hal.wr8 (stPa + offKbdMode) 2
        Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
        Hal.clearByteBuf (stPa + offRecip) (stPa + offRecipLen) 49
        scrollY := 0; Fb.setScroll guestBase 0
      else if a == actOpenChat then
        let bshm := sharedBase + beeperShmOff
        if (← Hal.rd32 bshm) == beeperShmMagic then
          let cnt ← Hal.rd8 (bshm + 12)
          if b < cnt.toUInt64 && b < 6 then
            Hal.wr8 (stPa + offView) 1
            Hal.wr8 (stPa + offSelIdx) b.toUInt8
            Hal.wr8 (stPa + offKbdMode) 0
            Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
            scrollY := 0; Fb.setScroll guestBase 0
            actId := 17; actArg := b
      else
        actId := a; actArg := b
  else if evType == 3 && evX > 0 then
    let klen := if evX > 32 then 32 else evX.toNat
    if view == 2 then
      for i in [:klen] do
        let b ← Hal.rd8 (sharedBase + 73 * 8 + i.toUInt64)
        let fld ← Hal.rd8 (stPa + offComposeField)
        if b == 0x08 || b == 0x7F then
          if fld == 0 then Hal.popByteBuf (stPa + offRecip) (stPa + offRecipLen)
          else Hal.popByteBuf (stPa + offMsg) (stPa + offMsgLen)
        else if b == 0x15 then
          if fld == 0 then Hal.clearByteBuf (stPa + offRecip) (stPa + offRecipLen) 49
          else Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
        else if b == 0x09 then
          let nf := fld ^^^ 1
          Hal.wr8 (stPa + offComposeField) nf
          if nf == 1 then
            Hal.wr8 (stPa + offKbdMode) 0
          else if (← Hal.rd8 (stPa + offRecipLen)) == 0 then
            Hal.wr8 (stPa + offKbdMode) 2
        else if b == 0x1B then
          Hal.wr8 (stPa + offView) 0
          Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
          Hal.clearByteBuf (stPa + offRecip) (stPa + offRecipLen) 49
          scrollY := 0; Fb.setScroll guestBase 0
          break
        else if b == 0x0D || b == 0x0A then
          if ← submitNewChat sharedBase stPa then
            scrollY := 0; Fb.setScroll guestBase 0
            actId := 21
          break
        else if b >= 0x20 && b != 0x7F then
          if fld == 0 then Hal.pushByteBuf (stPa + offRecip) (stPa + offRecipLen) 48 b
          else Hal.pushByteBuf (stPa + offMsg) (stPa + offMsgLen) 120 b
    else if view == 1 then
      for i in [:klen] do
        let b ← Hal.rd8 (sharedBase + 73 * 8 + i.toUInt64)
        if b == 0x08 || b == 0x7F then
          Hal.popByteBuf (stPa + offMsg) (stPa + offMsgLen)
        else if b == 0x15 then
          Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
        else if b == 0x1B then
          Hal.wr8 (stPa + offView) 0
          Hal.clearByteBuf (stPa + offMsg) (stPa + offMsgLen) 121
          scrollY := 0; Fb.setScroll guestBase 0
          break
        else if b == 0x0D || b == 0x0A then
          match ← submitReply sharedBase stPa with
          | some sel => actId := 18; actArg := sel
          | none => pure ()
          break
        else if b >= 0x20 && b != 0x7F then
          Hal.pushByteBuf (stPa + offMsg) (stPa + offMsgLen) 120 b
    else
      let k0 ← Hal.rd8 (sharedBase + 73 * 8)
      if k0 == 0x1B then
        actId := 27

  let s := Fb.mkSurface guestBase w h scrollY
  if (evType == 1 || evType == 3) && actId != 0 then
    Fb.submitActionOnly sharedBase s 2 actId actArg
    return ()
  let viewNow ← Hal.rd8 (stPa + offView)
  let bshm := sharedBase + beeperShmOff
  let hasBshm := (← Hal.rd32 bshm) == beeperShmMagic
  let chatCnt ← if hasBshm then Hal.rd8 (bshm + 12) else pure 0
  let selIdx ← Hal.rd8 (stPa + offSelIdx)
  if viewNow == 2 then
    renderCompose s
  else if viewNow == 1 && hasBshm && selIdx < chatCnt && selIdx < 6 then
    renderThread s sharedBase selIdx.toNat
  else
    renderInbox s sharedBase flags pack71
  Fb.submitInteractiveFrame sharedBase s 2 actId actArg

private def testCaps (sharedBase : UInt64) : BaseIO Bool := do
  let mut ok ← Hal.capExpectContains sharedBase 101 "clock.now" "{}" "\"monoMs\":"
  ok := ok && (← Hal.capExpectContains sharedBase 102 "keychain.set" "{\"key\":\"fb_test\",\"value\":\"silo_ok\"}" "\"ok\":true")
  ok := ok && (← Hal.capExpectContains sharedBase 103 "keychain.get" "{\"key\":\"fb_test\"}" "\"value\":\"silo_ok\"")
  ok := ok && (← Hal.capExpectContains sharedBase 104 "keychain.delete" "{\"key\":\"fb_test\"}" "\"ok\":true")
  ok := ok && (← Hal.capExpectContains sharedBase 105 "ble.state" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 106 "key.create" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 107 "audio.open" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 108 "camera.list" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 109 "cloudkit.save" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 110 "push.register" "{}" "\"kind\":\"denied\"")
  return ok

@[export silo_el1_app_main]
def appMain (secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  if (← Hal.shmRd64 sharedBase 64) == 1 then
    runInteractive sharedBase guestBase guestLimit
  else
    SelfTest.runAll secretAddr sharedBase guestBase guestLimit testCaps (fun s => renderInbox s sharedBase 0 0)

end Beeper
end SiloEl1
