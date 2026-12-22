import SiloPlatform.Types
import Common.ServiceAbi
import NetGuest.NetStack

/-! # NetGuest.BeeperClient — Pure-Lean 4 Beeper API Client & JSON Parser for EL1 `NetGuest`

Ported from `SiloEl2.Beeper` for isolated EL1 execution:
  - Zero `SiloEl2.*` dependencies and zero hardcoded tokens/IPs/hosts.
  - Pure `ByteArray` URL-encoder, JSON string escaper, `\uXXXX` + surrogate pair UTF-8 decoder,
    Beeper `/v1/chats`, `/v1/chats/<id>/messages`, and `/v1/events/wait` JSON parsers, plus
    UDP/5113 `SBPN` push notification parser.
-/

namespace NetGuest

namespace BeeperClient

open Common.ServiceAbi
open NetGuest.NetStack

def sbpnPort : UInt16 := 5113

structure BeeperChat where
  chatId  : ByteArray := ByteArray.emptyWithCapacity 0
  title   : ByteArray := ByteArray.emptyWithCapacity 0
  network : ByteArray := ByteArray.emptyWithCapacity 0
  preview : ByteArray := ByteArray.emptyWithCapacity 0
  unread  : UInt8     := 0
  deriving Inhabited

structure BeeperMsg where
  sender   : ByteArray := ByteArray.emptyWithCapacity 0
  text     : ByteArray := ByteArray.emptyWithCapacity 0
  isSender : Bool      := false
  deriving Inhabited

structure WanPushEvent where
  changed : Bool   := false
  seq     : UInt32 := 0
  unread  : UInt8  := 0
  title   : String := ""
  preview : String := ""
  deriving Repr, BEq, Inhabited

structure SbpnPush where
  seq     : UInt32
  unread  : UInt8
  title   : String
  preview : String
  deriving Repr, BEq, Inhabited

structure BeeperState where
  configured    : Bool := false
  tlsMode       : Bool := false
  hostPort      : UInt16 := 443
  pubHost       : String := ""
  httpStatus    : UInt16 := 0
  totalUnread   : UInt8 := 0
  pushRxCnt     : UInt32 := 0
  lastSyncMs    : UInt64 := 0
  chats         : List BeeperChat := []
  msgs          : List BeeperMsg  := []
  deriving Inhabited

private def asciiEqBytes (bs : @& ByteArray) (s : String) : Bool :=
  let utf := s.toUTF8
  bs.size == utf.size && bytesEqSlice bs 0 utf 0 utf.size

private def isUrlSafeByte (b : UInt8) : Bool :=
  (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) ||
  (b >= 0x30 && b <= 0x39) || b == 0x2D || b == 0x5F || b == 0x2E || b == 0x7E

private def hexUpperNibble (v : UInt8) : UInt8 :=
  let n := v &&& 0x0F
  if n < 10 then 0x30 + n else 0x41 + (n - 10)

def urlEncodeByteArray (bs : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (bs.size * 3)
  for i in [:bs.size] do
    let b := bs.get! i
    if isUrlSafeByte b then out := out.push b
    else
      out := out.push 0x25
      out := out.push (hexUpperNibble (b >>> 4))
      out := out.push (hexUpperNibble b)
  return out

def jsonEscapeByteArray (bs : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (bs.size * 2)
  for i in [:bs.size] do
    let b := bs.get! i
    if b == 0x22 then out := (out.push 0x5C).push 0x22
    else if b == 0x5C then out := (out.push 0x5C).push 0x5C
    else if b < 0x20 || b == 0x7F then out := out.push 0x20
    else out := out.push b
  return out

private def hexVal? (b : UInt8) : Option UInt32 :=
  if b >= 0x30 && b <= 0x39 then some (b - 0x30).toUInt32
  else if b >= 0x61 && b <= 0x66 then some (b - 0x61 + 10).toUInt32
  else if b >= 0x41 && b <= 0x46 then some (b - 0x41 + 10).toUInt32
  else none

private def readHex4 (bs : @& ByteArray) (pos : Nat) : Option UInt32 := do
  if pos + 4 > bs.size then none
  let d0 ← hexVal? (bs.get! pos)
  let d1 ← hexVal? (bs.get! (pos + 1))
  let d2 ← hexVal? (bs.get! (pos + 2))
  let d3 ← hexVal? (bs.get! (pos + 3))
  some ((d0 <<< 12) ||| (d1 <<< 8) ||| (d2 <<< 4) ||| d3)

private def pushUtf8Codepoint (out : ByteArray) (cp : UInt32) (maxOut : Nat) : ByteArray :=
  if cp < 0x80 then
    if out.size + 1 <= maxOut then out.push (if cp >= 0x20 && cp != 0x7F then cp.toUInt8 else 0x20) else out
  else if cp < 0x800 then
    if out.size + 2 <= maxOut then
      (out.push ((0xC0 : UInt8) ||| (cp >>> 6).toUInt8)).push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)
    else out
  else if cp < 0x10000 then
    if out.size + 3 <= maxOut then
      ((out.push ((0xE0 : UInt8) ||| (cp >>> 12).toUInt8)).push ((0x80 : UInt8) ||| ((cp >>> 6) &&& 0x3F).toUInt8)).push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)
    else out
  else if cp <= 0x10FFFF then
    if out.size + 4 <= maxOut then
      (((out.push ((0xF0 : UInt8) ||| (cp >>> 18).toUInt8)).push ((0x80 : UInt8) ||| ((cp >>> 12) &&& 0x3F).toUInt8)).push ((0x80 : UInt8) ||| ((cp >>> 6) &&& 0x3F).toUInt8)).push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)
    else out
  else out

private def skipWs (bs : @& ByteArray) (pos : Nat) : Nat := Id.run do
  let mut p := pos
  while p < bs.size do
    let b := bs.get! p
    if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then p := p + 1
    else break
  return p

def readJsonString (bs : @& ByteArray) (pos0 maxOut : Nat) : ByteArray × Nat := Id.run do
  if pos0 >= bs.size || bs.get! pos0 != 0x22 then
    return (ByteArray.emptyWithCapacity 0, pos0)
  let mut p := pos0 + 1
  let mut out := ByteArray.emptyWithCapacity maxOut
  while p < bs.size do
    let b := bs.get! p
    if b == 0x22 then
      return (out, p + 1)
    else if b == 0x5C && p + 1 < bs.size then
      let esc := bs.get! (p + 1)
      if esc == 0x75 && p + 6 <= bs.size then
        match readHex4 bs (p + 2) with
        | some u1 =>
          if u1 >= 0xD800 && u1 <= 0xDBFF && p + 12 <= bs.size &&
             bs.get! (p + 6) == 0x5C && bs.get! (p + 7) == 0x75 then
            match readHex4 bs (p + 8) with
            | some u2 =>
              if u2 >= 0xDC00 && u2 <= 0xDFFF then
                let cp := (0x10000 : UInt32) + (((u1 - 0xD800) <<< 10) ||| (u2 - 0xDC00))
                out := pushUtf8Codepoint out cp maxOut
                p := p + 12
              else
                out := pushUtf8Codepoint out 0x3F maxOut; p := p + 6
            | none => out := pushUtf8Codepoint out 0x3F maxOut; p := p + 6
          else
            out := pushUtf8Codepoint out u1 maxOut; p := p + 6
        | none => p := p + 2
      else
        let ch : UInt8 :=
          if esc == 0x6E || esc == 0x72 || esc == 0x74 then 0x20
          else if esc == 0x22 || esc == 0x5C || esc == 0x2F then esc
          else esc
        if out.size < maxOut then out := out.push ch
        p := p + 2
    else
      if out.size < maxOut then
        out := out.push (if b >= 0x20 || b >= 0x80 then b else 0x20)
      p := p + 1
  return (out, p)

private def readJsonDecNat (bs : @& ByteArray) (pos0 : Nat) : Nat × Nat := Id.run do
  let mut p := pos0
  let mut n : Nat := 0
  while p < bs.size do
    let b := bs.get! p
    if b >= 0x30 && b <= 0x39 then
      n := n * 10 + (b - 0x30).toNat
      p := p + 1
    else break
  return (n, p)

private def findItemsArrayStart (bs : @& ByteArray) : Option Nat := Id.run do
  if bs.size < 10 then return none
  let mut p : Nat := 0
  while p + 7 < bs.size do
    if bs.get! p == 0x22 then
      let (k, pAfter) := readJsonString bs p 16
      if asciiEqBytes k "items" then
        let pCol := skipWs bs pAfter
        if pCol < bs.size && bs.get! pCol == 0x3A then
          let pBr := skipWs bs (pCol + 1)
          if pBr < bs.size && bs.get! pBr == 0x5B then
            return some (pBr + 1)
      p := pAfter
    else p := p + 1
  return none

private def scanMatchingObjEnd (bs : @& ByteArray) (objStart : Nat) : Nat := Id.run do
  let mut p := objStart
  let mut depth : Nat := 0
  let mut inStr := false
  while p < bs.size do
    let b := bs.get! p
    if inStr then
      if b == 0x5C && p + 1 < bs.size then p := p + 2
      else
        if b == 0x22 then inStr := false
        p := p + 1
    else
      if b == 0x22 then inStr := true; p := p + 1
      else if b == 0x7B then depth := depth + 1; p := p + 1
      else if b == 0x7D then
        depth := depth - 1
        p := p + 1
        if depth == 0 then return p
      else p := p + 1
  return bs.size

private def findTopObjSpan (bs : @& ByteArray) (pos0 : Nat) : Option (Nat × Nat) := Id.run do
  let mut p := pos0
  while p < bs.size do
    let b := bs.get! p
    if b == 0x5D then return none
    if b == 0x7B then
      let endP := scanMatchingObjEnd bs p
      return some (p, endP)
    p := p + 1
  return none

def parseChatsJson (bs : @& ByteArray) : List BeeperChat := Id.run do
  let some startPos := findItemsArrayStart bs | return []
  let mut pos := startPos
  let mut chats : List BeeperChat := []
  for _ in [:32] do
    match findTopObjSpan bs pos with
    | none => break
    | some (objS, objE) =>
      let mut p := objS + 1
      let mut depth : Nat := 1
      let mut inPreview := false
      let mut previewDepth : Nat := 0
      let mut chatId := ByteArray.emptyWithCapacity 0
      let mut title := ByteArray.emptyWithCapacity 0
      let mut network := ByteArray.emptyWithCapacity 0
      let mut preview := ByteArray.emptyWithCapacity 0
      let mut unread : UInt8 := 0
      while p < objE do
        let b := bs.get! p
        if b == 0x7B then depth := depth + 1; p := p + 1
        else if b == 0x7D then
          if inPreview && depth == previewDepth then inPreview := false
          if depth > 0 then depth := depth - 1
          p := p + 1
        else if b == 0x22 then
          let (k, pAfterK) := readJsonString bs p 24
          let pCol := skipWs bs pAfterK
          if pCol < objE && bs.get! pCol == 0x3A then
            let pVal := skipWs bs (pCol + 1)
            if depth == 1 && asciiEqBytes k "id" && chatId.size == 0 then
              let (v, pEnd) := readJsonString bs pVal 96
              chatId := v; p := pEnd
            else if depth == 1 && asciiEqBytes k "title" && title.size == 0 then
              let (v, pEnd) := readJsonString bs pVal 48
              title := v; p := pEnd
            else if depth == 1 && asciiEqBytes k "network" && network.size == 0 then
              let (v, pEnd) := readJsonString bs pVal 24
              network := v; p := pEnd
            else if depth == 1 && asciiEqBytes k "unreadCount" then
              let (n, pEnd) := readJsonDecNat bs pVal
              unread := (if n <= 255 then n else 255).toUInt8; p := pEnd
            else if depth == 1 && asciiEqBytes k "preview" then
              if pVal < objE && bs.get! pVal == 0x7B then
                inPreview := true; previewDepth := 2; depth := 2; p := pVal + 1
              else p := pVal
            else if inPreview && depth == previewDepth && asciiEqBytes k "text" && preview.size == 0 then
              let (v, pEnd) := readJsonString bs pVal 64
              preview := v; p := pEnd
            else p := pAfterK
          else p := pAfterK
        else p := p + 1
      if chatId.size > 0 then
        chats := chats ++ [{ chatId, title, network, preview, unread }]
      pos := objE
  return chats

def parseMessagesJson (bs : @& ByteArray) : List BeeperMsg := Id.run do
  let some startPos := findItemsArrayStart bs | return []
  let mut pos := startPos
  let mut msgs : List BeeperMsg := []
  for _ in [:32] do
    match findTopObjSpan bs pos with
    | none => break
    | some (objS, objE) =>
      let mut p := objS + 1
      let mut depth : Nat := 1
      let mut sender := ByteArray.emptyWithCapacity 0
      let mut text := ByteArray.emptyWithCapacity 0
      let mut isSender := false
      while p < objE do
        let b := bs.get! p
        if b == 0x7B then depth := depth + 1; p := p + 1
        else if b == 0x7D then
          if depth > 0 then depth := depth - 1
          p := p + 1
        else if b == 0x22 then
          let (k, pAfterK) := readJsonString bs p 24
          let pCol := skipWs bs pAfterK
          if pCol < objE && bs.get! pCol == 0x3A then
            let pVal := skipWs bs (pCol + 1)
            if depth == 1 && asciiEqBytes k "senderName" && sender.size == 0 then
              let (v, pEnd) := readJsonString bs pVal 24
              sender := v; p := pEnd
            else if depth == 1 && asciiEqBytes k "text" && text.size == 0 then
              let (v, pEnd) := readJsonString bs pVal 128
              text := v; p := pEnd
            else if depth == 1 && asciiEqBytes k "isSender" then
              if pVal < objE && bs.get! pVal == 0x74 then isSender := true
              p := pVal + 1
            else p := pAfterK
          else p := pAfterK
        else p := p + 1
      if text.size > 0 || sender.size > 0 then
        msgs := { sender, text, isSender } :: msgs
      pos := objE
  return msgs

def parseWanPushEventJson (bs : @& ByteArray) : Option WanPushEvent := Id.run do
  let mut p : Nat := 0
  let mut changed := false
  let mut hasChanged := false
  let mut seq : UInt32 := 0
  let mut unread : UInt8 := 0
  let mut title := ByteArray.emptyWithCapacity 0
  let mut preview := ByteArray.emptyWithCapacity 0
  while p < bs.size do
    if bs.get! p == 0x22 then
      let (k, pAfterK) := readJsonString bs p 24
      let pCol := skipWs bs pAfterK
      if pCol < bs.size && bs.get! pCol == 0x3A then
        let pVal := skipWs bs (pCol + 1)
        if asciiEqBytes k "changed" && pVal < bs.size then
          hasChanged := true
          changed := bs.get! pVal == 0x74
          p := pVal + 1
        else if asciiEqBytes k "seq" then
          let (n, pEnd) := readJsonDecNat bs pVal
          seq := n.toUInt32; p := pEnd
        else if asciiEqBytes k "unread" then
          let (n, pEnd) := readJsonDecNat bs pVal
          unread := (if n <= 99 then n else 99).toUInt8; p := pEnd
        else if asciiEqBytes k "title" then
          let (v, pEnd) := readJsonString bs pVal 32
          title := v; p := pEnd
        else if asciiEqBytes k "preview" then
          let (v, pEnd) := readJsonString bs pVal 48
          preview := v; p := pEnd
        else p := pAfterK
      else p := pAfterK
    else p := p + 1
  if !hasChanged then return none
  return some {
    changed := changed
    seq := seq
    unread := unread
    title := String.fromUTF8? title |>.getD "New Message"
    preview := String.fromUTF8? preview |>.getD ""
  }

def parseSbpnPush (eth : @& ByteArray) : Option SbpnPush := do
  let (_, _, _, dport, pay) ← parseIpv4UdpAny eth
  if dport != sbpnPort || pay.size < 12 then none
  if pay.get! 0 != 0x53 || pay.get! 1 != 0x42 || pay.get! 2 != 0x50 || pay.get! 3 != 0x4E then none
  if pay.get! 4 != 1 then none
  let unread := pay.get! 5
  let tLen := (pay.get! 6).toNat
  let pLen := (pay.get! 7).toNat
  let seq := SiloPlatform.read32Le pay 8
  if 12 + tLen + pLen > pay.size then none
  let title := String.fromUTF8? (sliceBytes pay 12 tLen) |>.getD "New Message"
  let preview := String.fromUTF8? (sliceBytes pay (12 + tLen) pLen) |>.getD ""
  some { seq, unread, title, preview }

def buildBeeperGetPath (kind : String) (chatId : @& ByteArray := ByteArray.emptyWithCapacity 0) : String :=
  if kind == "chats" then "/v1/chats?limit=8"
  else if kind == "messages" then
    let enc := String.fromUTF8? (urlEncodeByteArray chatId) |>.getD ""
    "/v1/chats/" ++ enc ++ "/messages?limit=8"
  else "/v1/events/wait?since=0&timeout=20"

def buildBeeperSendMessageBody (text : @& ByteArray) : ByteArray :=
  let esc := jsonEscapeByteArray text
  let pre := "{\"text\":\"".toUTF8
  let suf := "\"}".toUTF8
  let out := ByteArray.emptyWithCapacity (pre.size + esc.size + suf.size)
  let out := pushSlice out pre 0 pre.size
  let out := pushSlice out esc 0 esc.size
  pushSlice out suf 0 suf.size

end BeeperClient

end NetGuest
