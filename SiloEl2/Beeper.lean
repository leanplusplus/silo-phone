import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.WifiWpa
import SiloEl2.WifiKexec
import SiloEl2.Tls13
import SiloEl2.Drbg
import SiloEl2.Modem
import SiloEl2.ModemSms

/-! Pure Lean 4 Beeper Client API v5 (`LAN TCP HTTP/1.0 + Cloudflare WAN/DNS TLS 1.3 HTTPS +
    Zero-Heap Physical RX + JSON Parser`) and `el1_beeper_shm` / `el1_beeper_req` SHM sync. -/

namespace SiloEl2

namespace Beeper

def el1BeeperShmOff   : UInt64 := 0x2000
def el1BeeperShmMagic : UInt32 := 0x42454550 -- "BEEP"
def el1BeeperReqOff   : UInt64 := 0x3800
def hwRxBufPa         : UInt64 := 0x84E20000
def hwRxBufCap        : Nat    := 131072

structure BeeperChat where
  chatId  : ByteArray := ByteArray.emptyWithCapacity 0
  title   : ByteArray := ByteArray.emptyWithCapacity 0
  network : ByteArray := ByteArray.emptyWithCapacity 0
  preview : ByteArray := ByteArray.emptyWithCapacity 0
  unread  : UInt8     := 0

structure BeeperMsg where
  sender   : ByteArray := ByteArray.emptyWithCapacity 0
  text     : ByteArray := ByteArray.emptyWithCapacity 0
  isSender : Bool      := false

structure BeeperState where
  configured    : Bool       := false
  tlsMode       : Bool       := false
  hostIp        : UInt32     := 0
  wanIp         : UInt32     := 0
  hostPort      : UInt16     := 23373
  hostMacHi     : UInt32     := 0
  hostMacLo     : UInt32     := 0
  hostMacIp     : UInt32     := 0
  pubHost       : ByteArray  := ByteArray.emptyWithCapacity 0
  spkiPin       : ByteArray  := ByteArray.emptyWithCapacity 0
  token         : ByteArray  := ByteArray.emptyWithCapacity 0
  httpStatus    : UInt16     := 0
  state         : UInt8      := 0 -- 0=unconf, 1=syncing, 2=ready, 3=err
  gen           : UInt32     := 0
  activeChatIdx : UInt8      := 0xFF
  totalUnread   : UInt8      := 0
  statusMsg     : String     := "Provision Beeper via USB"
  chats         : List BeeperChat := []
  msgs          : List BeeperMsg  := []
  deriving Nonempty

private def getListAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => getListAt xs n

initialize beeperRef : IO.Ref BeeperState ← IO.mkRef {}
initialize qemuSimRef : IO.Ref Bool ← IO.mkRef false

def setQemuSim (v : Bool) : BaseIO Unit :=
  qemuSimRef.set v

private def simChats : List BeeperChat :=
  [ { chatId := "!sim1:silo".toUTF8, title := "Alice Dev".toUTF8, network := "Signal".toUTF8, preview := "Ready for Launcher QA".toUTF8, unread := 2 }
  , { chatId := "!sim2:silo".toUTF8, title := "Bob Lab".toUTF8, network := "iMessage".toUTF8, preview := "P-256 enclave check green".toUTF8, unread := 1 }
  , { chatId := "!sim3:silo".toUTF8, title := "Silo CI".toUTF8, network := "Matrix".toUTF8, preview := "6/6 EL1 guests passed".toUTF8, unread := 0 } ]

private def simMsgsFor (idx : Nat) : List BeeperMsg :=
  match idx with
  | 0 =>
    [ { sender := "Alice Dev".toUTF8, text := "Can you test Home Launcher back nav?".toUTF8, isSender := false }
    , { sender := "Me".toUTF8, text := "Booting QEMU + DeskPilot now".toUTF8, isSender := true } ]
  | 1 =>
    [ { sender := "Bob Lab".toUTF8, text := "KeyMint CBOR probe passed on 9 Pro".toUTF8, isSender := false } ]
  | _ =>
    [ { sender := "Silo CI".toUTF8, text := "All 6 EL1 guests passed QEMU gate".toUTF8, isSender := false } ]

initialize ephemPortRef : IO.Ref UInt16 ← IO.mkRef 52100
initialize tlsErrRef : IO.Ref UInt32 ← IO.mkRef 0

def getLastTlsErr : BaseIO UInt32 :=
  tlsErrRef.get

-- Push notification & background diff-sync refs (kept scalar outside BeeperState)
def sbpnPort : UInt16 := 5113
initialize lastSyncMsRef      : IO.Ref UInt64 ← IO.mkRef 0
initialize lastTopSigRef      : IO.Ref UInt64 ← IO.mkRef 0
initialize hasBaselineRef     : IO.Ref Bool   ← IO.mkRef false
initialize pushRxCntRef       : IO.Ref UInt32 ← IO.mkRef 0
initialize lastPushSeqRef     : IO.Ref UInt32 ← IO.mkRef 0
initialize pushPendingSyncRef : IO.Ref Bool   ← IO.mkRef false
initialize notifCntRef        : IO.Ref UInt32 ← IO.mkRef 0
initialize notifUntilMsRef    : IO.Ref UInt64 ← IO.mkRef 0
initialize notifActiveRef     : IO.Ref Bool   ← IO.mkRef false
initialize notifDirtyRef      : IO.Ref Bool   ← IO.mkRef false
initialize notifUnreadRef     : IO.Ref UInt8  ← IO.mkRef 0
initialize notifTitleRef      : IO.Ref String ← IO.mkRef ""
initialize notifPreviewRef    : IO.Ref String ← IO.mkRef ""
initialize bgChangedRef       : IO.Ref Bool   ← IO.mkRef false

-- Non-blocking WAN TLS 1.3 long-poll push session (isolated 64 KiB arena at 0x84E60000)
private def pushTlsArenaPa : UInt64 := 0x84E60000
private def pushTlsRxPa    : UInt64 := 0x84E70000
private def pushTlsTxPa    : UInt64 := 0x84E70800
private def pushHttpBufPa  : UInt64 := 0x84E71000
private def pushHttpCap    : Nat    := 4096

initialize wanPushPhaseRef    : IO.Ref UInt8  ← IO.mkRef 0
initialize wanPushDstMacHiRef : IO.Ref UInt32 ← IO.mkRef 0
initialize wanPushDstMacLoRef : IO.Ref UInt32 ← IO.mkRef 0
initialize wanPushDstIpRef    : IO.Ref UInt32 ← IO.mkRef 0
initialize wanPushMyIpRef     : IO.Ref UInt32 ← IO.mkRef 0
initialize wanPushSportRef    : IO.Ref UInt16 ← IO.mkRef 0
initialize wanPushPortRef     : IO.Ref UInt16 ← IO.mkRef 443
initialize wanPushMySeq0Ref   : IO.Ref UInt32 ← IO.mkRef 0
initialize wanPushStartMsRef  : IO.Ref UInt64 ← IO.mkRef 0
initialize wanPushNextTryRef  : IO.Ref UInt64 ← IO.mkRef 0
initialize wanPushErrCntRef   : IO.Ref UInt8  ← IO.mkRef 0
initialize syncErrCntRef      : IO.Ref UInt8  ← IO.mkRef 0
initialize wanPushSeqRef      : IO.Ref UInt32 ← IO.mkRef 0
initialize wanPushReqRef      : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)

def nextEphemPort : BaseIO UInt16 := do
  let p ← ephemPortRef.get
  let nxt : UInt16 := if p >= 60000 then 52100 else p + 1
  ephemPortRef.set nxt
  return nxt

-- ============================================================================
-- Small Helpers (Byte, Hex, Fixed C-String Writes, RFC 1071 Checksums)
-- ============================================================================

private def fmtIpv4 (ip : UInt32) : String :=
  Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++
  Nat.repr (ip &&& 0xFF).toNat

private def foldLatin1Byte (b1 : UInt8) : UInt8 :=
  if b1 >= 0x80 && b1 <= 0x85 then 0x41 -- A
  else if b1 == 0x87 then 0x43          -- C
  else if b1 >= 0x88 && b1 <= 0x8B then 0x45 -- E
  else if b1 >= 0x8C && b1 <= 0x8F then 0x49 -- I
  else if b1 == 0x91 then 0x4E          -- N
  else if b1 >= 0x92 && b1 <= 0x96 then 0x4F -- O
  else if b1 >= 0x99 && b1 <= 0x9C then 0x55 -- U
  else if b1 == 0x9D then 0x59          -- Y
  else if b1 >= 0xA0 && b1 <= 0xA5 then 0x61 -- a
  else if b1 == 0xA7 then 0x63          -- c
  else if b1 >= 0xA8 && b1 <= 0xAB then 0x65 -- e
  else if b1 >= 0xAC && b1 <= 0xAF then 0x69 -- i
  else if b1 == 0xB1 then 0x6E          -- n
  else if b1 >= 0xB2 && b1 <= 0xB6 then 0x6F -- o
  else if b1 >= 0xB9 && b1 <= 0xBC then 0x75 -- u
  else if b1 == 0xBD || b1 == 0xBF then 0x79 -- y
  else 0

private def foldUtf8ForAsciiDisplay (bs : @& ByteArray) : ByteArray := Id.run do
  let n := bs.size
  let mut out := ByteArray.emptyWithCapacity n
  let mut i : Nat := 0
  while i < n do
    let b := WifiWpa.byteAt bs i
    if b < 0x80 then
      out := out.push (if b >= 0x20 && b != 0x7F then b else 0x20)
      i := i + 1
    else if b == 0xC3 && i + 1 < n then
      let f := foldLatin1Byte (WifiWpa.byteAt bs (i + 1))
      if f != 0 then out := out.push f
      i := i + 2
    else if b == 0xC2 && i + 1 < n then
      let b1 := WifiWpa.byteAt bs (i + 1)
      if b1 == 0xA0 then out := out.push 0x20
      else if b1 == 0xB7 then out := out.push 0x2A
      i := i + 2
    else if b == 0xE2 && i + 2 < n && WifiWpa.byteAt bs (i + 1) == 0x80 then
      let b2 := WifiWpa.byteAt bs (i + 2)
      if b2 == 0x93 || b2 == 0x94 then out := out.push 0x2D
      else if b2 == 0x98 || b2 == 0x99 then out := out.push 0x27
      else if b2 == 0x9C || b2 == 0x9D then out := out.push 0x22
      else if b2 == 0xA2 then out := out.push 0x2A
      else if b2 == 0xA6 then out := ((out.push 0x2E).push 0x2E).push 0x2E
      i := i + 3
    else if b >= 0xF0 then
      i := i + 4
    else if b >= 0xE0 then
      i := i + 3
    else if b >= 0xC0 then
      i := i + 2
    else
      i := i + 1
  return out

private def writeFixedCString (pa maxWithNul : UInt64) (bsRaw : @& ByteArray) (ellipsis : Bool := false) : BaseIO UInt8 := do
  if maxWithNul == 0 then return 0
  let bs := foldUtf8ForAsciiDisplay bsRaw
  let cap := maxWithNul.toNat - 1
  let truncated := ellipsis && bs.size > cap && cap >= 4
  let limit := if truncated then cap - 3 else cap
  let mut take := if bs.size < limit then bs.size else limit
  if truncated then
    while take > 0 && WifiWpa.byteAt bs (take - 1) == 0x20 do
      take := take - 1
  let outLen := if truncated then take + 3 else take
  for i in [:maxWithNul.toNat] do
    let b : UInt8 ←
      if i < take then
        let ch := WifiWpa.byteAt bs i
        pure (if ch >= 0x20 && ch != 0x7F then ch else 0x20)
      else if truncated && i < outLen then
        pure 0x2E -- '.'
      else pure 0
    Hal.wr8 (pa + i.toUInt64) b
  return outLen.toUInt8

private def writeFixedStrAscii (pa maxWithNul : UInt64) (s : String) : BaseIO UInt8 :=
  writeFixedCString pa maxWithNul s.toUTF8

private def isUrlSafeByte (b : UInt8) : Bool :=
  (b >= 0x41 && b <= 0x5A) ||
  (b >= 0x61 && b <= 0x7A) ||
  (b >= 0x30 && b <= 0x39) ||
  b == 0x2D || b == 0x5F || b == 0x2E || b == 0x7E

private def hexUpperNibble (v : UInt8) : UInt8 :=
  let n := v &&& 0x0F
  if n < 10 then 0x30 + n else 0x41 + (n - 10)

def urlEncodeByteArray (bs : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (bs.size * 3)
  for i in [:bs.size] do
    let b := WifiWpa.byteAt bs i
    if isUrlSafeByte b then
      out := out.push b
    else
      out := out.push 0x25 -- '%'
      out := out.push (hexUpperNibble (b >>> 4))
      out := out.push (hexUpperNibble b)
  return out

def jsonEscapeByteArray (bs : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (bs.size * 2)
  for i in [:bs.size] do
    let b := WifiWpa.byteAt bs i
    if b == 0x22 then -- '"'
      out := (out.push 0x5C).push 0x22
    else if b == 0x5C then -- '\'
      out := (out.push 0x5C).push 0x5C
    else if b < 0x20 || b == 0x7F then
      out := out.push 0x20
    else
      out := out.push b
  return out

private def rfc1071Sum (buf : @& ByteArray) (off len : Nat) (init : UInt32 := 0) : UInt32 := Id.run do
  let mut sum := init
  let pairs := len / 2
  for i in [:pairs] do
    let w := ((buf.get! (off + i * 2)).toUInt32 <<< 8) ||| (buf.get! (off + i * 2 + 1)).toUInt32
    sum := sum + w
  if len % 2 == 1 then
    sum := sum + ((buf.get! (off + len - 1)).toUInt32 <<< 8)
  return sum

private def rfc1071Finish (initSum : UInt32) : UInt16 := Id.run do
  let mut s := initSum
  for _ in [:4] do
    let hi := s >>> 16
    if hi == 0 then break
    s := (s &&& 0xFFFF) + hi
  return ~~~s.toUInt16

private def ipv4PseudoSum (srcIp dstIp : UInt32) (proto : UInt8) (l4Len : UInt16) : UInt32 :=
  let m : UInt32 := 0xFFFF
  ((srcIp >>> 16) &&& m) + (srcIp &&& m) +
  ((dstIp >>> 16) &&& m) + (dstIp &&& m) +
  proto.toUInt32 + l4Len.toUInt32

private def writeBe16At (b : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  (b.set! off (v >>> 8).toUInt8).set! (off + 1) v.toUInt8

-- ============================================================================
-- L2 ARP + IPv4 TCP Client + Direct Physical-Buffer HTTP/1.0
-- ============================================================================

def buildArpRequestFrame (myMacHi myMacLo myIp targetIp : UInt32) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 42
  for _ in [:6] do f := f.push 0xFF
  f := SiloPlatform.pushBe16 f myMacHi.toUInt16
  f := SiloPlatform.pushBe32 f myMacLo
  f := SiloPlatform.pushBe16 f 0x0806
  f := SiloPlatform.pushBe16 f 1
  f := SiloPlatform.pushBe16 f 0x0800
  f := (f.push 6).push 4
  f := SiloPlatform.pushBe16 f 1
  f := SiloPlatform.pushBe16 f myMacHi.toUInt16
  f := SiloPlatform.pushBe32 f myMacLo
  f := SiloPlatform.pushBe32 f myIp
  for _ in [:6] do f := f.push 0
  f := SiloPlatform.pushBe32 f targetIp
  return f

def parseArpReplyFor (eth : @& ByteArray) (wantIp : UInt32) : Option (UInt32 × UInt32) :=
  if eth.size < 42 then none
  else if SiloPlatform.read16Be eth 12 != 0x0806 then none
  else if SiloPlatform.read16Be eth 14 != 1 || SiloPlatform.read16Be eth 16 != 0x0800 then none
  else if eth.get! 18 != 6 || eth.get! 19 != 4 then none
  else if SiloPlatform.read16Be eth 20 != 2 then none
  else if SiloPlatform.read32Be eth 28 != wantIp then none
  else some ((SiloPlatform.read16Be eth 22).toUInt32, SiloPlatform.read32Be eth 24)

private partial def arpWaitLoop
    (wRef : IO.Ref WifiKexec.WdevState) (req : @& ByteArray) (nextHop : UInt32)
    (t0 nextTx : UInt64) (rem : Nat) : BaseIO (Option (UInt32 × UInt32)) := do
  if rem == 0 then return none
  Hal.pumpUsbKeepAlive
  let now ← Hal.timeMs
  if now - t0 >= 1800 then return none
  let nextTx' := if now >= nextTx then now + 250 else nextTx
  if now >= nextTx then
    let _ ← WifiKexec.txEthFrame wRef req
  let _ ← WifiKexec.drainTxCmpl wRef
  match ← WifiKexec.pollRxEth wRef with
  | some eth =>
    WifiKexec.maybeReplyArp wRef eth
    match parseArpReplyFor eth nextHop with
    | some (mhi, mlo) =>
      let b1 ← beeperRef.get
      beeperRef.set { b1 with hostMacHi := mhi, hostMacLo := mlo, hostMacIp := nextHop }
      return some (mhi, mlo)
    | none => arpWaitLoop wRef req nextHop t0 nextTx' (rem - 1)
  | none =>
    Hal.delayMs 3
    arpWaitLoop wRef req nextHop t0 nextTx' (rem - 1)

def resolveNextHopMac (wRef : IO.Ref WifiKexec.WdevState) (dstIp : UInt32) : BaseIO (Option (UInt32 × UInt32)) := do
  Modem.netResolveNextHopMac wRef dstIp fun wRef' ip => do
    let w ← wRef'.get
    if !w.active || w.dhcpIp == 0 then return none
    let nextHop :=
      if w.dhcpMask != 0 && (ip &&& w.dhcpMask) == (w.dhcpIp &&& w.dhcpMask) then ip
      else if w.gwIp != 0 then w.gwIp
      else ip
    let b ← beeperRef.get
    if b.hostMacIp == nextHop && (b.hostMacHi != 0 || b.hostMacLo != 0) then
      return some (b.hostMacHi, b.hostMacLo)
    if nextHop == w.gwIp && (w.gwMacHi != 0 || w.gwMacLo != 0) then
      return some (w.gwMacHi, w.gwMacLo)
    let req := buildArpRequestFrame w.myMacHi w.myMacLo w.dhcpIp nextHop
    let t0 ← Hal.timeMs
    arpWaitLoop wRef' req nextHop t0 t0 600

private def pushBe16B (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push v.toUInt8

private def pushBe32B (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

def buildIpv4TcpFrame
    (dstMacHi dstMacLo myMacHi myMacLo srcIp dstIp : UInt32)
    (sport dport : UInt16) (seq ack : UInt32) (flags : UInt8) (win : UInt16)
    (pay : @& ByteArray) (synMss : UInt16 := 1200) : ByteArray := Id.run do
  -- Emit standard 12-byte RFC/Windows-10 TCP SYN options (MSS + NOP + WScale=2 + NOPx2 + SACK_PERM,
  -- 32-byte TCP header / 52-byte IPv4 SYN) so strict DDoS/XDP SYN filters (e.g. mempool.space AS142052)
  -- never drop SYNs for missing options or WScale=0. WScale=2 with win=32768 advertises 128 KB scaled
  -- and remains a full 32 KB even if a peer does not negotiate window scaling.
  let addSynOpts := (flags &&& 0x02) != 0 && pay.size == 0
  let tcpHdrLen : Nat := if addSynOpts then 32 else 20
  let tcpLen : UInt16 := (tcpHdrLen + pay.size).toUInt16
  let totLen : UInt16 := 20 + tcpLen
  let mut f := ByteArray.emptyWithCapacity (14 + totLen.toNat)
  f := pushBe16B f dstMacHi.toUInt16
  f := pushBe32B f dstMacLo
  f := pushBe16B f myMacHi.toUInt16
  f := pushBe32B f myMacLo
  f := pushBe16B f 0x0800
  let ipStart := f.size
  f := (f.push 0x45).push 0x00
  f := pushBe16B f totLen
  let ipId : UInt16 := ((seq ^^^ (flags.toUInt32 <<< 8) ^^^ pay.size.toUInt32) &&& 0xFFFF).toUInt16
  f := pushBe16B f ipId
  f := pushBe16B f 0x4000
  f := (f.push 64).push 6
  f := pushBe16B f 0
  f := pushBe32B f srcIp
  f := pushBe32B f dstIp
  let ipCsum := rfc1071Finish (rfc1071Sum f ipStart 20)
  f := writeBe16At f (ipStart + 10) ipCsum
  let tStart := f.size
  f := pushBe16B f sport
  f := pushBe16B f dport
  f := pushBe32B f seq
  f := pushBe32B f ack
  f := (f.push (if addSynOpts then 0x80 else 0x50)).push flags
  f := pushBe16B f win
  f := pushBe16B f 0
  f := pushBe16B f 0
  if addSynOpts then
    -- 12 bytes standard SYN options: MSS (4B), NOP (1B), WScale=2 (3B), NOPx2 (2B), SACK_PERM (2B)
    f := (((f.push 0x02).push 0x04).push (synMss >>> 8).toUInt8).push (synMss &&& 0xFF).toUInt8
    f := (((f.push 0x01).push 0x03).push 0x03).push 0x02
    f := (((f.push 0x01).push 0x01).push 0x04).push 0x02
  for i in [:pay.size] do
    f := f.push (pay.get! i)
  let psum := ipv4PseudoSum srcIp dstIp 6 tcpLen
  let tCsum := rfc1071Finish (rfc1071Sum f tStart tcpLen.toNat psum)
  writeBe16At f (tStart + 16) tCsum

structure ParsedTcp where
  flags : UInt8
  seq   : UInt32
  ack   : UInt32
  tOff  : Nat
  dOff  : Nat
  len   : Nat

def parseTcpSegmentMeta (eth : @& ByteArray) (wantSrcIp wantDstIp : UInt32) (wantSport wantDport : UInt16) :
    Option ParsedTcp :=
  if eth.size < 54 then none
  else if SiloPlatform.read16Be eth 12 != 0x0800 then none
  else if eth.get! 23 != 6 then none
  else
    let ihl := ((eth.get! 14) &&& 0x0F).toNat * 4
    let ipTot := (SiloPlatform.read16Be eth 16).toNat
    if ihl < 20 || ipTot < ihl + 20 || 14 + ipTot > eth.size then none
    else if SiloPlatform.read32Be eth 26 != wantSrcIp || SiloPlatform.read32Be eth 30 != wantDstIp then none
    else
      let tOff := 14 + ihl
      if SiloPlatform.read16Be eth tOff != wantSport || SiloPlatform.read16Be eth (tOff + 2) != wantDport then none
      else
        let doff := ((eth.get! (tOff + 12) >>> 4) &&& 0x0F).toNat * 4
        if doff < 20 || tOff + doff > 14 + ipTot then none
        else
          let payLen := (14 + ipTot) - (tOff + doff)
          some {
            flags := eth.get! (tOff + 13)
            seq   := SiloPlatform.read32Be eth (tOff + 4)
            ack   := SiloPlatform.read32Be eth (tOff + 8)
            tOff  := tOff + doff
            dOff  := doff
            len   := payLen
          }

private def writeSliceToPhys (dstPa : UInt64) (src : @& ByteArray) (srcOff len : Nat) : BaseIO Unit := do
  for i in [:len] do
    Hal.wr8 (dstPa + i.toUInt64) (src.get! (srcOff + i))

private def matchAsciiLowerAtMem (pa : UInt64) (pos len : Nat) (needleLower : String) : BaseIO Bool := do
  let nb := needleLower.toUTF8
  if pos + nb.size > len then return false
  for i in [:nb.size] do
    let b ← Hal.rd8 (pa + (pos + i).toUInt64)
    let lo := if b >= 0x41 && b <= 0x5A then b + 32 else b
    if lo != nb.get! i then return false
  return true

def scanHttpHeadersExMem (pa : UInt64) (totLen : Nat) : BaseIO (UInt16 × Nat × Bool × Nat × Bool × Bool) := do
  let mut hdrEnd : Nat := 0
  for i in [:totLen] do
    if i + 4 <= totLen then
      let b0 ← Hal.rd8 (pa + i.toUInt64)
      let b1 ← Hal.rd8 (pa + (i + 1).toUInt64)
      let b2 ← Hal.rd8 (pa + (i + 2).toUInt64)
      let b3 ← Hal.rd8 (pa + (i + 3).toUInt64)
      if b0 == 13 && b1 == 10 && b2 == 13 && b3 == 10 then
        hdrEnd := i + 4
        break
  if hdrEnd == 0 then return (0, 0, false, 0, false, false)
  let mut status : UInt16 := 0
  let mut spIdx : Nat := 0
  for i in [:hdrEnd] do
    let b ← Hal.rd8 (pa + i.toUInt64)
    if b == 13 || b == 10 then break
    if b == 0x20 && spIdx == 0 then
      spIdx := i + 1
      break
  if spIdx > 0 && spIdx + 3 <= hdrEnd then
    let c0 ← Hal.rd8 (pa + spIdx.toUInt64)
    let c1 ← Hal.rd8 (pa + (spIdx + 1).toUInt64)
    let c2 ← Hal.rd8 (pa + (spIdx + 2).toUInt64)
    if c0 >= 0x30 && c0 <= 0x39 && c1 >= 0x30 && c1 <= 0x39 && c2 >= 0x30 && c2 <= 0x39 then
      status := ((c0 - 0x30).toNat * 100 + (c1 - 0x30).toNat * 10 + (c2 - 0x30).toNat).toUInt16
  let mut hasCl := false
  let mut clVal : Nat := 0
  let mut isChunked := false
  let mut connClose := false
  for i in [:hdrEnd] do
    if i == 0 || (← Hal.rd8 (pa + (i - 1).toUInt64)) == 10 then
      if ← matchAsciiLowerAtMem pa i hdrEnd "content-length:" then
        hasCl := true
        let mut p := i + 15
        while p < hdrEnd do
          let ch ← Hal.rd8 (pa + p.toUInt64)
          if ch == 0x20 || ch == 0x09 then p := p + 1
          else break
        while p < hdrEnd do
          let ch ← Hal.rd8 (pa + p.toUInt64)
          if ch >= 0x30 && ch <= 0x39 then
            clVal := clVal * 10 + (ch - 0x30).toNat
            p := p + 1
          else break
      else if ← matchAsciiLowerAtMem pa i hdrEnd "transfer-encoding:" then
        let mut p := i + 18
        while p < hdrEnd do
          let ch ← Hal.rd8 (pa + p.toUInt64)
          if ch == 13 || ch == 10 then break
          if ← matchAsciiLowerAtMem pa p hdrEnd "chunked" then
            isChunked := true
            break
          p := p + 1
      else if ← matchAsciiLowerAtMem pa i hdrEnd "connection:" then
        let mut p := i + 11
        while p < hdrEnd do
          let ch ← Hal.rd8 (pa + p.toUInt64)
          if ch == 13 || ch == 10 then break
          if ← matchAsciiLowerAtMem pa p hdrEnd "close" then
            connClose := true
            break
          p := p + 1
  return (status, hdrEnd, hasCl, clVal, isChunked, connClose)

def isChunkedBodyCompleteMem (pa : UInt64) (hdrEnd rxLen : Nat) : BaseIO Bool := do
  let mut pos := hdrEnd
  for _ in [:2048] do
    if pos >= rxLen then return false
    let mut eol : Nat := 0
    for i in [pos:rxLen] do
      if i + 1 < rxLen then
        let b0 ← Hal.rd8 (pa + i.toUInt64)
        let b1 ← Hal.rd8 (pa + (i + 1).toUInt64)
        if b0 == 13 && b1 == 10 then
          eol := i
          break
    if eol == 0 && !(pos + 1 < rxLen && (← Hal.rd8 (pa + pos.toUInt64)) == 13) then
      return false
    let mut p := pos
    while p < eol do
      let ch ← Hal.rd8 (pa + p.toUInt64)
      if ch == 0x20 || ch == 0x09 then p := p + 1 else break
    let mut cLen : Nat := 0
    let mut digs : Nat := 0
    while p < eol do
      let ch ← Hal.rd8 (pa + p.toUInt64)
      if ch >= 0x30 && ch <= 0x39 then
        cLen := cLen * 16 + (ch - 0x30).toNat; digs := digs + 1; p := p + 1
      else if ch >= 0x61 && ch <= 0x66 then
        cLen := cLen * 16 + (ch - 0x57).toNat; digs := digs + 1; p := p + 1
      else if ch >= 0x41 && ch <= 0x46 then
        cLen := cLen * 16 + (ch - 0x37).toNat; digs := digs + 1; p := p + 1
      else
        break
    if digs == 0 then return false
    pos := eol + 2
    if cLen == 0 then
      -- Final chunk reached: wait for terminating CRLF (or trailers + CRLFCRLF)
      if pos + 2 <= rxLen && (← Hal.rd8 (pa + pos.toUInt64)) == 13 && (← Hal.rd8 (pa + (pos + 1).toUInt64)) == 10 then
        return true
      for j in [pos:rxLen] do
        if j + 4 <= rxLen then
          if (← Hal.rd8 (pa + j.toUInt64)) == 13 && (← Hal.rd8 (pa + (j + 1).toUInt64)) == 10 &&
             (← Hal.rd8 (pa + (j + 2).toUInt64)) == 13 && (← Hal.rd8 (pa + (j + 3).toUInt64)) == 10 then
            return true
      return false
    if pos + cLen + 2 > rxLen then return false
    pos := pos + cLen + 2
  return false

/-- Decodes HTTP/1.1 `Transfer-Encoding: chunked` framing in-place inside `[pa, pa + len)`.
    Strictly forward-advancing (`dst <= src`, bounded 2048 chunks); returns `some outLen`
    on valid chunked framing ending in `0\r\n`, or `none` if malformed/truncated. -/
private def dechunkInPlaceMem (pa : UInt64) (len : Nat) : BaseIO (Option Nat) := do
  let mut src : Nat := 0
  let mut dst : Nat := 0
  for _ in [:2048] do
    if src >= len then return none
    let mut eol : Nat := 0
    let mut foundEol := false
    for i in [src:len] do
      if i + 1 < len then
        let b0 ← Hal.rd8 (pa + i.toUInt64)
        let b1 ← Hal.rd8 (pa + (i + 1).toUInt64)
        if b0 == 13 && b1 == 10 then
          eol := i
          foundEol := true
          break
    if !foundEol then return none
    let mut p := src
    while p < eol do
      let ch ← Hal.rd8 (pa + p.toUInt64)
      if ch == 0x20 || ch == 0x09 then p := p + 1 else break
    let mut cLen : Nat := 0
    let mut digs : Nat := 0
    while p < eol do
      let ch ← Hal.rd8 (pa + p.toUInt64)
      if ch >= 0x30 && ch <= 0x39 then
        cLen := cLen * 16 + (ch - 0x30).toNat; digs := digs + 1; p := p + 1
      else if ch >= 0x61 && ch <= 0x66 then
        cLen := cLen * 16 + (ch - 0x57).toNat; digs := digs + 1; p := p + 1
      else if ch >= 0x41 && ch <= 0x46 then
        cLen := cLen * 16 + (ch - 0x37).toNat; digs := digs + 1; p := p + 1
      else
        break
    if digs == 0 then return none
    src := eol + 2
    if cLen == 0 then
      return some dst
    if src + cLen > len then return none
    for _ in [:cLen] do
      let b ← Hal.rd8 (pa + src.toUInt64)
      Hal.wr8 (pa + dst.toUInt64) b
      src := src + 1
      dst := dst + 1
    if src + 2 <= len && (← Hal.rd8 (pa + src.toUInt64)) == 13 && (← Hal.rd8 (pa + (src + 1).toUInt64)) == 10 then
      src := src + 2
    else
      return none
  return none

private def resolveBodyLenMem (pa : UInt64) (hdrEnd rxLen : Nat) (isChunked : Bool) : BaseIO (Option Nat) := do
  if hdrEnd == 0 || rxLen <= hdrEnd then return none
  let rawLen := rxLen - hdrEnd
  if !isChunked then return some rawLen
  dechunkInPlaceMem (pa + hdrEnd.toUInt64) rawLen

private def scanHttpHeadersMem (pa : UInt64) (totLen : Nat) : BaseIO (UInt16 × Nat × Bool × Nat) := do
  let (st, he, hcl, cl, _, _) ← scanHttpHeadersExMem pa totLen
  return (st, he, hcl, cl)

structure TcpRxAcc where
  srvSeq    : UInt32
  rxLen     : Nat := 0
  hdrEnd    : Nat := 0
  status    : UInt16 := 0
  hasCl     : Bool := false
  clVal     : Nat := 0
  isChunked : Bool := false
  connClose : Bool := false
  peerFin   : Bool := false
  done      : Bool := false
  deriving Nonempty

def handleHttpRxSegment
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo dstIp : UInt32)
    (sport dstPort : UInt16) (mySeq : UInt32)
    (rxBufPa : UInt64) (rxCap : Nat) (acc0 : TcpRxAcc)
    (seg : ParsedTcp) (eth : @& ByteArray) (sendAck : Bool := true) : BaseIO (Bool × TcpRxAcc) := do
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return (false, acc0)
  let mut acc := acc0
  let mut rxHappened := false
  if seg.len > 0 then
    if seg.seq == acc.srvSeq then
      let space := if rxCap > acc.rxLen then rxCap - acc.rxLen else 0
      let take := if seg.len <= space then seg.len else space
      if take > 0 then
        writeSliceToPhys (rxBufPa + acc.rxLen.toUInt64) eth seg.tOff take
      acc := { acc with rxLen := acc.rxLen + take, srvSeq := acc.srvSeq + seg.len.toUInt32 }
      rxHappened := true
    else if seg.seq < acc.srvSeq && (acc.srvSeq - seg.seq).toNat < seg.len then
      let skip := (acc.srvSeq - seg.seq).toNat
      let remLen := seg.len - skip
      let space := if rxCap > acc.rxLen then rxCap - acc.rxLen else 0
      let take := if remLen <= space then remLen else space
      if take > 0 then
        writeSliceToPhys (rxBufPa + acc.rxLen.toUInt64) eth (seg.tOff + skip) take
      acc := { acc with rxLen := acc.rxLen + take, srvSeq := acc.srvSeq + remLen.toUInt32 }
      rxHappened := true
    if acc.hdrEnd == 0 && acc.rxLen >= 16 then
      let (st, he, hcl, cl, isChk, cClose) ← scanHttpHeadersExMem rxBufPa acc.rxLen
      if he > 0 then
        acc := { acc with hdrEnd := he, status := st, hasCl := hcl, clVal := cl, isChunked := isChk, connClose := cClose }
    if sendAck then
      let empty := ByteArray.emptyWithCapacity 0
      let ackFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort mySeq acc.srvSeq 0x10 65535 empty
      let _ ← Modem.netTxEth wRef ackFrm
  if acc.hdrEnd > 0 && ((acc.hasCl && acc.rxLen >= acc.hdrEnd + acc.clVal) || acc.status == 204 || acc.status == 304) then
    acc := { acc with done := true }
  else if acc.hdrEnd > 0 && !acc.hasCl && acc.isChunked && (← isChunkedBodyCompleteMem rxBufPa acc.hdrEnd acc.rxLen) then
    acc := { acc with done := true }
  else if (seg.flags &&& 0x04) != 0 then
    acc := { acc with done := true, peerFin := true }
  else if (seg.flags &&& 0x01) != 0 then
    let srv' := acc.srvSeq + 1
    let empty := ByteArray.emptyWithCapacity 0
    let finAck := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
      sport dstPort mySeq srv' 0x11 65535 empty
    let _ ← Modem.netTxEth wRef finAck
    acc := { acc with srvSeq := srv', done := true, peerFin := true }
  return (rxHappened, acc)

private def idleWaitOrPumpModem : BaseIO Unit := do
  if ← Modem.isBringupFastSpin then
    Modem.pumpUdlSliceFromNetWait
  else
    Hal.delayMs 1

private partial def synWaitLoop
    (wRef : IO.Ref WifiKexec.WdevState) (synFrm : @& ByteArray)
    (dstIp myIp : UInt32) (dstPort sport : UInt16) (mySeq0 : UInt32)
    (t0 nextSyn : UInt64) (rem : Nat)
    (rxAny rxDst : UInt32 := 0) (lastFlags : UInt8 := 0) (nonMatchRem : Nat := 8192) :
    BaseIO (Option UInt32 × UInt32 × UInt32 × UInt8) := do
  if rem == 0 || nonMatchRem == 0 then return (none, rxAny, rxDst, lastFlags)
  Hal.pumpUsbKeepAlive
  let now ← Hal.timeMs
  if now - t0 >= 2500 then return (none, rxAny, rxDst, lastFlags)
  let nextSyn' := if now >= nextSyn then now + 750 else nextSyn
  if now >= nextSyn then
    let _ ← Modem.netTxEth wRef synFrm
  Modem.netDrainTxCmpl wRef
  match ← Modem.netPollRxEth wRef with
  | some eth =>
    Modem.netMaybeReplyArp wRef eth
    let fromDst := eth.size >= 34 && SiloPlatform.read16Be eth 12 == 0x0800 && SiloPlatform.read32Be eth 26 == dstIp
    let rxDst' := if fromDst then rxDst + 1 else rxDst
    match parseTcpSegmentMeta eth dstIp myIp dstPort sport with
    | some seg =>
      if (seg.flags &&& 0x12) == 0x12 && seg.ack == mySeq0 then
        return (some (seg.seq + 1), rxAny + 1, rxDst', seg.flags)
      synWaitLoop wRef synFrm dstIp myIp dstPort sport mySeq0 t0 nextSyn' rem (rxAny + 1) rxDst' seg.flags (nonMatchRem - 1)
    | none =>
      -- Do not burn idle poll budget (`rem`) while draining stale RX packets (e.g. post-UDP flood)
      synWaitLoop wRef synFrm dstIp myIp dstPort sport mySeq0 t0 nextSyn' rem (rxAny + 1) rxDst' lastFlags (nonMatchRem - 1)
  | none =>
    idleWaitOrPumpModem
    synWaitLoop wRef synFrm dstIp myIp dstPort sport mySeq0 t0 nextSyn' (rem - 1) rxAny rxDst lastFlags nonMatchRem

private def pollHttpRx
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo dstIp myIp : UInt32)
    (sport dstPort : UInt16) (mySeq : UInt32) (reqFrm : @& ByteArray)
    (rxBufPa : UInt64) (rxCap : Nat)
    (t0 : UInt64) (acc0 : TcpRxAcc) (maxPolls : UInt32) : BaseIO TcpRxAcc := do
  let mut acc := acc0
  let mut lastRxMs := t0
  let mut nextRetxMs := t0 + 1500
  let mut rem := maxPolls
  let mut emptySpins : UInt32 := 0
  let empty := ByteArray.emptyWithCapacity 0
  let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return acc0
  while rem > 0 && !acc.done do
    rem := rem - 1
    if (rem &&& 15) == 0 then
      Hal.pumpUsbKeepAlive
    let now ← Hal.timeMs
    if now - t0 >= 4500 then break
    if acc.rxLen > 0 && now - lastRxMs >= 900 then break
    if acc.rxLen == 0 && now >= nextRetxMs then
      nextRetxMs := now + 1500
      let _ ← Modem.netTxEth wRef reqFrm
    Modem.netDrainTxCmpl wRef
    let mut burstSegs : UInt32 := 0
    let mut needAck : Bool := false
    for _ in [:32] do
      if acc.done then break
      match ← Modem.netPollRxEth wRef with
      | some eth =>
        emptySpins := 0
        Modem.netMaybeReplyArp wRef eth
        match parseTcpSegmentMeta eth dstIp myIp dstPort sport with
        | some seg =>
          let (rxOk, acc') ← handleHttpRxSegment wRef dstMacHi dstMacLo dstIp sport dstPort mySeq
            rxBufPa rxCap acc seg eth false
          if rxOk then
            lastRxMs := now
            burstSegs := burstSegs + 1
            needAck := true
          else if seg.len > 0 then
            -- Out-of-order / duplicate segment: ACK immediately to trigger fast retransmit
            needAck := true
            acc := acc'
            break
          acc := acc'
          if burstSegs >= 8 then break
        | none => pure ()
      | none => break
    if needAck && !acc.done then
      let ackFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort mySeq acc.srvSeq 0x10 65535 empty
      let _ ← Modem.netTxEth wRef ackFrm
    if burstSegs == 0 && !acc.done then
      emptySpins := emptySpins + 1
      if emptySpins >= 64 then
        emptySpins := 0
        idleWaitOrPumpModem
  return acc

private def httpRequestAfterSyn
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo dstIp myIp : UInt32)
    (sport dstPort : UInt16) (mySeq0 srvSeq0 : UInt32)
    (reqBytes : @& ByteArray) (rxBufPa : UInt64) (rxCap : Nat) : BaseIO (UInt16 × Nat × Nat) := do
  let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return (0, 0, 0)
  let empty := ByteArray.emptyWithCapacity 0
  let ackFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
    sport dstPort mySeq0 srvSeq0 0x10 65535 empty
  let _ ← Modem.netTxEth wRef ackFrm
  let wReq ← wRef.get
  let reqProf ← WifiKexec.getActiveProfile
  let reqTxMask := reqProf.txItems - 1
  let reqTxSlot := wReq.txSlot &&& reqTxMask
  let reqTxPa := reqProf.txDataPoolPa + reqTxSlot.toUInt64 * 2048
  let reqFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
    sport dstPort mySeq0 srvSeq0 0x18 65535 reqBytes
  let _ ← Modem.netTxEth wRef reqFrm
  let mySeq := mySeq0 + reqBytes.size.toUInt32

  let tRx0 ← Hal.timeMs
  let acc ← pollHttpRx wRef dstMacHi dstMacLo dstIp myIp sport dstPort mySeq reqFrm rxBufPa rxCap
    tRx0 { srvSeq := srvSeq0 } 4800

  Modem.netDrainTxCmpl wRef
  if wReq.active then
    Hal.memzero reqTxPa 2048
    Hal.dcacheCivac reqTxPa 2048

  if acc.hdrEnd == 0 || acc.rxLen <= acc.hdrEnd then
    return (acc.status, 0, 0)
  return (acc.status, acc.hdrEnd, acc.rxLen - acc.hdrEnd)

def httpRequestToPhysBufOnce
    (wRef : IO.Ref WifiKexec.WdevState) (dstIp : UInt32) (dstPort : UInt16)
    (reqBytes : @& ByteArray) (rxBufPa : UInt64) (rxCap : Nat) : BaseIO (UInt16 × Nat × Nat) := do
  if reqBytes.size == 0 || reqBytes.size > 1460 then return (0, 0, 0)
  match ← resolveNextHopMac wRef dstIp with
  | none => return (0, 0, 0)
  | some (dstMacHi, dstMacLo) =>
    let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return (0, 0, 0)
    let sport ← nextEphemPort
    let iss ← Drbg.nextUInt32 0x42450000 sport.toUInt64
    let mySeq0 : UInt32 := iss + 1
    let empty := ByteArray.emptyWithCapacity 0
    let synFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
      sport dstPort iss 0 0x02 65535 empty
    let tSyn0 ← Hal.timeMs
    match ← synWaitLoop wRef synFrm dstIp myIp dstPort sport mySeq0 tSyn0 tSyn0 900 with
    | (none, _, _, _) => return (0, 0, 0)
    | (some srvSeq0, _, _, _) =>
      httpRequestAfterSyn wRef dstMacHi dstMacLo dstIp myIp sport dstPort mySeq0 srvSeq0 reqBytes rxBufPa rxCap

def httpRequestToPhysBuf
    (wRef : IO.Ref WifiKexec.WdevState) (dstIp : UInt32) (dstPort : UInt16)
    (reqBytes : @& ByteArray) (rxBufPa : UInt64) (rxCap : Nat) : BaseIO (UInt16 × Nat × Nat) := do
  let r1 ← httpRequestToPhysBufOnce wRef dstIp dstPort reqBytes rxBufPa rxCap
  if r1.1 != 0 then return r1
  Hal.delayMs 80
  httpRequestToPhysBufOnce wRef dstIp dstPort reqBytes rxBufPa rxCap

-- ============================================================================
-- Pure-Lean UDP/53 DNS A-Record Resolver + TLS 1.3 HTTPS Transport
-- ============================================================================

def buildIpv4UdpFrame
    (dstMacHi dstMacLo myMacHi myMacLo srcIp dstIp : UInt32)
    (sport dport : UInt16) (pay : @& ByteArray) : ByteArray := Id.run do
  let udpLen : UInt16 := (8 + pay.size).toUInt16
  let totLen : UInt16 := 20 + udpLen
  let mut f := ByteArray.emptyWithCapacity (14 + totLen.toNat)
  f := pushBe16B f dstMacHi.toUInt16
  f := pushBe32B f dstMacLo
  f := pushBe16B f myMacHi.toUInt16
  f := pushBe32B f myMacLo
  f := pushBe16B f 0x0800
  let ipStart := f.size
  f := (f.push 0x45).push 0x00
  f := pushBe16B f totLen
  f := pushBe16B f 0x444E
  f := pushBe16B f 0x4000
  f := (f.push 64).push 17
  f := pushBe16B f 0
  f := pushBe32B f srcIp
  f := pushBe32B f dstIp
  let ipCsum := rfc1071Finish (rfc1071Sum f ipStart 20)
  f := writeBe16At f (ipStart + 10) ipCsum
  let uStart := f.size
  f := pushBe16B f sport
  f := pushBe16B f dport
  f := pushBe16B f udpLen
  f := pushBe16B f 0
  for i in [:pay.size] do
    f := f.push (pay.get! i)
  let psum := ipv4PseudoSum srcIp dstIp 17 udpLen
  let uCsum := rfc1071Finish (rfc1071Sum f uStart udpLen.toNat psum)
  let finalCsum := if uCsum == 0 then 0xFFFF else uCsum
  writeBe16At f (uStart + 6) finalCsum

def parseIpv4Literal? (bs : @& ByteArray) : Option UInt32 := Id.run do
  if bs.size < 7 || bs.size > 15 then return none
  let mut octs : List UInt32 := []
  let mut cur : Nat := 0
  let mut digits : Nat := 0
  for i in [:bs.size] do
    let b := bs.get! i
    if b >= 0x30 && b <= 0x39 then
      cur := cur * 10 + (b - 0x30).toNat
      digits := digits + 1
      if cur > 255 || digits > 3 then return none
    else if b == 0x2E then
      if digits == 0 then return none
      octs := octs ++ [cur.toUInt32]
      cur := 0
      digits := 0
    else
      return none
  if digits == 0 then return none
  octs := octs ++ [cur.toUInt32]
  match octs with
  | [a, b, c, d] => some ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d)
  | _ => none

def buildDnsQueryA (txId : UInt16) (host : @& ByteArray) : Option ByteArray := Id.run do
  if host.size == 0 || host.size > 253 then return none
  let mut q := ByteArray.emptyWithCapacity (20 + host.size)
  q := pushBe16B q txId
  q := pushBe16B q 0x0100 -- RD=1
  q := pushBe16B q 1      -- QDCOUNT=1
  q := pushBe16B q 0
  q := pushBe16B q 0
  q := pushBe16B q 0
  let mut lblStart : Nat := 0
  let mut hasLabel := false
  for i in [:host.size + 1] do
    let atEnd := i == host.size
    let b : UInt8 := if atEnd then 0x2E else host.get! i
    if b == 0x2E then
      let lLen := i - lblStart
      if lLen == 0 || lLen > 63 then
        if atEnd && i > 0 && hasLabel then pure ()
        else return none
      else
        q := q.push lLen.toUInt8
        for k in [:lLen] do
          q := q.push (host.get! (lblStart + k))
        hasLabel := true
      lblStart := i + 1
  if !hasLabel then return none
  q := q.push 0
  q := pushBe16B q 1 -- QTYPE A
  q := pushBe16B q 1 -- QCLASS IN
  return some q

private def skipDnsName (pkt : @& ByteArray) (pos0 : Nat) : Nat := Id.run do
  let mut pos := pos0
  for _ in [:64] do
    if pos >= pkt.size then return pkt.size
    let b := pkt.get! pos
    if b == 0 then return pos + 1
    if (b &&& 0xC0) == 0xC0 then
      return if pos + 2 <= pkt.size then pos + 2 else pkt.size
    pos := pos + 1 + b.toNat
  return pos

def parseDnsAnswerAAt (pkt : @& ByteArray) (wantTxId : UInt16) (pickIdx : Nat := 0) : Option UInt32 := Id.run do
  if pkt.size < 12 then return none
  if SiloPlatform.read16Be pkt 0 != wantTxId then return none
  let f0 := pkt.get! 2
  let f1 := pkt.get! 3
  if (f0 &&& 0x80) == 0 || (f1 &&& 0x0F) != 0 then return none
  let qd := (SiloPlatform.read16Be pkt 4).toNat
  let an := (SiloPlatform.read16Be pkt 6).toNat
  if an == 0 then return none
  let mut pos : Nat := 12
  for _ in [:qd] do
    pos := skipDnsName pkt pos
    pos := pos + 4
    if pos > pkt.size then return none
  let mut firstIp : Option UInt32 := none
  let mut seen : Nat := 0
  for _ in [:an] do
    pos := skipDnsName pkt pos
    if pos + 10 > pkt.size then return firstIp
    let rtype  := SiloPlatform.read16Be pkt pos
    let rclass := SiloPlatform.read16Be pkt (pos + 2)
    let rdlen  := (SiloPlatform.read16Be pkt (pos + 8)).toNat
    pos := pos + 10
    if pos + rdlen > pkt.size then return firstIp
    if rtype == 1 && rclass == 1 && rdlen == 4 then
      let ip := SiloPlatform.read32Be pkt pos
      if firstIp.isNone then firstIp := some ip
      if seen == pickIdx then return some ip
      seen := seen + 1
    pos := pos + rdlen
  return firstIp

def parseDnsAnswerA (pkt : @& ByteArray) (wantTxId : UInt16) : Option UInt32 :=
  parseDnsAnswerAAt pkt wantTxId 0

private def sliceBytes (ba : @& ByteArray) (s e : Nat) : ByteArray := Id.run do
  let stop := if e < ba.size then e else ba.size
  if s >= stop then return ByteArray.emptyWithCapacity 0
  let mut out := ByteArray.emptyWithCapacity (stop - s)
  for i in [s:stop] do
    out := out.push (ba.get! i)
  return out

def parseUdpDnsReplyFor (eth : @& ByteArray) (wantDnsIp wantMyIp : UInt32) (wantPort txId : UInt16)
    (pickIdx : Nat := 0) : Option UInt32 :=
  if eth.size < 54 then none
  else if SiloPlatform.read16Be eth 12 != 0x0800 then none
  else if eth.get! 23 != 17 then none
  else
    let ihl := ((eth.get! 14) &&& 0x0F).toNat * 4
    let ipTot := (SiloPlatform.read16Be eth 16).toNat
    if ihl < 20 || ipTot < ihl + 8 || 14 + ipTot > eth.size then none
    else if SiloPlatform.read32Be eth 26 != wantDnsIp || SiloPlatform.read32Be eth 30 != wantMyIp then none
    else
      let uOff := 14 + ihl
      if SiloPlatform.read16Be eth uOff != 53 || SiloPlatform.read16Be eth (uOff + 2) != wantPort then none
      else
        let payOff := uOff + 8
        let payLen := (14 + ipTot) - payOff
        let sub := sliceBytes eth payOff (payOff + payLen)
        parseDnsAnswerAAt sub txId pickIdx

private partial def dnsWaitLoop
    (wRef : IO.Ref WifiKexec.WdevState) (frm : @& ByteArray) (dnsIp myIp : UInt32)
    (sport txId : UInt16) (t0 nextTx : UInt64) (rem : Nat) (pickIdx : Nat := 0) : BaseIO (Option UInt32) := do
  if rem == 0 then return none
  Hal.pumpUsbKeepAlive
  let now ← Hal.timeMs
  if now - t0 >= 1800 then return none
  let nextTx' := if now >= nextTx then now + 450 else nextTx
  if now >= nextTx then
    let _ ← Modem.netTxEth wRef frm
  Modem.netDrainTxCmpl wRef
  match ← Modem.netPollRxEth wRef with
  | some eth =>
    Modem.netMaybeReplyArp wRef eth
    match parseUdpDnsReplyFor eth dnsIp myIp sport txId pickIdx with
    | some ip => return some ip
    | none => dnsWaitLoop wRef frm dnsIp myIp sport txId t0 nextTx' (rem - 1) pickIdx
  | none =>
    idleWaitOrPumpModem
    dnsWaitLoop wRef frm dnsIp myIp sport txId t0 nextTx' (rem - 1) pickIdx

private def resolveDnsAOn
    (wRef : IO.Ref WifiKexec.WdevState) (host : @& ByteArray)
    (myIp myMacHi myMacLo dnsIp : UInt32) (pickIdx : Nat := 0) : BaseIO (Option UInt32) := do
  let some (dstMacHi, dstMacLo) ← resolveNextHopMac wRef dnsIp
    | return none
  let txId : UInt16 := ((← Drbg.nextUInt32 0x444E5351 (dnsIp.toUInt64 + pickIdx.toUInt64)) &&& 0xFFFF).toUInt16
  let some q := buildDnsQueryA txId host
    | return none
  let sport ← nextEphemPort
  let frm := buildIpv4UdpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dnsIp sport 53 q
  let t0 ← Hal.timeMs
  dnsWaitLoop wRef frm dnsIp myIp sport txId t0 t0 700 pickIdx

def resolveDnsAAt (wRef : IO.Ref WifiKexec.WdevState) (host : @& ByteArray) (pickIdx : Nat := 0) : BaseIO (Option UInt32) := do
  if let some lit := parseIpv4Literal? host then
    return some lit
  let some (myIp, myMacHi, myMacLo, _, cfgDns) ← Modem.netCfg wRef | return none
  let w ← wRef.get
  let dnsIp : UInt32 :=
    if w.active && w.dhcpIp != 0 then (if w.dnsIp != 0 then w.dnsIp else 0x01010101)
    else if cfgDns != 0 then cfgDns
    else 0x01010101
  match ← resolveDnsAOn wRef host myIp myMacHi myMacLo dnsIp pickIdx with
  | some ip => return some ip
  | none =>
    if dnsIp != 0x01010101 then
      if w.active && w.dhcpIp != 0 && w.gwIp != 0 then
        if (← resolveNextHopMac wRef w.gwIp).isNone then
          return none
      resolveDnsAOn wRef host myIp myMacHi myMacLo 0x01010101 pickIdx
    else
      return none

def resolveDnsA (wRef : IO.Ref WifiKexec.WdevState) (host : @& ByteArray) : BaseIO (Option UInt32) :=
  resolveDnsAAt wRef host 0

structure TlsRxAcc where
  mySeq       : UInt32
  srvSeq      : UInt32
  rxLen       : Nat := 0
  hdrEnd      : Nat := 0
  status      : UInt16 := 0
  hasCl       : Bool := false
  clVal       : Nat := 0
  isChunked   : Bool := false
  connClose   : Bool := false
  peerFin     : Bool := false
  sentReq     : Bool := false
  done        : Bool := false
  tlsErr      : UInt32 := 0
  oooSegs     : List (UInt32 × ByteArray) := []
  unackedSeq  : UInt32 := 0
  unackedData : ByteArray := ByteArray.emptyWithCapacity 0
  lastTxMs    : UInt64 := 0
  lastAckProbeMs : UInt64 := 0
  inSegs      : UInt32 := 0
  oooInCnt    : UInt32 := 0
  dupCnt      : UInt32 := 0
  retxCnt     : UInt32 := 0
  maxSegLen   : UInt32 := 0
  maxAck      : UInt32 := 0
  zeroAckCnt  : UInt32 := 0
  nonMatchCnt : UInt32 := 0
  seenFlags   : UInt8  := 0
  deriving Nonempty

initialize wanPushAccRef : IO.Ref TlsRxAcc ← IO.mkRef { mySeq := 0, srvSeq := 0 }
initialize tlsDiagRef : IO.Ref String ← IO.mkRef ""

def getLastTlsDiag : BaseIO String :=
  tlsDiagRef.get

private def insertOooSeg (segs : List (UInt32 × ByteArray)) (seq : UInt32) (data : ByteArray) : List (UInt32 × ByteArray) :=
  if data.size == 0 || segs.length >= 48 then segs
  else if segs.any (fun p => p.1 == seq) then segs
  else (seq, data) :: segs

private def popReadyOooSeg (srvSeq : UInt32) (segs : List (UInt32 × ByteArray))
    : Option (ByteArray × Nat × Nat × List (UInt32 × ByteArray)) := Id.run do
  let mut kept : List (UInt32 × ByteArray) := []
  let mut found : Option (ByteArray × Nat × Nat) := none
  for (oSeq, oData) in segs do
    let oSkip := (srvSeq - oSeq).toNat
    if found.isNone && oSkip < oData.size then
      found := some (oData, oSkip, oData.size - oSkip)
    else if oSkip >= oData.size && oSkip < 65536 then
      pure () -- fully covered by srvSeq already; drop stale entry
    else
      kept := (oSeq, oData) :: kept
  match found with
  | some (d, sk, nl) => some (d, sk, nl, kept.reverse)
  | none => none

private def appendUnacked (acc : TlsRxAcc) (startSeq : UInt32) (bytes : @& ByteArray) (now : UInt64) : TlsRxAcc :=
  if bytes.size == 0 then acc
  else if acc.unackedData.size == 0 then
    { acc with unackedSeq := startSeq, unackedData := bytes, lastTxMs := now }
  else if acc.unackedData.size + bytes.size <= 4096 then
    let merged := Id.run do
      let mut out := ByteArray.emptyWithCapacity (acc.unackedData.size + bytes.size)
      for i in [:acc.unackedData.size] do out := out.push (acc.unackedData.get! i)
      for i in [:bytes.size] do out := out.push (bytes.get! i)
      out
    { acc with unackedData := merged, lastTxMs := now }
  else
    { acc with lastTxMs := now }

private def trimUnacked (acc : TlsRxAcc) (ackNum : UInt32) : TlsRxAcc :=
  if acc.unackedData.size == 0 then acc
  else
    let acked := (ackNum - acc.unackedSeq).toNat
    if acked == 0 || acked > acc.unackedData.size then acc
    else if acked == acc.unackedData.size then
      { acc with unackedSeq := ackNum, unackedData := ByteArray.emptyWithCapacity 0 }
    else
      { acc with unackedSeq := ackNum, unackedData := sliceBytes acc.unackedData acked acc.unackedData.size }

def sendTcpDataChunked
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo myMacHi myMacLo myIp dstIp : UInt32)
    (sport dstPort : UInt16) (mySeq0 srvSeq : UInt32) (bytes : @& ByteArray) : BaseIO UInt32 := do
  let mut seq := mySeq0
  let mut off : Nat := 0
  while off < bytes.size do
    let rem := bytes.size - off
    let chunk := if rem <= 1200 then rem else 1200
    let sub := sliceBytes bytes off (off + chunk)
    let frm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp sport dstPort seq srvSeq 0x18 32768 sub
    let _ ← Modem.netTxEth wRef frm
    seq := seq + chunk.toUInt32
    off := off + chunk
  return seq

private def readTlsPendingBytes (pendLen : Nat) : BaseIO ByteArray := do
  let mut off : Nat := 0
  let mut out := ByteArray.emptyWithCapacity pendLen
  while off < pendLen do
    let rem := pendLen - off
    let want := if rem <= 1200 then rem else 1200
    let got := (← Tls13.tlsReadTxChunk off.toUInt32 want.toUInt32).toNat
    if got == 0 then break
    let chunkBytes ← Tls13.readTxBytes got
    Tls13.zeroTx got
    for i in [:chunkBytes.size] do out := out.push (chunkBytes.get! i)
    off := off + got
  return out

private def concatBytes (a b : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (a.size + b.size)
  for i in [:a.size] do out := out.push (a.get! i)
  for i in [:b.size] do out := out.push (b.get! i)
  out

private def flushTlsPendingTx
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo myMacHi myMacLo myIp dstIp : UInt32)
    (sport dstPort : UInt16) (mySeq0 srvSeq : UInt32) (pendLen : Nat) : BaseIO (UInt32 × ByteArray) := do
  let sentAll ← readTlsPendingBytes pendLen
  let seq ← sendTcpDataChunked wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp sport dstPort mySeq0 srvSeq sentAll
  return (seq, sentAll)

def fillTlsEntropy (sport iss : UInt32) (devKey : UInt64) : BaseIO Unit := do
  let rxPa ← Tls13.tlsRxPaRef.get
  let dom : UInt64 := (sport.toUInt64 <<< 32) ||| iss.toUInt64
  Drbg.reseed devKey dom rxPa 0x42454550
  Drbg.fillPhys (rxPa + 128) 64 devKey dom

private def feedTlsBytes
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo myMacHi myMacLo myIp dstIp : UInt32)
    (sport dstPort : UInt16) (reqBytes : @& ByteArray)
    (rxBufPa : UInt64) (rxCap : Nat) (acc0 : TlsRxAcc)
    (src : @& ByteArray) (srcOff srcLen : Nat) : BaseIO TlsRxAcc := do
  let mut acc := acc0
  let mut pos : Nat := 0
  while pos < srcLen && !acc.done do
    Hal.pumpUsbKeepAlive
    let rem := srcLen - pos
    let take := if rem <= 1500 then rem else 1500
    Tls13.writeRxSlice 0 src (srcOff + pos) take
    let fr ← Tls13.tlsFeedRx take.toUInt32
    Tls13.zeroRx take
    if !fr.ok then
      let err := (← Tls13.tlsLastError).toUInt32
      acc := { acc with tlsErr := err, done := true }
      break
    let st := fr.state
    let txPend := fr.txLen.toNat
    let mut ptAv := fr.ptLen.toNat
    let cons := fr.consumed.toNat
    let mut pendBytes := ByteArray.emptyWithCapacity 0
    if txPend > 0 then
      pendBytes ← readTlsPendingBytes txPend
    while ptAv > 0 do
      let want := if ptAv <= 1500 then ptAv else 1500
      let got := (← Tls13.tlsReadPtChunk want.toUInt32).toNat
      if got == 0 then break
      let space := if rxCap > acc.rxLen then rxCap - acc.rxLen else 0
      let cp := if got <= space then got else space
      if cp > 0 then
        Tls13.copyTxToPhys (rxBufPa + acc.rxLen.toUInt64) cp
        acc := { acc with rxLen := acc.rxLen + cp }
      Tls13.zeroTx got
      ptAv := ptAv - got
    if acc.hdrEnd == 0 && acc.rxLen >= 16 then
      let (hst, he, hcl, cl, isChk, cClose) ← scanHttpHeadersExMem rxBufPa acc.rxLen
      if he > 0 then
        acc := { acc with hdrEnd := he, status := hst, hasCl := hcl, clVal := cl, isChunked := isChk, connClose := cClose }
    if st == Tls13.stEstablished && !acc.sentReq then
      let mut encAll := ByteArray.emptyWithCapacity (reqBytes.size + 64)
      let mut reqOff : Nat := 0
      let mut encFail := false
      while reqOff < reqBytes.size do
        let rem := reqBytes.size - reqOff
        let chunkLen := if rem <= 1400 then rem else 1400
        Tls13.writeRxSlice 0 reqBytes reqOff chunkLen
        let rsz := (← Tls13.tlsEncryptAppDataRx chunkLen.toUInt32).toNat
        Tls13.zeroRx chunkLen
        if rsz == 0 then
          encFail := true
          break
        let chunkEnc ← Tls13.readTxBytes rsz
        Tls13.zeroTx rsz
        encAll := concatBytes encAll chunkEnc
        reqOff := reqOff + chunkLen
      if encFail then
        let err := (← Tls13.tlsLastError).toUInt32
        acc := { acc with tlsErr := err, done := true }
        break
      -- Coalesce Client Finished + encrypted HTTP request into one atomic TCP send burst
      let combined := if pendBytes.size > 0 then concatBytes pendBytes encAll else encAll
      let prevSeq := acc.mySeq
      let seq' ← sendTcpDataChunked wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort prevSeq acc.srvSeq combined
      let txNow ← Hal.timeMs
      acc := appendUnacked { acc with mySeq := seq', sentReq := true } prevSeq combined txNow
    else if pendBytes.size > 0 then
      let prevSeq := acc.mySeq
      let seq' ← sendTcpDataChunked wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort prevSeq acc.srvSeq pendBytes
      let txNow ← Hal.timeMs
      acc := appendUnacked { acc with mySeq := seq' } prevSeq pendBytes txNow
    if st == Tls13.stClosed then
      acc := { acc with done := true, peerFin := true }
      break
    if cons == 0 then break
    pos := pos + cons
  return acc

/-- Sends a fresh HTTP/1.1 request over an ALREADY-ESTABLISHED TLS 1.3 connection (`Tls13.setBufBases` must be set by caller). -/
def sendTlsAppDataKeepAlive
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo dstIp : UInt32)
    (sport dstPort : UInt16) (reqBytes : @& ByteArray) (acc0 : TlsRxAcc) : BaseIO (Bool × TlsRxAcc) := do
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return (false, acc0)
  let mut encAll := ByteArray.emptyWithCapacity (reqBytes.size + 64)
  let mut reqOff : Nat := 0
  while reqOff < reqBytes.size do
    let rem := reqBytes.size - reqOff
    let chunkLen := if rem <= 1400 then rem else 1400
    Tls13.writeRxSlice 0 reqBytes reqOff chunkLen
    let rsz := (← Tls13.tlsEncryptAppDataRx chunkLen.toUInt32).toNat
    Tls13.zeroRx chunkLen
    if rsz == 0 then
      let err := (← Tls13.tlsLastError).toUInt32
      return (false, { acc0 with tlsErr := err, done := true, peerFin := true })
    let chunkEnc ← Tls13.readTxBytes rsz
    Tls13.zeroTx rsz
    encAll := concatBytes encAll chunkEnc
    reqOff := reqOff + chunkLen
  let prevSeq := acc0.mySeq
  let seq' ← sendTcpDataChunked wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
    sport dstPort prevSeq acc0.srvSeq encAll
  let txNow ← Hal.timeMs
  let acc1 := appendUnacked { acc0 with
    mySeq := seq', rxLen := 0, hdrEnd := 0, status := 0,
    hasCl := false, clVal := 0, isChunked := false, connClose := false,
    peerFin := false, sentReq := true, done := false, tlsErr := 0,
    unackedData := ByteArray.emptyWithCapacity 0, retxCnt := 0, oooSegs := [] } prevSeq encAll txNow
  return (true, acc1)

def handleTlsRxSegment
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo dstIp : UInt32)
    (sport dstPort : UInt16) (reqBytes : @& ByteArray)
    (rxBufPa : UInt64) (rxCap : Nat) (acc0 : TlsRxAcc)
    (seg : ParsedTcp) (eth : @& ByteArray) : BaseIO (Bool × TlsRxAcc) := do
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return (false, acc0)
  let mut acc := { acc0 with seenFlags := acc0.seenFlags ||| seg.flags }
  if (seg.flags &&& 0x10) != 0 then
    acc := trimUnacked acc seg.ack
    let dNew := (seg.ack - acc.maxAck).toNat
    if dNew > 0 && dNew < 0x100000 then
      acc := { acc with maxAck := seg.ack }
  let mut rxHappened := false
  if seg.len == 0 then
    acc := { acc with zeroAckCnt := acc.zeroAckCnt + 1 }
  if seg.len > 0 then
    let segLenU := seg.len.toUInt32
    if segLenU > acc.maxSegLen then
      acc := { acc with maxSegLen := segLenU }
    let overlapSkip := (acc.srvSeq - seg.seq).toNat
    let oooGap := (seg.seq - acc.srvSeq).toNat
    if overlapSkip < seg.len then
      let newLen := seg.len - overlapSkip
      acc := { acc with srvSeq := acc.srvSeq + newLen.toUInt32, inSegs := acc.inSegs + 1 }
      rxHappened := true
      let mySeqPre := acc.mySeq
      let srvSeqPre := acc.srvSeq
      acc ← feedTlsBytes wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort reqBytes rxBufPa rxCap acc eth (seg.tOff + overlapSkip) newLen
      for _ in [:48] do
        if acc.done || acc.oooSegs.isEmpty then break
        match popReadyOooSeg acc.srvSeq acc.oooSegs with
        | some (oBuf, oSkip, oNew, rest) =>
          acc := { acc with srvSeq := acc.srvSeq + oNew.toUInt32, oooSegs := rest }
          acc ← feedTlsBytes wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
            sport dstPort reqBytes rxBufPa rxCap acc oBuf oSkip oNew
        | none => break
      -- Skip redundant empty ACK when feedTlsBytes just sent a coalesced PSH+ACK at this exact srvSeq
      if acc.mySeq == mySeqPre || acc.srvSeq != srvSeqPre then
        let empty := ByteArray.emptyWithCapacity 0
        let ackFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
          sport dstPort acc.mySeq acc.srvSeq 0x10 32768 empty
        let _ ← Modem.netTxEth wRef ackFrm
    else
      -- Buffer up to 48 near out-of-order segments (64 KiB window) so full LTE TLS bursts coalesce cleanly
      if oooGap > 0 && oooGap <= 65536 then
        let saved := sliceBytes eth seg.tOff (seg.tOff + seg.len)
        acc := { acc with oooSegs := insertOooSeg acc.oooSegs seg.seq saved, oooInCnt := acc.oooInCnt + 1 }
        rxHappened := true
      else
        acc := { acc with dupCnt := acc.dupCnt + 1 }
      let empty := ByteArray.emptyWithCapacity 0
      let ackFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort acc.mySeq acc.srvSeq 0x10 32768 empty
      let _ ← Modem.netTxEth wRef ackFrm
  if acc.hdrEnd > 0 && ((acc.hasCl && acc.rxLen >= acc.hdrEnd + acc.clVal) || acc.status == 204 || acc.status == 304) then
    acc := { acc with done := true }
  else if acc.hdrEnd > 0 && !acc.hasCl && acc.isChunked && (← isChunkedBodyCompleteMem rxBufPa acc.hdrEnd acc.rxLen) then
    acc := { acc with done := true }
  else if (seg.flags &&& 0x04) != 0 then
    acc := { acc with done := true, peerFin := true }
  else if (seg.flags &&& 0x01) != 0 && (seg.seq + seg.len.toUInt32 == acc.srvSeq) then
    let srv' := acc.srvSeq + 1
    let empty := ByteArray.emptyWithCapacity 0
    let finAck := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
      sport dstPort acc.mySeq srv' 0x11 32768 empty
    let _ ← Modem.netTxEth wRef finAck
    acc := { acc with srvSeq := srv', mySeq := acc.mySeq + 1, done := true, peerFin := true }
  return (rxHappened, acc)

private def pollTlsHttpRx
    (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo dstIp myIp : UInt32)
    (sport dstPort : UInt16) (reqBytes : @& ByteArray) (rxBufPa : UInt64) (rxCap : Nat)
    (t0 : UInt64) (acc0 : TlsRxAcc) (maxPolls : UInt32) : BaseIO TlsRxAcc := do
  let mut acc := acc0
  let mut lastRxMs := t0
  let mut rem := maxPolls
  while rem > 0 && !acc.done do
    rem := rem - 1
    Hal.pumpUsbKeepAlive
    let now ← Hal.timeMs
    if now - t0 >= 12000 then break
    let bodyIncomplete := acc.hasCl && acc.rxLen < acc.hdrEnd + acc.clVal
    if acc.sentReq && acc.rxLen == 0 && acc.oooSegs.isEmpty && now - lastRxMs >= 6000 then break
    if acc.sentReq && acc.rxLen > 0 && now - lastRxMs >= (if bodyIncomplete then 6000 else 2500) then break
    if acc.unackedData.size > 0 && now - acc.lastTxMs >= 900 then
      if let some (myIp', myMacHi', myMacLo', _, _) ← Modem.netCfg wRef then
        let _ ← sendTcpDataChunked wRef dstMacHi dstMacLo myMacHi' myMacLo' myIp' dstIp
          sport dstPort acc.unackedSeq acc.srvSeq acc.unackedData
        acc := { acc with lastTxMs := now, retxCnt := acc.retxCnt + 1 }
    else if acc.sentReq && acc.unackedData.size == 0 &&
            (acc.rxLen == 0 || bodyIncomplete || !acc.oooSegs.isEmpty) &&
            now - lastRxMs >= 350 && now - acc.lastAckProbeMs >= 350 then
      if let some (myIp', myMacHi', myMacLo', _, _) ← Modem.netCfg wRef then
        let empty := ByteArray.emptyWithCapacity 0
        let ackFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi' myMacLo' myIp' dstIp
          sport dstPort acc.mySeq acc.srvSeq 0x10 32768 empty
        let _ ← Modem.netTxEth wRef ackFrm
        acc := { acc with lastAckProbeMs := now }
    Modem.netDrainTxCmpl wRef
    match ← Modem.netPollRxEth wRef with
    | some eth =>
      Modem.netMaybeReplyArp wRef eth
      match parseTcpSegmentMeta eth dstIp myIp dstPort sport with
      | some seg =>
        let (rxOk, acc') ← handleTlsRxSegment wRef dstMacHi dstMacLo dstIp sport dstPort reqBytes
          rxBufPa rxCap acc seg eth
        if rxOk then lastRxMs := now
        acc := acc'
      | none =>
        acc := { acc with nonMatchCnt := acc.nonMatchCnt + 1 }
    | none =>
      idleWaitOrPumpModem
  return acc

private def fmtSynFailDiag (dstIp rxAny rxDst : UInt32) (lastFl : UInt8) (synDiag : String) : String :=
  let o0 := Nat.repr ((dstIp >>> 24) &&& 0xFF).toNat
  let o1 := Nat.repr ((dstIp >>> 16) &&& 0xFF).toNat
  let o2 := Nat.repr ((dstIp >>> 8) &&& 0xFF).toNat
  let o3 := Nat.repr (dstIp &&& 0xFF).toNat
  let ipStr := (o0.push '.') ++ (o1.push '.') ++ (o2.push '.') ++ o3
  let base := "syn ip=" ++ ipStr ++
    " rx=" ++ Nat.repr rxAny.toNat ++ "/" ++ Nat.repr rxDst.toNat ++
    " fl=" ++ Nat.repr lastFl.toNat
  if synDiag.isEmpty then base else base ++ " " ++ synDiag

def httpsRequestToPhysBufOnce
    (wRef : IO.Ref WifiKexec.WdevState) (dstIp : UInt32) (dstPort : UInt16)
    (pubHost spkiPin reqBytes : @& ByteArray) (rxBufPa : UInt64) (rxCap : Nat) :
    BaseIO (UInt16 × Nat × Nat) := do
  tlsErrRef.set 0
  tlsDiagRef.set ""
  if dstIp == 0 || pubHost.size == 0 || pubHost.size > 128 || spkiPin.size != 32 then
    tlsErrRef.set 1
    return (0, 0, 0)
  if reqBytes.size == 0 || reqBytes.size > 65536 then
    tlsErrRef.set 1
    return (0, 0, 0)
  match ← resolveNextHopMac wRef dstIp with
  | none =>
    tlsErrRef.set 91 -- ARP fail
    tlsDiagRef.set "arp_fail"
    return (0, 0, 0)
  | some (dstMacHi, dstMacLo) =>
    let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef
      | do tlsErrRef.set 91; tlsDiagRef.set "net_cfg_none"; return (0, 0, 0)
    let w0 ← wRef.get
    let sport ← nextEphemPort
    let iss ← Drbg.nextUInt32 0x544C0000 w0.devKey
    let mySeq0 : UInt32 := iss + 1
    let empty := ByteArray.emptyWithCapacity 0
    let synMss : UInt16 := if w0.active && w0.dhcpIp != 0 then 1460 else 1200
    let synFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
      sport dstPort iss 0 0x02 64240 empty synMss
    let _ ← Modem.getAndResetDlDiag
    let tSyn0 ← Hal.timeMs
    match ← synWaitLoop wRef synFrm dstIp myIp dstPort sport mySeq0 tSyn0 tSyn0 1200 with
    | (none, rxAny, rxDst, lastFl) =>
      tlsErrRef.set 92 -- TCP SYN fail
      let synDiag ← Modem.getAndResetDlDiag
      tlsDiagRef.set (fmtSynFailDiag dstIp rxAny rxDst lastFl synDiag)
      return (0, 0, 0)
    | (some srvSeq0, _, _, _) =>
      let ackFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort mySeq0 srvSeq0 0x10 32768 empty
      let _ ← Modem.netTxEth wRef ackFrm

      Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
      let _ ← Tls13.tlsInit 0
      Tls13.writeRxBytes 0 spkiPin
      let sp ← Tls13.tlsSetPinRx
      Tls13.zeroRx 64
      if sp == 0 then
        let _ ← Tls13.tlsWipe
        tlsErrRef.set 2
        return (0, 0, 0)

      Tls13.zeroRx 192
      Tls13.writeRxBytes 0 pubHost
      fillTlsEntropy sport.toUInt32 iss w0.devKey
      let chLen := (← Tls13.tlsBuildClientHelloRx pubHost.size.toUInt32).toNat
      Tls13.zeroRx 192
      if chLen == 0 then
        tlsErrRef.set (← Tls13.tlsLastError).toUInt32
        let _ ← Tls13.tlsWipe
        return (0, 0, 0)

      let chBytes ← Tls13.readTxBytes chLen
      Tls13.zeroTx chLen
      let mySeq1 ← sendTcpDataChunked wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort mySeq0 srvSeq0 chBytes

      let _ ← Modem.getAndResetDlDiag
      let tRx0 ← Hal.timeMs
      let acc ← pollTlsHttpRx wRef dstMacHi dstMacLo dstIp myIp sport dstPort reqBytes
        rxBufPa rxCap tRx0 { mySeq := mySeq1, srvSeq := srvSeq0, unackedSeq := mySeq0, unackedData := chBytes, lastTxMs := tRx0, maxAck := mySeq0 } 6000
      let dlDiag ← Modem.getAndResetDlDiag
      let tlsStNow ← Tls13.tlsGetState
      let mut minGap : Nat := 0
      for (oSeq, _) in acc.oooSegs do
        let g := (oSeq - acc.srvSeq).toNat
        if minGap == 0 || g < minGap then minGap := g
      let txDelta := (acc.mySeq - mySeq0).toNat
      let ackDelta := (acc.maxAck - mySeq0).toNat
      tlsDiagRef.set ("st=" ++ Nat.repr tlsStNow.toNat ++
        " sr=" ++ (if acc.sentReq then "1" else "0") ++
        " txd=" ++ Nat.repr txDelta ++ "/" ++ Nat.repr ackDelta ++
        " rx=" ++ Nat.repr acc.rxLen ++ "/" ++ Nat.repr acc.hdrEnd ++ "/" ++ Nat.repr acc.clVal ++
        " in=" ++ Nat.repr acc.inSegs.toNat ++ " za=" ++ Nat.repr acc.zeroAckCnt.toNat ++
        " nm=" ++ Nat.repr acc.nonMatchCnt.toNat ++ " fl=" ++ Nat.repr acc.seenFlags.toNat ++
        " ooo=" ++ Nat.repr acc.oooInCnt.toNat ++ "/" ++ Nat.repr acc.oooSegs.length ++
        " gap=" ++ Nat.repr minGap ++ " dup=" ++ Nat.repr acc.dupCnt.toNat ++
        " rtx=" ++ Nat.repr acc.retxCnt.toNat ++ "/" ++ Nat.repr acc.unackedData.size ++
        " max=" ++ Nat.repr acc.maxSegLen.toNat ++ " ipL=" ++ Nat.repr (dstIp &&& 0xFF).toNat ++ " " ++ dlDiag)

      if tlsStNow == Tls13.stEstablished then
        let cnl := (← Tls13.tlsBuildCloseNotify).toNat
        if cnl > 0 then
          let cnBytes ← Tls13.readTxBytes cnl
          Tls13.zeroTx cnl
          let seqF ← sendTcpDataChunked wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
            sport dstPort acc.mySeq acc.srvSeq cnBytes
          let finFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
            sport dstPort seqF acc.srvSeq 0x11 32768 empty
          let _ ← Modem.netTxEth wRef finFrm

      Modem.netDrainTxCmpl wRef
      let _ ← Tls13.tlsWipe
      Tls13.zeroRx 1536
      Tls13.zeroTx 1536

      if acc.tlsErr != 0 then
        tlsErrRef.set acc.tlsErr
        return (0, 0, 0)
      if acc.hdrEnd == 0 || acc.rxLen <= acc.hdrEnd then
        tlsErrRef.set (if acc.sentReq then 94 else 93)
        return (0, 0, 0)
      if acc.hasCl && acc.rxLen < acc.hdrEnd + acc.clVal then
        tlsErrRef.set 95
        return (0, 0, 0)
      if acc.isChunked then
        if !(← isChunkedBodyCompleteMem rxBufPa acc.hdrEnd acc.rxLen) then
          tlsErrRef.set 95
          return (0, 0, 0)
      match ← resolveBodyLenMem rxBufPa acc.hdrEnd acc.rxLen acc.isChunked with
      | some bLen => return (acc.status, acc.hdrEnd, bLen)
      | none =>
        tlsErrRef.set 95
        return (0, 0, 0)

def httpsRequestToPhysBuf
    (wRef : IO.Ref WifiKexec.WdevState) (dstIp : UInt32) (dstPort : UInt16)
    (pubHost spkiPin reqBytes : @& ByteArray) (rxBufPa : UInt64) (rxCap : Nat) :
    BaseIO (UInt16 × Nat × Nat) := do
  let r1 ← httpsRequestToPhysBufOnce wRef dstIp dstPort pubHost spkiPin reqBytes rxBufPa rxCap
  if r1.1 != 0 then return r1
  -- Fail fast on dead ARP/SYN (91/92) instead of blocking CPU0 on a second full retry cycle
  let err1 ← tlsErrRef.get
  if err1 == 91 || err1 == 92 then return r1
  Hal.delayMs 80
  httpsRequestToPhysBufOnce wRef dstIp dstPort pubHost spkiPin reqBytes rxBufPa rxCap

-- ============================================================================
-- Physical-Buffer Streaming JSON Parser (Chats & Messages, Zero-Heap)
-- ============================================================================

private def skipWs (pa : UInt64) (pos0 endIdx : Nat) : BaseIO Nat := do
  let mut pos := pos0
  while pos < endIdx do
    let b ← Hal.rd8 (pa + pos.toUInt64)
    if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then pos := pos + 1
    else break
  return pos

private def hexDigitVal (b : UInt8) : Option UInt32 :=
  if b >= 0x30 && b <= 0x39 then some (b - 0x30).toUInt32
  else if b >= 0x41 && b <= 0x46 then some (b - 0x41 + 10).toUInt32
  else if b >= 0x61 && b <= 0x66 then some (b - 0x61 + 10).toUInt32
  else none

private def pushUtf8Codepoint (out : ByteArray) (cp maxOut : Nat) : ByteArray :=
  if cp < 0x20 || cp == 0x7F then out
  else if cp <= 0x7F then
    if out.size + 1 <= maxOut then out.push cp.toUInt8 else out
  else if cp <= 0x7FF then
    if out.size + 2 <= maxOut then
      (out.push (0xC0 ||| (cp >>> 6)).toUInt8).push (0x80 ||| (cp &&& 0x3F)).toUInt8
    else out
  else if cp <= 0xFFFF then
    if out.size + 3 <= maxOut then
      ((out.push (0xE0 ||| (cp >>> 12)).toUInt8).push (0x80 ||| ((cp >>> 6) &&& 0x3F)).toUInt8).push (0x80 ||| (cp &&& 0x3F)).toUInt8
    else out
  else if cp <= 0x10FFFF then
    if out.size + 4 <= maxOut then
      (((out.push (0xF0 ||| (cp >>> 18)).toUInt8).push (0x80 ||| ((cp >>> 12) &&& 0x3F)).toUInt8).push (0x80 ||| ((cp >>> 6) &&& 0x3F)).toUInt8).push (0x80 ||| (cp &&& 0x3F)).toUInt8
    else out
  else out

private def readHex4At (pa : UInt64) (p : Nat) : BaseIO (Option Nat) := do
  let h0 := hexDigitVal (← Hal.rd8 (pa + (p + 0).toUInt64))
  let h1 := hexDigitVal (← Hal.rd8 (pa + (p + 1).toUInt64))
  let h2 := hexDigitVal (← Hal.rd8 (pa + (p + 2).toUInt64))
  let h3 := hexDigitVal (← Hal.rd8 (pa + (p + 3).toUInt64))
  match h0, h1, h2, h3 with
  | some d0, some d1, some d2, some d3 => return some ((d0.toNat <<< 12) ||| (d1.toNat <<< 8) ||| (d2.toNat <<< 4) ||| d3.toNat)
  | _, _, _, _ => return none

private def readJsonString (pa : UInt64) (pos0 endIdx maxOut : Nat) : BaseIO (ByteArray × Nat) := do
  if pos0 >= endIdx || (← Hal.rd8 (pa + pos0.toUInt64)) != 0x22 then
    return (ByteArray.emptyWithCapacity 0, pos0)
  let mut out := ByteArray.emptyWithCapacity (if maxOut > 0 then maxOut else 16)
  let mut p := pos0 + 1
  while p < endIdx do
    let b ← Hal.rd8 (pa + p.toUInt64)
    if b == 0x22 then
      return (out, p + 1)
    if b == 0x5C && p + 1 < endIdx then
      let e ← Hal.rd8 (pa + (p + 1).toUInt64)
      if e == 0x22 || e == 0x5C || e == 0x2F then
        if out.size < maxOut then out := out.push e
        p := p + 2
      else if e == 0x6E || e == 0x74 then
        if out.size < maxOut then out := out.push 0x20
        p := p + 2
      else if e == 0x72 then
        p := p + 2
      else if e == 0x75 && p + 5 < endIdx then
        let mut adv : Nat := 6
        match ← readHex4At pa (p + 2) with
        | some cp1 =>
          if cp1 >= 0xD800 && cp1 <= 0xDBFF && p + 11 < endIdx &&
             (← Hal.rd8 (pa + (p + 6).toUInt64)) == 0x5C && (← Hal.rd8 (pa + (p + 7).toUInt64)) == 0x75 then
            match ← readHex4At pa (p + 8) with
            | some cp2 =>
              if cp2 >= 0xDC00 && cp2 <= 0xDFFF then
                let fullCp := 0x10000 + (((cp1 - 0xD800) <<< 10) ||| (cp2 - 0xDC00))
                out := pushUtf8Codepoint out fullCp maxOut
                adv := 12
              else if out.size < maxOut then out := out.push 0x3F
            | none => if out.size < maxOut then out := out.push 0x3F
          else
            out := pushUtf8Codepoint out cp1 maxOut
        | none =>
          if out.size < maxOut then out := out.push 0x3F
        p := p + adv
      else
        if out.size < maxOut then out := out.push e
        p := p + 2
    else if b >= 0xC2 && b <= 0xF4 then
      let seqLen := if b >= 0xF0 then 4 else if b >= 0xE0 then 3 else 2
      if p + seqLen <= endIdx then
        let mut valid := true
        for k in [1:seqLen] do
          let cb ← Hal.rd8 (pa + (p + k).toUInt64)
          if (cb &&& 0xC0) != 0x80 then valid := false
        if valid then
          if out.size + seqLen <= maxOut then
            for k in [:seqLen] do
              out := out.push (← Hal.rd8 (pa + (p + k).toUInt64))
          p := p + seqLen
        else
          if out.size < maxOut then out := out.push 0x3F
          p := p + 1
      else
        p := endIdx
    else if b >= 0x80 then
      p := p + 1
    else
      if b >= 0x20 && b != 0x7F && out.size < maxOut then
        out := out.push b
      p := p + 1
  return (out, p)

private def skipJsonString (pa : UInt64) (pos0 endIdx : Nat) : BaseIO Nat := do
  if pos0 >= endIdx || (← Hal.rd8 (pa + pos0.toUInt64)) != 0x22 then return pos0
  let mut p := pos0 + 1
  while p < endIdx do
    let b ← Hal.rd8 (pa + p.toUInt64)
    if b == 0x5C then p := p + 2
    else if b == 0x22 then return p + 1
    else p := p + 1
  return p

private def findCompositeEnd (pa : UInt64) (pos0 endIdx : Nat) (openCh closeCh : UInt8) : BaseIO Nat := do
  if pos0 >= endIdx || (← Hal.rd8 (pa + pos0.toUInt64)) != openCh then return pos0
  let mut depth : Nat := 1
  let mut p := pos0 + 1
  while p < endIdx && depth > 0 do
    let b ← Hal.rd8 (pa + p.toUInt64)
    if b == 0x22 then
      p ← skipJsonString pa p endIdx
    else
      if b == openCh then depth := depth + 1
      else if b == closeCh then depth := depth - 1
      p := p + 1
  return p

private def skipJsonValue (pa : UInt64) (pos0 endIdx : Nat) : BaseIO Nat := do
  let p ← skipWs pa pos0 endIdx
  if p >= endIdx then return p
  let b ← Hal.rd8 (pa + p.toUInt64)
  if b == 0x22 then skipJsonString pa p endIdx
  else if b == 0x7B then findCompositeEnd pa p endIdx 0x7B 0x7D
  else if b == 0x5B then findCompositeEnd pa p endIdx 0x5B 0x5D
  else
    let mut q := p
    while q < endIdx do
      let ch ← Hal.rd8 (pa + q.toUInt64)
      if ch == 0x2C || ch == 0x7D || ch == 0x5D || ch == 0x20 || ch == 0x09 || ch == 0x0A || ch == 0x0D then
        break
      q := q + 1
    return q

private def readJsonUInt (pa : UInt64) (pos0 endIdx : Nat) : BaseIO (UInt64 × Nat) := do
  let mut p ← skipWs pa pos0 endIdx
  let mut val : UInt64 := 0
  while p < endIdx do
    let b ← Hal.rd8 (pa + p.toUInt64)
    if b >= 0x30 && b <= 0x39 then
      val := val * 10 + (b - 0x30).toUInt64
      p := p + 1
    else break
  return (val, p)

private def isTrueAtMem (pa : UInt64) (pos endIdx : Nat) : BaseIO Bool := do
  if pos + 4 > endIdx then return false
  return (← Hal.rd8 (pa + pos.toUInt64)) == 0x74 &&
    (← Hal.rd8 (pa + (pos + 1).toUInt64)) == 0x72 &&
    (← Hal.rd8 (pa + (pos + 2).toUInt64)) == 0x75 &&
    (← Hal.rd8 (pa + (pos + 3).toUInt64)) == 0x65

private def asciiEqBytes (bs : @& ByteArray) (s : String) : Bool :=
  WifiWpa.bytesEq bs s.toUTF8

private def parsePreviewText (pa : UInt64) (objStart objEnd : Nat) : BaseIO ByteArray := do
  if objEnd <= objStart + 1 then return ByteArray.emptyWithCapacity 0
  let mut p ← skipWs pa (objStart + 1) (objEnd - 1)
  for _ in [:4096] do
    if p >= objEnd - 1 then break
    p ← skipWs pa p (objEnd - 1)
    if p >= objEnd - 1 then break
    let ch ← Hal.rd8 (pa + p.toUInt64)
    if ch == 0x2C then p := p + 1
    else if ch == 0x22 then
      let (key, pAfterK) ← readJsonString pa p objEnd 32
      let pCol ← skipWs pa pAfterK objEnd
      if pCol < objEnd && (← Hal.rd8 (pa + pCol.toUInt64)) == 0x3A then
        let pVal ← skipWs pa (pCol + 1) objEnd
        if asciiEqBytes key "text" && pVal < objEnd && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x22 then
          let (txt, _) ← readJsonString pa pVal objEnd 55
          return txt
        let nxt ← skipJsonValue pa pVal objEnd
        p := if nxt > p then nxt else p + 1
      else p := if pCol > p then pCol + 1 else p + 1
    else p := p + 1
  return ByteArray.emptyWithCapacity 0

private def parseOneChatObj (pa : UInt64) (objStart objEnd : Nat) : BaseIO BeeperChat := do
  let mut chat : BeeperChat := {}
  if objEnd <= objStart + 1 then return chat
  let mut p ← skipWs pa (objStart + 1) (objEnd - 1)
  for _ in [:4096] do
    if p >= objEnd - 1 then break
    p ← skipWs pa p (objEnd - 1)
    if p >= objEnd - 1 then break
    let ch ← Hal.rd8 (pa + p.toUInt64)
    if ch == 0x2C then p := p + 1
    else if ch == 0x22 then
      let (key, pAfterK) ← readJsonString pa p objEnd 32
      let pCol ← skipWs pa pAfterK objEnd
      if pCol >= objEnd || (← Hal.rd8 (pa + pCol.toUInt64)) != 0x3A then
        p := if pCol > p then pCol + 1 else p + 1
      else
        let pVal ← skipWs pa (pCol + 1) objEnd
        if asciiEqBytes key "id" && pVal < objEnd && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x22 then
          let (v, pNxt) ← readJsonString pa pVal objEnd 47
          chat := { chat with chatId := v }
          p := if pNxt > p then pNxt else p + 1
        else if asciiEqBytes key "title" && pVal < objEnd && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x22 then
          let (v, pNxt) ← readJsonString pa pVal objEnd 35
          chat := { chat with title := v }
          p := if pNxt > p then pNxt else p + 1
        else if asciiEqBytes key "network" && pVal < objEnd && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x22 then
          let (v, pNxt) ← readJsonString pa pVal objEnd 15
          chat := { chat with network := v }
          p := if pNxt > p then pNxt else p + 1
        else if asciiEqBytes key "unreadCount" then
          let (u, pNxt) ← readJsonUInt pa pVal objEnd
          chat := { chat with unread := if u > 255 then 255 else u.toUInt8 }
          p := if pNxt > p then pNxt else p + 1
        else if asciiEqBytes key "preview" && pVal < objEnd && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x7B then
          let subEnd ← findCompositeEnd pa pVal objEnd 0x7B 0x7D
          let prev ← parsePreviewText pa pVal subEnd
          chat := { chat with preview := prev }
          p := if subEnd > p then subEnd else p + 1
        else
          let nxt ← skipJsonValue pa pVal objEnd
          p := if nxt > p then nxt else p + 1
    else
      p := p + 1
  return chat

private def parseOneMsgObj (pa : UInt64) (objStart objEnd : Nat) : BaseIO BeeperMsg := do
  let mut msg : BeeperMsg := {}
  if objEnd <= objStart + 1 then return msg
  let mut p ← skipWs pa (objStart + 1) (objEnd - 1)
  for _ in [:4096] do
    if p >= objEnd - 1 then break
    p ← skipWs pa p (objEnd - 1)
    if p >= objEnd - 1 then break
    let ch ← Hal.rd8 (pa + p.toUInt64)
    if ch == 0x2C then p := p + 1
    else if ch == 0x22 then
      let (key, pAfterK) ← readJsonString pa p objEnd 32
      let pCol ← skipWs pa pAfterK objEnd
      if pCol >= objEnd || (← Hal.rd8 (pa + pCol.toUInt64)) != 0x3A then
        p := if pCol > p then pCol + 1 else p + 1
      else
        let pVal ← skipWs pa (pCol + 1) objEnd
        if asciiEqBytes key "senderName" && pVal < objEnd && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x22 then
          let (v, pNxt) ← readJsonString pa pVal objEnd 27
          msg := { msg with sender := v }
          p := if pNxt > p then pNxt else p + 1
        else if asciiEqBytes key "text" && pVal < objEnd && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x22 then
          let (v, pNxt) ← readJsonString pa pVal objEnd 127
          msg := { msg with text := v }
          p := if pNxt > p then pNxt else p + 1
        else if asciiEqBytes key "isSender" then
          let isMe ← isTrueAtMem pa pVal objEnd
          msg := { msg with isSender := isMe }
          let nxt ← skipJsonValue pa pVal objEnd
          p := if nxt > p then nxt else p + 1
        else
          let nxt ← skipJsonValue pa pVal objEnd
          p := if nxt > p then nxt else p + 1
    else
      p := p + 1
  return msg

private def findItemsArrayStart (pa : UInt64) (len : Nat) : BaseIO (Nat × Nat) := do
  let p0 ← skipWs pa 0 len
  if p0 >= len then return (0, 0)
  let b0 ← Hal.rd8 (pa + p0.toUInt64)
  if b0 == 0x5B then
    let arrEnd ← findCompositeEnd pa p0 len 0x5B 0x5D
    return (p0 + 1, if arrEnd > 0 then arrEnd - 1 else len)
  if b0 != 0x7B then return (0, 0)
  let objEnd ← findCompositeEnd pa p0 len 0x7B 0x7D
  if objEnd <= p0 + 1 then return (0, 0)
  let mut p ← skipWs pa (p0 + 1) (objEnd - 1)
  for _ in [:4096] do
    if p >= objEnd - 1 then break
    p ← skipWs pa p (objEnd - 1)
    if p >= objEnd - 1 then break
    let ch ← Hal.rd8 (pa + p.toUInt64)
    if ch == 0x2C then p := p + 1
    else if ch == 0x22 then
      let (key, pAfterK) ← readJsonString pa p objEnd 32
      let pCol ← skipWs pa pAfterK objEnd
      if pCol < objEnd && (← Hal.rd8 (pa + pCol.toUInt64)) == 0x3A then
        let pVal ← skipWs pa (pCol + 1) objEnd
        if asciiEqBytes key "items" && pVal < objEnd && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x5B then
          let arrEnd ← findCompositeEnd pa pVal objEnd 0x5B 0x5D
          return (pVal + 1, if arrEnd > 0 then arrEnd - 1 else objEnd)
        let nxt ← skipJsonValue pa pVal objEnd
        p := if nxt > p then nxt else p + 1
      else p := if pCol > p then pCol + 1 else p + 1
    else p := p + 1
  return (0, 0)

def parseChatsFromMem (pa : UInt64) (len : Nat) : BaseIO (List BeeperChat) := do
  let (aStart, aEnd) ← findItemsArrayStart pa len
  if aEnd <= aStart then return []
  let mut out : List BeeperChat := []
  let mut cnt : Nat := 0
  let mut p := aStart
  for _ in [:1024] do
    if p >= aEnd || cnt >= 6 then break
    p ← skipWs pa p aEnd
    if p >= aEnd then break
    let ch ← Hal.rd8 (pa + p.toUInt64)
    if ch == 0x5D || ch == 0x7D then break
    else if ch == 0x2C then p := p + 1
    else if ch == 0x7B then
      let oEnd ← findCompositeEnd pa p aEnd 0x7B 0x7D
      let chat ← parseOneChatObj pa p oEnd
      if chat.chatId.size > 0 then
        out := chat :: out
        cnt := cnt + 1
      p := if oEnd > p then oEnd else p + 1
    else
      let nxt ← skipJsonValue pa p aEnd
      p := if nxt > p then nxt else p + 1
  return out.reverse

def parseMessagesFromMem (pa : UInt64) (len : Nat) : BaseIO (List BeeperMsg) := do
  let (aStart, aEnd) ← findItemsArrayStart pa len
  if aEnd <= aStart then return []
  let mut out : List BeeperMsg := []
  let mut cnt : Nat := 0
  let mut p := aStart
  for _ in [:1024] do
    if p >= aEnd || cnt >= 8 then break
    p ← skipWs pa p aEnd
    if p >= aEnd then break
    let ch ← Hal.rd8 (pa + p.toUInt64)
    if ch == 0x5D || ch == 0x7D then break
    else if ch == 0x2C then p := p + 1
    else if ch == 0x7B then
      let oEnd ← findCompositeEnd pa p aEnd 0x7B 0x7D
      let msg ← parseOneMsgObj pa p oEnd
      out := msg :: out
      cnt := cnt + 1
      p := if oEnd > p then oEnd else p + 1
    else
      let nxt ← skipJsonValue pa p aEnd
      p := if nxt > p then nxt else p + 1
  return out

-- ============================================================================
-- SHM Sync (`sharedBase + 0x2000`, `struct el1_beeper_shm`)
-- ============================================================================

private def isSmsChatId (cid : @& ByteArray) : Bool :=
  cid.size >= 4 && WifiWpa.byteAt cid 0 == 0x73 && WifiWpa.byteAt cid 1 == 0x6D &&
  WifiWpa.byteAt cid 2 == 0x73 && WifiWpa.byteAt cid 3 == 0x3A

private def smsThreadToBeeperChat (t : ModemSms.LocalSmsThread) : BeeperChat :=
  { chatId := t.chatId, title := t.dest, network := "Native SMS".toUTF8, preview := t.preview, unread := t.unread }

private def listTakeChats : Nat → List BeeperChat → List BeeperChat
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: listTakeChats n xs

private def mergedChatsWithSms (bChats : List BeeperChat) : BaseIO (List BeeperChat × Nat) := do
  let smsThs ← ModemSms.getThreads
  let smsChats := smsThs.map smsThreadToBeeperChat
  let all := smsChats ++ bChats
  let capped := if all.length <= 6 then all else listTakeChats 6 all
  let mut smsU : Nat := 0
  for t in smsThs do smsU := smsU + t.unread.toNat
  return (capped, smsU)

def syncEl1BeeperShm (sharedBase : UInt64) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let b ← beeperRef.get
  let (allChats, smsUnread) ← mergedChatsWithSms b.chats
  let smsReady ← ModemSms.isReady
  let mut displayMsgs := b.msgs
  if b.activeChatIdx != 0xFF then
    if let some ac := getListAt allChats b.activeChatIdx.toNat then
      if isSmsChatId ac.chatId then
        if let some th ← ModemSms.getThreadByChatId ac.chatId then
          displayMsgs := th.msgs.map fun m => { sender := m.sender, text := m.text, isSender := m.isSender }
  let base := sharedBase + el1BeeperShmOff
  let chatN : Nat := if allChats.length <= 6 then allChats.length else 6
  let msgN  : Nat := if displayMsgs.length <= 8 then displayMsgs.length else 8
  let totU  : Nat := b.totalUnread.toNat + smsUnread
  let totU8 : UInt8 := if totU > 99 then 99 else totU.toUInt8
  let effCfg : UInt8 := if b.configured || smsReady then 1 else 0
  Hal.wr32 (base + 0) el1BeeperShmMagic
  Hal.wr32 (base + 4) b.gen
  Hal.wr16LeMem (base + 8) b.httpStatus
  Hal.wr8 (base + 10) effCfg
  Hal.wr8 (base + 11) b.state
  Hal.wr8 (base + 12) chatN.toUInt8
  Hal.wr8 (base + 13) msgN.toUInt8
  Hal.wr8 (base + 14) b.activeChatIdx
  Hal.wr8 (base + 15) totU8
  let hostStr :=
    if !b.configured then (if smsReady then "3GPP Native SMS" else "")
    else if b.tlsMode then
      let ph := match String.fromUTF8? b.pubHost with | some s => s | none => ""
      if ph != "" then "CF:" ++ ph
      else if b.wanIp != 0 then "WAN:" ++ fmtIpv4 b.wanIp
      else ""
    else if b.hostIp != 0 then fmtIpv4 b.hostIp ++ ":" ++ Nat.repr b.hostPort.toNat
    else ""
  let effStatus :=
    if !b.configured && smsReady && b.statusMsg == "Provision Beeper via USB" then "Native Cellular SMS Ready"
    else b.statusMsg
  let _ ← writeFixedStrAscii (base + 16) 24 hostStr
  let _ ← writeFixedStrAscii (base + 40) 48 effStatus
  Hal.wr64 (base + 88) 0

  for i in [:6] do
    let slotPa := base + 96 + (i.toUInt64 * 160)
    match getListAt allChats i with
    | some c =>
      let cidLen ← writeFixedCString (slotPa + 0) 48 c.chatId
      let tLen ← writeFixedCString (slotPa + 48) 36 c.title true
      let nLen ← writeFixedCString (slotPa + 84) 16 c.network
      let _ ← writeFixedCString (slotPa + 100) 56 c.preview true
      Hal.wr8 (slotPa + 156) cidLen
      Hal.wr8 (slotPa + 157) tLen
      Hal.wr8 (slotPa + 158) nLen
      Hal.wr8 (slotPa + 159) c.unread
    | none =>
      Hal.memzero slotPa 160

  for i in [:8] do
    let slotPa := base + 1056 + (i.toUInt64 * 160)
    match getListAt displayMsgs i with
    | some m =>
      let sLen ← writeFixedCString (slotPa + 0) 28 m.sender
      let txLen ← writeFixedCString (slotPa + 28) 128 m.text
      Hal.wr8 (slotPa + 156) sLen
      Hal.wr8 (slotPa + 157) txLen
      Hal.wr8 (slotPa + 158) (if m.isSender then 1 else 0)
      Hal.wr8 (slotPa + 159) 0
    | none =>
      Hal.memzero slotPa 160

  Hal.dcacheCivac base 2432

def seedQemuSim (sharedBase : UInt64) : BaseIO Unit := do
  qemuSimRef.set true
  beeperRef.set {
    configured := true
    tlsMode := true
    httpStatus := 200
    state := 2
    gen := 1
    activeChatIdx := 0xFF
    totalUnread := 3
    statusMsg := "Synced (QEMU Sim)"
    chats := simChats
    msgs := []
  }
  syncEl1BeeperShm sharedBase

def getSummaryFlags : BaseIO (UInt8 × UInt16) := do
  let b ← beeperRef.get
  return (b.totalUnread, b.httpStatus)

-- ============================================================================
-- HTTP/1.0 Request Builders & Public Beeper Operations
-- ============================================================================

private def pushAscii (dst : ByteArray) (s : String) : ByteArray := Id.run do
  let utf := s.toUTF8
  let mut out := dst
  for i in [:utf.size] do
    out := out.push (utf.get! i)
  return out

private def pushBytes (dst src : @& ByteArray) : ByteArray := Id.run do
  let mut out := dst
  for i in [:src.size] do
    out := out.push (src.get! i)
  return out

private def copyBytes (src : @& ByteArray) : ByteArray :=
  pushBytes (ByteArray.emptyWithCapacity src.size) src

private def buildHostHdr (tlsMode : Bool) (hostIp : UInt32) (hostPort : UInt16) (pubHost : @& ByteArray) : String :=
  if tlsMode then
    let ph := match String.fromUTF8? pubHost with | some s => s | none => fmtIpv4 hostIp
    if hostPort == 443 then ph else ph ++ ":" ++ Nat.repr hostPort.toNat
  else
    fmtIpv4 hostIp ++ ":" ++ Nat.repr hostPort.toNat

private def buildBeeperGetReq (hostHdr path : String) (token : @& ByteArray) : ByteArray :=
  let r := ByteArray.emptyWithCapacity (96 + path.length + hostHdr.length + token.size)
  let r := pushAscii r ("GET " ++ path ++ " HTTP/1.0\r\nHost: " ++ hostHdr ++ "\r\nAuthorization: Bearer ")
  let r := pushBytes r token
  pushAscii r "\r\nConnection: close\r\n\r\n"

private def buildBeeperPostMsgReq (hostHdr : String) (chatId text : @& ByteArray)
    (token : @& ByteArray) : ByteArray :=
  let encId := urlEncodeByteArray chatId
  let escTxt := jsonEscapeByteArray text
  let body := pushAscii (pushBytes (pushAscii (ByteArray.emptyWithCapacity (12 + escTxt.size)) "{\"text\":\"") escTxt) "\"}"
  let r := ByteArray.emptyWithCapacity (180 + encId.size + token.size + body.size + hostHdr.length)
  let r := pushAscii r "POST /v1/chats/"
  let r := pushBytes r encId
  let r := pushAscii r ("/messages HTTP/1.0\r\nHost: " ++ hostHdr ++ "\r\nAuthorization: Bearer ")
  let r := pushBytes r token
  let r := pushAscii r ("\r\nContent-Type: application/json\r\nContent-Length: " ++ Nat.repr body.size ++ "\r\nConnection: close\r\n\r\n")
  pushBytes r body

private def runBeeperTransport
    (wRef : IO.Ref WifiKexec.WdevState)
    (tlsMode : Bool) (hostIp wanIp : UInt32) (hostPort : UInt16)
    (pubHost spkiPin req : @& ByteArray) : BaseIO (UInt16 × Nat × Nat × UInt32) := do
  if tlsMode then
    let dnsIp? ← resolveDnsA wRef pubHost
    let dstIp :=
      match dnsIp? with
      | some ip => ip
      | none => wanIp
    if dstIp == 0 then
      tlsErrRef.set 90 -- DNS fail and no WAN IP
      return (0, 0, 0, 0)
    let (st, bOff, bLen) ← httpsRequestToPhysBuf wRef dstIp hostPort pubHost spkiPin req hwRxBufPa hwRxBufCap
    return (st, bOff, bLen, dstIp)
  else
    let (st, bOff, bLen) ← httpRequestToPhysBuf wRef hostIp hostPort req hwRxBufPa hwRxBufCap
    return (st, bOff, bLen, hostIp)

private def errStatusText (st : UInt16) (tlsMode : Bool) : BaseIO String := do
  if st != 0 then
    return "HTTP " ++ Nat.repr st.toNat
  else if tlsMode then
    let te ← tlsErrRef.get
    return "TLS err=" ++ Nat.repr te.toNat
  else
    return "HTTP 0"

mutual
def syncChats (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO String := do
  if ← qemuSimRef.get then
    let b0 ← beeperRef.get
    if b0.chats.isEmpty then
      seedQemuSim sharedBase
    else
      beeperRef.set { b0 with state := 2, httpStatus := 200, statusMsg := "Synced (QEMU Sim)", gen := b0.gen + 1 }
      syncEl1BeeperShm sharedBase
    return "BEEPER SYNC: OK chats=3 (QEMU Sim)\n"
  let b0 ← beeperRef.get
  let readyCfg := b0.configured && b0.token.size > 0 &&
    (if b0.tlsMode then (b0.pubHost.size > 0 && b0.spkiPin.size == 32) else b0.hostIp != 0)
  if !readyCfg then
    beeperRef.set { b0 with state := 3, statusMsg := "Provision Beeper via USB", gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return "BEEPER SYNC: ERR not_configured\n"
  if !(← Modem.isNetReady wRef) then
    beeperRef.set { b0 with state := 3, statusMsg := "Join Wi-Fi/LTE first", gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return "BEEPER SYNC: ERR net_down\n"

  let tlsMode := b0.tlsMode
  let hostIp := b0.hostIp
  let wanIp := b0.wanIp
  let hostPort := b0.hostPort
  let pubHost := copyBytes b0.pubHost
  let spkiPin := copyBytes b0.spkiPin
  let tokCopy := copyBytes b0.token
  let hostHdr := buildHostHdr tlsMode hostIp hostPort pubHost
  let req := buildBeeperGetReq hostHdr "/v1/chats?limit=6" tokCopy
  lastSyncMsRef.set (← Hal.timeMs)
  let (st, bOff, bLen, resolvedIp) ← runBeeperTransport wRef tlsMode hostIp wanIp hostPort pubHost spkiPin req
  if st != 200 || bLen == 0 then
    let eMsg ← errStatusText st tlsMode
    let te ← tlsErrRef.get
    let bErr ← beeperRef.get
    let errC0 ← syncErrCntRef.get
    syncErrCntRef.set (if errC0 < 4 then errC0 + 1 else 4)
    let statusChanged := bErr.httpStatus != st || bErr.state != 3
    beeperRef.set { bErr with httpStatus := st, hostIp := (if resolvedIp != 0 then resolvedIp else bErr.hostIp), state := 3, statusMsg := eMsg, gen := if statusChanged then bErr.gen + 1 else bErr.gen }
    if statusChanged then
      syncEl1BeeperShm sharedBase
      bgChangedRef.set true
    else
      bgChangedRef.set false
    let diagStr ← tlsDiagRef.get
    return "BEEPER SYNC: ERR http=" ++ Nat.repr st.toNat ++ " tls=" ++ Nat.repr te.toNat ++ " len=" ++ Nat.repr bLen ++
      (if diagStr != "" then " (" ++ diagStr ++ ")" else "") ++ "\n"

  syncErrCntRef.set 0
  wanPushErrCntRef.set 0

  let chats ← parseChatsFromMem (hwRxBufPa + bOff.toUInt64) bLen
  let mut totUnread : Nat := 0
  for c in chats do
    totUnread := totUnread + c.unread.toNat
  let u8 : UInt8 := if totUnread > 255 then 255 else totUnread.toUInt8
  let mut topSig : UInt64 := 14695981039346656037
  match chats with
  | c0 :: _ =>
    for i in [:c0.chatId.size] do
      topSig := (topSig ^^^ (c0.chatId.get! i).toUInt64) * 1099511628211
    for i in [:c0.preview.size] do
      topSig := (topSig ^^^ (c0.preview.get! i).toUInt64) * 1099511628211
  | [] => pure ()
  let bDone ← beeperRef.get
  let prevUnread := bDone.totalUnread
  let hadBase ← hasBaselineRef.get
  let prevTopSig ← lastTopSigRef.get
  let changed := !hadBase || u8 != prevUnread || (chats.length > 0 && topSig != prevTopSig) || bDone.state != 2
  beeperRef.set { bDone with
    httpStatus := st
    hostIp := (if resolvedIp != 0 then resolvedIp else bDone.hostIp)
    state := 2
    chats := chats
    totalUnread := u8
    statusMsg := "Synced " ++ Nat.repr chats.length ++ (if tlsMode then " (CF)" else " chats")
    gen := if changed then bDone.gen + 1 else bDone.gen
  }
  if changed then
    syncEl1BeeperShm sharedBase
  bgChangedRef.set changed
  let now ← Hal.timeMs
  lastSyncMsRef.set now
  lastTopSigRef.set topSig
  hasBaselineRef.set true
  if hadBase && u8 > prevUnread && !(← notifActiveRef.get) then
    let (nTitle, nPrev) :=
      match chats with
      | c0 :: _ =>
        let t := match String.fromUTF8? c0.title with | some s => s | none => "New Message"
        let p := match String.fromUTF8? c0.preview with | some s => s | none => ""
        (t, p)
      | [] => ("New Message", "")
    notifCntRef.set ((← notifCntRef.get) + 1)
    notifTitleRef.set nTitle
    notifPreviewRef.set nPrev
    notifUnreadRef.set u8
    notifUntilMsRef.set (now + 5000)
    notifActiveRef.set true
    notifDirtyRef.set true
  return "BEEPER SYNC: OK http=" ++ Nat.repr st.toNat ++ " chats=" ++ Nat.repr chats.length ++
    " unread=" ++ Nat.repr u8.toNat ++ (if tlsMode then " via=cf_tls13\n" else "\n")

def syncMessages (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) (chatIdx : UInt8) : BaseIO String := do
  if ← qemuSimRef.get then
    let b0 ← beeperRef.get
    let ms := simMsgsFor chatIdx.toNat
    beeperRef.set { b0 with activeChatIdx := chatIdx, state := 2, statusMsg := "Thread loaded (QEMU Sim)", msgs := ms, gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return "BEEPER MSGS: OK (QEMU Sim)\n"
  let b0 ← beeperRef.get
  let readyCfg := b0.configured && b0.token.size > 0 &&
    (if b0.tlsMode then (b0.pubHost.size > 0 && b0.spkiPin.size == 32) else b0.hostIp != 0)
  if !readyCfg then
    return "BEEPER MSGS: ERR not_configured\n"
  if !(← Modem.isNetReady wRef) then
    return "BEEPER MSGS: ERR net_down\n"
  let idx := chatIdx.toNat
  let some chat := getListAt b0.chats idx
    | return "BEEPER MSGS: ERR bad_chat_idx\n"
  let tlsMode := b0.tlsMode
  let hostIp := b0.hostIp
  let wanIp := b0.wanIp
  let hostPort := b0.hostPort
  let pubHost := copyBytes b0.pubHost
  let spkiPin := copyBytes b0.spkiPin
  let tokCopy := copyBytes b0.token
  let encId := urlEncodeByteArray chat.chatId
  let encStr := match String.fromUTF8? encId with | some s => s | none => ""
  let path := "/v1/chats/" ++ encStr ++ "/messages?limit=8"
  let hostHdr := buildHostHdr tlsMode hostIp hostPort pubHost
  let req := buildBeeperGetReq hostHdr path tokCopy

  let b1 ← beeperRef.get
  beeperRef.set { b1 with activeChatIdx := chatIdx, state := 1, statusMsg := "Loading messages...", gen := b1.gen + 1 }
  syncEl1BeeperShm sharedBase
  let (st, bOff, bLen, _) ← runBeeperTransport wRef tlsMode hostIp wanIp hostPort pubHost spkiPin req
  if st != 200 || bLen == 0 then
    let eMsg ← errStatusText st tlsMode
    let te ← tlsErrRef.get
    let bErr ← beeperRef.get
    beeperRef.set { bErr with httpStatus := st, state := 3, statusMsg := eMsg, gen := bErr.gen + 1 }
    syncEl1BeeperShm sharedBase
    return "BEEPER MSGS: ERR http=" ++ Nat.repr st.toNat ++ " tls=" ++ Nat.repr te.toNat ++ "\n"

  let msgs ← parseMessagesFromMem (hwRxBufPa + bOff.toUInt64) bLen
  let bDone ← beeperRef.get
  beeperRef.set { bDone with
    httpStatus := st
    state := 2
    activeChatIdx := chatIdx
    msgs := msgs
    statusMsg := "Loaded " ++ Nat.repr msgs.length ++ " msgs"
    gen := bDone.gen + 1
  }
  syncEl1BeeperShm sharedBase
  return "BEEPER MSGS: OK http=" ++ Nat.repr st.toNat ++ " chat=" ++ Nat.repr idx ++ " msgs=" ++ Nat.repr msgs.length ++ "\n"
end

def sendReplyFromEl1Shm (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO String := do
  if sharedBase == 0 then return "BEEPER SEND: ERR no_shared\n"
  let reqPa := sharedBase + el1BeeperReqOff
  Hal.dcacheCivac reqPa 256
  let chatIdx ← Hal.rd8 (reqPa + 0)
  let mLen := (← Hal.rd8 (reqPa + 1)).toNat
  let text ← if mLen > 0 && mLen <= 120 then Hal.readBytes (reqPa + 4) mLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  Hal.memzero reqPa 256
  Hal.dcacheCivac reqPa 256
  if text.size == 0 then
    return "BEEPER SEND: ERR empty_msg\n"
  let b0 ← beeperRef.get
  if ← qemuSimRef.get then
    let newMsg : BeeperMsg := { sender := "Me".toUTF8, text := text, isSender := true }
    beeperRef.set { b0 with activeChatIdx := chatIdx, state := 2, statusMsg := "Sent (QEMU Sim)", msgs := b0.msgs ++ [newMsg], gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return "BEEPER SEND: OK (QEMU Sim)\n"
  if !b0.configured || !(← Modem.isNetReady wRef) then
    return "BEEPER SEND: ERR offline\n"
  let idx := chatIdx.toNat
  let some chat := getListAt b0.chats idx
    | return "BEEPER SEND: ERR bad_chat_idx\n"
  let chatIdCopy := copyBytes chat.chatId
  let tokCopy := copyBytes b0.token
  let tlsMode := b0.tlsMode
  let hostIp := b0.hostIp
  let wanIp := b0.wanIp
  let hostPort := b0.hostPort
  let pubHost := copyBytes b0.pubHost
  let spkiPin := copyBytes b0.spkiPin

  let b1 ← beeperRef.get
  beeperRef.set { b1 with state := 1, statusMsg := "Sending reply...", gen := b1.gen + 1 }
  syncEl1BeeperShm sharedBase
  let hostHdr := buildHostHdr tlsMode hostIp hostPort pubHost
  let req := buildBeeperPostMsgReq hostHdr chatIdCopy text tokCopy
  let (st, _, _, _) ← runBeeperTransport wRef tlsMode hostIp wanIp hostPort pubHost spkiPin req
  if st == 200 || st == 201 || st == 202 then
    let _ ← syncMessages sharedBase wRef chatIdx
    return "BEEPER SEND: OK http=" ++ Nat.repr st.toNat ++ "\n"
  let eMsg ← errStatusText st tlsMode
  let bErr ← beeperRef.get
  beeperRef.set { bErr with httpStatus := st, state := 3, statusMsg := eMsg, gen := bErr.gen + 1 }
  syncEl1BeeperShm sharedBase
  return "BEEPER SEND: ERR http=" ++ Nat.repr st.toNat ++ "\n"

private def buildBeeperStartChatReq (hostHdr : String) (accountId recip text : @& ByteArray)
    (token : @& ByteArray) : ByteArray :=
  let escAcc := jsonEscapeByteArray accountId
  let escRecip := jsonEscapeByteArray recip
  let escTxt := jsonEscapeByteArray text
  let hasAt := Id.run do
    let mut found := false
    for i in [:recip.size] do
      if WifiWpa.byteAt recip i == 0x40 then found := true
    return found
  let userField := if hasAt then "email" else "phoneNumber"
  let body :=
    pushAscii (pushBytes (pushAscii (pushBytes (pushAscii (pushBytes
      (pushAscii (ByteArray.emptyWithCapacity (64 + escAcc.size + escRecip.size + escTxt.size))
      "{\"accountID\":\"") escAcc) ("\",\"user\":{\"" ++ userField ++ "\":\"")) escRecip)
      "\"},\"allowInvite\":true,\"messageText\":\"") escTxt) "\"}"
  let r := ByteArray.emptyWithCapacity (180 + token.size + body.size + hostHdr.length)
  let r := pushAscii r ("POST /v1/chats/start HTTP/1.0\r\nHost: " ++ hostHdr ++ "\r\nAuthorization: Bearer ")
  let r := pushBytes r token
  let r := pushAscii r ("\r\nContent-Type: application/json\r\nContent-Length: " ++ Nat.repr body.size ++ "\r\nConnection: close\r\n\r\n")
  pushBytes r body

private def parseFirstAccountIdMem (pa : UInt64) (len : Nat) (preferTwilio : Bool) : BaseIO ByteArray := do
  let mut p : Nat := 0
  let mut firstId := ByteArray.emptyWithCapacity 0
  for _ in [:4096] do
    if p >= len then break
    let b ← Hal.rd8 (pa + p.toUInt64)
    if b == 0x22 then
      let (k, pAfterK) ← readJsonString pa p len 32
      let pCol ← skipWs pa pAfterK len
      if pCol < len && (← Hal.rd8 (pa + pCol.toUInt64)) == 0x3A then
        let pVal ← skipWs pa (pCol + 1) len
        if asciiEqBytes k "accountID" && pVal < len && (← Hal.rd8 (pa + pVal.toUInt64)) == 0x22 then
          let (v, pEnd) ← readJsonString pa pVal len 48
          if v.size > 0 then
            if asciiEqBytes v "twilio_sms" && preferTwilio then return v
            if firstId.size == 0 then firstId := v
          p := if pEnd > p then pEnd else p + 1
        else
          p := if pAfterK > p then pAfterK else p + 1
      else
        p := if pAfterK > p then pAfterK else p + 1
    else
      p := p + 1
  if firstId.size > 0 then return firstId
  return "twilio_sms".toUTF8

def startChatFromEl1Shm (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO String := do
  if sharedBase == 0 then return "BEEPER START: ERR no_shared\n"
  let reqPa := sharedBase + el1BeeperReqOff
  Hal.dcacheCivac reqPa 256
  let mLen := (← Hal.rd8 (reqPa + 1)).toNat
  let rLen := (← Hal.rd8 (reqPa + 2)).toNat
  let text ← if mLen > 0 && mLen <= 120 then Hal.readBytes (reqPa + 4) mLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  let recip ← if rLen > 0 && rLen <= 48 then Hal.readBytes (reqPa + 132) rLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  Hal.memzero reqPa 256
  Hal.dcacheCivac reqPa 256
  if recip.size == 0 || text.size == 0 then
    return "BEEPER START: ERR empty_args\n"
  let b0 ← beeperRef.get
  if ← qemuSimRef.get then
    let newChat : BeeperChat := { chatId := "!simnew:silo".toUTF8, title := recip, network := "SMS".toUTF8, preview := text, unread := 0 }
    beeperRef.set { b0 with state := 2, statusMsg := "Started chat (QEMU Sim)", chats := newChat :: b0.chats, gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return "BEEPER START: OK (QEMU Sim)\n"
  if !b0.configured || !(← Modem.isNetReady wRef) then
    return "BEEPER START: ERR offline\n"
  let tokCopy := copyBytes b0.token
  let tlsMode := b0.tlsMode
  let hostIp := b0.hostIp
  let wanIp := b0.wanIp
  let hostPort := b0.hostPort
  let pubHost := copyBytes b0.pubHost
  let spkiPin := copyBytes b0.spkiPin
  let hostHdr := buildHostHdr tlsMode hostIp hostPort pubHost
  let b1 ← beeperRef.get
  beeperRef.set { b1 with state := 1, statusMsg := "Starting chat...", gen := b1.gen + 1 }
  syncEl1BeeperShm sharedBase
  let accReq := buildBeeperGetReq hostHdr "/v1/accounts" tokCopy
  let (stAcc, accOff, accLen, _) ← runBeeperTransport wRef tlsMode hostIp wanIp hostPort pubHost spkiPin accReq
  let preferTw := (WifiWpa.byteAt recip 0 == 0x2B) || (WifiWpa.byteAt recip 0 >= 0x30 && WifiWpa.byteAt recip 0 <= 0x39)
  let acctId ←
    if stAcc == 200 && accLen > 0 then
      parseFirstAccountIdMem (hwRxBufPa + accOff.toUInt64) accLen preferTw
    else
      pure "twilio_sms".toUTF8
  let req := buildBeeperStartChatReq hostHdr acctId recip text tokCopy
  let (st, _, _, _) ← runBeeperTransport wRef tlsMode hostIp wanIp hostPort pubHost spkiPin req
  if st == 200 || st == 201 || st == 202 then
    let _ ← syncChats sharedBase wRef
    return "BEEPER START: OK http=" ++ Nat.repr st.toNat ++ "\n"
  let eMsg ← errStatusText st tlsMode
  let bErr ← beeperRef.get
  beeperRef.set { bErr with httpStatus := st, state := 3, statusMsg := eMsg, gen := bErr.gen + 1 }
  syncEl1BeeperShm sharedBase
  return "BEEPER START: ERR http=" ++ Nat.repr st.toNat ++ "\n"

def provision
    (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState)
    (hostIp : UInt32) (hostPort : UInt16) (token : @& ByteArray) : BaseIO String := do
  if hostIp == 0 || hostPort == 0 || token.size == 0 || token.size > 96 then
    return "BEEPER CFG: ERR bad_args\n"
  let b0 ← beeperRef.get
  let tokCopy := copyBytes token
  beeperRef.set { b0 with
    configured := true
    tlsMode := false
    hostIp := hostIp
    wanIp := 0
    hostPort := hostPort
    hostMacHi := 0
    hostMacLo := 0
    hostMacIp := 0
    pubHost := ByteArray.emptyWithCapacity 0
    spkiPin := ByteArray.emptyWithCapacity 0
    token := tokCopy
    state := 0
    statusMsg := "Configured"
    gen := b0.gen + 1
  }
  hasBaselineRef.set false
  lastTopSigRef.set 0
  syncEl1BeeperShm sharedBase
  if ← Modem.isNetReady wRef then
    let sMsg ← syncChats sharedBase wRef
    return "BEEPER CFG: OK port=" ++ Nat.repr hostPort.toNat ++ " -> " ++ sMsg
  return "BEEPER CFG: OK port=" ++ Nat.repr hostPort.toNat ++ " waiting_net=1\n"

def provisionPublic
    (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState)
    (wanIp : UInt32) (hostPort : UInt16) (pubHost spkiPin token : @& ByteArray) : BaseIO String := do
  if pubHost.size == 0 || pubHost.size > 48 || spkiPin.size != 32 || hostPort == 0 || token.size == 0 || token.size > 96 then
    return "BEEPER PUB: ERR bad_args\n"
  let b0 ← beeperRef.get
  let hostCopy := copyBytes pubHost
  let pinCopy := copyBytes spkiPin
  let tokCopy := copyBytes token
  let hostStr := match String.fromUTF8? hostCopy with | some s => s | none => "cf"
  beeperRef.set { b0 with
    configured := true
    tlsMode := true
    hostIp := wanIp
    wanIp := wanIp
    hostPort := hostPort
    hostMacHi := 0
    hostMacLo := 0
    hostMacIp := 0
    pubHost := hostCopy
    spkiPin := pinCopy
    token := tokCopy
    state := 0
    statusMsg := "Configured CF:" ++ hostStr
    gen := b0.gen + 1
  }
  hasBaselineRef.set false
  lastTopSigRef.set 0
  syncEl1BeeperShm sharedBase
  if ← Modem.isNetReady wRef then
    let sMsg ← syncChats sharedBase wRef
    return "BEEPER PUB: OK host=" ++ hostStr ++ " port=" ++ Nat.repr hostPort.toNat ++ " -> " ++ sMsg
  return "BEEPER PUB: OK host=" ++ hostStr ++ " port=" ++ Nat.repr hostPort.toNat ++ " waiting_net=1\n"

-- ============================================================================
-- Push Notification (`SBPN` UDP/5113 + Background CF TLS 1.3 Diff Sync)
-- ============================================================================

private def asciiSliceSanitized (eth : @& ByteArray) (off len : Nat) : String := Id.run do
  let mut bs := ByteArray.emptyWithCapacity len
  for i in [:len] do
    if off + i < eth.size then
      let b := eth.get! (off + i)
      bs := bs.push (if b >= 0x20 && b <= 0x7E then b else 0x20)
  match String.fromUTF8? bs with
  | some s => s
  | none => ""

def parseSbpnPush (eth : @& ByteArray) : Option (UInt32 × UInt8 × String × String) :=
  if eth.size < 54 || eth.size > 1518 then none
  else if SiloPlatform.read16Be eth 12 != 0x0800 then none
  else if (eth.get! 14 &&& 0xF0) != 0x40 || (eth.get! 14 &&& 0x0F) < 5 then none
  else if eth.get! 23 != 17 then none
  else
    let ihl := (eth.get! 14 &&& 0x0F).toNat * 4
    let uOff := 14 + ihl
    let ipTot := (SiloPlatform.read16Be eth 16).toNat
    if ipTot < ihl + 20 || 14 + ipTot > eth.size then none
    else if SiloPlatform.read16Be eth (uOff + 2) != sbpnPort then none
    else
      let uLen := (SiloPlatform.read16Be eth (uOff + 4)).toNat
      let pOff := uOff + 8
      if uLen < 20 || pOff + 12 > 14 + ipTot then none
      else if eth.get! pOff != 0x53 || eth.get! (pOff + 1) != 0x42 ||
              eth.get! (pOff + 2) != 0x50 || eth.get! (pOff + 3) != 0x4E ||
              eth.get! (pOff + 4) != 1 then none
      else
        let unread := eth.get! (pOff + 5)
        let tLen0 := (eth.get! (pOff + 6)).toNat
        let pLen0 := (eth.get! (pOff + 7)).toNat
        let tLen := if tLen0 <= 32 then tLen0 else 32
        let pLen := if pLen0 <= 48 then pLen0 else 48
        let seq : UInt32 :=
          (eth.get! (pOff + 8)).toUInt32 |||
          ((eth.get! (pOff + 9)).toUInt32 <<< 8) |||
          ((eth.get! (pOff + 10)).toUInt32 <<< 16) |||
          ((eth.get! (pOff + 11)).toUInt32 <<< 24)
        if pOff + 12 + tLen + pLen > 14 + ipTot then none
        else
          let title := asciiSliceSanitized eth (pOff + 12) tLen
          let preview := asciiSliceSanitized eth (pOff + 12 + tLen) pLen
          some (seq, unread, title, preview)

private def readJsonDecNat (pa : UInt64) (pos0 endIdx : Nat) : BaseIO (Nat × Nat) := do
  let mut p := pos0
  let mut n : Nat := 0
  while p < endIdx do
    let b ← Hal.rd8 (pa + p.toUInt64)
    if b >= 0x30 && b <= 0x39 then
      n := n * 10 + (b - 0x30).toNat
      p := p + 1
    else
      break
  return (n, p)

private def parseWanPushEventMem (pa : UInt64) (len : Nat) : BaseIO (Option (Bool × UInt32 × UInt8 × String × String)) := do
  let mut p : Nat := 0
  let mut changed := false
  let mut hasChanged := false
  let mut seq : UInt32 := 0
  let mut unread : UInt8 := 0
  let mut title := ByteArray.emptyWithCapacity 0
  let mut preview := ByteArray.emptyWithCapacity 0
  for _ in [:2048] do
    if p >= len then break
    let b ← Hal.rd8 (pa + p.toUInt64)
    if b == 0x22 then
      let (k, pAfterK) ← readJsonString pa p len 24
      let pCol ← skipWs pa pAfterK len
      if pCol < len && (← Hal.rd8 (pa + pCol.toUInt64)) == 0x3A then
        let pVal ← skipWs pa (pCol + 1) len
        if asciiEqBytes k "changed" && pVal < len then
          let vb ← Hal.rd8 (pa + pVal.toUInt64)
          hasChanged := true
          changed := vb == 0x74 -- 't'
          p := if pVal + 1 > p then pVal + 1 else p + 1
        else if asciiEqBytes k "seq" then
          let (n, pEnd) ← readJsonDecNat pa pVal len
          seq := n.toUInt32
          p := if pEnd > p then pEnd else p + 1
        else if asciiEqBytes k "unread" then
          let (n, pEnd) ← readJsonDecNat pa pVal len
          unread := (if n <= 99 then n else 99).toUInt8
          p := if pEnd > p then pEnd else p + 1
        else if asciiEqBytes k "title" then
          let (v, pEnd) ← readJsonString pa pVal len 32
          title := v
          p := if pEnd > p then pEnd else p + 1
        else if asciiEqBytes k "preview" then
          let (v, pEnd) ← readJsonString pa pVal len 48
          preview := v
          p := if pEnd > p then pEnd else p + 1
        else
          p := if pAfterK > p then pAfterK else p + 1
      else
        p := if pAfterK > p then pAfterK else p + 1
    else
      p := p + 1
  if !hasChanged then return none
  let tStr := match String.fromUTF8? title with | some s => s | none => "New Message"
  let pStr := match String.fromUTF8? preview with | some s => s | none => ""
  return some (changed, seq, unread, tStr, pStr)

private def wanPushBackoffMs (streak : UInt8) : UInt64 :=
  if streak <= 1 then 5000
  else if streak == 2 then 15000
  else if streak == 3 then 60000
  else if streak == 4 then 180000
  else 300000

private def bumpWanPushBackoff : BaseIO Unit := do
  let c0 ← wanPushErrCntRef.get
  let c1 : UInt8 := if c0 < 5 then c0 + 1 else 5
  wanPushErrCntRef.set c1
  wanPushNextTryRef.set ((← Hal.timeMs) + wanPushBackoffMs c1)

private def closeWanPushSess (wRef : IO.Ref WifiKexec.WdevState) (sendCloseNotify : Bool) : BaseIO Unit := do
  let ph ← wanPushPhaseRef.get
  if ph == 2 then
    Tls13.setBufBases pushTlsArenaPa pushTlsRxPa pushTlsTxPa
    if sendCloseNotify && (← Tls13.tlsGetState) == Tls13.stEstablished then
      let cnl := (← Tls13.tlsBuildCloseNotify).toNat
      if cnl > 0 then
        let cnBytes ← Tls13.readTxBytes cnl
        Tls13.zeroTx cnl
        if let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
          let acc ← wanPushAccRef.get
          let seqF ← sendTcpDataChunked wRef (← wanPushDstMacHiRef.get) (← wanPushDstMacLoRef.get)
            myMacHi myMacLo (← wanPushMyIpRef.get) (← wanPushDstIpRef.get)
            (← wanPushSportRef.get) (← wanPushPortRef.get) acc.mySeq acc.srvSeq cnBytes
          let finFrm := buildIpv4TcpFrame (← wanPushDstMacHiRef.get) (← wanPushDstMacLoRef.get)
            myMacHi myMacLo (← wanPushMyIpRef.get) (← wanPushDstIpRef.get)
            (← wanPushSportRef.get) (← wanPushPortRef.get) seqF acc.srvSeq 0x11 32768 (ByteArray.emptyWithCapacity 0)
          let _ ← Modem.netTxEth wRef finFrm
    let _ ← Tls13.tlsWipe
    Tls13.zeroRx 1536
    Tls13.zeroTx 1536
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
  wanPushPhaseRef.set 0

private def startWanPushSess (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  let b0 ← beeperRef.get
  let some (myIp, myMacHi, myMacLo, mask, _) ← Modem.netCfg wRef | return ()
  if !b0.configured || !b0.tlsMode || b0.pubHost.size == 0 || b0.spkiPin.size != 32 then
    return ()
  let dstIp :=
    if b0.hostIp != 0 then b0.hostIp
    else if b0.wanIp != 0 then b0.wanIp
    else 0
  if dstIp == 0 then
    -- Never block Core 0 on DNS inside wanPush; let async syncChats resolve & cache hostIp
    wanPushNextTryRef.set ((← Hal.timeMs) + 3000)
    return ()
  let w0 ← wRef.get
  let nextHop :=
    if w0.active && w0.dhcpIp != 0 then
      if (dstIp &&& mask) == (myIp &&& mask) then dstIp else w0.gwIp
    else dstIp
  let dstMacOpt : Option (UInt32 × UInt32) ←
    if !(w0.active && w0.dhcpIp != 0) then
      pure (some (0x0200, 0x00000001))
    else if b0.hostMacIp == nextHop && (b0.hostMacHi != 0 || b0.hostMacLo != 0) then
      pure (some (b0.hostMacHi, b0.hostMacLo))
    else if nextHop == w0.gwIp && (w0.gwMacHi != 0 || w0.gwMacLo != 0) then
      pure (some (w0.gwMacHi, w0.gwMacLo))
    else do
      -- Send 1 non-blocking ARP request and retry in 500 ms
      let req := buildArpRequestFrame myMacHi myMacLo myIp nextHop
      let _ ← Modem.netTxEth wRef req
      pure none
  let some (dstMacHi, dstMacLo) := dstMacOpt
    | do
      wanPushNextTryRef.set ((← Hal.timeMs) + 500)
      return ()
  let seqNow ← wanPushSeqRef.get
  let hostHdr := buildHostHdr true dstIp b0.hostPort b0.pubHost
  let path := "/v1/events/wait?since=" ++ Nat.repr seqNow.toNat ++ "&timeout=20"
  let req := buildBeeperGetReq hostHdr path (copyBytes b0.token)
  let sport ← nextEphemPort
  let iss ← Drbg.nextUInt32 0x57500000 b0.hostPort.toUInt64
  let synFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
    sport b0.hostPort iss 0 0x02 32768 (ByteArray.emptyWithCapacity 0)
  let _ ← Modem.netTxEth wRef synFrm
  let now ← Hal.timeMs
  wanPushDstMacHiRef.set dstMacHi
  wanPushDstMacLoRef.set dstMacLo
  wanPushDstIpRef.set dstIp
  wanPushMyIpRef.set myIp
  wanPushSportRef.set sport
  wanPushPortRef.set b0.hostPort
  wanPushMySeq0Ref.set (iss + 1)
  wanPushReqRef.set req
  wanPushStartMsRef.set now
  wanPushPhaseRef.set 1

private def handleWanPushEth (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Unit := do
  let ph ← wanPushPhaseRef.get
  if ph == 0 then return ()
  let dstIp ← wanPushDstIpRef.get
  let myIp ← wanPushMyIpRef.get
  let dstPort ← wanPushPortRef.get
  let sport ← wanPushSportRef.get
  let some seg := parseTcpSegmentMeta eth dstIp myIp dstPort sport | return ()
  if ph == 1 then
    if (seg.flags &&& 0x04) != 0 then
      wanPushPhaseRef.set 0
      wanPushNextTryRef.set ((← Hal.timeMs) + 3000)
      return ()
    let mySeq0 ← wanPushMySeq0Ref.get
    if (seg.flags &&& 0x12) == 0x12 && seg.ack == mySeq0 then
      let b0 ← beeperRef.get
      let w1 ← wRef.get
      let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return ()
      let dstMacHi ← wanPushDstMacHiRef.get
      let dstMacLo ← wanPushDstMacLoRef.get
      let srvSeq0 := seg.seq + 1
      let ackFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort mySeq0 srvSeq0 0x10 32768 (ByteArray.emptyWithCapacity 0)
      let _ ← Modem.netTxEth wRef ackFrm
      Tls13.setBufBases pushTlsArenaPa pushTlsRxPa pushTlsTxPa
      let _ ← Tls13.tlsInit 0
      Tls13.writeRxBytes 0 b0.spkiPin
      let sp ← Tls13.tlsSetPinRx
      Tls13.zeroRx 64
      if sp == 0 then
        let _ ← Tls13.tlsWipe
        Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
        wanPushPhaseRef.set 0
        wanPushNextTryRef.set ((← Hal.timeMs) + 5000)
        return ()
      Tls13.zeroRx 192
      Tls13.writeRxBytes 0 b0.pubHost
      fillTlsEntropy sport.toUInt32 (mySeq0 - 1) w1.devKey
      let chLen := (← Tls13.tlsBuildClientHelloRx b0.pubHost.size.toUInt32).toNat
      Tls13.zeroRx 192
      if chLen == 0 then
        let _ ← Tls13.tlsWipe
        Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
        wanPushPhaseRef.set 0
        wanPushNextTryRef.set ((← Hal.timeMs) + 5000)
        return ()
      let chBytes ← Tls13.readTxBytes chLen
      Tls13.zeroTx chLen
      let mySeq1 ← sendTcpDataChunked wRef dstMacHi dstMacLo myMacHi myMacLo myIp dstIp
        sport dstPort mySeq0 srvSeq0 chBytes
      Hal.memzero pushHttpBufPa pushHttpCap.toUInt64
      wanPushAccRef.set { mySeq := mySeq1, srvSeq := srvSeq0 }
      wanPushPhaseRef.set 2
      Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
  else if ph == 2 then
    Tls13.setBufBases pushTlsArenaPa pushTlsRxPa pushTlsTxPa
    let acc0 ← wanPushAccRef.get
    let req ← wanPushReqRef.get
    let (_, acc') ← handleTlsRxSegment wRef (← wanPushDstMacHiRef.get) (← wanPushDstMacLoRef.get)
      dstIp sport dstPort req pushHttpBufPa pushHttpCap acc0 seg eth
    wanPushAccRef.set acc'
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    if acc'.done then
      if acc'.tlsErr == 0 && acc'.hdrEnd > 0 && acc'.rxLen > acc'.hdrEnd then
        let bOff := acc'.hdrEnd
        match ← resolveBodyLenMem pushHttpBufPa bOff acc'.rxLen acc'.isChunked with
        | none =>
          bumpWanPushBackoff
        | some bLen =>
          match ← parseWanPushEventMem (pushHttpBufPa + bOff.toUInt64) bLen with
          | some (changed, evSeq, unread, title, preview) =>
            wanPushErrCntRef.set 0
            wanPushNextTryRef.set ((← Hal.timeMs) + 1000)
            if evSeq > (← wanPushSeqRef.get) then
              wanPushSeqRef.set evSeq
            if changed then
              pushRxCntRef.set ((← pushRxCntRef.get) + 1)
              pushPendingSyncRef.set true
              let now ← Hal.timeMs
              notifCntRef.set ((← notifCntRef.get) + 1)
              notifTitleRef.set title
              notifPreviewRef.set preview
              notifUnreadRef.set (if unread > 0 then unread else 1)
              notifUntilMsRef.set (now + 8000)
              notifActiveRef.set true
              notifDirtyRef.set true
          | none =>
            bumpWanPushBackoff
      else
        bumpWanPushBackoff
      closeWanPushSess wRef true

-- ============================================================================
-- Non-Blocking Beeper Async Job (`syncChats`, `syncMessages`, `sendReply`, `startChat`)
-- ============================================================================

-- Scalar job kinds: 0=none, 1=syncChats, 2=syncMessages, 3=sendReply, 4=startChatAcc, 5=startChatPost
-- Scalar job phases: 0=idle, 1=dns, 2=arp, 3=syn, 4=http, 5=tls
private structure BeeperAsyncMeta where
  kind       : UInt8  := 0
  chatIdx    : UInt8  := 0
  phase      : UInt8  := 0
  tlsMode    : Bool   := false
  sharedBase : UInt64 := 0
  dstIp      : UInt32 := 0
  myIp       : UInt32 := 0
  dstMacHi   : UInt32 := 0
  dstMacLo   : UInt32 := 0
  dstPort    : UInt16 := 0
  sport      : UInt16 := 0
  dnsTxId    : UInt16 := 0
  dnsIp      : UInt32 := 0
  arpTgtIp   : UInt32 := 0
  mySeq      : UInt32 := 0
  deadlineMs : UInt64 := 0
  nextTxMs   : UInt64 := 0
  lastRxMs   : UInt64 := 0
  deriving Inhabited

initialize asyncMetaRef       : IO.Ref BeeperAsyncMeta ← IO.mkRef {}
initialize asyncHttpAccRef    : IO.Ref TcpRxAcc ← IO.mkRef { srvSeq := 0 }
initialize asyncTlsAccRef     : IO.Ref TlsRxAcc ← IO.mkRef { mySeq := 0, srvSeq := 0 }
initialize asyncPubHostRef    : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize asyncSpkiPinRef    : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize asyncReqRef        : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize asyncRecipRef      : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize asyncTextRef       : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize asyncUiDirtyRef    : IO.Ref Bool ← IO.mkRef false
initialize lastRouteEpochRef  : IO.Ref UInt32 ← IO.mkRef 0

def isAsyncJobActive : BaseIO Bool := do
  return (← asyncMetaRef.get).phase != 0

private def cancelAsyncJob : BaseIO Unit := do
  let m ← asyncMetaRef.get
  if m.phase == 5 then
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    let _ ← Tls13.tlsWipe
    Tls13.zeroRx 1536
    Tls13.zeroTx 1536
  asyncMetaRef.set {}
  asyncHttpAccRef.set { srvSeq := 0 }
  asyncTlsAccRef.set { mySeq := 0, srvSeq := 0 }

private def launchAsyncSyn (wRef : IO.Ref WifiKexec.WdevState) (dstMacHi dstMacLo : UInt32) : BaseIO Unit := do
  let m ← asyncMetaRef.get
  let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | do
    asyncMetaRef.set {}; return ()
  let sport ← nextEphemPort
  let iss ← Drbg.nextUInt32 0x42454550 m.dstPort.toUInt64
  let synFrm := buildIpv4TcpFrame dstMacHi dstMacLo myMacHi myMacLo myIp m.dstIp
    sport m.dstPort iss 0 0x02 32768 (ByteArray.emptyWithCapacity 0)
  let _ ← Modem.netTxEth wRef synFrm
  let now ← Hal.timeMs
  asyncMetaRef.set { m with
    phase := 3, dstMacHi := dstMacHi, dstMacLo := dstMacLo, myIp := myIp,
    sport := sport, mySeq := iss + 1, deadlineMs := now + 3500, nextTxMs := now + 750 }

private def launchAsyncArpOrSyn (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  let m ← asyncMetaRef.get
  let some (myIp, myMacHi, myMacLo, mask, _) ← Modem.netCfg wRef | do
    asyncMetaRef.set {}; return ()
  let w0 ← wRef.get
  if !(w0.active && w0.dhcpIp != 0) then
    launchAsyncSyn wRef 0x0200 0x00000001
    return ()
  let nextHop := if (m.dstIp &&& mask) == (myIp &&& mask) then m.dstIp else w0.gwIp
  let b0 ← beeperRef.get
  if b0.hostMacIp == nextHop && (b0.hostMacHi != 0 || b0.hostMacLo != 0) then
    launchAsyncSyn wRef b0.hostMacHi b0.hostMacLo
    return ()
  if nextHop == w0.gwIp && (w0.gwMacHi != 0 || w0.gwMacLo != 0) then
    launchAsyncSyn wRef w0.gwMacHi w0.gwMacLo
    return ()
  let arpFrm := buildArpRequestFrame myMacHi myMacLo myIp nextHop
  let _ ← Modem.netTxEth wRef arpFrm
  let now ← Hal.timeMs
  asyncMetaRef.set { m with phase := 2, arpTgtIp := nextHop, deadlineMs := now + 1800, nextTxMs := now + 350 }

private def startAsyncJobCore (wRef : IO.Ref WifiKexec.WdevState)
    (kind chatIdx : UInt8) (sharedBase : UInt64) (tlsMode : Bool) (dstIp : UInt32) (dstPort : UInt16)
    (pubHost spkiPin req : @& ByteArray) : BaseIO Unit := do
  cancelAsyncJob
  asyncPubHostRef.set (copyBytes pubHost)
  asyncSpkiPinRef.set (copyBytes spkiPin)
  asyncReqRef.set (copyBytes req)
  asyncMetaRef.set {
    kind := kind, chatIdx := chatIdx, phase := 0, tlsMode := tlsMode,
    sharedBase := sharedBase, dstIp := dstIp, dstPort := dstPort }
  if dstIp != 0 then
    launchAsyncArpOrSyn wRef
    return ()
  if pubHost.size == 0 then
    asyncMetaRef.set {}
    return ()
  if let some litIp := parseIpv4Literal? pubHost then
    asyncMetaRef.modify fun cur => { cur with dstIp := litIp }
    launchAsyncArpOrSyn wRef
    return ()
  let some (myIp, myMacHi, myMacLo, _, dnsIp) ← Modem.netCfg wRef | do
    asyncMetaRef.set {}; return ()
  let w0 ← wRef.get
  let effDns := if dnsIp != 0 then dnsIp else 0x01010101
  let (dMacHi, dMacLo) :=
    if !(w0.active && w0.dhcpIp != 0) then (0x0200, 0x00000001)
    else if w0.gwMacHi != 0 || w0.gwMacLo != 0 then (w0.gwMacHi, w0.gwMacLo)
    else (0xFFFF, 0xFFFFFFFF)
  let sport ← nextEphemPort
  let txId : UInt16 := sport ^^^ 0x5110
  match buildDnsQueryA txId pubHost with
  | none => asyncMetaRef.set {}
  | some qPay =>
    let frm := buildIpv4UdpFrame dMacHi dMacLo myMacHi myMacLo myIp effDns sport 53 qPay
    let _ ← Modem.netTxEth wRef frm
    let now ← Hal.timeMs
    asyncMetaRef.modify fun cur => { cur with
      phase := 1, dnsTxId := txId, sport := sport, dnsIp := effDns,
      deadlineMs := now + 3600, nextTxMs := now + 750 }

private def finishAsyncJob (wRef : IO.Ref WifiKexec.WdevState) (st : UInt16) (bOff bLen : Nat) : BaseIO Unit := do
  let m ← asyncMetaRef.get
  asyncMetaRef.set {}
  asyncHttpAccRef.set { srvSeq := 0 }
  asyncTlsAccRef.set { mySeq := 0, srvSeq := 0 }
  asyncUiDirtyRef.set true
  let now ← Hal.timeMs
  if m.kind == 1 then -- syncChats
    if st != 200 || bLen == 0 then
      let eMsg ← errStatusText st m.tlsMode
      let bErr ← beeperRef.get
      let errC0 ← syncErrCntRef.get
      syncErrCntRef.set (if errC0 < 4 then errC0 + 1 else 4)
      let statusChanged := bErr.httpStatus != st || bErr.state != 3
      beeperRef.set { bErr with
        httpStatus := st, hostIp := (if m.dstIp != 0 then m.dstIp else bErr.hostIp),
        state := 3, statusMsg := eMsg, gen := if statusChanged then bErr.gen + 1 else bErr.gen }
      if statusChanged then syncEl1BeeperShm m.sharedBase
      return ()
    syncErrCntRef.set 0
    wanPushErrCntRef.set 0
    let chats ← parseChatsFromMem (hwRxBufPa + bOff.toUInt64) bLen
    let mut totUnread : Nat := 0
    for c in chats do totUnread := totUnread + c.unread.toNat
    let u8 : UInt8 := if totUnread > 255 then 255 else totUnread.toUInt8
    let mut topSig : UInt64 := 14695981039346656037
    match chats with
    | c0 :: _ =>
      for i in [:c0.chatId.size] do topSig := (topSig ^^^ (c0.chatId.get! i).toUInt64) * 1099511628211
      for i in [:c0.preview.size] do topSig := (topSig ^^^ (c0.preview.get! i).toUInt64) * 1099511628211
    | [] => pure ()
    let bDone ← beeperRef.get
    let prevUnread := bDone.totalUnread
    let hadBase ← hasBaselineRef.get
    let prevTopSig ← lastTopSigRef.get
    let changed := !hadBase || u8 != prevUnread || (chats.length > 0 && topSig != prevTopSig) || bDone.state != 2
    let effIp := if m.dstIp != 0 then m.dstIp else bDone.hostIp
    beeperRef.set { bDone with
      httpStatus := st, hostIp := effIp, state := 2, chats := chats, totalUnread := u8,
      statusMsg := "Synced " ++ Nat.repr chats.length ++ (if m.tlsMode then " (CF)" else " chats"),
      gen := if changed then bDone.gen + 1 else bDone.gen }
    if changed then syncEl1BeeperShm m.sharedBase
    lastSyncMsRef.set now
    lastTopSigRef.set topSig
    hasBaselineRef.set true
    if hadBase && u8 > prevUnread && !(← notifActiveRef.get) then
      let (nTitle, nPrev) := match chats with
        | c0 :: _ => (String.fromUTF8? c0.title |>.getD "New Message", String.fromUTF8? c0.preview |>.getD "")
        | [] => ("New Message", "")
      notifCntRef.set ((← notifCntRef.get) + 1)
      notifTitleRef.set nTitle
      notifPreviewRef.set nPrev
      notifUnreadRef.set u8
      notifUntilMsRef.set (now + 5000)
      notifActiveRef.set true
      notifDirtyRef.set true
    if changed && bDone.activeChatIdx != 0xFF && bDone.activeChatIdx.toNat < chats.length then
      let bCur ← beeperRef.get
      if let some ch := getListAt bCur.chats bCur.activeChatIdx.toNat then
        let encId := urlEncodeByteArray ch.chatId
        let encStr := String.fromUTF8? encId |>.getD ""
        let hostHdr := buildHostHdr bCur.tlsMode effIp bCur.hostPort bCur.pubHost
        let mReq := buildBeeperGetReq hostHdr ("/v1/chats/" ++ encStr ++ "/messages?limit=8") (copyBytes bCur.token)
        startAsyncJobCore wRef 2 bCur.activeChatIdx m.sharedBase bCur.tlsMode effIp bCur.hostPort bCur.pubHost bCur.spkiPin mReq
  else if m.kind == 2 then -- syncMessages
    if st != 200 || bLen == 0 then
      let eMsg ← errStatusText st m.tlsMode
      let bErr ← beeperRef.get
      beeperRef.set { bErr with httpStatus := st, state := 3, statusMsg := eMsg, gen := bErr.gen + 1 }
      syncEl1BeeperShm m.sharedBase
      return ()
    let msgs ← parseMessagesFromMem (hwRxBufPa + bOff.toUInt64) bLen
    let bDone ← beeperRef.get
    beeperRef.set { bDone with
      httpStatus := st, state := 2, activeChatIdx := m.chatIdx, msgs := msgs,
      statusMsg := "Loaded " ++ Nat.repr msgs.length ++ " msgs", gen := bDone.gen + 1 }
    syncEl1BeeperShm m.sharedBase
  else if m.kind == 3 then -- sendReply
    if st == 200 || st == 201 || st == 202 then
      let bCur ← beeperRef.get
      if let some ch := getListAt bCur.chats m.chatIdx.toNat then
        let encId := urlEncodeByteArray ch.chatId
        let encStr := String.fromUTF8? encId |>.getD ""
        let hostHdr := buildHostHdr bCur.tlsMode bCur.hostIp bCur.hostPort bCur.pubHost
        let mReq := buildBeeperGetReq hostHdr ("/v1/chats/" ++ encStr ++ "/messages?limit=8") (copyBytes bCur.token)
        startAsyncJobCore wRef 2 m.chatIdx m.sharedBase bCur.tlsMode bCur.hostIp bCur.hostPort bCur.pubHost bCur.spkiPin mReq
    else
      let eMsg ← errStatusText st m.tlsMode
      let bErr ← beeperRef.get
      beeperRef.set { bErr with httpStatus := st, state := 3, statusMsg := eMsg, gen := bErr.gen + 1 }
      syncEl1BeeperShm m.sharedBase
  else if m.kind == 4 then -- startChatAcc
    let recip ← asyncRecipRef.get
    let text ← asyncTextRef.get
    let preferTw := (WifiWpa.byteAt recip 0 == 0x2B) || (WifiWpa.byteAt recip 0 >= 0x30 && WifiWpa.byteAt recip 0 <= 0x39)
    let acctId ←
      if st == 200 && bLen > 0 then parseFirstAccountIdMem (hwRxBufPa + bOff.toUInt64) bLen preferTw
      else pure "twilio_sms".toUTF8
    let bCur ← beeperRef.get
    let effIp := if m.dstIp != 0 then m.dstIp else bCur.hostIp
    let hostHdr := buildHostHdr bCur.tlsMode effIp bCur.hostPort bCur.pubHost
    let pReq := buildBeeperStartChatReq hostHdr acctId recip text (copyBytes bCur.token)
    startAsyncJobCore wRef 5 0 m.sharedBase bCur.tlsMode effIp bCur.hostPort bCur.pubHost bCur.spkiPin pReq
  else if m.kind == 5 then -- startChatPost
    if st == 200 || st == 201 || st == 202 then
      pushPendingSyncRef.set true
    else
      let eMsg ← errStatusText st m.tlsMode
      let bErr ← beeperRef.get
      beeperRef.set { bErr with httpStatus := st, state := 3, statusMsg := eMsg, gen := bErr.gen + 1 }
      syncEl1BeeperShm m.sharedBase

def startSyncChatsAsync (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  if ← qemuSimRef.get then
    let _ ← syncChats sharedBase wRef
    return ()
  let b0 ← beeperRef.get
  let readyCfg := b0.configured && b0.token.size > 0 &&
    (if b0.tlsMode then (b0.pubHost.size > 0 && b0.spkiPin.size == 32) else b0.hostIp != 0)
  if !readyCfg then
    beeperRef.set { b0 with state := 3, statusMsg := "Provision Beeper via USB", gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return ()
  if !(← Modem.isNetReady wRef) then
    beeperRef.set { b0 with state := 3, statusMsg := "Join Wi-Fi/LTE first", gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return ()
  lastSyncMsRef.set (← Hal.timeMs)
  let dstIp := if b0.hostIp != 0 then b0.hostIp else b0.wanIp
  let hostHdr := buildHostHdr b0.tlsMode dstIp b0.hostPort b0.pubHost
  let req := buildBeeperGetReq hostHdr "/v1/chats?limit=6" (copyBytes b0.token)
  startAsyncJobCore wRef 1 0 sharedBase b0.tlsMode dstIp b0.hostPort b0.pubHost b0.spkiPin req

def startSyncMessagesAsync (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) (chatIdx : UInt8) : BaseIO Unit := do
  if ← qemuSimRef.get then
    let _ ← syncMessages sharedBase wRef chatIdx
    return ()
  let b0 ← beeperRef.get
  let (allChats, _) ← mergedChatsWithSms b0.chats
  let some chat := getListAt allChats chatIdx.toNat | return ()
  if isSmsChatId chat.chatId then
    ModemSms.clearThreadUnread chat.chatId
    beeperRef.set { b0 with activeChatIdx := chatIdx, state := 2, statusMsg := "Native 3GPP SMS", gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return ()
  if !b0.configured || !(← Modem.isNetReady wRef) then return ()
  let encId := urlEncodeByteArray chat.chatId
  let encStr := String.fromUTF8? encId |>.getD ""
  let dstIp := if b0.hostIp != 0 then b0.hostIp else b0.wanIp
  let hostHdr := buildHostHdr b0.tlsMode dstIp b0.hostPort b0.pubHost
  let req := buildBeeperGetReq hostHdr ("/v1/chats/" ++ encStr ++ "/messages?limit=8") (copyBytes b0.token)
  beeperRef.set { b0 with activeChatIdx := chatIdx, state := 1, statusMsg := "Loading messages...", gen := b0.gen + 1 }
  syncEl1BeeperShm sharedBase
  startAsyncJobCore wRef 2 chatIdx sharedBase b0.tlsMode dstIp b0.hostPort b0.pubHost b0.spkiPin req

def startSendReplyAsync (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  if ← qemuSimRef.get then
    let _ ← sendReplyFromEl1Shm sharedBase wRef
    return ()
  let reqPa := sharedBase + el1BeeperReqOff
  Hal.dcacheCivac reqPa 256
  let chatIdx ← Hal.rd8 (reqPa + 0)
  let mLen := (← Hal.rd8 (reqPa + 1)).toNat
  let text ← if mLen > 0 && mLen <= 120 then Hal.readBytes (reqPa + 4) mLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  Hal.memzero reqPa 256
  Hal.dcacheCivac reqPa 256
  if text.size == 0 then return ()
  let b0 ← beeperRef.get
  let (allChats, _) ← mergedChatsWithSms b0.chats
  let some chat := getListAt allChats chatIdx.toNat | return ()
  if isSmsChatId chat.chatId then
    let ok ← ModemSms.queueSendSms chat.title text
    let stMsg := if ok then "Sending Native SMS..." else "Native SMS busy/offline"
    beeperRef.set { b0 with activeChatIdx := 0, state := if ok then 1 else 3, statusMsg := stMsg, gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return ()
  if !b0.configured || !(← Modem.isNetReady wRef) then return ()
  let dstIp := if b0.hostIp != 0 then b0.hostIp else b0.wanIp
  let hostHdr := buildHostHdr b0.tlsMode dstIp b0.hostPort b0.pubHost
  let req := buildBeeperPostMsgReq hostHdr (copyBytes chat.chatId) text (copyBytes b0.token)
  beeperRef.set { b0 with state := 1, statusMsg := "Sending reply...", gen := b0.gen + 1 }
  syncEl1BeeperShm sharedBase
  startAsyncJobCore wRef 3 chatIdx sharedBase b0.tlsMode dstIp b0.hostPort b0.pubHost b0.spkiPin req

def startStartChatAsync (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  if ← qemuSimRef.get then
    let _ ← startChatFromEl1Shm sharedBase wRef
    return ()
  let reqPa := sharedBase + el1BeeperReqOff
  Hal.dcacheCivac reqPa 256
  let mLen := (← Hal.rd8 (reqPa + 1)).toNat
  let rLen := (← Hal.rd8 (reqPa + 2)).toNat
  let text ← if mLen > 0 && mLen <= 120 then Hal.readBytes (reqPa + 4) mLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  let recip ← if rLen > 0 && rLen <= 48 then Hal.readBytes (reqPa + 132) rLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  Hal.memzero reqPa 256
  Hal.dcacheCivac reqPa 256
  if recip.size == 0 || text.size == 0 then return ()
  let b0 ← beeperRef.get
  -- Native 3GPP cellular SMS fast-path: works directly over Google Fi LTE with Wi-Fi OFF!
  if (← ModemSms.isReady) && ModemSms.isPhoneNumber recip then
    let ok ← ModemSms.queueSendSms recip text
    let stMsg := if ok then "Sending Native SMS..." else "Native SMS busy/invalid"
    beeperRef.set { b0 with activeChatIdx := 0, state := if ok then 1 else 3, statusMsg := stMsg, gen := b0.gen + 1 }
    syncEl1BeeperShm sharedBase
    return ()
  if !b0.configured || !(← Modem.isNetReady wRef) then return ()
  let dstIp := if b0.hostIp != 0 then b0.hostIp else b0.wanIp
  let hostHdr := buildHostHdr b0.tlsMode dstIp b0.hostPort b0.pubHost
  let accReq := buildBeeperGetReq hostHdr "/v1/accounts" (copyBytes b0.token)
  asyncRecipRef.set recip
  asyncTextRef.set text
  beeperRef.set { b0 with state := 1, statusMsg := "Starting chat...", gen := b0.gen + 1 }
  syncEl1BeeperShm sharedBase
  startAsyncJobCore wRef 4 0 sharedBase b0.tlsMode dstIp b0.hostPort b0.pubHost b0.spkiPin accReq

private def handleAsyncJobEth (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Unit := do
  let m ← asyncMetaRef.get
  if m.phase == 0 then return ()
  let now ← Hal.timeMs
  if m.phase == 1 then -- dns
    let some (myIp, _, _, _, _) ← Modem.netCfg wRef | return ()
    if let some ip := parseUdpDnsReplyFor eth m.dnsIp myIp m.sport m.dnsTxId 0 then
      let b0 ← beeperRef.get
      beeperRef.set { b0 with hostIp := ip }
      asyncMetaRef.set { m with dstIp := ip }
      launchAsyncArpOrSyn wRef
  else if m.phase == 2 then -- arp
    if let some (mHi, mLo) := parseArpReplyFor eth m.arpTgtIp then
      let b0 ← beeperRef.get
      beeperRef.set { b0 with hostMacHi := mHi, hostMacLo := mLo, hostMacIp := m.arpTgtIp }
      launchAsyncSyn wRef mHi mLo
  else if m.phase == 3 then -- syn
    let some seg := parseTcpSegmentMeta eth m.dstIp m.myIp m.dstPort m.sport | return ()
    if (seg.flags &&& 0x04) != 0 then
      finishAsyncJob wRef 0 0 0
      return ()
    if (seg.flags &&& 0x12) == 0x12 && seg.ack == m.mySeq then
      let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef | return ()
      let srvSeq0 := seg.seq + 1
      let ackFrm := buildIpv4TcpFrame m.dstMacHi m.dstMacLo myMacHi myMacLo m.myIp m.dstIp
        m.sport m.dstPort m.mySeq srvSeq0 0x10 32768 (ByteArray.emptyWithCapacity 0)
      let _ ← Modem.netTxEth wRef ackFrm
      if m.tlsMode then
        Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
        let _ ← Tls13.tlsInit 0
        let pin ← asyncSpkiPinRef.get
        Tls13.writeRxBytes 0 pin
        let sp ← Tls13.tlsSetPinRx
        Tls13.zeroRx 64
        if sp == 0 then
          let _ ← Tls13.tlsWipe
          tlsErrRef.set 91
          finishAsyncJob wRef 0 0 0
          return ()
        let host ← asyncPubHostRef.get
        Tls13.zeroRx 192
        Tls13.writeRxBytes 0 host
        let w1 ← wRef.get
        fillTlsEntropy m.sport.toUInt32 (m.mySeq - 1) w1.devKey
        let chLen := (← Tls13.tlsBuildClientHelloRx host.size.toUInt32).toNat
        Tls13.zeroRx 192
        if chLen == 0 then
          let _ ← Tls13.tlsWipe
          tlsErrRef.set 92
          finishAsyncJob wRef 0 0 0
          return ()
        let chBytes ← Tls13.readTxBytes chLen
        Tls13.zeroTx chLen
        let mySeq1 ← sendTcpDataChunked wRef m.dstMacHi m.dstMacLo myMacHi myMacLo m.myIp m.dstIp
          m.sport m.dstPort m.mySeq srvSeq0 chBytes
        Hal.memzero hwRxBufPa 4096
        asyncTlsAccRef.set { mySeq := mySeq1, srvSeq := srvSeq0 }
        asyncMetaRef.set { m with phase := 5, deadlineMs := now + 12000, lastRxMs := now }
      else
        let req ← asyncReqRef.get
        let mySeq1 ← sendTcpDataChunked wRef m.dstMacHi m.dstMacLo myMacHi myMacLo m.myIp m.dstIp
          m.sport m.dstPort m.mySeq srvSeq0 req
        Hal.memzero hwRxBufPa 4096
        asyncHttpAccRef.set { srvSeq := srvSeq0 }
        asyncMetaRef.set { m with phase := 4, mySeq := mySeq1, deadlineMs := now + 6000, lastRxMs := now }
  else if m.phase == 4 then -- http
    let some seg := parseTcpSegmentMeta eth m.dstIp m.myIp m.dstPort m.sport | return ()
    let acc0 ← asyncHttpAccRef.get
    let (rxOk, acc') ← handleHttpRxSegment wRef m.dstMacHi m.dstMacLo m.dstIp m.sport m.dstPort m.mySeq hwRxBufPa hwRxBufCap acc0 seg eth
    asyncHttpAccRef.set acc'
    if acc'.done then
      match ← resolveBodyLenMem hwRxBufPa acc'.hdrEnd acc'.rxLen acc'.isChunked with
      | some bLen => finishAsyncJob wRef acc'.status acc'.hdrEnd bLen
      | none => finishAsyncJob wRef 0 0 0
    else if rxOk then
      asyncMetaRef.set { m with lastRxMs := now }
  else if m.phase == 5 then -- tls
    let some seg := parseTcpSegmentMeta eth m.dstIp m.myIp m.dstPort m.sport | return ()
    Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
    let acc0 ← asyncTlsAccRef.get
    let req ← asyncReqRef.get
    let (rxOk, acc') ← handleTlsRxSegment wRef m.dstMacHi m.dstMacLo m.dstIp m.sport m.dstPort req hwRxBufPa hwRxBufCap acc0 seg eth
    asyncTlsAccRef.set acc'
    if acc'.done then
      tlsErrRef.set acc'.tlsErr
      let _ ← Tls13.tlsWipe
      Tls13.zeroRx 1536
      Tls13.zeroTx 1536
      if acc'.tlsErr != 0 then
        finishAsyncJob wRef 0 0 0
      else
        match ← resolveBodyLenMem hwRxBufPa acc'.hdrEnd acc'.rxLen acc'.isChunked with
        | some bLen => finishAsyncJob wRef acc'.status acc'.hdrEnd bLen
        | none =>
          tlsErrRef.set 95
          finishAsyncJob wRef 0 0 0
    else if rxOk then
      asyncMetaRef.set { m with lastRxMs := now }

private def stepAsyncJobTimers (wRef : IO.Ref WifiKexec.WdevState) (now : UInt64) : BaseIO Unit := do
  let m ← asyncMetaRef.get
  if m.phase == 0 then return ()
  if m.phase == 1 then -- dns
    if now >= m.deadlineMs then
      tlsErrRef.set 90
      finishAsyncJob wRef 0 0 0
    else if now >= m.nextTxMs then
      if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
        let w0 ← wRef.get
        let (dMacHi, dMacLo) :=
          if !(w0.active && w0.dhcpIp != 0) then (0x0200, 0x00000001)
          else if w0.gwMacHi != 0 || w0.gwMacLo != 0 then (w0.gwMacHi, w0.gwMacLo)
          else (0xFFFF, 0xFFFFFFFF)
        let host ← asyncPubHostRef.get
        if let some qPay := buildDnsQueryA m.dnsTxId host then
          let frm := buildIpv4UdpFrame dMacHi dMacLo myMacHi myMacLo myIp m.dnsIp m.sport 53 qPay
          let _ ← Modem.netTxEth wRef frm
      asyncMetaRef.set { m with nextTxMs := now + 750 }
  else if m.phase == 2 then -- arp
    if now >= m.deadlineMs then
      finishAsyncJob wRef 0 0 0
    else if now >= m.nextTxMs then
      if let some (myIp, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
        let arpFrm := buildArpRequestFrame myMacHi myMacLo myIp m.arpTgtIp
        let _ ← Modem.netTxEth wRef arpFrm
      asyncMetaRef.set { m with nextTxMs := now + 350 }
  else if m.phase == 3 then -- syn
    if now >= m.deadlineMs then
      finishAsyncJob wRef 0 0 0
    else if now >= m.nextTxMs then
      if let some (_, myMacHi, myMacLo, _, _) ← Modem.netCfg wRef then
        let synFrm := buildIpv4TcpFrame m.dstMacHi m.dstMacLo myMacHi myMacLo m.myIp m.dstIp
          m.sport m.dstPort (m.mySeq - 1) 0 0x02 32768 (ByteArray.emptyWithCapacity 0)
        let _ ← Modem.netTxEth wRef synFrm
      asyncMetaRef.set { m with nextTxMs := now + 750 }
  else if m.phase == 4 then -- http
    let acc ← asyncHttpAccRef.get
    if now >= m.deadlineMs || (acc.rxLen > 0 && now >= m.lastRxMs + 900) then
      let bodyComplete ←
        if acc.hdrEnd == 0 || acc.rxLen <= acc.hdrEnd then pure false
        else if acc.hasCl then pure (acc.rxLen >= acc.hdrEnd + acc.clVal)
        else if acc.isChunked then isChunkedBodyCompleteMem hwRxBufPa acc.hdrEnd acc.rxLen
        else pure true
      if !bodyComplete then
        tlsErrRef.set 95
        finishAsyncJob wRef 0 0 0
      else
        match ← resolveBodyLenMem hwRxBufPa acc.hdrEnd acc.rxLen acc.isChunked with
        | some bLen => finishAsyncJob wRef acc.status acc.hdrEnd bLen
        | none =>
          tlsErrRef.set 95
          finishAsyncJob wRef 0 0 0
  else if m.phase == 5 then -- tls
    let acc ← asyncTlsAccRef.get
    if now >= m.deadlineMs || (acc.rxLen > 0 && now >= m.lastRxMs + 1500) then
      Tls13.setBufBases Tls13.hwArenaBase Tls13.hwRxBase Tls13.hwTxBase
      let bodyComplete ←
        if acc.hdrEnd == 0 || acc.rxLen <= acc.hdrEnd then pure false
        else if acc.hasCl then pure (acc.rxLen >= acc.hdrEnd + acc.clVal)
        else if acc.isChunked then isChunkedBodyCompleteMem hwRxBufPa acc.hdrEnd acc.rxLen
        else pure true
      let _ ← Tls13.tlsWipe
      Tls13.zeroRx 1536
      Tls13.zeroTx 1536
      if acc.tlsErr != 0 || !bodyComplete then
        tlsErrRef.set (if acc.tlsErr != 0 then acc.tlsErr else 95)
        finishAsyncJob wRef 0 0 0
      else
        match ← resolveBodyLenMem hwRxBufPa acc.hdrEnd acc.rxLen acc.isChunked with
        | some bLen => finishAsyncJob wRef acc.status acc.hdrEnd bLen
        | none =>
          tlsErrRef.set 95
          finishAsyncJob wRef 0 0 0

def onRxEth (wRef : IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Unit := do
  -- Opportunistically cache ARP replies so wanPush never blocks
  if eth.size >= 42 && SiloPlatform.read16Be eth 12 == 0x0806 then
    let b0 ← beeperRef.get
    let w0 ← wRef.get
    if w0.active && w0.gwIp != 0 then
      if let some (mHi, mLo) := parseArpReplyFor eth w0.gwIp then
        beeperRef.set { b0 with hostMacHi := mHi, hostMacLo := mLo, hostMacIp := w0.gwIp }
  handleAsyncJobEth wRef eth
  handleWanPushEth wRef eth
  match parseSbpnPush eth with
  | none => return ()
  | some (seq, unread, title, preview) =>
    if seq != 0 && seq == (← lastPushSeqRef.get) then return ()
    lastPushSeqRef.set seq
    pushRxCntRef.set ((← pushRxCntRef.get) + 1)
    pushPendingSyncRef.set true
    let now ← Hal.timeMs
    notifCntRef.set ((← notifCntRef.get) + 1)
    notifTitleRef.set title
    notifPreviewRef.set preview
    notifUnreadRef.set (if unread > 0 then unread else 1)
    notifUntilMsRef.set (now + 8000)
    notifActiveRef.set true
    notifDirtyRef.set true

def tick (sharedBase : UInt64) (wRef : IO.Ref WifiKexec.WdevState) (canSync : Bool) : BaseIO (Bool × Bool × Bool) := do
  let now ← Hal.timeMs
  let mut dirty := false
  -- Detect Wi-Fi <-> LTE route switches via Modem.routeEpochRef and reset stale ARP/TLS immediately!
  let ep ← Modem.refreshRouteEpoch wRef
  if ep != (← lastRouteEpochRef.get) then
    lastRouteEpochRef.set ep
    let bR ← beeperRef.get
    beeperRef.set { bR with hostMacHi := 0, hostMacLo := 0, hostMacIp := 0 }
    closeWanPushSess wRef false
    cancelAsyncJob
    wanPushNextTryRef.set 0
    wanPushErrCntRef.set 0
    syncErrCntRef.set 0
    if bR.configured && bR.token.size > 0 then
      pushPendingSyncRef.set true
  stepAsyncJobTimers wRef now
  if ← asyncUiDirtyRef.swap false then
    dirty := true
  if let some (sTitle, sPrev, sUnread) ← ModemSms.takeNotif then
    let nc ← notifCntRef.get
    notifCntRef.set (nc + 1)
    notifTitleRef.set sTitle
    notifPreviewRef.set sPrev
    notifUnreadRef.set (if sUnread > 0 then sUnread else 1)
    notifUntilMsRef.set (now + 8000)
    notifActiveRef.set true
    notifDirtyRef.set true
  if ← ModemSms.takeDirty then
    let bS ← beeperRef.get
    beeperRef.set { bS with state := 2, statusMsg := "Native Cellular SMS Ready", gen := bS.gen + 1 }
    syncEl1BeeperShm sharedBase
    dirty := true
  let ph ← wanPushPhaseRef.get
  if ph != 0 && now >= (← wanPushStartMsRef.get) + 26000 then
    bumpWanPushBackoff
    closeWanPushSess wRef false
  if canSync && !(← isAsyncJobActive) then
    let b0 ← beeperRef.get
    if b0.configured && b0.token.size > 0 then
      let pend ← pushPendingSyncRef.get
      let sErr ← syncErrCntRef.get
      let pollIntervalMs : UInt64 :=
        if sErr == 0 then (if ph == 2 then 180000 else 120000)
        else if sErr == 1 then 180000
        else 300000
      let duePoll := now - (← lastSyncMsRef.get) >= pollIntervalMs
      if pend || duePoll then
        pushPendingSyncRef.set false
        startSyncChatsAsync sharedBase wRef
      else if b0.tlsMode && b0.pubHost.size > 0 && b0.spkiPin.size == 32 &&
              (← wanPushPhaseRef.get) == 0 && now >= (← wanPushNextTryRef.get) then
        startWanPushSess wRef
  let newNotif ← notifDirtyRef.get
  if newNotif then
    notifDirtyRef.set false
    dirty := true
  let mut clearNotif := false
  if (← notifActiveRef.get) && now >= (← notifUntilMsRef.get) then
    notifActiveRef.set false
    clearNotif := true
  return (dirty, newNotif, clearNotif)

def requestBgSync : BaseIO Unit := do
  pushPendingSyncRef.set true

def getNotifBanner : BaseIO (String × String × UInt8) := do
  return (← notifTitleRef.get, ← notifPreviewRef.get, ← notifUnreadRef.get)

def getWanPushErrCnt : BaseIO UInt8 := wanPushErrCntRef.get

def statusString : BaseIO String := do
  let b ← beeperRef.get
  let pushRx ← pushRxCntRef.get
  let notifC ← notifCntRef.get
  let pushPh ← wanPushPhaseRef.get
  let pushErr ← wanPushErrCntRef.get
  return "BEEPER STATUS: cfg=" ++ (if b.configured then "1" else "0") ++
    " tls=" ++ (if b.tlsMode then "1" else "0") ++
    " http=" ++ Nat.repr b.httpStatus.toNat ++
    " chats=" ++ Nat.repr b.chats.length ++
    " unread=" ++ Nat.repr b.totalUnread.toNat ++
    " pushRx=" ++ Nat.repr pushRx.toNat ++
    " notif=" ++ Nat.repr notifC.toNat ++
    " pushPh=" ++ Nat.repr pushPh.toNat ++
    " pushErr=" ++ Nat.repr pushErr.toNat ++ "\n"

-- ============================================================================
-- QEMU Self-Test
-- ============================================================================

def selfTestBeeper (scratchBase : UInt64) : BaseIO Bool := do
  let enc := urlEncodeByteArray "!eT:abc_1-2.3~".toUTF8
  let encOk := asciiEqBytes enc "%21eT%3Aabc_1-2.3~"
  let esc := jsonEscapeByteArray "hi \"a\"\\b\nc".toUTF8
  let escOk := asciiEqBytes esc "hi \\\"a\\\"\\\\b c"

  let dnsQOk :=
    match buildDnsQueryA 0x5301 "test.host.io".toUTF8 with
    | some q => q.size == 30 && q.get! 12 == 4 && q.get! 17 == 4 && q.get! 22 == 2
    | none => false
  let dnsAnsOk :=
    match buildDnsQueryA 0x5301 "test.host.io".toUTF8 with
    | some q => Id.run do
      if q.size != 30 then return false
      let mut full := ((q.set! 2 0x81).set! 3 0x80).set! 7 1
      let tail : List UInt8 := [0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04, 104, 21, 29, 192]
      for b in tail do full := full.push b
      return parseDnsAnswerA full 0x5301 == some 0x68151DC0
    | none => false

  let chatsJson := ("{\"items\":[{\"id\":\"!r1:beeper.com\",\"title\":\"Alice Smith\",\"network\":\"iMessage\",\"unreadCount\":2,\"participants\":{\"items\":[{\"id\":\"!fake:id\",\"fullName\":\"ShouldNotClobber\"}]},\"preview\":{\"text\":\"Hey there\"}}]}").toUTF8
  let bufPa := scratchBase + 0x20000
  Hal.writeBytes bufPa chatsJson 0 chatsJson.size.toUInt32
  let chats ← parseChatsFromMem bufPa chatsJson.size
  let chatsOk :=
    match getListAt chats 0 with
    | some c =>
      asciiEqBytes c.chatId "!r1:beeper.com" &&
      asciiEqBytes c.title "Alice Smith" &&
      asciiEqBytes c.network "iMessage" &&
      asciiEqBytes c.preview "Hey there" &&
      c.unread == 2
    | none => false

  let msgsJson := ("{\"items\":[{\"senderName\":\"Alice\",\"text\":\"Newest msg\",\"isSender\":false},{\"senderName\":\"Me\",\"text\":\"Older msg\",\"isSender\":true}]}").toUTF8
  Hal.writeBytes bufPa msgsJson 0 msgsJson.size.toUInt32
  let msgs ← parseMessagesFromMem bufPa msgsJson.size
  let msgsOk :=
    match getListAt msgs 0, getListAt msgs 1 with
    | some m0, some m1 =>
      asciiEqBytes m0.text "Older msg" && m0.isSender &&
      asciiEqBytes m1.text "Newest msg" && !m1.isSender
    | _, _ => false

  let sbpnPay : ByteArray :=
    let p0 := ("SBPN".toUTF8).push 1 |>.push 3 |>.push 5 |>.push 4
    let p1 := p0.push 7 |>.push 0 |>.push 0 |>.push 0
    pushAscii (pushAscii p1 "Alice") "Ping"
  let sbpnEth := buildIpv4UdpFrame 0 0 0 0 0xC0A80201 0xC0A8025E 40000 5113 sbpnPay
  let pushOk := parseSbpnPush sbpnEth == some (7, 3, "Alice", "Ping")

  let utfJson := ("{\"title\":\"Caf\\u00e9\",\"text\":\"Hi \\ud83d\\ude00 \\u00e9\"}").toUTF8
  Hal.writeBytes bufPa utfJson 0 utfJson.size.toUInt32
  let (decT, pT) ← readJsonString bufPa 9 utfJson.size 32
  let expCaf := "Café".toUTF8
  let utfEsc := jsonEscapeByteArray "Café 😀".toUTF8
  let utfOk := WifiWpa.bytesEq decT expCaf && pT > 9 && WifiWpa.bytesEq utfEsc "Café 😀".toUTF8

  let wanEvJson := ("{\"changed\":true,\"seq\":42,\"unread\":3,\"title\":\"Bob\",\"preview\":\"New SMS\"}").toUTF8
  Hal.writeBytes bufPa wanEvJson 0 wanEvJson.size.toUInt32
  let wanEv ← parseWanPushEventMem bufPa wanEvJson.size
  let wanPushOk := wanEv == some (true, 42, 3, "Bob", "New SMS")

  let startReq := buildBeeperStartChatReq "hub.example.org" "twilio_sms".toUTF8 "+15551234567".toUTF8 "Hi".toUTF8 "tok".toUTF8
  let startOk := startReq.size > 40
  let synProbe := buildIpv4TcpFrame 0 0 0 0 0x0A000002 0x01010101 40000 443 1 0 0x02 64240 (ByteArray.emptyWithCapacity 0) 1460
  let synMssOk := synProbe.size == 66 && synProbe.get! 46 == 0x80 &&
    synProbe.get! 54 == 0x02 && synProbe.get! 55 == 0x04 && synProbe.get! 56 == 0x05 && synProbe.get! 57 == 0xB4 &&
    synProbe.get! 58 == 0x01 && synProbe.get! 59 == 0x03 && synProbe.get! 60 == 0x03 && synProbe.get! 61 == 0x02 &&
    synProbe.get! 64 == 0x04 && synProbe.get! 65 == 0x02
  let ackProbe := buildIpv4TcpFrame 0 0 0 0 0x0A000002 0x01010101 40000 80 100 200 0x10 32768 (ByteArray.emptyWithCapacity 0)
  let reqProbe := buildIpv4TcpFrame 0 0 0 0 0x0A000002 0x01010101 40000 80 100 200 0x18 32768 "HEAD / HTTP/1.1\r\n\r\n".toUTF8
  let ipIdOk := SiloPlatform.read16Be ackProbe 18 != SiloPlatform.read16Be reqProbe 18
  let ooo0 := insertOooSeg (insertOooSeg (insertOooSeg [] 106 "GG".toUTF8) 102 "CC".toUTF8) 104 "EE".toUTF8
  let oooReasmOk := match popReadyOooSeg 102 ooo0 with
    | some (b1, 0, 2, r1) =>
      match popReadyOooSeg 104 r1 with
      | some (b2, 0, 2, r2) =>
        match popReadyOooSeg 106 r2 with
        | some (b3, 0, 2, r3) =>
          WifiWpa.bytesEq b1 "CC".toUTF8 && WifiWpa.bytesEq b2 "EE".toUTF8 && WifiWpa.bytesEq b3 "GG".toUTF8 && r3.isEmpty
        | _ => false
      | _ => false
    | _ => false
  let ua0 := appendUnacked { mySeq := 204, srvSeq := 0 } 200 "ABCD".toUTF8 1000
  let ua1 := trimUnacked ua0 202
  let ua2 := trimUnacked ua1 204
  let unackOk := ua1.unackedSeq == 202 && WifiWpa.bytesEq ua1.unackedData "CD".toUTF8 && ua2.unackedData.size == 0

  let malJson := ("{\"items\":[{\"id\":\"c1\",\"title\":\"A\",\"network\":\"iMessage\",\"unreadCount\":1,\"preview\":{\"text\":\"ok\"}},}]}").toUTF8
  Hal.writeBytes bufPa malJson 0 malJson.size.toUInt32
  let malChats ← parseChatsFromMem bufPa malJson.size
  let malMsgs ← parseMessagesFromMem bufPa malJson.size
  let malOk :=
    (match getListAt malChats 0 with
     | some c => asciiEqBytes c.chatId "c1" && c.unread == 1
     | none => false) &&
    malMsgs.length <= 1

  let chkBody := ("1c\r\n{\"items\":[{\"id\":\"ch1\",\"title\r\n24\r\n\":\"Chunked\",\"network\":\"SMS\",\"unreadC\r\n22\r\nount\":2,\"preview\":{\"text\":\"hi\"}}]}\r\n0\r\n\r\n").toUTF8
  Hal.writeBytes bufPa chkBody 0 chkBody.size.toUInt32
  let chunkOk ←
    match ← dechunkInPlaceMem bufPa chkBody.size with
    | some dLen =>
      let cChats ← parseChatsFromMem bufPa dLen
      pure (match getListAt cChats 0 with
        | some c => asciiEqBytes c.chatId "ch1" && asciiEqBytes c.title "Chunked" && c.unread == 2
        | none => false)
    | none => pure false

  let drbgOk ← Drbg.selfTestDrbg scratchBase
  let ok := encOk && escOk && dnsQOk && dnsAnsOk && chatsOk && msgsOk && pushOk && utfOk && wanPushOk && startOk && synMssOk && ipIdOk && oooReasmOk && unackOk && malOk && chunkOk && drbgOk
  Console.puts scratchBase "QEMU Beeper     : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

def exportPersistCfg : BaseIO (Bool × Bool × UInt32 × UInt32 × UInt16 × ByteArray × ByteArray × ByteArray) := do
  let b ← beeperRef.get
  return (b.configured, b.tlsMode, b.hostIp, b.wanIp, b.hostPort, b.pubHost, b.spkiPin, b.token)

def importPersistCfg (sharedBase : UInt64)
    (configured tlsMode : Bool) (hostIp wanIp : UInt32) (hostPort : UInt16)
    (pubHost spkiPin token : @& ByteArray) : BaseIO Unit := do
  let b0 ← beeperRef.get
  beeperRef.set { b0 with
    configured := configured
    tlsMode := tlsMode
    hostIp := hostIp
    wanIp := wanIp
    hostPort := if hostPort == 0 then (if tlsMode then 443 else 23373) else hostPort
    hostMacHi := 0
    hostMacLo := 0
    hostMacIp := 0
    pubHost := pubHost
    spkiPin := spkiPin
    token := token
    state := if configured then 0 else b0.state
    gen := b0.gen + 1
    statusMsg := if configured then (if tlsMode then "Restored WAN TLS" else "Restored LAN") else b0.statusMsg
  }
  if configured && token.size > 0 then
    lastSyncMsRef.set 0
    pushPendingSyncRef.set true
    wanPushNextTryRef.set 0
  syncEl1BeeperShm sharedBase

end Beeper

end SiloEl2
