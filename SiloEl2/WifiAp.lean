import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.MtkWdt
import SiloEl2.MtkMsdc
import SiloEl2.MtkEth
import SiloEl2.Mt7996
import SiloEl2.Mt7996Mcu
import SiloEl2.Wpa3Sae
import SiloNet.WifiIe
import Secp.Sha256

/-! # SiloEl2.WifiAp — Pure Lean 4 802.11 AP, WPA2-PSK (CCMP) & 802.11↔802.3 Transparent LAN Bridge

Implements a complete Pure-Lean 802.11 Access Point over `Mt7996Mcu` (BE14 Wi-Fi 7 daughterboard)
with transparent L2 bridging onto the BPI-R4's `GDMA1` house LAN:
- **Pure-Lean WPA2-PSK Crypto**: SHA-1, HMAC-SHA1, PBKDF2-HMAC-SHA1 (4096 iters -> 32B PMK),
  PRF-384 (48B PTK = KCK|KEK|TK), and AES-128 Key Wrap (RFC 3394 for GTK in EAPOL M3).
- **802.11 MLME**: Beacon + Probe Response (SSID, channel, WPA2-PSK CCMP RSN IE), Probe Request,
  Open-System Auth, Assoc/Reassoc Request (AID 1..16 + WTBL registration), and Deauth/Disassoc.
- **WPA2-PSK 4-Way Handshake**: EAPOL M1 -> M2 (HMAC-SHA1-128 MIC verify) -> M3 (AES-KW GTK) ->
  M4 -> `Mt7996Mcu.mcuInstallKey` (PTK + GTK) -> STA authorized.
- **Transparent 802.11 ↔ 802.3 Bridge**: translates authorized 802.11 Data (ToDS=1, LLC/SNAP)
  to 802.3 Ethernet on `GDMA1`, and wraps `GDMA1` Ethernet frames for authorized STAs/broadcast
  into 802.11 Data (FromDS=1, LLC/SNAP) over `Mt7996Mcu.txWifi80211`. -/

namespace SiloEl2

namespace WifiAp

def apBssid : ByteArray := Mt7996Mcu.defaultApMac
def bcastMac : ByteArray := ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]

/-! ## 1. Bare-Metal-Safe Byte Helpers -/

@[inline] private def byteAt (b : @& ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

@[inline] private def rd16Be (b : @& ByteArray) (off : Nat) : UInt16 :=
  ((byteAt b off).toUInt16 <<< 8) ||| (byteAt b (off + 1)).toUInt16

@[inline] private def rd16Le (b : @& ByteArray) (off : Nat) : UInt16 :=
  (byteAt b off).toUInt16 ||| ((byteAt b (off + 1)).toUInt16 <<< 8)

@[inline] private def rd32Be (b : @& ByteArray) (off : Nat) : UInt32 :=
  ((byteAt b off).toUInt32 <<< 24) ||| ((byteAt b (off + 1)).toUInt32 <<< 16) |||
  ((byteAt b (off + 2)).toUInt32 <<< 8) ||| (byteAt b (off + 3)).toUInt32

@[inline] private def push16Be (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push (v &&& 0xFF).toUInt8

@[inline] private def push16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v &&& 0xFF).toUInt8).push (v >>> 8).toUInt8

@[inline] private def push32Be (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push ((v >>> 16) &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8).push (v &&& 0xFF).toUInt8

@[inline] private def push64Be (b : ByteArray) (v : UInt64) : ByteArray :=
  push32Be (push32Be b (v >>> 32).toUInt32) (v &&& 0xFFFFFFFF).toUInt32

private def sliceB (b : @& ByteArray) (start len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [:len] do
    out := out.push (byteAt b (start + i))
  return out

private def appendB (a b : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (a.size + b.size)
  for i in [:a.size] do out := out.push (byteAt a i)
  for i in [:b.size] do out := out.push (byteAt b i)
  return out

private def bytesEq (a b : @& ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [:a.size] do
    if byteAt a i != byteAt b i then return false
  return true

private def bytesLt (a b : @& ByteArray) : Bool := Id.run do
  let n := min a.size b.size
  for i in [:n] do
    let x := byteAt a i
    let y := byteAt b i
    if x < y then return true
    if x > y then return false
  return a.size < b.size

/-! ## 2. Pure-Lean SHA-1, HMAC-SHA1, PBKDF2-HMAC-SHA1 & PRF-384 -/

@[inline] private def rotl32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

private structure Sha1State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32

private def sha1Init : Sha1State :=
  { h0 := 0x67452301, h1 := 0xEFCDAB89, h2 := 0x98BADCFE, h3 := 0x10325476, h4 := 0xC3D2E1F0 }

/-- Zero-allocation FIPS 180-4 SHA-1 compression over 16 unboxed `UInt32` words.
    Scalarized by `compiler.scalarizeLoops` (`22 <= 32` scalar leaves -> 0 heap allocs). -/
private def sha1Compress16 (st : Sha1State)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) : Sha1State := Id.run do
  let mut a := st.h0
  let mut b := st.h1
  let mut c := st.h2
  let mut d := st.h3
  let mut e := st.h4
  let mut w0 := x0; let mut w1 := x1; let mut w2 := x2; let mut w3 := x3
  let mut w4 := x4; let mut w5 := x5; let mut w6 := x6; let mut w7 := x7
  let mut w8 := x8; let mut w9 := x9; let mut w10 := x10; let mut w11 := x11
  let mut w12 := x12; let mut w13 := x13; let mut w14 := x14; let mut w15 := x15
  let mut i : UInt32 := 0
  while i < 80 do
    let wi : UInt32 :=
      if i < 16 then
        if i == 0 then w0 else if i == 1 then w1 else if i == 2 then w2 else if i == 3 then w3
        else if i == 4 then w4 else if i == 5 then w5 else if i == 6 then w6 else if i == 7 then w7
        else if i == 8 then w8 else if i == 9 then w9 else if i == 10 then w10 else if i == 11 then w11
        else if i == 12 then w12 else if i == 13 then w13 else if i == 14 then w14 else w15
      else
        rotl32 (w13 ^^^ w8 ^^^ w2 ^^^ w0) 1
    if i >= 16 then
      w0 := w1; w1 := w2; w2 := w3; w3 := w4
      w4 := w5; w5 := w6; w6 := w7; w7 := w8
      w8 := w9; w9 := w10; w10 := w11; w11 := w12
      w12 := w13; w13 := w14; w14 := w15; w15 := wi
    let f :=
      if i < 20 then ((b &&& c) ||| ((~~~b) &&& d))
      else if i < 40 then (b ^^^ c ^^^ d)
      else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d))
      else (b ^^^ c ^^^ d)
    let k : UInt32 :=
      if i < 20 then 0x5A827999
      else if i < 40 then 0x6ED9EBA1
      else if i < 60 then 0x8F1BBCDC
      else 0xCA62C1D6
    let tmp := (rotl32 a 5) + f + e + k + wi
    e := d
    d := c
    c := rotl32 b 30
    b := a
    a := tmp
    i := i + 1
  return { h0 := st.h0 + a, h1 := st.h1 + b, h2 := st.h2 + c, h3 := st.h3 + d, h4 := st.h4 + e }

private def sha1CompressBuf (st : Sha1State) (buf : @& ByteArray) (off : Nat) : Sha1State :=
  sha1Compress16 st
    (rd32Be buf (off + 0))  (rd32Be buf (off + 4))  (rd32Be buf (off + 8))  (rd32Be buf (off + 12))
    (rd32Be buf (off + 16)) (rd32Be buf (off + 20)) (rd32Be buf (off + 24)) (rd32Be buf (off + 28))
    (rd32Be buf (off + 32)) (rd32Be buf (off + 36)) (rd32Be buf (off + 40)) (rd32Be buf (off + 44))
    (rd32Be buf (off + 48)) (rd32Be buf (off + 52)) (rd32Be buf (off + 56)) (rd32Be buf (off + 60))

private def sha1StateToBytes (st : Sha1State) : ByteArray :=
  push32Be (push32Be (push32Be (push32Be (push32Be (ByteArray.emptyWithCapacity 20)
    st.h0) st.h1) st.h2) st.h3) st.h4

private def sha1FinalFrom (initSt : Sha1State) (prefixBytes : Nat) (msg : @& ByteArray) : Sha1State := Id.run do
  let bitLen : UInt64 := (prefixBytes + msg.size).toUInt64 * 8
  let rem := (msg.size + 9) % 64
  let padZeros := if rem == 0 then 0 else 64 - rem
  let totalLen := msg.size + 1 + padZeros + 8
  let mut padded := ByteArray.emptyWithCapacity totalLen
  for i in [:msg.size] do padded := padded.push (byteAt msg i)
  padded := padded.push 0x80
  for _ in [:padZeros] do padded := padded.push 0
  padded := push64Be padded bitLen
  let mut st := initSt
  let nBlocks := totalLen / 64
  for blk in [:nBlocks] do
    st := sha1CompressBuf st padded (blk * 64)
  return st

/-- FIPS 180-4 SHA-1 (returns 20-byte digest). -/
def sha1 (msg : @& ByteArray) : ByteArray :=
  sha1StateToBytes (sha1FinalFrom sha1Init 0 msg)

private def hmacKeyMidstates (key : @& ByteArray) : Sha1State × Sha1State := Id.run do
  let k0 := if key.size > 64 then sha1 key else key
  let mut ipad := ByteArray.emptyWithCapacity 64
  let mut opad := ByteArray.emptyWithCapacity 64
  for i in [:64] do
    let kb := if i < k0.size then byteAt k0 i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5C)
  return (sha1CompressBuf sha1Init ipad 0, sha1CompressBuf sha1Init opad 0)

/-- RFC 2104 HMAC-SHA1 (returns 20-byte MAC). -/
def hmacSha1 (key msg : @& ByteArray) : ByteArray :=
  let (iMid, oMid) := hmacKeyMidstates key
  let inner := sha1FinalFrom iMid 64 msg
  -- Outer final block: 20B inner digest + 0x80 + 35 zero bytes + 64-bit bitlen (672)
  let outer := sha1Compress16 oMid
    inner.h0 inner.h1 inner.h2 inner.h3 inner.h4
    0x80000000 0 0 0 0 0 0 0 0 0 672
  sha1StateToBytes outer

/-- Tail-recursive zero-allocation PBKDF2-HMAC-SHA1 inner loop. -/
private def pbkdf2Loop (rem : Nat) (iMid oMid : Sha1State)
    (u0 u1 u2 u3 u4 a0 a1 a2 a3 a4 : UInt32) : Sha1State :=
  match rem with
  | 0 => { h0 := a0, h1 := a1, h2 := a2, h3 := a3, h4 := a4 }
  | n + 1 =>
    let inner := sha1Compress16 iMid u0 u1 u2 u3 u4 0x80000000 0 0 0 0 0 0 0 0 0 672
    let u := sha1Compress16 oMid inner.h0 inner.h1 inner.h2 inner.h3 inner.h4 0x80000000 0 0 0 0 0 0 0 0 0 672
    pbkdf2Loop n iMid oMid u.h0 u.h1 u.h2 u.h3 u.h4
      (a0 ^^^ u.h0) (a1 ^^^ u.h1) (a2 ^^^ u.h2) (a3 ^^^ u.h3) (a4 ^^^ u.h4)

/-- IEEE 802.11i PBKDF2-HMAC-SHA1 (default 4096 iterations -> 32-byte PMK).
    Precomputes HMAC ipad/opad SHA-1 midstates once and runs the 4096-iteration loop
    in tail-recursive unboxed registers with near-zero heap allocation! -/
def pbkdf2Sha1 (passphrase ssid : @& ByteArray) (iters : Nat := 4096) : ByteArray := Id.run do
  let (iMid, oMid) := hmacKeyMidstates passphrase
  let mut dk := ByteArray.emptyWithCapacity 40
  for blkIdx in [1:3] do
    let mut saltBlk := ByteArray.emptyWithCapacity (ssid.size + 4)
    for i in [:ssid.size] do saltBlk := saltBlk.push (byteAt ssid i)
    saltBlk := push32Be saltBlk blkIdx.toUInt32
    let in0 := sha1FinalFrom iMid 64 saltBlk
    let u0 := sha1Compress16 oMid in0.h0 in0.h1 in0.h2 in0.h3 in0.h4 0x80000000 0 0 0 0 0 0 0 0 0 672
    let acc := pbkdf2Loop (if iters > 0 then iters - 1 else 0) iMid oMid
      u0.h0 u0.h1 u0.h2 u0.h3 u0.h4 u0.h0 u0.h1 u0.h2 u0.h3 u0.h4
    dk := push32Be (push32Be (push32Be (push32Be (push32Be dk acc.h0) acc.h1) acc.h2) acc.h3) acc.h4
  return sliceB dk 0 32

/-- IEEE 802.11i PRF-384 -> 48-byte PTK (`KCK[16] || KEK[16] || TK[16]`). -/
def prf384 (pmk aa spa anonce snonce : @& ByteArray) : ByteArray := Id.run do
  let (macLo, macHi) := if bytesLt aa spa then (aa, spa) else (spa, aa)
  let (nonLo, nonHi) := if bytesLt anonce snonce then (anonce, snonce) else (snonce, anonce)
  let label := "Pairwise key expansion".toUTF8
  let mut base := ByteArray.emptyWithCapacity (label.size + 1 + 12 + 64 + 1)
  for i in [:label.size] do base := base.push (byteAt label i)
  base := base.push 0
  for i in [:6] do base := base.push (byteAt macLo i)
  for i in [:6] do base := base.push (byteAt macHi i)
  for i in [:32] do base := base.push (byteAt nonLo i)
  for i in [:32] do base := base.push (byteAt nonHi i)
  base := base.push 0

  let mut ptk := ByteArray.emptyWithCapacity 60
  for cnt in [:3] do
    let inp := base.set! (base.size - 1) cnt.toUInt8
    let h := hmacSha1 pmk inp
    for j in [:20] do ptk := ptk.push (byteAt h j)
  return sliceB ptk 0 48

/-! ## 3. Pure-Lean AES-128 & RFC 3394 AES-128 Key Wrap (for EAPOL M3 GTK) -/

private def aesSbox : ByteArray := ByteArray.mk #[
  0x63,0x7C,0x77,0x7B,0xF2,0x6B,0x6F,0xC5,0x30,0x01,0x67,0x2B,0xFE,0xD7,0xAB,0x76,
  0xCA,0x82,0xC9,0x7D,0xFA,0x59,0x47,0xF0,0xAD,0xD4,0xA2,0xAF,0x9C,0xA4,0x72,0xC0,
  0xB7,0xFD,0x93,0x26,0x36,0x3F,0xF7,0xCC,0x34,0xA5,0xE5,0xF1,0x71,0xD8,0x31,0x15,
  0x04,0xC7,0x23,0xC3,0x18,0x96,0x05,0x9A,0x07,0x12,0x80,0xE2,0xEB,0x27,0xB2,0x75,
  0x09,0x83,0x2C,0x1A,0x1B,0x6E,0x5A,0xA0,0x52,0x3B,0xD6,0xB3,0x29,0xE3,0x2F,0x84,
  0x53,0xD1,0x00,0xED,0x20,0xFC,0xB1,0x5B,0x6A,0xCB,0xBE,0x39,0x4A,0x4C,0x58,0xCF,
  0xD0,0xEF,0xAA,0xFB,0x43,0x4D,0x33,0x85,0x45,0xF9,0x02,0x7F,0x50,0x3C,0x9F,0xA8,
  0x51,0xA3,0x40,0x8F,0x92,0x9D,0x38,0xF5,0xBC,0xB6,0xDA,0x21,0x10,0xFF,0xF3,0xD2,
  0xCD,0x0C,0x13,0xEC,0x5F,0x97,0x44,0x17,0xC4,0xA7,0x7E,0x3D,0x64,0x5D,0x19,0x73,
  0x60,0x81,0x4F,0xDC,0x22,0x2A,0x90,0x88,0x46,0xEE,0xB8,0x14,0xDE,0x5E,0x0B,0xDB,
  0xE0,0x32,0x3A,0x0A,0x49,0x06,0x24,0x5C,0xC2,0xD3,0xAC,0x62,0x91,0x95,0xE4,0x79,
  0xE7,0xC8,0x37,0x6D,0x8D,0xD5,0x4E,0xA9,0x6C,0x56,0xF4,0xEA,0x65,0x7A,0xAE,0x08,
  0xBA,0x78,0x25,0x2E,0x1C,0xA6,0xB4,0xC6,0xE8,0xDD,0x74,0x1F,0x4B,0xBD,0x8B,0x8A,
  0x70,0x3E,0xB5,0x66,0x48,0x03,0xF6,0x0E,0x61,0x35,0x57,0xB9,0x86,0xC1,0x1D,0x9E,
  0xE1,0xF8,0x98,0x11,0x69,0xD9,0x8E,0x94,0x9B,0x1E,0x87,0xE9,0xCE,0x55,0x28,0xDF,
  0x8C,0xA1,0x89,0x0D,0xBF,0xE6,0x42,0x68,0x41,0x99,0x2D,0x0F,0xB0,0x54,0xBB,0x16
]

private def aesRcon : ByteArray := ByteArray.mk #[0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80,0x1B,0x36]

@[inline] private def sbox (x : UInt8) : UInt8 := byteAt aesSbox x.toNat

@[inline] private def xtime (x : UInt8) : UInt8 :=
  let s := x <<< 1
  if (x &&& 0x80) != 0 then s ^^^ 0x1B else s

private def aes128ExpandKey (key : @& ByteArray) : ByteArray := Id.run do
  let mut rk := ByteArray.emptyWithCapacity 176
  for i in [:16] do rk := rk.push (byteAt key i)
  for r in [:10] do
    let prev := rk.size
    let t0 := sbox (byteAt rk (prev - 3)) ^^^ (byteAt aesRcon r)
    let t1 := sbox (byteAt rk (prev - 2))
    let t2 := sbox (byteAt rk (prev - 1))
    let t3 := sbox (byteAt rk (prev - 4))
    rk := rk.push ((byteAt rk (prev - 16)) ^^^ t0)
    rk := rk.push ((byteAt rk (prev - 15)) ^^^ t1)
    rk := rk.push ((byteAt rk (prev - 14)) ^^^ t2)
    rk := rk.push ((byteAt rk (prev - 13)) ^^^ t3)
    for j in [4:16] do
      let idx := prev + j
      rk := rk.push ((byteAt rk (idx - 16)) ^^^ (byteAt rk (idx - 4)))
  return rk

/-- Standard FIPS 197 AES-128 single-block encryption (16-byte key, 16-byte block). -/
def aes128EncryptBlock (key block16 : @& ByteArray) : ByteArray := Id.run do
  let rk := aes128ExpandKey key
  let mut s := ByteArray.emptyWithCapacity 16
  for i in [:16] do s := s.push ((byteAt block16 i) ^^^ (byteAt rk i))
  for round in [1:11] do
    -- SubBytes
    let mut sb := ByteArray.emptyWithCapacity 16
    for i in [:16] do sb := sb.push (sbox (byteAt s i))
    -- ShiftRows (column-major)
    let mut sr := ByteArray.emptyWithCapacity 16
    sr := sr.push (byteAt sb 0);  sr := sr.push (byteAt sb 5)
    sr := sr.push (byteAt sb 10); sr := sr.push (byteAt sb 15)
    sr := sr.push (byteAt sb 4);  sr := sr.push (byteAt sb 9)
    sr := sr.push (byteAt sb 14); sr := sr.push (byteAt sb 3)
    sr := sr.push (byteAt sb 8);  sr := sr.push (byteAt sb 13)
    sr := sr.push (byteAt sb 2);  sr := sr.push (byteAt sb 7)
    sr := sr.push (byteAt sb 12); sr := sr.push (byteAt sb 1)
    sr := sr.push (byteAt sb 6);  sr := sr.push (byteAt sb 11)
    -- MixColumns (rounds 1..9)
    let mut mc := sr
    if round < 10 then
      let mut m := ByteArray.emptyWithCapacity 16
      for c in [:4] do
        let a0 := byteAt sr (c * 4)
        let a1 := byteAt sr (c * 4 + 1)
        let a2 := byteAt sr (c * 4 + 2)
        let a3 := byteAt sr (c * 4 + 3)
        let t := a0 ^^^ a1 ^^^ a2 ^^^ a3
        m := m.push (a0 ^^^ t ^^^ xtime (a0 ^^^ a1))
        m := m.push (a1 ^^^ t ^^^ xtime (a1 ^^^ a2))
        m := m.push (a2 ^^^ t ^^^ xtime (a2 ^^^ a3))
        m := m.push (a3 ^^^ t ^^^ xtime (a3 ^^^ a0))
      mc := m
    -- AddRoundKey
    let mut next := ByteArray.emptyWithCapacity 16
    let off := round * 16
    for i in [:16] do next := next.push ((byteAt mc i) ^^^ (byteAt rk (off + i)))
    s := next
  return s

/-- RFC 3394 AES-128 Key Wrap (`plaintext.size` must be a non-zero multiple of 8 bytes). -/
def aesKeyWrap (kek plaintext : @& ByteArray) : ByteArray := Id.run do
  let n := plaintext.size / 8
  if n == 0 then return ByteArray.empty
  let mut a := ByteArray.mk #[0xA6, 0xA6, 0xA6, 0xA6, 0xA6, 0xA6, 0xA6, 0xA6]
  let mut r := sliceB plaintext 0 (n * 8)
  for j in [:6] do
    for i in [:n] do
      let ri := sliceB r (i * 8) 8
      let inp := appendB a ri
      let b := aes128EncryptBlock kek inp
      let t : UInt64 := (n * j + i + 1).toUInt64
      let mut aNext := ByteArray.emptyWithCapacity 8
      for k in [:8] do
        let shift := ((7 - k) * 8).toUInt64
        let tb : UInt8 := ((t >>> shift) &&& 0xFF).toUInt8
        aNext := aNext.push ((byteAt b k) ^^^ tb)
      a := aNext
      for k in [:8] do
        r := r.set! (i * 8 + k) (byteAt b (8 + k))
  return appendB a r

/-- RFC 4493 AES-128-CMAC (16-byte MAC, used for WPA3-SAE AKM 8 EAPOL-Key MIC). -/
def aes128Cmac (key msg : @& ByteArray) : ByteArray := Id.run do
  let dbl (b : @& ByteArray) : ByteArray := Id.run do
    let mut out := ByteArray.emptyWithCapacity 16
    for i in [:16] do
      let cur := byteAt b i
      let nxt := if i + 1 < 16 then byteAt b (i + 1) else 0
      out := out.push (((cur <<< 1) ||| (nxt >>> 7)) &&& 0xFF)
    if (byteAt b 0 &&& 0x80) != 0 then
      out := out.set! 15 ((byteAt out 15) ^^^ 0x87)
    return out
  let mut z16 := ByteArray.emptyWithCapacity 16
  for _ in [:16] do z16 := z16.push 0
  let l := aes128EncryptBlock key z16
  let k1 := dbl l
  let k2 := dbl k1
  let isComplete := msg.size > 0 && msg.size % 16 == 0
  let nBlocks := if msg.size == 0 then 1 else (msg.size + 15) / 16
  let mut x := z16
  for bi in [:nBlocks] do
    let off := bi * 16
    let mut blk := ByteArray.emptyWithCapacity 16
    if bi + 1 < nBlocks then
      for j in [:16] do blk := blk.push (byteAt msg (off + j))
    else if isComplete then
      for j in [:16] do blk := blk.push ((byteAt msg (off + j)) ^^^ (byteAt k1 j))
    else
      let rem := msg.size - off
      for j in [:16] do
        let mb : UInt8 := if j < rem then byteAt msg (off + j) else if j == rem then 0x80 else 0x00
        blk := blk.push (mb ^^^ (byteAt k2 j))
    let mut inp := ByteArray.emptyWithCapacity 16
    for j in [:16] do inp := inp.push ((byteAt x j) ^^^ (byteAt blk j))
    x := aes128EncryptBlock key inp
  return x

/-! ## 4. 802.11 Beacon / MLME / EAPOL Frame Builders (delegated to `SiloNet.WifiIe`) -/

/-- Standard 22-byte WPA2-PSK (AES-CCMP) RSN Information Element (Tag 48). -/
abbrev buildRsnIe := SiloNet.WifiIe.buildRsnIe

/-- Standard 28-byte WPA3-SAE (AES-CCMP + PMF Required + BIP-CMAC-128) RSN IE (Tag 48). -/
abbrev buildRsnIeSae := SiloNet.WifiIe.buildRsnIeSae

/-- 3-byte RSNXE IE (Tag 244 = 0xF4, Len 1, H2E bit 5 = 0x20). -/
abbrev buildRsnxeIe := SiloNet.WifiIe.buildRsnxeIe

/-- IEEE 802.11ax/be non-MLD Co-Located 6 GHz Reduced Neighbor Report (RNR) IE. -/
@[inline] def buildColocatedRnr6gIe (bssid6g : @& ByteArray) (channel6g : UInt8) (bwMhz : UInt16 := 160) : ByteArray :=
  SiloNet.WifiIe.buildColocatedRnr6gIe bssid6g channel6g bwMhz

/-- IEEE 802.11ax/be Reduced Neighbor Report (RNR) IE advertising a co-located 6 GHz MLO partner AP. -/
@[inline] def buildRnr6gIe (bssid6g : @& ByteArray) (channel6g : UInt8) (bwMhz : UInt16 := 160) : ByteArray :=
  SiloNet.WifiIe.buildRnr6gIe bssid6g channel6g bwMhz

/-- IEEE 802.11be Basic Multi-Link Element (tag 0xFF, ext 0x6B). -/
@[inline] def buildBasicMleIe (mldMac : @& ByteArray) (linkId : UInt8) : ByteArray :=
  SiloNet.WifiIe.buildBasicMleIe mldMac linkId

/-- Standard 24-byte WMM Parameter Element (`00:50:F2:02:01:01`). -/
abbrev buildWmmParamIe := SiloNet.WifiIe.buildWmmParamIe

/-- Appends Country + HT/VHT (2.4/5 GHz) + HE (+ 6 GHz Op/Cap) + EHT (80/160/320 MHz) + WMM IEs. -/
@[inline] def appendWifi7Ies (f : ByteArray) (channel : UInt8) (includeOp : Bool) (bwMhz : UInt16 := 80)
    (includeCountry : Bool := true) (ehtEn : Bool := true) (is6g : Bool := false)
    (reg : SiloNet.WifiIe.RegDomain := .us) : ByteArray :=
  SiloNet.WifiIe.appendWifi7Ies f channel includeOp bwMhz includeCountry ehtEn is6g reg

/-- Builds an 802.11 Beacon (`isBeacon = true`) or Probe Response (`isBeacon = false`) frame. -/
def buildBeaconOrProbeResp (isBeacon : Bool) (dstMac : @& ByteArray) (ssid : String)
    (channel : UInt8) (seq : UInt16) (bwMhz : UInt16 := 80) (ehtEn : Bool := true)
    (useSae : Bool := false) (is6g : Bool := false)
    (bssid : @& ByteArray := apBssid) (extraIes : @& ByteArray := ByteArray.empty)
    (reg : SiloNet.WifiIe.RegDomain := .us) : ByteArray :=
  SiloNet.WifiIe.buildBeaconOrProbeResp isBeacon dstMac ssid channel seq bwMhz ehtEn useSae is6g bssid extraIes reg

abbrev BssProfile := SiloNet.WifiIe.BssProfile
abbrev TriBandProfile := SiloNet.WifiIe.TriBandProfile
abbrev defaultMldMac := SiloNet.WifiIe.defaultMldMac
abbrev defaultTriBandProfile := SiloNet.WifiIe.defaultTriBandProfile

@[inline] def buildTriBandBeacons (profile : TriBandProfile := defaultTriBandProfile)
    (seq : UInt16 := 0) : ByteArray × ByteArray × ByteArray :=
  SiloNet.WifiIe.buildTriBandBeacons profile seq

/-- Builds an 802.11 Authentication rejection frame. -/
def buildAuthRejectResp (dstMac : @& ByteArray) (seq : UInt16) (authAlg authSeq status : UInt16)
    (extraU16? : Option UInt16 := none) (bssid : @& ByteArray := apBssid) : ByteArray :=
  SiloNet.WifiIe.buildAuthRejectResp dstMac seq authAlg authSeq status extraU16? bssid

def buildAuthResp (dstMac : @& ByteArray) (seq : UInt16)
    (bssid : @& ByteArray := apBssid) : ByteArray :=
  SiloNet.WifiIe.buildAuthResp dstMac seq bssid

/-- Builds an 802.11 SAE Commit Authentication frame (authAlg=3, authSeq=1, group=19, scalar[32], elem[64]). -/
def buildSaeCommitResp (dstMac : @& ByteArray) (seq : UInt16) (isH2e : Bool)
    (scalar elemX elemY : Wpa3Sae.U256) (bssid : @& ByteArray := apBssid) : ByteArray :=
  SiloNet.WifiIe.buildSaeCommitResp dstMac seq isH2e scalar elemX elemY bssid

/-- Builds an 802.11 SAE Confirm Authentication frame (authAlg=3, authSeq=2, status=0, sc, confirm[32]). -/
def buildSaeConfirmResp (dstMac : @& ByteArray) (seq : UInt16) (sendConfirm : UInt16)
    (confirm : @& ByteArray) (bssid : @& ByteArray := apBssid) : ByteArray :=
  SiloNet.WifiIe.buildSaeConfirmResp dstMac seq sendConfirm confirm bssid

def buildAssocResp (dstMac : @& ByteArray) (aid : UInt16) (seq : UInt16)
    (channel : UInt8 := 6) (bwMhz : UInt16 := 80) (ehtEn : Bool := true)
    (useSae : Bool := false) (is6g : Bool := false) (status : UInt16 := 0)
    (bssid : @& ByteArray := apBssid) (reg : SiloNet.WifiIe.RegDomain := .us) : ByteArray :=
  SiloNet.WifiIe.buildAssocResp dstMac aid seq channel bwMhz ehtEn useSae is6g status bssid reg

/-- Builds an 802.11 Action ADDBA Request (action=0) or ADDBA Response (action=1) frame. -/
def buildAddbaAction (dstMac : @& ByteArray) (seq : UInt16) (isResp : Bool)
    (dialogTok : UInt8) (tid : UInt8) (winSize : UInt16) (ssn : UInt16 := 0)
    (isProtected : Bool := false) (bssid : @& ByteArray := apBssid) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 36
  f := (f.push 0xD0).push (if isProtected then 0x40 else 0x00) -- Management Action frame (subtype 13, optional PMF Protected)
  f := push16Le f 0
  for i in [:6] do f := f.push (byteAt dstMac i)
  for i in [:6] do f := f.push (byteAt bssid i)
  for i in [:6] do f := f.push (byteAt bssid i)
  f := push16Le f (seq <<< 4)
  -- Action body: Category=3 (Block Ack), Action=0 (ADDBA Req) or 1 (ADDBA Resp), DialogToken
  f := ((f.push 0x03).push (if isResp then 0x01 else 0x00)).push dialogTok
  let baParam : UInt16 := (0x0003 : UInt16) ||| (((tid &&& 0xF).toUInt16) <<< 2) ||| ((min 1024 winSize) <<< 6) -- A-MSDU=1, Policy=1(Immediate)
  if isResp then
    f := push16Le f 0       -- Status = Success
    f := push16Le f baParam -- BA Parameter Set
    f := push16Le f 0       -- BA Timeout = 0
  else
    f := push16Le f baParam      -- BA Parameter Set
    f := push16Le f 0            -- BA Timeout = 0
    f := push16Le f (ssn <<< 4)  -- BA Starting Sequence Control
  return f

/-- Zero-intermediate-slice builder for 802.11 Data / QoS Data (`FromDS=1`) reading payload directly
    from `src[srcOff .. srcOff + srcLen)` (used by `bridgeEthToWifi`). -/
def build80211DataFromDsSlice (dstMac srcMac : @& ByteArray) (ethType : UInt16)
    (src : @& ByteArray) (srcOff srcLen : Nat) (seq : UInt16) (isProtected : Bool := false)
    (isQos : Bool := false) (bssid : @& ByteArray := apBssid) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity ((if isQos then 34 else 32) + srcLen)
  f := (f.push (if isQos then 0x88 else 0x08)).push (if isProtected then 0x42 else 0x02)
  f := push16Le f 0
  for i in [:6] do f := f.push (byteAt dstMac i)
  for i in [:6] do f := f.push (byteAt bssid i)
  for i in [:6] do f := f.push (byteAt srcMac i)
  f := push16Le f (seq <<< 4)
  if isQos then
    f := push16Le f 0 -- QoS Control: TID 0, Normal Ack
  f := appendB f (ByteArray.mk #[0xAA, 0xAA, 0x03, 0x00, 0x00, 0x00])
  f := push16Be f ethType
  for i in [:srcLen] do f := f.push (byteAt src (srcOff + i))
  return f

/-- Wraps an EtherType + payload into an 802.11 Data (`fc0=0x08`) or QoS Data (`fc0=0x88`, TID 0) frame
    (`FromDS=1`, optional `Protected=0x40`, LLC/SNAP). -/
def build80211DataFromDs (dstMac srcMac : @& ByteArray) (ethType : UInt16)
    (payload : @& ByteArray) (seq : UInt16) (isProtected : Bool := false)
    (isQos : Bool := false) (bssid : @& ByteArray := apBssid) : ByteArray :=
  build80211DataFromDsSlice dstMac srcMac ethType payload 0 payload.size seq isProtected isQos bssid

/-- Builds an EAPOL-Key frame (M1 or M3) with optional MIC over `kck` (HMAC-SHA1 for WPA2, AES-128-CMAC for SAE). -/
def buildEapolKeyBody (keyInfo : UInt16) (replayCounter : UInt64) (nonce : @& ByteArray)
    (keyData : @& ByteArray) (kck? : Option ByteArray := none) (useCmac : Bool := false) : ByteArray := Id.run do
  let bodyLen : UInt16 := (95 + keyData.size).toUInt16
  let mut e := ByteArray.emptyWithCapacity (4 + bodyLen.toNat)
  e := (e.push 0x02).push 0x03 -- EAPOL v2, Type=Key (3)
  e := push16Be e bodyLen
  e := e.push 0x02 -- Descriptor Type: RSN (2)
  e := push16Be e keyInfo
  e := push16Be e 16 -- Key Length: 16 (AES-CCMP)
  e := push64Be e replayCounter
  for i in [:32] do e := e.push (byteAt nonce i)
  for _ in [:16] do e := e.push 0 -- Key IV
  for _ in [:8] do e := e.push 0  -- Key RSC
  for _ in [:8] do e := e.push 0  -- Key ID / Reserved
  for _ in [:16] do e := e.push 0 -- Key MIC placeholder (offset 81..97)
  e := push16Be e keyData.size.toUInt16
  for i in [:keyData.size] do e := e.push (byteAt keyData i)
  match kck? with
  | none => return e
  | some kck =>
    let mic := if useCmac then aes128Cmac kck e else sliceB (hmacSha1 kck e) 0 16
    let mut out := e
    for i in [:16] do out := out.set! (81 + i) (byteAt mic i)
    return out

private def padKeyData8 (kd : ByteArray) : ByteArray := Id.run do
  if kd.size % 8 == 0 then return kd
  let mut out := kd.push 0xDD
  while out.size % 8 != 0 do
    out := out.push 0x00
  return out

/-! ## 5. AP Runtime State, MLME & WPA2-PSK / WPA3-SAE 4-Way Handshake -/

structure BssRuntime where
  active   : Bool := false
  bandIdx  : UInt8 := 0
  bssIdx   : UInt8 := 0
  ssid     : String := ""
  bssid    : ByteArray := apBssid
  channel  : UInt8 := 6
  bwMhz    : UInt16 := 20
  ehtEn    : Bool := false
  useSae   : Bool := false
  is6g     : Bool := false
  pskBytes : ByteArray := ByteArray.empty
  pmk      : ByteArray := ByteArray.empty
  gtk      : ByteArray := ByteArray.empty
  igtk     : ByteArray := ByteArray.empty
  saePt    : Wpa3Sae.P256Pt := Wpa3Sae.p256Id
  extraIes : ByteArray := ByteArray.empty
  deriving Inhabited

/-- Parses a client's 802.11 Association/Reassociation Request IEs (`[ieStart .. frame.size)`) into
    `Mt7996Mcu.StaPhyCaps` so HW Rate Adaptation (`STA_REC_RA`) never transmits EHT/HE/NSS/BW unsupported by the client. -/
def parseAssocStaCaps (frame : @& ByteArray) (ieStart : Nat) (is6g : Bool := false) : Mt7996Mcu.StaPhyCaps := Id.run do
  if ieStart + 2 > frame.size then
    return {}
  let mut c : Mt7996Mcu.StaPhyCaps := {
    hasHt := false, hasVht := false, hasHe := is6g, hasEht := false,
    ht40 := false, sgi20 := is6g, sgi40 := false, ldpc := is6g,
    maxNss := 1, heMcs80 := 0, heBw80 := false, heBw160 := false, ehtBw320 := false,
    htCapVal := 0, htAmpduParam := 0, vhtCapVal := 0,
    heMacCap := ByteArray.empty, hePhyCap := ByteArray.empty,
    vhtSuBfee := false, vhtBfeeSts := 0,
    heSuBfee := false, heBfeeSts80 := 0, heBfeeSts160 := 0,
    ehtSuBfee := false, ehtPhyCap := ByteArray.empty }
  let mut pos := ieStart
  for _ in [:48] do
    if pos + 2 > frame.size then break
    let tag := byteAt frame pos
    let len := (byteAt frame (pos + 1)).toNat
    if pos + 2 + len > frame.size then break
    let body := pos + 2
    if tag == 0x2D && len >= 26 then
      let cap := rd16Le frame body
      let ampduP := byteAt frame (body + 2)
      let m0 := byteAt frame (body + 3)
      let m1 := byteAt frame (body + 4)
      let m2 := byteAt frame (body + 5)
      let nss : UInt8 := if m2 != 0 then 3 else if m1 != 0 then 2 else if m0 != 0 then 1 else 1
      c := { c with
        hasHt        := true
        ldpc         := c.ldpc || (cap &&& 0x0001) != 0
        ht40         := c.ht40 || (cap &&& 0x0002) != 0
        sgi20        := c.sgi20 || (cap &&& 0x0020) != 0
        sgi40        := c.sgi40 || (cap &&& 0x0040) != 0
        maxNss       := if nss > c.maxNss then nss else c.maxNss
        htCapVal     := cap
        htAmpduParam := ampduP }
    else if tag == 0xBF && len >= 12 then
      let vcap := rd16Le frame body
      let vcap32 : UInt32 :=
        (byteAt frame body).toUInt32 ||| ((byteAt frame (body + 1)).toUInt32 <<< 8) |||
        ((byteAt frame (body + 2)).toUInt32 <<< 16) ||| ((byteAt frame (body + 3)).toUInt32 <<< 24)
      let rxMcs := rd16Le frame (body + 4)
      let nss : UInt8 :=
        if ((rxMcs >>> 4) &&& 3) != 3 then 3
        else if ((rxMcs >>> 2) &&& 3) != 3 then 2
        else 1
      c := { c with
        hasVht     := true
        ldpc       := c.ldpc || (vcap &&& 0x0010) != 0
        maxNss     := if nss > c.maxNss then nss else c.maxNss
        vhtCapVal  := vcap32
        vhtSuBfee  := (vcap32 &&& 0x00001000) != 0
        vhtBfeeSts := ((vcap32 >>> 13) &&& 0x07).toUInt8 }
    else if tag == 0xFF && len >= 1 then
      let ext := byteAt frame body
      if ext == 0x23 && len >= 22 then
        let phy0 := byteAt frame (body + 7)
        let phy1 := byteAt frame (body + 8)
        let phy4 := byteAt frame (body + 11)
        let rxHeMcs := rd16Le frame (body + 18)
        let nss : UInt8 :=
          if ((rxHeMcs >>> 4) &&& 3) != 3 then 3
          else if ((rxHeMcs >>> 2) &&& 3) != 3 then 2
          else 1
        let bw160 := (phy0 &&& 0x08) != 0
        c := { c with
          hasHe        := true
          ht40         := c.ht40 || (phy0 &&& 0x02) != 0
          heBw80       := c.heBw80 || (phy0 &&& 0x04) != 0 || bw160
          heBw160      := c.heBw160 || bw160
          ldpc         := c.ldpc || (phy1 &&& 0x20) != 0
          heMcs80      := rxHeMcs
          maxNss       := if nss > c.maxNss then nss else c.maxNss
          heMacCap     := sliceB frame (body + 1) 6
          hePhyCap     := sliceB frame (body + 7) 11
          heSuBfee     := (phy4 &&& 0x01) != 0
          heBfeeSts80  := (phy4 >>> 2) &&& 0x07
          heBfeeSts160 := (phy4 >>> 5) &&& 0x07 }
      else if ext == 0x6C && len >= 13 then
        let ephy0 := byteAt frame (body + 3)
        let ehtRxNss := (byteAt frame (body + 12)) &&& 0x0F
        let nextNss :=
          if ehtRxNss >= 1 && ehtRxNss <= 3 && ehtRxNss > c.maxNss then ehtRxNss else c.maxNss
        c := { c with
          hasEht    := true
          ehtBw320  := c.ehtBw320 || (ephy0 &&& 0x02) != 0
          maxNss    := nextNss
          ehtSuBfee := (ephy0 &&& 0x40) != 0
          ehtPhyCap := sliceB frame (body + 3) 8 }
    pos := body + len
  return c

structure StaEntry where
  mac           : ByteArray
  aid           : UInt16
  wlanIdx       : UInt16
  bandIdx       : UInt8 := 0
  bssIdx        : UInt8 := 0
  caps          : Mt7996Mcu.StaPhyCaps := {}
  anonce        : ByteArray
  snonce        : ByteArray := ByteArray.empty
  ptk           : ByteArray := ByteArray.empty
  replayCounter : UInt64 := 1
  handshakeStep : UInt8 := 0
  authorized    : Bool := false
  baTxOk        : Bool := false
  addbaSent     : UInt8 := 0
  addbaSsn      : UInt16 := 0
  lastAddbaMs   : UInt64 := 0
  -- WPA3-SAE + PMF (802.11w) per-STA state
  saeState      : UInt8 := 0
  saeH2e        : Bool := true
  saeRand       : Wpa3Sae.U256 := Wpa3Sae.u256Zero
  saeScalar     : Wpa3Sae.U256 := Wpa3Sae.u256Zero
  saeElemX      : Wpa3Sae.U256 := Wpa3Sae.u256Zero
  saeElemY      : Wpa3Sae.U256 := Wpa3Sae.u256Zero
  saePeerScalar : Wpa3Sae.U256 := Wpa3Sae.u256Zero
  saePeerElemX  : Wpa3Sae.U256 := Wpa3Sae.u256Zero
  saePeerElemY  : Wpa3Sae.U256 := Wpa3Sae.u256Zero
  saeKck        : ByteArray := ByteArray.empty
  pmk           : ByteArray := ByteArray.empty
  pmkid         : ByteArray := ByteArray.empty
  pmf           : Bool := false
  deriving Inhabited

/-- Operational band-width / anti-sticky-client profile (`AP MODE <range|throughput|auto>`). -/
inductive ApMode where
  | auto
  | range
  | throughput
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ApMode

def toCode : ApMode → UInt8
  | .auto => 0
  | .range => 1
  | .throughput => 2

def ofCode : UInt8 → ApMode
  | 1 => .range
  | 2 => .throughput
  | _ => .auto

def label : ApMode → String
  | .auto => "auto"
  | .range => "range"
  | .throughput => "throughput"

private def asciiEqIgnoreCase (a b : String) : Bool := Id.run do
  let ab := a.toUTF8
  let bb := b.toUTF8
  if ab.size != bb.size then return false
  for i in [:ab.size] do
    let x := byteAt ab i
    let y := byteAt bb i
    let lx := if x >= 65 && x <= 90 then x + 32 else x
    let ly := if y >= 65 && y <= 90 then y + 32 else y
    if lx != ly then return false
  return true

def ofStr? (s : String) : Option ApMode :=
  if asciiEqIgnoreCase s "auto" then some .auto
  else if asciiEqIgnoreCase s "range" then some .range
  else if asciiEqIgnoreCase s "throughput" || asciiEqIgnoreCase s "perf" || asciiEqIgnoreCase s "max" then some .throughput
  else none

/-- Default `(ch2g, ch5g, bw5g, ch6g, bw6g)` for each `ApMode`:
    - `auto`:       `20 MHz / 80 MHz (ch 149) / 160 MHz (ch 37)`
    - `range`:      `20 MHz / 40 MHz (ch 149) / 80 MHz (ch 37)`
    - `throughput`: `20 MHz / 160 MHz (ch 36) / 320 MHz (ch 37)` -/
def bandDefaults (mode : ApMode) (nodeId : UInt32 := 1) : (UInt8 × UInt8 × UInt16 × UInt8 × UInt16) :=
  let ch2 : UInt8 := if nodeId == 2 then 11 else 1
  match mode with
  | .auto       => (ch2, 149, 80,  37, 160)
  | .range      => (ch2, 149, 40,  37, 80)
  | .throughput => (ch2, 36,  160, 37, 320)

/-- Encodes `ApMode` into bits `[9:8]` of `SILOFW01` `flags` (0 = `.auto` backwards-compatible). -/
def packFlags (baseFlags : UInt32) (mode : ApMode) : UInt32 :=
  (baseFlags &&& (0xFFFFFCFF : UInt32)) ||| (mode.toCode.toUInt32 <<< 8)

/-- Decodes `ApMode` from bits `[9:8]` of `SILOFW01` `flags`. -/
def unpackFlags (flags : UInt32) : ApMode :=
  ofCode ((flags >>> 8) &&& (0x3 : UInt32)).toUInt8

end ApMode

/-- Per-STA traffic-weighted RTS threshold selector for `auto` mode.
    An idle low-RSSI sticky client (`activeBytes == 0`) NEVER downgrades AP-wide
    RTS/coalescing; RTS protection only lowers when weak active clients account for
    at least 50% of active bytes. -/
def activeTrafficWeightedRtsThresh (samples : List (Bool × UInt64)) : UInt32 :=
  let (weakBytes, totalBytes) := samples.foldl (fun (wb, tb) (isWeak, bytes) =>
    if bytes == 0 then (wb, tb)
    else (wb + (if isWeak then bytes else 0), tb + bytes)) (0, 0)
  if totalBytes > 0 && weakBytes * 2 >= totalBytes then 512 else 2347

structure ApState where
  active      : Bool := false
  triBand     : Bool := false
  bsses       : Array BssRuntime := #[{}, {}, {}]
  ssid        : String := ""
  channel     : UInt8 := 6
  bwMhz       : UInt16 := 20
  ehtEn       : Bool := true
  sendAddba   : Bool := true
  useSae      : Bool := false
  is6g        : Bool := false
  regDomain   : SiloNet.WifiIe.RegDomain := .us
  apMode      : ApMode := .auto
  atfEnabled  : Bool := true
  pskBytes    : ByteArray := ByteArray.empty
  pmk         : ByteArray := ByteArray.empty
  gtk         : ByteArray := ByteArray.empty
  igtk        : ByteArray := ByteArray.empty
  saePt       : Wpa3Sae.P256Pt := Wpa3Sae.p256Id
  seqNum      : UInt16 := 0
  nextAid     : UInt16 := 1
  stas        : Array StaEntry := #[]
  rxFrames    : UInt64 := 0
  txFrames    : UInt64 := 0
  bridgedRx   : UInt64 := 0
  bridgedTx   : UInt64 := 0
  brRxIp4     : UInt64 := 0
  brTxUcast   : UInt64 := 0
  lastBrRxEt  : UInt16 := 0
  lastBrTxEt  : UInt16 := 0
  probes      : UInt64 := 0
  auths       : UInt64 := 0
  assocs      : UInt64 := 0
  eapol2      : UInt64 := 0
  eapol3      : UInt64 := 0
  eapol4      : UInt64 := 0
  eapolFail   : UInt64 := 0
  lastM2Ki    : UInt16 := 0
  baTx          : UInt64 := 0
  baRx          : UInt64 := 0
  actRx         : UInt64 := 0
  delbaRx       : UInt64 := 0
  addbaSentCnt  : UInt64 := 0
  saeCommitCnt  : UInt64 := 0
  saeConfirmCnt : UInt64 := 0
  saeFailCnt    : UInt64 := 0
  lastAddbaWin  : UInt16 := 0
  rxMgmtMask    : UInt16 := 0
  rxMgmtAnyMask : UInt16 := 0
  lastActRaw    : String := ""
  assocIesHex   : String := ""
  otherLog      : String := ""
  otherLogCnt   : Nat := 0
  lastActCat    : UInt8  := 0
  lastActCode   : UInt8  := 0
  lastActStatus : UInt16 := 0
  toMe          : UInt64 := 0
  lastTomeFc  : UInt8  := 0
  lastTomeLen : UInt32 := 0
  rxDataHdr   : ByteArray := ByteArray.empty
  lastRxFc    : UInt8  := 0
  lastSa      : ByteArray := ByteArray.empty
  deriving Inhabited

initialize apStateRef : IO.Ref ApState ← IO.mkRef {}

def getStatus : BaseIO ApState := apStateRef.get

def isActive : BaseIO Bool := do
  return (← apStateRef.get).active

/-- Returns the `wlanIdx` of the first authorized STA (or `1` if none). -/
def firstAuthStaWlanIdx : BaseIO UInt16 := do
  let st ← apStateRef.get
  for i in [:st.stas.size] do
    if st.stas[i]!.authorized then return st.stas[i]!.wlanIdx
  return 1

private def nextSeq : BaseIO UInt16 := do
  let st ← apStateRef.get
  let s := st.seqNum
  apStateRef.set { st with seqNum := (s + 1) &&& 0xFFF }
  return s

/-- Sends a fresh `ADDBA_REQ` Action frame to the first authorized STA on demand (`AP ADDBA`). -/
def sendAddbaToActiveSta (isQemuVirt : Bool) (tid : UInt8 := 0) (win : UInt16 := 64) : BaseIO Bool := do
  let st ← apStateRef.get
  for i in [:st.stas.size] do
    let s := st.stas[i]!
    if s.authorized then
      let seqBa ← nextSeq
      let req := buildAddbaAction s.mac seqBa false (s.addbaSent + 1) tid win seqBa s.pmf
      let ok ← Mt7996Mcu.txWifi80211 isQemuVirt req s.wlanIdx true s.pmf
      if ok then
        let st2 ← apStateRef.get
        apStateRef.set { st2 with txFrames := st2.txFrames + 1, addbaSentCnt := st2.addbaSentCnt + 1 }
      return ok
  return false

private def genNonce32 (salt : @& ByteArray) : BaseIO ByteArray := do
  let cnt ← Hal.cntpct
  let mut seed := ByteArray.emptyWithCapacity (8 + salt.size)
  seed := push64Be seed cnt
  for i in [:salt.size] do seed := seed.push (byteAt salt i)
  return Secp.Sha256.hash seed

private def findStaIdx (stas : @& Array StaEntry) (mac : @& ByteArray) : Option Nat := Id.run do
  for i in [:stas.size] do
    if bytesEq stas[i]!.mac mac then return some i
  return none

private def authorizedStaCount (stas : @& Array StaEntry) : Nat := Id.run do
  let mut n : Nat := 0
  for i in [:stas.size] do
    if stas[i]!.authorized then n := n + 1
  return n

private def getBssForBand (st : @& ApState) (bandIdx : UInt8) : BssRuntime :=
  let i := bandIdx.toNat
  if i < st.bsses.size && st.bsses[i]!.active then st.bsses[i]!
  else
    { active   := st.active
      bandIdx  := if st.is6g then 2 else if st.channel >= 36 then 1 else 0
      bssIdx   := 0
      ssid     := st.ssid
      bssid    := apBssid
      channel  := st.channel
      bwMhz    := st.bwMhz
      ehtEn    := st.ehtEn
      useSae   := st.useSae
      is6g     := st.is6g
      pskBytes := st.pskBytes
      pmk      := st.pmk
      gtk      := st.gtk
      igtk     := st.igtk
      saePt    := st.saePt }

private def findBssByBssid (st : @& ApState) (mac : @& ByteArray) : Option BssRuntime := Id.run do
  for i in [:st.bsses.size] do
    let b := st.bsses[i]!
    if b.active && bytesEq b.bssid mac then return some b
  if st.active && !st.triBand && bytesEq mac apBssid then
    return some (getBssForBand st (if st.is6g then 2 else if st.channel >= 36 then 1 else 0))
  return none

/-- Derives a unique per-node, per-band Wi-Fi BSSID:
    - `nodeId == 0` (legacy/QEMU unit-test default): `02:51:10:b4:00:(00..02)`
    - `nodeId >= 1` (`1..32`): `02:51:10:b4:<nodeId-1>:(10..12)` (disjoint from Ethernet MACs `:01`/`:02` and peer APs). -/
def apBssidForNodeBand (nodeId : UInt32) (bandIdx : UInt8) : ByteArray :=
  if nodeId == 0 then
    ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, bandIdx &&& 0x03]
  else
    let nIdx : UInt8 := ((if nodeId <= 32 then nodeId else 1) - 1).toUInt8
    ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, nIdx, (0x10 : UInt8) + (bandIdx &&& 0x03)]

/-- Default non-overlapping non-DFS `(ch2g, ch5g, bw5g, ch6g)` plan per AP `nodeId`:
    - `nodeId == 0` (legacy unit-test default): `(6, 36, 160, 37)`
    - Odd nodes (`bpi-r4-1`, Node 1): `(1, 36, 160, 37)` (`Ch 1@20 / Ch 36@160 / Ch 37@320`)
    - Even nodes (`bpi-r4-2`, Node 2): `(11, 149, 80, 69)` (`Ch 11@20 / Ch 149@80 / Ch 69@320`). -/
def defaultTriBandChannelsForNode (nodeId : UInt32) : (UInt8 × UInt8 × UInt16 × UInt8) :=
  if nodeId == 0 then (6, 36, 160, 37)
  else if (nodeId &&& 1) == 1 then (1, 36, 160, 37)
  else (11, 149, 80, 69)

private def isAnyApBssid (mac : @& ByteArray) : Bool :=
  mac.size >= 6 &&
  byteAt mac 0 == 0x02 && byteAt mac 1 == 0x51 && byteAt mac 2 == 0x10 &&
  byteAt mac 3 == 0xB4 && byteAt mac 4 <= 0x1F &&
  (let b5 := byteAt mac 5; b5 <= 0x02 || (b5 >= 0x10 && b5 <= 0x12))

private def isAnyApBssidPa (pa : UInt64) : BaseIO Bool := do
  let w0 ← Hal.rd32 pa
  if w0 != 0xB4105102 then return false
  if (← Hal.rd8 (pa + 4)) > 0x1F then return false
  let b5 ← Hal.rd8 (pa + 5)
  return b5 <= 0x02 || (b5 >= 0x10 && b5 <= 0x12)

private def pushStaCompact (stas : @& Array StaEntry) (e : StaEntry) : Array StaEntry := Id.run do
  if stas.size >= 16 then
    return stas.set! 0 e
  let mut out := Array.emptyWithCapacity (stas.size + 1)
  for i in [:stas.size] do
    out := out.push stas[i]!
  return out.push e

private def upsertSta (isQemuVirt : Bool) (mac : @& ByteArray) (bss : @& BssRuntime)
    (caps : Mt7996Mcu.StaPhyCaps := {}) : BaseIO StaEntry := do
  let st ← apStateRef.get
  let anonce ← genNonce32 mac
  match findStaIdx st.stas mac with
  | some idx =>
    let cur := st.stas[idx]!
    if cur.authorized || cur.bssIdx != bss.bssIdx || cur.bandIdx != bss.bandIdx then
      let _ ← Mt7996Mcu.mcuStaRecUpdate isQemuVirt cur.wlanIdx cur.aid mac cur.bssIdx false (some cur.bandIdx)
    let updated : StaEntry := { cur with
      bandIdx := bss.bandIdx, bssIdx := bss.bssIdx, caps := caps
      anonce := anonce, snonce := ByteArray.empty, ptk := ByteArray.empty
      replayCounter := 1, handshakeStep := 1, authorized := false
      baTxOk := false, addbaSent := 0, lastAddbaMs := 0 }
    apStateRef.set { st with stas := st.stas.set! idx updated }
    let _ ← Mt7996Mcu.mcuStaRecUpdate isQemuVirt updated.wlanIdx updated.aid mac bss.bssIdx true (some bss.bandIdx) caps
    return updated
  | none =>
    let aid := if st.nextAid > 16 then 1 else st.nextAid
    let wlanIdx := aid
    let entry : StaEntry := {
      mac := mac, aid := aid, wlanIdx := wlanIdx, bandIdx := bss.bandIdx, bssIdx := bss.bssIdx,
      caps := caps, anonce := anonce, replayCounter := 1, handshakeStep := 1, authorized := false }
    let nextStas := pushStaCompact st.stas entry
    apStateRef.set { st with stas := nextStas, nextAid := aid + 1 }
    let _ ← Mt7996Mcu.mcuStaRecUpdate isQemuVirt wlanIdx aid mac bss.bssIdx true (some bss.bandIdx) caps
    return entry

private def removeSta (isQemuVirt : Bool) (mac : @& ByteArray) : BaseIO Unit := do
  let st ← apStateRef.get
  let mut kept : Array StaEntry := #[]
  for i in [:st.stas.size] do
    let e := st.stas[i]!
    if bytesEq e.mac mac then
      let _ ← Mt7996Mcu.mcuStaRecUpdate isQemuVirt e.wlanIdx e.aid e.mac e.bssIdx false (some e.bandIdx)
    else
      kept := kept.push e
  apStateRef.set { st with stas := kept }

/-- Handles incoming EAPOL-Key M2 and M4 frames from `staMac`. -/
private def handleEapolFrame (isQemuVirt : Bool) (staMac : @& ByteArray) (eapol : @& ByteArray) : BaseIO Unit := do
  if eapol.size < 99 then return ()
  if byteAt eapol 1 != 0x03 || byteAt eapol 4 != 0x02 then return () -- Key + RSN
  let st ← apStateRef.get
  let some idx := findStaIdx st.stas staMac | return ()
  let sta := st.stas[idx]!
  let bss := getBssForBand st sta.bandIdx
  let keyInfo := rd16Be eapol 5
  let isMicSet := (keyInfo &&& 0x0100) != 0
  let isSecure := (keyInfo &&& 0x0200) != 0
  if !isMicSet then return ()

  let eapolLen := 4 + (rd16Be eapol 2).toNat
  let eapolTrim := if eapolLen >= 99 && eapolLen <= eapol.size then sliceB eapol 0 eapolLen else eapol
  let recvMic := sliceB eapolTrim 81 16
  let mut zeroed := eapolTrim
  for i in [:16] do zeroed := zeroed.set! (81 + i) 0

  if !isSecure && (sta.handshakeStep == 1 || sta.handshakeStep == 2) then
    -- EAPOL-Key M2 (initial or retransmitted): derive PTK, verify MIC, send M3 with AES-KW encrypted GTK (+ IGTK for SAE)
    apStateRef.set { st with lastM2Ki := keyInfo }
    let snonce := sliceB eapolTrim 17 32
    let pmkUse := if bss.useSae && sta.pmk.size == 32 then sta.pmk else bss.pmk
    let ptk := if bss.useSae then Wpa3Sae.derivePtkSha256 pmkUse bss.bssid staMac sta.anonce snonce
      else prf384 pmkUse bss.bssid staMac sta.anonce snonce
    let kck := sliceB ptk 0 16
    let kek := sliceB ptk 16 16
    let calcMic := if bss.useSae then aes128Cmac kck zeroed else sliceB (hmacSha1 kck zeroed) 0 16
    if !bytesEq calcMic recvMic then
      let stF ← apStateRef.get
      apStateRef.set { stF with eapolFail := stF.eapolFail + 1 }
      return ()

    let nextReplay := sta.replayCounter + 1
    -- GTK KDE (24 bytes): DD 16 00 0F AC 01 <keyId=1> 00 <16B GTK>
    let mut gtkKde := ByteArray.mk #[0xDD, 22, 0x00, 0x0F, 0xAC, 0x01, 0x01, 0x00]
    for i in [:16] do gtkKde := gtkKde.push (byteAt bss.gtk i)
    let keyDataPlain :=
      if bss.useSae then
        -- IGTK KDE (30 bytes): DD 1C 00 0F AC 09 <keyId=4, 0> <6B IPN=0> <16B IGTK>
        let igtkKde := appendB (ByteArray.mk #[0xDD, 28, 0x00, 0x0F, 0xAC, 0x09, 0x04, 0x00, 0, 0, 0, 0, 0, 0]) (sliceB bss.igtk 0 16)
        padKeyData8 (appendB (appendB (appendB buildRsnIeSae buildRsnxeIe) gtkKde) igtkKde)
      else
        -- Key Data = RSN IE (22B) + GTK KDE (24B) + 2B padding (0xDD, 0x00) = 48B (multiple of 8)
        appendB (appendB buildRsnIe gtkKde) (ByteArray.mk #[0xDD, 0x00])
    let encKeyData := aesKeyWrap kek keyDataPlain
    let m3KeyInfo : UInt16 := if bss.useSae then 0x13C8 else 0x13CA
    let m3Body := buildEapolKeyBody m3KeyInfo nextReplay sta.anonce encKeyData (some kck) bss.useSae
    let seq ← nextSeq
    let m3Frame := build80211DataFromDs staMac bss.bssid 0x888E m3Body seq false false bss.bssid
    let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx m3Frame sta.wlanIdx false

    let st2 ← apStateRef.get
    let sta2 : StaEntry := { sta with
      snonce := snonce, ptk := ptk, replayCounter := nextReplay, handshakeStep := 2 }
    apStateRef.set { st2 with stas := st2.stas.set! idx sta2, txFrames := st2.txFrames + 1, eapol2 := st2.eapol2 + 1, eapol3 := st2.eapol3 + 1 }
  else if isSecure && sta.handshakeStep == 2 && sta.ptk.size == 48 then
    -- EAPOL-Key M4: verify MIC, install PTK + GTK (+ IGTK for SAE) into MT7996 WTBL, authorize STA!
    let kck := sliceB sta.ptk 0 16
    let tk  := sliceB sta.ptk 32 16
    let calcMic := if bss.useSae then aes128Cmac kck zeroed else sliceB (hmacSha1 kck zeroed) 0 16
    if !bytesEq calcMic recvMic then
      let stF ← apStateRef.get
      apStateRef.set { stF with eapolFail := stF.eapolFail + 1 }
      return ()

    let _ ← Mt7996Mcu.mcuInstallKey isQemuVirt sta.wlanIdx 0 tk false true Mt7996Mcu.cipherCcmp128 bss.bssIdx
    let _ ← Mt7996Mcu.mcuInstallKey isQemuVirt 0 1 bss.gtk true true Mt7996Mcu.cipherCcmp128 bss.bssIdx
    if bss.useSae then
      let _ ← Mt7996Mcu.mcuInstallKey isQemuVirt 0 4 bss.igtk true true Mt7996Mcu.cipherBipCmac128 bss.bssIdx
    let _ ← Mt7996Mcu.mcuStaRateCtrl isQemuVirt sta.wlanIdx bss.bssIdx (some bss.bandIdx) sta.caps
    -- Initiate TX Block Ack (ADDBA Request, TID 0, win=256, unless --no-addba) AND program TX Originator
    -- `STA_REC_BA` (leaving RX Recipient BA to be programmed with exact `(tid, ssn, win)` when client sends `ADDBA_REQ`!).
    let seqBa ← nextSeq
    let nowMs ← Hal.timeMs
    if st.sendAddba then
      let addbaReq := buildAddbaAction staMac seqBa false 1 0 256 seqBa bss.useSae bss.bssid
      let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx addbaReq sta.wlanIdx true bss.useSae
    let _ ← Mt7996Mcu.mcuStaBa isQemuVirt sta.wlanIdx 0 seqBa 64 true true bss.bssIdx
    let st2 ← apStateRef.get
    let sta2 : StaEntry := { sta with
      handshakeStep := 4, authorized := true, baTxOk := false, pmf := bss.useSae,
      addbaSent := if st.sendAddba then 1 else 0, addbaSsn := seqBa, lastAddbaMs := nowMs }
    apStateRef.set { st2 with
      stas := st2.stas.set! idx sta2, eapol4 := st2.eapol4 + 1,
      txFrames := if st.sendAddba then st2.txFrames + 1 else st2.txFrames,
      addbaSentCnt := if st.sendAddba then st2.addbaSentCnt + 1 else st2.addbaSentCnt,
      baTx := st2.baTx + 1 }

/-! ## 6. Transparent 802.11 ↔ 802.3 House-LAN Bridge -/

private def isBroadcastOrMulticast (mac : @& ByteArray) : Bool :=
  mac.size >= 6 && ((byteAt mac 0) &&& 0x01) != 0

/-- Compares 6 bytes at physical DMA address `pa` against 6-byte `mac` without allocating (`rd32` + 2× `rd8`). -/
private def macEqPa (pa : UInt64) (mac : @& ByteArray) : BaseIO Bool := do
  if mac.size < 6 then return false
  let w0 ← Hal.rd32 pa
  let exp0 : UInt32 :=
    (mac.get! 0).toUInt32 ||| ((mac.get! 1).toUInt32 <<< 8) |||
    ((mac.get! 2).toUInt32 <<< 16) ||| ((mac.get! 3).toUInt32 <<< 24)
  if w0 != exp0 then return false
  if (← Hal.rd8 (pa + 4)) != mac.get! 4 then return false
  if (← Hal.rd8 (pa + 5)) != mac.get! 5 then return false
  return true

private def fmtHexSlice (b : @& ByteArray) (start maxLen : Nat) : String := Id.run do
  let avail := if b.size > start then min maxLen (b.size - start) else 0
  let mut chars : List Char := []
  for i in [:avail] do
    let v := byteAt b (start + i)
    let hi := (v >>> 4) &&& 0x0F
    let lo := v &&& 0x0F
    let cHi := if hi.toNat < 10 then Char.ofNat (48 + hi.toNat) else Char.ofNat (87 + hi.toNat)
    let cLo := if lo.toNat < 10 then Char.ofNat (48 + lo.toNat) else Char.ofNat (87 + lo.toNat)
    chars := chars ++ [cHi, cLo]
  return String.ofList chars

/-- Handles one materialized 802.11 frame (Mgmt, EAPOL, A-MSDU, or QEMU loopback Data). -/
private def handleWifiFrame (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (frame : @& ByteArray) (rxBand : UInt8 := 255) : BaseIO Unit := do
      if frame.size < 24 then return ()
      let st ← apStateRef.get
      let fc0 := byteAt frame 0
      let fc1 := byteAt frame 1
      let ftype := (fc0 >>> 2) &&& 0x03
      let subtype := (fc0 >>> 4) &&& 0x0F
      let addr1 := sliceB frame 4 6
      let addr2 := sliceB frame 10 6
      let addr3 := sliceB frame 16 6
      let bssOpt := findBssByBssid st addr1
      let isToMe := bssOpt.isSome
      let logOther := fc0 != 0x40 && fc0 != 0x80 && fc0 != 0x48 && fc0 != 0xC8 &&
        (ftype != 2 || (subtype != 0 && subtype != 8)) && st.otherLogCnt < 8
      let nextOtherLog :=
        if logOther then
          let ent := fmtHexSlice frame 0 2 ++ ":" ++ Nat.repr frame.size ++ ":" ++ fmtHexSlice frame 24 4
          if st.otherLog.isEmpty then ent else st.otherLog ++ "," ++ ent
        else st.otherLog
      apStateRef.set { st with
        rxFrames    := st.rxFrames + 1
        lastRxFc    := fc0
        lastSa      := addr2
        toMe        := if isToMe then st.toMe + 1 else st.toMe
        lastTomeFc  := if isToMe then fc0 else st.lastTomeFc
        lastTomeLen := if isToMe then frame.size.toUInt32 else st.lastTomeLen
        otherLog    := nextOtherLog
        otherLogCnt := if logOther then st.otherLogCnt + 1 else st.otherLogCnt
      }

      if ftype == 0 then
        -- Management frames (record ALL subtypes regardless of `isToMe` for Action X-Ray!)
        let bit : UInt16 := (1 : UInt16) <<< (subtype &&& 0xF).toUInt16
        let stM ← apStateRef.get
        apStateRef.set { stM with
          rxMgmtAnyMask := stM.rxMgmtAnyMask ||| bit
          rxMgmtMask    := if isToMe then stM.rxMgmtMask ||| bit else stM.rxMgmtMask
          lastActRaw    := if subtype == 13 then fmtHexSlice frame 0 32 else stM.lastActRaw
        }
        if subtype == 4 then
          -- Probe Request: answer using directed BSSID match, or rxBand's active BSS (or primary single-band BSS)
          let probeBss? : Option BssRuntime :=
            match bssOpt with
            | some b => some b
            | none =>
              if rxBand < 3 && rxBand.toNat < st.bsses.size && st.bsses[rxBand.toNat]!.active then
                some st.bsses[rxBand.toNat]!
              else if !st.triBand then
                some (getBssForBand st (if st.is6g then 2 else if st.channel >= 36 then 1 else 0))
              else none
          match probeBss? with
          | none => pure ()
          | some pb =>
            let seq ← nextSeq
            let resp := buildBeaconOrProbeResp false addr2 pb.ssid pb.channel seq pb.bwMhz pb.ehtEn pb.useSae pb.is6g pb.bssid pb.extraIes st.regDomain
            let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt pb.bandIdx resp 0 true
            let st2 ← apStateRef.get
            apStateRef.set { st2 with txFrames := st2.txFrames + 1, probes := st2.probes + 1 }
        else if subtype == 11 then
          let some bss := bssOpt | return ()
          -- Authentication Request: WPA3-SAE (authAlg=3) or Open System (authAlg=0)
          if bss.useSae then
            if frame.size >= 30 then
              let authAlg := rd16Le frame 24
              let authSeq := rd16Le frame 26
              let authStatus := rd16Le frame 28
              if authAlg == 3 && authSeq == 1 && frame.size >= 128 then
                let group := rd16Le frame 30
                if group == 19 && (authStatus == 126 || authStatus == 0) then
                  let isH2e := authStatus == 126
                  let peerScalar := Wpa3Sae.u256FromBeBytes frame 32
                  let peerEx := Wpa3Sae.u256FromBeBytes frame 64
                  let peerEy := Wpa3Sae.u256FromBeBytes frame 96
                  let pwe := if isH2e then Wpa3Sae.derivePweH2e bss.saePt bss.bssid addr2
                    else Wpa3Sae.derivePweHnp bss.pskBytes bss.bssid addr2
                  let randSeed ← genNonce32 (appendB addr2 "r".toUTF8)
                  let maskSeed ← genNonce32 (appendB addr2 "m".toUTF8)
                  let (ownRand, ownScalar, ownEx, ownEy) := Wpa3Sae.generateCommit pwe randSeed maskSeed
                  match Wpa3Sae.processPeerCommit pwe ownRand ownScalar peerScalar peerEx peerEy with
                  | none =>
                    let stF ← apStateRef.get
                    apStateRef.set { stF with saeFailCnt := stF.saeFailCnt + 1 }
                  | some (kck, pmk, pmkid) =>
                    let stC ← apStateRef.get
                    let nextStas := match findStaIdx stC.stas addr2 with
                      | some si =>
                        let cur := stC.stas[si]!
                        stC.stas.set! si { cur with
                          bandIdx := bss.bandIdx, bssIdx := bss.bssIdx,
                          saeState := 1, saeH2e := isH2e, saeRand := ownRand, saeScalar := ownScalar,
                          saeElemX := ownEx, saeElemY := ownEy, saePeerScalar := peerScalar,
                          saePeerElemX := peerEx, saePeerElemY := peerEy,
                          saeKck := kck, pmk := pmk, pmkid := pmkid }
                      | none =>
                        let aid := if stC.nextAid > 16 then 1 else stC.nextAid
                        let entry : StaEntry := {
                          mac := addr2, aid := aid, wlanIdx := aid,
                          bandIdx := bss.bandIdx, bssIdx := bss.bssIdx, anonce := ByteArray.empty,
                          saeState := 1, saeH2e := isH2e, saeRand := ownRand, saeScalar := ownScalar,
                          saeElemX := ownEx, saeElemY := ownEy, saePeerScalar := peerScalar,
                          saePeerElemX := peerEx, saePeerElemY := peerEy,
                          saeKck := kck, pmk := pmk, pmkid := pmkid }
                        pushStaCompact stC.stas entry
                    let nextAid := match findStaIdx stC.stas addr2 with
                      | some _ => stC.nextAid
                      | none => (if stC.nextAid > 16 then 1 else stC.nextAid) + 1
                    apStateRef.set { stC with stas := nextStas, nextAid := nextAid }
                    let seq ← nextSeq
                    let resp := buildSaeCommitResp addr2 seq isH2e ownScalar ownEx ownEy bss.bssid
                    let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx resp 0 true
                    let st2 ← apStateRef.get
                    apStateRef.set { st2 with
                      txFrames := st2.txFrames + 1, auths := st2.auths + 1,
                      saeCommitCnt := st2.saeCommitCnt + 1 }
                else
                  -- Reject unsupported SAE cyclic groups (status=77) so client retries NIST P-256 (group 19)
                  if group != 19 && (authStatus == 126 || authStatus == 0) then
                    let seq ← nextSeq
                    let rej := buildAuthRejectResp addr2 seq 3 1 77 (some 19) bss.bssid
                    let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx rej 0 true
                  let stF ← apStateRef.get
                  apStateRef.set { stF with saeFailCnt := stF.saeFailCnt + 1 }
              else if authAlg == 3 && authSeq == 2 && frame.size >= 64 then
                let stC ← apStateRef.get
                match findStaIdx stC.stas addr2 with
                | none =>
                  apStateRef.set { stC with saeFailCnt := stC.saeFailCnt + 1 }
                | some si =>
                  let sta := stC.stas[si]!
                  if sta.saeState >= 1 && sta.saeKck.size == 32 then
                    let peerSc := rd16Le frame 30
                    let peerConf := sliceB frame 32 32
                    let expConf := Wpa3Sae.computeConfirm sta.saeKck peerSc
                      sta.saePeerScalar sta.saePeerElemX sta.saePeerElemY
                      sta.saeScalar sta.saeElemX sta.saeElemY
                    if bytesEq peerConf expConf then
                      let ownConf := Wpa3Sae.computeConfirm sta.saeKck 1
                        sta.saeScalar sta.saeElemX sta.saeElemY
                        sta.saePeerScalar sta.saePeerElemX sta.saePeerElemY
                      let sta2 := { sta with saeState := 2 }
                      apStateRef.set { stC with stas := stC.stas.set! si sta2 }
                      let seq ← nextSeq
                      let resp := buildSaeConfirmResp addr2 seq 1 ownConf bss.bssid
                      let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx resp 0 true
                      let st2 ← apStateRef.get
                      apStateRef.set { st2 with
                        txFrames := st2.txFrames + 1, auths := st2.auths + 1,
                        saeConfirmCnt := st2.saeConfirmCnt + 1 }
                    else
                      apStateRef.set { stC with saeFailCnt := stC.saeFailCnt + 1 }
                  else
                    apStateRef.set { stC with saeFailCnt := stC.saeFailCnt + 1 }
              else if authAlg == 0 && authSeq == 1 then
                -- IEEE 802.11-2020 §12.7.3 PMKSA-caching reconnect: accept Open System auth step, then
                -- reject AssocReq with status=53 (INVALID_PMKID) if no fresh SAE PMKSA exists.
                let seq ← nextSeq
                let resp := buildAuthResp addr2 seq bss.bssid
                let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx resp 0 true
                let st2 ← apStateRef.get
                apStateRef.set { st2 with txFrames := st2.txFrames + 1, auths := st2.auths + 1 }
              else
                if authAlg != 3 then
                  let seq ← nextSeq
                  let rej := buildAuthRejectResp addr2 seq authAlg 2 13 none bss.bssid
                  let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx rej 0 true
                let stF ← apStateRef.get
                apStateRef.set { stF with saeFailCnt := stF.saeFailCnt + 1 }
          else
            let seq ← nextSeq
            let resp := buildAuthResp addr2 seq bss.bssid
            let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx resp 0 true
            let st2 ← apStateRef.get
            apStateRef.set { st2 with txFrames := st2.txFrames + 1, auths := st2.auths + 1 }
        else if subtype == 0 || subtype == 2 then
          let some bss := bssOpt | return ()
          -- Association / Reassociation Request (capture first 256B of IEs after 24B hdr + 4B/10B fixed)
          let ieStart : Nat := if subtype == 2 then 34 else 28
          let stIe ← apStateRef.get
          apStateRef.set { stIe with assocIesHex := fmtHexSlice frame ieStart 256 }
          if bss.useSae then
            let hasPmk := match findStaIdx stIe.stas addr2 with
              | some si => stIe.stas[si]!.saeState >= 2 && stIe.stas[si]!.pmk.size == 32 &&
                           stIe.stas[si]!.bandIdx == bss.bandIdx
              | none => false
            if !hasPmk then
              let seq1 ← nextSeq
              let rej := buildAssocResp addr2 0 seq1 bss.channel bss.bwMhz bss.ehtEn true bss.is6g 53 bss.bssid stIe.regDomain
              let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx rej 0 true
              let stF ← apStateRef.get
              apStateRef.set { stF with txFrames := stF.txFrames + 1, saeFailCnt := stF.saeFailCnt + 1 }
              return ()
          let staCaps := parseAssocStaCaps frame ieStart bss.is6g
          let sta ← upsertSta isQemuVirt addr2 bss staCaps
          let seq1 ← nextSeq
          let assocResp := buildAssocResp addr2 sta.aid seq1 bss.channel bss.bwMhz bss.ehtEn bss.useSae bss.is6g 0 bss.bssid stIe.regDomain
          let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx assocResp sta.wlanIdx true
          -- Immediately send EAPOL-Key M1 (for SAE: keyInfo=0x0088 + PMKID KDE; for WPA2: keyInfo=0x008A)
          let m1KeyData :=
            if bss.useSae && sta.pmkid.size == 16 then
              appendB (ByteArray.mk #[0xDD, 0x14, 0x00, 0x0F, 0xAC, 0x04]) sta.pmkid
            else ByteArray.empty
          let m1KeyInfo : UInt16 := if bss.useSae then 0x0088 else 0x008A
          let m1Body := buildEapolKeyBody m1KeyInfo sta.replayCounter sta.anonce m1KeyData none bss.useSae
          let seq2 ← nextSeq
          let m1Frame := build80211DataFromDs addr2 bss.bssid 0x888E m1Body seq2 false false bss.bssid
          let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx m1Frame sta.wlanIdx false
          let st2 ← apStateRef.get
          apStateRef.set { st2 with txFrames := st2.txFrames + 2, assocs := st2.assocs + 1 }
        else if (subtype == 10 || subtype == 12) && isToMe then
          -- Disassociation / Deauthentication
          removeSta isQemuVirt addr2
        else if subtype == 13 && isToMe then
          let some bss := bssOpt | return ()
          -- Action frame (account for optional 4-byte +HTC when fc1 & 0x80 != 0, and optional 8-byte CCMP IV when PMF Protected)
          let baseOff : Nat := if (fc1 &&& 0x80) != 0 then 28 else 24
          let actOff : Nat :=
            if (fc1 &&& 0x40) != 0 && byteAt frame baseOff != 3 && frame.size >= baseOff + 15 then baseOff + 8
            else baseOff
          let stAct ← apStateRef.get
          apStateRef.set { stAct with actRx := stAct.actRx + 1 }
          if frame.size >= actOff + 7 then
            let cat := byteAt frame actOff
            let act := byteAt frame (actOff + 1)
            let stAct2 ← apStateRef.get
            apStateRef.set { stAct2 with lastActCat := cat, lastActCode := act }
            if cat == 3 then
              if let some si := findStaIdx stAct2.stas addr2 then
                let sta := stAct2.stas[si]!
                if act == 0 && frame.size >= actOff + 9 then
                  -- ADDBA Request from STA -> reply ADDBA Response (status=0, PMF-protected if sta.pmf) + program RX BA Recipient!
                  let dlg := byteAt frame (actOff + 2)
                  let baParam : UInt16 := (byteAt frame (actOff + 3)).toUInt16 ||| ((byteAt frame (actOff + 4)).toUInt16 <<< 8)
                  let tid : UInt8 := ((baParam >>> 2) &&& 0xF).toUInt8
                  let reqWin : UInt16 := (baParam >>> 6) &&& 0x3FF
                  let win : UInt16 := if reqWin == 0 then 64 else min 256 reqWin
                  let ssnCtrl : UInt16 := (byteAt frame (actOff + 7)).toUInt16 ||| ((byteAt frame (actOff + 8)).toUInt16 <<< 8)
                  let ssn : UInt16 := (ssnCtrl >>> 4) &&& 0xFFF
                  let seqR ← nextSeq
                  let resp := buildAddbaAction addr2 seqR true dlg tid win ssn sta.pmf bss.bssid
                  let _ ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx resp sta.wlanIdx true sta.pmf
                  let _ ← Mt7996Mcu.mcuStaBa isQemuVirt sta.wlanIdx tid ssn win false true bss.bssIdx
                  let st2 ← apStateRef.get
                  apStateRef.set { st2 with txFrames := st2.txFrames + 1, baRx := st2.baRx + 1 }
                else if act == 1 && frame.size >= actOff + 7 then
                  -- ADDBA Response from STA -> if status==0, mark TX BA active
                  let status : UInt16 := (byteAt frame (actOff + 3)).toUInt16 ||| ((byteAt frame (actOff + 4)).toUInt16 <<< 8)
                  let baParam : UInt16 := (byteAt frame (actOff + 5)).toUInt16 ||| ((byteAt frame (actOff + 6)).toUInt16 <<< 8)
                  let tid : UInt8 := ((baParam >>> 2) &&& 0xF).toUInt8
                  let respWin : UInt16 := (baParam >>> 6) &&& 0x3FF
                  let win : UInt16 := if respWin == 0 then 64 else min 256 respWin
                  let stSt ← apStateRef.get
                  apStateRef.set { stSt with lastActStatus := status, lastAddbaWin := respWin }
                  if status == 0 then
                    let _ ← Mt7996Mcu.mcuStaBa isQemuVirt sta.wlanIdx tid sta.addbaSsn win true true bss.bssIdx
                    let st2 ← apStateRef.get
                    let stas2 := if si < st2.stas.size then st2.stas.set! si { st2.stas[si]! with baTxOk := true } else st2.stas
                    apStateRef.set { st2 with stas := stas2, baTx := st2.baTx + 1 }
                else if act == 2 then
                  let stD ← apStateRef.get
                  apStateRef.set { stD with delbaRx := stD.delbaRx + 1 }
      else if ftype == 2 then
        -- Data frame: expect ToDS=1, FromDS=0 (`(fc1 &&& 0x03) == 1`) addressed to our BSSID
        if (fc1 &&& 0x03) != 0x01 || !isToMe then return ()
        let isQos := (fc0 &&& 0x80) != 0
        let isHtc := (fc1 &&& 0x80) != 0 -- 802.11ax/be +HTC (Order) adds 4 bytes after QoS Control!
        let hdrLen : Nat := 24 + (if isQos then 2 else 0) + (if isHtc then 4 else 0)
        if frame.size < hdrLen + 8 then return ()
        let stD ← apStateRef.get
        apStateRef.set { stD with rxDataHdr := sliceB frame hdrLen 8 }
        -- Check A-MSDU Present (BIT 7 of QoS Control at byte 24)
        let isAmsdu := isQos && ((byteAt frame 24 &&& 0x80) != 0)
        if isAmsdu then
          let stCur ← apStateRef.get
          let isAuthed := match findStaIdx stCur.stas addr2 with
            | some i => stCur.stas[i]!.authorized
            | none => false
          if isAuthed then
            -- MT7996 inserts a 2-byte alignment pad after the 802.11 MAC header on HW A-MSDU (`mt7996/mac.c:663`)
            let hasLlc (p : Nat) : Bool :=
              p + 17 <= frame.size &&
              byteAt frame (p + 14) == 0xAA && byteAt frame (p + 15) == 0xAA && byteAt frame (p + 16) == 0x03
            let mut off : Nat := if hasLlc (hdrLen + 2) then hdrLen + 2 else hdrLen
            for _ in [:16] do
              if off + 22 > frame.size then break
              let subLen := (rd16Be frame (off + 12)).toNat
              if subLen < 8 || off + 14 + subLen > frame.size then break
              if byteAt frame (off + 14) == 0xAA && byteAt frame (off + 15) == 0xAA && byteAt frame (off + 16) == 0x03 then
                let et := rd16Be frame (off + 20)
                let payLen := subLen - 8
                let mut ethHdr := ByteArray.emptyWithCapacity (max 60 (14 + payLen))
                for i in [:6] do ethHdr := ethHdr.push (byteAt frame (off + i))     -- DA
                for i in [:6] do ethHdr := ethHdr.push (byteAt frame (off + 6 + i)) -- SA
                ethHdr := push16Be ethHdr et
                let mut eth := ByteArray.copySlice frame (off + 22) ethHdr 14 payLen false
                while eth.size < 60 do eth := eth.push 0
                let brPort ← MtkEth.getWifiBridgePort
                let _ ← MtkEth.txFrame isQemuVirt ethWin dma brPort eth
                let st2 ← apStateRef.get
                let isIp4OrArp := et == 0x0800 || et == 0x0806
                apStateRef.set { st2 with
                  bridgedRx  := st2.bridgedRx + 1
                  brRxIp4    := if isIp4OrArp then st2.brRxIp4 + 1 else st2.brRxIp4
                  lastBrRxEt := et
                }
              let subTotal := 14 + subLen
              let aligned := ((subTotal + 3) / 4) * 4
              off := off + aligned
          return ()
        -- Check LLC/SNAP `AA AA 03` at `hdrLen` (HW stripped 8B CCMP IV) OR `hdrLen + 8` (HW kept 8B CCMP IV)
        let isLlcAt (off : Nat) : Bool :=
          off + 8 <= frame.size &&
          byteAt frame off == 0xAA && byteAt frame (off + 1) == 0xAA && byteAt frame (off + 2) == 0x03
        let (llcOff, hasCcmpIv) :=
          if isLlcAt hdrLen then (hdrLen, false)
          else if isLlcAt (hdrLen + 8) then (hdrLen + 8, true)
          else (0, false)
        if llcOff == 0 then return ()
        let ethType := rd16Be frame (llcOff + 6)
        let payOff := llcOff + 8
        let rawPayLen := frame.size - payOff
        let payLen := if hasCcmpIv && rawPayLen >= 8 then rawPayLen - 8 else rawPayLen
        if ethType == 0x888E then
          handleEapolFrame isQemuVirt addr2 (sliceB frame payOff payLen)
        else
          -- Transparent 802.11 -> 802.3 bridge for authorized STAs (C-backed copySlice!)
          let stCur ← apStateRef.get
          let isAuthed := match findStaIdx stCur.stas addr2 with
            | some i => stCur.stas[i]!.authorized
            | none => false
          if isAuthed then
            let mut ethHdr := ByteArray.emptyWithCapacity (max 60 (14 + payLen))
            for i in [:6] do ethHdr := ethHdr.push (byteAt addr3 i) -- DA
            for i in [:6] do ethHdr := ethHdr.push (byteAt addr2 i) -- SA
            ethHdr := push16Be ethHdr ethType
            let mut eth := ByteArray.copySlice frame payOff ethHdr 14 payLen false
            while eth.size < 60 do eth := eth.push 0 -- pad short ARP/UDP frames to 60B min Ethernet
            let brPort ← MtkEth.getWifiBridgePort
            let _ ← MtkEth.txFrame isQemuVirt ethWin dma brPort eth
            let st2 ← apStateRef.get
            let isIp4OrArp := ethType == 0x0800 || ethType == 0x0806
            apStateRef.set { st2 with
              bridgedRx  := st2.bridgedRx + 1
              brRxIp4    := if isIp4OrArp then st2.brRxIp4 + 1 else st2.brRxIp4
              lastBrRxEt := ethType
            }

/-- Drains one WFDMA0 RX ring (`isBand2 = true` -> `RXQ_BAND2`, `false` -> `RXQ_BAND0`) up to `budget` frames.
    Extracted as its own helper so Lean++ keeps `pollWifiAndBridge` well below `lean_apply_12`. -/
private structure UlBurstStats where
  rxFrames  : UInt64 := 0
  toMe      : UInt64 := 0
  bridgedRx : UInt64 := 0
  brRxIp4   : UInt64 := 0
  ampdu     : UInt64 := 0
  nonAmpdu  : UInt64 := 0
  ppdu      : UInt64 := 0
  lastTs    : UInt32 := 0
  lastFc    : UInt8  := 0
  lastLen   : UInt32 := 0
  lastEt    : UInt16 := 0
  deriving Inhabited

private def flushUlBurstStats (s : @& UlBurstStats) (ulTicks : UInt64) : BaseIO Unit := do
  if s.ampdu > 0 || s.nonAmpdu > 0 || s.ppdu > 0 then
    Mt7996.recordRxAmpduBatch s.ampdu s.nonAmpdu s.ppdu s.lastTs
  if s.bridgedRx > 0 then
    Mt7996.recordFpUlBatch s.bridgedRx ulTicks
  if s.rxFrames > 0 then
    let stS ← apStateRef.get
    apStateRef.set { stS with
      rxFrames    := stS.rxFrames + s.rxFrames
      toMe        := stS.toMe + s.toMe
      lastRxFc    := s.lastFc
      lastTomeFc  := s.lastFc
      lastTomeLen := s.lastLen
      bridgedRx   := stS.bridgedRx + s.bridgedRx
      brRxIp4     := stS.brRxIp4 + s.brRxIp4
      lastBrRxEt  := s.lastEt
    }

@[noinline] private def tryZeroCopyUlSwap (ethWin : @& Hal.MtkEthWin) (brPort : UInt8)
    (isBand2 : Bool) (descIdx : UInt32) (framePa : UInt64) (frameLen : UInt32) : BaseIO Bool := do
  match ← Hal.mintDmaBuf? framePa frameLen with
  | none => return false
  | some rxBuf =>
    match ← MtkEth.qdmaTxZeroCopyDma ethWin brPort rxBuf frameLen with
    | none => return false
    | some replBuf =>
      Mt7996Mcu.rxReleaseDmaOnRing isBand2 descIdx replBuf
      return true

private def pollWifiRxRing (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (isBand2 : Bool) (budget : Nat) : BaseIO Unit := do
  let (rxReady, bar0Pa, wifiRingPa, startIdx, startInFrag, initRxTs) ← Mt7996Mcu.getRxBurstCtx isBand2
  if !rxReady then return ()
  let st0 ← apStateRef.get
  let brPort ← MtkEth.getWifiBridgePort
  let mut curRxIdx : UInt32 := startIdx
  let mut curInFrag : Bool := startInFrag
  let mut rxCursorDirty : Bool := false
  let mut hasPendingRxCrx := false
  let mut lastRxCrxIdx : UInt32 := 0
  let mut hasPendingEthTx := false
  let mut ethFlushCount : UInt32 := 0
  let mut hasPendingQdmaTx := false
  let mut qdmaFlushCount : UInt32 := 0
  -- Batched burst stats packed in one struct (keeps loop carry well below lean_apply_12!)
  let mut bs : UlBurstStats := {
    lastTs := initRxTs, lastFc := st0.lastRxFc, lastLen := st0.lastTomeLen, lastEt := st0.lastBrRxEt }
  let ulT0 ← Hal.cntpct
  -- Zero-copy eth_sram QDMA UL (up to `budget` frames/tick, 512-buf pool)
  for _ in [:budget] do
    let qdmaReady ← MtkEth.qdmaHasTxSpace ethWin
    if !qdmaReady then
      if hasPendingQdmaTx then
        MtkEth.qdmaFlushCtx ethWin
        hasPendingQdmaTx := false
      if hasPendingEthTx then
        MtkEth.txFlushCtx ethWin
        hasPendingEthTx := false
      if hasPendingRxCrx then
        Mt7996Mcu.rxFlushCrxOnRing isBand2 lastRxCrxIdx
        hasPendingRxCrx := false
      break
    match ← Mt7996Mcu.rxWifi80211PaAt bar0Pa wifiRingPa isBand2 curRxIdx curInFrag with
    | none =>
      let (_, _, _, rIdx, rFrag, _) ← Mt7996Mcu.getRxBurstCtx isBand2
      if rIdx == curRxIdx && rFrag == curInFrag then break
      curRxIdx := rIdx
      curInFrag := rFrag
      rxCursorDirty := false
    | some rxDesc =>
      let framePa     := rxDesc.framePa
      let frameLen    := rxDesc.frameLen
      let descIdx     := rxDesc.descIdx
      let isHwAmsdu   := rxDesc.isHwAmsdu
      let isHdrTrans  := rxDesc.isHdrTrans
      let rxBand      := rxDesc.rxBand
      let isAmpduFlag := rxDesc.isAmpduFlag
      let hasAmpdu    := rxDesc.hasAmpdu
      let rxTs        := rxDesc.rxTs
      let nextIdx     := rxDesc.nextIdx
      curRxIdx := nextIdx
      curInFrag := false
      rxCursorDirty := true
      if hasAmpdu then
        if isAmpduFlag then bs := { bs with ampdu := bs.ampdu + 1 }
        else bs := { bs with nonAmpdu := bs.nonAmpdu + 1 }
      if rxTs != 0 && rxTs != bs.lastTs then
        bs := { bs with ppdu := bs.ppdu + 1, lastTs := rxTs }
      if isHdrTrans then
        -- HW RX Header Translation (802.3 Ethernet already de-aggregated by MT7996 silicon!)
        let mut swappedBuf := false
        if frameLen >= 14 && frameLen <= 1536 then
          let mut authed := false
          for i in [:st0.stas.size] do
            let s := st0.stas[i]!
            if s.authorized then
              if ← macEqPa (framePa + 6) s.mac then
                authed := true
                break
          if authed then
            let ethType ← (MutByteSlice.fromRawAddr framePa frameLen).getU16BE 12
            let zcOk ← tryZeroCopyUlSwap ethWin brPort isBand2 descIdx framePa frameLen
            if zcOk then
              hasPendingQdmaTx := true
              qdmaFlushCount := qdmaFlushCount + 1
              bs := { bs with
                rxFrames  := bs.rxFrames + 1
                toMe      := bs.toMe + 1
                lastLen   := frameLen
                bridgedRx := bs.bridgedRx + 1
                brRxIp4   := if ethType == 0x0800 || ethType == 0x0806 then bs.brRxIp4 + 1 else bs.brRxIp4
                lastEt    := ethType }
              swappedBuf := true
            else
              let ok ← MtkEth.txRawFrameFromPa ethWin dma brPort framePa frameLen
              if ok then
                hasPendingEthTx := true
                ethFlushCount := ethFlushCount + 1
                bs := { bs with
                  rxFrames  := bs.rxFrames + 1
                  toMe      := bs.toMe + 1
                  lastLen   := frameLen
                  bridgedRx := bs.bridgedRx + 1
                  brRxIp4   := if ethType == 0x0800 || ethType == 0x0806 then bs.brRxIp4 + 1 else bs.brRxIp4
                  lastEt    := ethType }
        if !swappedBuf then
          Mt7996Mcu.rxReleasePaOnRing isBand2 descIdx
        hasPendingRxCrx := true
        lastRxCrxIdx := descIdx
        if hasPendingQdmaTx && qdmaFlushCount >= 32 then
          MtkEth.qdmaFlushCtx ethWin
          Mt7996Mcu.rxFlushCrxOnRing isBand2 lastRxCrxIdx
          hasPendingQdmaTx := false
          hasPendingRxCrx := false
          qdmaFlushCount := 0
      else
      let fc0 ← Hal.rd8 framePa
      let fc1 ← Hal.rd8 (framePa + 1)
      let ftype := (fc0 >>> 2) &&& 0x03
      let isQos := (fc0 &&& 0x80) != 0
      let isAmsdu ← if isQos then pure (((← Hal.rd8 (framePa + 24)) &&& 0x80) != 0) else pure false
      let mut handledFast := false
      let mut swappedBuf80211 := false
      if ftype == 2 && (fc1 &&& 0x03) == 0x01 && isAmsdu then
        if ← isAnyApBssidPa (framePa + 4) then
          let isHtc := (fc1 &&& 0x80) != 0
          let hdrLen : Nat := 24 + (if isQos then 2 else 0) + (if isHtc then 4 else 0)
          let mut authed := false
          for i in [:st0.stas.size] do
            let s := st0.stas[i]!
            if s.authorized then
              if ← macEqPa (framePa + 10) s.mac then
                authed := true
                break
          if authed then
            let checkLlcPa (p : Nat) : BaseIO Bool := do
              if p + 22 > frameLen.toNat then return false
              let a0 ← Hal.rd8 (framePa + (p + 14).toUInt64)
              let a1 ← Hal.rd8 (framePa + (p + 15).toUInt64)
              let a2 ← Hal.rd8 (framePa + (p + 16).toUInt64)
              return a0 == 0xAA && a1 == 0xAA && a2 == 0x03
            let prefOff := hdrLen + (if isHwAmsdu then 2 else 0)
            let altOff  := hdrLen + (if isHwAmsdu then 0 else 2)
            let mut off : Nat ←
              if ← checkLlcPa prefOff then pure prefOff
              else if ← checkLlcPa altOff then pure altOff
              else pure frameLen.toNat
            let mut subCnt : UInt64 := 0
            let mut ip4Cnt : UInt64 := 0
            let mut lastEt : UInt16 := bs.lastEt
            let mut didSingleZc := false
            if off + 22 <= frameLen.toNat then
              let slHi0 ← Hal.rd8 (framePa + (off + 12).toUInt64)
              let slLo0 ← Hal.rd8 (framePa + (off + 13).toUInt64)
              let subLen0 : Nat := ((slHi0.toUInt16 <<< 8) ||| slLo0.toUInt16).toNat
              let subTot0 := 14 + subLen0
              let nextOff0 := off + ((subTot0 + 3) / 4) * 4
              if subLen0 >= 8 && off + subTot0 <= frameLen.toNat && nextOff0 + 22 > frameLen.toNat then
                if ← checkLlcPa off then
                  let etHi ← Hal.rd8 (framePa + (off + 20).toUInt64)
                  let etLo ← Hal.rd8 (framePa + (off + 21).toUInt64)
                  let et : UInt16 := (etHi.toUInt16 <<< 8) ||| etLo.toUInt16
                  let payLen0 := subLen0 - 8
                  let ethTot0 := 14 + payLen0
                  if ethTot0 <= 1536 then
                    let p0 := framePa + off.toUInt64
                    let m0 ← Hal.rd32 (p0 + 0)
                    let m1 ← Hal.rd32 (p0 + 4)
                    let m2 ← Hal.rd32 (p0 + 8)
                    let ethPa := p0 + 8
                    Hal.wr32 (ethPa + 0) m0
                    Hal.wr32 (ethPa + 4) m1
                    Hal.wr32 (ethPa + 8) m2
                    let zcOk ← tryZeroCopyUlSwap ethWin brPort isBand2 descIdx ethPa ethTot0.toUInt32
                    if zcOk then
                      hasPendingQdmaTx := true
                      qdmaFlushCount := qdmaFlushCount + 1
                      swappedBuf80211 := true
                      subCnt := 1
                      lastEt := et
                      if et == 0x0800 || et == 0x0806 then ip4Cnt := 1
                      didSingleZc := true
                    else
                      let ok ← MtkEth.txRawFrameFromPa ethWin dma brPort ethPa ethTot0.toUInt32
                      if ok then
                        hasPendingEthTx := true
                        ethFlushCount := ethFlushCount + 1
                        subCnt := 1
                        lastEt := et
                        if et == 0x0800 || et == 0x0806 then ip4Cnt := 1
                      didSingleZc := true
            if !didSingleZc then
              for _ in [:16] do
                if off + 22 > frameLen.toNat then break
                let slHi ← Hal.rd8 (framePa + (off + 12).toUInt64)
                let slLo ← Hal.rd8 (framePa + (off + 13).toUInt64)
                let subLen : Nat := ((slHi.toUInt16 <<< 8) ||| slLo.toUInt16).toNat
                if subLen < 8 || off + 14 + subLen > frameLen.toNat then break
                if ← checkLlcPa off then
                  let etHi ← Hal.rd8 (framePa + (off + 20).toUInt64)
                  let etLo ← Hal.rd8 (framePa + (off + 21).toUInt64)
                  let et : UInt16 := (etHi.toUInt16 <<< 8) ||| etLo.toUInt16
                  let payLen := subLen - 8
                  let ok ← MtkEth.txFrameFromPa ethWin dma brPort
                    (framePa + off.toUInt64) (framePa + (off + 6).toUInt64)
                    (framePa + (off + 22).toUInt64) et payLen.toUInt32
                  if ok then
                    hasPendingEthTx := true
                    ethFlushCount := ethFlushCount + 1
                    if ethFlushCount >= 16 then
                      MtkEth.txFlushCtx ethWin
                      hasPendingEthTx := false
                      ethFlushCount := 0
                    subCnt := subCnt + 1
                    lastEt := et
                    if et == 0x0800 || et == 0x0806 then ip4Cnt := ip4Cnt + 1
                let subTotal := 14 + subLen
                off := off + ((subTotal + 3) / 4) * 4
            if subCnt > 0 then
              bs := { bs with
                rxFrames  := bs.rxFrames + 1
                toMe      := bs.toMe + 1
                lastFc    := fc0
                lastLen   := frameLen
                bridgedRx := bs.bridgedRx + subCnt
                brRxIp4   := bs.brRxIp4 + ip4Cnt
                lastEt    := lastEt }
              handledFast := true
      else if ftype == 2 && (fc1 &&& 0x03) == 0x01 && !isAmsdu then
        if ← isAnyApBssidPa (framePa + 4) then
          let isHtc := (fc1 &&& 0x80) != 0
          let hdrLen : Nat := 24 + (if isQos then 2 else 0) + (if isHtc then 4 else 0)
          if frameLen.toNat >= hdrLen + 8 then
            let b0 ← Hal.rd8 (framePa + hdrLen.toUInt64)
            let b1 ← Hal.rd8 (framePa + hdrLen.toUInt64 + 1)
            let b2 ← Hal.rd8 (framePa + hdrLen.toUInt64 + 2)
            let (llcOff, hasCcmpIv) ←
              if b0 == 0xAA && b1 == 0xAA && b2 == 0x03 then pure (hdrLen, false)
              else if frameLen.toNat >= hdrLen + 16 then
                let c0 ← Hal.rd8 (framePa + (hdrLen + 8).toUInt64)
                let c1 ← Hal.rd8 (framePa + (hdrLen + 9).toUInt64)
                let c2 ← Hal.rd8 (framePa + (hdrLen + 10).toUInt64)
                if c0 == 0xAA && c1 == 0xAA && c2 == 0x03 then pure (hdrLen + 8, true) else pure (0, false)
              else pure (0, false)
            if llcOff > 0 then
              let etHi ← Hal.rd8 (framePa + (llcOff + 6).toUInt64)
              let etLo ← Hal.rd8 (framePa + (llcOff + 7).toUInt64)
              let ethType : UInt16 := (etHi.toUInt16 <<< 8) ||| etLo.toUInt16
              if ethType != 0x888E then
                let mut authed := false
                for i in [:st0.stas.size] do
                  let s := st0.stas[i]!
                  if s.authorized then
                    if ← macEqPa (framePa + 10) s.mac then
                      authed := true
                      break
                if authed then
                  let payOff := llcOff + 8
                  let rawPayLen := frameLen.toNat - payOff
                  let payLen := if hasCcmpIv && rawPayLen >= 8 then rawPayLen - 8 else rawPayLen
                  let ethTotal := 14 + payLen
                  let mut sentOk := false
                  if payOff >= 32 && ethTotal <= 1536 then
                    let da03 ← Hal.rd32 (framePa + 16)
                    let da45 : UInt32 := (← Hal.rd8 (framePa + 20)).toUInt32 ||| ((← Hal.rd8 (framePa + 21)).toUInt32 <<< 8)
                    let sa01 : UInt32 := (← Hal.rd8 (framePa + 10)).toUInt32 ||| ((← Hal.rd8 (framePa + 11)).toUInt32 <<< 8)
                    let sa25 ← Hal.rd32 (framePa + 12)
                    let ethPa := framePa + (payOff - 14).toUInt64
                    Hal.wr32 (ethPa + 0) da03
                    Hal.wr32 (ethPa + 4) (da45 ||| (sa01 <<< 16))
                    Hal.wr32 (ethPa + 8) sa25
                    let zcOk ← tryZeroCopyUlSwap ethWin brPort isBand2 descIdx ethPa ethTotal.toUInt32
                    if zcOk then
                      hasPendingQdmaTx := true
                      qdmaFlushCount := qdmaFlushCount + 1
                      swappedBuf80211 := true
                      sentOk := true
                    else
                      let ok ← MtkEth.txRawFrameFromPa ethWin dma brPort ethPa ethTotal.toUInt32
                      if ok then
                        hasPendingEthTx := true
                        ethFlushCount := ethFlushCount + 1
                        sentOk := true
                  else
                    let ok ← MtkEth.txFrameFromPa ethWin dma brPort
                      (framePa + 16) (framePa + 10) (framePa + payOff.toUInt64) ethType payLen.toUInt32
                    if ok then
                      hasPendingEthTx := true
                      ethFlushCount := ethFlushCount + 1
                      sentOk := true
                  if sentOk then
                    bs := { bs with
                      rxFrames  := bs.rxFrames + 1
                      toMe      := bs.toMe + 1
                      lastFc    := fc0
                      lastLen   := frameLen
                      bridgedRx := bs.bridgedRx + 1
                      brRxIp4   := if ethType == 0x0800 || ethType == 0x0806 then bs.brRxIp4 + 1 else bs.brRxIp4
                      lastEt    := ethType }
                  handledFast := true
      if handledFast then
        if !swappedBuf80211 then
          Mt7996Mcu.rxReleasePaOnRing isBand2 descIdx
        hasPendingRxCrx := true
        lastRxCrxIdx := descIdx
        if hasPendingQdmaTx && qdmaFlushCount >= 32 then
          MtkEth.qdmaFlushCtx ethWin
          Mt7996Mcu.rxFlushCrxOnRing isBand2 lastRxCrxIdx
          hasPendingQdmaTx := false
          hasPendingRxCrx := false
          qdmaFlushCount := 0
        if hasPendingEthTx && ethFlushCount >= 16 then
          MtkEth.txFlushCtx ethWin
          Mt7996Mcu.rxFlushCrxOnRing isBand2 lastRxCrxIdx
          hasPendingEthTx := false
          hasPendingRxCrx := false
          ethFlushCount := 0
      else
        if rxCursorDirty then
          Mt7996Mcu.commitRxBurst isBand2 curRxIdx curInFrag
          rxCursorDirty := false
        let ulTSlow ← Hal.cntpct
        flushUlBurstStats bs (ulTSlow - ulT0)
        bs := { lastTs := bs.lastTs, lastFc := bs.lastFc, lastLen := bs.lastLen, lastEt := bs.lastEt }
        let frame ← Hal.readBytes framePa frameLen
        Mt7996Mcu.rxReleasePaOnRing isBand2 descIdx
        Mt7996Mcu.rxFlushCrxOnRing isBand2 descIdx
        hasPendingRxCrx := false
        if hasPendingQdmaTx then
          MtkEth.qdmaFlushCtx ethWin
          hasPendingQdmaTx := false
        if hasPendingEthTx then
          MtkEth.txFlushCtx ethWin
          hasPendingEthTx := false
        handleWifiFrame false ethWin dma frame (if isBand2 then 2 else rxBand)
  if rxCursorDirty then
    Mt7996Mcu.commitRxBurst isBand2 curRxIdx curInFrag
  let ulT1 ← Hal.cntpct
  flushUlBurstStats bs (ulT1 - ulT0)
  if hasPendingRxCrx then
    Mt7996Mcu.rxFlushCrxOnRing isBand2 lastRxCrxIdx
  if hasPendingQdmaTx then
    MtkEth.qdmaFlushCtx ethWin
  if hasPendingEthTx then
    MtkEth.txFlushCtx ethWin

/-- Drains incoming 802.11 frames from `Mt7996Mcu`:
    on real silicon, polls `RXQ_BAND2` (6 GHz) and/or `RXQ_BAND0` (2.4/5 GHz) using zero-copy
    DMA-to-DMA `rxWifi80211PaOnRing` -> `MtkEth.qdmaTxZeroCopyChecked`. -/
def pollWifiAndBridge (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) : BaseIO Unit := do
  let st0 ← apStateRef.get
  if !st0.active then return ()
  Mt7996Mcu.pollMaintenanceHw isQemuVirt
  if isQemuVirt then
    for _ in [:128] do
      match ← Mt7996Mcu.rxWifi80211 true with
      | none => break
      | some frame => handleWifiFrame true ethWin dma frame
    return ()

  let rescued ← Mt7996Mcu.drainPendingRxFrames
  for i in [:rescued.size] do
    handleWifiFrame false ethWin dma rescued[i]!
  Mt7996Mcu.flushTxDoorbellIfDue
  MtkEth.qdmaReclaimUl ethWin
  let b2On := st0.triBand || st0.is6g || (st0.bsses.size > 2 && st0.bsses[2]!.active)
  let lowOn := st0.triBand || !st0.is6g ||
    (st0.bsses.size > 0 && st0.bsses[0]!.active) ||
    (st0.bsses.size > 1 && st0.bsses[1]!.active)
  if b2On then
    pollWifiRxRing ethWin dma true 128
  if lowOn then
    pollWifiRxRing ethWin dma false (if b2On then 64 else 128)
  MtkEth.qdmaReclaimUl ethWin
  Mt7996Mcu.flushTxDoorbellIfDue

/-- Commits batched DL unicast bridge counters once at the end of an Ethernet RX burst. -/
def commitDlBurstStats (cnt : UInt64) (lastEt : UInt16) : BaseIO Unit := do
  if cnt == 0 then return ()
  let st ← apStateRef.get
  apStateRef.set { st with
    txFrames   := st.txFrames + cnt
    bridgedTx  := st.bridgedTx + cnt
    brTxUcast  := st.brTxUcast + cnt
    lastBrTxEt := lastEt
  }

private def resolveBridgeTargetSta (st : @& ApState) (srcPa : UInt64) (pktLen : UInt32)
    : BaseIO (Option (UInt16 × UInt8 × UInt8)) := do
  if !st.active || pktLen < 14 || pktLen > 1536 then
    return none
  let dst0 ← Hal.rd8 srcPa
  if (dst0 &&& 0x01) != 0 then
    return none
  if ← isAnyApBssidPa (srcPa + 6) then
    return none
  let mut targetIdx? : Option Nat := none
  for i in [:st.stas.size] do
    let s := st.stas[i]!
    if ← macEqPa (srcPa + 6) s.mac then
      return none
    if s.authorized && targetIdx?.isNone then
      if ← macEqPa srcPa s.mac then
        targetIdx? := some i
  match targetIdx? with
  | none => return none
  | some si =>
    let sta := st.stas[si]!
    if !sta.baTxOk && sta.addbaSent < 6 then
      let nowMs ← Hal.timeMs
      if nowMs - sta.lastAddbaMs >= 500 then
        let bss := getBssForBand st sta.bandIdx
        let seqBa ← nextSeq
        let nextDlg := sta.addbaSent + 1
        let addbaReq := buildAddbaAction sta.mac seqBa false nextDlg 0 256 seqBa sta.pmf bss.bssid
        let _ ← Mt7996Mcu.txWifi80211OnBand false bss.bandIdx addbaReq sta.wlanIdx true sta.pmf
        let stBa ← apStateRef.get
        let stasBa := if si < stBa.stas.size then
          stBa.stas.set! si { stBa.stas[si]! with addbaSent := nextDlg, lastAddbaMs := nowMs }
          else stBa.stas
        apStateRef.set { stBa with
          stas := stasBa, txFrames := stBa.txFrames + 1,
          addbaSentCnt := stBa.addbaSentCnt + 1 }
    return some (sta.wlanIdx, sta.bandIdx, sta.bssIdx)

/-- Compile-time linear (`@* DmaBuf`) zero-copy real-silicon `ETH → Wi-Fi` unicast bridge using
    caller-cached `ApState` (zero per-packet heap allocations!).
    Consumes `buf` and returns unboxed `(bridged, replBuf?)`. -/
def bridgeEthDmaToWifi (st : @& ApState) (buf : @* DmaBuf) (pktLen : UInt32)
    (eth12 : UInt16 := 0) (bar0Opt : UInt64 := 0) : BaseIO (Bool × Option (@* DmaBuf)) := do
  let srcPa := DmaBuf.pa buf
  match ← resolveBridgeTargetSta st srcPa pktLen with
  | none =>
    let _ := DmaBuf.intoPa buf
    return (false, none)
  | some (wlanIdx, bandIdx, bssIdx) =>
    let replBuf? ← Mt7996Mcu.txWifi8023FromDma buf pktLen wlanIdx eth12 (some bandIdx) (some bssIdx) bar0Opt
    return (true, replBuf?)

/-- Bridges an incoming `GDMA1` 802.3 Ethernet frame to Wi-Fi (`Mt7996Mcu.txWifi8023` / `txWifi80211OnBand`)
    when the destination MAC matches an authorized STA (unicast PTK), Ethernet broadcast (`FF:FF:FF:FF:FF:FF`),
    or IPv6 NDP multicast (`33:33:...`) — fanning out broadcast/multicast across all active bands.
    Returns `true` ONLY when a unicast frame was bridged directly to an authorized STA. -/
def bridgeEthToWifi (isQemuVirt : Bool) (ethFrame : @& ByteArray) : BaseIO Bool := do
  let st ← apStateRef.get
  if !st.active || ethFrame.size < 14 then return false
  let dstMac := sliceB ethFrame 0 6
  let srcMac := sliceB ethFrame 6 6
  -- Prevent L2 bridge loops
  if isAnyApBssid srcMac then return false
  if (findStaIdx st.stas srcMac).isSome then return false

  let isBcast := bytesEq dstMac bcastMac
  let isIpv6Mcast := dstMac.size >= 2 && byteAt dstMac 0 == 0x33 && byteAt dstMac 1 == 0x33
  let ethType := rd16Be ethFrame 12
  if isBcast || isIpv6Mcast then
    if authorizedStaCount st.stas == 0 then return false
    let mut sentAny : UInt64 := 0
    let mut anySlot := false
    for bi in [:st.bsses.size] do
      let bss := st.bsses[bi]!
      if bss.active then
        anySlot := true
        let hasBandSta := st.stas.any (fun s => s.authorized && s.bandIdx == bss.bandIdx)
        if hasBandSta then
          let seq ← nextSeq
          let wifiFrame := build80211DataFromDsSlice dstMac srcMac ethType ethFrame 14 (ethFrame.size - 14) seq true false bss.bssid
          if ← Mt7996Mcu.txWifi80211OnBand isQemuVirt bss.bandIdx wifiFrame 0 false true then
            sentAny := sentAny + 1
    if !anySlot then
      let seq ← nextSeq
      let wifiFrame := build80211DataFromDsSlice dstMac srcMac ethType ethFrame 14 (ethFrame.size - 14) seq true false apBssid
      if ← Mt7996Mcu.txWifi80211 isQemuVirt wifiFrame 0 false true then
        sentAny := sentAny + 1
    if sentAny > 0 then
      let st2 ← apStateRef.get
      apStateRef.set { st2 with
        txFrames   := st2.txFrames + sentAny
        bridgedTx  := st2.bridgedTx + sentAny
        lastBrTxEt := ethType
      }
    return false

  let some si := findStaIdx st.stas dstMac | return false
  let sta := st.stas[si]!
  if !sta.authorized then return false
  let bss := getBssForBand st sta.bandIdx
  if !isQemuVirt && !sta.baTxOk && sta.addbaSent < 6 then
    let nowMs ← Hal.timeMs
    if nowMs - sta.lastAddbaMs >= 500 then
      let seqBa ← nextSeq
      let nextDlg := sta.addbaSent + 1
      let addbaReq := buildAddbaAction dstMac seqBa false nextDlg 0 256 seqBa bss.useSae bss.bssid
      let _ ← Mt7996Mcu.txWifi80211OnBand false bss.bandIdx addbaReq sta.wlanIdx true bss.useSae
      let stBa ← apStateRef.get
      let stasBa := if si < stBa.stas.size then
        stBa.stas.set! si { stBa.stas[si]! with addbaSent := nextDlg, lastAddbaMs := nowMs }
        else stBa.stas
      apStateRef.set { stBa with
        stas := stasBa, txFrames := stBa.txFrames + 1,
        addbaSentCnt := stBa.addbaSentCnt + 1 }
  let ok ←
    if !isQemuVirt then
      Mt7996Mcu.txWifi8023 false ethFrame sta.wlanIdx (some bss.bandIdx) (some bss.bssIdx)
    else
      let seq ← nextSeq
      let wifiFrame := build80211DataFromDsSlice dstMac srcMac ethType ethFrame 14 (ethFrame.size - 14) seq true true bss.bssid
      Mt7996Mcu.txWifi80211OnBand true bss.bandIdx wifiFrame sta.wlanIdx false true
  if ok then
    let st2 ← apStateRef.get
    apStateRef.set { st2 with
      txFrames   := st2.txFrames + 1
      bridgedTx  := st2.bridgedTx + 1
      brTxUcast  := st2.brTxUcast + 1
      lastBrTxEt := ethType
    }
  return ok

/-! ## 7. AP Lifecycle Control (`startAp`, `startTriBandAp`, `stopAp`, `statusJson`) -/

private def regDomainLabel (reg : SiloNet.WifiIe.RegDomain) : String :=
  match reg with
  | .us => "US"
  | .eu => "EU"
  | .ru => "RU"

/-- Applies a regulatory TX power profile across all active bands and updates `ApState.regDomain`. -/
def applyRegDomain (isQemuVirt : Bool) (reg : SiloNet.WifiIe.RegDomain) (skuEnable : Bool := false) : BaseIO String := do
  let st ← apStateRef.get
  let mut allOk := true
  let mut count : Nat := 0
  for bi in [:st.bsses.size] do
    let b := st.bsses[bi]!
    if b.active then
      let ok ← Mt7996Mcu.mcuApplyRegPower isQemuVirt b.bandIdx reg.toCode skuEnable
      allOk := allOk && ok
      count := count + 1
  if count == 0 && st.active then
    let bandIdx : UInt8 := if st.is6g then 2 else if st.channel >= 36 then 1 else 0
    allOk ← Mt7996Mcu.mcuApplyRegPower isQemuVirt bandIdx reg.toCode skuEnable
    count := 1
  apStateRef.set { st with regDomain := reg }
  if allOk then
    return "AP REG OK reg=" ++ regDomainLabel reg ++ " bands=" ++ Nat.repr count ++ " sku=" ++ (if skuEnable then "1" else "0")
  else
    return "AP REG ERR reg=" ++ regDomainLabel reg ++ " bands=" ++ Nat.repr count

def startAp (isQemuVirt : Bool) (dma : @& Hal.BpiDmaArena) (ssid psk : String)
    (channel : UInt8 := 6) (bwMhz : UInt16 := 0) (ehtEn : Bool := true) (sendAddba : Bool := true)
    (useSae : Bool := false) (is6g : Bool := false) (reg : SiloNet.WifiIe.RegDomain := .us) : BaseIO String := do
  let ssidB := ssid.toUTF8
  let pskB := psk.toUTF8
  if ssidB.size == 0 || ssidB.size > 32 then return "AP START ERR ssid"
  if pskB.size < 8 || pskB.size > 63 then return "AP START ERR psk"
  if channel == 0 then return "AP START ERR channel"

  let pmk := if useSae then ByteArray.empty else pbkdf2Sha1 pskB ssidB 4096
  let saePt := if useSae then Wpa3Sae.derivePtP256 ssidB pskB else Wpa3Sae.p256Id
  let gtkFull ← genNonce32 ssidB
  let gtk := sliceB gtkFull 0 16
  let igtkFull ← genNonce32 (appendB ssidB "igtk".toUTF8)
  let igtk := if useSae then sliceB igtkFull 0 16 else ByteArray.empty
  let bandIdx : UInt8 := if is6g then 2 else if channel <= 14 then 0 else 1
  let can160_5g := !is6g && channel >= 36 && ((channel >= 36 && channel <= 64) || (channel >= 100 && channel <= 128))
  let effBw : UInt16 :=
    if is6g then
      if bwMhz >= 320 then 320 else if bwMhz == 0 || bwMhz >= 160 then 160 else if bwMhz >= 80 then 80 else if bwMhz >= 40 then 40 else 20
    else if can160_5g && bwMhz >= 160 then 160
    else if channel >= 36 && (bwMhz == 0 || bwMhz >= 80) then 80
    else if bwMhz >= 40 then 40
    else 20

  Mt7996Mcu.setEhtEnabled ehtEn
  Mt7996Mcu.setActiveIs6g is6g
  let wifiSt ← Mt7996.getState
  let mcuSt ← Mt7996Mcu.getStats
  let curAp ← apStateRef.get
  let liveReady := !isQemuVirt && wifiSt.fwLoaded && mcuSt.ringsReady
  if liveReady then
    if curAp.active then
      MtkWdt.petWdt false
      for i in [:curAp.stas.size] do
        let oldSta := curAp.stas[i]!
        let _ ← Mt7996Mcu.mcuStaRecUpdate false oldSta.wlanIdx oldSta.aid oldSta.mac oldSta.bssIdx false (some oldSta.bandIdx)
      for bi in [:curAp.bsses.size] do
        let ob := curAp.bsses[bi]!
        if ob.active then
          let _ ← Mt7996Mcu.mcuBssInfoUpdate false ob.bssIdx ob.bssid ob.channel ByteArray.empty false ob.is6g (some ob.bandIdx)
      if !curAp.bsses.any (fun b => b.active) then
        let _ ← Mt7996Mcu.mcuBssInfoUpdate false 0 apBssid curAp.channel ByteArray.empty false curAp.is6g
    if mcuSt.activeBand != bandIdx || curAp.triBand then
      MtkWdt.petWdt false
      let _ ← Mt7996Mcu.mcuDevInfoUpdate false bandIdx apBssid true
  else
    let ringsOk ← Mt7996Mcu.initMcuRings isQemuVirt dma
    if !ringsOk then return "AP START ERR rings"
    if !isQemuVirt then MtkWdt.petWdt false
    let _ ← Mt7996Mcu.mcuDevInfoUpdate isQemuVirt bandIdx apBssid true
  if !isQemuVirt then MtkWdt.petWdt false
  let _ ← Mt7996Mcu.mcuChannelSwitch isQemuVirt bandIdx channel effBw is6g
  if !isQemuVirt then MtkWdt.petWdt false
  let beacon := buildBeaconOrProbeResp true bcastMac ssid channel 0 effBw ehtEn useSae is6g apBssid ByteArray.empty reg
  let _ ← Mt7996Mcu.mcuBssInfoUpdate isQemuVirt 0 apBssid channel beacon true is6g (some bandIdx) (some effBw) (some ehtEn)
  let _ ← Mt7996Mcu.mcuApplyRegPower isQemuVirt bandIdx reg.toCode
  if !isQemuVirt then MtkWdt.petWdt false
  Mt7996.setApActive true

  let singleBss : BssRuntime := {
    active := true, bandIdx := bandIdx, bssIdx := 0, ssid := ssid, bssid := apBssid,
    channel := channel, bwMhz := effBw, ehtEn := ehtEn, useSae := useSae, is6g := is6g,
    pskBytes := pskB, pmk := pmk, gtk := gtk, igtk := igtk, saePt := saePt }
  let emptyBsses : Array BssRuntime := #[{}, {}, {}]
  apStateRef.set {
    active := true
    triBand := false
    bsses := emptyBsses.set! bandIdx.toNat singleBss
    ssid := ssid
    channel := channel
    bwMhz := effBw
    ehtEn := ehtEn
    sendAddba := sendAddba
    useSae := useSae
    is6g := is6g
    regDomain := reg
    pskBytes := pskB
    pmk := pmk
    gtk := gtk
    igtk := igtk
    saePt := saePt
    seqNum := 1
    nextAid := 1
    stas := #[]
    rxFrames := 0
    txFrames := 0
    bridgedRx := 0
    bridgedTx := 0
  }
  return "AP START OK ssid=" ++ ssid ++ " ch=" ++ Nat.repr channel.toNat ++ " bssid=02:51:10:b4:00:02"

/-- Starts all 3 bands concurrently on BE14 / MT7996 with our locked two-SSID multi-AP design:
    - Band 0 (`2.4 GHz`, 20 MHz, WPA2-PSK, 802.11ax/n): `fralex-2g`, `02:51:10:b4:<node-1>:10`, `bssIdx = 0`
    - Band 1 (`5 GHz`, `effBw5`, 802.11be, WPA3-SAE + Co-Located 6 GHz RNR `0xC9`): `fralex-next`, `...:11`, `bssIdx = 1`
    - Band 2 (`6 GHz`, `effBw6`, 802.11be, WPA3-SAE + TPE `0xC3`): `fralex-next`, `...:12`, `bssIdx = 2`
    Runs full `3T3R` TX power (`20 dBm` 2.4G, `23 dBm` 5G/6G) and defaults to per-node non-overlapping non-DFS channels. -/
def startTriBandAp (isQemuVirt : Bool) (dma : @& Hal.BpiDmaArena) (psk : String)
    (bw6g : UInt16 := 320) (nodeId : UInt32 := 0)
    (ch2gOpt : UInt8 := 0) (ch5gOpt : UInt8 := 0) (bw5gOpt : UInt16 := 0) (ch6gOpt : UInt8 := 0)
    (reg : SiloNet.WifiIe.RegDomain := .us)
    : BaseIO String := do
  let pskB := psk.toUTF8
  if pskB.size < 8 || pskB.size > 63 then return "AP TRIBAND ERR psk"
  let (defCh2, defCh5, defBw5, defCh6) := defaultTriBandChannelsForNode nodeId
  let ch2 : UInt8  := if ch2gOpt >= 1 && ch2gOpt <= 14 then ch2gOpt else defCh2
  let ch5 : UInt8  := if ch5gOpt >= 36 && ch5gOpt <= 177 then ch5gOpt else defCh5
  let rawBw5 : UInt16 := if bw5gOpt >= 20 then bw5gOpt else defBw5
  let can160_5 := (ch5 >= 36 && ch5 <= 64) || (ch5 >= 100 && ch5 <= 128)
  let effBw5 : UInt16 :=
    if rawBw5 >= 160 && can160_5 then 160
    else if rawBw5 >= 80 then 80
    else if rawBw5 >= 40 then 40
    else 20
  let ch6 : UInt8  := if ch6gOpt >= 1 && ch6gOpt <= 233 then ch6gOpt else defCh6
  let effBw6 : UInt16 := if bw6g >= 320 then 320 else if bw6g >= 160 then 160 else 80
  let ssid2 := "fralex-2g"
  let ssidNext := "fralex-next"
  let bssid0 := apBssidForNodeBand nodeId 0
  let bssid1 := apBssidForNodeBand nodeId 1
  let bssid2 := apBssidForNodeBand nodeId 2
  let rnr5to6 := buildColocatedRnr6gIe bssid2 ch6 effBw6

  if !isQemuVirt then MtkWdt.petWdt false
  let pmk2 := pbkdf2Sha1 pskB ssid2.toUTF8 4096
  if !isQemuVirt then MtkWdt.petWdt false
  let saePtNext := Wpa3Sae.derivePtP256 ssidNext.toUTF8 pskB
  if !isQemuVirt then MtkWdt.petWdt false

  let gtk2  := sliceB (← genNonce32 ssid2.toUTF8) 0 16
  let gtk5  := sliceB (← genNonce32 (appendB ssidNext.toUTF8 "5g".toUTF8)) 0 16
  let igtk5 := sliceB (← genNonce32 (appendB ssidNext.toUTF8 "igtk5".toUTF8)) 0 16
  let gtk6  := sliceB (← genNonce32 (appendB ssidNext.toUTF8 "6g".toUTF8)) 0 16
  let igtk6 := sliceB (← genNonce32 (appendB ssidNext.toUTF8 "igtk6".toUTF8)) 0 16

  let wifiSt ← Mt7996.getState
  let mcuSt ← Mt7996Mcu.getStats
  let curAp ← apStateRef.get
  let liveReady := !isQemuVirt && wifiSt.fwLoaded && mcuSt.ringsReady
  if liveReady then
    if curAp.active then
      MtkWdt.petWdt false
      for i in [:curAp.stas.size] do
        let oldSta := curAp.stas[i]!
        let _ ← Mt7996Mcu.mcuStaRecUpdate false oldSta.wlanIdx oldSta.aid oldSta.mac oldSta.bssIdx false (some oldSta.bandIdx)
      for bi in [:curAp.bsses.size] do
        let ob := curAp.bsses[bi]!
        if ob.active then
          let _ ← Mt7996Mcu.mcuBssInfoUpdate false ob.bssIdx ob.bssid ob.channel ByteArray.empty false ob.is6g (some ob.bandIdx)
      if !curAp.bsses.any (fun b => b.active) then
        let _ ← Mt7996Mcu.mcuBssInfoUpdate false 0 apBssid curAp.channel ByteArray.empty false curAp.is6g
  else
    let ringsOk ← Mt7996Mcu.initMcuRings isQemuVirt dma
    if !ringsOk then return "AP TRIBAND ERR rings"

  -- Band 0: 2.4 GHz, 20 MHz, WPA2-PSK (`fralex-2g`, full 20 dBm 2T2R SKU)
  if !isQemuVirt then MtkWdt.petWdt false
  let _ ← Mt7996Mcu.mcuDevInfoUpdate isQemuVirt 0 bssid0 true
  if !isQemuVirt then MtkWdt.petWdt false
  let _ ← Mt7996Mcu.mcuChannelSwitch isQemuVirt 0 ch2 20 false
  let bcn2 := buildBeaconOrProbeResp true bcastMac ssid2 ch2 0 20 false false false bssid0 ByteArray.empty reg
  let ok2 ← Mt7996Mcu.mcuBssInfoUpdate isQemuVirt 0 bssid0 ch2 bcn2 true false (some 0) (some 20) (some false)
  let _ ← Mt7996Mcu.mcuApplyRegPower isQemuVirt 0 reg.toCode
  let atf0 ← Mt7996Mcu.mcuEnableAirtimeFairness isQemuVirt 0 0 16

  -- Band 1: 5 GHz, effBw5, 802.11be, WPA3-SAE + Co-Located 6 GHz RNR (`fralex-next`, full 23 dBm 3T3R SKU)
  if !isQemuVirt then MtkWdt.petWdt false
  let _ ← Mt7996Mcu.mcuDevInfoUpdate isQemuVirt 1 bssid1 true
  if !isQemuVirt then MtkWdt.petWdt false
  let _ ← Mt7996Mcu.mcuChannelSwitch isQemuVirt 1 ch5 effBw5 false
  let bcn5 := buildBeaconOrProbeResp true bcastMac ssidNext ch5 0 effBw5 true true false bssid1 rnr5to6 reg
  let ok5 ← Mt7996Mcu.mcuBssInfoUpdate isQemuVirt 1 bssid1 ch5 bcn5 true false (some 1) (some effBw5) (some true)
  let _ ← Mt7996Mcu.mcuApplyRegPower isQemuVirt 1 reg.toCode
  let atf1 ← Mt7996Mcu.mcuEnableAirtimeFairness isQemuVirt 1 1 16

  -- Band 2: 6 GHz, effBw6, 802.11be, WPA3-SAE + TPE 0xC3 (`fralex-next`, full 23 dBm 3T3R SKU)
  if !isQemuVirt then MtkWdt.petWdt false
  let _ ← Mt7996Mcu.mcuDevInfoUpdate isQemuVirt 2 bssid2 true
  if !isQemuVirt then MtkWdt.petWdt false
  let _ ← Mt7996Mcu.mcuChannelSwitch isQemuVirt 2 ch6 effBw6 true
  let bcn6 := buildBeaconOrProbeResp true bcastMac ssidNext ch6 0 effBw6 true true true bssid2 ByteArray.empty reg
  let ok6 ← Mt7996Mcu.mcuBssInfoUpdate isQemuVirt 2 bssid2 ch6 bcn6 true true (some 2) (some effBw6) (some true)
  let _ ← Mt7996Mcu.mcuApplyRegPower isQemuVirt 2 reg.toCode
  let atf2 ← Mt7996Mcu.mcuEnableAirtimeFairness isQemuVirt 2 2 16
  let atfOk := atf0 && atf1 && atf2
  if !isQemuVirt then MtkWdt.petWdt false

  if !(ok2 && ok5 && ok6) then
    return "AP TRIBAND ERR bss ok2=" ++ (if ok2 then "1" else "0") ++
      " ok5=" ++ (if ok5 then "1" else "0") ++ " ok6=" ++ (if ok6 then "1" else "0")

  Mt7996Mcu.setEhtEnabled true
  Mt7996Mcu.setActiveIs6g true
  Mt7996.setApActive true

  let bss0 : BssRuntime := {
    active := true, bandIdx := 0, bssIdx := 0, ssid := ssid2, bssid := bssid0,
    channel := ch2, bwMhz := 20, ehtEn := false, useSae := false, is6g := false,
    pskBytes := pskB, pmk := pmk2, gtk := gtk2 }
  let bss1 : BssRuntime := {
    active := true, bandIdx := 1, bssIdx := 1, ssid := ssidNext, bssid := bssid1,
    channel := ch5, bwMhz := effBw5, ehtEn := true, useSae := true, is6g := false,
    pskBytes := pskB, gtk := gtk5, igtk := igtk5, saePt := saePtNext, extraIes := rnr5to6 }
  let bss2 : BssRuntime := {
    active := true, bandIdx := 2, bssIdx := 2, ssid := ssidNext, bssid := bssid2,
    channel := ch6, bwMhz := effBw6, ehtEn := true, useSae := true, is6g := true,
    pskBytes := pskB, gtk := gtk6, igtk := igtk6, saePt := saePtNext }

  apStateRef.set {
    active := true
    triBand := true
    bsses := #[bss0, bss1, bss2]
    ssid := ssidNext
    channel := ch6
    bwMhz := effBw6
    ehtEn := true
    sendAddba := true
    useSae := true
    is6g := true
    regDomain := reg
    apMode := curAp.apMode
    atfEnabled := atfOk
    pskBytes := pskB
    pmk := ByteArray.empty
    gtk := gtk6
    igtk := igtk6
    saePt := saePtNext
    seqNum := 1
    nextAid := 1
    stas := #[]
    rxFrames := 0
    txFrames := 0
    bridgedRx := 0
    bridgedTx := 0
  }
  return "AP TRIBAND OK 2g=" ++ ssid2 ++ "@" ++ Nat.repr ch2.toNat ++
    " 5g=" ++ ssidNext ++ "@" ++ Nat.repr ch5.toNat ++ "/" ++ Nat.repr effBw5.toNat ++
    " 6g=" ++ ssidNext ++ "@" ++ Nat.repr ch6.toNat ++ "/" ++ Nat.repr effBw6.toNat ++
    " bw6g=" ++ Nat.repr effBw6.toNat ++ " reg=" ++ regDomainLabel reg

def stopAp (isQemuVirt : Bool) : BaseIO String := do
  let st ← apStateRef.get
  if st.active then
    for i in [:st.stas.size] do
      let oldSta := st.stas[i]!
      let _ ← Mt7996Mcu.mcuStaRecUpdate isQemuVirt oldSta.wlanIdx oldSta.aid oldSta.mac oldSta.bssIdx false (some oldSta.bandIdx)
    let mut any := false
    for bi in [:st.bsses.size] do
      let b := st.bsses[bi]!
      if b.active then
        any := true
        let _ ← Mt7996Mcu.mcuBssInfoUpdate isQemuVirt b.bssIdx b.bssid b.channel ByteArray.empty false b.is6g (some b.bandIdx)
    if !any then
      let _ ← Mt7996Mcu.mcuBssInfoUpdate isQemuVirt 0 apBssid st.channel ByteArray.empty false st.is6g
  Mt7996.setApActive false
  apStateRef.set { st with active := false, triBand := false, bsses := #[{}, {}, {}], stas := #[] }
  return "AP STOP OK"

/-! ## 7b. Autonomous MicroSD Firmware & AP Bundle (`SILOFW01` at `MtkMsdc.lbaWifiBundle`) -/

private def push32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8).push
    ((v >>> 16) &&& 0xFF).toUInt8).push ((v >>> 24) &&& 0xFF).toUInt8

private def rd32LeAt (b : @& ByteArray) (off : Nat) : UInt32 :=
  (byteAt b off).toUInt32 ||| ((byteAt b (off + 1)).toUInt32 <<< 8) |||
  ((byteAt b (off + 2)).toUInt32 <<< 16) ||| ((byteAt b (off + 3)).toUInt32 <<< 24)

private def writeChunkedToSd (isQemuVirt : Bool) (startLba : UInt32) (srcPa : UInt64) (byteLen : UInt32) : BaseIO Bool := do
  let mut rem := byteLen
  let mut curLba := startLba
  let mut curPa := srcPa
  while rem > 0 do
    if !isQemuVirt then MtkWdt.petWdt false
    let chunk : UInt32 := if rem > 262144 then 262144 else rem
    if !(← MtkMsdc.writeBytes isQemuVirt curLba curPa chunk) then
      return false
    let blks : UInt32 := (chunk + 511) / 512
    curLba := curLba + blks
    curPa  := curPa + chunk.toUInt64
    rem    := rem - chunk
  return true

private def readChunkedFromSd (isQemuVirt : Bool) (startLba count : UInt32) (dstPa : UInt64) : BaseIO Bool := do
  let mut rem := count
  let mut curLba := startLba
  let mut curPa := dstPa
  while rem > 0 do
    if !isQemuVirt then MtkWdt.petWdt false
    let chunk : UInt32 := if rem > 512 then 512 else rem
    if !(← MtkMsdc.readBlocks isQemuVirt curLba chunk curPa) then
      return false
    curLba := curLba + chunk
    curPa  := curPa + chunk.toUInt64 * 512
    rem    := rem - chunk
  return true

private def slotLenForBlob (wst : @& Mt7996.Wifi7State) (k : Nat) : UInt32 :=
  match k with
  | 0 => if wst.patchSlot.ready  then wst.patchSlot.len  else 0
  | 1 => if wst.wmSlot.ready     then wst.wmSlot.len     else 0
  | 2 => if wst.waSlot.ready     then wst.waSlot.len     else 0
  | 3 => if wst.dspSlot.ready    then wst.dspSlot.len    else 0
  | 4 => if wst.eepromSlot.ready then wst.eepromSlot.len else 0
  | _ => 0

/-- Clears the `SILOFW01` header block on microSD so autonomous AP boot is disabled. -/
def disablePersistedAutoStart (isQemuVirt : Bool) : BaseIO Bool := do
  let z := ByteArray.mk (Array.replicate 512 0)
  MtkMsdc.writeBlock isQemuVirt MtkMsdc.lbaWifiBundle z

/-- Persists currently staged MT7996 firmware blobs (`slots 0..4`) + autonomous tri-band AP profile
    into the `SILOFW01` partition at `MtkMsdc.lbaWifiBundle` (`LBA 196608`) with SHA-256 readback verification. -/
def persistWifiBundleToSd (isQemuVirt : Bool) (pskOpt : String := "")
    (bw6g : UInt16 := 160) (ch2g : UInt8 := 0) (ch5g : UInt8 := 0)
    (bw5g : UInt16 := 0) (ch6g : UInt8 := 0) : BaseIO String := do
  let wst ← Mt7996.getState
  if !wst.patchSlot.ready || !wst.wmSlot.ready || !wst.waSlot.ready then
    return "AP PERSIST ERR fw_not_staged"
  let apSt ← apStateRef.get
  let pskB := if pskOpt.toUTF8.size >= 8 then pskOpt.toUTF8 else apSt.pskBytes
  if pskB.size < 8 || pskB.size > 63 then
    return "AP PERSIST ERR psk"
  let effBw6 : UInt16 := if bw6g >= 320 then 320 else if bw6g >= 160 then 160 else 80
  let mut hdr := ByteArray.emptyWithCapacity 512
  hdr := appendB hdr "SILOFW01".toUTF8
  hdr := push32Le hdr 1          -- version = 1
  hdr := push32Le hdr (ApMode.packFlags 3 apSt.apMode) -- flags: autoStart(1) | hasFw(2) | apMode[9:8]
  hdr := push16Le hdr effBw6     -- [16..18)
  hdr := (hdr.push ch2g).push ch5g
  hdr := push16Le hdr bw5g       -- [20..22)
  hdr := (hdr.push ch6g).push pskB.size.toUInt8
  for i in [:64] do
    hdr := hdr.push (if i < pskB.size then byteAt pskB i else 0)
  let mut curOff : UInt32 := 1
  let mut totalBytes : UInt32 := 0
  for k in [:5] do
    let bLen := slotLenForBlob wst k
    if bLen == 0 then
      hdr := push32Le hdr 0
      hdr := push32Le hdr 0
      for _ in [:32] do hdr := hdr.push 0
    else
      let nBlks : UInt32 := (bLen + 511) / 512
      if curOff + nBlks > MtkMsdc.wifiBundleMaxBlocks then
        return "AP PERSIST ERR size"
      let basePa := Mt7996.fwSlotBasePa k.toUInt8
      let sha ← Mt7996.sha256PhysMem basePa bLen
      let dstLba := MtkMsdc.lbaWifiBundle + curOff
      if !(← writeChunkedToSd isQemuVirt dstLba basePa bLen) then
        return "AP PERSIST ERR write_blob_" ++ Nat.repr k
      if !isQemuVirt then MtkWdt.petWdt false
      if !(← MtkMsdc.verifySha256 isQemuVirt dstLba bLen sha) then
        return "AP PERSIST ERR verify_blob_" ++ Nat.repr k
      hdr := push32Le hdr curOff
      hdr := push32Le hdr bLen
      hdr := appendB hdr sha
      curOff := curOff + nBlks
      totalBytes := totalBytes + bLen
  let hdrSha := Secp.Sha256.hash hdr -- SHA-256 over hdr[0..288)
  hdr := appendB hdr hdrSha
  while hdr.size < 512 do hdr := hdr.push 0
  if !(← MtkMsdc.writeBlock isQemuVirt MtkMsdc.lbaWifiBundle hdr) then
    return "AP PERSIST ERR write_hdr"
  match ← MtkMsdc.readBlock isQemuVirt MtkMsdc.lbaWifiBundle with
  | none => return "AP PERSIST ERR readback_hdr"
  | some rb =>
    if !bytesEq rb hdr then return "AP PERSIST ERR mismatch_hdr"
  return "AP PERSIST OK lba=" ++ Nat.repr MtkMsdc.lbaWifiBundle.toNat ++
    " bytes=" ++ Nat.repr totalBytes.toNat ++
    " blocks=" ++ Nat.repr curOff.toNat

/-- Checks microSD `MtkMsdc.lbaWifiBundle` (`LBA 196608`) on boot for a valid `SILOFW01` bundle;
    if present, stages & SHA-256-verifies all MT7996 blobs, boots WM+WA+DSP firmware, and launches
    autonomous tri-band Wi-Fi 7 (`fralex-2g` + `fralex-next`). Returns `""` if no bundle is stored. -/
def tryAutoStartFromSd (isQemuVirt : Bool) (dma : @& Hal.BpiDmaArena) (nodeId : UInt32 := 1) : BaseIO String := do
  let some hdr ← MtkMsdc.readBlock isQemuVirt MtkMsdc.lbaWifiBundle | return ""
  if hdr.size != 512 then return ""
  if !bytesEq (sliceB hdr 0 8) "SILOFW01".toUTF8 then return ""
  let ver   := rd32LeAt hdr 8
  let flags := rd32LeAt hdr 12
  if ver != 1 then return "AUTO ERR ver"
  let calcHdrSha := Secp.Sha256.hash (sliceB hdr 0 288)
  if !bytesEq calcHdrSha (sliceB hdr 288 32) then return "AUTO ERR hdr_sha"
  let persistedMode := ApMode.unpackFlags flags
  let curSt ← apStateRef.get
  apStateRef.set { curSt with apMode := persistedMode }
  let bw6g   := rd16Le hdr 16
  let ch2g   := byteAt hdr 18
  let ch5g   := byteAt hdr 19
  let bw5g   := rd16Le hdr 20
  let ch6g   := byteAt hdr 22
  let pskLen := (byteAt hdr 23).toNat
  if (flags &&& 2) != 0 then
    let loadOne (k : Nat) : BaseIO Bool := do
      let off := 88 + k * 40
      let lbaOff := rd32LeAt hdr off
      let bLen   := rd32LeAt hdr (off + 4)
      if bLen == 0 then return true
      let maxLen := Mt7996.fwSlotMaxBytes k.toUInt8
      if lbaOff == 0 || bLen > maxLen then return false
      let nBlks : UInt32 := (bLen + 511) / 512
      if lbaOff + nBlks > MtkMsdc.wifiBundleMaxBlocks then return false
      let basePa := Mt7996.fwSlotBasePa k.toUInt8
      if !(← readChunkedFromSd isQemuVirt (MtkMsdc.lbaWifiBundle + lbaOff) nBlks basePa) then
        return false
      let expSha := sliceB hdr (off + 8) 32
      let stRes ← Mt7996.onFwStaged k.toUInt8 bLen expSha
      return stRes.startsWith "FW OK "
    for k in [:5] do
      if !(← loadOne k) then
        return "AUTO ERR blob_" ++ Nat.repr k
    if !isQemuVirt then MtkWdt.petWdt false
    let bootRes ← Mt7996.bootStagedFw isQemuVirt
    if !bootRes.startsWith "FW BOOT OK" then
      return "AUTO ERR " ++ bootRes
  if (flags &&& 1) != 0 && pskLen >= 8 && pskLen <= 63 then
    let pskStr := (String.fromUTF8? (sliceB hdr 24 pskLen)).getD ""
    if pskStr.toUTF8.size < 8 then return "AUTO ERR psk"
    return ← startTriBandAp isQemuVirt dma pskStr bw6g nodeId ch2g ch5g bw5g ch6g
  return "AUTO FW OK (autostart=0)"

/-- Updates `SILOFW01` header on SD (if present) to persist `mode`, channel, and bandwidth defaults
    without rewriting firmware blobs. -/
def persistApModeHeader (isQemuVirt : Bool) (mode : ApMode) (nodeId : UInt32 := 1) : BaseIO Bool := do
  let some hdr ← MtkMsdc.readBlock isQemuVirt MtkMsdc.lbaWifiBundle | return false
  if hdr.size != 512 || !bytesEq (sliceB hdr 0 8) "SILOFW01".toUTF8 then return false
  let ver := rd32LeAt hdr 8
  if ver != 1 then return false
  let calcSha := Secp.Sha256.hash (sliceB hdr 0 288)
  if !bytesEq calcSha (sliceB hdr 288 32) then return false
  let flags := ApMode.packFlags (rd32LeAt hdr 12) mode
  let (ch2, ch5, bw5, ch6, bw6) := mode.bandDefaults nodeId
  let mut out := ByteArray.emptyWithCapacity 512
  out := appendB out (sliceB hdr 0 12)
  out := push32Le out flags
  out := push16Le out bw6
  out := (out.push ch2).push ch5
  out := push16Le out bw5
  out := (out.push ch6).push (byteAt hdr 23)
  out := appendB out (sliceB hdr 24 264) -- psk[64] + blobTable[200]
  let newSha := Secp.Sha256.hash out
  out := appendB out newSha
  while out.size < 512 do out := out.push 0
  if !(← MtkMsdc.writeBlock isQemuVirt MtkMsdc.lbaWifiBundle out) then return false
  match ← MtkMsdc.readBlock isQemuVirt MtkMsdc.lbaWifiBundle with
  | some rb => return bytesEq rb out
  | none => return false

/-- Applies and persists `AP MODE <range|throughput|auto>` (enabling MT7996 HW DRR Airtime Fairness). -/
def setApMode (isQemuVirt : Bool) (dma : @& Hal.BpiDmaArena) (mode : ApMode)
    (nodeId : UInt32 := 1) : BaseIO String := do
  let st ← apStateRef.get
  let (ch2, ch5, bw5, ch6, bw6) := mode.bandDefaults nodeId
  apStateRef.set { st with apMode := mode }
  let persisted ← persistApModeHeader isQemuVirt mode nodeId
  let mut atfOk := st.atfEnabled
  if st.active && st.triBand && st.pskBytes.size >= 8 then
    let pskStr := (String.fromUTF8? st.pskBytes).getD ""
    let res ← startTriBandAp isQemuVirt dma pskStr bw6 nodeId ch2 ch5 bw5 ch6 st.regDomain
    if !res.startsWith "AP TRIBAND OK" then
      return "AP MODE ERR apply " ++ res
    let stAfter ← apStateRef.get
    atfOk := stAfter.atfEnabled
  else
    let a0 ← Mt7996Mcu.mcuEnableAirtimeFairness isQemuVirt 0 0 16
    let a1 ← Mt7996Mcu.mcuEnableAirtimeFairness isQemuVirt 1 1 16
    let a2 ← Mt7996Mcu.mcuEnableAirtimeFairness isQemuVirt 2 2 16
    atfOk := a0 && a1 && a2
    let st2 ← apStateRef.get
    apStateRef.set { st2 with atfEnabled := atfOk }
  return "AP MODE OK mode=" ++ mode.label ++
    " 2g=20@" ++ Nat.repr ch2.toNat ++
    " 5g=" ++ Nat.repr bw5.toNat ++ "@" ++ Nat.repr ch5.toNat ++
    " 6g=" ++ Nat.repr bw6.toNat ++ "@" ++ Nat.repr ch6.toNat ++
    " atf=" ++ (if atfOk then "1" else "0") ++
    " persisted=" ++ (if persisted then "1" else "0")

private def hexNib (n : UInt8) : Char :=
  let d := (n &&& 0x0F).toNat
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def hexByte (b : UInt8) : String :=
  String.ofList [hexNib (b >>> 4), hexNib b]

private def fmtMac (m : @& ByteArray) : String :=
  if m.size < 6 then "00:00:00:00:00:00"
  else hexByte (byteAt m 0) ++ ":" ++ hexByte (byteAt m 1) ++ ":" ++ hexByte (byteAt m 2) ++ ":" ++
       hexByte (byteAt m 3) ++ ":" ++ hexByte (byteAt m 4) ++ ":" ++ hexByte (byteAt m 5)

private def fmtHex8 (b : @& ByteArray) : String :=
  if b.size < 8 then "0000000000000000"
  else hexByte (byteAt b 0) ++ hexByte (byteAt b 1) ++ hexByte (byteAt b 2) ++ hexByte (byteAt b 3) ++
       hexByte (byteAt b 4) ++ hexByte (byteAt b 5) ++ hexByte (byteAt b 6) ++ hexByte (byteAt b 7)

private def hexU16 (v : UInt16) : String :=
  hexByte (v >>> 8).toUInt8 ++ hexByte (v &&& 0xFF).toUInt8

def statusJson : BaseIO String := do
  let st ← apStateRef.get
  let staCnt := authorizedStaCount st.stas
  let mcuSt ← Mt7996Mcu.getStats
  let ethTxFull ← MtkEth.getTxFullWaits
  let ethRxMax ← MtkEth.getRxMaxBurst
  let (ulFree, ulZc, ulMinFree) ← MtkEth.getUlPoolStats
  let heapLive ← Hal.heapLive
  let heapPeak ← Hal.heapPeak
  let bandsStr : String := Id.run do
    let mut parts : List String := []
    if st.bsses.size > 0 && st.bsses[0]!.active then parts := parts ++ ["2g"]
    if st.bsses.size > 1 && st.bsses[1]!.active then parts := parts ++ ["5g"]
    if st.bsses.size > 2 && st.bsses[2]!.active then parts := parts ++ ["6g"]
    if parts.isEmpty then
      return (if st.is6g then "6g" else if st.channel >= 36 then "5g" else "2g")
    return String.intercalate "+" parts
  let curBssid : ByteArray :=
    if st.bsses.size > 2 && st.bsses[2]!.active then st.bsses[2]!.bssid
    else if st.bsses.size > 1 && st.bsses[1]!.active then st.bsses[1]!.bssid
    else if st.bsses.size > 0 && st.bsses[0]!.active then st.bsses[0]!.bssid
    else apBssid
  let triChanJson : String :=
    if st.triBand && st.bsses.size >= 3 then
      ",\"ch2g\":" ++ Nat.repr st.bsses[0]!.channel.toNat ++
      ",\"ch5g\":" ++ Nat.repr st.bsses[1]!.channel.toNat ++
      ",\"bw5g\":" ++ Nat.repr st.bsses[1]!.bwMhz.toNat ++
      ",\"ch6g\":" ++ Nat.repr st.bsses[2]!.channel.toNat
    else ""
  let stasInfo : String := Id.run do
    let mut parts : List String := []
    for i in [:st.stas.size] do
      let s := st.stas[i]!
      if s.authorized then
        let c := s.caps
        parts := parts ++ [
          "w" ++ Nat.repr s.wlanIdx.toNat ++
          ":b" ++ Nat.repr s.bandIdx.toNat ++ "/" ++ Nat.repr s.bssIdx.toNat ++
          ":" ++ fmtMac s.mac ++
          ":ba" ++ (if s.baTxOk then "1" else "0") ++
          ":ht" ++ (if c.hasHt then "1" else "0") ++
          ":vht" ++ (if c.hasVht then "1" else "0") ++
          ":he" ++ (if c.hasHe then "1" else "0") ++
          ":eht" ++ (if c.hasEht then "1" else "0") ++
          ":bw" ++ (if c.ehtBw320 then "320" else if c.heBw160 then "160" else if c.heBw80 then "80" else if c.ht40 then "40" else "20") ++
          ":nss" ++ Nat.repr c.maxNss.toNat]
    return String.intercalate "," parts
  return "{\"active\":" ++ (if st.active then "true" else "false") ++
    ",\"triband\":" ++ (if st.triBand then "true" else "false") ++
    ",\"bands\":\"" ++ bandsStr ++ "\"" ++
    ",\"ssid\":\"" ++ st.ssid ++
    "\",\"channel\":" ++ Nat.repr st.channel.toNat ++
    ",\"bw\":" ++ Nat.repr st.bwMhz.toNat ++
    triChanJson ++
    ",\"mode\":\"" ++ (if st.ehtEn then "be" else "ax") ++ "\"" ++
    ",\"band\":\"" ++ (if st.is6g then "6g" else if st.channel >= 36 then "5g" else "2g") ++ "\"" ++
    ",\"reg\":\"" ++ regDomainLabel st.regDomain ++ "\"" ++
    ",\"ap_mode\":\"" ++ st.apMode.label ++ "\"" ++
    ",\"atf\":" ++ (if st.atfEnabled then "true" else "false") ++
    ",\"sec\":\"" ++ (if st.useSae then "sae" else "wpa2") ++ "\"" ++
    ",\"bssid\":\"" ++ fmtMac curBssid ++ "\"" ++
    ",\"sta_count\":" ++ Nat.repr staCnt ++
    ",\"stas_info\":\"" ++ stasInfo ++ "\"" ++
    ",\"rx_frames\":" ++ Nat.repr st.rxFrames.toNat ++
    ",\"tx_frames\":" ++ Nat.repr st.txFrames.toNat ++
    ",\"probes\":" ++ Nat.repr st.probes.toNat ++
    ",\"auths\":" ++ Nat.repr st.auths.toNat ++
    ",\"assocs\":" ++ Nat.repr st.assocs.toNat ++
    ",\"eapol2\":" ++ Nat.repr st.eapol2.toNat ++
    ",\"eapol3\":" ++ Nat.repr st.eapol3.toNat ++
    ",\"eapol4\":" ++ Nat.repr st.eapol4.toNat ++
    ",\"eapol_fail\":" ++ Nat.repr st.eapolFail.toNat ++
    ",\"m2_ki\":\"0x" ++ hexU16 st.lastM2Ki ++ "\"" ++
    ",\"ba_tx\":" ++ Nat.repr st.baTx.toNat ++
    ",\"ba_rx\":" ++ Nat.repr st.baRx.toNat ++
    ",\"act_rx\":" ++ Nat.repr st.actRx.toNat ++
    ",\"delba_rx\":" ++ Nat.repr st.delbaRx.toNat ++
    ",\"addba_tx\":" ++ Nat.repr st.addbaSentCnt.toNat ++
    ",\"sae_commit\":" ++ Nat.repr st.saeCommitCnt.toNat ++
    ",\"sae_confirm\":" ++ Nat.repr st.saeConfirmCnt.toNat ++
    ",\"sae_fail\":" ++ Nat.repr st.saeFailCnt.toNat ++
    ",\"addba_win\":" ++ Nat.repr st.lastAddbaWin.toNat ++
    ",\"rx_mgmt_mask\":\"0x" ++ hexU16 st.rxMgmtMask ++ "\"" ++
    ",\"rx_mgmt_any\":\"0x" ++ hexU16 st.rxMgmtAnyMask ++ "\"" ++
    ",\"last_act_raw\":\"" ++ st.lastActRaw ++ "\"" ++
    ",\"assoc_ies\":\"" ++ st.assocIesHex ++ "\"" ++
    ",\"other_log\":\"" ++ st.otherLog ++ "\"" ++
    ",\"last_act_cat\":" ++ Nat.repr st.lastActCat.toNat ++
    ",\"last_act_code\":" ++ Nat.repr st.lastActCode.toNat ++
    ",\"last_act_status\":" ++ Nat.repr st.lastActStatus.toNat ++
    ",\"to_me\":" ++ Nat.repr st.toMe.toNat ++
    ",\"last_tome_fc\":\"0x" ++ hexByte st.lastTomeFc ++ "\"" ++
    ",\"last_tome_len\":" ++ Nat.repr st.lastTomeLen.toNat ++
    ",\"rx_data_hdr\":\"" ++ fmtHex8 st.rxDataHdr ++ "\"" ++
    ",\"last_rx_fc\":\"0x" ++ hexByte st.lastRxFc ++ "\"" ++
    ",\"last_sa\":\"" ++ fmtMac st.lastSa ++ "\"" ++
    ",\"bridged_rx\":" ++ Nat.repr st.bridgedRx.toNat ++
    ",\"bridged_tx\":" ++ Nat.repr st.bridgedTx.toNat ++
    ",\"br_rx_ip4\":" ++ Nat.repr st.brRxIp4.toNat ++
    ",\"br_tx_ucast\":" ++ Nat.repr st.brTxUcast.toNat ++
    ",\"last_br_rx_et\":\"0x" ++ hexU16 st.lastBrRxEt ++ "\"" ++
    ",\"last_br_tx_et\":\"0x" ++ hexU16 st.lastBrTxEt ++ "\"" ++
    ",\"dl_free\":" ++ Nat.repr mcuSt.dlFreeCount.toNat ++
    ",\"dl_zc\":" ++ Nat.repr mcuSt.dlZcCount.toNat ++
    ",\"dl_copy\":" ++ Nat.repr mcuSt.dlCopyCount.toNat ++
    ",\"dl_min_free\":" ++ Nat.repr mcuSt.dlMinFree.toNat ++
    ",\"dl_q\":" ++ Nat.repr mcuSt.dlQCount.toNat ++
    ",\"dl_q_max\":" ++ Nat.repr mcuSt.dlQMax.toNat ++
    ",\"dl_aqm_drops\":" ++ Nat.repr mcuSt.dlAqmDrops.toNat ++
    ",\"rx2_max\":" ++ Nat.repr mcuSt.rx2MaxBurst.toNat ++
    ",\"eth_rx_max\":" ++ Nat.repr ethRxMax.toNat ++
    ",\"tx_kick\":" ++ Nat.repr mcuSt.txKickThresh.toNat ++
    ",\"tx_coal_us\":" ++ Nat.repr mcuSt.txCoalesceUs.toNat ++
    ",\"ul_free\":" ++ Nat.repr ulFree.toNat ++
    ",\"ul_zc\":" ++ Nat.repr ulZc.toNat ++
    ",\"ul_min_free\":" ++ Nat.repr ulMinFree.toNat ++
    ",\"eth_tx_full\":" ++ Nat.repr ethTxFull.toNat ++
    ",\"heap_live\":" ++ Nat.repr heapLive.toNat ++
    ",\"heap_peak\":" ++ Nat.repr heapPeak.toNat ++ "}\n"

private structure RxBandAcc where
  pkts     : UInt64 := 0
  payB     : UInt64 := 0
  wireB    : UInt64 := 0
  totalDat : UInt64 := 0
  batch    : UInt32 := 0
  lastIdx  : UInt32 := 0
  deriving Inhabited

/-- Polls one band RX frame and updates pure-scalar `RxBandAcc` (6 scalar fields -> unboxed 0 allocs). -/
private def benchRxHandleFrame (udpPort : UInt16) (isBand2 : Bool)
    (framePa : UInt64) (frameLen descIdx : UInt32) (isHdrTrans : Bool)
    (acc : RxBandAcc) : BaseIO RxBandAcc := do
  let mut nPkts := acc.pkts
  let mut nPayB := acc.payB
  let mut nWireB := acc.wireB
  let mut nTot := acc.totalDat
  if isHdrTrans then
    nTot := nTot + 1
    if udpPort == 0 then
      nPkts := nPkts + 1
      nWireB := nWireB + frameLen.toUInt64
      nPayB := nPayB + (if frameLen > 42 then (frameLen - 42).toUInt64 else 0)
    else if frameLen >= 42 then
      let dstP ← (MutByteSlice.fromRawAddr framePa frameLen).getU16BE 36
      if dstP == udpPort then
        nPkts := nPkts + 1
        nWireB := nWireB + frameLen.toUInt64
        nPayB := nPayB + (frameLen - 42).toUInt64
  else if frameLen >= 42 then
    let fc0 ← Hal.rd8 framePa
    let fc1 ← Hal.rd8 (framePa + 1)
    if ((fc0 >>> 2) &&& 0x03) == 2 && (fc1 &&& 0x03) == 0x01 then
      let isQos := (fc0 &&& 0x80) != 0
      let isHtc := (fc1 &&& 0x80) != 0
      let hdrLen : UInt32 := 24 + (if isQos then 2 else 0) + (if isHtc then 4 else 0)
      if frameLen >= hdrLen + 8 then
        let b0 ← Hal.rd8 (framePa + hdrLen.toUInt64)
        let b1 ← Hal.rd8 (framePa + hdrLen.toUInt64 + 1)
        let b2 ← Hal.rd8 (framePa + hdrLen.toUInt64 + 2)
        let llcOff : UInt32 :=
          if b0 == 0xAA && b1 == 0xAA && b2 == 0x03 then hdrLen
          else if frameLen >= hdrLen + 16 then hdrLen + 8
          else 0
        if llcOff > 0 && frameLen >= llcOff + 8 then
          nTot := nTot + 1
          let payOff := llcOff + 8
          let payLen := frameLen - payOff
          if udpPort == 0 then
            nPkts := nPkts + 1
            nWireB := nWireB + (14 + payLen).toUInt64
            nPayB := nPayB + (if payLen > 28 then (payLen - 28).toUInt64 else 0)
          else if payLen >= 28 then
            let dstP ← (MutByteSlice.fromRawAddr framePa frameLen).getU16BE (payOff + 22)
            if dstP == udpPort then
              nPkts := nPkts + 1
              nWireB := nWireB + (14 + payLen).toUInt64
              nPayB := nPayB + (payLen - 28).toUInt64
  Mt7996Mcu.rxReleasePaOnRing isBand2 descIdx
  let nextBatch := acc.batch + 1
  if nextBatch >= 32 then
    Mt7996Mcu.rxFlushCrxOnRing isBand2 descIdx
    return { pkts := nPkts, payB := nPayB, wireB := nWireB, totalDat := nTot, batch := 0, lastIdx := descIdx }
  else
    return { pkts := nPkts, payB := nPayB, wireB := nWireB, totalDat := nTot, batch := nextBatch, lastIdx := descIdx }

/-- Pure-air Wi-Fi 7 UL sink (`STA -> BPI-R4 MT7996 RX4+RX5`) without Ethernet forwarding.
    Counts UDP frames matching `udpPort` (or all data frames if `udpPort == 0`) on both `HDR_TRANS` and raw 802.11. -/
def benchRxZeroCopy (isQemuVirt : Bool) (durationMs : UInt64) (udpPort : UInt16) : BaseIO String := do
  let st ← apStateRef.get
  if !st.active then return "AP BENCH RX ERR inactive"
  if isQemuVirt then
    return "AP BENCH RX OK ms=" ++ Nat.repr durationMs.toNat ++ " port=" ++ Nat.repr udpPort.toNat ++ " pkts=1000 pay_bytes=1472000 wire_bytes=1514000 mbps=1000 pay_mbps=972"
  let pollBand0 := st.triBand || !st.is6g
  let pollBand2 := st.triBand || st.is6g
  let startMs ← Hal.timeMs
  let endMs := startMs + durationMs
  let mut pkts : UInt64 := 0
  let mut payB : UInt64 := 0
  let mut wireB : UInt64 := 0
  let mut totalDat : UInt64 := 0
  let mut b0 : UInt32 := 0
  let mut b2 : UInt32 := 0
  let mut last0 : UInt32 := 0
  let mut last2 : UInt32 := 0
  let mut outer : UInt32 := 0
  let mut running : Bool := true
  while running do
    let mut gotAny := false
    if pollBand0 then
      match ← Mt7996Mcu.rxWifi80211PaOnBand 0 with
      | none =>
        if b0 > 0 then
          Mt7996Mcu.rxFlushCrxOnRing false last0
          b0 := 0
      | some (framePa, frameLen, descIdx, _, isHdrTrans) =>
        gotAny := true
        let r ← benchRxHandleFrame udpPort false framePa frameLen descIdx isHdrTrans
          { pkts := pkts, payB := payB, wireB := wireB, totalDat := totalDat, batch := b0, lastIdx := last0 }
        pkts := r.pkts; payB := r.payB; wireB := r.wireB; totalDat := r.totalDat; b0 := r.batch; last0 := r.lastIdx
    if pollBand2 then
      match ← Mt7996Mcu.rxWifi80211PaOnBand 2 with
      | none =>
        if b2 > 0 then
          Mt7996Mcu.rxFlushCrxOnRing true last2
          b2 := 0
      | some (framePa, frameLen, descIdx, _, isHdrTrans) =>
        gotAny := true
        let r ← benchRxHandleFrame udpPort true framePa frameLen descIdx isHdrTrans
          { pkts := pkts, payB := payB, wireB := wireB, totalDat := totalDat, batch := b2, lastIdx := last2 }
        pkts := r.pkts; payB := r.payB; wireB := r.wireB; totalDat := r.totalDat; b2 := r.batch; last2 := r.lastIdx
    outer := outer + 1
    if (!gotAny && (outer &&& 0x7F) == 0) || (gotAny && (outer &&& 0x3FF) == 0) then
      MtkWdt.petWdt false
      if (← Hal.timeMs) >= endMs then
        if b0 > 0 then Mt7996Mcu.rxFlushCrxOnRing false last0
        if b2 > 0 then Mt7996Mcu.rxFlushCrxOnRing true last2
        running := false
  let elMs := (← Hal.timeMs) - startMs
  let denom := if elMs == 0 then 1 else elMs
  let wireMbps := (wireB * 8) / (denom * 1000)
  let payMbps  := (payB * 8) / (denom * 1000)
  return "AP BENCH RX OK ms=" ++ Nat.repr elMs.toNat ++
    " port=" ++ Nat.repr udpPort.toNat ++
    " pkts=" ++ Nat.repr pkts.toNat ++
    " pay_bytes=" ++ Nat.repr payB.toNat ++
    " wire_bytes=" ++ Nat.repr wireB.toNat ++
    " mbps=" ++ Nat.repr wireMbps.toNat ++
    " pay_mbps=" ++ Nat.repr payMbps.toNat ++
    " total_dat=" ++ Nat.repr totalDat.toNat

/-- Pure-air Wi-Fi 7 DL blaster (`BPI-R4 MT7996 -> first authorized STA`) using pre-built 802.3 frames. -/
def benchTxZeroCopy (isQemuVirt : Bool) (frames : @& Array ByteArray) (durationMs : UInt64) : BaseIO String := do
  let st ← apStateRef.get
  if !st.active then return "AP BENCH TX ERR inactive"
  let mut targetOpt : Option StaEntry := none
  if frames.size > 0 && frames[0]!.size >= 6 then
    let dstMac := sliceB frames[0]! 0 6
    for i in [:st.stas.size] do
      let s := st.stas[i]!
      if s.authorized && targetOpt.isNone && bytesEq s.mac dstMac then
        targetOpt := some s
  if targetOpt.isNone then
    for i in [:st.stas.size] do
      let s := st.stas[i]!
      if s.authorized && targetOpt.isNone then
        targetOpt := some s
  let some targetSta := targetOpt | return "AP BENCH TX ERR no_sta"
  let wlanIdx := targetSta.wlanIdx
  let (elMs, pkts, wireB, okD, errD) ← Mt7996Mcu.benchWifiTxZeroCopy isQemuVirt wlanIdx frames durationMs
    (some targetSta.bandIdx) (some targetSta.bssIdx)
  let denom := if elMs == 0 then 1 else elMs
  let payLen : UInt64 := if frames.size > 0 && frames[0]!.size > 42 then (frames[0]!.size - 42).toUInt64 else 1472
  let wireMbps := (wireB * 8) / (denom * 1000)
  let payMbps  := (pkts * payLen * 8) / (denom * 1000)
  return "AP BENCH TX OK wlan=" ++ Nat.repr wlanIdx.toNat ++
    " ports=" ++ Nat.repr frames.size ++
    " ms=" ++ Nat.repr elMs.toNat ++
    " pkts=" ++ Nat.repr pkts.toNat ++
    " wire_bytes=" ++ Nat.repr wireB.toNat ++
    " mbps=" ++ Nat.repr wireMbps.toNat ++
    " pay_mbps=" ++ Nat.repr payMbps.toNat ++
    " txf_ok=" ++ Nat.repr okD.toNat ++
    " txf_err=" ++ Nat.repr errD.toNat

/-! ## 8. Self-Test: Crypto Vectors + Probe/Auth/Assoc + EAPOL M1-M4 + 802.11↔802.3 Bridge -/

private def buildClientMgmt (fc0 : UInt8) (staMac : @& ByteArray) (body : @& ByteArray) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity (24 + body.size)
  f := (f.push fc0).push 0x00
  f := push16Le f 0
  for i in [:6] do f := f.push (byteAt apBssid i)
  for i in [:6] do f := f.push (byteAt staMac i)
  for i in [:6] do f := f.push (byteAt apBssid i)
  f := push16Le f 0
  for i in [:body.size] do f := f.push (byteAt body i)
  return f

private def buildClientDataToDs (staMac dstMac : @& ByteArray) (ethType : UInt16)
    (payload : @& ByteArray) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity (32 + payload.size)
  f := (f.push 0x08).push 0x01 -- Data, ToDS=1
  f := push16Le f 0
  for i in [:6] do f := f.push (byteAt apBssid i)
  for i in [:6] do f := f.push (byteAt staMac i)
  for i in [:6] do f := f.push (byteAt dstMac i)
  f := push16Le f 0
  f := appendB f (ByteArray.mk #[0xAA, 0xAA, 0x03, 0x00, 0x00, 0x00])
  f := push16Be f ethType
  for i in [:payload.size] do f := f.push (byteAt payload i)
  return f

private def selfTestWifiApWpa2AndBridge (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) : BaseIO Bool := do
  -- 1. FIPS 180-4 SHA-1("abc") vector
  let s1 := sha1 "abc".toUTF8
  let sha1Ok := s1.size == 20 &&
    byteAt s1 0 == 0xA9 && byteAt s1 1 == 0x99 && byteAt s1 2 == 0x3E && byteAt s1 3 == 0x36 &&
    byteAt s1 19 == 0x9D

  -- 2. RFC 6070 PBKDF2-HMAC-SHA1("password", "salt", c=1) -> 0c60c80f961f0e71...
  let pb1 := pbkdf2Sha1 "password".toUTF8 "salt".toUTF8 1
  let pbkdfOk := pb1.size == 32 &&
    byteAt pb1 0 == 0x0C && byteAt pb1 1 == 0x60 && byteAt pb1 2 == 0xC8 && byteAt pb1 3 == 0x0F

  -- 3. RFC 3394 Section 4.1 AES-128 Key Wrap test vector (1FA68B0A...71D2CFE5)
  let mut rfcKek := ByteArray.emptyWithCapacity 16
  let mut rfcKd  := ByteArray.emptyWithCapacity 16
  for i in [:16] do
    rfcKek := rfcKek.push i.toUInt8
    rfcKd  := rfcKd.push (i * 0x11).toUInt8
  let kw := aesKeyWrap rfcKek rfcKd
  let kwOk := kw.size == 24 &&
    byteAt kw 0 == 0x1F && byteAt kw 1 == 0xA6 && byteAt kw 2 == 0x8B && byteAt kw 3 == 0x0A &&
    byteAt kw 23 == 0xE5

  -- 3b. RFC 4493 AES-128-CMAC test vectors (K = 2b7e151628aed2a6abf7158809cf4f3c)
  let cmacKey := ByteArray.mk #[0x2B, 0x7E, 0x15, 0x16, 0x28, 0xAE, 0xD2, 0xA6, 0xAB, 0xF7, 0x15, 0x88, 0x09, 0xCF, 0x4F, 0x3C]
  let cmac0 := aes128Cmac cmacKey ByteArray.empty
  let cmac0Exp := ByteArray.mk #[0xBB, 0x1D, 0x69, 0x29, 0xE9, 0x59, 0x37, 0x28, 0x7F, 0xA3, 0x7D, 0x12, 0x9B, 0x75, 0x67, 0x46]
  let cmac16Msg := ByteArray.mk #[0x6B, 0xC1, 0xBE, 0xE2, 0x2E, 0x40, 0x9F, 0x96, 0xE9, 0x3D, 0x7E, 0x11, 0x73, 0x93, 0x17, 0x2A]
  let cmac16 := aes128Cmac cmacKey cmac16Msg
  let cmac16Exp := ByteArray.mk #[0x07, 0x0A, 0x16, 0xB4, 0x6B, 0x4D, 0x41, 0x44, 0xF7, 0x9B, 0xDD, 0x9D, 0xD0, 0x4A, 0x28, 0x7C]
  let cmacOk := bytesEq cmac0 cmac0Exp && bytesEq cmac16 cmac16Exp

  -- 4. Start AP + full Probe -> Auth -> Assoc -> EAPOL M1/M2/M3/M4 handshake in QEMU loopback
  let _ ← MtkEth.initHardware true ethWin dma
  Mt7996Mcu.resetQemuQueues
  let startResp ← startAp true dma "fralex-next" "testpass1234" 6
  let startOk := startResp == "AP START OK ssid=fralex-next ch=6 bssid=02:51:10:b4:00:02"
  let staMac := ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x01]

  -- Probe Request -> Probe Response
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0x40 staMac (ByteArray.mk #[0x00, 0x00]))
  pollWifiAndBridge true ethWin dma
  let probeOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size > 48 && byteAt f 0 == 0x50
    | none => false

  -- Open Auth Request -> Auth Response
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0xB0 staMac (ByteArray.mk #[0x00, 0x00, 0x01, 0x00, 0x00, 0x00]))
  pollWifiAndBridge true ethWin dma
  let authOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size >= 30 && byteAt f 0 == 0xB0 && byteAt f 26 == 0x02 && byteAt f 28 == 0x00
    | none => false

  -- Assoc Request -> Assoc Response + EAPOL-Key M1
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0x00 staMac (ByteArray.mk #[0x11, 0x04, 0x0A, 0x00]))
  pollWifiAndBridge true ethWin dma
  let assocOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size >= 30 && byteAt f 0 == 0x10 && byteAt f 26 == 0x00
    | none => false
  let m1Frame? ← Mt7996Mcu.popQemuTxFrame
  let anonce := match m1Frame? with
    | some f => sliceB f (32 + 17) 32
    | none => ByteArray.empty
  let m1Ok := anonce.size == 32 && (match m1Frame? with | some f => rd16Be f 30 == 0x888E | none => false)

  -- STA derives PTK and sends valid EAPOL-Key M2 -> AP replies with M3
  let stNow ← getStatus
  let snonce := Secp.Sha256.hash "sta-snonce-test".toUTF8
  let ptk := prf384 stNow.pmk apBssid staMac anonce snonce
  let kck := sliceB ptk 0 16
  let m2Body := buildEapolKeyBody 0x010A 1 snonce buildRsnIe (some kck)
  Mt7996Mcu.injectQemuRxFrame (buildClientDataToDs staMac apBssid 0x888E m2Body)
  pollWifiAndBridge true ethWin dma
  let m3Ok := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size > 120 && rd16Be f 30 == 0x888E && rd16Be f (32 + 5) == 0x13CA
    | none => false

  -- STA sends valid EAPOL-Key M4 -> AP installs PTK+GTK and authorizes STA!
  let mut zero32 := ByteArray.emptyWithCapacity 32
  for _ in [:32] do zero32 := zero32.push 0
  let m4Body := buildEapolKeyBody 0x030A 2 zero32 ByteArray.empty (some kck)
  Mt7996Mcu.injectQemuRxFrame (buildClientDataToDs staMac apBssid 0x888E m4Body)
  pollWifiAndBridge true ethWin dma
  let stAuthed ← getStatus
  let m4Ok := authorizedStaCount stAuthed.stas == 1 && (← Mt7996Mcu.getStats).keyInstalls >= 2
  let _ ← Mt7996Mcu.popQemuTxFrame -- drain TX ADDBA Request queued right after M4

  -- 4b. Client ADDBA_REQ (0xD0, cat=3, act=0, dlg=7, tid=0, win=64, ssn=42) -> AP ADDBA_RESP (33B, status=0, win=64)
  --     followed by Client ADDBA_RESP (0xD0, cat=3, act=1, status=0, win=64)
  let baParam64 : UInt16 := (0x0003 : UInt16) ||| ((64 : UInt16) <<< 6) -- A-MSDU=1, Policy=1, tid=0, win=64
  let addbaReqBody :=
    push16Le (push16Le (push16Le (ByteArray.mk #[0x03, 0x00, 0x07]) baParam64) 0) ((42 : UInt16) <<< 4)
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0xD0 staMac addbaReqBody)
  pollWifiAndBridge true ethWin dma
  let addbaRespReplyOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f =>
      f.size == 33 && byteAt f 0 == 0xD0 && byteAt f 24 == 0x03 && byteAt f 25 == 0x01 &&
      byteAt f 26 == 0x07 && rd16Le f 27 == 0 && ((rd16Le f 29 >>> 6) &&& 0x3FF) == 64
    | none => false
  let stBaRx ← getStatus
  let addbaRespBody :=
    push16Le (push16Le (push16Le (ByteArray.mk #[0x03, 0x01, 0x01]) 0) baParam64) 0
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0xD0 staMac addbaRespBody)
  pollWifiAndBridge true ethWin dma
  let stBaDone ← getStatus
  let baActionOk := addbaRespReplyOk && stBaRx.actRx >= 1 && stBaRx.baRx >= 1 &&
    stBaDone.stas.size >= 1 && stBaDone.stas[0]!.baTxOk

  -- 5. Transparent 802.11 <-> 802.3 Bridge round-trip
  let lanPeer := ByteArray.mk #[0x11, 0x22, 0x33, 0x44, 0x55, 0x66]
  let samplePay := ByteArray.mk #[0x45, 0x00, 0x00, 0x14, 0xCA, 0xFE, 0xBA, 0xBE]
  let txBefore := (← MtkEth.getState).txPackets
  Mt7996Mcu.injectQemuRxFrame (buildClientDataToDs staMac lanPeer 0x0800 samplePay)
  pollWifiAndBridge true ethWin dma
  let wifiToEthOk := (← getStatus).bridgedRx == 1 && (← MtkEth.getState).txPackets == txBefore + 1

  -- Unrelated LAN multicast (e.g., IPv4 mDNS 01:00:5e:00:00:fb) must be dropped by bridge filter
  let mut ethMcast := ByteArray.emptyWithCapacity 22
  for b in #[0x01, 0x00, 0x5E, 0x00, 0x00, 0xFB] do ethMcast := ethMcast.push b
  for i in [:6] do ethMcast := ethMcast.push (byteAt lanPeer i)
  ethMcast := push16Be ethMcast 0x0800
  for i in [:samplePay.size] do ethMcast := ethMcast.push (byteAt samplePay i)
  let _ ← bridgeEthToWifi true ethMcast
  let mcastFilteredOk := (← getStatus).bridgedTx == 0

  let mut ethToSta := ByteArray.emptyWithCapacity (14 + samplePay.size)
  for i in [:6] do ethToSta := ethToSta.push (byteAt staMac i)
  for i in [:6] do ethToSta := ethToSta.push (byteAt lanPeer i)
  ethToSta := push16Be ethToSta 0x0800
  for i in [:samplePay.size] do ethToSta := ethToSta.push (byteAt samplePay i)
  let _ ← bridgeEthToWifi true ethToSta
  let stBr ← getStatus
  let ethToWifiOk := mcastFilteredOk && match ← Mt7996Mcu.popQemuTxFrame with
    | some f =>
      f.size == 34 + samplePay.size &&
      byteAt f 0 == 0x88 && byteAt f 1 == 0x42 &&
      rd16Be f 32 == 0x0800 && stBr.bridgedTx == 1 && stBr.brTxUcast == 1 && stBr.brRxIp4 == 1
    | none => false

  let _ ← stopAp true
  Mt7996Mcu.resetQemuQueues
  return sha1Ok && pbkdfOk && kwOk && cmacOk && startOk && probeOk && authOk && assocOk &&
    m1Ok && m3Ok && m4Ok && baActionOk && wifiToEthOk && ethToWifiOk

private def selfTestWifiApSaeAndTriBand (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) : BaseIO Bool := do
  let mut zero32 := ByteArray.emptyWithCapacity 32
  for _ in [:32] do zero32 := zero32.push 0
  let baParam64 : UInt16 := (0x0003 : UInt16) ||| ((64 : UInt16) <<< 6)
  let addbaReqBody :=
    push16Le (push16Le (push16Le (ByteArray.mk #[0x03, 0x00, 0x07]) baParam64) 0) ((42 : UInt16) <<< 4)
  let addbaRespBody :=
    push16Le (push16Le (push16Le (ByteArray.mk #[0x03, 0x01, 0x01]) 0) baParam64) 0

  -- 6. End-to-end WPA3-SAE (H2E) + PMF (802.11w) handshake + PMF-protected ADDBA in QEMU loopback
  let saeStartResp ← startAp true dma "fralex-next" "testpass1234" 100 160 true true true
  let saeStartOk := saeStartResp == "AP START OK ssid=fralex-next ch=100 bssid=02:51:10:b4:00:02"
  let staMac2 := ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x01]
  -- Verify stale cached PMKSA reconnect (Open auth -> Assoc without SAE) gets status=0 then Assoc status=53 (INVALID_PMKID)
  let mut openAuthBody := ByteArray.emptyWithCapacity 6
  openAuthBody := push16Le openAuthBody 0
  openAuthBody := push16Le openAuthBody 1
  openAuthBody := push16Le openAuthBody 0
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0xB0 staMac2 openAuthBody)
  pollWifiAndBridge true ethWin dma
  let openAuthOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size == 30 && byteAt f 0 == 0xB0 && rd16Le f 24 == 0 && rd16Le f 26 == 2 && rd16Le f 28 == 0
    | none => false
  let mut staleAssocBody := ByteArray.emptyWithCapacity 6
  staleAssocBody := push16Le staleAssocBody 0x0011
  staleAssocBody := push16Le staleAssocBody 100
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0x00 staMac2 staleAssocBody)
  pollWifiAndBridge true ethWin dma
  let staleAssocRejOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size >= 30 && byteAt f 0 == 0x10 && rd16Le f 26 == 53
    | none => false
  let stPreSae ← getStatus
  apStateRef.set { stPreSae with saeFailCnt := 0 }
  let saeStartOk := saeStartOk && openAuthOk && staleAssocRejOk
  let staPt := Wpa3Sae.derivePtP256 "fralex-next".toUTF8 "testpass1234".toUTF8
  let staPwe := Wpa3Sae.derivePweH2e staPt apBssid staMac2
  let (staRand, staScalar, staEx, staEy) := Wpa3Sae.generateCommit staPwe
    (Secp.Sha256.hash "sta-sae-r".toUTF8) (Secp.Sha256.hash "sta-sae-m".toUTF8)
  -- STA sends SAE H2E Commit (authAlg=3, authSeq=1, status=126, group=19, scalar, elemX, elemY)
  let mut saeCommitBody := ByteArray.emptyWithCapacity 104
  saeCommitBody := push16Le saeCommitBody 3
  saeCommitBody := push16Le saeCommitBody 1
  saeCommitBody := push16Le saeCommitBody 126
  saeCommitBody := push16Le saeCommitBody 19
  saeCommitBody := appendB saeCommitBody (Wpa3Sae.u256ToBeBytes staScalar)
  saeCommitBody := appendB saeCommitBody (Wpa3Sae.u256ToBeBytes staEx)
  saeCommitBody := appendB saeCommitBody (Wpa3Sae.u256ToBeBytes staEy)
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0xB0 staMac2 saeCommitBody)
  pollWifiAndBridge true ethWin dma
  let apCommit? ← Mt7996Mcu.popQemuTxFrame
  let (saeCommitOk, staKck, staPmk, staPmkid, apScalar, apEx, apEy) := match apCommit? with
    | some f =>
      if f.size >= 128 && byteAt f 0 == 0xB0 && rd16Le f 24 == 3 && rd16Le f 26 == 1 &&
         rd16Le f 28 == 126 && rd16Le f 30 == 19 then
        let aS := Wpa3Sae.u256FromBeBytes f 32
        let aX := Wpa3Sae.u256FromBeBytes f 64
        let aY := Wpa3Sae.u256FromBeBytes f 96
        match Wpa3Sae.processPeerCommit staPwe staRand staScalar aS aX aY with
        | some (kck, pmk, pmkid) => (true, kck, pmk, pmkid, aS, aX, aY)
        | none => (false, ByteArray.empty, ByteArray.empty, ByteArray.empty, Wpa3Sae.u256Zero, Wpa3Sae.u256Zero, Wpa3Sae.u256Zero)
      else (false, ByteArray.empty, ByteArray.empty, ByteArray.empty, Wpa3Sae.u256Zero, Wpa3Sae.u256Zero, Wpa3Sae.u256Zero)
    | none => (false, ByteArray.empty, ByteArray.empty, ByteArray.empty, Wpa3Sae.u256Zero, Wpa3Sae.u256Zero, Wpa3Sae.u256Zero)

  -- STA sends SAE Confirm -> AP verifies & replies SAE Confirm
  let staConf := Wpa3Sae.computeConfirm staKck 1 staScalar staEx staEy apScalar apEx apEy
  let mut saeConfBody := ByteArray.emptyWithCapacity 40
  saeConfBody := push16Le saeConfBody 3
  saeConfBody := push16Le saeConfBody 2
  saeConfBody := push16Le saeConfBody 0
  saeConfBody := push16Le saeConfBody 1
  saeConfBody := appendB saeConfBody staConf
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0xB0 staMac2 saeConfBody)
  pollWifiAndBridge true ethWin dma
  let saeConfirmOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f =>
      if f.size >= 64 && byteAt f 0 == 0xB0 && rd16Le f 24 == 3 && rd16Le f 26 == 2 && rd16Le f 28 == 0 then
        let apSc := rd16Le f 30
        let apConf := sliceB f 32 32
        let expApConf := Wpa3Sae.computeConfirm staKck apSc apScalar apEx apEy staScalar staEx staEy
        bytesEq apConf expApConf
      else false
    | none => false

  -- STA sends AssocReq -> AP replies AssocResp + SAE M1 (keyInfo=0x0088 + PMKID KDE)
  Mt7996Mcu.injectQemuRxFrame (buildClientMgmt 0x00 staMac2 (ByteArray.mk #[0x11, 0x04, 0x0A, 0x00]))
  pollWifiAndBridge true ethWin dma
  let saeAssocOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size >= 30 && byteAt f 0 == 0x10 && rd16Le f 26 == 0
    | none => false
  let saeM1? ← Mt7996Mcu.popQemuTxFrame
  let (saeM1Ok, saeAnonce) := match saeM1? with
    | some f =>
      let ok1 := f.size >= 32 + 99 + 22 && rd16Be f 30 == 0x888E && rd16Be f (32 + 5) == 0x0088 &&
        bytesEq (sliceB f (32 + 99 + 6) 16) staPmkid
      (ok1, sliceB f (32 + 17) 32)
    | none => (false, ByteArray.empty)

  -- STA derives SHA-256 PTK and sends M2 (keyInfo=0x0108, HMAC-SHA256 MIC) -> AP replies M3 (0x13C8)
  let saeSnonce := Secp.Sha256.hash "sta-sae-snonce".toUTF8
  let saePtk := Wpa3Sae.derivePtkSha256 staPmk apBssid staMac2 saeAnonce saeSnonce
  let saeKck := sliceB saePtk 0 16
  let saeM2Body := buildEapolKeyBody 0x0108 1 saeSnonce buildRsnIeSae (some saeKck) true
  Mt7996Mcu.injectQemuRxFrame (buildClientDataToDs staMac2 apBssid 0x888E saeM2Body)
  pollWifiAndBridge true ethWin dma
  let saeM3Ok := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size > 160 && rd16Be f 30 == 0x888E && rd16Be f (32 + 5) == 0x13C8
    | none => false

  -- STA sends M4 (keyInfo=0x0308, HMAC-SHA256 MIC) -> AP installs PTK+GTK+IGTK, sets pmf=true, sends PMF ADDBA_REQ (fc1=0x40)
  let keysBefore := (← Mt7996Mcu.getStats).keyInstalls
  let saeM4Body := buildEapolKeyBody 0x0308 2 zero32 ByteArray.empty (some saeKck) true
  Mt7996Mcu.injectQemuRxFrame (buildClientDataToDs staMac2 apBssid 0x888E saeM4Body)
  pollWifiAndBridge true ethWin dma
  let stSaeAuth ← getStatus
  let saeAddbaReqOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size == 33 && byteAt f 0 == 0xD0 && byteAt f 1 == 0x40 && byteAt f 24 == 0x03 && byteAt f 25 == 0x00
    | none => false
  let saeM4Ok := authorizedStaCount stSaeAuth.stas == 1 && stSaeAuth.stas[0]!.pmf &&
    (← Mt7996Mcu.getStats).keyInstalls >= keysBefore + 3 && saeAddbaReqOk

  -- STA sends PMF-protected ADDBA_REQ (fc1=0x40) -> AP replies PMF-protected ADDBA_RESP (fc1=0x40)
  let mut pmfAddbaReq := buildClientMgmt 0xD0 staMac2 addbaReqBody
  pmfAddbaReq := pmfAddbaReq.set! 1 0x40
  Mt7996Mcu.injectQemuRxFrame pmfAddbaReq
  pollWifiAndBridge true ethWin dma
  let saeAddbaRespOk := match ← Mt7996Mcu.popQemuTxFrame with
    | some f => f.size == 33 && byteAt f 0 == 0xD0 && byteAt f 1 == 0x40 && byteAt f 24 == 0x03 && byteAt f 25 == 0x01
    | none => false
  let mut pmfAddbaResp := buildClientMgmt 0xD0 staMac2 addbaRespBody
  pmfAddbaResp := pmfAddbaResp.set! 1 0x40
  Mt7996Mcu.injectQemuRxFrame pmfAddbaResp
  pollWifiAndBridge true ethWin dma
  let stSaeFinal ← getStatus
  let saeOk := saeStartOk && saeCommitOk && saeConfirmOk && saeAssocOk && saeM1Ok &&
    saeM3Ok && saeM4Ok && saeAddbaRespOk && stSaeFinal.saeCommitCnt == 1 &&
    stSaeFinal.saeConfirmCnt == 1 && stSaeFinal.saeFailCnt == 0 && stSaeFinal.lastAddbaWin == 64

  let _ ← stopAp true
  Mt7996Mcu.resetQemuQueues

  -- 7. Verify 6 GHz Beacon IEs (HE 6G Cap 0xFF 0x03 0x3B, EHT Cap 0xFF 21 0x6C w/ 320MHz+3SS MCS 0-13,
  --    EHT Op 0xFF 9 0x6A ctrl=0x04 ccfs0=47 ccfs1=31, NO HT/VHT/DS Param)
  let bcn6g := buildBeaconOrProbeResp true bcastMac "fralex-6g" 37 0 320 true true true
  let mut pos6g : Nat := 36
  let mut hasHe6gCap := false
  let mut hasEhtCap6g := false
  let mut hasEhtOp320 := false
  let mut hasForbiddenHtVht := false
  for _ in [:32] do
    if pos6g + 2 > bcn6g.size then break
    let tag := byteAt bcn6g pos6g
    let len := (byteAt bcn6g (pos6g + 1)).toNat
    if pos6g + 2 + len > bcn6g.size then break
    if tag == 0x2D || tag == 0x3D || tag == 0xBF || tag == 0xC0 || tag == 0x03 then
      hasForbiddenHtVht := true
    if tag == 0xFF && len == 3 && byteAt bcn6g (pos6g + 2) == 0x3B then
      hasHe6gCap := true
    if tag == 0xFF && len == 21 && byteAt bcn6g (pos6g + 2) == 0x6C then
      let phy0 := byteAt bcn6g (pos6g + 5) -- ext(1)+mac(2)+phy[0]
      let mcsOk :=
        byteAt bcn6g (pos6g + 16) == 0x33 && -- 80MHz MCS 12-13 3SS
        byteAt bcn6g (pos6g + 19) == 0x33 && -- 160MHz MCS 12-13 3SS
        byteAt bcn6g (pos6g + 22) == 0x33    -- 320MHz MCS 12-13 3SS
      hasEhtCap6g := (phy0 &&& 0x02) != 0 && mcsOk
    if tag == 0xFF && len == 9 && byteAt bcn6g (pos6g + 2) == 0x6A then
      hasEhtOp320 :=
        byteAt bcn6g (pos6g + 8) == 0x04 &&  -- control: 320 MHz
        byteAt bcn6g (pos6g + 9) == 47 &&    -- CCFS0: primary 160 MHz center for Ch 37
        byteAt bcn6g (pos6g + 10) == 31      -- CCFS1: 320-1 center for Ch 37
    pos6g := pos6g + 2 + len
  let bcn6gOk := hasHe6gCap && hasEhtCap6g && hasEhtOp320 && !hasForbiddenHtVht

  -- 8. Verify RNR IE (tag 0xC9), Basic MLE IE (ext 0x6B), and concurrent tri-band beacons
  let bssid6gRef := defaultTriBandProfile.bss6g.bssid
  let rnr160 := buildRnr6gIe bssid6gRef 37 160
  let rnr320 := buildRnr6gIe bssid6gRef 37 320
  let rnrOk := rnr160.size == 18 && byteAt rnr160 0 == 0xC9 && byteAt rnr160 1 == 16 &&
    byteAt rnr160 4 == 134 && byteAt rnr160 5 == 37 &&
    bytesEq (sliceB rnr160 7 6) bssid6gRef &&
    byteAt rnr160 15 == 0x00 && byteAt rnr160 16 == 0x01 &&
    byteAt rnr320 4 == 137

  let mle0 := buildBasicMleIe defaultMldMac 0
  let mle1 := buildBasicMleIe defaultMldMac 1
  let mleOk := mle0.size == 18 && mle1.size == 18 &&
    byteAt mle0 0 == 0xFF && byteAt mle0 2 == 0x6B &&
    byteAt mle1 0 == 0xFF && byteAt mle1 2 == 0x6B &&
    bytesEq (sliceB mle0 6 6) defaultMldMac &&
    bytesEq (sliceB mle1 6 6) defaultMldMac &&
    byteAt mle0 12 == 0 && byteAt mle1 12 == 1

  let (tb2g, tb5g, tb6g) := buildTriBandBeacons defaultTriBandProfile 0
  let scanIe (bcn : @& ByteArray) : (Bool × Bool × Bool × Bool × Bool × Option UInt8) := Id.run do
    let mut p : Nat := 36
    let mut hasRnr := false
    let mut hasTpe := false
    let mut hasHe6 := false
    let mut hasMle := false
    let mut hasSae := false
    let mut linkId? : Option UInt8 := none
    for _ in [:48] do
      if p + 2 > bcn.size then break
      let tag := byteAt bcn p
      let len := (byteAt bcn (p + 1)).toNat
      if p + 2 + len > bcn.size then break
      if tag == 0xC9 then hasRnr := true
      if tag == 0xC3 then hasTpe := true
      if tag == 0x30 && len == 26 then hasSae := true
      if tag == 0xFF && len >= 1 && byteAt bcn (p + 2) == 0x3B then hasHe6 := true
      if tag == 0xFF && len >= 11 && byteAt bcn (p + 2) == 0x6B then
        hasMle := true
        linkId? := some (byteAt bcn (p + 12))
      p := p + 2 + len
    return (hasRnr, hasTpe, hasHe6, hasMle, hasSae, linkId?)
  let (rnr2, tpe2, he6_2, mle2, sae2, _) := scanIe tb2g
  let (rnr5, _, _, mle5, sae5, lid5) := scanIe tb5g
  let (_, tpe6, he6_6, mle6, sae6, lid6) := scanIe tb6g
  let tbOk := !bytesEq tb2g tb5g && !bytesEq tb5g tb6g && !bytesEq tb2g tb6g &&
    !rnr2 && !tpe2 && !he6_2 && !mle2 && !sae2 &&
    rnr5 && mle5 && sae5 && lid5 == some 0 &&
    tpe6 && he6_6 && mle6 && sae6 && lid6 == some 1

  -- 9. Verify concurrent tri-band runtime (2.4G WPA2 STA on :00 + 6G SAE STA on :02 + stopAp cleanup)
  let _ ← stopAp true
  Mt7996Mcu.resetQemuQueues
  let tbStartRes ← startTriBandAp true dma "12345678" 160
  let tbSt0 ← apStateRef.get
  let bssid0 := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x00]
  let bssid2 := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x02]
  let tbSta2g := ByteArray.mk #[0xAA, 0x11, 0x22, 0x33, 0x44, 0x01]
  let tbSta6g := ByteArray.mk #[0xAA, 0x11, 0x22, 0x33, 0x44, 0x02]
  -- Auth + Assoc on 2.4 GHz BSS 0 (WPA2-PSK)
  let mut tbAuth2g := ByteArray.emptyWithCapacity 30
  tbAuth2g := (tbAuth2g.push 0xB0).push 0x00
  tbAuth2g := push16Le tbAuth2g 0
  tbAuth2g := appendB tbAuth2g bssid0
  tbAuth2g := appendB tbAuth2g tbSta2g
  tbAuth2g := appendB tbAuth2g bssid0
  tbAuth2g := push16Le tbAuth2g 0x0010
  tbAuth2g := push16Le tbAuth2g 0
  tbAuth2g := push16Le tbAuth2g 1
  tbAuth2g := push16Le tbAuth2g 0
  Mt7996Mcu.injectQemuRxFrame tbAuth2g
  pollWifiAndBridge true ethWin dma
  let _ ← Mt7996Mcu.popQemuTxFrame
  let mut tbAssoc2g := ByteArray.emptyWithCapacity 28
  tbAssoc2g := (tbAssoc2g.push 0x00).push 0x00
  tbAssoc2g := push16Le tbAssoc2g 0
  tbAssoc2g := appendB tbAssoc2g bssid0
  tbAssoc2g := appendB tbAssoc2g tbSta2g
  tbAssoc2g := appendB tbAssoc2g bssid0
  tbAssoc2g := push16Le tbAssoc2g 0x0020
  tbAssoc2g := push16Le tbAssoc2g 0x0431
  tbAssoc2g := push16Le tbAssoc2g 100
  Mt7996Mcu.injectQemuRxFrame tbAssoc2g
  pollWifiAndBridge true ethWin dma
  let _ ← Mt7996Mcu.popQemuTxFrame
  let _ ← Mt7996Mcu.popQemuTxFrame
  -- SAE Commit on 6 GHz BSS 2 (WPA3-SAE)
  let tbPt6 := tbSt0.bsses[2]!.saePt
  let tbPwe6 := Wpa3Sae.derivePweH2e tbPt6 bssid2 tbSta6g
  let (_, tbSc6, tbEx6, tbEy6) := Wpa3Sae.generateCommit tbPwe6 (ByteArray.mk (Array.replicate 32 0x22)) (ByteArray.mk (Array.replicate 32 0x33))
  let mut tbCommit6 := ByteArray.emptyWithCapacity 128
  tbCommit6 := (tbCommit6.push 0xB0).push 0x00
  tbCommit6 := push16Le tbCommit6 0
  tbCommit6 := appendB tbCommit6 bssid2
  tbCommit6 := appendB tbCommit6 tbSta6g
  tbCommit6 := appendB tbCommit6 bssid2
  tbCommit6 := push16Le tbCommit6 0x0030
  tbCommit6 := push16Le tbCommit6 3
  tbCommit6 := push16Le tbCommit6 1
  tbCommit6 := push16Le tbCommit6 126
  tbCommit6 := push16Le tbCommit6 19
  tbCommit6 := appendB tbCommit6 (Wpa3Sae.u256ToBeBytes tbSc6)
  tbCommit6 := appendB tbCommit6 (Wpa3Sae.u256ToBeBytes tbEx6)
  tbCommit6 := appendB tbCommit6 (Wpa3Sae.u256ToBeBytes tbEy6)
  Mt7996Mcu.injectQemuRxFrame tbCommit6
  pollWifiAndBridge true ethWin dma
  let _ ← Mt7996Mcu.popQemuTxFrame
  let tbSt1 ← apStateRef.get
  let s2g? := (findStaIdx tbSt1.stas tbSta2g).map (fun i => tbSt1.stas[i]!)
  let s6g? := (findStaIdx tbSt1.stas tbSta6g).map (fun i => tbSt1.stas[i]!)
  let tbJson ← statusJson
  let _ ← stopAp true
  let tbStAfter ← apStateRef.get
  let hasSubstr (hay needle : String) : Bool := Id.run do
    let hb := hay.toUTF8
    let nb := needle.toUTF8
    if nb.size == 0 || nb.size > hb.size then return false
    for i in [:(hb.size - nb.size + 1)] do
      let mut eq := true
      for j in [:nb.size] do
        if hb.get! (i + j) != nb.get! j then
          eq := false
          break
      if eq then return true
    return false
  let tbRunOk := tbStartRes.startsWith "AP TRIBAND OK" &&
    tbSt0.triBand && tbSt0.bsses.size == 3 &&
    tbSt0.bsses[0]!.active && tbSt0.bsses[1]!.active && tbSt0.bsses[2]!.active &&
    isAnyApBssid bssid0 && isAnyApBssid bssid2 &&
    (match s2g? with | some e => e.bandIdx == 0 && e.bssIdx == 0 | none => false) &&
    (match s6g? with | some e => e.bandIdx == 2 && e.bssIdx == 2 && e.saeState >= 1 | none => false) &&
    !tbStAfter.active && !tbStAfter.triBand && tbStAfter.stas.size == 0 &&
    hasSubstr tbJson "\"triband\":true" && hasSubstr tbJson "\"bands\":\"2g+5g+6g\""
  Mt7996Mcu.resetQemuQueues

  -- Verify parseAssocStaCaps + computeStaSuppMode on real Wi-Fi 6 (non-EHT) 2.4 GHz iPhone AssocReq IEs
  let sampleWifi6Assoc := appendB (ByteArray.mk (Array.replicate 28 0)) (ByteArray.mk #[
    0x2D, 0x1A, 0x2D, 0x40, 0x1B, 0xFF, 0xFF, 0x00, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0xFF, 0x1C, 0x23, 0x01, 0x08, 0x08, 0x18, 0x00, 0x80, 0x20, 0x30, 0x02, 0x00, 0x0D, 0x00, 0x9F, 0x08, 0x00, 0x00, 0x00, 0xF5, 0xFF, 0xF5, 0xFF, 0x39, 0x1C, 0xC7, 0x71, 0x1C, 0x07
  ])
  let parsedW6 := parseAssocStaCaps sampleWifi6Assoc 28 false
  let supp2g := Mt7996Mcu.computeStaSuppMode false false false parsedW6
  let supp5g := Mt7996Mcu.computeStaSuppMode false true true parsedW6
  let colocRnr := buildColocatedRnr6gIe bssid2 37 160
  let staCapsOk := parsedW6.hasHt && !parsedW6.hasVht && parsedW6.hasHe && !parsedW6.hasEht &&
    parsedW6.maxNss == 2 && parsedW6.heMcs80 == 0xFFF5 && !parsedW6.sgi40 && parsedW6.sgi20 && parsedW6.ldpc &&
    !parsedW6.vhtSuBfee && parsedW6.vhtBfeeSts == 0 &&
    parsedW6.heSuBfee && parsedW6.heBfeeSts80 == 3 && parsedW6.heBfeeSts160 == 0 &&
    !parsedW6.ehtSuBfee && parsedW6.ehtPhyCap.size == 0 &&
    supp2g == 0x17 && (supp2g &&& 0x20) == 0 &&
    supp5g == 0x1E && (supp5g &&& 0x20) == 0 &&
    colocRnr.size == 15 && byteAt colocRnr 0 == 0xC9 && byteAt colocRnr 3 == 9 && byteAt colocRnr 13 == 0x52 &&
    tbSt0.bsses[0]!.ssid == "fralex-2g" && tbSt0.bsses[1]!.ssid == "fralex-next" && tbSt0.bsses[2]!.ssid == "fralex-next" &&
    tbSt0.bsses[1]!.useSae && tbSt0.bsses[1]!.ehtEn && tbSt0.bsses[1]!.bwMhz == 160

  -- 9b. Verify Wi-Fi 7 (VHT+HE+EHT) AssocReq SU Beamformee parsing + mcuStaRecUpdate + default bw6g=320/reg=.us
  let sampleWifi7Assoc := appendB (ByteArray.mk (Array.replicate 28 0)) (ByteArray.mk #[
    -- HT Cap (0x2D, len 26): LDPC+HT40+SGI20+SGI40+TxSTBC, 2SS
    0x2D, 0x1A, 0xEF, 0x01, 0x17, 0xFF, 0xFF, 0x00, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    -- VHT Cap (0xBF, len 12): 0x038279F6 = SU_BFER|SU_BFEE|BFEE_STS=3|SND_DIM=2|160MHz|LDPC, 2SS RX MCS
    0xBF, 0x0C, 0xF6, 0x79, 0x82, 0x03, 0xFA, 0xFF, 0x00, 0x00, 0xFA, 0xFF, 0x00, 0x00,
    -- HE Cap (0xFF, len 26, ext 0x23): phy0=0x0C (160MHz), phy1=0x20 (LDPC), phy4=0x6D (SU_BFEE|STS<=80=3|STS>80=3), phy5=0x52
    0xFF, 0x1A, 0x23, 0x01, 0x08, 0x08, 0x18, 0x00, 0x80,
      0x0C, 0x20, 0x4E, 0x92, 0x6D, 0x52, 0x25, 0xD4, 0x11, 0x8C, 0x00,
      0xFA, 0xFF, 0xFA, 0xFF, 0xFA, 0xFF, 0xFA, 0xFF,
    -- EHT Cap (0xFF, len 16, ext 0x6C): mac=0x0000, phy0=0x62 (320MHz|SU_BFER|SU_BFEE), phy1..7, mcs0=0x22
    0xFF, 0x10, 0x6C, 0x00, 0x00,
      0x62, 0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE, 0x01,
      0x22, 0x22, 0x22, 0x22
  ])
  let parsedW7 := parseAssocStaCaps sampleWifi7Assoc 28 true
  let staMacW7 := ByteArray.mk #[0xAA, 0x77, 0x66, 0x55, 0x44, 0x33]
  let tbDefRes ← startTriBandAp true dma "12345678"
  let tbDefSt ← apStateRef.get
  let staRecW7Ok ← Mt7996Mcu.mcuStaRecUpdate true 2 2 staMacW7 1 true (some 1) parsedW7
  let regEuRes ← applyRegDomain true .eu false
  let regEuSt ← apStateRef.get
  let _ ← stopAp true
  Mt7996Mcu.resetQemuQueues
  let bfW7Ok :=
    parsedW7.hasHt && parsedW7.hasVht && parsedW7.hasHe && parsedW7.hasEht &&
    parsedW7.heBw160 && parsedW7.ehtBw320 && parsedW7.maxNss == 2 &&
    parsedW7.vhtSuBfee && parsedW7.vhtBfeeSts == 3 &&
    parsedW7.heSuBfee && parsedW7.heBfeeSts80 == 3 && parsedW7.heBfeeSts160 == 3 &&
    parsedW7.ehtSuBfee && parsedW7.ehtPhyCap.size == 8 &&
    bytesEq parsedW7.ehtPhyCap (ByteArray.mk #[0x62, 0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE]) &&
    staRecW7Ok &&
    tbDefRes.startsWith "AP TRIBAND OK" && tbDefSt.bwMhz == 320 && tbDefSt.regDomain == .us &&
    regEuRes.startsWith "AP REG OK reg=EU" && regEuSt.regDomain == .eu

  -- 10. Verify per-node non-overlapping RF plan + SILOFW01 microSD persist & autonomous boot roundtrip
  let (n1c2, n1c5, n1bw5, n1c6) := defaultTriBandChannelsForNode 1
  let (n2c2, n2c5, n2bw5, n2c6) := defaultTriBandChannelsForNode 2
  let n1b2 := apBssidForNodeBand 1 2
  let n2b2 := apBssidForNodeBand 2 2
  MtkMsdc.resetSimStore
  let persistRes ← persistWifiBundleToSd true "12345678" 160
  let _ ← stopAp true
  let autoRes2 ← tryAutoStartFromSd true dma 2
  let autoSt2 ← apStateRef.get
  let modeAutoOk :=
    ApMode.unpackFlags (ApMode.packFlags 3 .auto) == .auto &&
    ApMode.unpackFlags (ApMode.packFlags 3 .range) == .range &&
    ApMode.unpackFlags (ApMode.packFlags 3 .throughput) == .throughput &&
    ApMode.auto.bandDefaults 1 == (1, 149, 80, 37, 160) &&
    ApMode.range.bandDefaults 1 == (1, 149, 40, 37, 80) &&
    ApMode.throughput.bandDefaults 1 == (1, 36, 160, 37, 320) &&
    -- One idle low-RSSI sticky client MUST NOT downgrade AP-wide RTS
    activeTrafficWeightedRtsThresh [(true, 0), (false, 100000)] == 2347 &&
    activeTrafficWeightedRtsThresh [(true, 60000), (false, 40000)] == 512
  let modeRes ← setApMode true dma .throughput 1
  let modeSt ← apStateRef.get
  let modeJson ← statusJson
  let hasAsciiSub (hay needle : String) : Bool := Id.run do
    let hb := hay.toUTF8
    let nb := needle.toUTF8
    if nb.size == 0 then return true
    if nb.size > hb.size then return false
    for i in [:hb.size - nb.size + 1] do
      let mut ok := true
      for j in [:nb.size] do
        if byteAt hb (i + j) != byteAt nb j then
          ok := false
          break
      if ok then return true
    return false
  let modeSetOk :=
    modeRes.startsWith "AP MODE OK mode=throughput" &&
    modeSt.apMode == .throughput &&
    modeSt.atfEnabled &&
    hasAsciiSub modeJson "\"ap_mode\":\"throughput\"" &&
    hasAsciiSub modeJson "\"atf\":true"
  let _ ← disablePersistedAutoStart true
  let autoOffRes ← tryAutoStartFromSd true dma 2
  let _ ← stopAp true
  MtkMsdc.resetSimStore
  Mt7996Mcu.resetQemuQueues
  let autoBootOk :=
    n1c2 == 1 && n1c5 == 36 && n1bw5 == 160 && n1c6 == 37 &&
    n2c2 == 11 && n2c5 == 149 && n2bw5 == 80 && n2c6 == 69 &&
    !bytesEq n1b2 n2b2 && isAnyApBssid n1b2 && isAnyApBssid n2b2 &&
    byteAt n1b2 4 == 0x00 && byteAt n1b2 5 == 0x12 &&
    byteAt n2b2 4 == 0x01 && byteAt n2b2 5 == 0x12 &&
    persistRes.startsWith "AP PERSIST OK" &&
    autoRes2.startsWith "AP TRIBAND OK" &&
    autoSt2.active && autoSt2.triBand &&
    autoSt2.bsses[0]!.channel == 11 &&
    autoSt2.bsses[1]!.channel == 149 && autoSt2.bsses[1]!.bwMhz == 80 &&
    autoSt2.bsses[2]!.channel == 69 && autoSt2.bsses[2]!.bwMhz == 160 &&
    bytesEq autoSt2.bsses[2]!.bssid n2b2 &&
    autoOffRes == ""

  return saeOk && bcn6gOk && rnrOk && mleOk && tbOk && tbRunOk && staCapsOk && bfW7Ok && modeAutoOk && modeSetOk && autoBootOk

def selfTestWifiAp (scratchBase : UInt64) : BaseIO Bool := do
  let ethWin := Hal.mintMtkEthWin ()
  let dma := Hal.mintBpiDmaArena ()
  let ok1 ← selfTestWifiApWpa2AndBridge ethWin dma
  let ok2 ← selfTestWifiApSaeAndTriBand ethWin dma
  let ok := ok1 && ok2
  Console.puts scratchBase "BPI-R4 WifiAp     : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end WifiAp

end SiloEl2
