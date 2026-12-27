import SiloPlatform.Types
import SiloEl2.Console

/-! # SiloEl2.AeadKdf — Pure-Lean RFC 5869 HKDF-SHA256 & RFC 8439 ChaCha20-Poly1305 AEAD

Verified pure-Lean cryptographic primitives using `@[secret]` / `@* SecretBuffer` key
handling and constant-time tag verification (`CT.isZero64`), validated against:
  - RFC 5869 Appendix A.1, A.2, A.3 (HKDF-SHA256)
  - RFC 8439 Section 2.3.2 (ChaCha20 block function)
  - RFC 8439 Section 2.4.2 (ChaCha20 encryption)
  - RFC 8439 Section 2.5.2 (Poly1305 MAC)
  - RFC 8439 Section 2.8.2 (AEAD_CHACHA20_POLY1305 seal & open)

All `@[secret]` kernels use strictly fixed-width `USize`/`UInt32`/`UInt64` loops,
bit-shifts/masks (zero `udiv`/`urem`, zero `Nat`, zero `lean_dec_ref_cold`, zero
volatile ops inside `@[secret]`), with `@* SecretBuffer` lifecycle & explicit
`SecretBuffer.wipe` handled at wrapper boundaries.
-/

namespace SiloEl2

namespace AeadKdf

/-! ## 1. SecretBuffer Utilities -/

@[secret]
private partial def fillSecLoopU (sb : @* SecretBuffer) (off : @pub USize) (v : @pub UInt8) (rem : @pub USize) :
    @* SecretBuffer :=
  if rem == 0 then sb
  else fillSecLoopU (SecretBuffer.uset sb off v) (off + 1) v (rem - 1)

def secretBufFill (n : Nat) (v : UInt8) : @* SecretBuffer :=
  fillSecLoopU (SecretBuffer.alloc n.toUSize) 0 v n.toUSize

@[secret]
private partial def copySecToSecLoopU (src : @& SecretBuffer) (srcOff : @pub USize)
    (dst : @* SecretBuffer) (dstOff rem : @pub USize) : @* SecretBuffer :=
  if rem == 0 then dst
  else
    let b := SecretBuffer.uget src srcOff
    copySecToSecLoopU src (srcOff + 1) (SecretBuffer.uset dst dstOff b) (dstOff + 1) (rem - 1)

def copySecRange (src : @& SecretBuffer) (srcOff : Nat)
    (dst : @* SecretBuffer) (dstOff n : Nat) : @* SecretBuffer :=
  copySecToSecLoopU src srcOff.toUSize dst dstOff.toUSize n.toUSize

@[secret]
def secretBufSetByte (sb : @* SecretBuffer) (off : @pub USize) (v : @pub UInt8) : @* SecretBuffer :=
  SecretBuffer.uset sb off v

private def copyBytesToSecAtLoop (ba : @& ByteArray) (srcOff : Nat)
    (dst : @* SecretBuffer) (dstOff : USize) : Nat → @* SecretBuffer
  | 0 => dst
  | rem + 1 =>
    copyBytesToSecAtLoop ba (srcOff + 1) (secretBufSetByte dst dstOff (ba.get! srcOff)) (dstOff + 1) rem

def copyBytesToSecAt (ba : @& ByteArray) (srcOff : Nat)
    (dst : @* SecretBuffer) (dstOff n : Nat) : @* SecretBuffer :=
  copyBytesToSecAtLoop ba srcOff dst dstOff.toUSize n

def secretBufOfBytes (ba : @& ByteArray) : @* SecretBuffer :=
  copyBytesToSecAtLoop ba 0 (SecretBuffer.alloc ba.size.toUSize) 0 ba.size

@[inline] private def readU32Be (b : @& ByteArray) (off : Nat) : UInt32 :=
  ((b.get! off).toUInt32 <<< 24) |||
  ((b.get! (off + 1)).toUInt32 <<< 16) |||
  ((b.get! (off + 2)).toUInt32 <<< 8) |||
  (b.get! (off + 3)).toUInt32

@[inline] private def readU32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

@[inline] private def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

@[inline] private def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32Le (pushU32Le b v.toUInt32) (v >>> 32).toUInt32

@[inline] private def pushU32Be (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

@[inline, secret] private def readU32BeSec (sb : @& SecretBuffer) (off : @pub USize) : UInt32 :=
  ((SecretBuffer.uget sb off).toUInt32 <<< 24) |||
  ((SecretBuffer.uget sb (off + 1)).toUInt32 <<< 16) |||
  ((SecretBuffer.uget sb (off + 2)).toUInt32 <<< 8) |||
  (SecretBuffer.uget sb (off + 3)).toUInt32

@[inline, secret] private def readU32LeSec (sb : @& SecretBuffer) (off : @pub USize) : UInt32 :=
  (SecretBuffer.uget sb off).toUInt32 |||
  ((SecretBuffer.uget sb (off + 1)).toUInt32 <<< 8) |||
  ((SecretBuffer.uget sb (off + 2)).toUInt32 <<< 16) |||
  ((SecretBuffer.uget sb (off + 3)).toUInt32 <<< 24)

@[inline, secret] private def writeU32BeSec (sb : @* SecretBuffer) (off : @pub USize) (v : UInt32) : @* SecretBuffer :=
  let sb := SecretBuffer.uset sb off (v >>> 24).toUInt8
  let sb := SecretBuffer.uset sb (off + 1) (v >>> 16).toUInt8
  let sb := SecretBuffer.uset sb (off + 2) (v >>> 8).toUInt8
  SecretBuffer.uset sb (off + 3) v.toUInt8

@[inline, secret] private def writeU32LeSec (sb : @* SecretBuffer) (off : @pub USize) (v : UInt32) : @* SecretBuffer :=
  let sb := SecretBuffer.uset sb off v.toUInt8
  let sb := SecretBuffer.uset sb (off + 1) (v >>> 8).toUInt8
  let sb := SecretBuffer.uset sb (off + 2) (v >>> 16).toUInt8
  SecretBuffer.uset sb (off + 3) (v >>> 24).toUInt8

/-! ## 2. FIPS 180-4 SHA-256 & RFC 2104 HMAC-SHA256 (SecretBuffer + ByteArray) -/

@[secret]
private def sha256KSec (i : @pub UInt32) : UInt32 :=
  match i with
  | 0  => 0x428a2f98 | 1  => 0x71374491 | 2  => 0xb5c0fbcf | 3  => 0xe9b5dba5
  | 4  => 0x3956c25b | 5  => 0x59f111f1 | 6  => 0x923f82a4 | 7  => 0xab1c5ed5
  | 8  => 0xd807aa98 | 9  => 0x12835b01 | 10 => 0x243185be | 11 => 0x550c7dc3
  | 12 => 0x72be5d74 | 13 => 0x80deb1fe | 14 => 0x9bdc06a7 | 15 => 0xc19bf174
  | 16 => 0xe49b69c1 | 17 => 0xefbe4786 | 18 => 0x0fc19dc6 | 19 => 0x240ca1cc
  | 20 => 0x2de92c6f | 21 => 0x4a7484aa | 22 => 0x5cb0a9dc | 23 => 0x76f988da
  | 24 => 0x983e5152 | 25 => 0xa831c66d | 26 => 0xb00327c8 | 27 => 0xbf597fc7
  | 28 => 0xc6e00bf3 | 29 => 0xd5a79147 | 30 => 0x06ca6351 | 31 => 0x14292967
  | 32 => 0x27b70a85 | 33 => 0x2e1b2138 | 34 => 0x4d2c6dfc | 35 => 0x53380d13
  | 36 => 0x650a7354 | 37 => 0x766a0abb | 38 => 0x81c2c92e | 39 => 0x92722c85
  | 40 => 0xa2bfe8a1 | 41 => 0xa81a664b | 42 => 0xc24b8b70 | 43 => 0xc76c51a3
  | 44 => 0xd192e819 | 45 => 0xd6990624 | 46 => 0xf40e3585 | 47 => 0x106aa070
  | 48 => 0x19a4c116 | 49 => 0x1e376c08 | 50 => 0x2748774c | 51 => 0x34b0bcb5
  | 52 => 0x391c0cb3 | 53 => 0x4ed8aa4a | 54 => 0x5b9cca4f | 55 => 0x682e6ff3
  | 56 => 0x748f82ee | 57 => 0x78a5636f | 58 => 0x84c87814 | 59 => 0x8cc70208
  | 60 => 0x90befffa | 61 => 0xa4506ceb | 62 => 0xbef9a3f7 | _  => 0xc67178f2

private def sha256K (i : Nat) : UInt32 :=
  match i with
  | 0  => 0x428a2f98 | 1  => 0x71374491 | 2  => 0xb5c0fbcf | 3  => 0xe9b5dba5
  | 4  => 0x3956c25b | 5  => 0x59f111f1 | 6  => 0x923f82a4 | 7  => 0xab1c5ed5
  | 8  => 0xd807aa98 | 9  => 0x12835b01 | 10 => 0x243185be | 11 => 0x550c7dc3
  | 12 => 0x72be5d74 | 13 => 0x80deb1fe | 14 => 0x9bdc06a7 | 15 => 0xc19bf174
  | 16 => 0xe49b69c1 | 17 => 0xefbe4786 | 18 => 0x0fc19dc6 | 19 => 0x240ca1cc
  | 20 => 0x2de92c6f | 21 => 0x4a7484aa | 22 => 0x5cb0a9dc | 23 => 0x76f988da
  | 24 => 0x983e5152 | 25 => 0xa831c66d | 26 => 0xb00327c8 | 27 => 0xbf597fc7
  | 28 => 0xc6e00bf3 | 29 => 0xd5a79147 | 30 => 0x06ca6351 | 31 => 0x14292967
  | 32 => 0x27b70a85 | 33 => 0x2e1b2138 | 34 => 0x4d2c6dfc | 35 => 0x53380d13
  | 36 => 0x650a7354 | 37 => 0x766a0abb | 38 => 0x81c2c92e | 39 => 0x92722c85
  | 40 => 0xa2bfe8a1 | 41 => 0xa81a664b | 42 => 0xc24b8b70 | 43 => 0xc76c51a3
  | 44 => 0xd192e819 | 45 => 0xd6990624 | 46 => 0xf40e3585 | 47 => 0x106aa070
  | 48 => 0x19a4c116 | 49 => 0x1e376c08 | 50 => 0x2748774c | 51 => 0x34b0bcb5
  | 52 => 0x391c0cb3 | 53 => 0x4ed8aa4a | 54 => 0x5b9cca4f | 55 => 0x682e6ff3
  | 56 => 0x748f82ee | 57 => 0x78a5636f | 58 => 0x84c87814 | 59 => 0x8cc70208
  | 60 => 0x90befffa | 61 => 0xa4506ceb | 62 => 0xbef9a3f7 | _  => 0xc67178f2

@[inline, secret] private def rotr32Sec (x : UInt32) (n : @pub UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< ((32 : UInt32) - n))

@[inline, secret] private def rotl32Sec (x : UInt32) (n : @pub UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> ((32 : UInt32) - n))

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< ((32 : UInt32) - n))

@[secret]
private structure Sha256Regs where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32

@[secret]
private def sha256InitRegs (_ : @pub Unit := ()) : @* Sha256Regs :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

@[secret]
private partial def sha256LoadW (padded : @& SecretBuffer) (blkOff : @pub USize) (w : @* SecretBuffer)
    (off rem : @pub USize) : @* SecretBuffer :=
  if rem == 0 then w
  else
    let wi := readU32BeSec padded (blkOff + off)
    sha256LoadW padded blkOff (writeU32BeSec w off wi) (off + 4) (rem - 1)

@[secret]
private partial def sha256ExpandW (w : @* SecretBuffer) (off rem : @pub USize) : @* SecretBuffer :=
  if rem == 0 then w
  else
    let w15 := readU32BeSec w (off - 60)
    let w2  := readU32BeSec w (off - 8)
    let s0 := rotr32Sec w15 7 ^^^ rotr32Sec w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32Sec w2 17 ^^^ rotr32Sec w2 19 ^^^ (w2 >>> 10)
    let wi := readU32BeSec w (off - 64) + s0 + readU32BeSec w (off - 28) + s1
    sha256ExpandW (writeU32BeSec w off wi) (off + 4) (rem - 1)

@[secret]
private partial def sha256RoundLoop (w : @& SecretBuffer) (st : @* Sha256Regs)
    (i : @pub UInt32) (off rem : @pub USize) : @* Sha256Regs :=
  if rem == 0 then st
  else
    let bigS1 := rotr32Sec st.h4 6 ^^^ rotr32Sec st.h4 11 ^^^ rotr32Sec st.h4 25
    let ch := (st.h4 &&& st.h5) ^^^ ((st.h4 ^^^ 0xFFFFFFFF) &&& st.h6)
    let temp1 := st.h7 + bigS1 + ch + sha256KSec i + readU32BeSec w off
    let bigS0 := rotr32Sec st.h0 2 ^^^ rotr32Sec st.h0 13 ^^^ rotr32Sec st.h0 22
    let maj := (st.h0 &&& st.h1) ^^^ (st.h0 &&& st.h2) ^^^ (st.h1 &&& st.h2)
    let temp2 := bigS0 + maj
    let st' : @* Sha256Regs := ⟨temp1 + temp2, st.h0, st.h1, st.h2, st.h3 + temp1, st.h4, st.h5, st.h6⟩
    sha256RoundLoop w st' (i + 1) (off + 4) (rem - 1)

@[secret]
private def sha256CompressSec (w : @& SecretBuffer) (st : @* Sha256Regs) : @* Sha256Regs :=
  let a0 := st.h0; let a1 := st.h1; let a2 := st.h2; let a3 := st.h3
  let a4 := st.h4; let a5 := st.h5; let a6 := st.h6; let a7 := st.h7
  let fin := sha256RoundLoop w st 0 0 64
  ⟨a0 + fin.h0, a1 + fin.h1, a2 + fin.h2, a3 + fin.h3,
   a4 + fin.h4, a5 + fin.h5, a6 + fin.h6, a7 + fin.h7⟩

@[secret]
private def sha256WriteDigestSec (st : @& Sha256Regs) (out : @* SecretBuffer) : @* SecretBuffer :=
  let out := writeU32BeSec out 0  st.h0
  let out := writeU32BeSec out 4  st.h1
  let out := writeU32BeSec out 8  st.h2
  let out := writeU32BeSec out 12 st.h3
  let out := writeU32BeSec out 16 st.h4
  let out := writeU32BeSec out 20 st.h5
  let out := writeU32BeSec out 24 st.h6
  writeU32BeSec out 28 st.h7

@[secret]
private def sha256WritePadTailSec (sb : @* SecretBuffer) (lenOff : @pub USize) (bitLen : @pub UInt64) :
    @* SecretBuffer :=
  let sb := writeU32BeSec sb lenOff (bitLen >>> 32).toUInt32
  writeU32BeSec sb (lenOff + 4) bitLen.toUInt32

private def sha256BlocksDriver (padded : @& SecretBuffer) (w : @* SecretBuffer)
    (st : @* Sha256Regs) (blkOff : USize) : Nat → @* SecretBuffer
  | 0 =>
    let _ := SecretBuffer.wipe w
    sha256WriteDigestSec st (SecretBuffer.alloc 32)
  | r + 1 =>
    let w1 := sha256LoadW padded blkOff w 0 16
    let w2 := sha256ExpandW w1 64 48
    let st' := sha256CompressSec w2 st
    sha256BlocksDriver padded w2 st' (blkOff + 64) r

/-- SHA-256 operating strictly on `@& SecretBuffer` -> `@* SecretBuffer`.
    Zero secret bytes touch plain `ByteArray`; working schedule and padded buffers are wiped. -/
def sha256Secret (msg : @& SecretBuffer) : @* SecretBuffer :=
  let n : Nat := (SecretBuffer.size msg).toNat
  let bitLen : UInt64 := n.toUInt64 <<< 3
  let padZero : Nat := (55 - (n % 64) + 64) % 64
  let total : Nat := n + 1 + padZero + 8
  let p0 := copySecRange msg 0 (SecretBuffer.alloc total.toUSize) 0 n
  let p1 := secretBufSetByte p0 n.toUSize 0x80
  let p2 := fillSecLoopU p1 (n + 1).toUSize 0 padZero.toUSize
  let lenOff : USize := (n + 1 + padZero).toUSize
  let padded := sha256WritePadTailSec p2 lenOff bitLen
  let out := sha256BlocksDriver padded (SecretBuffer.alloc 256) (sha256InitRegs ()) 0 (total / 64)
  let _ := SecretBuffer.wipe padded
  out

@[secret]
private partial def hmacXorRangeSec (kBuf : @& SecretBuffer) (pad : @* SecretBuffer)
    (xorByte : @pub UInt8) (i rem : @pub USize) : @* SecretBuffer :=
  if rem == 0 then pad
  else
    let kb := SecretBuffer.uget kBuf i
    hmacXorRangeSec kBuf (SecretBuffer.uset pad i (kb ^^^ xorByte)) xorByte (i + 1) (rem - 1)

private def hmacFillPad (kBuf : @& SecretBuffer) (kLen : USize)
    (pad : @* SecretBuffer) (xorByte : UInt8) : @* SecretBuffer :=
  let pad1 := hmacXorRangeSec kBuf pad xorByte 0 kLen
  fillSecLoopU pad1 kLen xorByte (64 - kLen)

/-- HMAC-SHA256 (RFC 2104) operating strictly on `@& SecretBuffer` key and message,
    returning a 32-byte `@* SecretBuffer` and wiping all temporary pad/hash buffers. -/
def hmacSha256Secret (key msg : @& SecretBuffer) : @* SecretBuffer :=
  let kLen : Nat := (SecretBuffer.size key).toNat
  let mLen : Nat := (SecretBuffer.size msg).toNat
  let (ipad0, opad0) :=
    if kLen > 64 then
      let hk := sha256Secret key
      let ip := hmacFillPad hk 32 (SecretBuffer.alloc (64 + mLen).toUSize) 0x36
      let op := hmacFillPad hk 32 (SecretBuffer.alloc 96) 0x5C
      let _ := SecretBuffer.wipe hk
      (ip, op)
    else
      let ip := hmacFillPad key kLen.toUSize (SecretBuffer.alloc (64 + mLen).toUSize) 0x36
      let op := hmacFillPad key kLen.toUSize (SecretBuffer.alloc 96) 0x5C
      (ip, op)
  let ipad := copySecRange msg 0 ipad0 64 mLen
  let inner := sha256Secret ipad
  let _ := SecretBuffer.wipe ipad
  let opad := copySecRange inner 0 opad0 64 32
  let _ := SecretBuffer.wipe inner
  let out := sha256Secret opad
  let _ := SecretBuffer.wipe opad
  out

/-- Public SHA-256 over `ByteArray`. -/
def sha256 (msg : @& ByteArray) : ByteArray := Id.run do
  let n := msg.size
  let bitLen : UInt64 := n.toUInt64 <<< 3
  let padZero := (55 - (n % 64) + 64) % 64
  let total := n + 1 + padZero + 8
  let mut padded := ByteArray.emptyWithCapacity total
  for i in [:n] do padded := padded.push (msg.get! i)
  padded := padded.push 0x80
  for _ in [:padZero] do padded := padded.push 0
  for i in [:8] do padded := padded.push ((bitLen >>> ((7 - i) * 8).toUInt64).toUInt8)
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let blocks := total / 64
  for bi in [:blocks] do
    let off := bi * 64
    let mut w := Array.replicate 64 (0 : UInt32)
    for i in [:16] do
      w := w.set! i (readU32Be padded (off + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2  := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
    for i in [:64] do
      let bigS1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + bigS1 + ch + sha256K i + w[i]!
      let bigS0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := bigS0 + maj
      h := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 32
  for hw in [h0, h1, h2, h3, h4, h5, h6, h7] do
    out := pushU32Be out hw
  return out

/-- Public HMAC-SHA256 (RFC 2104) over `ByteArray`. -/
def hmacSha256 (key msg : @& ByteArray) : ByteArray := Id.run do
  let k0 := if key.size > 64 then sha256 key else key
  let mut ipad := ByteArray.emptyWithCapacity (64 + msg.size)
  let mut opad := ByteArray.emptyWithCapacity 96
  for i in [:64] do
    let kb : UInt8 := if i < k0.size then k0.get! i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5C)
  for i in [:msg.size] do ipad := ipad.push (msg.get! i)
  let inner := sha256 ipad
  for i in [:32] do opad := opad.push (inner.get! i)
  return sha256 opad

/-- RFC 2898 / RFC 6070 PBKDF2-HMAC-SHA256 (single 32-byte block `dkLen = 32`). -/
def pbkdf2HmacSha256 (password salt : @& ByteArray) (rounds : Nat) : ByteArray := Id.run do
  if rounds == 0 then return ByteArray.emptyWithCapacity 0
  let mut salt1 := ByteArray.emptyWithCapacity (salt.size + 4)
  for i in [:salt.size] do salt1 := salt1.push (salt.get! i)
  salt1 := pushU32Be salt1 1
  let mut u := hmacSha256 password salt1
  let mut acc := ByteArray.emptyWithCapacity 32
  for i in [:32] do acc := acc.push (u.get! i)
  for _ in [1:rounds] do
    u := hmacSha256 password u
    for i in [:32] do
      acc := acc.set! i ((acc.get! i) ^^^ (u.get! i))
  return acc

/-! ## 3. RFC 5869 HKDF-SHA256 (SecretBuffer + ByteArray) -/

/-- RFC 5869 Section 2.2 `HKDF-Extract(salt, IKM) -> PRK` strictly in `@* SecretBuffer`. -/
def hkdfExtractSecret (salt : @& ByteArray) (ikm : @& SecretBuffer) : @* SecretBuffer :=
  let saltBuf :=
    if salt.size == 0 then secretBufFill 32 0
    else secretBufOfBytes salt
  let prk := hmacSha256Secret saltBuf ikm
  let _ := SecretBuffer.wipe saltBuf
  prk

private def hkdfExpandLoop (prk : @& SecretBuffer) (info : @& ByteArray)
    (okm : @* SecretBuffer) (prevT : @* SecretBuffer)
    (outLen written idx : Nat) : Nat → @* SecretBuffer
  | 0 =>
    let _ := SecretBuffer.wipe prevT
    okm
  | r + 1 =>
    let prevLen : Nat := (SecretBuffer.size prevT).toNat
    let inpLen : Nat := prevLen + info.size + 1
    let inp0 := SecretBuffer.alloc inpLen.toUSize
    let inp1 := copySecRange prevT 0 inp0 0 prevLen
    let inp2 := copyBytesToSecAt info 0 inp1 prevLen info.size
    let inp3 := secretBufSetByte inp2 (prevLen + info.size).toUSize (idx + 1).toUInt8
    let nextT := hmacSha256Secret prk inp3
    let _ := SecretBuffer.wipe inp3
    let _ := SecretBuffer.wipe prevT
    let take : Nat := if outLen - written < 32 then outLen - written else 32
    let okm' := copySecRange nextT 0 okm written take
    hkdfExpandLoop prk info okm' nextT outLen (written + take) (idx + 1) r

/-- RFC 5869 Section 2.3 `HKDF-Expand(PRK, info, L) -> OKM` strictly in `@* SecretBuffer`. -/
def hkdfExpandSecret (prk : @& SecretBuffer) (info : @& ByteArray) (outLen : Nat) :
    Option (@* SecretBuffer) :=
  if outLen > 255 * 32 then none
  else if outLen == 0 then some (SecretBuffer.alloc 0)
  else
    let n : Nat := (outLen + 31) / 32
    some (hkdfExpandLoop prk info (SecretBuffer.alloc outLen.toUSize) (SecretBuffer.alloc 0) outLen 0 0 n)

/-- RFC 5869 full `HKDF-SHA256(salt, IKM, info, L)` returning `@* SecretBuffer` and wiping `PRK`. -/
def hkdfSha256Secret (salt : @& ByteArray) (ikm : @& SecretBuffer) (info : @& ByteArray) (outLen : Nat) :
    Option (@* SecretBuffer) :=
  let prk := hkdfExtractSecret salt ikm
  let res := hkdfExpandSecret prk info outLen
  let _ := SecretBuffer.wipe prk
  res

/-- RFC 5869 `HKDF-Extract` on `ByteArray` (for public test-vector verification). -/
def hkdfExtract (salt ikm : @& ByteArray) : ByteArray :=
  let effSalt := if salt.size == 0 then ByteArray.mk (Array.replicate 32 0) else salt
  hmacSha256 effSalt ikm

/-- RFC 5869 `HKDF-Expand` on `ByteArray` (for public test-vector verification). -/
def hkdfExpand (prk info : @& ByteArray) (outLen : Nat) : Option ByteArray := Id.run do
  if outLen > 255 * 32 then return none
  let n := (outLen + 31) / 32
  let mut okm := ByteArray.emptyWithCapacity outLen
  let mut prevT := ByteArray.emptyWithCapacity 0
  for idx in [:n] do
    let mut inp := ByteArray.emptyWithCapacity (prevT.size + info.size + 1)
    for i in [:prevT.size] do inp := inp.push (prevT.get! i)
    for i in [:info.size] do inp := inp.push (info.get! i)
    inp := inp.push (idx + 1).toUInt8
    let nextT := hmacSha256 prk inp
    let rem := outLen - okm.size
    let take := if rem < 32 then rem else 32
    for i in [:take] do okm := okm.push (nextT.get! i)
    prevT := nextT
  return some okm

def hkdfSha256 (salt ikm info : @& ByteArray) (outLen : Nat) : Option ByteArray :=
  hkdfExpand (hkdfExtract salt ikm) info outLen

/-! ## 4. RFC 8439 ChaCha20 & Poly1305 AEAD -/

@[secret]
private structure ChaChaState where
  w0  : UInt32
  w1  : UInt32
  w2  : UInt32
  w3  : UInt32
  w4  : UInt32
  w5  : UInt32
  w6  : UInt32
  w7  : UInt32
  w8  : UInt32
  w9  : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

@[always_inline, secret] private def qrSec (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b; let d := rotl32Sec (d ^^^ a) 16
  let c := c + d; let b := rotl32Sec (b ^^^ c) 12
  let a := a + b; let d := rotl32Sec (d ^^^ a) 8
  let c := c + d; let b := rotl32Sec (b ^^^ c) 7
  (a, b, c, d)

@[secret]
private def chachaDoubleRound (st : @* ChaChaState) : @* ChaChaState :=
  let (w0, w4, w8,  w12) := qrSec st.w0 st.w4 st.w8  st.w12
  let (w1, w5, w9,  w13) := qrSec st.w1 st.w5 st.w9  st.w13
  let (w2, w6, w10, w14) := qrSec st.w2 st.w6 st.w10 st.w14
  let (w3, w7, w11, w15) := qrSec st.w3 st.w7 st.w11 st.w15
  let (w0, w5, w10, w15) := qrSec w0 w5 w10 w15
  let (w1, w6, w11, w12) := qrSec w1 w6 w11 w12
  let (w2, w7, w8,  w13) := qrSec w2 w7 w8  w13
  let (w3, w4, w9,  w14) := qrSec w3 w4 w9  w14
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩

@[secret]
private partial def chachaRoundsU (st : @* ChaChaState) (rem : @pub UInt32) : @* ChaChaState :=
  if rem == 0 then st
  else chachaRoundsU (chachaDoubleRound st) (rem - 1)

@[secret]
private def chacha20BlockCore (key32 : @& SecretBuffer) (counter n0 n1 n2 : @pub UInt32) :
    @* SecretBuffer :=
  let s0  : UInt32 := 0x61707865
  let s1  : UInt32 := 0x3320646e
  let s2  : UInt32 := 0x79622d32
  let s3  : UInt32 := 0x6b206574
  let s4  := readU32LeSec key32 0
  let s5  := readU32LeSec key32 4
  let s6  := readU32LeSec key32 8
  let s7  := readU32LeSec key32 12
  let s8  := readU32LeSec key32 16
  let s9  := readU32LeSec key32 20
  let s10 := readU32LeSec key32 24
  let s11 := readU32LeSec key32 28
  let s12 : UInt32 := counter
  let s13 : UInt32 := n0
  let s14 : UInt32 := n1
  let s15 : UInt32 := n2
  let init : @* ChaChaState := ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
  let fin := chachaRoundsU init 10
  let out := SecretBuffer.alloc 64
  let out := writeU32LeSec out 0  (fin.w0  + s0)
  let out := writeU32LeSec out 4  (fin.w1  + s1)
  let out := writeU32LeSec out 8  (fin.w2  + s2)
  let out := writeU32LeSec out 12 (fin.w3  + s3)
  let out := writeU32LeSec out 16 (fin.w4  + s4)
  let out := writeU32LeSec out 20 (fin.w5  + s5)
  let out := writeU32LeSec out 24 (fin.w6  + s6)
  let out := writeU32LeSec out 28 (fin.w7  + s7)
  let out := writeU32LeSec out 32 (fin.w8  + s8)
  let out := writeU32LeSec out 36 (fin.w9  + s9)
  let out := writeU32LeSec out 40 (fin.w10 + s10)
  let out := writeU32LeSec out 44 (fin.w11 + s11)
  let out := writeU32LeSec out 48 (fin.w12 + s12)
  let out := writeU32LeSec out 52 (fin.w13 + s13)
  let out := writeU32LeSec out 56 (fin.w14 + s14)
  writeU32LeSec out 60 (fin.w15 + s15)

/-- RFC 8439 Section 2.3 ChaCha20 64-byte block function taking a 32-byte `@& SecretBuffer` key
    and returning a 64-byte `@* SecretBuffer` keystream block. -/
def chacha20BlockSecret (key32 : @& SecretBuffer) (counter : UInt32) (nonce12 : @& ByteArray) :
    @* SecretBuffer :=
  chacha20BlockCore key32 counter (readU32Le nonce12 0) (readU32Le nonce12 4) (readU32Le nonce12 8)

/-- RFC 8439 Section 2.4 ChaCha20 XOR stream cipher (wipes each 64-byte keystream block after use). -/
def chacha20Xor (key32 : @& SecretBuffer) (counter : UInt32) (nonce12 data : @& ByteArray) :
    Option ByteArray := Id.run do
  if (SecretBuffer.size key32).toNat != 32 || nonce12.size != 12 then return none
  let mut out := ByteArray.emptyWithCapacity data.size
  let numBlks := (data.size + 63) / 64
  for bi in [:numBlks] do
    let ks := chacha20BlockSecret key32 (counter + bi.toUInt32) nonce12
    let base := bi * 64
    let take := if data.size - base < 64 then data.size - base else 64
    for j in [:take] do
      let kb := declassify% "chacha20 ks byte" (SecretBuffer.uget ks j.toUSize)
      out := out.push ((data.get! (base + j)) ^^^ kb)
    let _ := SecretBuffer.wipe ks
  return some out

@[secret]
private structure PolyAcc where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64

@[secret]
private structure PolyKeyR where
  r0 : UInt64
  r1 : UInt64
  r2 : UInt64
  r3 : UInt64
  r4 : UInt64
  s1 : UInt64
  s2 : UInt64
  s3 : UInt64
  s4 : UInt64

private def loadPolyBlockWords (msg : @& ByteArray) (off : Nat) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 := Id.run do
  let rem := msg.size - off
  let blkLen := if rem < 16 then rem else 16
  let mut bArr := ByteArray.mk (Array.replicate 17 0)
  for j in [:blkLen] do
    bArr := bArr.set! j (msg.get! (off + j))
  bArr := bArr.set! blkLen 1
  return (
    (readU32Le bArr 0).toUInt64,
    (readU32Le bArr 4).toUInt64,
    (readU32Le bArr 8).toUInt64,
    (readU32Le bArr 12).toUInt64,
    (bArr.get! 16).toUInt64
  )

@[secret]
private def polyInitKey (otk32 : @& SecretBuffer) : @* PolyKeyR :=
  let r0w := readU32LeSec otk32 0
  let r1w := readU32LeSec otk32 4
  let r2w := readU32LeSec otk32 8
  let r3w := readU32LeSec otk32 12
  let r0 : UInt64 := r0w.toUInt64 &&& 0x03FFFFFF
  let r1 : UInt64 := ((r0w.toUInt64 >>> 26) ||| (r1w.toUInt64 <<< 6)) &&& 0x03FFFF03
  let r2 : UInt64 := ((r1w.toUInt64 >>> 20) ||| (r2w.toUInt64 <<< 12)) &&& 0x03FFC0FF
  let r3 : UInt64 := ((r2w.toUInt64 >>> 14) ||| (r3w.toUInt64 <<< 18)) &&& 0x03F03FFF
  let r4 : UInt64 := (r3w.toUInt64 >>> 8) &&& 0x000FFFFF
  ⟨r0, r1, r2, r3, r4, r1 * 5, r2 * 5, r3 * 5, r4 * 5⟩

@[secret]
private def polyZeroAcc (_ : @pub Unit := ()) : @* PolyAcc :=
  ⟨0, 0, 0, 0, 0⟩

@[secret]
private def polyStep (rk : @& PolyKeyR) (acc : @* PolyAcc)
    (t0 t1 t2 t3 hiByte : @pub UInt64) : @* PolyAcc :=
  let h0 := acc.h0 + (t0 &&& 0x03FFFFFF)
  let h1 := acc.h1 + (((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x03FFFFFF)
  let h2 := acc.h2 + (((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x03FFFFFF)
  let h3 := acc.h3 + (((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x03FFFFFF)
  let h4 := acc.h4 + ((t3 >>> 8) ||| (hiByte <<< 24))
  let d0 := h0 * rk.r0 + h1 * rk.s4 + h2 * rk.s3 + h3 * rk.s2 + h4 * rk.s1
  let d1 := h0 * rk.r1 + h1 * rk.r0 + h2 * rk.s4 + h3 * rk.s3 + h4 * rk.s2
  let d2 := h0 * rk.r2 + h1 * rk.r1 + h2 * rk.r0 + h3 * rk.s4 + h4 * rk.s3
  let d3 := h0 * rk.r3 + h1 * rk.r2 + h2 * rk.r1 + h3 * rk.r0 + h4 * rk.s4
  let d4 := h0 * rk.r4 + h1 * rk.r3 + h2 * rk.r2 + h3 * rk.r1 + h4 * rk.r0
  let c0 := d0 >>> 26; let h0 := d0 &&& 0x03FFFFFF
  let d1 := d1 + c0; let c1 := d1 >>> 26; let h1 := d1 &&& 0x03FFFFFF
  let d2 := d2 + c1; let c2 := d2 >>> 26; let h2 := d2 &&& 0x03FFFFFF
  let d3 := d3 + c2; let c3 := d3 >>> 26; let h3 := d3 &&& 0x03FFFFFF
  let d4 := d4 + c3; let c4 := d4 >>> 26; let h4 := d4 &&& 0x03FFFFFF
  let h0 := h0 + c4 * 5
  let c5 := h0 >>> 26; let h0 := h0 &&& 0x03FFFFFF
  let h1 := h1 + c5
  ⟨h0, h1, h2, h3, h4⟩

@[secret]
private def polyFinish (otk32 : @& SecretBuffer) (acc : @& PolyAcc) :
    UInt32 × UInt32 × UInt32 × UInt32 :=
  let c1 := acc.h1 >>> 26; let h1 := acc.h1 &&& 0x03FFFFFF
  let h2 := acc.h2 + c1; let c2 := h2 >>> 26; let h2 := h2 &&& 0x03FFFFFF
  let h3 := acc.h3 + c2; let c3 := h3 >>> 26; let h3 := h3 &&& 0x03FFFFFF
  let h4 := acc.h4 + c3; let c4 := h4 >>> 26; let h4 := h4 &&& 0x03FFFFFF
  let h0 := acc.h0 + c4 * 5; let c0 := h0 >>> 26; let h0 := h0 &&& 0x03FFFFFF
  let h1 := h1 + c0
  let g0 : UInt64 := h0 + 5; let cg0 := g0 >>> 26; let g0 := g0 &&& 0x03FFFFFF
  let g1 : UInt64 := h1 + cg0; let cg1 := g1 >>> 26; let g1 := g1 &&& 0x03FFFFFF
  let g2 : UInt64 := h2 + cg1; let cg2 := g2 >>> 26; let g2 := g2 &&& 0x03FFFFFF
  let g3 : UInt64 := h3 + cg2; let cg3 := g3 >>> 26; let g3 := g3 &&& 0x03FFFFFF
  let g4 : UInt64 := h4 + cg3 - ((1 : UInt64) <<< 26)
  let mask : UInt64 := (g4 >>> 63) - (1 : UInt64)
  let nmask : UInt64 := mask ^^^ 0xFFFFFFFFFFFFFFFF
  let h0 := (h0 &&& nmask) ||| (g0 &&& mask)
  let h1 := (h1 &&& nmask) ||| (g1 &&& mask)
  let h2 := (h2 &&& nmask) ||| (g2 &&& mask)
  let h3 := (h3 &&& nmask) ||| (g3 &&& mask)
  let h4 := (h4 &&& nmask) ||| ((g4 &&& 0x03FFFFFF) &&& mask)
  let f0 : UInt64 := ((h0 ||| (h1 <<< 26)) &&& (0xFFFFFFFF : UInt64)) + (readU32LeSec otk32 16).toUInt64
  let f1 : UInt64 := (((h1 >>> 6) ||| (h2 <<< 20)) &&& (0xFFFFFFFF : UInt64)) + (readU32LeSec otk32 20).toUInt64 + (f0 >>> 32)
  let f2 : UInt64 := (((h2 >>> 12) ||| (h3 <<< 14)) &&& (0xFFFFFFFF : UInt64)) + (readU32LeSec otk32 24).toUInt64 + (f1 >>> 32)
  let f3 : UInt64 := (((h3 >>> 18) ||| (h4 <<< 8)) &&& (0xFFFFFFFF : UInt64)) + (readU32LeSec otk32 28).toUInt64 + (f2 >>> 32)
  let out0 := declassify% "poly1305 tag0" f0.toUInt32
  let out1 := declassify% "poly1305 tag1" f1.toUInt32
  let out2 := declassify% "poly1305 tag2" f2.toUInt32
  let out3 := declassify% "poly1305 tag3" f3.toUInt32
  (out0, out1, out2, out3)

private def polyLoopDriver (rk : @& PolyKeyR) (msg : @& ByteArray) (acc : @* PolyAcc)
    (bi : Nat) : Nat → @* PolyAcc
  | 0 => acc
  | r + 1 =>
    let (t0, t1, t2, t3, hiByte) := loadPolyBlockWords msg (bi * 16)
    polyLoopDriver rk msg (polyStep rk acc t0 t1 t2 t3 hiByte) (bi + 1) r

/-- RFC 8439 Section 2.5 Poly1305 16-byte MAC using constant-time 5×26-bit limb arithmetic
    modulo `2^130 - 5` (zero `Nat` inside `@[secret]`, zero branches on secret key `otk32`). -/
def poly1305MacCore (otk32 : @& SecretBuffer) (msg : @& ByteArray) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let rk := polyInitKey otk32
  let acc := polyLoopDriver rk msg (polyZeroAcc ()) 0 ((msg.size + 15) / 16)
  polyFinish otk32 acc

def poly1305Mac (otk32 : @& SecretBuffer) (msg : @& ByteArray) : Option ByteArray :=
  if (SecretBuffer.size otk32).toNat < 32 then none
  else
    let (out0, out1, out2, out3) := poly1305MacCore otk32 msg
    let tag := pushU32Le (pushU32Le (pushU32Le (pushU32Le (ByteArray.emptyWithCapacity 16) out0) out1) out2) out3
    some tag

/-- Constant-time 16-byte AEAD tag comparison kernel inside `@[secret scrub]`. -/
@[noinline, secret scrub]
def ctEqTag16Kernel (a0 a1 b0 b1 : UInt64) : UInt64 :=
  declassify% "aead tag ctEq" (CT.isZero64 ((a0 ^^^ b0) ||| (a1 ^^^ b1)))

def ctEqTag16 (a b : @& ByteArray) : Bool :=
  if a.size != 16 || b.size != 16 then false
  else
    ctEqTag16Kernel
      (SiloPlatform.read64Le a 0) (SiloPlatform.read64Le a 8)
      (SiloPlatform.read64Le b 0) (SiloPlatform.read64Le b 8) == 1

private def buildPolyAeadInput (aad ct : @& ByteArray) : ByteArray := Id.run do
  let pad16 (n : Nat) : Nat := (16 - (n % 16)) % 16
  let pAad := pad16 aad.size
  let pCt  := pad16 ct.size
  let mut buf := ByteArray.emptyWithCapacity (aad.size + pAad + ct.size + pCt + 16)
  for i in [:aad.size] do buf := buf.push (aad.get! i)
  for _ in [:pAad] do buf := buf.push 0
  for i in [:ct.size] do buf := buf.push (ct.get! i)
  for _ in [:pCt] do buf := buf.push 0
  buf := pushU64Le buf aad.size.toUInt64
  buf := pushU64Le buf ct.size.toUInt64
  return buf

/-- RFC 8439 Section 2.8 `AEAD_CHACHA20_POLY1305` seal: returns `(ciphertext, tag16)`.
    Wipes the Poly1305 one-time key `SecretBuffer` immediately after MAC generation. -/
def chacha20Poly1305Seal (key32 : @& SecretBuffer) (nonce12 aad plaintext : @& ByteArray) :
    Option (ByteArray × ByteArray) := do
  if (SecretBuffer.size key32).toNat != 32 || nonce12.size != 12 then none
  let ct ← chacha20Xor key32 1 nonce12 plaintext
  let otk := chacha20BlockSecret key32 0 nonce12
  let macData := buildPolyAeadInput aad ct
  let tag? := poly1305Mac otk macData
  let _ := SecretBuffer.wipe otk
  let tag ← tag?
  some (ct, tag)

/-- RFC 8439 Section 2.8 `AEAD_CHACHA20_POLY1305` open: verifies Poly1305 tag in constant time
    BEFORE decrypting ciphertext. Wipes the Poly1305 one-time key immediately. -/
def chacha20Poly1305Open (key32 : @& SecretBuffer) (nonce12 aad ciphertext tag16 : @& ByteArray) :
    Option ByteArray := do
  if (SecretBuffer.size key32).toNat != 32 || nonce12.size != 12 || tag16.size != 16 then none
  let otk := chacha20BlockSecret key32 0 nonce12
  let macData := buildPolyAeadInput aad ciphertext
  let expTag? := poly1305Mac otk macData
  let _ := SecretBuffer.wipe otk
  let expTag ← expTag?
  if !ctEqTag16 expTag tag16 then none
  chacha20Xor key32 1 nonce12 ciphertext

/-! ## 5. Official RFC 5869 & RFC 8439 Known-Answer Test Vectors -/

private def hexNib (c : UInt8) : UInt8 :=
  if c >= 48 && c <= 57 then c - 48
  else if c >= 97 && c <= 102 then c - 87
  else if c >= 65 && c <= 70 then c - 55
  else 0

private def fromHex (s : String) : ByteArray := Id.run do
  let u := s.toUTF8
  let n := u.size / 2
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push ((hexNib (u.get! (2 * i)) <<< 4) ||| hexNib (u.get! (2 * i + 1)))
  return out

private def secretBufToPublicBytesForTest (sb : @& SecretBuffer) : ByteArray := Id.run do
  let n := (SecretBuffer.size sb).toNat
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (declassify% "kat test out" (SecretBuffer.uget sb i.toUSize))
  return out

/-- Verifies RFC 5869 Appendix A.1, A.2, A.3 (HKDF-SHA256) and RFC 8439 §2.4.2, §2.5.2, §2.8.2
    (ChaCha20-Poly1305 AEAD), including negative tamper / wrong-AAD / wrong-key checks. -/
def verifyRfcVectors : Bool :=
  -- 1. RFC 5869 Test Case 1 (Appendix A.1)
  let ikm1  := fromHex "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"
  let salt1 := fromHex "000102030405060708090a0b0c"
  let info1 := fromHex "f0f1f2f3f4f5f6f7f8f9"
  let expPrk1 := fromHex "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
  let expOkm1 := fromHex "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"
  let rfc5869A1 :=
    hkdfExtract salt1 ikm1 == expPrk1 &&
    hkdfSha256 salt1 ikm1 info1 42 == some expOkm1 &&
    (let sIkm := secretBufOfBytes ikm1
     let res := match hkdfSha256Secret salt1 sIkm info1 42 with
       | some sOkm =>
         let ok := secretBufToPublicBytesForTest sOkm == expOkm1
         let _ := SecretBuffer.wipe sOkm
         ok
       | none => false
     let _ := SecretBuffer.wipe sIkm
     res)

  -- 2. RFC 5869 Test Case 2 (Appendix A.2 — longer 80B IKM/salt/info -> 82B OKM)
  let ikm2 := fromHex (
    "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f" ++
    "202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f" ++
    "404142434445464748494a4b4c4d4e4f"
  )
  let salt2 := fromHex (
    "606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f" ++
    "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f" ++
    "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf"
  )
  let info2 := fromHex (
    "b0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecf" ++
    "d0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeef" ++
    "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"
  )
  let expPrk2 := fromHex "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"
  let expOkm2 := fromHex (
    "b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c" ++
    "59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71" ++
    "cc30c58179ec3e87c14c01d5c1f3434f1d87"
  )
  let rfc5869A2 :=
    hkdfExtract salt2 ikm2 == expPrk2 &&
    hkdfSha256 salt2 ikm2 info2 82 == some expOkm2

  -- 3. RFC 5869 Test Case 3 (Appendix A.3 — zero-length salt & info)
  let emptyBa := ByteArray.emptyWithCapacity 0
  let expPrk3 := fromHex "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
  let expOkm3 := fromHex "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8"
  let rfc5869A3 :=
    hkdfExtract emptyBa ikm1 == expPrk3 &&
    hkdfSha256 emptyBa ikm1 emptyBa 42 == some expOkm3

  -- 4. RFC 8439 Section 2.4.2 (ChaCha20 encryption test vector)
  let ccKey := fromHex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
  let ccNonce := fromHex "000000000000004a00000000"
  let ccPt := "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.".toUTF8
  let expCcCt := fromHex (
    "6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0b" ++
    "f91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d8" ++
    "07ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab7793736" ++
    "5af90bbf74a35be6b40b8eedf2785e42874d"
  )
  let rfc8439Cc :=
    let sk := secretBufOfBytes ccKey
    let ok := chacha20Xor sk 1 ccNonce ccPt == some expCcCt
    let _ := SecretBuffer.wipe sk
    ok

  -- 5. RFC 8439 Section 2.5.2 (Poly1305 MAC test vector)
  let polyKey := fromHex "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b"
  let polyMsg := "Cryptographic Forum Research Group".toUTF8
  let expPolyTag := fromHex "a8061dc1305136c6c22b8baf0c0127a9"
  let rfc8439Poly :=
    let sk := secretBufOfBytes polyKey
    let ok := poly1305Mac sk polyMsg == some expPolyTag
    let _ := SecretBuffer.wipe sk
    ok

  -- 6. RFC 8439 Section 2.8.2 (AEAD_CHACHA20_POLY1305 full seal & open + negative tests)
  let aeadKey := fromHex "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
  let aeadNonce := fromHex "070000004041424344454647"
  let aeadAad := fromHex "50515253c0c1c2c3c4c5c6c7"
  let expAeadCt := fromHex (
    "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6" ++
    "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36" ++
    "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc" ++
    "3ff4def08e4b7a9de576d26586cec64b6116"
  )
  let expAeadTag := fromHex "1ae10b594f09e26a7e902ecbd0600691"
  let rfc8439Aead :=
    let sk := secretBufOfBytes aeadKey
    let badKey := secretBufOfBytes (aeadKey.set! 0 ((aeadKey.get! 0) ^^^ 1))
    let ok :=
      match chacha20Poly1305Seal sk aeadNonce aeadAad ccPt with
      | some (ct, tag) =>
        let sealOk := ct == expAeadCt && tag == expAeadTag
        let openOk := chacha20Poly1305Open sk aeadNonce aeadAad ct tag == some ccPt
        let badCt  := (chacha20Poly1305Open sk aeadNonce aeadAad (ct.set! 0 ((ct.get! 0) ^^^ 1)) tag).isNone
        let badTag := (chacha20Poly1305Open sk aeadNonce aeadAad ct (tag.set! 0 ((tag.get! 0) ^^^ 1))).isNone
        let badAad := (chacha20Poly1305Open sk aeadNonce (aeadAad.set! 0 ((aeadAad.get! 0) ^^^ 1)) ct tag).isNone
        let badK   := (chacha20Poly1305Open badKey aeadNonce aeadAad ct tag).isNone
        sealOk && openOk && badCt && badTag && badAad && badK
      | none => false
    let _ := SecretBuffer.wipe sk
    let _ := SecretBuffer.wipe badKey
    ok

  -- 7. PBKDF2-HMAC-SHA256 (RFC 6070 / RFC 7914 vectors: c=1, c=2)
  let pbkdfPw := "password".toUTF8
  let pbkdfSalt := "salt".toUTF8
  let expPbkdf1 := fromHex "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"
  let expPbkdf2 := fromHex "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43"
  let pbkdfOk :=
    pbkdf2HmacSha256 pbkdfPw pbkdfSalt 1 == expPbkdf1 &&
    pbkdf2HmacSha256 pbkdfPw pbkdfSalt 2 == expPbkdf2

  rfc5869A1 && rfc5869A2 && rfc5869A3 && rfc8439Cc && rfc8439Poly && rfc8439Aead && pbkdfOk

def selfTestAeadKdf (scratchBase : UInt64) : BaseIO Bool := do
  let ok := verifyRfcVectors
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU AeadKdf    : "
    Console.println scratchBase (if ok then "PASS (RFC 5869 HKDF-SHA256 + RFC 8439 ChaCha20-Poly1305)" else "FAIL")
  return ok

end AeadKdf

end SiloEl2
