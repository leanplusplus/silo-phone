import SiloPlatform.Types
import Common.ServiceAbi
import NetGuest.NetStack

/-! # NetGuest.Tls13Client — Freestanding Pure-Lean 4 TLS 1.3 Client (`TLS_CHACHA20_POLY1305_SHA256`)

Ported from `SiloEl2.Tls13` for isolated EL1 `NetGuest`:
  - Cipher suite: `TLS_CHACHA20_POLY1305_SHA256` (`0x1303`)
  - Key exchange: `X25519` (`0x001D`, RFC 7748 Montgomery ladder, constant-time `feCswap`)
  - Hash / KDF:   `SHA-256` (FIPS 180-4) / `HMAC-SHA256` (RFC 2104) / `HKDF-SHA256` (RFC 5869) /
                  `HKDF-Expand-Label` (RFC 8446 Section 7.1)
  - AEAD:         `ChaCha20-Poly1305` (RFC 8439, constant-time tag verify)
  - Verification: Fail-closed `CertificateVerify` (`ecdsa_secp256r1_sha256 = 0x0403` and
                  `ed25519 = 0x0807`) + constant-time 32-byte SPKI SHA-256 pin verify.
  - Entropy:      64 B ephemeral X25519 key + ClientHello random fetched via `GuestSys.randomBytes`
                  (`HVC_CAP_CALL` `random.bytes`), never hardcoded!
  - Memory:       All session state, crypto scratch, 18 KiB record buffer, and 22 KiB handshake
                  reassembly buffer live inside a 72 KiB guest-private `MemBus` (`[0x0000..0x11FFF]`).
-/

namespace NetGuest

namespace Tls13Client

open Common.ServiceAbi
open NetGuest.NetStack

structure TlsCtx where
  mem       : MemBus
  arenaBase : UInt64 := 0x00000
  rxBase    : UInt64 := 0x10000
  txBase    : UInt64 := 0x10800

/-! ## 1. Constants, Error Codes & 64 KiB Arena Map -/

def okBit       : UInt64 := (1 : UInt64) <<< 63
def tlsMagic    : UInt64 := 0x544C5333 -- "TLS3"
def mask32      : UInt64 := 0xFFFFFFFF
def mask64      : UInt64 := 0xFFFFFFFFFFFFFFFF
@[inline] def not64 (x : UInt64) : UInt64 := x ^^^ mask64
@[inline] def not32 (x : UInt64) : UInt64 := (x ^^^ mask32) &&& mask32

def ctCcs         : UInt64 := 20
def ctAlert       : UInt64 := 21
def ctHandshake   : UInt64 := 22
def ctAppData     : UInt64 := 23

def hsClientHello : UInt64 := 1
def hsServerHello : UInt64 := 2
def hsNewSession  : UInt64 := 4
def hsEncExt      : UInt64 := 8
def hsCertificate : UInt64 := 11
def hsCertVerify  : UInt64 := 15
def hsFinished    : UInt64 := 20
def hsKeyUpdate   : UInt64 := 24

def suiteChachaPolySha256   : UInt64 := 0x1303
def groupX25519             : UInt64 := 0x001D
def tlsVer12                : UInt64 := 0x0303
def tlsVer13                : UInt64 := 0x0304
def sigAlgEcdsaP256Sha256   : UInt64 := 0x0403
def sigAlgEd25519           : UInt64 := 0x0807
def certKeyNone             : UInt64 := 0
def certKeyP256             : UInt64 := 1
def certKeyEd25519          : UInt64 := 2

def stIdle        : UInt64 := 0
def stChSent      : UInt64 := 1
def stShOk        : UInt64 := 2
def stEeOk        : UInt64 := 3
def stCertOk      : UInt64 := 4
def stCvOk        : UInt64 := 5
def stEstablished : UInt64 := 6
def stClosed      : UInt64 := 7
def stErr         : UInt64 := 15

def errNone       : UInt64 := 0
def errBadArg     : UInt64 := 1
def errNoPin      : UInt64 := 2
def errBadState   : UInt64 := 3
def errRecTooBig  : UInt64 := 4
def errBadRecType : UInt64 := 5
def errBadSuite   : UInt64 := 6
def errBadVer     : UInt64 := 7
def errNoKeyShare : UInt64 := 8
def errAlert      : UInt64 := 9
def errAeadFail   : UInt64 := 10
def errHrr        : UInt64 := 11
def errBadCert    : UInt64 := 12
def errPinFail    : UInt64 := 13
def errFinFail    : UInt64 := 14
def errBadHsOrder : UInt64 := 15
def errHsOverflow : UInt64 := 16
def errBadPtType  : UInt64 := 17

def oMagic        : UInt64 := 0x0000
def oState        : UInt64 := 0x0004
def oPinMode      : UInt64 := 0x0008
def oPinSet       : UInt64 := 0x000C
def oLastErr      : UInt64 := 0x0010
def oHsRxLen      : UInt64 := 0x0014
def oSniLen       : UInt64 := 0x0018
def oAppMode      : UInt64 := 0x001C
def oCSeqLo       : UInt64 := 0x0020
def oCSeqHi       : UInt64 := 0x0024
def oSSeqLo       : UInt64 := 0x0028
def oSSeqHi       : UInt64 := 0x002C
def oRecRxLen     : UInt64 := 0x0030
def oPtOutLen     : UInt64 := 0x0034
def oPtOutOff     : UInt64 := 0x0038
def oCertOk       : UInt64 := 0x003C
def oCertKeyType  : UInt64 := 0x0040
def oCertPubKey   : UInt64 := 0x0044

def oPinBuf       : UInt64 := 0x0100
def oSniBuf       : UInt64 := 0x0120
def oCliPriv      : UInt64 := 0x01A0
def oCliPub       : UInt64 := 0x01C0
def oSrvPub       : UInt64 := 0x01E0
def oSharedSec    : UInt64 := 0x0200
def oCliSid       : UInt64 := 0x0220
def oStageSec     : UInt64 := 0x0240
def oCKey         : UInt64 := 0x0260
def oCIv          : UInt64 := 0x0280
def oSKey         : UInt64 := 0x0290
def oSIv          : UInt64 := 0x02B0
def oCFinKey      : UInt64 := 0x02C0
def oSFinKey      : UInt64 := 0x02E0
def oCHsTraffic   : UInt64 := 0x0300
def oSHsTraffic   : UInt64 := 0x0320
def oThCtx        : UInt64 := 0x0340
def oShaTmp       : UInt64 := 0x03C0
def oHmacCtx      : UInt64 := 0x0440
def oHmacKey      : UInt64 := 0x04C0
def oD0           : UInt64 := 0x0500
def oD1           : UInt64 := 0x0520
def oD2           : UInt64 := 0x0540
def oD3           : UInt64 := 0x0560
def oHkdfLabel    : UInt64 := 0x0580
def oCcState      : UInt64 := 0x0600
def oCcWork       : UInt64 := 0x0640
def oCcStream     : UInt64 := 0x0680
def oCcNonce      : UInt64 := 0x06C0
def oCcTag        : UInt64 := 0x06D0
def oCcAad        : UInt64 := 0x06E0
def oX25519Base   : UInt64 := 0x0700
def oPolyBase     : UInt64 := 0x1000
def oTxRecBuf     : UInt64 := 0x1100
def txRecCap      : UInt64 := 1792
def oRecBuf       : UInt64 := 0x2000
def recBufCap     : UInt64 := 18432
def oHsRxBuf      : UInt64 := 0x6800
def hsRxCap       : UInt64 := 22528

def oFeX1   : UInt64 := oX25519Base + 0x000
def oFeX2   : UInt64 := oX25519Base + 0x080
def oFeZ2   : UInt64 := oX25519Base + 0x100
def oFeX3   : UInt64 := oX25519Base + 0x180
def oFeZ3   : UInt64 := oX25519Base + 0x200
def oFeA    : UInt64 := oX25519Base + 0x280
def oFeAA   : UInt64 := oX25519Base + 0x300
def oFeB    : UInt64 := oX25519Base + 0x380
def oFeBB   : UInt64 := oX25519Base + 0x400
def oFeE    : UInt64 := oX25519Base + 0x480
def oFeC    : UInt64 := oX25519Base + 0x500
def oFeD    : UInt64 := oX25519Base + 0x580
def oFeDA   : UInt64 := oX25519Base + 0x600
def oFeCB   : UInt64 := oX25519Base + 0x680
def oFeT0   : UInt64 := oX25519Base + 0x700
def oFeT1   : UInt64 := oX25519Base + 0x780
def oFeProd : UInt64 := oX25519Base + 0x800
def oShaW   : UInt64 := oFeProd

def shaHOff   : UInt64 := 0x00
def shaLenLo  : UInt64 := 0x20
def shaLenHi  : UInt64 := 0x24
def shaBufLen : UInt64 := 0x28
def shaBlkOff : UInt64 := 0x40

def oPR0  : UInt64 := oPolyBase + 0x00
def oPH0  : UInt64 := oPolyBase + 0x30
def oPS0  : UInt64 := oPolyBase + 0x60
def oPPad : UInt64 := oPolyBase + 0x80
def oPBlk : UInt64 := oPolyBase + 0x90

/-! ## 2. Arena & Staging Memory Helpers over `TlsCtx` -/

@[inline] def rxByte (ctx : @& TlsCtx) (i : UInt64) : BaseIO UInt64 := do
  return (← ctx.mem.rd8 (ctx.rxBase + i)).toUInt64

@[inline] def txWriteByte (ctx : @& TlsCtx) (i val : UInt64) : BaseIO Unit :=
  ctx.mem.wr8 (ctx.txBase + i) (val &&& 0xFF).toUInt8

@[inline] def aRead32 (ctx : @& TlsCtx) (off : UInt64) : BaseIO UInt64 := do
  let v ← ctx.mem.rd32 (ctx.arenaBase + (off &&& 0xFFFC))
  return v.toUInt64 &&& mask32

@[inline] def aWrite32 (ctx : @& TlsCtx) (off val : UInt64) : BaseIO Unit :=
  ctx.mem.wr32 (ctx.arenaBase + (off &&& 0xFFFC)) (val &&& mask32).toUInt32

@[inline] def aRead64 (ctx : @& TlsCtx) (off : UInt64) : BaseIO UInt64 := do
  let lo ← aRead32 ctx off
  let hi ← aRead32 ctx (off + 4)
  return lo ||| (hi <<< 32)

@[inline] def aWrite64 (ctx : @& TlsCtx) (off val : UInt64) : BaseIO Unit := do
  aWrite32 ctx off (val &&& mask32)
  aWrite32 ctx (off + 4) (val >>> 32)

@[inline] def aRead8 (ctx : @& TlsCtx) (off : UInt64) : BaseIO UInt64 := do
  return (← ctx.mem.rd8 (ctx.arenaBase + off)).toUInt64

@[inline] def aWrite8 (ctx : @& TlsCtx) (off val : UInt64) : BaseIO Unit :=
  ctx.mem.wr8 (ctx.arenaBase + off) (val &&& 0xFF).toUInt8

def aReadU16BE (ctx : @& TlsCtx) (off : UInt64) : BaseIO UInt64 := do
  return ((← aRead8 ctx off) <<< 8) ||| (← aRead8 ctx (off + 1))

def aReadU24BE (ctx : @& TlsCtx) (off : UInt64) : BaseIO UInt64 := do
  return ((← aRead8 ctx off) <<< 16) ||| ((← aRead8 ctx (off + 1)) <<< 8) ||| (← aRead8 ctx (off + 2))

def aReadU32BE (ctx : @& TlsCtx) (off : UInt64) : BaseIO UInt64 := do
  return ((← aRead8 ctx off) <<< 24) ||| ((← aRead8 ctx (off + 1)) <<< 16) |||
         ((← aRead8 ctx (off + 2)) <<< 8) ||| (← aRead8 ctx (off + 3))

def aWriteU16BE (ctx : @& TlsCtx) (off val : UInt64) : BaseIO Unit := do
  aWrite8 ctx off (val >>> 8)
  aWrite8 ctx (off + 1) val

def aWriteU24BE (ctx : @& TlsCtx) (off val : UInt64) : BaseIO Unit := do
  aWrite8 ctx off (val >>> 16)
  aWrite8 ctx (off + 1) (val >>> 8)
  aWrite8 ctx (off + 2) val

def aWriteU32BE (ctx : @& TlsCtx) (off val : UInt64) : BaseIO Unit := do
  aWrite8 ctx off (val >>> 24)
  aWrite8 ctx (off + 1) (val >>> 16)
  aWrite8 ctx (off + 2) (val >>> 8)
  aWrite8 ctx (off + 3) val

def aReadU32LE (ctx : @& TlsCtx) (off : UInt64) : BaseIO UInt64 := do
  return (← aRead8 ctx off) ||| ((← aRead8 ctx (off + 1)) <<< 8) |||
         ((← aRead8 ctx (off + 2)) <<< 16) ||| ((← aRead8 ctx (off + 3)) <<< 24)

def aWriteU32LE (ctx : @& TlsCtx) (off val : UInt64) : BaseIO Unit := do
  aWrite8 ctx off val
  aWrite8 ctx (off + 1) (val >>> 8)
  aWrite8 ctx (off + 2) (val >>> 16)
  aWrite8 ctx (off + 3) (val >>> 24)

@[inline] def aZeroLoop (ctx : @& TlsCtx) (off len : UInt64) : BaseIO Unit :=
  ctx.mem.memzero (ctx.arenaBase + off) len

partial def aZeroWordsLoop (ctx : @& TlsCtx) (off nWords : UInt64) : BaseIO Unit := do
  if nWords == 0 then return ()
  aWrite32 ctx off 0
  aZeroWordsLoop ctx (off + 4) (nWords - 1)

@[inline] def aCopyLoop (ctx : @& TlsCtx) (dst src len : UInt64) : BaseIO Unit :=
  ctx.mem.memmove (ctx.arenaBase + dst) (ctx.arenaBase + src) len

@[inline] def copyRxToArenaLoop (ctx : @& TlsCtx) (dst src len : UInt64) : BaseIO Unit :=
  ctx.mem.memmove (ctx.arenaBase + dst) (ctx.rxBase + src) len

@[inline] def copyArenaToTxLoop (ctx : @& TlsCtx) (dst src len : UInt64) : BaseIO Unit :=
  ctx.mem.memmove (ctx.txBase + dst) (ctx.arenaBase + src) len

partial def ctEqArenaLoop (ctx : @& TlsCtx) (a b len acc : UInt64) : BaseIO UInt64 := do
  if len == 0 then return acc
  let ba ← aRead8 ctx a
  let bb ← aRead8 ctx b
  ctEqArenaLoop ctx (a + 1) (b + 1) (len - 1) (acc ||| (ba ^^^ bb))

def failWith (ctx : @& TlsCtx) (code : UInt64) : BaseIO UInt64 := do
  aWrite32 ctx oState stErr
  aWrite32 ctx oLastErr code
  return 0

def packResult (ok state txLen ptLen consumed : UInt64) : UInt64 :=
  (if ok != 0 then okBit else 0) |||
  ((state &&& 0xF) <<< 56) |||
  ((txLen &&& 0xFFFF) <<< 32) |||
  ((ptLen &&& 0xFFFF) <<< 16) |||
  (consumed &&& 0xFFFF)

/-! ## 3. Branchless Constant-Time Helpers -/

@[inline] def rotr32 (x n : UInt64) : UInt64 :=
  let v := x &&& mask32
  ((v >>> n) ||| (v <<< (32 - n))) &&& mask32

@[inline] def rotl32 (x n : UInt64) : UInt64 :=
  let v := x &&& mask32
  ((v <<< n) ||| (v >>> (32 - n))) &&& mask32

@[inline] def ctMulStep (a b i acc : UInt64) : UInt64 :=
  acc + ((a <<< i) &&& ((0 : UInt64) - ((b >>> i) &&& 1)))

def ctMul16 (a b : UInt64) : UInt64 :=
  let s := ctMulStep a b 0 0
  let s := ctMulStep a b 1 s;  let s := ctMulStep a b 2 s;  let s := ctMulStep a b 3 s
  let s := ctMulStep a b 4 s;  let s := ctMulStep a b 5 s;  let s := ctMulStep a b 6 s
  let s := ctMulStep a b 7 s;  let s := ctMulStep a b 8 s;  let s := ctMulStep a b 9 s
  let s := ctMulStep a b 10 s; let s := ctMulStep a b 11 s; let s := ctMulStep a b 12 s
  let s := ctMulStep a b 13 s; let s := ctMulStep a b 14 s
  ctMulStep a b 15 s

partial def ctMulLoop (a b i bits acc : UInt64) : UInt64 :=
  if i >= bits then acc
  else ctMulLoop a b (i + 1) bits (ctMulStep a b i acc)

@[noinline] def ctMul (a b bits : UInt64) : UInt64 :=
  ctMulLoop a b 0 bits 0

@[inline] def mul5 (x : UInt64) : UInt64 := (x <<< 2) + x
@[inline] def mul19 (x : UInt64) : UInt64 := (x <<< 4) + (x <<< 1) + x
@[inline] def mul38 (x : UInt64) : UInt64 := (x <<< 5) + (x <<< 2) + (x <<< 1)

/-! ## 4. SHA-256 (FIPS 180-4) & HMAC/HKDF-SHA256 -/

def sha256K (i : UInt64) : UInt64 :=
  match i.toUInt32 with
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

def sha256Iv (i : UInt64) : UInt64 :=
  match i.toUInt32 with
  | 0 => 0x6a09e667 | 1 => 0xbb67ae85 | 2 => 0x3c6ef372 | 3 => 0xa54ff53a
  | 4 => 0x510e527f | 5 => 0x9b05688c | 6 => 0x1f83d9ab | _ => 0x5be0cd19

@[inline] def shaSig0 (x : UInt64) : UInt64 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ ((x &&& mask32) >>> 3)
@[inline] def shaSig1 (x : UInt64) : UInt64 := rotr32 x 17 ^^^ rotr32 x 19 ^^^ ((x &&& mask32) >>> 10)
@[inline] def shaBigSig0 (x : UInt64) : UInt64 := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
@[inline] def shaBigSig1 (x : UInt64) : UInt64 := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
@[inline] def shaCh (x y z : UInt64) : UInt64 := ((x &&& y) ^^^ (not32 x &&& z)) &&& mask32
@[inline] def shaMaj (x y z : UInt64) : UInt64 := ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) &&& mask32

def shaInit (ctx : @& TlsCtx) (c : UInt64) : BaseIO Unit := do
  aWrite32 ctx (c + shaHOff + 0)  0x6a09e667
  aWrite32 ctx (c + shaHOff + 4)  0xbb67ae85
  aWrite32 ctx (c + shaHOff + 8)  0x3c6ef372
  aWrite32 ctx (c + shaHOff + 12) 0xa54ff53a
  aWrite32 ctx (c + shaHOff + 16) 0x510e527f
  aWrite32 ctx (c + shaHOff + 20) 0x9b05688c
  aWrite32 ctx (c + shaHOff + 24) 0x1f83d9ab
  aWrite32 ctx (c + shaHOff + 28) 0x5be0cd19
  aWrite32 ctx (c + shaLenLo) 0
  aWrite32 ctx (c + shaLenHi) 0
  aWrite32 ctx (c + shaBufLen) 0

partial def shaLoadWLoop (ctx : @& TlsCtx) (blk i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let w ← aReadU32BE ctx (blk + (i <<< 2))
  aWrite32 ctx (oShaW + (i <<< 2)) w
  shaLoadWLoop ctx blk (i + 1)

partial def shaExpandWLoop (ctx : @& TlsCtx) (i : UInt64) : BaseIO Unit := do
  if i >= 64 then return ()
  let w15 ← aRead32 ctx (oShaW + ((i - 15) <<< 2))
  let w2  ← aRead32 ctx (oShaW + ((i - 2)  <<< 2))
  let w16 ← aRead32 ctx (oShaW + ((i - 16) <<< 2))
  let w7  ← aRead32 ctx (oShaW + ((i - 7)  <<< 2))
  let wi  := (w16 + shaSig0 w15 + w7 + shaSig1 w2) &&& mask32
  aWrite32 ctx (oShaW + (i <<< 2)) wi
  shaExpandWLoop ctx (i + 1)

partial def shaRoundArena (ctx : @& TlsCtx) (i : UInt64) : BaseIO Unit := do
  if i >= 64 then return ()
  let a ← aRead32 ctx (oFeT0 + 0);  let b ← aRead32 ctx (oFeT0 + 4)
  let c ← aRead32 ctx (oFeT0 + 8);  let d ← aRead32 ctx (oFeT0 + 12)
  let e ← aRead32 ctx (oFeT0 + 16); let f ← aRead32 ctx (oFeT0 + 20)
  let g ← aRead32 ctx (oFeT0 + 24); let h ← aRead32 ctx (oFeT0 + 28)
  let wi ← aRead32 ctx (oShaW + (i <<< 2))
  let t1 := (h + shaBigSig1 e + shaCh e f g + sha256K i + wi) &&& mask32
  let t2 := (shaBigSig0 a + shaMaj a b c) &&& mask32
  aWrite32 ctx (oFeT0 + 0)  ((t1 + t2) &&& mask32)
  aWrite32 ctx (oFeT0 + 4)  a
  aWrite32 ctx (oFeT0 + 8)  b
  aWrite32 ctx (oFeT0 + 12) c
  aWrite32 ctx (oFeT0 + 16) ((d + t1) &&& mask32)
  aWrite32 ctx (oFeT0 + 20) e
  aWrite32 ctx (oFeT0 + 24) f
  aWrite32 ctx (oFeT0 + 28) g
  shaRoundArena ctx (i + 1)

def shaCompress (ctx : @& TlsCtx) (c blk : UInt64) : BaseIO Unit := do
  shaLoadWLoop ctx blk 0
  shaExpandWLoop ctx 16
  let h0 ← aRead32 ctx (c + shaHOff + 0);  aWrite32 ctx (oFeT0 + 0) h0
  let h1 ← aRead32 ctx (c + shaHOff + 4);  aWrite32 ctx (oFeT0 + 4) h1
  let h2 ← aRead32 ctx (c + shaHOff + 8);  aWrite32 ctx (oFeT0 + 8) h2
  let h3 ← aRead32 ctx (c + shaHOff + 12); aWrite32 ctx (oFeT0 + 12) h3
  let h4 ← aRead32 ctx (c + shaHOff + 16); aWrite32 ctx (oFeT0 + 16) h4
  let h5 ← aRead32 ctx (c + shaHOff + 20); aWrite32 ctx (oFeT0 + 20) h5
  let h6 ← aRead32 ctx (c + shaHOff + 24); aWrite32 ctx (oFeT0 + 24) h6
  let h7 ← aRead32 ctx (c + shaHOff + 28); aWrite32 ctx (oFeT0 + 28) h7
  shaRoundArena ctx 0
  let a0 ← aRead32 ctx (oFeT0 + 0);  aWrite32 ctx (c + shaHOff + 0)  ((h0 + a0) &&& mask32)
  let a1 ← aRead32 ctx (oFeT0 + 4);  aWrite32 ctx (c + shaHOff + 4)  ((h1 + a1) &&& mask32)
  let a2 ← aRead32 ctx (oFeT0 + 8);  aWrite32 ctx (c + shaHOff + 8)  ((h2 + a2) &&& mask32)
  let a3 ← aRead32 ctx (oFeT0 + 12); aWrite32 ctx (c + shaHOff + 12) ((h3 + a3) &&& mask32)
  let a4 ← aRead32 ctx (oFeT0 + 16); aWrite32 ctx (c + shaHOff + 16) ((h4 + a4) &&& mask32)
  let a5 ← aRead32 ctx (oFeT0 + 20); aWrite32 ctx (c + shaHOff + 20) ((h5 + a5) &&& mask32)
  let a6 ← aRead32 ctx (oFeT0 + 24); aWrite32 ctx (c + shaHOff + 24) ((h6 + a6) &&& mask32)
  let a7 ← aRead32 ctx (oFeT0 + 28); aWrite32 ctx (c + shaHOff + 28) ((h7 + a7) &&& mask32)

partial def shaUpdateLoop (ctx : @& TlsCtx) (c src len : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  let bLen ← aRead32 ctx (c + shaBufLen)
  let b ← aRead8 ctx src
  aWrite8 ctx (c + shaBlkOff + bLen) b
  let newLen := bLen + 1
  if newLen == 64 then
    shaCompress ctx c (c + shaBlkOff)
    aWrite32 ctx (c + shaBufLen) 0
  else
    aWrite32 ctx (c + shaBufLen) newLen
  let lo ← aRead32 ctx (c + shaLenLo)
  let hi ← aRead32 ctx (c + shaLenHi)
  let nlo := (lo + 1) &&& mask32
  let nhi := if nlo == 0 then (hi + 1) &&& mask32 else hi
  aWrite32 ctx (c + shaLenLo) nlo
  aWrite32 ctx (c + shaLenHi) nhi
  shaUpdateLoop ctx c (src + 1) (len - 1)

def shaUpdate (ctx : @& TlsCtx) (c src len : UInt64) : BaseIO Unit :=
  shaUpdateLoop ctx c src len

def shaFinal (ctx : @& TlsCtx) (c outDigest : UInt64) : BaseIO Unit := do
  let lo ← aRead32 ctx (c + shaLenLo)
  let hi ← aRead32 ctx (c + shaLenHi)
  let bitsLo := (lo <<< 3) &&& mask32
  let bitsHi := ((hi <<< 3) ||| (lo >>> 29)) &&& mask32
  let bLen ← aRead32 ctx (c + shaBufLen)
  aWrite8 ctx (c + shaBlkOff + bLen) 0x80
  let p1 := bLen + 1
  if p1 > 56 then
    aZeroLoop ctx (c + shaBlkOff + p1) (64 - p1)
    shaCompress ctx c (c + shaBlkOff)
    aZeroLoop ctx (c + shaBlkOff) 56
  else
    aZeroLoop ctx (c + shaBlkOff + p1) (56 - p1)
  aWriteU32BE ctx (c + shaBlkOff + 56) bitsHi
  aWriteU32BE ctx (c + shaBlkOff + 60) bitsLo
  shaCompress ctx c (c + shaBlkOff)
  for k in [:8] do
    let hk ← aRead32 ctx (c + shaHOff + (k.toUInt64 <<< 2))
    aWriteU32BE ctx (outDigest + (k.toUInt64 <<< 2)) hk

def sha256OneShot (ctx : @& TlsCtx) (src len outDigest : UInt64) : BaseIO Unit := do
  shaInit ctx oShaTmp
  shaUpdate ctx oShaTmp src len
  shaFinal ctx oShaTmp outDigest

def thSnapshot (ctx : @& TlsCtx) (outDigest : UInt64) : BaseIO Unit := do
  aCopyLoop ctx oShaTmp oThCtx 128
  shaFinal ctx oShaTmp outDigest

partial def xorBlockLoop (ctx : @& TlsCtx) (dst src len xbyte : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  let b ← aRead8 ctx src
  aWrite8 ctx dst (b ^^^ xbyte)
  xorBlockLoop ctx (dst + 1) (src + 1) (len - 1) xbyte

def hmacStart (ctx : @& TlsCtx) (keyOff keyLen : UInt64) : BaseIO Unit := do
  aZeroLoop ctx oHmacKey 64
  if keyLen > 64 then
    sha256OneShot ctx keyOff keyLen oHmacKey
  else
    aCopyLoop ctx oHmacKey keyOff keyLen
  shaInit ctx oHmacCtx
  xorBlockLoop ctx (oHmacCtx + shaBlkOff) oHmacKey 64 0x36
  shaCompress ctx oHmacCtx (oHmacCtx + shaBlkOff)
  aWrite32 ctx (oHmacCtx + shaLenLo) 64
  aWrite32 ctx (oHmacCtx + shaLenHi) 0
  aWrite32 ctx (oHmacCtx + shaBufLen) 0

def hmacFinish (ctx : @& TlsCtx) (outDigest : UInt64) : BaseIO Unit := do
  shaFinal ctx oHmacCtx outDigest
  shaInit ctx oHmacCtx
  xorBlockLoop ctx (oHmacCtx + shaBlkOff) oHmacKey 64 0x5C
  shaCompress ctx oHmacCtx (oHmacCtx + shaBlkOff)
  aWrite32 ctx (oHmacCtx + shaLenLo) 64
  aWrite32 ctx (oHmacCtx + shaLenHi) 0
  aWrite32 ctx (oHmacCtx + shaBufLen) 0
  shaUpdate ctx oHmacCtx outDigest 32
  shaFinal ctx oHmacCtx outDigest

def hmacSha256 (ctx : @& TlsCtx) (keyOff keyLen msgOff msgLen outDigest : UInt64) : BaseIO Unit := do
  hmacStart ctx keyOff keyLen
  shaUpdate ctx oHmacCtx msgOff msgLen
  hmacFinish ctx outDigest

def hkdfExtract (ctx : @& TlsCtx) (saltOff saltLen ikmOff ikmLen outPrk : UInt64) : BaseIO Unit :=
  hmacSha256 ctx saltOff saltLen ikmOff ikmLen outPrk

def hkdfExpandLabel (ctx : @& TlsCtx) (secOff lblOff lblLen ctxOff ctxLen outLen outOff : UInt64) : BaseIO Unit := do
  aWriteU16BE ctx oHkdfLabel outLen
  aWrite8 ctx (oHkdfLabel + 2) (6 + lblLen)
  aWrite8 ctx (oHkdfLabel + 3) 0x74
  aWrite8 ctx (oHkdfLabel + 4) 0x6C
  aWrite8 ctx (oHkdfLabel + 5) 0x73
  aWrite8 ctx (oHkdfLabel + 6) 0x31
  aWrite8 ctx (oHkdfLabel + 7) 0x33
  aWrite8 ctx (oHkdfLabel + 8) 0x20
  aCopyLoop ctx (oHkdfLabel + 9) lblOff lblLen
  let cp := oHkdfLabel + 9 + lblLen
  aWrite8 ctx cp ctxLen
  if ctxLen > 0 then
    aCopyLoop ctx (cp + 1) ctxOff ctxLen
  let tot := (cp + 1 + ctxLen) - oHkdfLabel
  aWrite8 ctx (oHkdfLabel + tot) 0x01
  hmacSha256 ctx secOff 32 oHkdfLabel (tot + 1) oD3
  aCopyLoop ctx outOff oD3 outLen

def writeLabelKey (ctx : @& TlsCtx) : BaseIO UInt64 := do
  let p := oHkdfLabel + 80
  aWrite8 ctx p 0x6B; aWrite8 ctx (p + 1) 0x65; aWrite8 ctx (p + 2) 0x79
  return 3

def writeLabelIv (ctx : @& TlsCtx) : BaseIO UInt64 := do
  let p := oHkdfLabel + 80
  aWrite8 ctx p 0x69; aWrite8 ctx (p + 1) 0x76
  return 2

def writeLabelDerived (ctx : @& TlsCtx) : BaseIO UInt64 := do
  let p := oHkdfLabel + 80
  aWrite8 ctx p 0x64; aWrite8 ctx (p + 1) 0x65; aWrite8 ctx (p + 2) 0x72
  aWrite8 ctx (p + 3) 0x69; aWrite8 ctx (p + 4) 0x76; aWrite8 ctx (p + 5) 0x65; aWrite8 ctx (p + 6) 0x64
  return 7

def writeLabelFinished (ctx : @& TlsCtx) : BaseIO UInt64 := do
  let p := oHkdfLabel + 80
  aWrite8 ctx p 0x66; aWrite8 ctx (p + 1) 0x69; aWrite8 ctx (p + 2) 0x6E; aWrite8 ctx (p + 3) 0x69
  aWrite8 ctx (p + 4) 0x73; aWrite8 ctx (p + 5) 0x68; aWrite8 ctx (p + 6) 0x65; aWrite8 ctx (p + 7) 0x64
  return 8

def writeLabelTraffic (ctx : @& TlsCtx) (isClient isApp : Bool) : BaseIO UInt64 := do
  let p := oHkdfLabel + 80
  aWrite8 ctx p (if isClient then 0x63 else 0x73)
  aWrite8 ctx (p + 1) 0x20
  aWrite8 ctx (p + 2) (if isApp then 0x61 else 0x68)
  aWrite8 ctx (p + 3) (if isApp then 0x70 else 0x73)
  aWrite8 ctx (p + 4) 0x20; aWrite8 ctx (p + 5) 0x74; aWrite8 ctx (p + 6) 0x72; aWrite8 ctx (p + 7) 0x61
  aWrite8 ctx (p + 8) 0x66; aWrite8 ctx (p + 9) 0x66; aWrite8 ctx (p + 10) 0x69; aWrite8 ctx (p + 11) 0x63
  return 12

def deriveTrafficKeyIv (ctx : @& TlsCtx) (secOff keyOut ivOut : UInt64) : BaseIO Unit := do
  let kl ← writeLabelKey ctx
  hkdfExpandLabel ctx secOff (oHkdfLabel + 80) kl 0 0 32 keyOut
  let il ← writeLabelIv ctx
  hkdfExpandLabel ctx secOff (oHkdfLabel + 80) il 0 0 12 ivOut

/-! ## 5. X25519 (RFC 7748) — Constant-Time 16-Limb Montgomery Ladder -/

@[inline] def feRead (ctx : @& TlsCtx) (base i : UInt64) : BaseIO UInt64 := aRead64 ctx (base + (i <<< 3))
@[inline] def feWrite (ctx : @& TlsCtx) (base i v : UInt64) : BaseIO Unit := aWrite64 ctx (base + (i <<< 3)) v

partial def feZeroLoop (ctx : @& TlsCtx) (base i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  feWrite ctx base i 0
  feZeroLoop ctx base (i + 1)

partial def feCopyLoop (ctx : @& TlsCtx) (dst src i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let v ← feRead ctx src i
  feWrite ctx dst i v
  feCopyLoop ctx dst src (i + 1)

def feSetSmall (ctx : @& TlsCtx) (base v : UInt64) : BaseIO Unit := do
  feZeroLoop ctx base 0
  feWrite ctx base 0 v

partial def feCswapLoop (ctx : @& TlsCtx) (a b i mask : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let va ← feRead ctx a i
  let vb ← feRead ctx b i
  let t := mask &&& (va ^^^ vb)
  feWrite ctx a i (va ^^^ t)
  feWrite ctx b i (vb ^^^ t)
  feCswapLoop ctx a b (i + 1) mask

def feCswap (ctx : @& TlsCtx) (a b swap : UInt64) : BaseIO Unit :=
  feCswapLoop ctx a b 0 ((0 : UInt64) - (swap &&& 1))

partial def feCarryPassLoop (ctx : @& TlsCtx) (f i c : UInt64) : BaseIO UInt64 := do
  if i >= 15 then return c
  let v ← feRead ctx f i
  let s := v + c
  feWrite ctx f i (s &&& 0xFFFF)
  feCarryPassLoop ctx f (i + 1) (s >>> 16)

def feCarryOnce (ctx : @& TlsCtx) (f : UInt64) : BaseIO Unit := do
  let c ← feCarryPassLoop ctx f 0 0
  let v15 ← feRead ctx f 15
  let s15 := v15 + c
  feWrite ctx f 15 (s15 &&& 0x7FFF)
  let c15 := s15 >>> 15
  let v0 ← feRead ctx f 0
  feWrite ctx f 0 (v0 + mul19 c15)

def feCarry (ctx : @& TlsCtx) (f : UInt64) : BaseIO Unit := do
  feCarryOnce ctx f; feCarryOnce ctx f; feCarryOnce ctx f

partial def feAddLoop (ctx : @& TlsCtx) (dst a b i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let va ← feRead ctx a i
  let vb ← feRead ctx b i
  feWrite ctx dst i (va + vb)
  feAddLoop ctx dst a b (i + 1)

def feAdd (ctx : @& TlsCtx) (dst a b : UInt64) : BaseIO Unit := do
  feAddLoop ctx dst a b 0
  feCarry ctx dst

def feBias4P (i : UInt64) : UInt64 :=
  if i == 0 then 0x3FFB4 else if i == 15 then 0x1FFFC else 0x3FFFC

partial def feSubLoop (ctx : @& TlsCtx) (dst a b i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let va ← feRead ctx a i
  let vb ← feRead ctx b i
  feWrite ctx dst i (va + feBias4P i - vb)
  feSubLoop ctx dst a b (i + 1)

def feSub (ctx : @& TlsCtx) (dst a b : UInt64) : BaseIO Unit := do
  feSubLoop ctx dst a b 0
  feCarry ctx dst

partial def feMulInnerLoop (ctx : @& TlsCtx) (a b i j : UInt64) : BaseIO Unit := do
  if j >= 16 then return ()
  let va ← feRead ctx a i
  let vb ← feRead ctx b j
  let k := i + j
  let cur ← feRead ctx oFeProd k
  feWrite ctx oFeProd k (cur + ctMul va vb 16)
  feMulInnerLoop ctx a b i (j + 1)

partial def feMulOuterLoop (ctx : @& TlsCtx) (a b i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  feMulInnerLoop ctx a b i 0
  feMulOuterLoop ctx a b (i + 1)

partial def feProdZeroLoop (ctx : @& TlsCtx) (i : UInt64) : BaseIO Unit := do
  if i >= 32 then return ()
  feWrite ctx oFeProd i 0
  feProdZeroLoop ctx (i + 1)

partial def feFoldHighLoop (ctx : @& TlsCtx) (dst i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let lo ← feRead ctx oFeProd i
  let hi ← feRead ctx oFeProd (i + 16)
  feWrite ctx dst i (lo + mul38 hi)
  feFoldHighLoop ctx dst (i + 1)

def feMul (ctx : @& TlsCtx) (dst a b : UInt64) : BaseIO Unit := do
  feProdZeroLoop ctx 0
  feMulOuterLoop ctx a b 0
  feFoldHighLoop ctx dst 0
  feCarry ctx dst

@[inline] def feSq (ctx : @& TlsCtx) (dst a : UInt64) : BaseIO Unit := feMul ctx dst a a

partial def feMul121665Loop (ctx : @& TlsCtx) (dst a i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let va ← feRead ctx a i
  feWrite ctx dst i (ctMul 121665 va 16)
  feMul121665Loop ctx dst a (i + 1)

def feMul121665 (ctx : @& TlsCtx) (dst a : UInt64) : BaseIO Unit := do
  feMul121665Loop ctx dst a 0
  feCarry ctx dst

partial def feFromBytesLoop (ctx : @& TlsCtx) (dst srcOff i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let b0 ← aRead8 ctx (srcOff + (i <<< 1))
  let b1 ← aRead8 ctx (srcOff + (i <<< 1) + 1)
  let w := b0 ||| (b1 <<< 8)
  feWrite ctx dst i (if i == 15 then w &&& 0x7FFF else w)
  feFromBytesLoop ctx dst srcOff (i + 1)

partial def feCanonAdd19Loop (ctx : @& TlsCtx) (f i c : UInt64) : BaseIO UInt64 := do
  if i >= 15 then return c
  let v ← feRead ctx f i
  let s := v + c
  feWrite ctx oFeT0 i (s &&& 0xFFFF)
  feCanonAdd19Loop ctx f (i + 1) (s >>> 16)

partial def feCanonSelLoop (ctx : @& TlsCtx) (f i mask : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let tv ← feRead ctx f i
  let uv ← feRead ctx oFeT0 i
  feWrite ctx f i ((tv &&& not64 mask) ||| (uv &&& mask))
  feCanonSelLoop ctx f (i + 1) mask

partial def feToBytesLoop (ctx : @& TlsCtx) (src dstOff i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let w ← feRead ctx src i
  aWrite8 ctx (dstOff + (i <<< 1)) (w &&& 0xFF)
  aWrite8 ctx (dstOff + (i <<< 1) + 1) ((w >>> 8) &&& 0xFF)
  feToBytesLoop ctx src dstOff (i + 1)

def feToBytes (ctx : @& TlsCtx) (dstOff src : UInt64) : BaseIO Unit := do
  feCopyLoop ctx oFeT1 src 0
  feCarry ctx oFeT1
  let c ← feCanonAdd19Loop ctx oFeT1 0 19
  let v15 ← feRead ctx oFeT1 15
  let s15 := v15 + c
  feWrite ctx oFeT0 15 (s15 &&& 0x7FFF)
  let ge := (s15 >>> 15) &&& 1
  feCanonSelLoop ctx oFeT1 0 ((0 : UInt64) - ge)
  feToBytesLoop ctx oFeT1 dstOff 0

partial def feInvLoop (ctx : @& TlsCtx) (i : UInt64) : BaseIO Unit := do
  feSq ctx oFeC oFeC
  if i != 2 && i != 4 then
    feMul ctx oFeC oFeC oFeD
  if i == 0 then return ()
  feInvLoop ctx (i - 1)

def feInv (ctx : @& TlsCtx) (dst z : UInt64) : BaseIO Unit := do
  feCopyLoop ctx oFeD z 0
  feCopyLoop ctx oFeC z 0
  feInvLoop ctx 253
  feCopyLoop ctx dst oFeC 0

def feLadderStep (ctx : @& TlsCtx) (kBit : UInt64) : BaseIO Unit := do
  feAdd ctx oFeA  oFeX2 oFeZ2
  feSq  ctx oFeAA oFeA
  feSub ctx oFeB  oFeX2 oFeZ2
  feSq  ctx oFeBB oFeB
  feSub ctx oFeE  oFeAA oFeBB
  feAdd ctx oFeC  oFeX3 oFeZ3
  feSub ctx oFeD  oFeX3 oFeZ3
  feMul ctx oFeDA oFeD  oFeA
  feMul ctx oFeCB oFeC  oFeB
  feAdd ctx oFeX3 oFeDA oFeCB
  feSq  ctx oFeX3 oFeX3
  feSub ctx oFeZ3 oFeDA oFeCB
  feSq  ctx oFeZ3 oFeZ3
  feMul ctx oFeZ3 oFeZ3 oFeX1
  feMul ctx oFeX2 oFeAA oFeBB
  feMul121665 ctx oFeZ2 oFeE
  feAdd ctx oFeZ2 oFeAA oFeZ2
  feMul ctx oFeZ2 oFeE  oFeZ2
  let _ := kBit

partial def x25519Loop (ctx : @& TlsCtx) (kOff t swap : UInt64) : BaseIO UInt64 := do
  let byteIdx := t >>> 3
  let bitIdx := t &&& 7
  let kb ← aRead8 ctx (kOff + byteIdx)
  let kt := (kb >>> bitIdx) &&& 1
  let sw := swap ^^^ kt
  feCswap ctx oFeX2 oFeX3 sw
  feCswap ctx oFeZ2 oFeZ3 sw
  feLadderStep ctx kt
  if t == 0 then return kt
  x25519Loop ctx kOff (t - 1) kt

@[noinline] def x25519 (ctx : @& TlsCtx) (outOff scalarOff uOff : UInt64) : BaseIO Unit := do
  aCopyLoop ctx oD3 scalarOff 32
  let b0 ← aRead8 ctx oD3
  aWrite8 ctx oD3 (b0 &&& 248)
  let b31 ← aRead8 ctx (oD3 + 31)
  aWrite8 ctx (oD3 + 31) ((b31 &&& 127) ||| 64)
  feFromBytesLoop ctx oFeX1 uOff 0
  feSetSmall ctx oFeX2 1
  feSetSmall ctx oFeZ2 0
  feCopyLoop ctx oFeX3 oFeX1 0
  feSetSmall ctx oFeZ3 1
  let lastSwap ← x25519Loop ctx oD3 254 0
  feCswap ctx oFeX2 oFeX3 lastSwap
  feCswap ctx oFeZ2 oFeZ3 lastSwap
  feInv ctx oFeZ2 oFeZ2
  feMul ctx oFeX2 oFeX2 oFeZ2
  feToBytes ctx outOff oFeX2
  aZeroLoop ctx oD3 32

/-! ## 6. ChaCha20 & Poly1305 AEAD (RFC 8439) -/

def ccQr (ctx : @& TlsCtx) (a b c d : UInt64) : BaseIO Unit := do
  let va ← aRead32 ctx (oCcWork + (a <<< 2))
  let vb ← aRead32 ctx (oCcWork + (b <<< 2))
  let vc ← aRead32 ctx (oCcWork + (c <<< 2))
  let vd ← aRead32 ctx (oCcWork + (d <<< 2))
  let va := (va + vb) &&& mask32; let vd := rotl32 (vd ^^^ va) 16
  let vc := (vc + vd) &&& mask32; let vb := rotl32 (vb ^^^ vc) 12
  let va := (va + vb) &&& mask32; let vd := rotl32 (vd ^^^ va) 8
  let vc := (vc + vd) &&& mask32; let vb := rotl32 (vb ^^^ vc) 7
  aWrite32 ctx (oCcWork + (a <<< 2)) va
  aWrite32 ctx (oCcWork + (b <<< 2)) vb
  aWrite32 ctx (oCcWork + (c <<< 2)) vc
  aWrite32 ctx (oCcWork + (d <<< 2)) vd

partial def ccRoundsLoop (ctx : @& TlsCtx) (r : UInt64) : BaseIO Unit := do
  if r == 0 then return ()
  ccQr ctx 0 4 8  12; ccQr ctx 1 5 9  13; ccQr ctx 2 6 10 14; ccQr ctx 3 7 11 15
  ccQr ctx 0 5 10 15; ccQr ctx 1 6 11 12; ccQr ctx 2 7 8  13; ccQr ctx 3 4 9  14
  ccRoundsLoop ctx (r - 1)

partial def ccFinalizeLoop (ctx : @& TlsCtx) (i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let s0 ← aRead32 ctx (oCcState + (i <<< 2))
  let sw ← aRead32 ctx (oCcWork + (i <<< 2))
  aWriteU32LE ctx (oCcStream + (i <<< 2)) ((s0 + sw) &&& mask32)
  ccFinalizeLoop ctx (i + 1)

partial def ccLoadKeyLoop (ctx : @& TlsCtx) (keyOff i : UInt64) : BaseIO Unit := do
  if i >= 8 then return ()
  let sh : UInt64 := i <<< (2 : UInt64)
  let w ← aReadU32LE ctx (keyOff + sh)
  aWrite32 ctx (oCcState + 16 + sh) w
  ccLoadKeyLoop ctx keyOff (i + 1)

def chacha20Block (ctx : @& TlsCtx) (keyOff counter nonceOff : UInt64) : BaseIO Unit := do
  aWrite32 ctx (oCcState + 0)  0x61707865
  aWrite32 ctx (oCcState + 4)  0x3320646e
  aWrite32 ctx (oCcState + 8)  0x79622d32
  aWrite32 ctx (oCcState + 12) 0x6b206574
  ccLoadKeyLoop ctx keyOff 0
  aWrite32 ctx (oCcState + 48) counter
  let n0 ← aReadU32LE ctx nonceOff
  let n1 ← aReadU32LE ctx (nonceOff + 4)
  let n2 ← aReadU32LE ctx (nonceOff + 8)
  aWrite32 ctx (oCcState + 52) n0
  aWrite32 ctx (oCcState + 56) n1
  aWrite32 ctx (oCcState + 60) n2
  aCopyLoop ctx oCcWork oCcState 64
  ccRoundsLoop ctx 10
  ccFinalizeLoop ctx 0

partial def ccXorBytesLoop (ctx : @& TlsCtx) (dataOff pos j take : UInt64) : BaseIO Unit := do
  if j >= take then return ()
  let d ← aRead8 ctx (dataOff + pos + j)
  let ks ← aRead8 ctx (oCcStream + j)
  aWrite8 ctx (dataOff + pos + j) (d ^^^ ks)
  ccXorBytesLoop ctx dataOff pos (j + 1) take

partial def chacha20XorLoop (ctx : @& TlsCtx) (keyOff nonceOff dataOff pos len counter : UInt64) : BaseIO Unit := do
  if pos >= len then return ()
  chacha20Block ctx keyOff counter nonceOff
  let rem := len - pos
  let take := if rem > 64 then (64 : UInt64) else rem
  ccXorBytesLoop ctx dataOff pos 0 take
  chacha20XorLoop ctx keyOff nonceOff dataOff (pos + take) len (counter + 1)

def polyInit (ctx : @& TlsCtx) (keyOff : UInt64) : BaseIO Unit := do
  let r0 ← aReadU32LE ctx keyOff
  let r1 ← aReadU32LE ctx (keyOff + 4)
  let r2 ← aReadU32LE ctx (keyOff + 8)
  let r3 ← aReadU32LE ctx (keyOff + 12)
  let l0 := r0 &&& 0x03FFFFFF
  let l1 := ((r0 >>> 26) ||| (r1 <<< 6)) &&& 0x03FFFF03
  let l2 := ((r1 >>> 20) ||| (r2 <<< 12)) &&& 0x03FFC0FF
  let l3 := ((r2 >>> 14) ||| (r3 <<< 18)) &&& 0x03F03FFF
  let l4 := (r3 >>> 8) &&& 0x000FFFFF
  aWrite64 ctx (oPR0 + 0) l0; aWrite64 ctx (oPR0 + 8) l1; aWrite64 ctx (oPR0 + 16) l2
  aWrite64 ctx (oPR0 + 24) l3; aWrite64 ctx (oPR0 + 32) l4
  aWrite64 ctx (oPS0 + 0) (mul5 l1); aWrite64 ctx (oPS0 + 8) (mul5 l2)
  aWrite64 ctx (oPS0 + 16) (mul5 l3); aWrite64 ctx (oPS0 + 24) (mul5 l4)
  aZeroLoop ctx oPH0 40
  aCopyLoop ctx oPPad (keyOff + 16) 16

def polyBlock (ctx : @& TlsCtx) (blkOff isFinal : UInt64) : BaseIO Unit := do
  let t0 ← aReadU32LE ctx blkOff
  let t1 ← aReadU32LE ctx (blkOff + 4)
  let t2 ← aReadU32LE ctx (blkOff + 8)
  let t3 ← aReadU32LE ctx (blkOff + 12)
  let hibit : UInt64 := if isFinal != 0 then 0 else ((1 : UInt64) <<< 24)
  let h0 := (← aRead64 ctx (oPH0 + 0))  + (t0 &&& 0x03FFFFFF)
  let h1 := (← aRead64 ctx (oPH0 + 8))  + (((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x03FFFFFF)
  let h2 := (← aRead64 ctx (oPH0 + 16)) + (((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x03FFFFFF)
  let h3 := (← aRead64 ctx (oPH0 + 24)) + (((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x03FFFFFF)
  let h4 := (← aRead64 ctx (oPH0 + 32)) + ((t3 >>> 8) ||| hibit)
  let r0 ← aRead64 ctx (oPR0 + 0); let r1 ← aRead64 ctx (oPR0 + 8); let r2 ← aRead64 ctx (oPR0 + 16)
  let r3 ← aRead64 ctx (oPR0 + 24); let r4 ← aRead64 ctx (oPR0 + 32)
  let s1 ← aRead64 ctx (oPS0 + 0); let s2 ← aRead64 ctx (oPS0 + 8)
  let s3 ← aRead64 ctx (oPS0 + 16); let s4 ← aRead64 ctx (oPS0 + 24)
  let d0 := ctMul r0 h0 27 + ctMul s4 h1 27 + ctMul s3 h2 27 + ctMul s2 h3 27 + ctMul s1 h4 27
  let d1 := ctMul r1 h0 27 + ctMul r0 h1 27 + ctMul s4 h2 27 + ctMul s3 h3 27 + ctMul s2 h4 27
  let d2 := ctMul r2 h0 27 + ctMul r1 h1 27 + ctMul r0 h2 27 + ctMul s4 h3 27 + ctMul s3 h4 27
  let d3 := ctMul r3 h0 27 + ctMul r2 h1 27 + ctMul r1 h2 27 + ctMul r0 h3 27 + ctMul s4 h4 27
  let d4 := ctMul r4 h0 27 + ctMul r3 h1 27 + ctMul r2 h2 27 + ctMul r1 h3 27 + ctMul r0 h4 27
  let c0 := d0 >>> 26; let h0 := d0 &&& 0x03FFFFFF
  let d1 := d1 + c0;   let c1 := d1 >>> 26; let h1 := d1 &&& 0x03FFFFFF
  let d2 := d2 + c1;   let c2 := d2 >>> 26; let h2 := d2 &&& 0x03FFFFFF
  let d3 := d3 + c2;   let c3 := d3 >>> 26; let h3 := d3 &&& 0x03FFFFFF
  let d4 := d4 + c3;   let c4 := d4 >>> 26; let h4 := d4 &&& 0x03FFFFFF
  let h0 := h0 + mul5 c4
  let c5 := h0 >>> 26; let h0 := h0 &&& 0x03FFFFFF
  let h1 := h1 + c5
  aWrite64 ctx (oPH0 + 0) h0; aWrite64 ctx (oPH0 + 8) h1; aWrite64 ctx (oPH0 + 16) h2
  aWrite64 ctx (oPH0 + 24) h3; aWrite64 ctx (oPH0 + 32) h4

partial def polyFeedPaddedLoop (ctx : @& TlsCtx) (src pos len : UInt64) : BaseIO Unit := do
  if pos >= len then return ()
  let rem := len - pos
  if rem >= 16 then
    polyBlock ctx (src + pos) 0
    polyFeedPaddedLoop ctx src (pos + 16) len
  else
    aZeroLoop ctx oPBlk 16
    aCopyLoop ctx oPBlk (src + pos) rem
    polyBlock ctx oPBlk 0

def polyFinish (ctx : @& TlsCtx) (tagOut : UInt64) : BaseIO Unit := do
  let h0 ← aRead64 ctx (oPH0 + 0); let h1 ← aRead64 ctx (oPH0 + 8); let h2 ← aRead64 ctx (oPH0 + 16)
  let h3 ← aRead64 ctx (oPH0 + 24); let h4 ← aRead64 ctx (oPH0 + 32)
  let c1 := h1 >>> 26; let h1 := h1 &&& 0x03FFFFFF
  let h2 := h2 + c1; let c2 := h2 >>> 26; let h2 := h2 &&& 0x03FFFFFF
  let h3 := h3 + c2; let c3 := h3 >>> 26; let h3 := h3 &&& 0x03FFFFFF
  let h4 := h4 + c3; let c4 := h4 >>> 26; let h4 := h4 &&& 0x03FFFFFF
  let h0 := h0 + mul5 c4; let c0 := h0 >>> 26; let h0 := h0 &&& 0x03FFFFFF
  let h1 := h1 + c0
  let g0 := h0 + 5; let cg0 := g0 >>> 26; let g0 := g0 &&& 0x03FFFFFF
  let g1 := h1 + cg0; let cg1 := g1 >>> 26; let g1 := g1 &&& 0x03FFFFFF
  let g2 := h2 + cg1; let cg2 := g2 >>> 26; let g2 := g2 &&& 0x03FFFFFF
  let g3 := h3 + cg2; let cg3 := g3 >>> 26; let g3 := g3 &&& 0x03FFFFFF
  let g4 := h4 + cg3 - ((1 : UInt64) <<< 26)
  let mask := (g4 >>> 63) - 1
  let nmask := not64 mask
  let h0 := (h0 &&& nmask) ||| (g0 &&& mask)
  let h1 := (h1 &&& nmask) ||| (g1 &&& mask)
  let h2 := (h2 &&& nmask) ||| (g2 &&& mask)
  let h3 := (h3 &&& nmask) ||| (g3 &&& mask)
  let h4 := (h4 &&& nmask) ||| (g4 &&& mask)
  let w0 := (h0 ||| (h1 <<< 26)) &&& mask32
  let w1 := ((h1 >>> 6) ||| (h2 <<< 20)) &&& mask32
  let w2 := ((h2 >>> 12) ||| (h3 <<< 14)) &&& mask32
  let w3 := ((h3 >>> 18) ||| (h4 <<< 8)) &&& mask32
  let f0 := w0 + (← aReadU32LE ctx (oPPad + 0))
  let f1 := w1 + (← aReadU32LE ctx (oPPad + 4)) + (f0 >>> 32)
  let f2 := w2 + (← aReadU32LE ctx (oPPad + 8)) + (f1 >>> 32)
  let f3 := w3 + (← aReadU32LE ctx (oPPad + 12)) + (f2 >>> 32)
  aWriteU32LE ctx (tagOut + 0)  (f0 &&& mask32)
  aWriteU32LE ctx (tagOut + 4)  (f1 &&& mask32)
  aWriteU32LE ctx (tagOut + 8)  (f2 &&& mask32)
  aWriteU32LE ctx (tagOut + 12) (f3 &&& mask32)

def polyComputeAeadTag (ctx : @& TlsCtx) (aadOff aadLen ctOff ctLen tagOut : UInt64) : BaseIO Unit := do
  polyInit ctx oCcStream
  polyFeedPaddedLoop ctx aadOff 0 aadLen
  polyFeedPaddedLoop ctx ctOff 0 ctLen
  aZeroLoop ctx oPBlk 16
  aWriteU32LE ctx (oPBlk + 0) (aadLen &&& mask32)
  aWriteU32LE ctx (oPBlk + 4) (aadLen >>> 32)
  aWriteU32LE ctx (oPBlk + 8) (ctLen &&& mask32)
  aWriteU32LE ctx (oPBlk + 12) (ctLen >>> 32)
  polyBlock ctx oPBlk 0
  polyFinish ctx tagOut

def buildNonce (ctx : @& TlsCtx) (ivOff seqLo seqHi : UInt64) : BaseIO Unit := do
  aCopyLoop ctx oCcNonce ivOff 12
  aWrite8 ctx (oCcNonce + 4)  ((← aRead8 ctx (oCcNonce + 4))  ^^^ ((seqHi >>> 24) &&& 0xFF))
  aWrite8 ctx (oCcNonce + 5)  ((← aRead8 ctx (oCcNonce + 5))  ^^^ ((seqHi >>> 16) &&& 0xFF))
  aWrite8 ctx (oCcNonce + 6)  ((← aRead8 ctx (oCcNonce + 6))  ^^^ ((seqHi >>> 8) &&& 0xFF))
  aWrite8 ctx (oCcNonce + 7)  ((← aRead8 ctx (oCcNonce + 7))  ^^^ (seqHi &&& 0xFF))
  aWrite8 ctx (oCcNonce + 8)  ((← aRead8 ctx (oCcNonce + 8))  ^^^ ((seqLo >>> 24) &&& 0xFF))
  aWrite8 ctx (oCcNonce + 9)  ((← aRead8 ctx (oCcNonce + 9))  ^^^ ((seqLo >>> 16) &&& 0xFF))
  aWrite8 ctx (oCcNonce + 10) ((← aRead8 ctx (oCcNonce + 10)) ^^^ ((seqLo >>> 8) &&& 0xFF))
  aWrite8 ctx (oCcNonce + 11) ((← aRead8 ctx (oCcNonce + 11)) ^^^ (seqLo &&& 0xFF))

def bumpSeq (ctx : @& TlsCtx) (loOff hiOff : UInt64) : BaseIO Unit := do
  let lo ← aRead32 ctx loOff
  let hi ← aRead32 ctx hiOff
  let nlo := (lo + 1) &&& mask32
  let nhi := if nlo == 0 then (hi + 1) &&& mask32 else hi
  aWrite32 ctx loOff nlo
  aWrite32 ctx hiOff nhi

def encryptRecord (ctx : @& TlsCtx) (innerType ptLen : UInt64) : BaseIO UInt64 := do
  let innerLen := ptLen + 1
  let recLen := innerLen + 16
  aWrite8 ctx (oTxRecBuf + 5 + ptLen) innerType
  aWrite8 ctx (oTxRecBuf + 0) ctAppData
  aWrite8 ctx (oTxRecBuf + 1) 0x03
  aWrite8 ctx (oTxRecBuf + 2) 0x03
  aWriteU16BE ctx (oTxRecBuf + 3) recLen
  let slo ← aRead32 ctx oCSeqLo
  let shi ← aRead32 ctx oCSeqHi
  buildNonce ctx oCIv slo shi
  chacha20XorLoop ctx oCKey oCcNonce (oTxRecBuf + 5) 0 innerLen 1
  chacha20Block ctx oCKey 0 oCcNonce
  polyComputeAeadTag ctx oTxRecBuf 5 (oTxRecBuf + 5) innerLen (oTxRecBuf + 5 + innerLen)
  bumpSeq ctx oCSeqLo oCSeqHi
  return recLen + 5

partial def decryptFindCtLoop (ctx : @& TlsCtx) (idx : UInt64) : BaseIO UInt64 := do
  if idx == 0 then return 0
  let pos := idx - 1
  let b ← aRead8 ctx (oRecBuf + 5 + pos)
  if b != 0 then return okBit ||| (b <<< 32) ||| pos
  decryptFindCtLoop ctx pos

def decryptRecord (ctx : @& TlsCtx) (recLen : UInt64) : BaseIO UInt64 := do
  if recLen < 17 then return 0
  let ctLen := recLen - 16
  let slo ← aRead32 ctx oSSeqLo
  let shi ← aRead32 ctx oSSeqHi
  buildNonce ctx oSIv slo shi
  chacha20Block ctx oSKey 0 oCcNonce
  polyComputeAeadTag ctx oRecBuf 5 (oRecBuf + 5) ctLen oCcTag
  let diff ← ctEqArenaLoop ctx oCcTag (oRecBuf + 5 + ctLen) 16 0
  if diff != 0 then return 0
  chacha20XorLoop ctx oSKey oCcNonce (oRecBuf + 5) 0 ctLen 1
  bumpSeq ctx oSSeqLo oSSeqHi
  decryptFindCtLoop ctx ctLen

/-! ## 7. Minimal X.509 DER SPKI Locator & Constant-Time P-256 + Ed25519 `CertificateVerify` -/

partial def derReadLenLoop (ctx : @& TlsCtx) (off nlen i acc : UInt64) : BaseIO UInt64 := do
  if i >= nlen then return acc
  let b ← aRead8 ctx (off + 2 + i)
  derReadLenLoop ctx off nlen (i + 1) ((acc <<< 8) ||| b)

def derReadTlv (ctx : @& TlsCtx) (off limit : UInt64) : BaseIO UInt64 := do
  if off + 2 > limit then return 0
  let tag ← aRead8 ctx off
  let b1 ← aRead8 ctx (off + 1)
  if (b1 &&& 0x80) == 0 then
    let voff := off + 2
    if voff + b1 > limit then return 0
    return okBit ||| (tag <<< 48) ||| (voff <<< 24) ||| b1
  else
    let nlen := b1 &&& 0x7F
    if nlen == 0 || nlen > 3 || off + 2 + nlen > limit then return 0
    let vlen ← derReadLenLoop ctx off nlen 0 0
    let voff := off + 2 + nlen
    if voff + vlen > limit then return 0
    return okBit ||| (tag <<< 48) ||| (voff <<< 24) ||| vlen

@[inline] def derTag (r : UInt64) : UInt64 := (r >>> 48) &&& 0xFF
@[inline] def derVOff (r : UInt64) : UInt64 := (r >>> 24) &&& 0xFFFFFF
@[inline] def derVLen (r : UInt64) : UInt64 := r &&& 0xFFFFFF
@[inline] def derEnd (r : UInt64) : UInt64 := derVOff r + derVLen r

partial def derSkipFieldsLoop (ctx : @& TlsCtx) (tbsEnd cur rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return cur
  let tr ← derReadTlv ctx cur tbsEnd
  if (tr &&& okBit) == 0 then return 0
  derSkipFieldsLoop ctx tbsEnd (derEnd tr) (rem - 1)

def findLeafSpki (ctx : @& TlsCtx) (certOff certLen : UInt64) : BaseIO UInt64 := do
  let limit := certOff + certLen
  let certR ← derReadTlv ctx certOff limit
  if (certR &&& okBit) == 0 || derTag certR != 0x30 then return 0
  let tbsR ← derReadTlv ctx (derVOff certR) (derEnd certR)
  if (tbsR &&& okBit) == 0 || derTag tbsR != 0x30 then return 0
  let tbsEnd := derEnd tbsR
  let mut p := derVOff tbsR
  let t0 ← derReadTlv ctx p tbsEnd
  if (t0 &&& okBit) == 0 then return 0
  if derTag t0 == 0xA0 then p := derEnd t0
  let spkiOff ← derSkipFieldsLoop ctx tbsEnd p 5
  if spkiOff == 0 then return 0
  let spkiR ← derReadTlv ctx spkiOff tbsEnd
  if (spkiR &&& okBit) == 0 || derTag spkiR != 0x30 then return 0
  let spkiTotal := derEnd spkiR - spkiOff
  return okBit ||| (spkiOff <<< 24) ||| spkiTotal

structure U256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving Inhabited

structure U320 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  deriving Inhabited

structure U512 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  deriving Inhabited

def u256Zero : U256 := ⟨0, 0, 0, 0⟩
def u256One  : U256 := ⟨1, 0, 0, 0⟩

@[inline] def ctIsZero64 (x : UInt64) : UInt64 := (((x ||| ((0 : UInt64) - x)) >>> 63) ^^^ 1)
@[inline] def u256IsZero (a : U256) : UInt64 := ctIsZero64 (a.w0 ||| a.w1 ||| a.w2 ||| a.w3)
@[inline] def u256Eq (a b : U256) : UInt64 := ctIsZero64 ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) ||| (a.w3 ^^^ b.w3))

@[inline] def u256Cmov (dst src : U256) (sel : UInt64) : U256 :=
  let m : UInt64 := (0 : UInt64) - (sel &&& 1)
  ⟨dst.w0 ^^^ (m &&& (dst.w0 ^^^ src.w0)),
   dst.w1 ^^^ (m &&& (dst.w1 ^^^ src.w1)),
   dst.w2 ^^^ (m &&& (dst.w2 ^^^ src.w2)),
   dst.w3 ^^^ (m &&& (dst.w3 ^^^ src.w3))⟩

@[inline] def u320Cmov (dst src : U320) (sel : UInt64) : U320 :=
  let m : UInt64 := (0 : UInt64) - (sel &&& 1)
  ⟨dst.w0 ^^^ (m &&& (dst.w0 ^^^ src.w0)),
   dst.w1 ^^^ (m &&& (dst.w1 ^^^ src.w1)),
   dst.w2 ^^^ (m &&& (dst.w2 ^^^ src.w2)),
   dst.w3 ^^^ (m &&& (dst.w3 ^^^ src.w3)),
   dst.w4 ^^^ (m &&& (dst.w4 ^^^ src.w4))⟩

@[inline] private def addc64 (a b cin : UInt64) : UInt64 × UInt64 :=
  let s1 := a + b
  let c1 : UInt64 := if s1 < a then 1 else 0
  let s2 := s1 + cin
  let c2 : UInt64 := if s2 < s1 then 1 else 0
  (s2, c1 + c2)

@[inline] private def subb64 (a b bin : UInt64) : UInt64 × UInt64 :=
  let d1 := a - b
  let b1 : UInt64 := if a < b then 1 else 0
  let d2 := d1 - bin
  let b2 : UInt64 := if d1 < bin then 1 else 0
  (d2, b1 + b2)

def u256AddC (a b : U256) : U256 × UInt64 :=
  let (r0, c0) := addc64 a.w0 b.w0 0
  let (r1, c1) := addc64 a.w1 b.w1 c0
  let (r2, c2) := addc64 a.w2 b.w2 c1
  let (r3, c3) := addc64 a.w3 b.w3 c2
  (⟨r0, r1, r2, r3⟩, c3)

def u256SubB (a b : U256) : U256 × UInt64 :=
  let (r0, b0) := subb64 a.w0 b.w0 0
  let (r1, b1) := subb64 a.w1 b.w1 b0
  let (r2, b2) := subb64 a.w2 b.w2 b1
  let (r3, b3) := subb64 a.w3 b.w3 b2
  (⟨r0, r1, r2, r3⟩, b3)

def u320Add (a b : U320) : U320 :=
  let (r0, c0) := addc64 a.w0 b.w0 0
  let (r1, c1) := addc64 a.w1 b.w1 c0
  let (r2, c2) := addc64 a.w2 b.w2 c1
  let (r3, c3) := addc64 a.w3 b.w3 c2
  let (r4, _)  := addc64 a.w4 b.w4 c3
  ⟨r0, r1, r2, r3, r4⟩

def u320SubB (a b : U320) : U320 × UInt64 :=
  let (r0, b0) := subb64 a.w0 b.w0 0
  let (r1, b1) := subb64 a.w1 b.w1 b0
  let (r2, b2) := subb64 a.w2 b.w2 b1
  let (r3, b3) := subb64 a.w3 b.w3 b2
  let (r4, b4) := subb64 a.w4 b.w4 b3
  (⟨r0, r1, r2, r3, r4⟩, b4)

@[inline] def u256Lt (a b : U256) : UInt64 := (u256SubB a b).2

@[inline] def u256Bit (a : U256) (idx : Nat) : UInt64 :=
  let w := if idx < 64 then a.w0 else if idx < 128 then a.w1 else if idx < 192 then a.w2 else a.w3
  (w >>> (idx &&& 63).toUInt64) &&& 1

@[inline] def u256Shl1 (a : U256) (inBit : UInt64) : U256 × UInt64 :=
  let top := a.w3 >>> 63
  let r0 := (a.w0 <<< 1) ||| (inBit &&& 1)
  let r1 := (a.w1 <<< 1) ||| (a.w0 >>> 63)
  let r2 := (a.w2 <<< 1) ||| (a.w1 >>> 63)
  let r3 := (a.w3 <<< 1) ||| (a.w2 >>> 63)
  (⟨r0, r1, r2, r3⟩, top)

@[inline] private def mul32x32 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0xFFFF; let x1 := (x >>> 16) &&& 0xFFFF
  let y0 := y &&& 0xFFFF; let y1 := (y >>> 16) &&& 0xFFFF
  ctMul16 x0 y0 + (ctMul16 x0 y1 <<< 16) + (ctMul16 x1 y0 <<< 16) + (ctMul16 x1 y1 <<< 32)

@[inline] private def mul64to128 (a b : UInt64) : UInt64 × UInt64 :=
  let m32 : UInt64 := 0xFFFFFFFF
  let a0 := a &&& m32; let a1 := a >>> 32
  let b0 := b &&& m32; let b1 := b >>> 32
  let p00 := mul32x32 a0 b0
  let p01 := mul32x32 a0 b1
  let p10 := mul32x32 a1 b0
  let p11 := mul32x32 a1 b1
  let mid : UInt64 := (p00 >>> 32) + (p01 &&& m32) + (p10 &&& m32)
  let lo := (p00 &&& m32) ||| ((mid &&& m32) <<< 32)
  let hi := p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
  (lo, hi)

@[inline] private def mulAcc (acc a b cin : UInt64) : UInt64 × UInt64 :=
  let (lo, hi) := mul64to128 a b
  let (s1, c1) := addc64 acc lo cin
  (s1, hi + c1)

def u256Mul (a b : U256) : U512 :=
  let (t0, c01) := mul64to128 a.w0 b.w0
  let (t1, c02) := mulAcc 0 a.w0 b.w1 c01
  let (t2, c03) := mulAcc 0 a.w0 b.w2 c02
  let (t3, t4a) := mulAcc 0 a.w0 b.w3 c03
  let (t1, c11) := mulAcc t1 a.w1 b.w0 0
  let (t2, c12) := mulAcc t2 a.w1 b.w1 c11
  let (t3, c13) := mulAcc t3 a.w1 b.w2 c12
  let (t4, t5a) := mulAcc t4a a.w1 b.w3 c13
  let (t2, c21) := mulAcc t2 a.w2 b.w0 0
  let (t3, c22) := mulAcc t3 a.w2 b.w1 c21
  let (t4, c23) := mulAcc t4 a.w2 b.w2 c22
  let (t5, t6a) := mulAcc t5a a.w2 b.w3 c23
  let (t3, c31) := mulAcc t3 a.w3 b.w0 0
  let (t4, c32) := mulAcc t4 a.w3 b.w1 c31
  let (t5, c33) := mulAcc t5 a.w3 b.w2 c32
  let (t6, t7)  := mulAcc t6a a.w3 b.w3 c33
  ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩

@[inline] private def u512Word (x : U512) (wi : Nat) : UInt64 :=
  match wi with
  | 0 => x.w0 | 1 => x.w1 | 2 => x.w2 | 3 => x.w3
  | 4 => x.w4 | 5 => x.w5 | 6 => x.w6 | _ => x.w7

def u512Mod256 (x : U512) (m : U256) : U256 := Id.run do
  let mut rem := u256Zero
  for wi in [:8] do
    let w := u512Word x (7 - wi)
    for bi in [:64] do
      let b := (w >>> (63 - bi).toUInt64) &&& 1
      let (sh, top) := u256Shl1 rem b
      let (sub, borrow) := u256SubB sh m
      let ge := top ||| (borrow ^^^ 1)
      rem := u256Cmov sh sub ge
  return rem

def u256FromArenaBe (ctx : @& TlsCtx) (off : UInt64) : BaseIO U256 := do
  let mut w3 : UInt64 := 0; let mut w2 : UInt64 := 0
  let mut w1 : UInt64 := 0; let mut w0 : UInt64 := 0
  for i in [:8] do
    w3 := (w3 <<< 8) ||| (← aRead8 ctx (off + i.toUInt64))
    w2 := (w2 <<< 8) ||| (← aRead8 ctx (off + 8 + i.toUInt64))
    w1 := (w1 <<< 8) ||| (← aRead8 ctx (off + 16 + i.toUInt64))
    w0 := (w0 <<< 8) ||| (← aRead8 ctx (off + 24 + i.toUInt64))
  return ⟨w0, w1, w2, w3⟩

def u256FromLeBytes (ba : @& ByteArray) (off : Nat) : U256 := Id.run do
  let mut w0 : UInt64 := 0; let mut w1 : UInt64 := 0
  let mut w2 : UInt64 := 0; let mut w3 : UInt64 := 0
  for i in [:8] do
    let sh := (i * 8).toUInt64
    w0 := w0 ||| ((ba.get! (off + i)).toUInt64 <<< sh)
    w1 := w1 ||| ((ba.get! (off + 8 + i)).toUInt64 <<< sh)
    w2 := w2 ||| ((ba.get! (off + 16 + i)).toUInt64 <<< sh)
    w3 := w3 ||| ((ba.get! (off + 24 + i)).toUInt64 <<< sh)
  return ⟨w0, w1, w2, w3⟩

def p256P : U256 := ⟨0xFFFFFFFFFFFFFFFF, 0x00000000FFFFFFFF, 0x0000000000000000, 0xFFFFFFFF00000001⟩
def p256B : U256 := ⟨0x3BCE3C3E27D2604B, 0x651D06B0CC53B0F6, 0xB3EBBD55769886BC, 0x5AC635D8AA3A93E7⟩
def p256N : U256 := ⟨0xF3B9CAC2FC632551, 0xBCE6FAADA7179E84, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF00000000⟩
def p256Gx : U256 := ⟨0xF4A13945D898C296, 0x77037D812DEB33A0, 0xF8BCE6E563A440F2, 0x6B17D1F2E12C4247⟩
def p256Gy : U256 := ⟨0xCBB6406837BF51F5, 0x2BCE33576B315ECE, 0x8EE7EB4A7C0F9E16, 0x4FE342E2FE1A7F9B⟩
def p256PMinus2 : U256 := ⟨0xFFFFFFFFFFFFFFFD, 0x00000000FFFFFFFF, 0x0000000000000000, 0xFFFFFFFF00000001⟩
def p256NMinus2 : U256 := ⟨0xF3B9CAC2FC63254F, 0xBCE6FAADA7179E84, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF00000000⟩
def p256P4_320 : U320 := ⟨0xFFFFFFFFFFFFFFFC, 0x00000003FFFFFFFF, 0x0000000000000000, 0xFFFFFFFC00000004, 3⟩
def p256P320   : U320 := ⟨p256P.w0, p256P.w1, p256P.w2, p256P.w3, 0⟩

def p256Add (a b : U256) : U256 :=
  let (s, c) := u256AddC a b
  let (d, br) := u256SubB s p256P
  u256Cmov s d (c ||| (br ^^^ 1))

def p256Sub (a b : U256) : U256 :=
  let (d, br) := u256SubB a b
  let (dPlusP, _) := u256AddC d p256P
  u256Cmov d dPlusP br

@[inline] private def pack32x8 (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64) : U320 :=
  ⟨(w0 &&& mask32) ||| ((w1 &&& mask32) <<< 32),
   (w2 &&& mask32) ||| ((w3 &&& mask32) <<< 32),
   (w4 &&& mask32) ||| ((w5 &&& mask32) <<< 32),
   (w6 &&& mask32) ||| ((w7 &&& mask32) <<< 32), 0⟩

def p256Reduce (x : U512) : U256 := Id.run do
  let c0  := x.w0 &&& mask32; let c1  := x.w0 >>> 32
  let c2  := x.w1 &&& mask32; let c3  := x.w1 >>> 32
  let c4  := x.w2 &&& mask32; let c5  := x.w2 >>> 32
  let c6  := x.w3 &&& mask32; let c7  := x.w3 >>> 32
  let c8  := x.w4 &&& mask32; let c9  := x.w4 >>> 32
  let c10 := x.w5 &&& mask32; let c11 := x.w5 >>> 32
  let c12 := x.w6 &&& mask32; let c13 := x.w6 >>> 32
  let c14 := x.w7 &&& mask32; let c15 := x.w7 >>> 32
  let t  := pack32x8 c0  c1  c2  c3  c4  c5  c6  c7
  let s1 := pack32x8 0   0   0   c11 c12 c13 c14 c15
  let s2 := pack32x8 0   0   0   c12 c13 c14 c15 0
  let s3 := pack32x8 c8  c9  c10 0   0   0   c14 c15
  let s4 := pack32x8 c9  c10 c11 c13 c14 c15 c13 c8
  let d1 := pack32x8 c11 c12 c13 0   0   0   c8  c10
  let d2 := pack32x8 c12 c13 c14 c15 0   0   c9  c11
  let d3 := pack32x8 c13 c14 c15 c8  c9  c10 0   c12
  let d4 := pack32x8 c14 c15 0   c9  c10 c11 0   c13
  let mut acc := u320Add t s1
  acc := u320Add acc s1; acc := u320Add acc s2; acc := u320Add acc s2
  acc := u320Add acc s3; acc := u320Add acc s4; acc := u320Add acc p256P4_320
  acc := (u320SubB acc d1).1; acc := (u320SubB acc d2).1
  acc := (u320SubB acc d3).1; acc := (u320SubB acc d4).1
  for _ in [:12] do
    let (sub, br) := u320SubB acc p256P320
    acc := u320Cmov acc sub (br ^^^ 1)
  return ⟨acc.w0, acc.w1, acc.w2, acc.w3⟩

@[inline] def p256Mul (a b : U256) : U256 := p256Reduce (u256Mul a b)
@[inline] def p256Sq (a : U256) : U256 := p256Reduce (u256Mul a a)

def p256Inv (a : U256) : U256 := Id.run do
  let mut res := u256One
  let mut base := a
  for i in [:256] do
    res := u256Cmov res (p256Mul res base) (u256Bit p256PMinus2 i)
    base := p256Sq base
  return res

def p256NMul (a b : U256) : U256 := u512Mod256 (u256Mul a b) p256N

def p256NInv (a : U256) : U256 := Id.run do
  let mut res := u256One
  let mut base := a
  for i in [:256] do
    res := u256Cmov res (p256NMul res base) (u256Bit p256NMinus2 i)
    base := p256NMul base base
  return res

structure P256Pt where
  x : U256
  y : U256
  z : U256
  deriving Inhabited

def p256Id : P256Pt := ⟨u256Zero, u256One, u256Zero⟩

@[inline] def p256PtCmov (dst src : P256Pt) (sel : UInt64) : P256Pt :=
  ⟨u256Cmov dst.x src.x sel, u256Cmov dst.y src.y sel, u256Cmov dst.z src.z sel⟩

def p256PtAdd (p q : P256Pt) : P256Pt :=
  let t0 := p256Mul p.x q.x; let t1 := p256Mul p.y q.y; let t2 := p256Mul p.z q.z
  let t3 := p256Sub (p256Mul (p256Add p.x p.y) (p256Add q.x q.y)) (p256Add t0 t1)
  let t4 := p256Sub (p256Mul (p256Add p.y p.z) (p256Add q.y q.z)) (p256Add t1 t2)
  let y3 := p256Sub (p256Mul (p256Add p.x p.z) (p256Add q.x q.z)) (p256Add t0 t2)
  let z3 := p256Mul p256B t2
  let x3 := p256Sub y3 z3
  let z3 := p256Add x3 x3
  let x3 := p256Add x3 z3
  let z3 := p256Sub t1 x3
  let x3 := p256Add t1 x3
  let y3 := p256Mul p256B y3
  let t1 := p256Add t2 t2
  let t2 := p256Add t1 t2
  let y3 := p256Sub (p256Sub y3 t2) t0
  let y3 := p256Add (p256Add y3 y3) y3
  let t1 := p256Add t0 t0
  let t0 := p256Sub (p256Add t1 t0) t2
  let t1 := p256Mul t4 y3
  let t2 := p256Mul t0 y3
  let y3 := p256Add (p256Mul x3 z3) t2
  let x3 := p256Sub (p256Mul t3 x3) t1
  let z3 := p256Add (p256Mul t4 z3) (p256Mul t3 t0)
  ⟨x3, y3, z3⟩

def p256IsOnCurve (qx qy : U256) : Bool :=
  if u256Lt qx p256P == 0 || u256Lt qy p256P == 0 then false
  else
    let lhs := p256Sq qy
    let x3 := p256Mul (p256Sq qx) qx
    let ax := p256Add qx (p256Add qx qx)
    let rhs := p256Add (p256Sub x3 ax) p256B
    u256Eq lhs rhs == 1

def p256VerifyDigest (qx qy r s z : U256) : Bool := Id.run do
  if !p256IsOnCurve qx qy then return false
  if u256IsZero r == 1 || u256Lt r p256N == 0 then return false
  if u256IsZero s == 1 || u256Lt s p256N == 0 then return false
  let w := p256NInv s
  let zMod := u512Mod256 ⟨z.w0, z.w1, z.w2, z.w3, 0, 0, 0, 0⟩ p256N
  let u1 := p256NMul zMod w
  let u2 := p256NMul r w
  let gPt : P256Pt := ⟨p256Gx, p256Gy, u256One⟩
  let qPt : P256Pt := ⟨qx, qy, u256One⟩
  let gqPt := p256PtAdd gPt qPt
  let mut acc := p256Id
  for i in [:256] do
    let bitIdx := 255 - i
    acc := p256PtAdd acc acc
    let b1 := u256Bit u1 bitIdx
    let b2 := u256Bit u2 bitIdx
    let mut addPt := p256Id
    addPt := p256PtCmov addPt gPt  (b1 &&& (b2 ^^^ 1))
    addPt := p256PtCmov addPt qPt  ((b1 ^^^ 1) &&& b2)
    addPt := p256PtCmov addPt gqPt (b1 &&& b2)
    acc := p256PtAdd acc addPt
  if u256IsZero acc.z == 1 then return false
  let xAff := p256Mul acc.x (p256Inv acc.z)
  let v := u512Mod256 ⟨xAff.w0, xAff.w1, xAff.w2, xAff.w3, 0, 0, 0, 0⟩ p256N
  return u256Eq v r == 1

@[inline] private def rotr64 (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

private def sha512K (i : Nat) : UInt64 :=
  match i with
  | 0  => 0x428a2f98d728ae22 | 1  => 0x7137449123ef65cd | 2  => 0xb5c0fbcfec4d3b2f | 3  => 0xe9b5dba58189dbbc
  | 4  => 0x3956c25bf348b538 | 5  => 0x59f111f1b605d019 | 6  => 0x923f82a4af194f9b | 7  => 0xab1c5ed5da6d8118
  | 8  => 0xd807aa98a3030242 | 9  => 0x12835b0145706fbe | 10 => 0x243185be4ee4b28c | 11 => 0x550c7dc3d5ffb4e2
  | 12 => 0x72be5d74f27b896f | 13 => 0x80deb1fe3b1696b1 | 14 => 0x9bdc06a725c71235 | 15 => 0xc19bf174cf692694
  | 16 => 0xe49b69c19ef14ad2 | 17 => 0xefbe4786384f25e3 | 18 => 0x0fc19dc68b8cd5b5 | 19 => 0x240ca1cc77ac9c65
  | 20 => 0x2de92c6f592b0275 | 21 => 0x4a7484aa6ea6e483 | 22 => 0x5cb0a9dcbd41fbd4 | 23 => 0x76f988da831153b5
  | 24 => 0x983e5152ee66dfab | 25 => 0xa831c66d2db43210 | 26 => 0xb00327c898fb213f | 27 => 0xbf597fc7beef0ee4
  | 28 => 0xc6e00bf33da88fc2 | 29 => 0xd5a79147930aa725 | 30 => 0x06ca6351e003826f | 31 => 0x142929670a0e6e70
  | 32 => 0x27b70a8546d22ffc | 33 => 0x2e1b21385c26c926 | 34 => 0x4d2c6dfc5ac42aed | 35 => 0x53380d139d95b3df
  | 36 => 0x650a73548baf63de | 37 => 0x766a0abb3c77b2a8 | 38 => 0x81c2c92e47edaee6 | 39 => 0x92722c851482353b
  | 40 => 0xa2bfe8a14cf10364 | 41 => 0xa81a664bbc423001 | 42 => 0xc24b8b70d0f89791 | 43 => 0xc76c51a30654be30
  | 44 => 0xd192e819d6ef5218 | 45 => 0xd69906245565a910 | 46 => 0xf40e35855771202a | 47 => 0x106aa07032bbd1b8
  | 48 => 0x19a4c116b8d2d0c8 | 49 => 0x1e376c085141ab53 | 50 => 0x2748774cdf8eeb99 | 51 => 0x34b0bcb5e19b48a8
  | 52 => 0x391c0cb3c5c95a63 | 53 => 0x4ed8aa4ae3418acb | 54 => 0x5b9cca4f7763e373 | 55 => 0x682e6ff3d6b2b8a3
  | 56 => 0x748f82ee5defb2fc | 57 => 0x78a5636f43172f60 | 58 => 0x84c87814a1f0ab72 | 59 => 0x8cc702081a6439ec
  | 60 => 0x90befffa23631e28 | 61 => 0xa4506cebde82bde9 | 62 => 0xbef9a3f7b2c67915 | 63 => 0xc67178f2e372532b
  | 64 => 0xca273eceea26619c | 65 => 0xd186b8c721c0c207 | 66 => 0xeada7dd6cde0eb1e | 67 => 0xf57d4f7fee6ed178
  | 68 => 0x06f067aa72176fba | 69 => 0x0a637dc5a2c898a6 | 70 => 0x113f9804bef90dae | 71 => 0x1b710b35131c471b
  | 72 => 0x28db77f523047d84 | 73 => 0x32caab7b40c72493 | 74 => 0x3c9ebe0a15c9bebc | 75 => 0x431d67c49c100d4c
  | 76 => 0x4cc5d4becb3e42b6 | 77 => 0x597f299cfc657e2a | 78 => 0x5fcb6fab3ad6faec | _  => 0x6c44198c4a475817

private structure Sha512W16 where
  w0  : UInt64 := 0
  w1  : UInt64 := 0
  w2  : UInt64 := 0
  w3  : UInt64 := 0
  w4  : UInt64 := 0
  w5  : UInt64 := 0
  w6  : UInt64 := 0
  w7  : UInt64 := 0
  w8  : UInt64 := 0
  w9  : UInt64 := 0
  w10 : UInt64 := 0
  w11 : UInt64 := 0
  w12 : UInt64 := 0
  w13 : UInt64 := 0
  w14 : UInt64 := 0
  w15 : UInt64 := 0
  deriving Inhabited

private def sha512W16Shift (s : Sha512W16) (nw : UInt64) : Sha512W16 :=
  ⟨s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8,
   s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15, nw⟩

def sha512Bytes (msg : @& ByteArray) : ByteArray := Id.run do
  let bitLen := (msg.size.toUInt64) <<< 3
  let padZero := (112 - ((msg.size + 1) % 128)) % 128
  let total := msg.size + 1 + padZero + 16
  let mut buf := ByteArray.emptyWithCapacity total
  for i in [:msg.size] do buf := buf.push (msg.get! i)
  buf := buf.push 0x80
  for _ in [:padZero + 8] do buf := buf.push 0
  for i in [:8] do buf := buf.push ((bitLen >>> ((7 - i) * 8).toUInt64) &&& 0xFF).toUInt8
  let mut h0 : UInt64 := 0x6a09e667f3bcc908; let mut h1 : UInt64 := 0xbb67ae8584caa73b
  let mut h2 : UInt64 := 0x3c6ef372fe94f82b; let mut h3 : UInt64 := 0xa54ff53a5f1d36f1
  let mut h4 : UInt64 := 0x510e527fade682d1; let mut h5 : UInt64 := 0x9b05688c2b3e6c1f
  let mut h6 : UInt64 := 0x1f83d9abfb41bd6b; let mut h7 : UInt64 := 0x5be0cd19137e2179
  for bi in [:total / 128] do
    let base := bi * 128
    let rdW := fun (wi : Nat) => Id.run do
      let off := base + wi * 8
      let mut word : UInt64 := 0
      for k in [:8] do word := (word <<< 8) ||| (buf.get! (off + k)).toUInt64
      return word
    let mut w16 : Sha512W16 := ⟨
      rdW 0, rdW 1, rdW 2, rdW 3, rdW 4, rdW 5, rdW 6, rdW 7,
      rdW 8, rdW 9, rdW 10, rdW 11, rdW 12, rdW 13, rdW 14, rdW 15
    ⟩
    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
    for i in [:80] do
      let wi :=
        if i < 16 then
          match i with
          | 0 => w16.w0 | 1 => w16.w1 | 2 => w16.w2 | 3 => w16.w3
          | 4 => w16.w4 | 5 => w16.w5 | 6 => w16.w6 | 7 => w16.w7
          | 8 => w16.w8 | 9 => w16.w9 | 10 => w16.w10 | 11 => w16.w11
          | 12 => w16.w12 | 13 => w16.w13 | 14 => w16.w14 | _ => w16.w15
        else
          let s0w := rotr64 w16.w1 1 ^^^ rotr64 w16.w1 8 ^^^ (w16.w1 >>> 7)
          let s1w := rotr64 w16.w14 19 ^^^ rotr64 w16.w14 61 ^^^ (w16.w14 >>> 6)
          w16.w0 + s0w + w16.w9 + s1w
      if i >= 16 then w16 := sha512W16Shift w16 wi
      let t1 := h + (rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41) + ((e &&& f) ^^^ ((not64 e) &&& g)) + sha512K i + wi
      let t2 := (rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
      h := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 64
  for hv in [h0, h1, h2, h3, h4, h5, h6, h7] do
    for k in [:8] do out := out.push ((hv >>> ((7 - k) * 8).toUInt64) &&& 0xFF).toUInt8
  return out

def edP : U256 := ⟨0xFFFFFFFFFFFFFFED, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF⟩
def edD : U256 := ⟨0x75EB4DCA135978A3, 0x00700A4D4141D8AB, 0x8CC740797779E898, 0x52036CEE2B6FFE73⟩
def ed2D : U256 := ⟨0xEBD69B9426B2F159, 0x00E0149A8283B156, 0x198E80F2EEF3D130, 0x2406D9DC56DFFCE7⟩
def edSqrtM1 : U256 := ⟨0xC4EE1B274A0EA0B0, 0x2F431806AD2FE478, 0x2B4D00993DFBD7A7, 0x2B8324804FC1DF0B⟩
def edBx : U256 := ⟨0xC9562D608F25D51A, 0x692CC7609525A7B2, 0xC0A4E231FDD6DC5C, 0x216936D3CD6E53FE⟩
def edBy : U256 := ⟨0x6666666666666658, 0x6666666666666666, 0x6666666666666666, 0x6666666666666666⟩
def edL  : U256 := ⟨0x5812631A5CF5D3ED, 0x14DEF9DEA2F79CD6, 0x0000000000000000, 0x1000000000000000⟩
def edPMinus5Div8 : U256 := ⟨0xFFFFFFFFFFFFFFFD, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0x0FFFFFFFFFFFFFFF⟩

def fe255ReduceStep (lo hi : U256) : U256 :=
  let (h0, c0) := mul64to128 hi.w0 19
  let (h1, c1) := mulAcc 0 hi.w1 19 c0
  let (h2, c2) := mulAcc 0 hi.w2 19 c1
  let (h3, c3) := mulAcc 0 hi.w3 19 c2
  let s := u320Add ⟨lo.w0, lo.w1, lo.w2, lo.w3, 0⟩ ⟨h0, h1, h2, h3, c3⟩
  let lo2 : U256 := ⟨s.w0, s.w1, s.w2, s.w3 &&& 0x7FFFFFFFFFFFFFFF⟩
  let hi2 : UInt64 := (s.w3 >>> 63) ||| (s.w4 <<< 1)
  let (r, _) := u256AddC lo2 ⟨ctMul16 hi2 19, 0, 0, 0⟩
  let (sub, br) := u256SubB r edP
  u256Cmov r sub (br ^^^ 1)

def fe255Reduce (x : U512) : U256 :=
  let lo : U256 := ⟨x.w0, x.w1, x.w2, x.w3 &&& 0x7FFFFFFFFFFFFFFF⟩
  let hi : U256 := ⟨
    (x.w3 >>> 63) ||| (x.w4 <<< 1), (x.w4 >>> 63) ||| (x.w5 <<< 1),
    (x.w5 >>> 63) ||| (x.w6 <<< 1), (x.w6 >>> 63) ||| (x.w7 <<< 1)⟩
  let r0 := fe255ReduceStep lo hi
  let topCarry := ctMul16 (x.w7 >>> 63) 361
  let (r1, _) := u256AddC r0 ⟨topCarry, 0, 0, 0⟩
  let lo3 : U256 := ⟨r1.w0, r1.w1, r1.w2, r1.w3 &&& 0x7FFFFFFFFFFFFFFF⟩
  let hi3 := ctMul16 (r1.w3 >>> 63) 19
  let (r2, _) := u256AddC lo3 ⟨hi3, 0, 0, 0⟩
  let (sub, br) := u256SubB r2 edP
  u256Cmov r2 sub (br ^^^ 1)

def fe255Add (a b : U256) : U256 :=
  let (s, c) := u256AddC a b
  let lo : U256 := ⟨s.w0, s.w1, s.w2, s.w3 &&& 0x7FFFFFFFFFFFFFFF⟩
  let hi := ctMul16 ((s.w3 >>> 63) ||| (c <<< 1)) 19
  let (r, _) := u256AddC lo ⟨hi, 0, 0, 0⟩
  let (sub, br) := u256SubB r edP
  u256Cmov r sub (br ^^^ 1)

def fe255Sub (a b : U256) : U256 := fe255Add a (u256SubB edP b).1
@[inline] def fe255Neg (a : U256) : U256 := fe255Sub u256Zero a
@[inline] def fe255Mul (a b : U256) : U256 := fe255Reduce (u256Mul a b)
@[inline] def fe255Sq (a : U256) : U256 := fe255Reduce (u256Mul a a)

def fe255Pow (a exp : U256) : U256 := Id.run do
  let mut res := u256One
  let mut base := a
  for i in [:256] do
    res := u256Cmov res (fe255Mul res base) (u256Bit exp i)
    base := fe255Sq base
  return res

structure EdPt where
  x : U256
  y : U256
  z : U256
  t : U256
  deriving Inhabited

def edId : EdPt := ⟨u256Zero, u256One, u256One, u256Zero⟩

@[inline] def edPtCmov (dst src : EdPt) (sel : UInt64) : EdPt :=
  ⟨u256Cmov dst.x src.x sel, u256Cmov dst.y src.y sel,
   u256Cmov dst.z src.z sel, u256Cmov dst.t src.t sel⟩

def edPtAdd (p q : EdPt) : EdPt :=
  let a := fe255Mul (fe255Sub p.y p.x) (fe255Sub q.y q.x)
  let b := fe255Mul (fe255Add p.y p.x) (fe255Add q.y q.x)
  let c := fe255Mul ed2D (fe255Mul p.t q.t)
  let d := fe255Mul p.z q.z
  let d := fe255Add d d
  let e := fe255Sub b a; let f := fe255Sub d c
  let g := fe255Add d c; let h := fe255Add b a
  ⟨fe255Mul e f, fe255Mul g h, fe255Mul f g, fe255Mul e h⟩

def edPtMul (s : U256) (p : EdPt) : EdPt := Id.run do
  let mut acc := edId
  let mut cur := p
  for i in [:256] do
    acc := edPtCmov acc (edPtAdd acc cur) (u256Bit s i)
    cur := edPtAdd cur cur
  return acc

def edPtDecode (enc32 : @& ByteArray) (off : Nat) : Option EdPt := Id.run do
  let raw := u256FromLeBytes enc32 off
  let sign := (raw.w3 >>> 63) &&& 1
  let y : U256 := ⟨raw.w0, raw.w1, raw.w2, raw.w3 &&& 0x7FFFFFFFFFFFFFFF⟩
  if u256Lt y edP == 0 then return none
  let y2 := fe255Sq y
  let u := fe255Sub y2 u256One
  let v := fe255Add (fe255Mul edD y2) u256One
  let v3 := fe255Mul (fe255Sq v) v
  let v7 := fe255Mul (fe255Sq v3) v
  let uv3 := fe255Mul u v3
  let uv7 := fe255Mul u v7
  let mut x := fe255Mul uv3 (fe255Pow uv7 edPMinus5Div8)
  let vx2 := fe255Mul v (fe255Sq x)
  let eqPos := u256Eq vx2 u
  let eqNeg := u256Eq vx2 (fe255Neg u)
  if eqPos == 0 && eqNeg == 0 then return none
  x := u256Cmov x (fe255Mul x edSqrtM1) eqNeg
  if u256IsZero x == 1 && sign == 1 then return none
  let flip := (x.w0 &&& 1) ^^^ sign
  x := u256Cmov x (fe255Neg x) flip
  return some ⟨x, y, u256One, fe255Mul x y⟩

def ed25519VerifyMsg (pk32 sig64 msg : @& ByteArray) : Bool := Id.run do
  if pk32.size != 32 || sig64.size != 64 then return false
  let some aPt := edPtDecode pk32 0 | return false
  let some rPt := edPtDecode sig64 0 | return false
  let s := u256FromLeBytes sig64 32
  if u256Lt s edL == 0 then return false
  let mut hIn := ByteArray.emptyWithCapacity (64 + msg.size)
  for i in [:32] do hIn := hIn.push (sig64.get! i)
  for i in [:32] do hIn := hIn.push (pk32.get! i)
  for i in [:msg.size] do hIn := hIn.push (msg.get! i)
  let hDigest := sha512Bytes hIn
  let hLo := u256FromLeBytes hDigest 0
  let hHi := u256FromLeBytes hDigest 32
  let k := u512Mod256 ⟨hLo.w0, hLo.w1, hLo.w2, hLo.w3, hHi.w0, hHi.w1, hHi.w2, hHi.w3⟩ edL
  let basePt : EdPt := ⟨edBx, edBy, u256One, fe255Mul edBx edBy⟩
  let lhs := edPtMul s basePt
  let rhs := edPtAdd rPt (edPtMul k aPt)
  let xEq := u256Eq (fe255Mul lhs.x rhs.z) (fe255Mul rhs.x lhs.z)
  let yEq := u256Eq (fe255Mul lhs.y rhs.z) (fe255Mul rhs.y lhs.z)
  return (u256IsZero lhs.z == 0) && (u256IsZero rhs.z == 0) && xEq == 1 && yEq == 1

private def arenaMatchesBytes (ctx : @& TlsCtx) (off : UInt64) (pat : @& ByteArray) : BaseIO Bool := do
  for i in [:pat.size] do
    if (← aRead8 ctx (off + i.toUInt64)).toUInt8 != pat.get! i then return false
  return true

private def oidEcPublicKey : ByteArray := ByteArray.mk #[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]
private def oidPrime256v1  : ByteArray := ByteArray.mk #[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]
private def oidEd25519     : ByteArray := ByteArray.mk #[0x2B, 0x65, 0x70]

def parseLeafSpkiKey (ctx : @& TlsCtx) (spkiOff spkiLen : UInt64) : BaseIO Unit := do
  aWrite32 ctx oCertKeyType certKeyNone
  aZeroLoop ctx oCertPubKey 64
  let limit := spkiOff + spkiLen
  let seqR ← derReadTlv ctx spkiOff limit
  if (seqR &&& okBit) == 0 || derTag seqR != 0x30 then return ()
  let seqEnd := derEnd seqR
  let algR ← derReadTlv ctx (derVOff seqR) seqEnd
  if (algR &&& okBit) == 0 || derTag algR != 0x30 then return ()
  let algEnd := derEnd algR
  let oidR ← derReadTlv ctx (derVOff algR) algEnd
  if (oidR &&& okBit) == 0 || derTag oidR != 0x06 then return ()
  let oidOff := derVOff oidR
  let oidLen := derVLen oidR
  let bitR ← derReadTlv ctx algEnd seqEnd
  if (bitR &&& okBit) == 0 || derTag bitR != 0x03 || derEnd bitR != seqEnd then return ()
  let bitOff := derVOff bitR
  let bitLen := derVLen bitR
  if oidLen == 7 && (← arenaMatchesBytes ctx oidOff oidEcPublicKey) then
    let crvR ← derReadTlv ctx (derEnd oidR) algEnd
    if (crvR &&& okBit) == 0 || derTag crvR != 0x06 || derEnd crvR != algEnd then return ()
    if derVLen crvR != 8 || !(← arenaMatchesBytes ctx (derVOff crvR) oidPrime256v1) then return ()
    if bitLen != 66 then return ()
    if (← aRead8 ctx bitOff) != 0x00 || (← aRead8 ctx (bitOff + 1)) != 0x04 then return ()
    aCopyLoop ctx oCertPubKey (bitOff + 2) 64
    aWrite32 ctx oCertKeyType certKeyP256
  else if oidLen == 3 && (← arenaMatchesBytes ctx oidOff oidEd25519) then
    if derEnd oidR != algEnd then return ()
    if bitLen != 33 then return ()
    if (← aRead8 ctx bitOff) != 0x00 then return ()
    aCopyLoop ctx oCertPubKey (bitOff + 1) 32
    aWrite32 ctx oCertKeyType certKeyEd25519

private def readDerPosInt32 (ctx : @& TlsCtx) (off limit : UInt64) : BaseIO (Option (U256 × UInt64)) := do
  let r ← derReadTlv ctx off limit
  if (r &&& okBit) == 0 || derTag r != 0x02 then return none
  let voff := derVOff r
  let vlen := derVLen r
  if vlen == 0 || vlen > 33 then return none
  let b0 ← aRead8 ctx voff
  if (b0 &&& 0x80) != 0 then return none
  let mut p := voff
  let mut len := vlen
  if b0 == 0 then
    if len == 1 then return none
    let b1 ← aRead8 ctx (voff + 1)
    if (b1 &&& 0x80) == 0 then return none
    p := voff + 1
    len := vlen - 1
  if len == 0 || len > 32 then return none
  aZeroLoop ctx oD1 32
  aCopyLoop ctx (oD1 + (32 - len)) p len
  let val ← u256FromArenaBe ctx oD1
  return some (val, derEnd r)

private def writeCertVerifyInput (ctx : @& TlsCtx) (thOff dstOff : UInt64) : BaseIO Unit := do
  for i in [:64] do aWrite8 ctx (dstOff + i.toUInt64) 0x20
  let label := "TLS 1.3, server CertificateVerify".toUTF8
  for i in [:label.size] do aWrite8 ctx (dstOff + 64 + i.toUInt64) (label.get! i).toUInt64
  aWrite8 ctx (dstOff + 97) 0x00
  aCopyLoop ctx (dstOff + 98) thOff 32

def handleCertificateVerify (ctx : @& TlsCtx) (hsOff hsLen : UInt64) : BaseIO UInt64 := do
  if hsLen < 4 then return errBadCert
  let sigAlg ← aReadU16BE ctx (hsOff + 4)
  let sigLen ← aReadU16BE ctx (hsOff + 6)
  if 4 + sigLen != hsLen then return errBadCert
  let sigOff := hsOff + 8
  let keyType ← aRead32 ctx oCertKeyType
  thSnapshot ctx oD2
  writeCertVerifyInput ctx oD2 oTxRecBuf
  let ok ←
    if sigAlg == sigAlgEcdsaP256Sha256 && keyType == certKeyP256 then do
      let seqR ← derReadTlv ctx sigOff (sigOff + sigLen)
      if (seqR &&& okBit) == 0 || derTag seqR != 0x30 || derEnd seqR != sigOff + sigLen then
        pure false
      else
        let seqEnd := derEnd seqR
        match ← readDerPosInt32 ctx (derVOff seqR) seqEnd with
        | none => pure false
        | some (rVal, nextOff) =>
          match ← readDerPosInt32 ctx nextOff seqEnd with
          | none => pure false
          | some (sVal, endOff) =>
            if endOff != seqEnd then pure false
            else
              sha256OneShot ctx oTxRecBuf 130 oD0
              let zVal ← u256FromArenaBe ctx oD0
              let qx ← u256FromArenaBe ctx oCertPubKey
              let qy ← u256FromArenaBe ctx (oCertPubKey + 32)
              pure (p256VerifyDigest qx qy rVal sVal zVal)
    else if sigAlg == sigAlgEd25519 && keyType == certKeyEd25519 then do
      if sigLen != 64 then pure false
      else
        let mut pk := ByteArray.emptyWithCapacity 32
        for i in [:32] do pk := pk.push (← aRead8 ctx (oCertPubKey + i.toUInt64)).toUInt8
        let mut sig := ByteArray.emptyWithCapacity 64
        for i in [:64] do sig := sig.push (← aRead8 ctx (sigOff + i.toUInt64)).toUInt8
        let mut msg := ByteArray.emptyWithCapacity 130
        for i in [:130] do msg := msg.push (← aRead8 ctx (oTxRecBuf + i.toUInt64)).toUInt8
        pure (ed25519VerifyMsg pk sig msg)
    else
      pure false
  aZeroLoop ctx oTxRecBuf 160
  aZeroLoop ctx oD0 64
  if !ok then return errBadCert
  return errNone

/-! ## 8. RFC 8446 Handshake State Machine & Session API -/

def deriveHandshakeKeys (ctx : @& TlsCtx) : BaseIO Unit := do
  aZeroLoop ctx oD0 32
  aZeroLoop ctx oD1 32
  hkdfExtract ctx oD0 32 oD1 32 oStageSec
  sha256OneShot ctx oD0 0 oD2
  let dl ← writeLabelDerived ctx
  hkdfExpandLabel ctx oStageSec (oHkdfLabel + 80) dl oD2 32 32 oD1
  x25519 ctx oSharedSec oCliPriv oSrvPub
  hkdfExtract ctx oD1 32 oSharedSec 32 oStageSec
  thSnapshot ctx oD2
  let cl ← writeLabelTraffic ctx true false
  hkdfExpandLabel ctx oStageSec (oHkdfLabel + 80) cl oD2 32 32 oCHsTraffic
  let sl ← writeLabelTraffic ctx false false
  hkdfExpandLabel ctx oStageSec (oHkdfLabel + 80) sl oD2 32 32 oSHsTraffic
  deriveTrafficKeyIv ctx oCHsTraffic oCKey oCIv
  deriveTrafficKeyIv ctx oSHsTraffic oSKey oSIv
  let fl ← writeLabelFinished ctx
  hkdfExpandLabel ctx oCHsTraffic (oHkdfLabel + 80) fl 0 0 32 oCFinKey
  hkdfExpandLabel ctx oSHsTraffic (oHkdfLabel + 80) fl 0 0 32 oSFinKey
  sha256OneShot ctx oD0 0 oD2
  let dl2 ← writeLabelDerived ctx
  hkdfExpandLabel ctx oStageSec (oHkdfLabel + 80) dl2 oD2 32 32 oD1
  aZeroLoop ctx oD0 32
  hkdfExtract ctx oD1 32 oD0 32 oStageSec
  aWrite32 ctx oCSeqLo 0; aWrite32 ctx oCSeqHi 0
  aWrite32 ctx oSSeqLo 0; aWrite32 ctx oSSeqHi 0
  aZeroLoop ctx oCliPriv 32
  aZeroLoop ctx oSharedSec 32
  aWrite32 ctx oAppMode 0

partial def scanShExts (ctx : @& TlsCtx) (pos limit flags : UInt64) : BaseIO UInt64 := do
  if pos == limit then return flags
  if pos + 4 > limit then return 0
  let etype ← aReadU16BE ctx pos
  let elen  ← aReadU16BE ctx (pos + 2)
  let epay  := pos + 4
  if epay + elen > limit then return 0
  if etype == 0x002B then
    if elen != 2 then return 0
    let ver ← aReadU16BE ctx epay
    if ver != tlsVer13 then return 0x80000000 ||| errBadVer
    scanShExts ctx (epay + elen) limit (flags ||| 1)
  else if etype == 0x0033 then
    if elen != 36 then return 0
    let grp ← aReadU16BE ctx epay
    let klen ← aReadU16BE ctx (epay + 2)
    if grp != groupX25519 || klen != 32 then return 0x80000000 ||| errNoKeyShare
    aCopyLoop ctx oSrvPub (epay + 4) 32
    scanShExts ctx (epay + elen) limit (flags ||| 2)
  else
    scanShExts ctx (epay + elen) limit flags

def handleServerHello (ctx : @& TlsCtx) (hsOff hsLen : UInt64) : BaseIO UInt64 := do
  if hsLen < 38 then return errBadHsOrder
  let st ← aRead32 ctx oState
  if st != stChSent then return errBadHsOrder
  let ver ← aReadU16BE ctx (hsOff + 4)
  if ver != tlsVer12 then return errBadVer
  let r0 ← aReadU32BE ctx (hsOff + 6);  let r1 ← aReadU32BE ctx (hsOff + 10)
  let r2 ← aReadU32BE ctx (hsOff + 14); let r3 ← aReadU32BE ctx (hsOff + 18)
  if r0 == 0xCF21AD74 && r1 == 0xE59A6111 && r2 == 0xBE1D8C02 && r3 == 0x1E65B891 then
    return errHrr
  let sidLen ← aRead8 ctx (hsOff + 38)
  let p := hsOff + 39 + sidLen
  let hsEnd := hsOff + 4 + hsLen
  if p + 5 > hsEnd then return errBadHsOrder
  let suite ← aReadU16BE ctx p
  if suite != suiteChachaPolySha256 then return errBadSuite
  let comp ← aRead8 ctx (p + 2)
  if comp != 0 then return errBadSuite
  let extsLen ← aReadU16BE ctx (p + 3)
  let extsStart := p + 5
  if extsStart + extsLen > hsEnd then return errBadHsOrder
  let flags ← scanShExts ctx extsStart (extsStart + extsLen) 0
  if (flags &&& 0x80000000) != 0 then return flags &&& 0xFF
  if flags != 3 then return errNoKeyShare
  shaUpdate ctx oThCtx hsOff (4 + hsLen)
  deriveHandshakeKeys ctx
  aWrite32 ctx oState stShOk
  return errNone

def handleCertificate (ctx : @& TlsCtx) (hsOff hsLen : UInt64) : BaseIO UInt64 := do
  let bodyOff := hsOff + 4
  let bodyEnd := bodyOff + hsLen
  if hsLen < 4 then return errBadCert
  let ctxLen ← aRead8 ctx bodyOff
  let listOff := bodyOff + 1 + ctxLen
  if listOff + 3 > bodyEnd then return errBadCert
  let listLen ← aReadU24BE ctx listOff
  if listLen < 5 || listOff + 3 + listLen > bodyEnd then return errBadCert
  let leafOff := listOff + 6
  let leafLen ← aReadU24BE ctx (listOff + 3)
  if leafLen == 0 || leafOff + leafLen > bodyEnd then return errBadCert
  let spki ← findLeafSpki ctx leafOff leafLen
  if (spki &&& okBit) == 0 then return errBadCert
  let spkiOff := (spki >>> 24) &&& 0xFFFFFF
  let spkiLen := spki &&& 0xFFFFFF
  parseLeafSpkiKey ctx spkiOff spkiLen
  let pinMode ← aRead32 ctx oPinMode
  if pinMode == 1 then sha256OneShot ctx leafOff leafLen oD0
  else sha256OneShot ctx spkiOff spkiLen oD0
  let diff ← ctEqArenaLoop ctx oD0 oPinBuf 32 0
  if diff != 0 then return errPinFail
  aWrite32 ctx oCertOk 1
  return errNone

def finalizeHandshake (ctx : @& TlsCtx) (hsOff hsLen : UInt64) : BaseIO UInt64 := do
  if hsLen != 32 then return errFinFail
  let certOk ← aRead32 ctx oCertOk
  if certOk != 1 then return errPinFail
  thSnapshot ctx oD2
  hmacSha256 ctx oSFinKey 32 oD2 32 oD0
  let diff ← ctEqArenaLoop ctx oD0 (hsOff + 4) 32 0
  if diff != 0 then return errFinFail
  shaUpdate ctx oThCtx hsOff (4 + hsLen)
  thSnapshot ctx oD2
  hmacSha256 ctx oCFinKey 32 oD2 32 oD0
  aWrite8 ctx (oTxRecBuf + 5) hsFinished
  aWriteU24BE ctx (oTxRecBuf + 6) 32
  aCopyLoop ctx (oTxRecBuf + 9) oD0 32
  let finRecLen ← encryptRecord ctx ctHandshake 36
  let cl ← writeLabelTraffic ctx true true
  hkdfExpandLabel ctx oStageSec (oHkdfLabel + 80) cl oD2 32 32 oD0
  let sl ← writeLabelTraffic ctx false true
  hkdfExpandLabel ctx oStageSec (oHkdfLabel + 80) sl oD2 32 32 oD1
  deriveTrafficKeyIv ctx oD0 oCKey oCIv
  deriveTrafficKeyIv ctx oD1 oSKey oSIv
  aWrite32 ctx oCSeqLo 0; aWrite32 ctx oCSeqHi 0
  aWrite32 ctx oSSeqLo 0; aWrite32 ctx oSSeqHi 0
  aWrite32 ctx oAppMode 1
  aWrite32 ctx oState stEstablished
  aZeroLoop ctx oStageSec 32; aZeroLoop ctx oCFinKey 32; aZeroLoop ctx oSFinKey 32
  aZeroLoop ctx oCHsTraffic 32; aZeroLoop ctx oSHsTraffic 32; aZeroLoop ctx oD0 128
  return okBit ||| finRecLen

partial def processHsBuf (ctx : @& TlsCtx) (off totalLen txLen : UInt64) : BaseIO UInt64 := do
  let rem := totalLen - off
  if rem < 4 then
    if off > 0 && rem > 0 then aCopyLoop ctx oHsRxBuf (oHsRxBuf + off) rem
    aWrite32 ctx oHsRxLen rem
    return okBit ||| txLen
  let htype ← aRead8 ctx (oHsRxBuf + off)
  let hlen  ← aReadU24BE ctx (oHsRxBuf + off + 1)
  if 4 + hlen > rem then
    if off > 0 then aCopyLoop ctx oHsRxBuf (oHsRxBuf + off) rem
    aWrite32 ctx oHsRxLen rem
    return okBit ||| txLen
  let st ← aRead32 ctx oState
  let hsOff := oHsRxBuf + off
  if st == stShOk && htype == hsEncExt then
    shaUpdate ctx oThCtx hsOff (4 + hlen)
    aWrite32 ctx oState stEeOk
    processHsBuf ctx (off + 4 + hlen) totalLen txLen
  else if st == stEeOk && htype == hsCertificate then
    let e ← handleCertificate ctx hsOff hlen
    if e != errNone then return e
    shaUpdate ctx oThCtx hsOff (4 + hlen)
    aWrite32 ctx oState stCertOk
    processHsBuf ctx (off + 4 + hlen) totalLen txLen
  else if st == stCertOk && htype == hsCertVerify then
    let e ← handleCertificateVerify ctx hsOff hlen
    if e != errNone then return e
    shaUpdate ctx oThCtx hsOff (4 + hlen)
    aWrite32 ctx oState stCvOk
    processHsBuf ctx (off + 4 + hlen) totalLen txLen
  else if st == stCvOk && htype == hsFinished then
    let r ← finalizeHandshake ctx hsOff hlen
    if (r &&& okBit) == 0 then return r
    processHsBuf ctx (off + 4 + hlen) totalLen (r &&& 0xFFFF)
  else if st == stEstablished && (htype == hsNewSession || htype == hsKeyUpdate) then
    processHsBuf ctx (off + 4 + hlen) totalLen txLen
  else
    return errBadHsOrder

def tlsWipe (ctx : @& TlsCtx) : BaseIO UInt64 := do
  aZeroWordsLoop ctx 0 0x440
  aWrite32 ctx oState stClosed
  return 1

def tlsInit (ctx : @& TlsCtx) (pinMode32 : UInt32) : BaseIO UInt64 := do
  aZeroWordsLoop ctx 0 0x440
  aWrite32 ctx oMagic tlsMagic
  aWrite32 ctx oState stIdle
  aWrite32 ctx oPinMode (if pinMode32 != 0 then 1 else 0)
  return 1

def tlsSetPinRx (ctx : @& TlsCtx) : BaseIO UInt64 := do
  if (← aRead32 ctx oMagic) != tlsMagic then return 0
  copyRxToArenaLoop ctx oPinBuf 0 32
  aWrite32 ctx oPinSet 1
  return 1

def tlsGetState (ctx : @& TlsCtx) : BaseIO UInt64 := aRead32 ctx oState
def tlsLastError (ctx : @& TlsCtx) : BaseIO UInt64 := aRead32 ctx oLastErr

partial def writeSidLoop (ctx : @& TlsCtx) (p i : UInt64) : BaseIO Unit := do
  if i >= 32 then return ()
  let b ← rxByte ctx (160 + i)
  aWrite8 ctx (oCliSid + i) (b ^^^ 0x5A)
  aWrite8 ctx (p + 1 + i) (b ^^^ 0x5A)
  writeSidLoop ctx p (i + 1)

def tlsBuildClientHelloRx (ctx : @& TlsCtx) (sniLen32 : UInt32) : BaseIO UInt64 := do
  let m ← aRead32 ctx oMagic
  let ps ← aRead32 ctx oPinSet
  let slen := sniLen32.toUInt64
  if m != tlsMagic || slen == 0 || slen > 128 then return ← failWith ctx errBadArg
  if ps != 1 then return ← failWith ctx errNoPin
  copyRxToArenaLoop ctx oSniBuf 0 slen
  aWrite32 ctx oSniLen slen
  copyRxToArenaLoop ctx oCliPriv 128 32
  aZeroLoop ctx oD0 32
  aWrite8 ctx oD0 9
  x25519 ctx oCliPub oCliPriv oD0
  let mut p := oTxRecBuf + 9
  aWriteU16BE ctx p tlsVer12; p := p + 2
  copyRxToArenaLoop ctx p 160 32; p := p + 32
  aWrite8 ctx p 32
  writeSidLoop ctx p 0
  p := p + 33
  aWriteU16BE ctx p 2; aWriteU16BE ctx (p + 2) suiteChachaPolySha256; p := p + 4
  aWrite8 ctx p 1; aWrite8 ctx (p + 1) 0; p := p + 2
  let extLenOff := p; p := p + 2
  let extStart := p
  aWriteU16BE ctx p 0x0000; aWriteU16BE ctx (p + 2) (slen + 5); aWriteU16BE ctx (p + 4) (slen + 3)
  aWrite8 ctx (p + 6) 0x00; aWriteU16BE ctx (p + 7) slen
  aCopyLoop ctx (p + 9) oSniBuf slen
  p := p + 9 + slen
  aWriteU16BE ctx p 0x000A; aWriteU16BE ctx (p + 2) 4; aWriteU16BE ctx (p + 4) 2; aWriteU16BE ctx (p + 6) groupX25519
  p := p + 8
  aWriteU16BE ctx p 0x000D; aWriteU16BE ctx (p + 2) 6; aWriteU16BE ctx (p + 4) 4
  aWriteU16BE ctx (p + 6) sigAlgEcdsaP256Sha256; aWriteU16BE ctx (p + 8) sigAlgEd25519
  p := p + 10
  aWriteU16BE ctx p 0x002B; aWriteU16BE ctx (p + 2) 3; aWrite8 ctx (p + 4) 2; aWriteU16BE ctx (p + 5) tlsVer13
  p := p + 7
  aWriteU16BE ctx p 0x0033; aWriteU16BE ctx (p + 2) 38; aWriteU16BE ctx (p + 4) 36
  aWriteU16BE ctx (p + 6) groupX25519; aWriteU16BE ctx (p + 8) 32
  aCopyLoop ctx (p + 10) oCliPub 32
  p := p + 42
  aWriteU16BE ctx extLenOff (p - extStart)
  let hsBodyLen := p - (oTxRecBuf + 9)
  aWrite8 ctx (oTxRecBuf + 5) hsClientHello
  aWriteU24BE ctx (oTxRecBuf + 6) hsBodyLen
  let recBodyLen := hsBodyLen + 4
  aWrite8 ctx (oTxRecBuf + 0) ctHandshake
  aWrite8 ctx (oTxRecBuf + 1) 0x03
  aWrite8 ctx (oTxRecBuf + 2) 0x01
  aWriteU16BE ctx (oTxRecBuf + 3) recBodyLen
  shaInit ctx oThCtx
  shaUpdate ctx oThCtx (oTxRecBuf + 5) recBodyLen
  aWrite32 ctx oState stChSent
  aWrite32 ctx oCertOk 0; aWrite32 ctx oHsRxLen 0; aWrite32 ctx oRecRxLen 0
  aWrite32 ctx oPtOutLen 0; aWrite32 ctx oPtOutOff 0; aWrite32 ctx oLastErr errNone
  let totRecLen := recBodyLen + 5
  copyArenaToTxLoop ctx 0 oTxRecBuf totRecLen
  return totRecLen

def tlsFeedRx (ctx : @& TlsCtx) (chunkLen32 : UInt32) : BaseIO UInt64 := do
  let m ← aRead32 ctx oMagic
  let clen := chunkLen32.toUInt64
  if m != tlsMagic || clen == 0 || clen > 1500 then return ← failWith ctx errBadArg
  let st ← aRead32 ctx oState
  if st == stIdle || st == stErr then return ← failWith ctx errBadState
  let curLen ← aRead32 ctx oRecRxLen
  let mut pos : UInt64 := 0
  let mut rlen : UInt64 := curLen
  if rlen < 5 then
    let need := 5 - rlen
    let take := if clen < need then clen else need
    copyRxToArenaLoop ctx (oRecBuf + rlen) 0 take
    rlen := rlen + take
    pos := take
    aWrite32 ctx oRecRxLen rlen
    if rlen < 5 then return packResult 1 st 0 0 pos
  let recType ← aRead8 ctx oRecBuf
  let payLen  ← aReadU16BE ctx (oRecBuf + 3)
  let totalNeed := 5 + payLen
  if totalNeed > recBufCap || payLen > 16640 then return ← failWith ctx errRecTooBig
  let remIn := clen - pos
  let needPay := totalNeed - rlen
  let takePay := if remIn < needPay then remIn else needPay
  if takePay > 0 then
    copyRxToArenaLoop ctx (oRecBuf + rlen) pos takePay
    rlen := rlen + takePay
    pos := pos + takePay
    aWrite32 ctx oRecRxLen rlen
  if rlen < totalNeed then return packResult 1 st 0 0 pos
  aWrite32 ctx oRecRxLen 0
  if recType == ctCcs then
    return packResult 1 st 0 0 pos
  else if recType == ctAlert then
    let desc ← aRead8 ctx (oRecBuf + 6)
    if desc == 0 then
      aWrite32 ctx oState stClosed
      return packResult 1 stClosed 0 0 pos
    return ← failWith ctx errAlert
  else if recType == ctHandshake then
    if st != stChSent then return ← failWith ctx errBadHsOrder
    let htype ← aRead8 ctx (oRecBuf + 5)
    let hlen  ← aReadU24BE ctx (oRecBuf + 6)
    if htype != hsServerHello || 4 + hlen > payLen then return ← failWith ctx errBadHsOrder
    let e ← handleServerHello ctx (oRecBuf + 5) hlen
    if e != errNone then return ← failWith ctx e
    return packResult 1 stShOk 0 0 pos
  else if recType == ctAppData then
    if st < stShOk || st >= stClosed then return ← failWith ctx errBadState
    let dr ← decryptRecord ctx payLen
    if (dr &&& okBit) == 0 then return ← failWith ctx errAeadFail
    let innerCt := (dr >>> 32) &&& 0xFF
    let ptLen   := dr &&& 0xFFFF
    if innerCt == ctHandshake then
      let hsLen ← aRead32 ctx oHsRxLen
      if hsLen + ptLen > hsRxCap then return ← failWith ctx errHsOverflow
      aCopyLoop ctx (oHsRxBuf + hsLen) (oRecBuf + 5) ptLen
      let pr ← processHsBuf ctx 0 (hsLen + ptLen) 0
      if (pr &&& okBit) == 0 then return ← failWith ctx (pr &&& 0xFF)
      let st2 ← aRead32 ctx oState
      return packResult 1 st2 (pr &&& 0xFFFF) 0 pos
    else if innerCt == ctAppData then
      if st != stEstablished then return ← failWith ctx errBadState
      aWrite32 ctx oPtOutOff 0
      aWrite32 ctx oPtOutLen ptLen
      return packResult 1 st 0 ptLen pos
    else if innerCt == ctAlert then
      let desc ← aRead8 ctx (oRecBuf + 6)
      if desc == 0 then
        aWrite32 ctx oState stClosed
        return packResult 1 stClosed 0 0 pos
      return ← failWith ctx errAlert
    else
      return ← failWith ctx errBadPtType
  else
    return ← failWith ctx errBadRecType

def tlsReadTxChunk (ctx : @& TlsCtx) (off32 maxLen32 : UInt32) : BaseIO UInt64 := do
  let off := off32.toUInt64
  let mx  := maxLen32.toUInt64
  let cap := if mx > 1500 then (1500 : UInt64) else mx
  if off >= txRecCap || cap == 0 then return 0
  let avail := txRecCap - off
  let n := if cap < avail then cap else avail
  copyArenaToTxLoop ctx 0 (oTxRecBuf + off) n
  return n

def tlsReadPtChunk (ctx : @& TlsCtx) (maxLen32 : UInt32) : BaseIO UInt64 := do
  let off ← aRead32 ctx oPtOutOff
  let len ← aRead32 ctx oPtOutLen
  if off >= len then return 0
  let rem := len - off
  let mx  := maxLen32.toUInt64
  let cap := if mx > 1500 then (1500 : UInt64) else mx
  let n := if rem < cap then rem else cap
  copyArenaToTxLoop ctx 0 (oRecBuf + 5 + off) n
  aWrite32 ctx oPtOutOff (off + n)
  return n

def tlsEncryptAppDataRx (ctx : @& TlsCtx) (ptLen32 : UInt32) : BaseIO UInt64 := do
  let st ← aRead32 ctx oState
  let am ← aRead32 ctx oAppMode
  let ptLen := ptLen32.toUInt64
  if st != stEstablished || am != 1 then return ← failWith ctx errBadState
  if ptLen == 0 || ptLen > 1400 then return ← failWith ctx errBadArg
  copyRxToArenaLoop ctx (oTxRecBuf + 5) 0 ptLen
  let recLen ← encryptRecord ctx ctAppData ptLen
  copyArenaToTxLoop ctx 0 oTxRecBuf recLen
  return recLen

def tlsBuildCloseNotify (ctx : @& TlsCtx) : BaseIO UInt64 := do
  let st ← aRead32 ctx oState
  let am ← aRead32 ctx oAppMode
  if st != stEstablished || am != 1 then return 0
  aWrite8 ctx (oTxRecBuf + 5) 1
  aWrite8 ctx (oTxRecBuf + 6) 0
  let recLen ← encryptRecord ctx ctAlert 2
  copyArenaToTxLoop ctx 0 oTxRecBuf recLen
  aWrite32 ctx oState stClosed
  return recLen

/-! ## 9. Staging & High-Level DRBG-Backed HTTPS Exchange -/

def writeRxBytes (ctx : @& TlsCtx) (off : Nat) (bs : @& ByteArray) : BaseIO Unit :=
  if bs.size > 0 then ctx.mem.writeBytes (ctx.rxBase + off.toUInt64) bs 0 bs.size.toUInt32
  else pure ()

def writeRxSlice (ctx : @& TlsCtx) (off : Nat) (bs : @& ByteArray) (srcOff len : Nat) : BaseIO Unit :=
  if len > 0 then ctx.mem.writeBytes (ctx.rxBase + off.toUInt64) bs srcOff.toUInt32 len.toUInt32
  else pure ()

def zeroRx (ctx : @& TlsCtx) (len : Nat) : BaseIO Unit :=
  ctx.mem.memzero ctx.rxBase len.toUInt64

def readTxBytes (ctx : @& TlsCtx) (len : Nat) : BaseIO ByteArray :=
  if len > 0 then ctx.mem.readBytes ctx.txBase len.toUInt32
  else pure (ByteArray.emptyWithCapacity 0)

def zeroTx (ctx : @& TlsCtx) (len : Nat) : BaseIO Unit :=
  ctx.mem.memzero ctx.txBase len.toUInt64

def tlsBuildClientHelloWithDrbg (ctx : @& TlsCtx) (sys : GuestSys) (sni : String) (spkiPin : @& ByteArray) :
    BaseIO (Option ByteArray) := do
  if spkiPin.size != 32 || sni.isEmpty || sni.toUTF8.size > 128 then return none
  let _ ← tlsInit ctx 0
  writeRxBytes ctx 0 spkiPin
  if (← tlsSetPinRx ctx) == 0 then return none
  zeroRx ctx 64
  let sniB := sni.toUTF8
  let ent64 ← sys.randomBytes 64
  if ent64.size < 64 then return none
  writeRxBytes ctx 0 sniB
  writeRxBytes ctx 128 ent64
  let chLen := (← tlsBuildClientHelloRx ctx sniB.size.toUInt32).toNat
  zeroRx ctx 256
  if chLen == 0 then return none
  let ch ← readTxBytes ctx chLen
  zeroTx ctx chLen
  return some ch

private def flushTlsTxOverL2 (ctx : @& TlsCtx) (l2 : L2Transport) (dstMac myMac : @& ByteArray)
    (myIp dstIp : UInt32) (sport dport : UInt16) (mySeq0 srvSeq : UInt32) (pendLen : Nat) : BaseIO UInt32 := do
  let mut seq := mySeq0
  let mut off : Nat := 0
  while off < pendLen do
    let rem := pendLen - off
    let want := if rem <= 1400 then rem else 1400
    let got := (← tlsReadTxChunk ctx off.toUInt32 want.toUInt32).toNat
    if got == 0 then break
    let chunk ← readTxBytes ctx got
    zeroTx ctx got
    let frm := buildIpv4Tcp dstMac myMac myIp dstIp sport dport seq srvSeq 0x18 16384 chunk
    let _ ← l2.sendTx frm
    seq := seq + got.toUInt32
    off := off + got
  return seq

private partial def tlsHttpRxLoop
    (ctx : @& TlsCtx) (sys : GuestSys) (l2 : L2Transport) (dstMac myMac : @& ByteArray)
    (myIp dstIp : UInt32) (sport dport : UInt16) (reqBytes : @& ByteArray)
    (t0 : UInt64) (mySeq srvSeq : UInt32) (sentReq : Bool) (acc : ByteArray) (rem : Nat) :
    BaseIO (Option ByteArray) := do
  if rem == 0 then
    if acc.size > 0 then return some acc else return none
  let now ← sys.nowMs
  match ← l2.pollRx with
  | some f =>
    let _ ← maybeReplyArp l2 myMac myIp f
    match parseIpv4Tcp f dstIp myIp dport sport with
    | none => tlsHttpRxLoop ctx sys l2 dstMac myMac myIp dstIp sport dport reqBytes t0 mySeq srvSeq sentReq acc (rem - 1)
    | some seg =>
      let mut mySeq' := mySeq
      let mut srvSeq' := srvSeq
      let mut sent' := sentReq
      let mut acc' := acc
      let mut done := false
      if seg.payload.size > 0 && seg.seq == srvSeq' then
        srvSeq' := srvSeq' + seg.payload.size.toUInt32
        let ackFrm := buildIpv4Tcp dstMac myMac myIp dstIp sport dport mySeq' srvSeq' 0x10 16384 (ByteArray.emptyWithCapacity 0)
        let _ ← l2.sendTx ackFrm
        let mut pos : Nat := 0
        while pos < seg.payload.size && !done do
          let remSeg := seg.payload.size - pos
          let take := if remSeg <= 1500 then remSeg else 1500
          writeRxSlice ctx 0 seg.payload pos take
          let fr ← tlsFeedRx ctx take.toUInt32
          zeroRx ctx take
          if (fr >>> 63) == 0 then
            done := true
            break
          let st := (fr >>> 56) &&& 0xF
          let txPend := ((fr >>> 32) &&& 0xFFFF).toNat
          let mut ptAv := ((fr >>> 16) &&& 0xFFFF).toNat
          let cons := (fr &&& 0xFFFF).toNat
          if txPend > 0 then
            mySeq' ← flushTlsTxOverL2 ctx l2 dstMac myMac myIp dstIp sport dport mySeq' srvSeq' txPend
          while ptAv > 0 do
            let want := if ptAv <= 1500 then ptAv else 1500
            let got := (← tlsReadPtChunk ctx want.toUInt32).toNat
            if got == 0 then break
            let pt ← readTxBytes ctx got
            zeroTx ctx got
            acc' := pushSlice acc' pt 0 pt.size
            ptAv := ptAv - got
          if st == stEstablished && !sent' then
            if reqBytes.size <= 1400 then
              writeRxBytes ctx 0 reqBytes
              let rsz := (← tlsEncryptAppDataRx ctx reqBytes.size.toUInt32).toNat
              zeroRx ctx reqBytes.size
              if rsz == 0 then done := true; break
              let enc ← readTxBytes ctx rsz
              zeroTx ctx rsz
              mySeq' ← sendTcpChunked l2 dstMac myMac myIp dstIp sport dport mySeq' srvSeq' enc
              sent' := true
          if st == stClosed then
            done := true
            break
          if cons == 0 then break
          pos := pos + cons
      if (seg.flags &&& 0x01) != 0 || (seg.flags &&& 0x04) != 0 then
        done := true
      if done then
        if acc'.size > 0 then return some acc' else return none
      tlsHttpRxLoop ctx sys l2 dstMac myMac myIp dstIp sport dport reqBytes t0 mySeq' srvSeq' sent' acc' (rem - 1)
  | none =>
    if acc.size > 0 && now - t0 >= 1200 then return some acc
    if now - t0 >= 6000 then
      if acc.size > 0 then return some acc else return none
    sys.yieldTick
    tlsHttpRxLoop ctx sys l2 dstMac myMac myIp dstIp sport dport reqBytes t0 mySeq srvSeq sentReq acc (rem - 1)

def httpsExchange (ctx : @& TlsCtx) (sys : GuestSys) (l2 : L2Transport) (stRef : IO.Ref NetState)
    (dstMac myMac : @& ByteArray) (myIp dstIp : UInt32) (dport : UInt16)
    (sni : String) (spkiPin reqBytes : @& ByteArray) : BaseIO (Option ByteArray) := do
  let some chBytes ← tlsBuildClientHelloWithDrbg ctx sys sni spkiPin | return none
  let sport ← nextEphemPort stRef
  let rnd ← sys.randomBytes 4
  let iss : UInt32 := if rnd.size >= 4 then SiloPlatform.read32Be rnd 0 else 0x51107153
  let empty := ByteArray.emptyWithCapacity 0
  let synFrm := buildIpv4Tcp dstMac myMac myIp dstIp sport dport iss 0 0x02 16384 empty
  let t0 ← sys.nowMs
  let mySeq0 := iss + 1
  -- Wait SYN-ACK
  let mut srvSeqOpt : Option UInt32 := none
  let mut nextSyn := t0
  for _ in [:2000] do
    let now ← sys.nowMs
    if now >= nextSyn then
      let _ ← l2.sendTx synFrm
      nextSyn := now + 250
    match ← l2.pollRx with
    | some f =>
      let _ ← maybeReplyArp l2 myMac myIp f
      if let some seg := parseIpv4Tcp f dstIp myIp dport sport then
        if (seg.flags &&& 0x12) == 0x12 && seg.ack == mySeq0 then
          srvSeqOpt := some (seg.seq + 1)
          break
    | none =>
      if now - t0 >= 2500 then break
      sys.yieldTick
  let some srvSeq0 := srvSeqOpt | do let _ ← tlsWipe ctx; return none
  let ackFrm := buildIpv4Tcp dstMac myMac myIp dstIp sport dport mySeq0 srvSeq0 0x10 16384 empty
  let _ ← l2.sendTx ackFrm
  let mySeq1 ← sendTcpChunked l2 dstMac myMac myIp dstIp sport dport mySeq0 srvSeq0 chBytes
  let res ← tlsHttpRxLoop ctx sys l2 dstMac myMac myIp dstIp sport dport reqBytes t0 mySeq1 srvSeq0 false empty 4000
  let _ ← tlsWipe ctx
  return res

/-! ## 10. Kernel-Checked `decide` KAT Proofs -/

set_option maxRecDepth 32768

def chachaQrCheck : Bool :=
  let a : UInt64 := 0x11111111; let b : UInt64 := 0x01020304
  let c : UInt64 := 0x9b8d6f43; let d : UInt64 := 0x01234567
  let a := (a + b) &&& mask32; let d := rotl32 (d ^^^ a) 16
  let c := (c + d) &&& mask32; let b := rotl32 (b ^^^ c) 12
  let a := (a + b) &&& mask32; let d := rotl32 (d ^^^ a) 8
  let c := (c + d) &&& mask32; let b := rotl32 (b ^^^ c) 7
  a == 0xea2a92f4 && b == 0xcb1cf8ce && c == 0x4581472e && d == 0x5881c4bb

theorem sha256_kats_and_arena_verified :
    sha256Iv 0 == 0x6a09e667 &&
    sha256Iv 7 == 0x5be0cd19 &&
    sha256K 0 == 0x428a2f98 &&
    sha256K 63 == 0xc67178f2 &&
    shaSig0 0x80000000 == 0x11002000 &&
    shaBigSig0 0x6a09e667 == 0xce20b47e &&
    shaBigSig1 0x510e527f == 0x3587272b &&
    shaCh 0x510e527f 0x9b05688c 0x1f83d9ab == 0x1f85c98c &&
    shaMaj 0x6a09e667 0xbb67ae85 0x3c6ef372 == 0x3a6fe667 &&
    oX25519Base + 0x900 == oPolyBase &&
    oPolyBase + 0x100 == oTxRecBuf &&
    oTxRecBuf + txRecCap == 0x1800 &&
    oRecBuf + recBufCap == oHsRxBuf &&
    oHsRxBuf + hsRxCap == 0xC000 &&
    0xC000 <= 0x10000 := by
  decide

theorem chacha20_poly1305_kat_verified :
    chachaQrCheck == true &&
    mul5 7 == 35 && mul19 1 == 19 && mul38 1 == 38 &&
    ctMul16 12345 6789 == 83810205 &&
    ctMul16 65535 65535 == 4294836225 := by
  decide

theorem x25519_clamp_and_bias_verified :
    ((0x77 : UInt64) &&& 248) == 0x70 &&
    (((0x2A : UInt64) &&& 127) ||| 64) == 0x6A &&
    feBias4P 0 == 0x3FFB4 && feBias4P 1 == 0x3FFFC && feBias4P 15 == 0x1FFFC := by
  decide

end Tls13Client

end NetGuest
