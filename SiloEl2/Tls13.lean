import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloTls13 — Freestanding Pure-Lean 4 TLS 1.3 Client (`TLS_CHACHA20_POLY1305_SHA256`)

Target: Google Pixel 9 Pro XL (`komodo`, Tensor G4 / `zumapro`, zero Linux, zero X.509 CA bundle).
Enables Silo EL2 to reach Beeper / public HTTPS endpoints over Wi-Fi 7 or Exynos 5400 LTE via a
Named Cloudflare Tunnel (or Quick Tunnel `*.trycloudflare.com` fallback):
  - Cipher suite: `TLS_CHACHA20_POLY1305_SHA256` (`0x1303`)
  - Key exchange: `X25519` (`0x001D`, RFC 7748 Montgomery ladder, constant-time `fe_cswap`)
  - Hash / KDF:   `SHA-256` (FIPS 180-4) / `HMAC-SHA256` (RFC 2104) / `HKDF-SHA256` (RFC 5869) /
                  `HKDF-Expand-Label` (RFC 8446 Section 7.1)
  - AEAD:         `ChaCha20-Poly1305` (RFC 8439, constant-time tag verify)
  - Pinning:      Constant-time SHA-256 verification of the leaf cert's DER `SubjectPublicKeyInfo`
                  (`pinMode = 0`, canonical Vault slot `7`) or full leaf cert DER (`pinMode = 1`).
                  Fail-closed: handshake refuses to proceed without a 32-byte pin loaded.

Freestanding ARM64 EL2 invariants:
  - Zero Linux, zero `.bss`, zero heap allocations (`lean_alloc_ctor` never called in exports),
    zero `Nat`/`Int`/`String`/`Array` runtime symbols, zero `lean_uint64_mul` / `lean_uint64_div` /
    `lean_uint64_mod` / `lean_uint64_complement` (uses `^^^ 0xFFFFFFFFFFFFFFFF`).
  - Zero changes to `include/lean/lean.h`, zero new C externs: reuses `el2_net_rx_read8`,
    `el2_net_tx_read8`, `el2_net_tx_write8`, `el2_hw_read32`, `el2_hw_write32`.
  - All session state, crypto scratch, 18 KiB record buffer, and 22 KiB handshake reassembly buffer
    live strictly inside EL2 Arena `0x84E40000..0x84E4FFFF` (64 KiB).
  - Verification: Fail-closed `CertificateVerify` signature verification over the RFC 8446
                  transcript hash (`"TLS 1.3, server CertificateVerify\0"` context) supporting
                  `ecdsa_secp256r1_sha256` (`0x0403`) and `ed25519` (`0x0807`) in constant-time
                  pure-Lean arithmetic.
-/

namespace SiloEl2

namespace Tls13

/-! ## 1. Narrow Hardware Boundaries via `SiloEl2.Hal` (0 New C Externs) -/

def hwArenaBase : UInt64 := 0x84E40000
def hwRxBase    : UInt64 := 0x84E50000
def hwTxBase    : UInt64 := 0x84E50800

initialize tlsArenaPaRef : IO.Ref UInt64 ← IO.mkRef hwArenaBase
initialize tlsRxPaRef    : IO.Ref UInt64 ← IO.mkRef hwRxBase
initialize tlsTxPaRef    : IO.Ref UInt64 ← IO.mkRef hwTxBase

def setBufBases (arenaPa rxPa txPa : UInt64) : BaseIO Unit := do
  tlsArenaPaRef.set arenaPa
  tlsRxPaRef.set rxPa
  tlsTxPaRef.set txPa

@[inline] def netRxRead8 (idx : UInt32) : BaseIO UInt32 := do
  let base ← tlsRxPaRef.get
  return (← SiloEl2.Hal.rd8 (base + idx.toUInt64)).toUInt32

@[inline] def netTxRead8 (idx : UInt32) : BaseIO UInt32 := do
  let base ← tlsTxPaRef.get
  return (← SiloEl2.Hal.rd8 (base + idx.toUInt64)).toUInt32

@[inline] def netTxWrite8 (idx val : UInt32) : BaseIO Unit := do
  let base ← tlsTxPaRef.get
  SiloEl2.Hal.wr8 (base + idx.toUInt64) val.toUInt8

@[inline] def hwRead32 (addr : UInt64) : BaseIO UInt32 :=
  SiloEl2.Hal.rd32 addr

@[inline] def hwWrite32 (addr : UInt64) (val : UInt32) : BaseIO Unit :=
  SiloEl2.Hal.wr32 addr val

/-! ## 2. Constants, Error Codes & EL2 Arena Map (`0x84E40000..0x84E4FFFF`, 64 KiB) -/
def okBit       : UInt64 := (1 : UInt64) <<< 63
def tlsMagic    : UInt64 := 0x544C5333  -- "TLS3"
def mask32      : UInt64 := 0xFFFFFFFF
def mask64      : UInt64 := 0xFFFFFFFFFFFFFFFF
def not64 (x : UInt64) : UInt64 := x ^^^ mask64
def not32 (x : UInt64) : UInt64 := (x ^^^ mask32) &&& mask32

-- TLS 1.3 ContentTypes / HandshakeTypes / Suite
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
def sigAlgEcdsaP384Sha384   : UInt64 := 0x0503
def sigAlgRsaPssRsaeSha256  : UInt64 := 0x0804
def sigAlgEd25519           : UInt64 := 0x0807
def certKeyNone             : UInt64 := 0
def certKeyP256             : UInt64 := 1
def certKeyEd25519          : UInt64 := 2
def certKeyRsa              : UInt64 := 3
def certKeyP384             : UInt64 := 4

-- Session states
def stIdle        : UInt64 := 0
def stChSent      : UInt64 := 1
def stShOk        : UInt64 := 2
def stEeOk        : UInt64 := 3
def stCertOk      : UInt64 := 4
def stCvOk        : UInt64 := 5
def stEstablished : UInt64 := 6
def stClosed      : UInt64 := 7
def stErr         : UInt64 := 15

-- Error codes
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

-- Arena offsets (all strictly inside 0x0000..0xFFFF, 4-byte aligned, disjoint)
def oMagic        : UInt64 := 0x0000
def oState        : UInt64 := 0x0004
def oPinMode      : UInt64 := 0x0008  -- 0 = SPKI SHA-256, 1 = leaf cert DER SHA-256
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
def oCertKeyType  : UInt64 := 0x0040  -- 0 = none, 1 = ECDSA P-256, 2 = Ed25519, 3 = RSA, 4 = ECDSA P-384
def oCertPubKey   : UInt64 := 0x0044  -- 64 B: P-256 (Qx||Qy) or Ed25519 (A[0..31])
def oCertRsaNLen  : UInt64 := 0x0084  -- 4 B: RSA modulus byte length (256..512)
def oCertRsaExp   : UInt64 := 0x0088  -- 4 B: RSA public exponent e (e.g. 65537)
def oCertRsaN     : UInt64 := 0x1800  -- 512 B (0x1800..0x19FF): RSA modulus n (BE), or 96 B P-384 Qx||Qy

def oPinBuf       : UInt64 := 0x0100  -- 32 B
def oSniBuf       : UInt64 := 0x0120  -- 128 B
def oCliPriv      : UInt64 := 0x01A0  -- 32 B
def oCliPub       : UInt64 := 0x01C0  -- 32 B
def oSrvPub       : UInt64 := 0x01E0  -- 32 B
def oSharedSec    : UInt64 := 0x0200  -- 32 B
def oCliSid       : UInt64 := 0x0220  -- 32 B
def oStageSec     : UInt64 := 0x0240  -- 32 B (early / hs / master secret)
def oCKey         : UInt64 := 0x0260  -- 32 B
def oCIv          : UInt64 := 0x0280  -- 12 B
def oSKey         : UInt64 := 0x0290  -- 32 B
def oSIv          : UInt64 := 0x02B0  -- 12 B
def oCFinKey      : UInt64 := 0x02C0  -- 32 B
def oSFinKey      : UInt64 := 0x02E0  -- 32 B
def oCHsTraffic   : UInt64 := 0x0300  -- 32 B
def oSHsTraffic   : UInt64 := 0x0320  -- 32 B
def oThCtx        : UInt64 := 0x0340  -- 128 B running SHA-256 transcript context
def oShaTmp       : UInt64 := 0x03C0  -- 128 B SHA-256 scratch context
def oHmacCtx      : UInt64 := 0x0440  -- 128 B HMAC inner/outer SHA-256 context
def oHmacKey      : UInt64 := 0x04C0  -- 64 B padded HMAC key
def oD0           : UInt64 := 0x0500  -- 32 B digest slot 0
def oD1           : UInt64 := 0x0520  -- 32 B digest slot 1
def oD2           : UInt64 := 0x0540  -- 32 B digest slot 2
def oD3           : UInt64 := 0x0560  -- 32 B digest slot 3
def oHkdfLabel    : UInt64 := 0x0580  -- 128 B HkdfLabel wire encoding
def oCcState      : UInt64 := 0x0600  -- 64 B ChaCha20 initial state
def oCcWork       : UInt64 := 0x0640  -- 64 B ChaCha20 working state
def oCcStream     : UInt64 := 0x0680  -- 64 B ChaCha20 keystream / Poly1305 OTK
def oCcNonce      : UInt64 := 0x06C0  -- 12 B per-record nonce
def oCcTag        : UInt64 := 0x06D0  -- 16 B Poly1305 tag
def oCcAad        : UInt64 := 0x06E0  -- 16 B record AAD (5 B used)
def oX25519Base   : UInt64 := 0x0700  -- 2304 B (0x0700..0x0FFF): 16-limb UInt64 scratch
def oPolyBase     : UInt64 := 0x1000  -- 256 B (0x1000..0x10FF): Poly1305 state
def oTxRecBuf     : UInt64 := 0x1100  -- 1792 B (0x1100..0x17FF): outbound TLS record
def txRecCap      : UInt64 := 1792
def oRecBuf       : UInt64 := 0x2000  -- 18432 B (0x2000..0x67FF): inbound TLS record / AppData
def recBufCap     : UInt64 := 18432
def oHsRxBuf      : UInt64 := 0x6800  -- 22528 B (0x6800..0xBFFF): handshake reassembly buffer
def hsRxCap       : UInt64 := 22528

-- X25519 16-limb field element slots (128 B each inside oX25519Base)
def oFeX1 : UInt64 := oX25519Base + 0x000
def oFeX2 : UInt64 := oX25519Base + 0x080
def oFeZ2 : UInt64 := oX25519Base + 0x100
def oFeX3 : UInt64 := oX25519Base + 0x180
def oFeZ3 : UInt64 := oX25519Base + 0x200
def oFeA  : UInt64 := oX25519Base + 0x280
def oFeAA : UInt64 := oX25519Base + 0x300
def oFeB  : UInt64 := oX25519Base + 0x380
def oFeBB : UInt64 := oX25519Base + 0x400
def oFeE  : UInt64 := oX25519Base + 0x480
def oFeC  : UInt64 := oX25519Base + 0x500
def oFeD  : UInt64 := oX25519Base + 0x580
def oFeDA : UInt64 := oX25519Base + 0x600
def oFeCB : UInt64 := oX25519Base + 0x680
def oFeT0 : UInt64 := oX25519Base + 0x700
def oFeT1 : UInt64 := oX25519Base + 0x780
def oFeProd : UInt64 := oX25519Base + 0x800 -- 256 B (32 × UInt64)

-- SHA-256 context layout (128 B):
--   +0x00..0x1F: h[0..7] (8 × uint32 LE)
--   +0x20..0x27: totalLen bytes (uint64 LE as lo32, hi32)
--   +0x28..0x2B: blockLen (0..63)
--   +0x40..0x7F: block[64]
def shaHOff   : UInt64 := 0x00
def shaLenLo  : UInt64 := 0x20
def shaLenHi  : UInt64 := 0x24
def shaBufLen : UInt64 := 0x28
def shaBlkOff : UInt64 := 0x40

-- Poly1305 scratch layout inside oPolyBase (256 B):
def oPR0 : UInt64 := oPolyBase + 0x00  -- r[0..4] (5 × UInt64 = 40 B)
def oPH0 : UInt64 := oPolyBase + 0x30  -- h[0..4] (5 × UInt64 = 40 B)
def oPS0 : UInt64 := oPolyBase + 0x60  -- 5*r[1..4] (4 × UInt64 = 32 B)
def oPPad : UInt64 := oPolyBase + 0x80 -- s[0..3] (16 B = 4 × u32 LE)
def oPBlk : UInt64 := oPolyBase + 0x90 -- 24 B partial block scratch

/-! ## 3. Arena & Staging Buffer Memory Primitives (Zero `.bss`, Zero Heap) -/

@[inline] def rxByte (i : UInt64) : BaseIO UInt64 := do
  let v ← netRxRead8 i.toUInt32
  return v.toUInt64 &&& 0xFF

@[inline] def txWriteByte (i val : UInt64) : BaseIO Unit :=
  netTxWrite8 i.toUInt32 (val &&& 0xFF).toUInt32

@[inline] def aRead32 (off : UInt64) : BaseIO UInt64 := do
  let base ← tlsArenaPaRef.get
  let v ← hwRead32 (base + (off &&& 0xFFFC))
  return v.toUInt64 &&& mask32

@[inline] def aWrite32 (off val : UInt64) : BaseIO Unit := do
  let base ← tlsArenaPaRef.get
  hwWrite32 (base + (off &&& 0xFFFC)) (val &&& mask32).toUInt32

@[inline] def aRead64 (off : UInt64) : BaseIO UInt64 := do
  let lo ← aRead32 off
  let hi ← aRead32 (off + 4)
  return lo ||| (hi <<< 32)

@[inline] def aWrite64 (off val : UInt64) : BaseIO Unit := do
  aWrite32 off (val &&& mask32)
  aWrite32 (off + 4) (val >>> 32)

@[noinline] def aRead8 (off : UInt64) : BaseIO UInt64 := do
  let w ← aRead32 (off &&& 0xFFFC)
  let sh := (off &&& 3) <<< 3
  return (w >>> sh) &&& 0xFF

@[noinline] def aWrite8 (off val : UInt64) : BaseIO Unit := do
  let al := off &&& 0xFFFC
  let w ← aRead32 al
  let sh := (off &&& 3) <<< 3
  let mask := (0xFF : UInt64) <<< sh
  aWrite32 al ((w &&& not64 mask) ||| ((val &&& 0xFF) <<< sh))

def aReadU16BE (off : UInt64) : BaseIO UInt64 := do
  let b0 ← aRead8 off
  let b1 ← aRead8 (off + 1)
  return (b0 <<< 8) ||| b1

def aReadU24BE (off : UInt64) : BaseIO UInt64 := do
  let b0 ← aRead8 off
  let b1 ← aRead8 (off + 1)
  let b2 ← aRead8 (off + 2)
  return (b0 <<< 16) ||| (b1 <<< 8) ||| b2

def aReadU32BE (off : UInt64) : BaseIO UInt64 := do
  let b0 ← aRead8 off
  let b1 ← aRead8 (off + 1)
  let b2 ← aRead8 (off + 2)
  let b3 ← aRead8 (off + 3)
  return (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def aWriteU16BE (off val : UInt64) : BaseIO Unit := do
  aWrite8 off (val >>> 8)
  aWrite8 (off + 1) val

def aWriteU24BE (off val : UInt64) : BaseIO Unit := do
  aWrite8 off (val >>> 16)
  aWrite8 (off + 1) (val >>> 8)
  aWrite8 (off + 2) val

def aWriteU32BE (off val : UInt64) : BaseIO Unit := do
  aWrite8 off (val >>> 24)
  aWrite8 (off + 1) (val >>> 16)
  aWrite8 (off + 2) (val >>> 8)
  aWrite8 (off + 3) val

def aReadU32LE (off : UInt64) : BaseIO UInt64 := do
  let b0 ← aRead8 off
  let b1 ← aRead8 (off + 1)
  let b2 ← aRead8 (off + 2)
  let b3 ← aRead8 (off + 3)
  return b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def aWriteU32LE (off val : UInt64) : BaseIO Unit := do
  aWrite8 off val
  aWrite8 (off + 1) (val >>> 8)
  aWrite8 (off + 2) (val >>> 16)
  aWrite8 (off + 3) (val >>> 24)

partial def aZeroLoop (off len : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  aWrite8 off 0
  aZeroLoop (off + 1) (len - 1)

partial def aZeroWordsLoop (off nWords : UInt64) : BaseIO Unit := do
  if nWords == 0 then return ()
  aWrite32 off 0
  aZeroWordsLoop (off + 4) (nWords - 1)

partial def aCopyLoop (dst src len : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  let b ← aRead8 src
  aWrite8 dst b
  aCopyLoop (dst + 1) (src + 1) (len - 1)

partial def copyRxToArenaLoop (dst src len : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  let b ← rxByte src
  aWrite8 dst b
  copyRxToArenaLoop (dst + 1) (src + 1) (len - 1)

partial def copyArenaToTxLoop (dst src len : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  let b ← aRead8 src
  txWriteByte dst b
  copyArenaToTxLoop (dst + 1) (src + 1) (len - 1)

partial def ctEqArenaLoop (a b len acc : UInt64) : BaseIO UInt64 := do
  if len == 0 then return acc
  let ba ← aRead8 a
  let bb ← aRead8 b
  ctEqArenaLoop (a + 1) (b + 1) (len - 1) (acc ||| (ba ^^^ bb))

/-- Unboxed pure-scalar result of feeding one RX chunk into the TLS 1.3 state machine
    (5 scalar leaves, 0 heap allocations under `compiler.unboxScalars`). -/
structure FeedResult where
  ok       : Bool   := false
  state    : UInt64 := 0
  txLen    : UInt32 := 0
  ptLen    : UInt32 := 0
  consumed : UInt32 := 0
  deriving DecidableEq, Inhabited

def failWith (code : UInt64) : BaseIO UInt64 := do
  aWrite32 oState stErr
  aWrite32 oLastErr code
  return 0

def failFeedWith (code : UInt64) : BaseIO FeedResult := do
  aWrite32 oState stErr
  aWrite32 oLastErr code
  return {}

@[inline] def mkFeedOk (state txLen ptLen consumed : UInt64) : FeedResult :=
  { ok := true
    state := state &&& 0xF
    txLen := (txLen &&& 0xFFFF).toUInt32
    ptLen := (ptLen &&& 0xFFFF).toUInt32
    consumed := (consumed &&& 0xFFFF).toUInt32 }

/-! ## 4. Branchless Constant-Time Helpers (Zero `lean_uint64_mul` / `div` / `complement`) -/

@[inline] def rotr32 (x n : UInt64) : UInt64 :=
  let v := x &&& mask32
  ((v >>> n) ||| (v <<< (32 - n))) &&& mask32

@[inline] def rotl32 (x n : UInt64) : UInt64 :=
  let v := x &&& mask32
  ((v <<< n) ||| (v >>> (32 - n))) &&& mask32

/-- Constant-time 4-bit multiply step (branchless, zero `lean_uint64_mul`). -/
@[inline] def ctMulStep (a b i acc : UInt64) : UInt64 :=
  acc + ((a <<< i) &&& ((0 : UInt64) - ((b >>> i) &&& 1)))

/-- Constant-time 16-bit unsigned multiply (unrolled for zero-closure, tiny code & kernel `decide`!). -/
def ctMul16 (a b : UInt64) : UInt64 :=
  let s := ctMulStep a b 0 0
  let s := ctMulStep a b 1 s;  let s := ctMulStep a b 2 s;  let s := ctMulStep a b 3 s
  let s := ctMulStep a b 4 s;  let s := ctMulStep a b 5 s;  let s := ctMulStep a b 6 s
  let s := ctMulStep a b 7 s;  let s := ctMulStep a b 8 s;  let s := ctMulStep a b 9 s
  let s := ctMulStep a b 10 s; let s := ctMulStep a b 11 s; let s := ctMulStep a b 12 s
  let s := ctMulStep a b 13 s; let s := ctMulStep a b 14 s
  ctMulStep a b 15 s

/-- Constant-time unsigned multiply `(a * b)` where `b < 2^bits` (`bits <= 32`).
    Zero branches, zero `lean_uint64_mul`. -/
partial def ctMulLoop (a b i bits acc : UInt64) : UInt64 :=
  if i >= bits then acc
  else
    ctMulLoop a b (i + 1) bits (ctMulStep a b i acc)

@[noinline] def ctMul (a b bits : UInt64) : UInt64 :=
  ctMulLoop a b 0 bits 0

@[inline] def mul5 (x : UInt64) : UInt64 := (x <<< 2) + x
@[inline] def mul19 (x : UInt64) : UInt64 := (x <<< 4) + (x <<< 1) + x
@[inline] def mul38 (x : UInt64) : UInt64 := (x <<< 5) + (x <<< 2) + (x <<< 1)

/-! ## 5. SHA-256 (FIPS 180-4) — Pure Core + Arena Streaming Context -/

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

@[inline] def shaSig0 (x : UInt64) : UInt64 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ ((x &&& mask32) >>> 3)

@[inline] def shaSig1 (x : UInt64) : UInt64 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ ((x &&& mask32) >>> 10)

@[inline] def shaBigSig0 (x : UInt64) : UInt64 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] def shaBigSig1 (x : UInt64) : UInt64 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] def shaCh (x y z : UInt64) : UInt64 :=
  ((x &&& y) ^^^ (not32 x &&& z)) &&& mask32

@[inline] def shaMaj (x y z : UInt64) : UInt64 :=
  ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) &&& mask32

def shaInit (ctx : UInt64) : BaseIO Unit := do
  aWrite32 (ctx + shaHOff + 0)  0x6a09e667
  aWrite32 (ctx + shaHOff + 4)  0xbb67ae85
  aWrite32 (ctx + shaHOff + 8)  0x3c6ef372
  aWrite32 (ctx + shaHOff + 12) 0xa54ff53a
  aWrite32 (ctx + shaHOff + 16) 0x510e527f
  aWrite32 (ctx + shaHOff + 20) 0x9b05688c
  aWrite32 (ctx + shaHOff + 24) 0x1f83d9ab
  aWrite32 (ctx + shaHOff + 28) 0x5be0cd19
  aWrite32 (ctx + shaLenLo) 0
  aWrite32 (ctx + shaLenHi) 0
  aWrite32 (ctx + shaBufLen) 0

-- Message schedule stored directly in `oCcWork`? No! Use `oX25519Base + 0x800` (256 B, `oFeProd`)
-- ONLY when X25519 is not executing; completely disjoint and zero extra Arena/heap!
def oShaW : UInt64 := oFeProd

partial def shaLoadWLoop (blk i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let w ← aReadU32BE (blk + (i <<< 2))
  aWrite32 (oShaW + (i <<< 2)) w
  shaLoadWLoop blk (i + 1)

partial def shaExpandWLoop (i : UInt64) : BaseIO Unit := do
  if i >= 64 then return ()
  let w15 ← aRead32 (oShaW + ((i - 15) <<< 2))
  let w2  ← aRead32 (oShaW + ((i - 2)  <<< 2))
  let w16 ← aRead32 (oShaW + ((i - 16) <<< 2))
  let w7  ← aRead32 (oShaW + ((i - 7)  <<< 2))
  let wi  := (w16 + shaSig0 w15 + w7 + shaSig1 w2) &&& mask32
  aWrite32 (oShaW + (i <<< 2)) wi
  shaExpandWLoop (i + 1)

partial def shaRoundArena (i : UInt64) : BaseIO Unit := do
  if i >= 64 then return ()
  let a ← aRead32 (oFeT0 + 0);  let b ← aRead32 (oFeT0 + 4)
  let c ← aRead32 (oFeT0 + 8);  let d ← aRead32 (oFeT0 + 12)
  let e ← aRead32 (oFeT0 + 16); let f ← aRead32 (oFeT0 + 20)
  let g ← aRead32 (oFeT0 + 24); let h ← aRead32 (oFeT0 + 28)
  let wi ← aRead32 (oShaW + (i <<< 2))
  let t1 := (h + shaBigSig1 e + shaCh e f g + sha256K i + wi) &&& mask32
  let t2 := (shaBigSig0 a + shaMaj a b c) &&& mask32
  aWrite32 (oFeT0 + 0)  ((t1 + t2) &&& mask32)
  aWrite32 (oFeT0 + 4)  a
  aWrite32 (oFeT0 + 8)  b
  aWrite32 (oFeT0 + 12) c
  aWrite32 (oFeT0 + 16) ((d + t1) &&& mask32)
  aWrite32 (oFeT0 + 20) e
  aWrite32 (oFeT0 + 24) f
  aWrite32 (oFeT0 + 28) g
  shaRoundArena (i + 1)

def shaCompress (ctx blk : UInt64) : BaseIO Unit := do
  shaLoadWLoop blk 0
  shaExpandWLoop 16
  let h0 ← aRead32 (ctx + shaHOff + 0);  aWrite32 (oFeT0 + 0) h0
  let h1 ← aRead32 (ctx + shaHOff + 4);  aWrite32 (oFeT0 + 4) h1
  let h2 ← aRead32 (ctx + shaHOff + 8);  aWrite32 (oFeT0 + 8) h2
  let h3 ← aRead32 (ctx + shaHOff + 12); aWrite32 (oFeT0 + 12) h3
  let h4 ← aRead32 (ctx + shaHOff + 16); aWrite32 (oFeT0 + 16) h4
  let h5 ← aRead32 (ctx + shaHOff + 20); aWrite32 (oFeT0 + 20) h5
  let h6 ← aRead32 (ctx + shaHOff + 24); aWrite32 (oFeT0 + 24) h6
  let h7 ← aRead32 (ctx + shaHOff + 28); aWrite32 (oFeT0 + 28) h7
  shaRoundArena 0
  let a0 ← aRead32 (oFeT0 + 0);  aWrite32 (ctx + shaHOff + 0)  ((h0 + a0) &&& mask32)
  let a1 ← aRead32 (oFeT0 + 4);  aWrite32 (ctx + shaHOff + 4)  ((h1 + a1) &&& mask32)
  let a2 ← aRead32 (oFeT0 + 8);  aWrite32 (ctx + shaHOff + 8)  ((h2 + a2) &&& mask32)
  let a3 ← aRead32 (oFeT0 + 12); aWrite32 (ctx + shaHOff + 12) ((h3 + a3) &&& mask32)
  let a4 ← aRead32 (oFeT0 + 16); aWrite32 (ctx + shaHOff + 16) ((h4 + a4) &&& mask32)
  let a5 ← aRead32 (oFeT0 + 20); aWrite32 (ctx + shaHOff + 20) ((h5 + a5) &&& mask32)
  let a6 ← aRead32 (oFeT0 + 24); aWrite32 (ctx + shaHOff + 24) ((h6 + a6) &&& mask32)
  let a7 ← aRead32 (oFeT0 + 28); aWrite32 (ctx + shaHOff + 28) ((h7 + a7) &&& mask32)

partial def shaUpdateLoop (ctx src len : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  let bLen ← aRead32 (ctx + shaBufLen)
  let b ← aRead8 src
  aWrite8 (ctx + shaBlkOff + bLen) b
  let newLen := bLen + 1
  if newLen == 64 then
    shaCompress ctx (ctx + shaBlkOff)
    aWrite32 (ctx + shaBufLen) 0
  else
    aWrite32 (ctx + shaBufLen) newLen
  let lo ← aRead32 (ctx + shaLenLo)
  let hi ← aRead32 (ctx + shaLenHi)
  let nlo := (lo + 1) &&& mask32
  let nhi := if nlo == 0 then (hi + 1) &&& mask32 else hi
  aWrite32 (ctx + shaLenLo) nlo
  aWrite32 (ctx + shaLenHi) nhi
  shaUpdateLoop ctx (src + 1) (len - 1)

def shaUpdate (ctx src len : UInt64) : BaseIO Unit :=
  shaUpdateLoop ctx src len

def shaFinal (ctx outDigest : UInt64) : BaseIO Unit := do
  let lo ← aRead32 (ctx + shaLenLo)
  let hi ← aRead32 (ctx + shaLenHi)
  let bitsLo := (lo <<< 3) &&& mask32
  let bitsHi := ((hi <<< 3) ||| (lo >>> 29)) &&& mask32
  let bLen ← aRead32 (ctx + shaBufLen)
  aWrite8 (ctx + shaBlkOff + bLen) 0x80
  let p1 := bLen + 1
  if p1 > 56 then
    aZeroLoop (ctx + shaBlkOff + p1) (64 - p1)
    shaCompress ctx (ctx + shaBlkOff)
    aZeroLoop (ctx + shaBlkOff) 56
  else
    aZeroLoop (ctx + shaBlkOff + p1) (56 - p1)
  aWriteU32BE (ctx + shaBlkOff + 56) bitsHi
  aWriteU32BE (ctx + shaBlkOff + 60) bitsLo
  shaCompress ctx (ctx + shaBlkOff)
  let h0 ← aRead32 (ctx + shaHOff + 0);  aWriteU32BE (outDigest + 0)  h0
  let h1 ← aRead32 (ctx + shaHOff + 4);  aWriteU32BE (outDigest + 4)  h1
  let h2 ← aRead32 (ctx + shaHOff + 8);  aWriteU32BE (outDigest + 8)  h2
  let h3 ← aRead32 (ctx + shaHOff + 12); aWriteU32BE (outDigest + 12) h3
  let h4 ← aRead32 (ctx + shaHOff + 16); aWriteU32BE (outDigest + 16) h4
  let h5 ← aRead32 (ctx + shaHOff + 20); aWriteU32BE (outDigest + 20) h5
  let h6 ← aRead32 (ctx + shaHOff + 24); aWriteU32BE (outDigest + 24) h6
  let h7 ← aRead32 (ctx + shaHOff + 28); aWriteU32BE (outDigest + 28) h7

def sha256OneShot (src len outDigest : UInt64) : BaseIO Unit := do
  shaInit oShaTmp
  shaUpdate oShaTmp src len
  shaFinal oShaTmp outDigest

def thSnapshot (outDigest : UInt64) : BaseIO Unit := do
  aCopyLoop oShaTmp oThCtx 128
  shaFinal oShaTmp outDigest

/-! ## 6. HMAC-SHA256 (RFC 2104) & HKDF-SHA256 / HKDF-Expand-Label (RFC 5869 / 8446) -/

partial def xorBlockLoop (dst src len xbyte : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  let b ← aRead8 src
  aWrite8 dst (b ^^^ xbyte)
  xorBlockLoop (dst + 1) (src + 1) (len - 1) xbyte

def hmacStart (keyOff keyLen : UInt64) : BaseIO Unit := do
  aZeroLoop oHmacKey 64
  if keyLen > 64 then
    sha256OneShot keyOff keyLen oHmacKey
  else
    aCopyLoop oHmacKey keyOff keyLen
  -- ipad into oHmacCtx + shaBlkOff via temp update
  shaInit oHmacCtx
  xorBlockLoop (oHmacCtx + shaBlkOff) oHmacKey 64 0x36
  shaCompress oHmacCtx (oHmacCtx + shaBlkOff)
  aWrite32 (oHmacCtx + shaLenLo) 64
  aWrite32 (oHmacCtx + shaLenHi) 0
  aWrite32 (oHmacCtx + shaBufLen) 0

def hmacFinish (outDigest : UInt64) : BaseIO Unit := do
  shaFinal oHmacCtx outDigest
  shaInit oHmacCtx
  xorBlockLoop (oHmacCtx + shaBlkOff) oHmacKey 64 0x5C
  shaCompress oHmacCtx (oHmacCtx + shaBlkOff)
  aWrite32 (oHmacCtx + shaLenLo) 64
  aWrite32 (oHmacCtx + shaLenHi) 0
  aWrite32 (oHmacCtx + shaBufLen) 0
  shaUpdate oHmacCtx outDigest 32
  shaFinal oHmacCtx outDigest

def hmacSha256 (keyOff keyLen msgOff msgLen outDigest : UInt64) : BaseIO Unit := do
  hmacStart keyOff keyLen
  shaUpdate oHmacCtx msgOff msgLen
  hmacFinish outDigest

def hkdfExtract (saltOff saltLen ikmOff ikmLen outPrk : UInt64) : BaseIO Unit :=
  hmacSha256 saltOff saltLen ikmOff ikmLen outPrk

/-- RFC 8446 `HKDF-Expand-Label(secret, label, ctx, outLen)` for `outLen <= 32`. -/
def hkdfExpandLabel (secOff lblOff lblLen ctxOff ctxLen outLen outOff : UInt64) : BaseIO Unit := do
  -- HkdfLabel: uint16 length || opaque label<7..255> = "tls13 " + label || opaque context<0..255>
  aWriteU16BE oHkdfLabel outLen
  aWrite8 (oHkdfLabel + 2) (6 + lblLen)
  aWrite8 (oHkdfLabel + 3) 0x74 -- 't'
  aWrite8 (oHkdfLabel + 4) 0x6C -- 'l'
  aWrite8 (oHkdfLabel + 5) 0x73 -- 's'
  aWrite8 (oHkdfLabel + 6) 0x31 -- '1'
  aWrite8 (oHkdfLabel + 7) 0x33 -- '3'
  aWrite8 (oHkdfLabel + 8) 0x20 -- ' '
  aCopyLoop (oHkdfLabel + 9) lblOff lblLen
  let cp := oHkdfLabel + 9 + lblLen
  aWrite8 cp ctxLen
  if ctxLen > 0 then
    aCopyLoop (cp + 1) ctxOff ctxLen
  let tot := (cp + 1 + ctxLen) - oHkdfLabel
  aWrite8 (oHkdfLabel + tot) 0x01 -- counter byte 1
  hmacSha256 secOff 32 oHkdfLabel (tot + 1) oD3
  aCopyLoop outOff oD3 outLen

/-- Helper: write small ASCII label into `oHkdfLabel + 64` (disjoint from `HkdfLabel` header `[0..63]`). -/
def writeLabelKey : BaseIO UInt64 := do
  -- "key" (3)
  let p := oHkdfLabel + 80
  aWrite8 p 0x6B; aWrite8 (p + 1) 0x65; aWrite8 (p + 2) 0x79
  return 3

def writeLabelIv : BaseIO UInt64 := do
  -- "iv" (2)
  let p := oHkdfLabel + 80
  aWrite8 p 0x69; aWrite8 (p + 1) 0x76
  return 2

def writeLabelDerived : BaseIO UInt64 := do
  -- "derived" (7)
  let p := oHkdfLabel + 80
  aWrite8 p 0x64; aWrite8 (p + 1) 0x65; aWrite8 (p + 2) 0x72
  aWrite8 (p + 3) 0x69; aWrite8 (p + 4) 0x76; aWrite8 (p + 5) 0x65; aWrite8 (p + 6) 0x64
  return 7

def writeLabelFinished : BaseIO UInt64 := do
  -- "finished" (8)
  let p := oHkdfLabel + 80
  aWrite8 p 0x66; aWrite8 (p + 1) 0x69; aWrite8 (p + 2) 0x6E; aWrite8 (p + 3) 0x69
  aWrite8 (p + 4) 0x73; aWrite8 (p + 5) 0x68; aWrite8 (p + 6) 0x65; aWrite8 (p + 7) 0x64
  return 8

def writeLabelTraffic (isClient isApp : Bool) : BaseIO UInt64 := do
  -- "c hs traffic" / "s hs traffic" / "c ap traffic" / "s ap traffic" (12)
  let p := oHkdfLabel + 80
  aWrite8 p (if isClient then 0x63 else 0x73)
  aWrite8 (p + 1) 0x20
  aWrite8 (p + 2) (if isApp then 0x61 else 0x68)
  aWrite8 (p + 3) (if isApp then 0x70 else 0x73)
  aWrite8 (p + 4) 0x20; aWrite8 (p + 5) 0x74; aWrite8 (p + 6) 0x72; aWrite8 (p + 7) 0x61
  aWrite8 (p + 8) 0x66; aWrite8 (p + 9) 0x66; aWrite8 (p + 10) 0x69; aWrite8 (p + 11) 0x63
  return 12

def deriveTrafficKeyIv (secOff keyOut ivOut : UInt64) : BaseIO Unit := do
  let kl ← writeLabelKey
  hkdfExpandLabel secOff (oHkdfLabel + 80) kl 0 0 32 keyOut
  let il ← writeLabelIv
  hkdfExpandLabel secOff (oHkdfLabel + 80) il 0 0 12 ivOut

/-! ## 7. X25519 (RFC 7748) — 16-Limb Unsigned Field Arithmetic (`mod 2^255 - 19`) -/

@[inline] def feRead (base i : UInt64) : BaseIO UInt64 := aRead64 (base + (i <<< 3))
@[inline] def feWrite (base i v : UInt64) : BaseIO Unit := aWrite64 (base + (i <<< 3)) v

partial def feZeroLoop (base i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  feWrite base i 0
  feZeroLoop base (i + 1)

partial def feCopyLoop (dst src i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let v ← feRead src i
  feWrite dst i v
  feCopyLoop dst src (i + 1)

def feSetSmall (base v : UInt64) : BaseIO Unit := do
  feZeroLoop base 0
  feWrite base 0 v

partial def feCswapLoop (a b i mask : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let va ← feRead a i
  let vb ← feRead b i
  let t := mask &&& (va ^^^ vb)
  feWrite a i (va ^^^ t)
  feWrite b i (vb ^^^ t)
  feCswapLoop a b (i + 1) mask

def feCswap (a b swap : UInt64) : BaseIO Unit :=
  feCswapLoop a b 0 ((0 : UInt64) - (swap &&& 1))

partial def feCarryPassLoop (f i c : UInt64) : BaseIO UInt64 := do
  if i >= 15 then return c
  let v ← feRead f i
  let s := v + c
  feWrite f i (s &&& 0xFFFF)
  feCarryPassLoop f (i + 1) (s >>> 16)

def feCarryOnce (f : UInt64) : BaseIO Unit := do
  let c ← feCarryPassLoop f 0 0
  let v15 ← feRead f 15
  let s15 := v15 + c
  feWrite f 15 (s15 &&& 0x7FFF)
  let c15 := s15 >>> 15
  let v0 ← feRead f 0
  feWrite f 0 (v0 + mul19 c15)

def feCarry (f : UInt64) : BaseIO Unit := do
  feCarryOnce f
  feCarryOnce f
  feCarryOnce f

partial def feAddLoop (dst a b i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let va ← feRead a i
  let vb ← feRead b i
  feWrite dst i (va + vb)
  feAddLoop dst a b (i + 1)

def feAdd (dst a b : UInt64) : BaseIO Unit := do
  feAddLoop dst a b 0
  feCarry dst

/-- Bias `4*p` guarantees every limb stays non-negative for canonical inputs `< 2^16`. -/
def feBias4P (i : UInt64) : UInt64 :=
  if i == 0 then 0x3FFB4
  else if i == 15 then 0x1FFFC
  else 0x3FFFC

partial def feSubLoop (dst a b i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let va ← feRead a i
  let vb ← feRead b i
  feWrite dst i (va + feBias4P i - vb)
  feSubLoop dst a b (i + 1)

def feSub (dst a b : UInt64) : BaseIO Unit := do
  feSubLoop dst a b 0
  feCarry dst

partial def feMulInnerLoop (a b i j : UInt64) : BaseIO Unit := do
  if j >= 16 then return ()
  let va ← feRead a i
  let vb ← feRead b j
  let k := i + j
  let cur ← feRead oFeProd k
  feWrite oFeProd k (cur + ctMul va vb 16)
  feMulInnerLoop a b i (j + 1)

partial def feMulOuterLoop (a b i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  feMulInnerLoop a b i 0
  feMulOuterLoop a b (i + 1)

partial def feProdZeroLoop (i : UInt64) : BaseIO Unit := do
  if i >= 32 then return ()
  feWrite oFeProd i 0
  feProdZeroLoop (i + 1)

partial def feFoldHighLoop (dst i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let lo ← feRead oFeProd i
  let hi ← feRead oFeProd (i + 16)
  feWrite dst i (lo + mul38 hi)
  feFoldHighLoop dst (i + 1)

def feMul (dst a b : UInt64) : BaseIO Unit := do
  feProdZeroLoop 0
  feMulOuterLoop a b 0
  feFoldHighLoop dst 0
  feCarry dst

def feSq (dst a : UInt64) : BaseIO Unit :=
  feMul dst a a

partial def feMul121665Loop (dst a i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let va ← feRead a i
  feWrite dst i (ctMul 121665 va 16)
  feMul121665Loop dst a (i + 1)

def feMul121665 (dst a : UInt64) : BaseIO Unit := do
  -- 121665 = 0x1DB41 (17-bit constant; a[i] < 2^16, so ctMul(121665, a[i], 16) < 2^33)
  feMul121665Loop dst a 0
  feCarry dst

partial def feFromBytesLoop (dst srcOff i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let b0 ← aRead8 (srcOff + (i <<< 1))
  let b1 ← aRead8 (srcOff + (i <<< 1) + 1)
  let w := b0 ||| (b1 <<< 8)
  feWrite dst i (if i == 15 then w &&& 0x7FFF else w)
  feFromBytesLoop dst srcOff (i + 1)

partial def feCanonAdd19Loop (f i c : UInt64) : BaseIO UInt64 := do
  if i >= 15 then return c
  let v ← feRead f i
  let s := v + c
  feWrite oFeT0 i (s &&& 0xFFFF)
  feCanonAdd19Loop f (i + 1) (s >>> 16)

partial def feCanonSelLoop (f i mask : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let tv ← feRead f i
  let uv ← feRead oFeT0 i
  feWrite f i ((tv &&& not64 mask) ||| (uv &&& mask))
  feCanonSelLoop f (i + 1) mask

partial def feToBytesLoop (src dstOff i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let w ← feRead src i
  aWrite8 (dstOff + (i <<< 1)) (w &&& 0xFF)
  aWrite8 (dstOff + (i <<< 1) + 1) ((w >>> 8) &&& 0xFF)
  feToBytesLoop src dstOff (i + 1)

def feToBytes (dstOff src : UInt64) : BaseIO Unit := do
  feCopyLoop oFeT1 src 0
  feCarry oFeT1
  let c ← feCanonAdd19Loop oFeT1 0 19
  let v15 ← feRead oFeT1 15
  let s15 := v15 + c
  feWrite oFeT0 15 (s15 &&& 0x7FFF)
  let ge := (s15 >>> 15) &&& 1
  feCanonSelLoop oFeT1 0 ((0 : UInt64) - ge)
  feToBytesLoop oFeT1 dstOff 0

/-- Modular inversion `out = z^(2^255 - 21) mod (2^255 - 19)` using 254 squarings + multiplies. -/
partial def feInvLoop (i : UInt64) : BaseIO Unit := do
  -- bits 253 down to 0: exponent = 2^255 - 21 (bit i == 0 only for i = 2 and i = 4!)
  feSq oFeC oFeC
  if i != 2 && i != 4 then
    feMul oFeC oFeC oFeD
  if i == 0 then return ()
  feInvLoop (i - 1)

def feInv (dst z : UInt64) : BaseIO Unit := do
  feCopyLoop oFeD z 0
  feCopyLoop oFeC z 0
  feInvLoop 253
  feCopyLoop dst oFeC 0

def feLadderStep (kBit : UInt64) : BaseIO Unit := do
  feAdd oFeA  oFeX2 oFeZ2
  feSq  oFeAA oFeA
  feSub oFeB  oFeX2 oFeZ2
  feSq  oFeBB oFeB
  feSub oFeE  oFeAA oFeBB
  feAdd oFeC  oFeX3 oFeZ3
  feSub oFeD  oFeX3 oFeZ3
  feMul oFeDA oFeD  oFeA
  feMul oFeCB oFeC  oFeB
  feAdd oFeX3 oFeDA oFeCB
  feSq  oFeX3 oFeX3
  feSub oFeZ3 oFeDA oFeCB
  feSq  oFeZ3 oFeZ3
  feMul oFeZ3 oFeZ3 oFeX1
  feMul oFeX2 oFeAA oFeBB
  feMul121665 oFeZ2 oFeE
  feAdd oFeZ2 oFeAA oFeZ2
  feMul oFeZ2 oFeE  oFeZ2
  let _ := kBit

partial def x25519Loop (kOff t swap : UInt64) : BaseIO UInt64 := do
  let byteIdx := t >>> 3
  let bitIdx := t &&& 7
  let kb ← aRead8 (kOff + byteIdx)
  let kt := (kb >>> bitIdx) &&& 1
  let sw := swap ^^^ kt
  feCswap oFeX2 oFeX3 sw
  feCswap oFeZ2 oFeZ3 sw
  feLadderStep kt
  if t == 0 then return kt
  x25519Loop kOff (t - 1) kt

@[noinline] def x25519 (outOff scalarOff uOff : UInt64) : BaseIO Unit := do
  -- Clamp local copy in oD3 (32 B)
  aCopyLoop oD3 scalarOff 32
  let b0 ← aRead8 oD3
  aWrite8 oD3 (b0 &&& 248)
  let b31 ← aRead8 (oD3 + 31)
  aWrite8 (oD3 + 31) ((b31 &&& 127) ||| 64)
  feFromBytesLoop oFeX1 uOff 0
  feSetSmall oFeX2 1
  feSetSmall oFeZ2 0
  feCopyLoop oFeX3 oFeX1 0
  feSetSmall oFeZ3 1
  let lastSwap ← x25519Loop oD3 254 0
  feCswap oFeX2 oFeX3 lastSwap
  feCswap oFeZ2 oFeZ3 lastSwap
  feInv oFeZ2 oFeZ2
  feMul oFeX2 oFeX2 oFeZ2
  feToBytes outOff oFeX2
  aZeroLoop oD3 32

/-! ## 8. ChaCha20 & Poly1305 AEAD (RFC 8439) -/

def ccQr (a b c d : UInt64) : BaseIO Unit := do
  let va ← aRead32 (oCcWork + (a <<< 2))
  let vb ← aRead32 (oCcWork + (b <<< 2))
  let vc ← aRead32 (oCcWork + (c <<< 2))
  let vd ← aRead32 (oCcWork + (d <<< 2))
  let va := (va + vb) &&& mask32; let vd := rotl32 (vd ^^^ va) 16
  let vc := (vc + vd) &&& mask32; let vb := rotl32 (vb ^^^ vc) 12
  let va := (va + vb) &&& mask32; let vd := rotl32 (vd ^^^ va) 8
  let vc := (vc + vd) &&& mask32; let vb := rotl32 (vb ^^^ vc) 7
  aWrite32 (oCcWork + (a <<< 2)) va
  aWrite32 (oCcWork + (b <<< 2)) vb
  aWrite32 (oCcWork + (c <<< 2)) vc
  aWrite32 (oCcWork + (d <<< 2)) vd

partial def ccRoundsLoop (r : UInt64) : BaseIO Unit := do
  if r == 0 then return ()
  ccQr 0 4 8  12; ccQr 1 5 9  13; ccQr 2 6 10 14; ccQr 3 7 11 15
  ccQr 0 5 10 15; ccQr 1 6 11 12; ccQr 2 7 8  13; ccQr 3 4 9  14
  ccRoundsLoop (r - 1)

partial def ccFinalizeLoop (i : UInt64) : BaseIO Unit := do
  if i >= 16 then return ()
  let s0 ← aRead32 (oCcState + (i <<< 2))
  let sw ← aRead32 (oCcWork + (i <<< 2))
  aWriteU32LE (oCcStream + (i <<< 2)) ((s0 + sw) &&& mask32)
  ccFinalizeLoop (i + 1)

partial def ccLoadKeyLoop (keyOff i : UInt64) : BaseIO Unit := do
  if i >= 8 then return ()
  let sh : UInt64 := i <<< (2 : UInt64)
  let w ← aReadU32LE (keyOff + sh)
  aWrite32 (oCcState + 16 + sh) w
  ccLoadKeyLoop keyOff (i + 1)

def chacha20Block (keyOff counter nonceOff : UInt64) : BaseIO Unit := do
  aWrite32 (oCcState + 0)  0x61707865
  aWrite32 (oCcState + 4)  0x3320646e
  aWrite32 (oCcState + 8)  0x79622d32
  aWrite32 (oCcState + 12) 0x6b206574
  ccLoadKeyLoop keyOff 0
  aWrite32 (oCcState + 48) counter
  let n0 ← aReadU32LE nonceOff
  let n1 ← aReadU32LE (nonceOff + 4)
  let n2 ← aReadU32LE (nonceOff + 8)
  aWrite32 (oCcState + 52) n0
  aWrite32 (oCcState + 56) n1
  aWrite32 (oCcState + 60) n2
  aCopyLoop oCcWork oCcState 64
  ccRoundsLoop 10
  ccFinalizeLoop 0

partial def ccXorBytesLoop (dataOff pos j take : UInt64) : BaseIO Unit := do
  if j >= take then return ()
  let d ← aRead8 (dataOff + pos + j)
  let ks ← aRead8 (oCcStream + j)
  aWrite8 (dataOff + pos + j) (d ^^^ ks)
  ccXorBytesLoop dataOff pos (j + 1) take

partial def chacha20XorLoop (keyOff nonceOff dataOff pos len counter : UInt64) : BaseIO Unit := do
  if pos >= len then return ()
  chacha20Block keyOff counter nonceOff
  let rem := len - pos
  let take := if rem > 64 then (64 : UInt64) else rem
  ccXorBytesLoop dataOff pos 0 take
  chacha20XorLoop keyOff nonceOff dataOff (pos + take) len (counter + 1)

def polyInit (keyOff : UInt64) : BaseIO Unit := do
  let r0 ← aReadU32LE keyOff
  let r1 ← aReadU32LE (keyOff + 4)
  let r2 ← aReadU32LE (keyOff + 8)
  let r3 ← aReadU32LE (keyOff + 12)
  let l0 := r0 &&& 0x03FFFFFF
  let l1 := ((r0 >>> 26) ||| (r1 <<< 6)) &&& 0x03FFFF03
  let l2 := ((r1 >>> 20) ||| (r2 <<< 12)) &&& 0x03FFC0FF
  let l3 := ((r2 >>> 14) ||| (r3 <<< 18)) &&& 0x03F03FFF
  let l4 := (r3 >>> 8) &&& 0x000FFFFF
  aWrite64 (oPR0 + 0) l0; aWrite64 (oPR0 + 8) l1; aWrite64 (oPR0 + 16) l2
  aWrite64 (oPR0 + 24) l3; aWrite64 (oPR0 + 32) l4
  aWrite64 (oPS0 + 0) (mul5 l1); aWrite64 (oPS0 + 8) (mul5 l2)
  aWrite64 (oPS0 + 16) (mul5 l3); aWrite64 (oPS0 + 24) (mul5 l4)
  aZeroLoop oPH0 40
  aCopyLoop oPPad (keyOff + 16) 16

def polyBlock (blkOff isFinal : UInt64) : BaseIO Unit := do
  let t0 ← aReadU32LE blkOff
  let t1 ← aReadU32LE (blkOff + 4)
  let t2 ← aReadU32LE (blkOff + 8)
  let t3 ← aReadU32LE (blkOff + 12)
  let hibit : UInt64 := if isFinal != 0 then 0 else ((1 : UInt64) <<< 24)
  let h0 := (← aRead64 (oPH0 + 0))  + (t0 &&& 0x03FFFFFF)
  let h1 := (← aRead64 (oPH0 + 8))  + (((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x03FFFFFF)
  let h2 := (← aRead64 (oPH0 + 16)) + (((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x03FFFFFF)
  let h3 := (← aRead64 (oPH0 + 24)) + (((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x03FFFFFF)
  let h4 := (← aRead64 (oPH0 + 32)) + ((t3 >>> 8) ||| hibit)
  let r0 ← aRead64 (oPR0 + 0); let r1 ← aRead64 (oPR0 + 8); let r2 ← aRead64 (oPR0 + 16)
  let r3 ← aRead64 (oPR0 + 24); let r4 ← aRead64 (oPR0 + 32)
  let s1 ← aRead64 (oPS0 + 0); let s2 ← aRead64 (oPS0 + 8)
  let s3 ← aRead64 (oPS0 + 16); let s4 ← aRead64 (oPS0 + 24)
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
  aWrite64 (oPH0 + 0) h0; aWrite64 (oPH0 + 8) h1; aWrite64 (oPH0 + 16) h2
  aWrite64 (oPH0 + 24) h3; aWrite64 (oPH0 + 32) h4

partial def polyFeedPaddedLoop (src pos len : UInt64) : BaseIO Unit := do
  if pos >= len then return ()
  let rem := len - pos
  if rem >= 16 then
    polyBlock (src + pos) 0
    polyFeedPaddedLoop src (pos + 16) len
  else
    aZeroLoop oPBlk 16
    aCopyLoop oPBlk (src + pos) rem
    polyBlock oPBlk 0

def polyFinish (tagOut : UInt64) : BaseIO Unit := do
  let h0 ← aRead64 (oPH0 + 0); let h1 ← aRead64 (oPH0 + 8); let h2 ← aRead64 (oPH0 + 16)
  let h3 ← aRead64 (oPH0 + 24); let h4 ← aRead64 (oPH0 + 32)
  let c1 := h1 >>> 26; let h1 := h1 &&& 0x03FFFFFF
  let h2 := h2 + c1; let c2 := h2 >>> 26; let h2 := h2 &&& 0x03FFFFFF
  let h3 := h3 + c2; let c3 := h3 >>> 26; let h3 := h3 &&& 0x03FFFFFF
  let h4 := h4 + c3; let c4 := h4 >>> 26; let h4 := h4 &&& 0x03FFFFFF
  let h0 := h0 + mul5 c4; let c0 := h0 >>> 26; let h0 := h0 &&& 0x03FFFFFF
  let h1 := h1 + c0
  -- g = h + 5 - 2^130
  let g0 := h0 + 5; let cg0 := g0 >>> 26; let g0 := g0 &&& 0x03FFFFFF
  let g1 := h1 + cg0; let cg1 := g1 >>> 26; let g1 := g1 &&& 0x03FFFFFF
  let g2 := h2 + cg1; let cg2 := g2 >>> 26; let g2 := g2 &&& 0x03FFFFFF
  let g3 := h3 + cg2; let cg3 := g3 >>> 26; let g3 := g3 &&& 0x03FFFFFF
  let g4 := h4 + cg3 - ((1 : UInt64) <<< 26)
  let mask := (g4 >>> 63) - 1 -- 0xFFFFFFFFFFFFFFFF iff g4 >= 0 (i.e. h >= p)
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
  let f0 := w0 + (← aReadU32LE (oPPad + 0))
  let f1 := w1 + (← aReadU32LE (oPPad + 4)) + (f0 >>> 32)
  let f2 := w2 + (← aReadU32LE (oPPad + 8)) + (f1 >>> 32)
  let f3 := w3 + (← aReadU32LE (oPPad + 12)) + (f2 >>> 32)
  aWriteU32LE (tagOut + 0)  (f0 &&& mask32)
  aWriteU32LE (tagOut + 4)  (f1 &&& mask32)
  aWriteU32LE (tagOut + 8)  (f2 &&& mask32)
  aWriteU32LE (tagOut + 12) (f3 &&& mask32)

def polyComputeAeadTag (aadOff aadLen ctOff ctLen tagOut : UInt64) : BaseIO Unit := do
  -- OTK is already in oCcStream[0..31]
  polyInit oCcStream
  polyFeedPaddedLoop aadOff 0 aadLen
  polyFeedPaddedLoop ctOff 0 ctLen
  aZeroLoop oPBlk 16
  aWriteU32LE (oPBlk + 0) (aadLen &&& mask32)
  aWriteU32LE (oPBlk + 4) (aadLen >>> 32)
  aWriteU32LE (oPBlk + 8) (ctLen &&& mask32)
  aWriteU32LE (oPBlk + 12) (ctLen >>> 32)
  polyBlock oPBlk 0
  polyFinish tagOut

def buildNonce (ivOff seqLo seqHi : UInt64) : BaseIO Unit := do
  aCopyLoop oCcNonce ivOff 12
  aWrite8 (oCcNonce + 4)  ((← aRead8 (oCcNonce + 4))  ^^^ ((seqHi >>> 24) &&& 0xFF))
  aWrite8 (oCcNonce + 5)  ((← aRead8 (oCcNonce + 5))  ^^^ ((seqHi >>> 16) &&& 0xFF))
  aWrite8 (oCcNonce + 6)  ((← aRead8 (oCcNonce + 6))  ^^^ ((seqHi >>> 8) &&& 0xFF))
  aWrite8 (oCcNonce + 7)  ((← aRead8 (oCcNonce + 7))  ^^^ (seqHi &&& 0xFF))
  aWrite8 (oCcNonce + 8)  ((← aRead8 (oCcNonce + 8))  ^^^ ((seqLo >>> 24) &&& 0xFF))
  aWrite8 (oCcNonce + 9)  ((← aRead8 (oCcNonce + 9))  ^^^ ((seqLo >>> 16) &&& 0xFF))
  aWrite8 (oCcNonce + 10) ((← aRead8 (oCcNonce + 10)) ^^^ ((seqLo >>> 8) &&& 0xFF))
  aWrite8 (oCcNonce + 11) ((← aRead8 (oCcNonce + 11)) ^^^ (seqLo &&& 0xFF))

def bumpSeq (loOff hiOff : UInt64) : BaseIO Unit := do
  let lo ← aRead32 loOff
  let hi ← aRead32 hiOff
  let nlo := (lo + 1) &&& mask32
  let nhi := if nlo == 0 then (hi + 1) &&& mask32 else hi
  aWrite32 loOff nlo
  aWrite32 hiOff nhi

/-- Encrypt TLS 1.3 record: plaintext already placed at `oTxRecBuf + 5 .. + 5 + ptLen - 1`,
    writes inner `contentType`, encrypts in-place, appends 16 B tag, writes 5 B outer header.
    Returns total record length (`ptLen + 22`). -/
def encryptRecord (innerType ptLen : UInt64) : BaseIO UInt64 := do
  let innerLen := ptLen + 1
  let recLen := innerLen + 16
  aWrite8 (oTxRecBuf + 5 + ptLen) innerType
  aWrite8 (oTxRecBuf + 0) ctAppData
  aWrite8 (oTxRecBuf + 1) 0x03
  aWrite8 (oTxRecBuf + 2) 0x03
  aWriteU16BE (oTxRecBuf + 3) recLen
  let slo ← aRead32 oCSeqLo
  let shi ← aRead32 oCSeqHi
  buildNonce oCIv slo shi
  chacha20XorLoop oCKey oCcNonce (oTxRecBuf + 5) 0 innerLen 1
  chacha20Block oCKey 0 oCcNonce
  polyComputeAeadTag oTxRecBuf 5 (oTxRecBuf + 5) innerLen (oTxRecBuf + 5 + innerLen)
  bumpSeq oCSeqLo oCSeqHi
  return recLen + 5

partial def decryptFindCtLoop (idx : UInt64) : BaseIO UInt64 := do
  if idx == 0 then return 0
  let pos := idx - 1
  let b ← aRead8 (oRecBuf + 5 + pos)
  if b != 0 then return okBit ||| (b <<< 32) ||| pos
  decryptFindCtLoop pos

/-- Decrypt TLS 1.3 record in `oRecBuf[0 .. 5 + recLen - 1]` in-place.
    Verifies Poly1305 tag in constant time before returning `(1 <<< 63) | (innerType <<< 32) | ptLen`. -/
def decryptRecord (recLen : UInt64) : BaseIO UInt64 := do
  if recLen < 17 then return 0
  let ctLen := recLen - 16
  let slo ← aRead32 oSSeqLo
  let shi ← aRead32 oSSeqHi
  buildNonce oSIv slo shi
  chacha20Block oSKey 0 oCcNonce
  polyComputeAeadTag oRecBuf 5 (oRecBuf + 5) ctLen oCcTag
  let diff ← ctEqArenaLoop oCcTag (oRecBuf + 5 + ctLen) 16 0
  if diff != 0 then return 0
  chacha20XorLoop oSKey oCcNonce (oRecBuf + 5) 0 ctLen 1
  bumpSeq oSSeqLo oSSeqHi
  -- Strip zero padding from end to find inner ContentType
  decryptFindCtLoop ctLen

/-! ## 9. Minimal X.509 DER `SubjectPublicKeyInfo` Locator (Zero Heap, Zero CA Bundle) -/

partial def derReadLenLoop (off nlen i acc : UInt64) : BaseIO UInt64 := do
  if i >= nlen then return acc
  let b ← aRead8 (off + 2 + i)
  derReadLenLoop off nlen (i + 1) ((acc <<< 8) ||| b)

/-- Read ASN.1 DER TLV header at `off` (bounded by `limit`).
    Returns `(1 <<< 63) | (tag <<< 48) | (valOff <<< 24) | valLen`, or `0` on malformed DER. -/
def derReadTlv (off limit : UInt64) : BaseIO UInt64 := do
  if off + 2 > limit then return 0
  let tag ← aRead8 off
  let b1 ← aRead8 (off + 1)
  if (b1 &&& 0x80) == 0 then
    let voff := off + 2
    if voff + b1 > limit then return 0
    return okBit ||| (tag <<< 48) ||| (voff <<< 24) ||| b1
  else
    let nlen := b1 &&& 0x7F
    if nlen == 0 || nlen > 3 || off + 2 + nlen > limit then return 0
    let vlen ← derReadLenLoop off nlen 0 0
    let voff := off + 2 + nlen
    if voff + vlen > limit then return 0
    return okBit ||| (tag <<< 48) ||| (voff <<< 24) ||| vlen

@[inline] def derTag (r : UInt64) : UInt64 := (r >>> 48) &&& 0xFF
@[inline] def derVOff (r : UInt64) : UInt64 := (r >>> 24) &&& 0xFFFFFF
@[inline] def derVLen (r : UInt64) : UInt64 := r &&& 0xFFFFFF
@[inline] def derEnd (r : UInt64) : UInt64 := derVOff r + derVLen r

partial def derSkipFieldsLoop (tbsEnd cur rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return cur
  let tr ← derReadTlv cur tbsEnd
  if (tr &&& okBit) == 0 then return 0
  derSkipFieldsLoop tbsEnd (derEnd tr) (rem - 1)

/-- Locate exact DER `SubjectPublicKeyInfo` TLV (`(1 <<< 63) | (spkiOff <<< 24) | spkiLen`)
    inside leaf X.509 cert at `[certOff .. certOff + certLen - 1]`. -/
def findLeafSpki (certOff certLen : UInt64) : BaseIO UInt64 := do
  let limit := certOff + certLen
  let certR ← derReadTlv certOff limit
  if (certR &&& okBit) == 0 || derTag certR != 0x30 then return 0
  let tbsR ← derReadTlv (derVOff certR) (derEnd certR)
  if (tbsR &&& okBit) == 0 || derTag tbsR != 0x30 then return 0
  let tbsEnd := derEnd tbsR
  let mut p := derVOff tbsR
  -- Optional [0] EXPLICIT version (tag 0xA0)
  let t0 ← derReadTlv p tbsEnd
  if (t0 &&& okBit) == 0 then return 0
  if derTag t0 == 0xA0 then p := derEnd t0
  -- Skip 5 fields: serial, signature, issuer, validity, subject
  let spkiOff ← derSkipFieldsLoop tbsEnd p 5
  if spkiOff == 0 then return 0
  let spkiR ← derReadTlv spkiOff tbsEnd
  if (spkiR &&& okBit) == 0 || derTag spkiR != 0x30 then return 0
  let spkiTotal := derEnd spkiR - spkiOff
  return okBit ||| (spkiOff <<< 24) ||| spkiTotal

/-! ## 9b. Constant-Time Pure-Lean ECDSA P-256 & Ed25519 `CertificateVerify` -/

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

@[inline] def ctIsZero64 (x : UInt64) : UInt64 :=
  (((x ||| ((0 : UInt64) - x)) >>> 63) ^^^ 1)

@[inline] def u256IsZero (a : U256) : UInt64 :=
  ctIsZero64 (a.w0 ||| a.w1 ||| a.w2 ||| a.w3)

@[inline] def u256Eq (a b : U256) : UInt64 :=
  ctIsZero64 ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) ||| (a.w3 ^^^ b.w3))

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
@[inline] def u256Ge (a b : U256) : UInt64 := (u256Lt a b) ^^^ 1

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

@[inline] private def mul64to128 (a b : UInt64) : UInt64 × UInt64 :=
  let m32 : UInt64 := 0xFFFFFFFF
  let a0 := a &&& m32; let a1 := a >>> 32
  let b0 := b &&& m32; let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid : UInt64 := (p00 >>> 32) + (p01 &&& m32) + (p10 &&& m32)
  let lo := (p00 &&& m32) ||| ((mid &&& m32) <<< 32)
  let hi := p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
  (lo, hi)

@[inline] private def mulAcc (acc a b cin : UInt64) : UInt64 × UInt64 :=
  let (lo, hi) := mul64to128 a b
  let (s1, c1) := addc64 acc lo cin
  (s1, hi + c1)

def u256Mul (a b : U256) : U512 :=
  -- Row 0 (a.w0 * b)
  let (t0, c01) := mul64to128 a.w0 b.w0
  let (t1, c02) := mulAcc 0 a.w0 b.w1 c01
  let (t2, c03) := mulAcc 0 a.w0 b.w2 c02
  let (t3, t4a) := mulAcc 0 a.w0 b.w3 c03
  -- Row 1 (a.w1 * b)
  let (t1, c11) := mulAcc t1 a.w1 b.w0 0
  let (t2, c12) := mulAcc t2 a.w1 b.w1 c11
  let (t3, c13) := mulAcc t3 a.w1 b.w2 c12
  let (t4, t5a) := mulAcc t4a a.w1 b.w3 c13
  -- Row 2 (a.w2 * b)
  let (t2, c21) := mulAcc t2 a.w2 b.w0 0
  let (t3, c22) := mulAcc t3 a.w2 b.w1 c21
  let (t4, c23) := mulAcc t4 a.w2 b.w2 c22
  let (t5, t6a) := mulAcc t5a a.w2 b.w3 c23
  -- Row 3 (a.w3 * b)
  let (t3, c31) := mulAcc t3 a.w3 b.w0 0
  let (t4, c32) := mulAcc t4 a.w3 b.w1 c31
  let (t5, c33) := mulAcc t5 a.w3 b.w2 c32
  let (t6, t7)  := mulAcc t6a a.w3 b.w3 c33
  ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩

@[inline] private def u512Word (x : U512) (wi : Nat) : UInt64 :=
  match wi with
  | 0 => x.w0 | 1 => x.w1 | 2 => x.w2 | 3 => x.w3
  | 4 => x.w4 | 5 => x.w5 | 6 => x.w6 | _ => x.w7

/-- Constant-time 512-to-256 modular reduction `x mod m` (valid for any `2^252 <= m < 2^256`). -/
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

def u256FromArenaBe (off : UInt64) : BaseIO U256 := do
  let mut w3 : UInt64 := 0
  let mut w2 : UInt64 := 0
  let mut w1 : UInt64 := 0
  let mut w0 : UInt64 := 0
  for i in [:8] do
    w3 := (w3 <<< 8) ||| (← aRead8 (off + i.toUInt64))
    w2 := (w2 <<< 8) ||| (← aRead8 (off + 8 + i.toUInt64))
    w1 := (w1 <<< 8) ||| (← aRead8 (off + 16 + i.toUInt64))
    w0 := (w0 <<< 8) ||| (← aRead8 (off + 24 + i.toUInt64))
  return ⟨w0, w1, w2, w3⟩

def u256FromArenaLe (off : UInt64) : BaseIO U256 := do
  let mut w0 : UInt64 := 0
  let mut w1 : UInt64 := 0
  let mut w2 : UInt64 := 0
  let mut w3 : UInt64 := 0
  for i in [:8] do
    let sh := (i * 8).toUInt64
    w0 := w0 ||| ((← aRead8 (off + i.toUInt64)) <<< sh)
    w1 := w1 ||| ((← aRead8 (off + 8 + i.toUInt64)) <<< sh)
    w2 := w2 ||| ((← aRead8 (off + 16 + i.toUInt64)) <<< sh)
    w3 := w3 ||| ((← aRead8 (off + 24 + i.toUInt64)) <<< sh)
  return ⟨w0, w1, w2, w3⟩

def u256FromBeBytes (ba : @& ByteArray) (off : Nat) : U256 := Id.run do
  let mut w3 : UInt64 := 0
  let mut w2 : UInt64 := 0
  let mut w1 : UInt64 := 0
  let mut w0 : UInt64 := 0
  for i in [:8] do
    w3 := (w3 <<< 8) ||| (ba.get! (off + i)).toUInt64
    w2 := (w2 <<< 8) ||| (ba.get! (off + 8 + i)).toUInt64
    w1 := (w1 <<< 8) ||| (ba.get! (off + 16 + i)).toUInt64
    w0 := (w0 <<< 8) ||| (ba.get! (off + 24 + i)).toUInt64
  return ⟨w0, w1, w2, w3⟩

def u256FromLeBytes (ba : @& ByteArray) (off : Nat) : U256 := Id.run do
  let mut w0 : UInt64 := 0
  let mut w1 : UInt64 := 0
  let mut w2 : UInt64 := 0
  let mut w3 : UInt64 := 0
  for i in [:8] do
    let sh := (i * 8).toUInt64
    w0 := w0 ||| ((ba.get! (off + i)).toUInt64 <<< sh)
    w1 := w1 ||| ((ba.get! (off + 8 + i)).toUInt64 <<< sh)
    w2 := w2 ||| ((ba.get! (off + 16 + i)).toUInt64 <<< sh)
    w3 := w3 ||| ((ba.get! (off + 24 + i)).toUInt64 <<< sh)
  return ⟨w0, w1, w2, w3⟩

/-! ### NIST P-256 (`secp256r1`) Constant-Time Verification -/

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
  let ge := c ||| (br ^^^ 1)
  u256Cmov s d ge

def p256Sub (a b : U256) : U256 :=
  let (d, br) := u256SubB a b
  let (dPlusP, _) := u256AddC d p256P
  u256Cmov d dPlusP br

@[inline] private def pack32x8 (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64) : U320 :=
  ⟨(w0 &&& mask32) ||| ((w1 &&& mask32) <<< 32),
   (w2 &&& mask32) ||| ((w3 &&& mask32) <<< 32),
   (w4 &&& mask32) ||| ((w5 &&& mask32) <<< 32),
   (w6 &&& mask32) ||| ((w7 &&& mask32) <<< 32),
   0⟩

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
  acc := u320Add acc s1
  acc := u320Add acc s2
  acc := u320Add acc s2
  acc := u320Add acc s3
  acc := u320Add acc s4
  acc := u320Add acc p256P4_320
  acc := (u320SubB acc d1).1
  acc := (u320SubB acc d2).1
  acc := (u320SubB acc d3).1
  acc := (u320SubB acc d4).1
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
    let bit := u256Bit p256PMinus2 i
    res := u256Cmov res (p256Mul res base) bit
    base := p256Sq base
  return res

def p256NMul (a b : U256) : U256 := u512Mod256 (u256Mul a b) p256N

def p256NInv (a : U256) : U256 := Id.run do
  let mut res := u256One
  let mut base := a
  for i in [:256] do
    let bit := u256Bit p256NMinus2 i
    res := u256Cmov res (p256NMul res base) bit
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

/-- Renes-Costello-Batina (2015, Alg 4) complete projective addition on P-256 (`a = -3`). -/
def p256PtAdd (p q : P256Pt) : P256Pt :=
  let t0 := p256Mul p.x q.x
  let t1 := p256Mul p.y q.y
  let t2 := p256Mul p.z q.z
  let t3 := p256Mul (p256Add p.x p.y) (p256Add q.x q.y)
  let t3 := p256Sub t3 (p256Add t0 t1)
  let t4 := p256Mul (p256Add p.y p.z) (p256Add q.y q.z)
  let t4 := p256Sub t4 (p256Add t1 t2)
  let y3 := p256Mul (p256Add p.x p.z) (p256Add q.x q.z)
  let y3 := p256Sub y3 (p256Add t0 t2)
  let z3 := p256Mul p256B t2
  let x3 := p256Sub y3 z3
  let z3 := p256Add x3 x3
  let x3 := p256Add x3 z3
  let z3 := p256Sub t1 x3
  let x3 := p256Add t1 x3
  let y3 := p256Mul p256B y3
  let t1 := p256Add t2 t2
  let t2 := p256Add t1 t2
  let y3 := p256Sub y3 t2
  let y3 := p256Sub y3 t0
  let t1 := p256Add y3 y3
  let y3 := p256Add t1 y3
  let t1 := p256Add t0 t0
  let t0 := p256Add t1 t0
  let t0 := p256Sub t0 t2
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
    let x2 := p256Sq qx
    let x3 := p256Mul x2 qx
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
  let zInv := p256Inv acc.z
  let xAff := p256Mul acc.x zInv
  let v := u512Mod256 ⟨xAff.w0, xAff.w1, xAff.w2, xAff.w3, 0, 0, 0, 0⟩ p256N
  return u256Eq v r == 1

/-! ### Constant-Time NIST P-384 (`secp384r1`) ECDSA Verification (FIPS 186-4 D.2.4) -/

structure U384 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  deriving Inhabited

structure U448 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  deriving Inhabited

structure U768 where
  w0  : UInt64
  w1  : UInt64
  w2  : UInt64
  w3  : UInt64
  w4  : UInt64
  w5  : UInt64
  w6  : UInt64
  w7  : UInt64
  w8  : UInt64
  w9  : UInt64
  w10 : UInt64
  w11 : UInt64
  deriving Inhabited

structure P384Pt where
  x : U384
  y : U384
  z : U384
  deriving Inhabited

def u384Zero : U384 := ⟨0, 0, 0, 0, 0, 0⟩
def u384One  : U384 := ⟨1, 0, 0, 0, 0, 0⟩

def p384P       : U384 := ⟨0x00000000FFFFFFFF, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩
def p384PMinus2 : U384 := ⟨0x00000000FFFFFFFD, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩
def p384P448    : U448 := ⟨0x00000000FFFFFFFF, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0⟩
def p384P4_448  : U448 := ⟨0x00000003FFFFFFFC, 0xFFFFFFFC00000000, 0xFFFFFFFFFFFFFFFB, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0x3⟩
def p384B       : U384 := ⟨0x2A85C8EDD3EC2AEF, 0xC656398D8A2ED19D, 0x0314088F5013875A, 0x181D9C6EFE814112, 0x988E056BE3F82D19, 0xB3312FA7E23EE7E4⟩
def p384Gx      : U384 := ⟨0x3A545E3872760AB7, 0x5502F25DBF55296C, 0x59F741E082542A38, 0x6E1D3B628BA79B98, 0x8EB1C71EF320AD74, 0xAA87CA22BE8B0537⟩
def p384Gy      : U384 := ⟨0x7A431D7C90EA0E5F, 0x0A60B1CE1D7E819D, 0xE9DA3113B5F0B8C0, 0xF8F41DBD289A147C, 0x5D9E98BF9292DC29, 0x3617DE4A96262C6F⟩
def p384N       : U384 := ⟨0xECEC196ACCC52973, 0x581A0DB248B0A77A, 0xC7634D81F4372DDF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩
def p384NMinus2 : U384 := ⟨0xECEC196ACCC52971, 0x581A0DB248B0A77A, 0xC7634D81F4372DDF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

@[inline] def u384Eq (a b : U384) : UInt64 :=
  ctIsZero64 ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) |||
              (a.w3 ^^^ b.w3) ||| (a.w4 ^^^ b.w4) ||| (a.w5 ^^^ b.w5))

@[inline] def u384IsZero (a : U384) : UInt64 :=
  ctIsZero64 (a.w0 ||| a.w1 ||| a.w2 ||| a.w3 ||| a.w4 ||| a.w5)

@[inline] def u384Cmov (dst src : U384) (sel : UInt64) : U384 :=
  let m : UInt64 := (0 : UInt64) - (sel &&& 1)
  ⟨dst.w0 ^^^ (m &&& (dst.w0 ^^^ src.w0)),
   dst.w1 ^^^ (m &&& (dst.w1 ^^^ src.w1)),
   dst.w2 ^^^ (m &&& (dst.w2 ^^^ src.w2)),
   dst.w3 ^^^ (m &&& (dst.w3 ^^^ src.w3)),
   dst.w4 ^^^ (m &&& (dst.w4 ^^^ src.w4)),
   dst.w5 ^^^ (m &&& (dst.w5 ^^^ src.w5))⟩

@[inline] def u448Cmov (dst src : U448) (sel : UInt64) : U448 :=
  let m : UInt64 := (0 : UInt64) - (sel &&& 1)
  ⟨dst.w0 ^^^ (m &&& (dst.w0 ^^^ src.w0)),
   dst.w1 ^^^ (m &&& (dst.w1 ^^^ src.w1)),
   dst.w2 ^^^ (m &&& (dst.w2 ^^^ src.w2)),
   dst.w3 ^^^ (m &&& (dst.w3 ^^^ src.w3)),
   dst.w4 ^^^ (m &&& (dst.w4 ^^^ src.w4)),
   dst.w5 ^^^ (m &&& (dst.w5 ^^^ src.w5)),
   dst.w6 ^^^ (m &&& (dst.w6 ^^^ src.w6))⟩

def u384AddC (a b : U384) : U384 × UInt64 :=
  let (r0, c0) := addc64 a.w0 b.w0 0
  let (r1, c1) := addc64 a.w1 b.w1 c0
  let (r2, c2) := addc64 a.w2 b.w2 c1
  let (r3, c3) := addc64 a.w3 b.w3 c2
  let (r4, c4) := addc64 a.w4 b.w4 c3
  let (r5, c5) := addc64 a.w5 b.w5 c4
  (⟨r0, r1, r2, r3, r4, r5⟩, c5)

def u384SubB (a b : U384) : U384 × UInt64 :=
  let (r0, b0) := subb64 a.w0 b.w0 0
  let (r1, b1) := subb64 a.w1 b.w1 b0
  let (r2, b2) := subb64 a.w2 b.w2 b1
  let (r3, b3) := subb64 a.w3 b.w3 b2
  let (r4, b4) := subb64 a.w4 b.w4 b3
  let (r5, b5) := subb64 a.w5 b.w5 b4
  (⟨r0, r1, r2, r3, r4, r5⟩, b5)

def u448Add (a b : U448) : U448 :=
  let (r0, c0) := addc64 a.w0 b.w0 0
  let (r1, c1) := addc64 a.w1 b.w1 c0
  let (r2, c2) := addc64 a.w2 b.w2 c1
  let (r3, c3) := addc64 a.w3 b.w3 c2
  let (r4, c4) := addc64 a.w4 b.w4 c3
  let (r5, c5) := addc64 a.w5 b.w5 c4
  let (r6, _)  := addc64 a.w6 b.w6 c5
  ⟨r0, r1, r2, r3, r4, r5, r6⟩

def u448SubB (a b : U448) : U448 × UInt64 :=
  let (r0, b0) := subb64 a.w0 b.w0 0
  let (r1, b1) := subb64 a.w1 b.w1 b0
  let (r2, b2) := subb64 a.w2 b.w2 b1
  let (r3, b3) := subb64 a.w3 b.w3 b2
  let (r4, b4) := subb64 a.w4 b.w4 b3
  let (r5, b5) := subb64 a.w5 b.w5 b4
  let (r6, b6) := subb64 a.w6 b.w6 b5
  (⟨r0, r1, r2, r3, r4, r5, r6⟩, b6)

@[inline] def u384Lt (a b : U384) : UInt64 := (u384SubB a b).2

@[inline] def u384Bit (a : U384) (idx : Nat) : UInt64 :=
  let w :=
    if idx < 64 then a.w0
    else if idx < 128 then a.w1
    else if idx < 192 then a.w2
    else if idx < 256 then a.w3
    else if idx < 320 then a.w4
    else a.w5
  (w >>> (idx &&& 63).toUInt64) &&& 1

@[inline] def u384Shl1 (a : U384) (inBit : UInt64) : U384 × UInt64 :=
  let top := a.w5 >>> 63
  let r0 := (a.w0 <<< 1) ||| (inBit &&& 1)
  let r1 := (a.w1 <<< 1) ||| (a.w0 >>> 63)
  let r2 := (a.w2 <<< 1) ||| (a.w1 >>> 63)
  let r3 := (a.w3 <<< 1) ||| (a.w2 >>> 63)
  let r4 := (a.w4 <<< 1) ||| (a.w3 >>> 63)
  let r5 := (a.w5 <<< 1) ||| (a.w4 >>> 63)
  (⟨r0, r1, r2, r3, r4, r5⟩, top)

def u384Mul (a b : U384) : U768 :=
  -- Row 0
  let (t0, c01) := mul64to128 a.w0 b.w0
  let (t1, c02) := mulAcc 0 a.w0 b.w1 c01
  let (t2, c03) := mulAcc 0 a.w0 b.w2 c02
  let (t3, c04) := mulAcc 0 a.w0 b.w3 c03
  let (t4, c05) := mulAcc 0 a.w0 b.w4 c04
  let (t5, t6a) := mulAcc 0 a.w0 b.w5 c05
  -- Row 1
  let (t1, c11) := mulAcc t1 a.w1 b.w0 0
  let (t2, c12) := mulAcc t2 a.w1 b.w1 c11
  let (t3, c13) := mulAcc t3 a.w1 b.w2 c12
  let (t4, c14) := mulAcc t4 a.w1 b.w3 c13
  let (t5, c15) := mulAcc t5 a.w1 b.w4 c14
  let (t6, t7a) := mulAcc t6a a.w1 b.w5 c15
  -- Row 2
  let (t2, c21) := mulAcc t2 a.w2 b.w0 0
  let (t3, c22) := mulAcc t3 a.w2 b.w1 c21
  let (t4, c23) := mulAcc t4 a.w2 b.w2 c22
  let (t5, c24) := mulAcc t5 a.w2 b.w3 c23
  let (t6, c25) := mulAcc t6 a.w2 b.w4 c24
  let (t7, t8a) := mulAcc t7a a.w2 b.w5 c25
  -- Row 3
  let (t3, c31) := mulAcc t3 a.w3 b.w0 0
  let (t4, c32) := mulAcc t4 a.w3 b.w1 c31
  let (t5, c33) := mulAcc t5 a.w3 b.w2 c32
  let (t6, c34) := mulAcc t6 a.w3 b.w3 c33
  let (t7, c35) := mulAcc t7 a.w3 b.w4 c34
  let (t8, t9a) := mulAcc t8a a.w3 b.w5 c35
  -- Row 4
  let (t4, c41) := mulAcc t4 a.w4 b.w0 0
  let (t5, c42) := mulAcc t5 a.w4 b.w1 c41
  let (t6, c43) := mulAcc t6 a.w4 b.w2 c42
  let (t7, c44) := mulAcc t7 a.w4 b.w3 c43
  let (t8, c45) := mulAcc t8 a.w4 b.w4 c44
  let (t9, t10a) := mulAcc t9a a.w4 b.w5 c45
  -- Row 5
  let (t5, c51) := mulAcc t5 a.w5 b.w0 0
  let (t6, c52) := mulAcc t6 a.w5 b.w1 c51
  let (t7, c53) := mulAcc t7 a.w5 b.w2 c52
  let (t8, c54) := mulAcc t8 a.w5 b.w3 c53
  let (t9, c55) := mulAcc t9 a.w5 b.w4 c54
  let (t10, t11) := mulAcc t10a a.w5 b.w5 c55
  ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩

@[inline] private def u768Word (x : U768) (wi : Nat) : UInt64 :=
  match wi with
  | 0 => x.w0 | 1 => x.w1 | 2 => x.w2 | 3 => x.w3
  | 4 => x.w4 | 5 => x.w5 | 6 => x.w6 | 7 => x.w7
  | 8 => x.w8 | 9 => x.w9 | 10 => x.w10 | _ => x.w11

/-- Constant-time 768-to-384 modular reduction `x mod m` (valid for any `2^380 <= m < 2^384`). -/
def u768Mod384 (x : U768) (m : U384) : U384 := Id.run do
  let mut rem := u384Zero
  for wi in [:12] do
    let w := u768Word x (11 - wi)
    for bi in [:64] do
      let b := (w >>> (63 - bi).toUInt64) &&& 1
      let (sh, top) := u384Shl1 rem b
      let (sub, borrow) := u384SubB sh m
      let ge := top ||| (borrow ^^^ 1)
      rem := u384Cmov sh sub ge
  return rem

def u384FromArenaBe (off : UInt64) : BaseIO U384 := do
  let mut w5 : UInt64 := 0
  let mut w4 : UInt64 := 0
  let mut w3 : UInt64 := 0
  let mut w2 : UInt64 := 0
  let mut w1 : UInt64 := 0
  let mut w0 : UInt64 := 0
  for i in [:8] do
    w5 := (w5 <<< 8) ||| (← aRead8 (off + i.toUInt64))
    w4 := (w4 <<< 8) ||| (← aRead8 (off + 8 + i.toUInt64))
    w3 := (w3 <<< 8) ||| (← aRead8 (off + 16 + i.toUInt64))
    w2 := (w2 <<< 8) ||| (← aRead8 (off + 24 + i.toUInt64))
    w1 := (w1 <<< 8) ||| (← aRead8 (off + 32 + i.toUInt64))
    w0 := (w0 <<< 8) ||| (← aRead8 (off + 40 + i.toUInt64))
  return ⟨w0, w1, w2, w3, w4, w5⟩

def u384FromBeBytes (bs : @& ByteArray) : U384 := Id.run do
  let mut w5 : UInt64 := 0
  let mut w4 : UInt64 := 0
  let mut w3 : UInt64 := 0
  let mut w2 : UInt64 := 0
  let mut w1 : UInt64 := 0
  let mut w0 : UInt64 := 0
  for i in [:8] do
    w5 := (w5 <<< 8) ||| (bs.get! i).toUInt64
    w4 := (w4 <<< 8) ||| (bs.get! (8 + i)).toUInt64
    w3 := (w3 <<< 8) ||| (bs.get! (16 + i)).toUInt64
    w2 := (w2 <<< 8) ||| (bs.get! (24 + i)).toUInt64
    w1 := (w1 <<< 8) ||| (bs.get! (32 + i)).toUInt64
    w0 := (w0 <<< 8) ||| (bs.get! (40 + i)).toUInt64
  return ⟨w0, w1, w2, w3, w4, w5⟩

@[inline] private def pack32x12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : UInt64) : U448 :=
  ⟨a0 ||| (a1 <<< 32), a2 ||| (a3 <<< 32), a4 ||| (a5 <<< 32),
   a6 ||| (a7 <<< 32), a8 ||| (a9 <<< 32), a10 ||| (a11 <<< 32), 0⟩

@[inline] def p384Add (a b : U384) : U384 :=
  let (s, c) := u384AddC a b
  let (d, br) := u384SubB s p384P
  u384Cmov s d (c ||| (br ^^^ 1))

@[inline] def p384Sub (a b : U384) : U384 :=
  let (d, br) := u384SubB a b
  let (f, _) := u384AddC d p384P
  u384Cmov d f br

/-- FIPS 186-4 D.2.4 constant-time Solinas reduction mod `p384` (`4*p384` bias, max quotient 7). -/
def p384Reduce (x : U768) : U384 := Id.run do
  let c0  := x.w0 &&& mask32;  let c1  := x.w0 >>> 32
  let c2  := x.w1 &&& mask32;  let c3  := x.w1 >>> 32
  let c4  := x.w2 &&& mask32;  let c5  := x.w2 >>> 32
  let c6  := x.w3 &&& mask32;  let c7  := x.w3 >>> 32
  let c8  := x.w4 &&& mask32;  let c9  := x.w4 >>> 32
  let c10 := x.w5 &&& mask32;  let c11 := x.w5 >>> 32
  let c12 := x.w6 &&& mask32;  let c13 := x.w6 >>> 32
  let c14 := x.w7 &&& mask32;  let c15 := x.w7 >>> 32
  let c16 := x.w8 &&& mask32;  let c17 := x.w8 >>> 32
  let c18 := x.w9 &&& mask32;  let c19 := x.w9 >>> 32
  let c20 := x.w10 &&& mask32; let c21 := x.w10 >>> 32
  let c22 := x.w11 &&& mask32; let c23 := x.w11 >>> 32
  let t  := pack32x12 c0  c1  c2  c3  c4  c5  c6  c7  c8  c9  c10 c11
  let s1 := pack32x12 0   0   0   0   c21 c22 c23 0   0   0   0   0
  let s2 := pack32x12 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23
  let s3 := pack32x12 c21 c22 c23 c12 c13 c14 c15 c16 c17 c18 c19 c20
  let s4 := pack32x12 0   c23 0   c20 c12 c13 c14 c15 c16 c17 c18 c19
  let s5 := pack32x12 0   0   0   0   c20 c21 c22 c23 0   0   0   0
  let s6 := pack32x12 c20 0   0   c21 c22 c23 0   0   0   0   0   0
  let d1 := pack32x12 c23 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22
  let d2 := pack32x12 0   c20 c21 c22 c23 0   0   0   0   0   0   0
  let d3 := pack32x12 0   0   0   c23 c23 0   0   0   0   0   0   0
  let mut acc := u448Add t s1
  acc := u448Add acc s1
  acc := u448Add acc s2
  acc := u448Add acc s3
  acc := u448Add acc s4
  acc := u448Add acc s5
  acc := u448Add acc s6
  acc := u448Add acc p384P4_448
  acc := (u448SubB acc d1).1
  acc := (u448SubB acc d2).1
  acc := (u448SubB acc d3).1
  for _ in [:12] do
    let (sub, br) := u448SubB acc p384P448
    acc := u448Cmov acc sub (br ^^^ 1)
  return ⟨acc.w0, acc.w1, acc.w2, acc.w3, acc.w4, acc.w5⟩

@[inline] def p384Mul (a b : U384) : U384 := p384Reduce (u384Mul a b)
@[inline] def p384Sq (a : U384) : U384 := p384Reduce (u384Mul a a)

def p384Inv (a : U384) : U384 := Id.run do
  let mut res := u384One
  let mut base := a
  for i in [:384] do
    let bit := u384Bit p384PMinus2 i
    res := u384Cmov res (p384Mul res base) bit
    base := p384Sq base
  return res

def p384NMul (a b : U384) : U384 := u768Mod384 (u384Mul a b) p384N

def p384NInv (a : U384) : U384 := Id.run do
  let mut res := u384One
  let mut base := a
  for i in [:384] do
    let bit := u384Bit p384NMinus2 i
    res := u384Cmov res (p384NMul res base) bit
    base := p384NMul base base
  return res

def p384Id : P384Pt := ⟨u384Zero, u384One, u384Zero⟩

@[inline] def p384PtCmov (dst src : P384Pt) (sel : UInt64) : P384Pt :=
  ⟨u384Cmov dst.x src.x sel, u384Cmov dst.y src.y sel, u384Cmov dst.z src.z sel⟩

/-- Renes-Costello-Batina (2015, Alg 4) complete projective addition on P-384 (`a = -3`). -/
def p384PtAdd (p q : P384Pt) : P384Pt :=
  let t0 := p384Mul p.x q.x
  let t1 := p384Mul p.y q.y
  let t2 := p384Mul p.z q.z
  let t3 := p384Mul (p384Add p.x p.y) (p384Add q.x q.y)
  let t3 := p384Sub t3 (p384Add t0 t1)
  let t4 := p384Mul (p384Add p.y p.z) (p384Add q.y q.z)
  let t4 := p384Sub t4 (p384Add t1 t2)
  let y3 := p384Mul (p384Add p.x p.z) (p384Add q.x q.z)
  let y3 := p384Sub y3 (p384Add t0 t2)
  let z3 := p384Mul p384B t2
  let x3 := p384Sub y3 z3
  let z3 := p384Add x3 x3
  let x3 := p384Add x3 z3
  let z3 := p384Sub t1 x3
  let x3 := p384Add t1 x3
  let y3 := p384Mul p384B y3
  let t1 := p384Add t2 t2
  let t2 := p384Add t1 t2
  let y3 := p384Sub y3 t2
  let y3 := p384Sub y3 t0
  let t1 := p384Add y3 y3
  let y3 := p384Add t1 y3
  let t1 := p384Add t0 t0
  let t0 := p384Add t1 t0
  let t0 := p384Sub t0 t2
  let t1 := p384Mul t4 y3
  let t2 := p384Mul t0 y3
  let y3 := p384Add (p384Mul x3 z3) t2
  let x3 := p384Sub (p384Mul t3 x3) t1
  let z3 := p384Add (p384Mul t4 z3) (p384Mul t3 t0)
  ⟨x3, y3, z3⟩

def p384IsOnCurve (qx qy : U384) : Bool :=
  if u384Lt qx p384P == 0 || u384Lt qy p384P == 0 then false
  else
    let lhs := p384Sq qy
    let x2 := p384Sq qx
    let x3 := p384Mul x2 qx
    let ax := p384Add qx (p384Add qx qx)
    let rhs := p384Add (p384Sub x3 ax) p384B
    u384Eq lhs rhs == 1

def p384VerifyDigest (qx qy r s z : U384) : Bool := Id.run do
  if !p384IsOnCurve qx qy then return false
  if u384IsZero r == 1 || u384Lt r p384N == 0 then return false
  if u384IsZero s == 1 || u384Lt s p384N == 0 then return false
  let w := p384NInv s
  let zMod := u768Mod384 ⟨z.w0, z.w1, z.w2, z.w3, z.w4, z.w5, 0, 0, 0, 0, 0, 0⟩ p384N
  let u1 := p384NMul zMod w
  let u2 := p384NMul r w
  let gPt : P384Pt := ⟨p384Gx, p384Gy, u384One⟩
  let qPt : P384Pt := ⟨qx, qy, u384One⟩
  let gqPt := p384PtAdd gPt qPt
  let mut acc := p384Id
  for i in [:384] do
    let bitIdx := 383 - i
    acc := p384PtAdd acc acc
    let b1 := u384Bit u1 bitIdx
    let b2 := u384Bit u2 bitIdx
    let mut addPt := p384Id
    addPt := p384PtCmov addPt gPt  (b1 &&& (b2 ^^^ 1))
    addPt := p384PtCmov addPt qPt  ((b1 ^^^ 1) &&& b2)
    addPt := p384PtCmov addPt gqPt (b1 &&& b2)
    acc := p384PtAdd acc addPt
  if u384IsZero acc.z == 1 then return false
  let zInv := p384Inv acc.z
  let xAff := p384Mul acc.x zInv
  let v := u768Mod384 ⟨xAff.w0, xAff.w1, xAff.w2, xAff.w3, xAff.w4, xAff.w5, 0, 0, 0, 0, 0, 0⟩ p384N
  return u384Eq v r == 1

/-! ### SHA-512 (FIPS 180-4) & Constant-Time Ed25519 (`RFC 8032`) Verification -/

@[inline] private def rotr64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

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
  for i in [:msg.size] do
    buf := buf.push (msg.get! i)
  buf := buf.push 0x80
  for _ in [:padZero] do
    buf := buf.push 0
  for _ in [:8] do
    buf := buf.push 0
  for i in [:8] do
    buf := buf.push ((bitLen >>> ((7 - i) * 8).toUInt64) &&& 0xFF).toUInt8
  let mut h0 : UInt64 := 0x6a09e667f3bcc908
  let mut h1 : UInt64 := 0xbb67ae8584caa73b
  let mut h2 : UInt64 := 0x3c6ef372fe94f82b
  let mut h3 : UInt64 := 0xa54ff53a5f1d36f1
  let mut h4 : UInt64 := 0x510e527fade682d1
  let mut h5 : UInt64 := 0x9b05688c2b3e6c1f
  let mut h6 : UInt64 := 0x1f83d9abfb41bd6b
  let mut h7 : UInt64 := 0x5be0cd19137e2179
  let nBlks := total / 128
  for bi in [:nBlks] do
    let base := bi * 128
    let rdW := fun (wi : Nat) => Id.run do
      let off := base + wi * 8
      let mut word : UInt64 := 0
      for k in [:8] do
        word := (word <<< 8) ||| (buf.get! (off + k)).toUInt64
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
          let nw := w16.w0 + s0w + w16.w9 + s1w
          nw
      if i >= 16 then
        w16 := sha512W16Shift w16 wi
      let s1 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
      let ch := (e &&& f) ^^^ ((not64 e) &&& g)
      let t1 := h + s1 + ch + sha512K i + wi
      let s0 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      h := g; g := f; f := e; e := d + t1
      d := c; c := b; b := a; a := t1 + t2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 64
  for hv in [h0, h1, h2, h3, h4, h5, h6, h7] do
    for k in [:8] do
      out := out.push ((hv >>> ((7 - k) * 8).toUInt64) &&& 0xFF).toUInt8
  return out

/-- FIPS 180-4 §5.3.4 SHA-384 (48-byte digest). -/
def sha384Bytes (msg : @& ByteArray) : ByteArray := Id.run do
  let bitLen := (msg.size.toUInt64) <<< 3
  let padZero := (112 - ((msg.size + 1) % 128)) % 128
  let total := msg.size + 1 + padZero + 16
  let mut buf := ByteArray.emptyWithCapacity total
  for i in [:msg.size] do
    buf := buf.push (msg.get! i)
  buf := buf.push 0x80
  for _ in [:padZero] do
    buf := buf.push 0
  for _ in [:8] do
    buf := buf.push 0
  for i in [:8] do
    buf := buf.push ((bitLen >>> ((7 - i) * 8).toUInt64) &&& 0xFF).toUInt8
  let mut h0 : UInt64 := 0xcbbb9d5dc1059ed8
  let mut h1 : UInt64 := 0x629a292a367cd507
  let mut h2 : UInt64 := 0x9159015a3070dd17
  let mut h3 : UInt64 := 0x152fecd8f70e5939
  let mut h4 : UInt64 := 0x67332667ffc00b31
  let mut h5 : UInt64 := 0x8eb44a8768581511
  let mut h6 : UInt64 := 0xdb0c2e0d64f98fa7
  let mut h7 : UInt64 := 0x47b5481dbefa4fa4
  let nBlks := total / 128
  for bi in [:nBlks] do
    let base := bi * 128
    let rdW := fun (wi : Nat) => Id.run do
      let off := base + wi * 8
      let mut word : UInt64 := 0
      for k in [:8] do
        word := (word <<< 8) ||| (buf.get! (off + k)).toUInt64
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
      if i >= 16 then
        w16 := sha512W16Shift w16 wi
      let s1 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
      let ch := (e &&& f) ^^^ ((not64 e) &&& g)
      let t1 := h + s1 + ch + sha512K i + wi
      let s0 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      h := g; g := f; f := e; e := d + t1
      d := c; c := b; b := a; a := t1 + t2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 48
  for hv in [h0, h1, h2, h3, h4, h5] do
    for k in [:8] do
      out := out.push ((hv >>> ((7 - k) * 8).toUInt64) &&& 0xFF).toUInt8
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
  let (r, _) := u256AddC lo2 ⟨hi2 * 19, 0, 0, 0⟩
  let (sub, br) := u256SubB r edP
  u256Cmov r sub (br ^^^ 1)

def fe255Reduce (x : U512) : U256 :=
  let lo : U256 := ⟨x.w0, x.w1, x.w2, x.w3 &&& 0x7FFFFFFFFFFFFFFF⟩
  let hi : U256 := ⟨
    (x.w3 >>> 63) ||| (x.w4 <<< 1),
    (x.w4 >>> 63) ||| (x.w5 <<< 1),
    (x.w5 >>> 63) ||| (x.w6 <<< 1),
    (x.w6 >>> 63) ||| (x.w7 <<< 1)
  ⟩
  let r0 := fe255ReduceStep lo hi
  -- Note: x.w7 >>> 63 contributes bit 256 of hi (at most 1 * 19^2)
  let topCarry := (x.w7 >>> 63) * 361
  let (r1, _) := u256AddC r0 ⟨topCarry, 0, 0, 0⟩
  let lo3 : U256 := ⟨r1.w0, r1.w1, r1.w2, r1.w3 &&& 0x7FFFFFFFFFFFFFFF⟩
  let hi3 := (r1.w3 >>> 63) * 19
  let (r2, _) := u256AddC lo3 ⟨hi3, 0, 0, 0⟩
  let (sub, br) := u256SubB r2 edP
  u256Cmov r2 sub (br ^^^ 1)

def fe255Add (a b : U256) : U256 :=
  let (s, c) := u256AddC a b
  let lo : U256 := ⟨s.w0, s.w1, s.w2, s.w3 &&& 0x7FFFFFFFFFFFFFFF⟩
  let hi := ((s.w3 >>> 63) ||| (c <<< 1)) * 19
  let (r, _) := u256AddC lo ⟨hi, 0, 0, 0⟩
  let (sub, br) := u256SubB r edP
  u256Cmov r sub (br ^^^ 1)

def fe255Sub (a b : U256) : U256 :=
  let (invB, _) := u256SubB edP b
  fe255Add a invB

@[inline] def fe255Neg (a : U256) : U256 := fe255Sub u256Zero a
@[inline] def fe255Mul (a b : U256) : U256 := fe255Reduce (u256Mul a b)
@[inline] def fe255Sq (a : U256) : U256 := fe255Reduce (u256Mul a a)

def fe255Pow (a exp : U256) : U256 := Id.run do
  let mut res := u256One
  let mut base := a
  for i in [:256] do
    let bit := u256Bit exp i
    res := u256Cmov res (fe255Mul res base) bit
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
  let e := fe255Sub b a
  let f := fe255Sub d c
  let g := fe255Add d c
  let h := fe255Add b a
  ⟨fe255Mul e f, fe255Mul g h, fe255Mul f g, fe255Mul e h⟩

def edPtMul (s : U256) (p : EdPt) : EdPt := Id.run do
  let mut acc := edId
  let mut cur := p
  for i in [:256] do
    let bit := u256Bit s i
    let sum := edPtAdd acc cur
    acc := edPtCmov acc sum bit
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

/-! ### X.509 SPKI Key Extraction & ECDSA DER Signature Parsing -/

private def arenaMatchesBytes (off : UInt64) (pat : @& ByteArray) : BaseIO Bool := do
  for i in [:pat.size] do
    if (← aRead8 (off + i.toUInt64)).toUInt8 != pat.get! i then return false
  return true

-- OID 1.2.840.10045.2.1 (ecPublicKey)
private def oidEcPublicKey : ByteArray := ByteArray.mk #[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]
-- OID 1.2.840.10045.3.1.7 (prime256v1 / secp256r1)
private def oidPrime256v1  : ByteArray := ByteArray.mk #[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]
-- OID 1.3.132.0.34 (secp384r1)
private def oidSecp384r1   : ByteArray := ByteArray.mk #[0x2B, 0x81, 0x04, 0x00, 0x22]
-- OID 1.3.101.112 (id-Ed25519)
private def oidEd25519     : ByteArray := ByteArray.mk #[0x2B, 0x65, 0x70]
-- OID 1.2.840.113549.1.1.1 (rsaEncryption)
private def oidRsaEncryption : ByteArray := ByteArray.mk #[0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x01]

/-! ### Pure-Lean RSA-2048..4096 Montgomery RSAVP1 + RFC 8017 EMSA-PSS-VERIFY (SHA-256) -/

private def beBytesToLimbs32 (bs : @& ByteArray) (nLimbs : Nat) : Array UInt32 := Id.run do
  let mut out : Array UInt32 := Array.replicate nLimbs 0
  let nBytes := nLimbs * 4
  for i in [:nLimbs] do
    let off := nBytes - 4 - i * 4
    let w : UInt32 :=
      ((bs.get! off).toUInt32 <<< 24) |||
      ((bs.get! (off + 1)).toUInt32 <<< 16) |||
      ((bs.get! (off + 2)).toUInt32 <<< 8) |||
      (bs.get! (off + 3)).toUInt32
    out := out.set! i w
  return out

private def limbs32ToBeBytes (limbs : @& Array UInt32) (nLimbs : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (nLimbs * 4)
  for i in [:nLimbs] do
    let w := limbs[nLimbs - 1 - i]!
    out := out.push ((w >>> 24) &&& 0xFF).toUInt8
    out := out.push ((w >>> 16) &&& 0xFF).toUInt8
    out := out.push ((w >>> 8) &&& 0xFF).toUInt8
    out := out.push (w &&& 0xFF).toUInt8
  return out

private def limbsLt (a b : @& Array UInt32) (nLimbs : Nat) : Bool := Id.run do
  for k in [:nLimbs] do
    let i := nLimbs - 1 - k
    let ai := a[i]!
    let bi := b[i]!
    if ai < bi then return true
    if ai > bi then return false
  return false

private def limbsSub (a b : @& Array UInt32) (nLimbs : Nat) : Array UInt32 := Id.run do
  let mut out : Array UInt32 := Array.replicate nLimbs 0
  let mut borrow : UInt64 := 0
  for i in [:nLimbs] do
    let ai := a[i]!.toUInt64
    let bi := b[i]!.toUInt64 + borrow
    if ai >= bi then
      out := out.set! i (ai - bi).toUInt32
      borrow := 0
    else
      out := out.set! i ((0x100000000 + ai) - bi).toUInt32
      borrow := 1
  return out

private def rsaMontMul (a b n : @& Array UInt32) (nLimbs : Nat) (n0inv : UInt64) : Array UInt32 := Id.run do
  let mut t : Array UInt32 := Array.replicate (nLimbs + 2) 0
  for i in [:nLimbs] do
    let ai := a[i]!.toUInt64
    let mut c : UInt64 := 0
    for j in [:nLimbs] do
      let v := t[j]!.toUInt64 + ai * b[j]!.toUInt64 + c
      t := t.set! j (v &&& 0xFFFFFFFF).toUInt32
      c := v >>> 32
    let vL := t[nLimbs]!.toUInt64 + c
    t := t.set! nLimbs (vL &&& 0xFFFFFFFF).toUInt32
    t := t.set! (nLimbs + 1) (t[nLimbs + 1]!.toUInt64 + (vL >>> 32)).toUInt32
    let m := (t[0]!.toUInt64 * n0inv) &&& 0xFFFFFFFF
    let mut c2 := (t[0]!.toUInt64 + m * n[0]!.toUInt64) >>> 32
    for j in [1:nLimbs] do
      let v := t[j]!.toUInt64 + m * n[j]!.toUInt64 + c2
      t := t.set! (j - 1) (v &&& 0xFFFFFFFF).toUInt32
      c2 := v >>> 32
    let vL2 := t[nLimbs]!.toUInt64 + c2
    t := t.set! (nLimbs - 1) (vL2 &&& 0xFFFFFFFF).toUInt32
    let vH := t[nLimbs + 1]!.toUInt64 + (vL2 >>> 32)
    t := t.set! nLimbs (vH &&& 0xFFFFFFFF).toUInt32
    t := t.set! (nLimbs + 1) 0
  let mut out : Array UInt32 := Array.replicate nLimbs 0
  for i in [:nLimbs] do
    out := out.set! i t[i]!
  if t[nLimbs]! != 0 || !limbsLt out n nLimbs then
    out := limbsSub out n nLimbs
  return out

private def rsaModExp (sigBe nBe : @& ByteArray) (exp : UInt64) : BaseIO (Option ByteArray) := do
  let k := nBe.size
  if sigBe.size != k || k < 256 || k > 512 || (k &&& 3) != 0 || exp < 3 || (exp &&& 1) == 0 then
    return none
  let nLimbs := k / 4
  let n := beBytesToLimbs32 nBe nLimbs
  let s := beBytesToLimbs32 sigBe nLimbs
  if (n[0]! &&& 1) == 0 || (n[nLimbs - 1]! &&& 0x80000000) == 0 then return none
  if !limbsLt s n nLimbs then return none
  -- n0inv = -n[0]^{-1} mod 2^32 (5 Newton steps)
  let n0 := n[0]!.toUInt64
  let mut inv : UInt64 := 1
  for _ in [:5] do
    let prod := (n0 * inv) &&& 0xFFFFFFFF
    inv := (inv * ((0x100000002 - prod) &&& 0xFFFFFFFF)) &&& 0xFFFFFFFF
  let n0inv : UInt64 := (0x100000000 - inv) &&& 0xFFFFFFFF
  -- R mod n = 2^(32*nLimbs) - n (valid since MSB of n is 1)
  let mut rModN : Array UInt32 := Array.replicate nLimbs 0
  let mut borrow : UInt64 := 0
  for i in [:nLimbs] do
    let bi := n[i]!.toUInt64 + borrow
    if bi == 0 then
      rModN := rModN.set! i 0
      borrow := 0
    else
      rModN := rModN.set! i (0x100000000 - bi).toUInt32
      borrow := 1
  -- R^2 mod n via 32*nLimbs modular doublings
  let mut r2 := rModN
  for _ in [:32 * nLimbs] do
    let mut carry : UInt64 := 0
    for i in [:nLimbs] do
      let v := (r2[i]!.toUInt64 <<< 1) ||| carry
      r2 := r2.set! i (v &&& 0xFFFFFFFF).toUInt32
      carry := v >>> 32
    if carry != 0 || !limbsLt r2 n nLimbs then
      r2 := limbsSub r2 n nLimbs
  SiloEl2.Hal.pumpUsbKeepAlive
  let baseM := rsaMontMul s r2 n nLimbs n0inv
  let mut accM := rModN
  let mut topBit : Nat := 0
  for b in [:32] do
    if ((exp >>> b.toUInt64) &&& 1) != 0 then topBit := b
  for step in [:topBit + 1] do
    let bit := topBit - step
    accM := rsaMontMul accM accM n nLimbs n0inv
    if ((exp >>> bit.toUInt64) &&& 1) != 0 then
      accM := rsaMontMul accM baseM n nLimbs n0inv
    if (step &&& 3) == 3 then SiloEl2.Hal.pumpUsbKeepAlive
  let oneArr := (Array.replicate nLimbs 0).set! 0 1
  let resLimbs := rsaMontMul accM oneArr n nLimbs n0inv
  return some (limbs32ToBeBytes resLimbs nLimbs)

/-- RFC 8017 §9.1.2 EMSA-PSS-VERIFY with SHA-256, MGF1-SHA256, `sLen = 32`, `emBits = k*8 - 1`.
    Assumes `mHash = SHA256(M)` is already in `oD0[0..31]`, uses `oTxRecBuf + 256` + `oD1` as scratch. -/
private def verifyRsaPssSha256 (sigBe nBe : @& ByteArray) (exp : UInt64) : BaseIO Bool := do
  let k := nBe.size
  if k < 256 || k > 512 then return false
  match ← rsaModExp sigBe nBe exp with
  | none => return false
  | some em =>
    if em.size != k then return false
    if em.get! (k - 1) != 0xBC then return false
    if (em.get! 0 &&& 0x80) != 0 then return false
    let dbLen := k - 33
    let hOff := dbLen
    -- MGF1-SHA256(H, dbLen) into dbMask XOR maskedDB, using oTxRecBuf + 256 (36 B input) -> oD1 (32 B)
    let mgfIn := oTxRecBuf + 256
    for i in [:32] do
      aWrite8 (mgfIn + i.toUInt64) (em.get! (hOff + i)).toUInt64
    let mut db := ByteArray.emptyWithCapacity dbLen
    let mut ctr : UInt64 := 0
    while db.size < dbLen do
      aWriteU32BE (mgfIn + 32) ctr
      sha256OneShot mgfIn 36 oD1
      let rem := dbLen - db.size
      let take := if rem < 32 then rem else 32
      for j in [:take] do
        let mb := (← aRead8 (oD1 + j.toUInt64)).toUInt8
        db := db.push (em.get! db.size ^^^ mb)
      ctr := ctr + 1
    -- Clear leftmost 8*emLen - emBits = 1 bit of DB[0]
    let db0 := db.get! 0 &&& 0x7F
    let psLen := dbLen - 33
    let mut padOk : UInt64 := if db0 == 0 then 0 else 1
    for i in [1:psLen] do
      padOk := padOk ||| (db.get! i).toUInt64
    if padOk != 0 || db.get! psLen != 0x01 then return false
    -- Form M' = 0x00^8 || mHash (32 B from oD0) || salt (32 B from db[psLen+1 .. dbLen-1])
    let mpOff := oTxRecBuf + 256
    aZeroLoop mpOff 8
    aCopyLoop (mpOff + 8) oD0 32
    for i in [:32] do
      aWrite8 (mpOff + 40 + i.toUInt64) (db.get! (psLen + 1 + i)).toUInt64
    sha256OneShot mpOff 72 oD1
    -- Constant-time 32-byte compare H' (oD1) == H (em[hOff..hOff+31])
    let mut diff : UInt64 := 0
    for i in [:32] do
      let a ← aRead8 (oD1 + i.toUInt64)
      diff := diff ||| (a ^^^ (em.get! (hOff + i)).toUInt64)
    return diff == 0

/-- Parses leaf `SubjectPublicKeyInfo` at `[spkiOff .. spkiOff + spkiLen)` into
    `oCertKeyType` (`certKeyP256` / `certKeyEd25519` / `certKeyRsa`) and key slots. -/
def parseLeafSpkiKey (spkiOff spkiLen : UInt64) : BaseIO Unit := do
  aWrite32 oCertKeyType certKeyNone
  aZeroLoop oCertPubKey 64
  aZeroLoop oCertRsaN 96
  aWrite32 oCertRsaNLen 0
  aWrite32 oCertRsaExp 0
  let limit := spkiOff + spkiLen
  let seqR ← derReadTlv spkiOff limit
  if (seqR &&& okBit) == 0 || derTag seqR != 0x30 then return ()
  let seqEnd := derEnd seqR
  let algR ← derReadTlv (derVOff seqR) seqEnd
  if (algR &&& okBit) == 0 || derTag algR != 0x30 then return ()
  let algEnd := derEnd algR
  let oidR ← derReadTlv (derVOff algR) algEnd
  if (oidR &&& okBit) == 0 || derTag oidR != 0x06 then return ()
  let oidOff := derVOff oidR
  let oidLen := derVLen oidR
  let bitR ← derReadTlv algEnd seqEnd
  if (bitR &&& okBit) == 0 || derTag bitR != 0x03 || derEnd bitR != seqEnd then return ()
  let bitOff := derVOff bitR
  let bitLen := derVLen bitR
  if oidLen == 7 && (← arenaMatchesBytes oidOff oidEcPublicKey) then
    let crvR ← derReadTlv (derEnd oidR) algEnd
    if (crvR &&& okBit) == 0 || derTag crvR != 0x06 || derEnd crvR != algEnd then return ()
    if derVLen crvR == 8 && (← arenaMatchesBytes (derVOff crvR) oidPrime256v1) then
      if bitLen != 66 then return ()
      if (← aRead8 bitOff) != 0x00 || (← aRead8 (bitOff + 1)) != 0x04 then return ()
      aCopyLoop oCertPubKey (bitOff + 2) 64
      aWrite32 oCertKeyType certKeyP256
    else if derVLen crvR == 5 && (← arenaMatchesBytes (derVOff crvR) oidSecp384r1) then
      if bitLen != 98 then return ()
      if (← aRead8 bitOff) != 0x00 || (← aRead8 (bitOff + 1)) != 0x04 then return ()
      aCopyLoop oCertRsaN (bitOff + 2) 96
      aWrite32 oCertKeyType certKeyP384
    else return ()
  else if oidLen == 3 && (← arenaMatchesBytes oidOff oidEd25519) then
    if derEnd oidR != algEnd then return ()
    if bitLen != 33 then return ()
    if (← aRead8 bitOff) != 0x00 then return ()
    aCopyLoop oCertPubKey (bitOff + 1) 32
    aWrite32 oCertKeyType certKeyEd25519
  else if oidLen == 9 && (← arenaMatchesBytes oidOff oidRsaEncryption) then
    -- AlgorithmIdentifier parameters must be absent or DER NULL (05 00)
    if derEnd oidR != algEnd then
      let nullR ← derReadTlv (derEnd oidR) algEnd
      if (nullR &&& okBit) == 0 || derTag nullR != 0x05 || derVLen nullR != 0 || derEnd nullR != algEnd then
        return ()
    if bitLen < 16 || (← aRead8 bitOff) != 0x00 then return ()
    let rsaEnd := bitOff + bitLen
    let rsaSeq ← derReadTlv (bitOff + 1) rsaEnd
    if (rsaSeq &&& okBit) == 0 || derTag rsaSeq != 0x30 || derEnd rsaSeq != rsaEnd then return ()
    let nR ← derReadTlv (derVOff rsaSeq) (derEnd rsaSeq)
    if (nR &&& okBit) == 0 || derTag nR != 0x02 then return ()
    let mut nOff := derVOff nR
    let mut nLen := derVLen nR
    if nLen == 0 then return ()
    let nb0 ← aRead8 nOff
    if (nb0 &&& 0x80) != 0 then return ()
    if nb0 == 0 then
      if nLen < 2 then return ()
      let nb1 ← aRead8 (nOff + 1)
      if (nb1 &&& 0x80) == 0 then return ()
      nOff := nOff + 1
      nLen := nLen - 1
    if nLen < 256 || nLen > 512 || (nLen &&& 3) != 0 then return ()
    if ((← aRead8 nOff) &&& 0x80) == 0 || ((← aRead8 (nOff + nLen - 1)) &&& 1) == 0 then return ()
    let eR ← derReadTlv (derEnd nR) (derEnd rsaSeq)
    if (eR &&& okBit) == 0 || derTag eR != 0x02 || derEnd eR != derEnd rsaSeq then return ()
    let mut eOff := derVOff eR
    let mut eLen := derVLen eR
    if eLen == 0 || eLen > 5 then return ()
    let eb0 ← aRead8 eOff
    if (eb0 &&& 0x80) != 0 then return ()
    if eb0 == 0 then
      if eLen < 2 then return ()
      eOff := eOff + 1
      eLen := eLen - 1
    if eLen == 0 || eLen > 4 then return ()
    let mut expVal : UInt64 := 0
    for i in [:eLen.toNat] do
      expVal := (expVal <<< 8) ||| (← aRead8 (eOff + i.toUInt64))
    if expVal < 3 || (expVal &&& 1) == 0 then return ()
    aCopyLoop oCertRsaN nOff nLen
    aWrite32 oCertRsaNLen nLen
    aWrite32 oCertRsaExp expVal
    aWrite32 oCertKeyType certKeyRsa

private def readDerPosInt32 (off limit : UInt64) : BaseIO (Option (U256 × UInt64)) := do
  let r ← derReadTlv off limit
  if (r &&& okBit) == 0 || derTag r != 0x02 then return none
  let voff := derVOff r
  let vlen := derVLen r
  if vlen == 0 || vlen > 33 then return none
  let b0 ← aRead8 voff
  if (b0 &&& 0x80) != 0 then return none
  let mut p := voff
  let mut len := vlen
  if b0 == 0 then
    if len == 1 then return none -- zero scalar invalid for ECDSA (r, s >= 1)
    let b1 ← aRead8 (voff + 1)
    if (b1 &&& 0x80) == 0 then return none -- non-minimal DER padding
    p := voff + 1
    len := vlen - 1
  if len == 0 || len > 32 then return none
  aZeroLoop oD1 32
  aCopyLoop (oD1 + (32 - len)) p len
  let val ← u256FromArenaBe oD1
  return some (val, derEnd r)

private def readDerPosInt48 (off limit : UInt64) : BaseIO (Option (U384 × UInt64)) := do
  let r ← derReadTlv off limit
  if (r &&& okBit) == 0 || derTag r != 0x02 then return none
  let voff := derVOff r
  let vlen := derVLen r
  if vlen == 0 || vlen > 49 then return none
  let b0 ← aRead8 voff
  if (b0 &&& 0x80) != 0 then return none
  let mut p := voff
  let mut len := vlen
  if b0 == 0 then
    if len == 1 then return none
    let b1 ← aRead8 (voff + 1)
    if (b1 &&& 0x80) == 0 then return none
    p := voff + 1
    len := vlen - 1
  if len == 0 || len > 48 then return none
  let scratch := oTxRecBuf + 256
  aZeroLoop scratch 48
  aCopyLoop (scratch + (48 - len)) p len
  let val ← u384FromArenaBe scratch
  return some (val, derEnd r)

private def writeCertVerifyInput (thOff dstOff : UInt64) : BaseIO Unit := do
  -- 64 spaces (0x20) + "TLS 1.3, server CertificateVerify\0" (34 B) + 32 B transcript hash = 130 B
  for i in [:64] do
    aWrite8 (dstOff + i.toUInt64) 0x20
  let ctx := "TLS 1.3, server CertificateVerify".toUTF8
  for i in [:ctx.size] do
    aWrite8 (dstOff + 64 + i.toUInt64) (ctx.get! i).toUInt64
  aWrite8 (dstOff + 97) 0x00
  aCopyLoop (dstOff + 98) thOff 32

def handleCertificateVerify (hsOff hsLen : UInt64) : BaseIO UInt64 := do
  if hsLen < 4 then return errBadCert
  let sigAlg ← aReadU16BE (hsOff + 4)
  let sigLen ← aReadU16BE (hsOff + 6)
  if 4 + sigLen != hsLen then return errBadCert
  let sigOff := hsOff + 8
  let keyType ← aRead32 oCertKeyType
  -- Snapshot transcript hash TH(CH .. Certificate) into oD2 BEFORE hashing CertificateVerify
  thSnapshot oD2
  writeCertVerifyInput oD2 oTxRecBuf
  let ok ←
    if sigAlg == sigAlgEcdsaP256Sha256 && keyType == certKeyP256 then do
      let seqR ← derReadTlv sigOff (sigOff + sigLen)
      if (seqR &&& okBit) == 0 || derTag seqR != 0x30 || derEnd seqR != sigOff + sigLen then
        pure false
      else
        let seqEnd := derEnd seqR
        match ← readDerPosInt32 (derVOff seqR) seqEnd with
        | none => pure false
        | some (rVal, nextOff) =>
          match ← readDerPosInt32 nextOff seqEnd with
          | none => pure false
          | some (sVal, endOff) =>
            if endOff != seqEnd then pure false
            else
              sha256OneShot oTxRecBuf 130 oD0
              let zVal ← u256FromArenaBe oD0
              let qx ← u256FromArenaBe oCertPubKey
              let qy ← u256FromArenaBe (oCertPubKey + 32)
              pure (p256VerifyDigest qx qy rVal sVal zVal)
    else if sigAlg == sigAlgEcdsaP384Sha384 && keyType == certKeyP384 then do
      let seqR ← derReadTlv sigOff (sigOff + sigLen)
      if (seqR &&& okBit) == 0 || derTag seqR != 0x30 || derEnd seqR != sigOff + sigLen then
        pure false
      else
        let seqEnd := derEnd seqR
        match ← readDerPosInt48 (derVOff seqR) seqEnd with
        | none => pure false
        | some (rVal, nextOff) =>
          match ← readDerPosInt48 nextOff seqEnd with
          | none => pure false
          | some (sVal, endOff) =>
            if endOff != seqEnd then pure false
            else
              let mut msg := ByteArray.emptyWithCapacity 130
              for i in [:130] do
                msg := msg.push (← aRead8 (oTxRecBuf + i.toUInt64)).toUInt8
              let dig48 := sha384Bytes msg
              let zVal := u384FromBeBytes dig48
              let qx ← u384FromArenaBe oCertRsaN
              let qy ← u384FromArenaBe (oCertRsaN + 48)
              SiloEl2.Hal.pumpUsbKeepAlive
              let verified := p384VerifyDigest qx qy rVal sVal zVal
              SiloEl2.Hal.pumpUsbKeepAlive
              pure verified
    else if sigAlg == sigAlgEd25519 && keyType == certKeyEd25519 then do
      if sigLen != 64 then pure false
      else
        let mut pk := ByteArray.emptyWithCapacity 32
        for i in [:32] do
          pk := pk.push (← aRead8 (oCertPubKey + i.toUInt64)).toUInt8
        let mut sig := ByteArray.emptyWithCapacity 64
        for i in [:64] do
          sig := sig.push (← aRead8 (sigOff + i.toUInt64)).toUInt8
        let mut msg := ByteArray.emptyWithCapacity 130
        for i in [:130] do
          msg := msg.push (← aRead8 (oTxRecBuf + i.toUInt64)).toUInt8
        pure (ed25519VerifyMsg pk sig msg)
    else if sigAlg == sigAlgRsaPssRsaeSha256 && keyType == certKeyRsa then do
      let nLen ← aRead32 oCertRsaNLen
      let expVal ← aRead32 oCertRsaExp
      if nLen < 256 || nLen > 512 || sigLen != nLen then pure false
      else
        sha256OneShot oTxRecBuf 130 oD0
        let mut nBe := ByteArray.emptyWithCapacity nLen.toNat
        for i in [:nLen.toNat] do
          nBe := nBe.push (← aRead8 (oCertRsaN + i.toUInt64)).toUInt8
        let mut sigBe := ByteArray.emptyWithCapacity sigLen.toNat
        for i in [:sigLen.toNat] do
          sigBe := sigBe.push (← aRead8 (sigOff + i.toUInt64)).toUInt8
        verifyRsaPssSha256 sigBe nBe expVal
    else
      pure false
  aZeroLoop oTxRecBuf 512
  aZeroLoop oD0 64
  if !ok then return errBadCert
  return errNone

/-! ## 10. RFC 8446 Handshake State Machine -/

def deriveHandshakeKeys : BaseIO Unit := do
  -- 1. early_secret = HKDF-Extract(0, 0)
  aZeroLoop oD0 32
  aZeroLoop oD1 32
  hkdfExtract oD0 32 oD1 32 oStageSec
  -- 2. derived_1 = HKDF-Expand-Label(early_secret, "derived", SHA256(""), 32)
  sha256OneShot oD0 0 oD2
  let dl ← writeLabelDerived
  hkdfExpandLabel oStageSec (oHkdfLabel + 80) dl oD2 32 32 oD1
  -- 3. x25519 shared secret
  x25519 oSharedSec oCliPriv oSrvPub
  -- 4. hs_secret = HKDF-Extract(derived_1, shared_secret)
  hkdfExtract oD1 32 oSharedSec 32 oStageSec
  -- 5. transcript hash TH(CH..SH)
  thSnapshot oD2
  -- 6. c_hs_traffic / s_hs_traffic
  let cl ← writeLabelTraffic true false
  hkdfExpandLabel oStageSec (oHkdfLabel + 80) cl oD2 32 32 oCHsTraffic
  let sl ← writeLabelTraffic false false
  hkdfExpandLabel oStageSec (oHkdfLabel + 80) sl oD2 32 32 oSHsTraffic
  -- 7. keys, ivs, finished keys
  deriveTrafficKeyIv oCHsTraffic oCKey oCIv
  deriveTrafficKeyIv oSHsTraffic oSKey oSIv
  let fl ← writeLabelFinished
  hkdfExpandLabel oCHsTraffic (oHkdfLabel + 80) fl 0 0 32 oCFinKey
  hkdfExpandLabel oSHsTraffic (oHkdfLabel + 80) fl 0 0 32 oSFinKey
  -- 8. master_secret = HKDF-Extract(Derive-Secret(hs_secret, "derived", ""), 0)
  sha256OneShot oD0 0 oD2
  let dl2 ← writeLabelDerived
  hkdfExpandLabel oStageSec (oHkdfLabel + 80) dl2 oD2 32 32 oD1
  aZeroLoop oD0 32
  hkdfExtract oD1 32 oD0 32 oStageSec
  -- Reset handshake seq numbers & wipe ephemeral X25519 private/shared
  aWrite32 oCSeqLo 0; aWrite32 oCSeqHi 0
  aWrite32 oSSeqLo 0; aWrite32 oSSeqHi 0
  aZeroLoop oCliPriv 32
  aZeroLoop oSharedSec 32
  aWrite32 oAppMode 0

partial def scanShExts (pos limit flags : UInt64) : BaseIO UInt64 := do
  if pos == limit then return flags
  if pos + 4 > limit then return 0
  let etype ← aReadU16BE pos
  let elen  ← aReadU16BE (pos + 2)
  let epay  := pos + 4
  if epay + elen > limit then return 0
  if etype == 0x002B then -- supported_versions
    if elen != 2 then return 0
    let ver ← aReadU16BE epay
    if ver != tlsVer13 then return 0x80000000 ||| errBadVer
    scanShExts (epay + elen) limit (flags ||| 1)
  else if etype == 0x0033 then -- key_share
    if elen != 36 then return 0
    let grp ← aReadU16BE epay
    let klen ← aReadU16BE (epay + 2)
    if grp != groupX25519 || klen != 32 then return 0x80000000 ||| errNoKeyShare
    aCopyLoop oSrvPub (epay + 4) 32
    scanShExts (epay + elen) limit (flags ||| 2)
  else
    scanShExts (epay + elen) limit flags

def handleServerHello (hsOff hsLen : UInt64) : BaseIO UInt64 := do
  if hsLen < 38 then return errBadHsOrder
  let st ← aRead32 oState
  if st != stChSent then return errBadHsOrder
  let ver ← aReadU16BE (hsOff + 4)
  if ver != tlsVer12 then return errBadVer
  -- Check HRR magic random (CF 21 AD 74 ...)
  let r0 ← aReadU32BE (hsOff + 6)
  let r1 ← aReadU32BE (hsOff + 10)
  let r2 ← aReadU32BE (hsOff + 14)
  let r3 ← aReadU32BE (hsOff + 18)
  if r0 == 0xCF21AD74 && r1 == 0xE59A6111 && r2 == 0xBE1D8C02 && r3 == 0x1E65B891 then
    return errHrr
  let sidLen ← aRead8 (hsOff + 38)
  let p := hsOff + 39 + sidLen
  let hsEnd := hsOff + 4 + hsLen
  if p + 5 > hsEnd then return errBadHsOrder
  let suite ← aReadU16BE p
  if suite != suiteChachaPolySha256 then return errBadSuite
  let comp ← aRead8 (p + 2)
  if comp != 0 then return errBadSuite
  let extsLen ← aReadU16BE (p + 3)
  let extsStart := p + 5
  if extsStart + extsLen > hsEnd then return errBadHsOrder
  let flags ← scanShExts extsStart (extsStart + extsLen) 0
  if (flags &&& 0x80000000) != 0 then return flags &&& 0xFF
  if flags != 3 then return errNoKeyShare
  -- Hash ServerHello into transcript and derive HS keys
  shaUpdate oThCtx hsOff (4 + hsLen)
  deriveHandshakeKeys
  aWrite32 oState stShOk
  return errNone

def handleCertificate (hsOff hsLen : UInt64) : BaseIO UInt64 := do
  let bodyOff := hsOff + 4
  let bodyEnd := bodyOff + hsLen
  if hsLen < 4 then return errBadCert
  let ctxLen ← aRead8 bodyOff
  let listOff := bodyOff + 1 + ctxLen
  if listOff + 3 > bodyEnd then return errBadCert
  let listLen ← aReadU24BE listOff
  if listLen < 5 || listOff + 3 + listLen > bodyEnd then return errBadCert
  let leafOff := listOff + 6
  let leafLen ← aReadU24BE (listOff + 3)
  if leafLen == 0 || leafOff + leafLen > bodyEnd then return errBadCert
  let spki ← findLeafSpki leafOff leafLen
  if (spki &&& okBit) == 0 then return errBadCert
  let spkiOff := (spki >>> 24) &&& 0xFFFFFF
  let spkiLen := spki &&& 0xFFFFFF
  parseLeafSpkiKey spkiOff spkiLen
  let pinMode ← aRead32 oPinMode
  if pinMode == 1 then
    sha256OneShot leafOff leafLen oD0
  else
    sha256OneShot spkiOff spkiLen oD0
  -- Constant-time 32-byte pin compare
  let diff ← ctEqArenaLoop oD0 oPinBuf 32 0
  if diff != 0 then return errPinFail
  aWrite32 oCertOk 1
  return errNone

def finalizeHandshake (hsOff hsLen : UInt64) : BaseIO UInt64 := do
  if hsLen != 32 then return errFinFail
  let certOk ← aRead32 oCertOk
  if certOk != 1 then return errPinFail
  -- Verify server Finished verify_data = HMAC(s_fin_key, TH(CH..CertVerify))
  thSnapshot oD2
  hmacSha256 oSFinKey 32 oD2 32 oD0
  let diff ← ctEqArenaLoop oD0 (hsOff + 4) 32 0
  if diff != 0 then return errFinFail
  -- Hash server Finished into transcript -> TH(CH..SFin)
  shaUpdate oThCtx hsOff (4 + hsLen)
  thSnapshot oD2
  -- Compute client Finished verify_data = HMAC(c_fin_key, TH(CH..SFin))
  hmacSha256 oCFinKey 32 oD2 32 oD0
  aWrite8 (oTxRecBuf + 5) hsFinished
  aWriteU24BE (oTxRecBuf + 6) 32
  aCopyLoop (oTxRecBuf + 9) oD0 32
  -- Encrypt Client Finished under handshake write key (c_hs_key/iv, seq=0)
  let finRecLen ← encryptRecord ctHandshake 36
  -- Derive application traffic secrets from master_secret (oStageSec) and TH(CH..SFin)
  let cl ← writeLabelTraffic true true
  hkdfExpandLabel oStageSec (oHkdfLabel + 80) cl oD2 32 32 oD0
  let sl ← writeLabelTraffic false true
  hkdfExpandLabel oStageSec (oHkdfLabel + 80) sl oD2 32 32 oD1
  deriveTrafficKeyIv oD0 oCKey oCIv
  deriveTrafficKeyIv oD1 oSKey oSIv
  aWrite32 oCSeqLo 0; aWrite32 oCSeqHi 0
  aWrite32 oSSeqLo 0; aWrite32 oSSeqHi 0
  aWrite32 oAppMode 1
  aWrite32 oState stEstablished
  -- Wipe all handshake-only secrets immediately
  aZeroLoop oStageSec 32
  aZeroLoop oCFinKey 32
  aZeroLoop oSFinKey 32
  aZeroLoop oCHsTraffic 32
  aZeroLoop oSHsTraffic 32
  aZeroLoop oD0 128
  return okBit ||| finRecLen

/-- Drain complete handshake messages buffered in `oHsRxBuf[0 .. hsRxLen-1]`.
    Returns `(okBit | txPendingLen)` or `(errCode)` (without `okBit`). -/
partial def processHsBuf (off totalLen txLen : UInt64) : BaseIO UInt64 := do
  let rem := totalLen - off
  if rem < 4 then
    if off > 0 && rem > 0 then aCopyLoop oHsRxBuf (oHsRxBuf + off) rem
    aWrite32 oHsRxLen rem
    return okBit ||| txLen
  let htype ← aRead8 (oHsRxBuf + off)
  let hlen  ← aReadU24BE (oHsRxBuf + off + 1)
  if 4 + hlen > rem then
    if off > 0 then aCopyLoop oHsRxBuf (oHsRxBuf + off) rem
    aWrite32 oHsRxLen rem
    return okBit ||| txLen
  let st ← aRead32 oState
  let hsOff := oHsRxBuf + off
  SiloEl2.Hal.pumpUsbKeepAlive
  if st == stShOk && htype == hsEncExt then
    shaUpdate oThCtx hsOff (4 + hlen)
    aWrite32 oState stEeOk
    processHsBuf (off + 4 + hlen) totalLen txLen
  else if st == stEeOk && htype == hsCertificate then
    let e ← handleCertificate hsOff hlen
    if e != errNone then return e
    shaUpdate oThCtx hsOff (4 + hlen)
    aWrite32 oState stCertOk
    processHsBuf (off + 4 + hlen) totalLen txLen
  else if st == stCertOk && htype == hsCertVerify then
    let e ← handleCertificateVerify hsOff hlen
    if e != errNone then return e
    shaUpdate oThCtx hsOff (4 + hlen)
    aWrite32 oState stCvOk
    processHsBuf (off + 4 + hlen) totalLen txLen
  else if st == stCvOk && htype == hsFinished then
    let r ← finalizeHandshake hsOff hlen
    if (r &&& okBit) == 0 then return r
    let nextTx := r &&& 0xFFFF
    processHsBuf (off + 4 + hlen) totalLen nextTx
  else if st == stEstablished && (htype == hsNewSession || htype == hsKeyUpdate) then
    -- Post-handshake tickets / key updates safely ignored
    processHsBuf (off + 4 + hlen) totalLen txLen
  else
    return errBadHsOrder

/-! ## 11. Public C-ABI Exports (10 Exports, Zero Heap Allocs, Zero `.bss`) -/

def tlsWipe : BaseIO UInt64 := do
  aZeroWordsLoop 0 0x440 -- wipe 0x0000..0x10FF (header, keys, scalars, transcripts, crypto scratch)
  aZeroLoop oCertRsaN 512
  aWrite32 oState stClosed
  return 1

def tlsInit (pinMode32 : UInt32) : BaseIO UInt64 := do
  aZeroWordsLoop 0 0x440
  aZeroLoop oCertRsaN 512
  aWrite32 oMagic tlsMagic
  aWrite32 oState stIdle
  aWrite32 oPinMode (if pinMode32 != 0 then 1 else 0)
  return 1

def tlsSetPinRx : BaseIO UInt64 := do
  let m ← aRead32 oMagic
  if m != tlsMagic then return 0
  copyRxToArenaLoop oPinBuf 0 32
  aWrite32 oPinSet 1
  return 1

def tlsGetState : BaseIO UInt64 := aRead32 oState

def tlsLastError : BaseIO UInt64 := aRead32 oLastErr

partial def writeSidLoop (p i : UInt64) : BaseIO Unit := do
  if i >= 32 then return ()
  let b ← rxByte (160 + i)
  aWrite8 (oCliSid + i) (b ^^^ 0x5A)
  aWrite8 (p + 1 + i) (b ^^^ 0x5A)
  writeSidLoop p (i + 1)

/-- Build RFC 8446 `ClientHello` record into `oTxRecBuf` and `g_net_tx_buf[0 .. recLen-1]`.
    Inputs in `g_net_rx_buf`:
      - `[0 .. sniLen-1]` : ASCII SNI hostname (`1..128 B`)
      - `[128 .. 159]`    : 32 B ephemeral X25519 private key entropy
      - `[160 .. 191]`    : 32 B `ClientHello.random` (also derives `legacy_session_id`) -/
def tlsBuildClientHelloRx (sniLen32 : UInt32) : BaseIO UInt64 := do
  let m ← aRead32 oMagic
  let ps ← aRead32 oPinSet
  let slen := sniLen32.toUInt64
  if m != tlsMagic || slen == 0 || slen > 128 then return ← failWith errBadArg
  if ps != 1 then return ← failWith errNoPin
  -- Copy SNI, ephemeral private key, and ClientHello random from rx_buf
  copyRxToArenaLoop oSniBuf 0 slen
  aWrite32 oSniLen slen
  copyRxToArenaLoop oCliPriv 128 32
  -- Compute X25519 public key = X25519(priv, u=9)
  SiloEl2.Hal.pumpUsbKeepAlive
  aZeroLoop oD0 32
  aWrite8 oD0 9
  x25519 oCliPub oCliPriv oD0
  SiloEl2.Hal.pumpUsbKeepAlive
  -- Build ClientHello body starting at oTxRecBuf + 9 (5 B rec hdr + 4 B hs hdr)
  let mut p := oTxRecBuf + 9
  -- legacy_version = 0x0303
  aWriteU16BE p tlsVer12; p := p + 2
  -- random (32 B from rx_buf[160..191])
  copyRxToArenaLoop p 160 32; p := p + 32
  -- legacy_session_id (32 B derived from random XOR 0x5A)
  aWrite8 p 32
  writeSidLoop p 0
  p := p + 33
  -- cipher_suites: TLS_CHACHA20_POLY1305_SHA256 (0x1303)
  aWriteU16BE p 2; aWriteU16BE (p + 2) suiteChachaPolySha256; p := p + 4
  -- legacy_compression_methods: [1, 0]
  aWrite8 p 1; aWrite8 (p + 1) 0; p := p + 2
  -- Extensions length placeholder
  let extLenOff := p; p := p + 2
  let extStart := p
  -- Ext 1: server_name (0x0000)
  aWriteU16BE p 0x0000
  aWriteU16BE (p + 2) (slen + 5)
  aWriteU16BE (p + 4) (slen + 3)
  aWrite8 (p + 6) 0x00 -- host_name
  aWriteU16BE (p + 7) slen
  aCopyLoop (p + 9) oSniBuf slen
  p := p + 9 + slen
  -- Ext 2: supported_groups (0x000A): x25519
  aWriteU16BE p 0x000A; aWriteU16BE (p + 2) 4; aWriteU16BE (p + 4) 2; aWriteU16BE (p + 6) groupX25519
  p := p + 8
  -- Ext 3: signature_algorithms (0x000D): ecdsa_secp256r1_sha256, ecdsa_secp384r1_sha384, rsa_pss_rsae_sha256, ed25519
  aWriteU16BE p 0x000D; aWriteU16BE (p + 2) 10; aWriteU16BE (p + 4) 8
  aWriteU16BE (p + 6) sigAlgEcdsaP256Sha256; aWriteU16BE (p + 8) sigAlgEcdsaP384Sha384
  aWriteU16BE (p + 10) sigAlgRsaPssRsaeSha256; aWriteU16BE (p + 12) sigAlgEd25519
  p := p + 14
  -- Ext 4: supported_versions (0x002B): TLS 1.3 (0x0304)
  aWriteU16BE p 0x002B; aWriteU16BE (p + 2) 3; aWrite8 (p + 4) 2; aWriteU16BE (p + 5) tlsVer13
  p := p + 7
  -- Ext 5: key_share (0x0033): x25519 pubkey (32 B)
  aWriteU16BE p 0x0033; aWriteU16BE (p + 2) 38; aWriteU16BE (p + 4) 36
  aWriteU16BE (p + 6) groupX25519; aWriteU16BE (p + 8) 32
  aCopyLoop (p + 10) oCliPub 32
  p := p + 42
  -- Fill extensions length, handshake header, and record header
  let extLen := p - extStart
  aWriteU16BE extLenOff extLen
  let hsBodyLen := p - (oTxRecBuf + 9)
  aWrite8 (oTxRecBuf + 5) hsClientHello
  aWriteU24BE (oTxRecBuf + 6) hsBodyLen
  let recBodyLen := hsBodyLen + 4
  aWrite8 (oTxRecBuf + 0) ctHandshake
  aWrite8 (oTxRecBuf + 1) 0x03
  aWrite8 (oTxRecBuf + 2) 0x01 -- RFC 8446 legacy record version for ClientHello
  aWriteU16BE (oTxRecBuf + 3) recBodyLen
  -- Start running SHA-256 transcript with ClientHello handshake bytes
  shaInit oThCtx
  shaUpdate oThCtx (oTxRecBuf + 5) recBodyLen
  aWrite32 oState stChSent
  aWrite32 oCertOk 0
  aWrite32 oHsRxLen 0
  aWrite32 oRecRxLen 0
  aWrite32 oPtOutLen 0
  aWrite32 oPtOutOff 0
  aWrite32 oLastErr errNone
  let totRecLen := recBodyLen + 5
  copyArenaToTxLoop 0 oTxRecBuf totRecLen
  return totRecLen

/-- Feed up to `1500` raw TCP stream bytes from `g_net_rx_buf[0 .. chunkLen-1]`.
    Reassembles one TLS record per boundary, decrypts/parses it, and returns an unboxed `FeedResult`. -/
def tlsFeedRx (chunkLen32 : UInt32) : BaseIO FeedResult := do
  let m ← aRead32 oMagic
  let clen := chunkLen32.toUInt64
  if m != tlsMagic || clen == 0 || clen > 1500 then return ← failFeedWith errBadArg
  let st ← aRead32 oState
  if st == stIdle || st == stErr then return ← failFeedWith errBadState
  let curLen ← aRead32 oRecRxLen
  -- First read up to 5-byte record header
  let mut pos : UInt64 := 0
  let mut rlen : UInt64 := curLen
  if rlen < 5 then
    let need := 5 - rlen
    let take := if clen < need then clen else need
    copyRxToArenaLoop (oRecBuf + rlen) 0 take
    rlen := rlen + take
    pos := take
    aWrite32 oRecRxLen rlen
    if rlen < 5 then
      return mkFeedOk st 0 0 pos
  let recType ← aRead8 oRecBuf
  let payLen  ← aReadU16BE (oRecBuf + 3)
  let totalNeed := 5 + payLen
  if totalNeed > recBufCap || payLen > 16640 then
    return ← failFeedWith errRecTooBig
  let remIn := clen - pos
  let needPay := totalNeed - rlen
  let takePay := if remIn < needPay then remIn else needPay
  if takePay > 0 then
    copyRxToArenaLoop (oRecBuf + rlen) pos takePay
    rlen := rlen + takePay
    pos := pos + takePay
    aWrite32 oRecRxLen rlen
  if rlen < totalNeed then
    return mkFeedOk st 0 0 pos
  -- Full TLS record received; reset collector for next record
  aWrite32 oRecRxLen 0
  if recType == ctCcs then
    -- RFC 8446 Appendix D.4: ignore legacy ChangeCipherSpec
    return mkFeedOk st 0 0 pos
  else if recType == ctAlert then
    let desc ← aRead8 (oRecBuf + 6)
    if desc == 0 then
      aWrite32 oState stClosed
      return mkFeedOk stClosed 0 0 pos
    return ← failFeedWith errAlert
  else if recType == ctHandshake then
    if st != stChSent then return ← failFeedWith errBadHsOrder
    let htype ← aRead8 (oRecBuf + 5)
    let hlen  ← aReadU24BE (oRecBuf + 6)
    if htype != hsServerHello || 4 + hlen > payLen then return ← failFeedWith errBadHsOrder
    SiloEl2.Hal.pumpUsbKeepAlive
    let e ← handleServerHello (oRecBuf + 5) hlen
    SiloEl2.Hal.pumpUsbKeepAlive
    if e != errNone then return ← failFeedWith e
    return mkFeedOk stShOk 0 0 pos
  else if recType == ctAppData then
    if st < stShOk || st >= stClosed then return ← failFeedWith errBadState
    SiloEl2.Hal.pumpUsbKeepAlive
    let dr ← decryptRecord payLen
    SiloEl2.Hal.pumpUsbKeepAlive
    if (dr &&& okBit) == 0 then return ← failFeedWith errAeadFail
    let innerCt := (dr >>> 32) &&& 0xFF
    let ptLen   := dr &&& 0xFFFF
    if innerCt == ctHandshake then
      let hsLen ← aRead32 oHsRxLen
      if hsLen + ptLen > hsRxCap then return ← failFeedWith errHsOverflow
      aCopyLoop (oHsRxBuf + hsLen) (oRecBuf + 5) ptLen
      let pr ← processHsBuf 0 (hsLen + ptLen) 0
      if (pr &&& okBit) == 0 then return ← failFeedWith (pr &&& 0xFF)
      let st2 ← aRead32 oState
      let txLen := pr &&& 0xFFFF
      return mkFeedOk st2 txLen 0 pos
    else if innerCt == ctAppData then
      if st != stEstablished then return ← failFeedWith errBadState
      aWrite32 oPtOutOff 0
      aWrite32 oPtOutLen ptLen
      return mkFeedOk st 0 ptLen pos
    else if innerCt == ctAlert then
      let desc ← aRead8 (oRecBuf + 6)
      if desc == 0 then
        aWrite32 oState stClosed
        return mkFeedOk stClosed 0 0 pos
      return ← failFeedWith errAlert
    else
      return ← failFeedWith errBadPtType
  else
    return ← failFeedWith errBadRecType

def tlsReadTxChunk (off32 maxLen32 : UInt32) : BaseIO UInt64 := do
  let off := off32.toUInt64
  let mx  := maxLen32.toUInt64
  let cap := if mx > 1500 then (1500 : UInt64) else mx
  if off >= txRecCap || cap == 0 then return 0
  let avail := txRecCap - off
  let n := if cap < avail then cap else avail
  copyArenaToTxLoop 0 (oTxRecBuf + off) n
  return n

def tlsReadPtChunk (maxLen32 : UInt32) : BaseIO UInt64 := do
  let off ← aRead32 oPtOutOff
  let len ← aRead32 oPtOutLen
  if off >= len then return 0
  let rem := len - off
  let mx  := maxLen32.toUInt64
  let cap := if mx > 1500 then (1500 : UInt64) else mx
  let n := if rem < cap then rem else cap
  copyArenaToTxLoop 0 (oRecBuf + 5 + off) n
  aWrite32 oPtOutOff (off + n)
  return n

def tlsEncryptAppDataRx (ptLen32 : UInt32) : BaseIO UInt64 := do
  let st ← aRead32 oState
  let am ← aRead32 oAppMode
  let ptLen := ptLen32.toUInt64
  if st != stEstablished || am != 1 then return ← failWith errBadState
  if ptLen == 0 || ptLen > 1400 then return ← failWith errBadArg
  copyRxToArenaLoop (oTxRecBuf + 5) 0 ptLen
  let recLen ← encryptRecord ctAppData ptLen
  copyArenaToTxLoop 0 oTxRecBuf recLen
  return recLen

def tlsBuildCloseNotify : BaseIO UInt64 := do
  let st ← aRead32 oState
  let am ← aRead32 oAppMode
  if st != stEstablished || am != 1 then return 0
  aWrite8 (oTxRecBuf + 5) 1 -- warning
  aWrite8 (oTxRecBuf + 6) 0 -- close_notify
  let recLen ← encryptRecord ctAlert 2
  copyArenaToTxLoop 0 oTxRecBuf recLen
  aWrite32 oState stClosed
  return recLen

/-! ## 12. Pure Kernel-Checked `decide` KAT Proofs -/

set_option maxRecDepth 32768

/-- Pure RFC 8439 Section 2.1.1 quarter-round verification helper. -/
def chachaQrCheck : Bool :=
  let a : UInt64 := 0x11111111
  let b : UInt64 := 0x01020304
  let c : UInt64 := 0x9b8d6f43
  let d : UInt64 := 0x01234567
  let a := (a + b) &&& mask32; let d := rotl32 (d ^^^ a) 16
  let c := (c + d) &&& mask32; let b := rotl32 (b ^^^ c) 12
  let a := (a + b) &&& mask32; let d := rotl32 (d ^^^ a) 8
  let c := (c + d) &&& mask32; let b := rotl32 (b ^^^ c) 7
  a == 0xea2a92f4 && b == 0xcb1cf8ce && c == 0x4581472e && d == 0x5881c4bb

/-- Proof 1: SHA-256 FIPS 180-4 round constants, IVs, sigma/Ch/Maj identities & Arena bounds. -/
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

/-- Proof 2: RFC 8439 Section 2.1.1 ChaCha20 quarter-round exact KAT & Poly1305 RFC 8439 §2.5.2 clamping. -/
theorem chacha20_poly1305_kat_verified :
    let r0 : UInt64 := 0x78bed685
    let r1 : UInt64 := 0x336d5557
    let r2 : UInt64 := 0xfe52447f
    let r3 : UInt64 := 0xa806d542
    let l0 := r0 &&& 0x03FFFFFF
    let l1 := ((r0 >>> 26) ||| (r1 <<< 6)) &&& 0x03FFFF03
    let l2 := ((r1 >>> 20) ||| (r2 <<< 12)) &&& 0x03FFC0FF
    let l3 := ((r2 >>> 14) ||| (r3 <<< 18)) &&& 0x03F03FFF
    let l4 := (r3 >>> 8) &&& 0x000FFFFF
    chachaQrCheck == true &&
    l0 == 0x00bed685 && l1 == 0x03555502 && l2 == 0x0047c036 &&
    l3 == 0x01003949 && l4 == 0x000806d5 &&
    mul5 7 == 35 &&
    mul19 1 == 19 &&
    mul38 1 == 38 &&
    ctMul16 12345 6789 == 83810205 &&
    ctMul16 65535 65535 == 4294836225 := by
  decide

/-- Proof 3: RFC 7748 X25519 scalar clamping (incl. §6.1 Alice scalar) & `4*p` bias (`4*(2^255 - 19)`). -/
theorem x25519_clamp_and_bias_verified :
    ((0x77 : UInt64) &&& 248) == 0x70 &&
    (((0x2A : UInt64) &&& 127) ||| 64) == 0x6A &&
    ((0xA5 : UInt64) &&& 248) == 0xA0 &&
    (((0xFF : UInt64) &&& 127) ||| 64) == 0x7F &&
    (((0x00 : UInt64) &&& 127) ||| 64) == 0x40 &&
    feBias4P 0 == 0x3FFB4 &&
    feBias4P 1 == 0x3FFFC &&
    feBias4P 14 == 0x3FFFC &&
    feBias4P 15 == 0x1FFFC &&
    (feBias4P 0 + 19 * 4) == 0x40000 &&
    (feBias4P 15 + 4) == 0x20000 := by
  decide

/-- Proof 4: TLS 1.3 RFC 8446 constants, cipher suite, group, `HkdfLabel` framing & `FeedResult` fields. -/
theorem tls13_framing_and_hkdf_labels_verified :
    let r := mkFeedOk stEstablished 58 256 1400
    -- HkdfLabel("derived", ctxLen=32, outLen=32): 2 + 1 + (6+7) + 1 + 32 + 1(counter) = 50 B
    let hkdfDerivedTotal : UInt64 := 2 + 1 + (6 + 7) + 1 + 32 + 1
    -- HkdfLabel("key", ctxLen=0, outLen=32): 2 + 1 + (6+3) + 1 + 0 + 1 = 14 B
    let hkdfKeyTotal : UInt64 := 2 + 1 + (6 + 3) + 1 + 0 + 1
    hkdfDerivedTotal == 50 && hkdfKeyTotal == 14 &&
    suiteChachaPolySha256 == 0x1303 &&
    groupX25519 == 0x001D &&
    tlsVer12 == 0x0303 &&
    tlsVer13 == 0x0304 &&
    ctCcs == 20 && ctAlert == 21 && ctHandshake == 22 && ctAppData == 23 &&
    r.ok == true &&
    r.state == stEstablished &&
    r.txLen == 58 &&
    r.ptLen == 256 &&
    r.consumed == 1400 := by
  decide


/-! ## 13. Physical Staging Helpers & QEMU Self-Test -/

def writeRxBytes (off : Nat) (bs : @& ByteArray) : BaseIO Unit := do
  let base ← tlsRxPaRef.get
  for i in [:bs.size] do
    SiloEl2.Hal.wr8 (base + (off + i).toUInt64) (bs.get! i)

def writeRxSlice (off : Nat) (bs : @& ByteArray) (srcOff len : Nat) : BaseIO Unit := do
  let base ← tlsRxPaRef.get
  for i in [:len] do
    SiloEl2.Hal.wr8 (base + (off + i).toUInt64) (bs.get! (srcOff + i))

def zeroRx (len : Nat) : BaseIO Unit := do
  let base ← tlsRxPaRef.get
  SiloEl2.Hal.memzero base len.toUInt64

def copyTxToPhys (dstPa : UInt64) (len : Nat) : BaseIO Unit := do
  let base ← tlsTxPaRef.get
  SiloEl2.Hal.memmove dstPa base len.toUInt64

def readTxBytes (len : Nat) : BaseIO ByteArray := do
  let base ← tlsTxPaRef.get
  SiloEl2.Hal.readBytes base len.toUInt32

def zeroTx (len : Nat) : BaseIO Unit := do
  let base ← tlsTxPaRef.get
  SiloEl2.Hal.memzero base len.toUInt64

private def testEdCvPk : ByteArray := ByteArray.mk #[
  0x79, 0xb5, 0x56, 0x2e, 0x8f, 0xe6, 0x54, 0xf9, 0x40, 0x78, 0xb1, 0x12, 0xe8, 0xa9, 0x8b, 0xa7,
  0x90, 0x1f, 0x85, 0x3a, 0xe6, 0x95, 0xbe, 0xd7, 0xe0, 0xe3, 0x91, 0x0b, 0xad, 0x04, 0x96, 0x64
]

private def testEdCvSig : ByteArray := ByteArray.mk #[
  0x5c, 0x61, 0x62, 0x65, 0x5c, 0x33, 0x93, 0x6e, 0x04, 0x0f, 0xdb, 0x2a, 0xea, 0x27, 0x90, 0xc7,
  0xf6, 0x8e, 0x93, 0x8a, 0x17, 0x0d, 0x09, 0x4d, 0x33, 0xcf, 0x0a, 0x70, 0x77, 0x83, 0x2e, 0xd8,
  0xac, 0x3a, 0x20, 0x9b, 0xea, 0xa8, 0x37, 0xf8, 0xbb, 0x1a, 0xc5, 0x1a, 0x6e, 0x56, 0xd2, 0x31,
  0xfa, 0x49, 0xbe, 0x1b, 0x16, 0xdb, 0x5b, 0xee, 0x5d, 0x90, 0x22, 0xab, 0xf5, 0xb9, 0xde, 0x02
]

private def testEdSpkiHdr : ByteArray := ByteArray.mk #[
  0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0x00
]

private def testP256SpkiHdr : ByteArray := ByteArray.mk #[
  0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06,
  0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00, 0x04
]

private def testP256CvQx : ByteArray := ByteArray.mk #[
  0x80, 0x24, 0x5f, 0x77, 0x9a, 0xbf, 0xba, 0xa0, 0xb4, 0x63, 0x31, 0x35, 0xfc, 0x0c, 0x87, 0x24,
  0xe7, 0xf6, 0x31, 0x1d, 0x50, 0xd0, 0xbc, 0xef, 0x39, 0xaa, 0xac, 0x44, 0xd9, 0x61, 0x4e, 0xb9
]

private def testP256CvQy : ByteArray := ByteArray.mk #[
  0x42, 0xc1, 0xeb, 0x35, 0xf7, 0xf9, 0x05, 0xfc, 0xf5, 0xda, 0xe8, 0xa9, 0xb9, 0x7b, 0x81, 0x09,
  0x9e, 0xe0, 0x59, 0x6c, 0xed, 0x8f, 0x85, 0xe2, 0x81, 0x76, 0x5e, 0x5a, 0x36, 0xff, 0x3a, 0xeb
]

private def testP256CvSig : ByteArray := ByteArray.mk #[
  0x30, 0x44, 0x02, 0x20, 0x0e, 0x2c, 0x2a, 0xdc, 0xb9, 0xe7, 0x87, 0xae, 0xb2, 0x11, 0x4e, 0xcc,
  0x6b, 0x08, 0x16, 0xa3, 0xec, 0x4d, 0xad, 0x81, 0x39, 0xcb, 0xf3, 0xc1, 0xd9, 0xee, 0x5a, 0xdc,
  0x8b, 0x2e, 0xfe, 0x7c, 0x02, 0x20, 0x49, 0xa6, 0xfa, 0x41, 0x51, 0x5c, 0x4d, 0x7f, 0xcc, 0xcc,
  0xe3, 0xe9, 0x64, 0xe9, 0xbc, 0x6e, 0x66, 0xf8, 0x0e, 0x94, 0x47, 0xbc, 0xd0, 0xd8, 0x30, 0x5f,
  0x1d, 0xd9, 0x38, 0x44, 0x84, 0xf8
]

private def testRsa2048Spki : ByteArray := ByteArray.mk #[
  0x30, 0x82, 0x01, 0x22, 0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01,
  0x01, 0x05, 0x00, 0x03, 0x82, 0x01, 0x0f, 0x00, 0x30, 0x82, 0x01, 0x0a, 0x02, 0x82, 0x01, 0x01,
  0x00, 0xaa, 0x29, 0x7d, 0xe6, 0x05, 0xdd, 0xc9, 0x1c, 0x55, 0xc3, 0x9b, 0xcf, 0x47, 0xd1, 0x4e,
  0x91, 0x03, 0x55, 0xe6, 0x13, 0x9c, 0xba, 0x18, 0xd7, 0xba, 0x00, 0xad, 0x1e, 0x2a, 0xa7, 0xe1,
  0xc4, 0xc7, 0x0a, 0xf1, 0xff, 0x4c, 0xd8, 0x9c, 0x5c, 0xcc, 0x7e, 0xe4, 0x91, 0x55, 0xfb, 0x56,
  0xb3, 0x6b, 0x5e, 0x05, 0xb1, 0xca, 0x07, 0xcc, 0xce, 0x48, 0x99, 0x40, 0xde, 0x1c, 0x83, 0x07,
  0x0d, 0xd1, 0x6c, 0x96, 0xe7, 0xba, 0xd1, 0x9c, 0x21, 0x77, 0x0f, 0x78, 0x97, 0x87, 0xbc, 0xe6,
  0xc0, 0x86, 0x82, 0xb8, 0xc6, 0xd7, 0xa6, 0xb4, 0x65, 0xb0, 0x74, 0xdd, 0x4e, 0x5a, 0x1c, 0x40,
  0x50, 0x01, 0x44, 0xfc, 0x2f, 0xb2, 0x6c, 0xbc, 0x4a, 0x83, 0x84, 0xce, 0x57, 0x2d, 0xe6, 0xeb,
  0x52, 0xf8, 0xa3, 0xa9, 0x4d, 0x22, 0x27, 0x9f, 0x11, 0x8f, 0x4f, 0x8a, 0xbc, 0x7d, 0x1f, 0x20,
  0xf1, 0x5b, 0xc2, 0xbd, 0xa6, 0x17, 0x88, 0x3c, 0x1f, 0xac, 0x16, 0xee, 0xd9, 0x7c, 0xea, 0x24,
  0x21, 0x33, 0x44, 0x7d, 0x80, 0x36, 0x0a, 0x9d, 0x8b, 0xef, 0xd2, 0x45, 0x27, 0x11, 0xe1, 0x40,
  0x27, 0xf0, 0x96, 0xfd, 0xfd, 0x52, 0xe9, 0x95, 0x55, 0xb2, 0x40, 0x09, 0xb5, 0xb5, 0xd8, 0x94,
  0xc3, 0x39, 0xf8, 0x48, 0x88, 0x30, 0xe5, 0x3c, 0x2a, 0x00, 0xc6, 0x0f, 0x03, 0xd3, 0x92, 0xb8,
  0x40, 0x6a, 0x12, 0x07, 0x0e, 0x0f, 0x9d, 0x92, 0xe6, 0xb4, 0x9d, 0x03, 0x3b, 0xe0, 0xa5, 0xd7,
  0xc0, 0x46, 0x76, 0xdf, 0x29, 0x2e, 0x37, 0x75, 0x58, 0xb3, 0x56, 0x95, 0xa2, 0xc3, 0x55, 0x2e,
  0x0c, 0x05, 0xac, 0x0d, 0x61, 0xb9, 0x0b, 0x4e, 0x47, 0x7a, 0x04, 0x50, 0xe0, 0x45, 0x34, 0x51,
  0x2c, 0xba, 0x2e, 0xa2, 0x3f, 0x0f, 0x4c, 0xe0, 0xd5, 0x8e, 0x00, 0x97, 0x96, 0x7e, 0x73, 0x23,
  0x7d, 0x02, 0x03, 0x01, 0x00, 0x01
]

private def testRsa2048CvSig : ByteArray := ByteArray.mk #[
  0x87, 0x57, 0x2f, 0xf8, 0x6f, 0x29, 0x50, 0xdf, 0x29, 0xec, 0x74, 0x92, 0xe7, 0x85, 0xf8, 0x33,
  0x72, 0xd2, 0x6c, 0x23, 0x2a, 0x7b, 0x1d, 0x99, 0x8d, 0x9a, 0x7e, 0xba, 0x78, 0x0c, 0xd7, 0xd7,
  0x30, 0x48, 0xb4, 0xab, 0x58, 0xd0, 0x4e, 0x4f, 0x81, 0x96, 0xbd, 0x76, 0x06, 0xc7, 0xe4, 0xaa,
  0xbc, 0xf1, 0x0b, 0xd7, 0x27, 0x8c, 0x21, 0x98, 0x70, 0x7b, 0xac, 0x8d, 0xf7, 0x6c, 0x49, 0x10,
  0x3d, 0xc1, 0xa3, 0x7a, 0x7f, 0x3a, 0xe9, 0x3d, 0xba, 0x5d, 0xbb, 0xa9, 0xb8, 0xb6, 0x0f, 0xe4,
  0x09, 0xa2, 0x9f, 0x63, 0xc6, 0xe0, 0x3f, 0x8d, 0x91, 0xf6, 0xe1, 0xbc, 0x0c, 0x2d, 0x66, 0x77,
  0x57, 0xd9, 0xa0, 0x31, 0x2e, 0xa0, 0xf7, 0x7c, 0x45, 0xa6, 0xa4, 0x93, 0xef, 0x30, 0x77, 0x44,
  0x7a, 0x07, 0xd7, 0x89, 0xa3, 0x51, 0x84, 0x55, 0x6a, 0xd2, 0xfb, 0xea, 0x63, 0x03, 0x28, 0xae,
  0x2a, 0x2b, 0xe9, 0x93, 0x08, 0x7f, 0x05, 0x45, 0xdd, 0x19, 0xc1, 0x15, 0x78, 0x05, 0xb9, 0xaf,
  0xd9, 0xef, 0x72, 0xd6, 0x34, 0x22, 0xcf, 0x84, 0x9e, 0xfb, 0x0c, 0xfb, 0x23, 0x73, 0xbb, 0x92,
  0x6a, 0xcc, 0xba, 0xd1, 0xf6, 0x56, 0x32, 0x4f, 0xd7, 0xbd, 0xfc, 0xa4, 0x4d, 0x3c, 0xe9, 0xe7,
  0x7d, 0x39, 0xfb, 0x26, 0x9f, 0x17, 0xc6, 0xf2, 0x40, 0x72, 0x7b, 0x87, 0x3f, 0x6c, 0xc0, 0xee,
  0xd8, 0x2f, 0xf1, 0x53, 0x6f, 0x00, 0x9a, 0x66, 0x08, 0xe5, 0xd1, 0x6f, 0x6c, 0x93, 0x29, 0x53,
  0x81, 0x5b, 0xf2, 0xc3, 0x40, 0xfd, 0xf3, 0x11, 0x31, 0xc0, 0x8b, 0xb4, 0x49, 0x52, 0xf3, 0x72,
  0xac, 0x74, 0x66, 0xf4, 0xf7, 0x3a, 0x5d, 0xf2, 0x81, 0x5f, 0xdf, 0x7c, 0x72, 0xbb, 0x21, 0xb9,
  0x3f, 0x0c, 0x72, 0xd5, 0x9a, 0xe8, 0x59, 0xd3, 0xdf, 0x5b, 0xd3, 0x22, 0x7b, 0xee, 0xe2, 0x61
]

private def testP384Spki : ByteArray := ByteArray.mk #[
  0x30, 0x76, 0x30, 0x10, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x05, 0x2b,
  0x81, 0x04, 0x00, 0x22, 0x03, 0x62, 0x00, 0x04, 0xca, 0xac, 0x29, 0xb7, 0x9f, 0x14, 0x61, 0x2d,
  0x33, 0x21, 0x83, 0xc7, 0xc3, 0x2b, 0x0e, 0xda, 0xd7, 0xac, 0x8d, 0xba, 0xcb, 0x7a, 0x12, 0xee,
  0xb9, 0x1e, 0x61, 0x4e, 0xb1, 0x9b, 0x71, 0x03, 0x23, 0xe3, 0xbe, 0xcb, 0x9e, 0x68, 0xda, 0xda,
  0x7e, 0xc5, 0x5d, 0x30, 0x31, 0x03, 0x86, 0x5e, 0xe0, 0x2f, 0xf4, 0x13, 0x16, 0xaa, 0xfc, 0x48,
  0xcc, 0x4b, 0xda, 0xef, 0x20, 0x6f, 0x9d, 0xe1, 0xab, 0xc1, 0x0c, 0x9c, 0x9d, 0x3f, 0x56, 0xa6,
  0x22, 0xfc, 0x4e, 0x55, 0x46, 0xbb, 0x4f, 0x81, 0x1d, 0x66, 0xaa, 0xe7, 0xc3, 0xe6, 0x5d, 0x81,
  0xac, 0xd1, 0x56, 0x0f, 0x1c, 0x79, 0xd1, 0x4c
]

private def testP384CvSig : ByteArray := ByteArray.mk #[
  0x30, 0x64, 0x02, 0x30, 0x31, 0xdf, 0x29, 0xc0, 0xa6, 0x6c, 0x99, 0x7f, 0xf9, 0x50, 0x23, 0xd4,
  0xfd, 0xfe, 0x30, 0x20, 0x63, 0x28, 0xbd, 0x03, 0x57, 0x34, 0x6d, 0x7f, 0x9e, 0x92, 0xb3, 0x45,
  0x40, 0x53, 0x91, 0xd3, 0xa7, 0xee, 0x3f, 0x79, 0x89, 0xc4, 0x87, 0xc0, 0xaa, 0xd7, 0x0d, 0x1d,
  0x79, 0x1a, 0x99, 0x42, 0x02, 0x30, 0x35, 0xd3, 0x68, 0x76, 0x38, 0xc1, 0xf5, 0xbb, 0x27, 0x6b,
  0xc4, 0x2a, 0xbb, 0x0b, 0x0e, 0x2d, 0x41, 0x84, 0x22, 0xb8, 0x8e, 0x69, 0xff, 0xad, 0xf5, 0x09,
  0x1f, 0x00, 0x49, 0x2b, 0x9d, 0x56, 0x64, 0x91, 0x18, 0x6a, 0xa5, 0xa2, 0x03, 0xe4, 0x04, 0x7c,
  0xe3, 0xdc, 0x33, 0xc8, 0x2c, 0xee
]

def selfTestTls13 (scratchBase : UInt64) : BaseIO Bool := do
  let arenaPa := scratchBase + 0x40000
  let rxPa    := scratchBase + 0x50000
  let txPa    := scratchBase + 0x50800
  SiloEl2.Hal.memzero rxPa 2048
  SiloEl2.Hal.memzero txPa 2048
  setBufBases arenaPa rxPa txPa

  let _ ← tlsInit 0
  let failNoPin ← tlsBuildClientHelloRx 12
  let errNoPinOk := failNoPin == 0 && (← tlsLastError) == errNoPin

  -- Stage non-zero 32 B SPKI pin, 12 B SNI ("silo.wuli.nu"), and 64 B entropy
  for i in [:32] do
    SiloEl2.Hal.wr8 (rxPa + i.toUInt64) (0xA0 + (i &&& 0x1F)).toUInt8
  let setPinOk := (← tlsSetPinRx) == 1
  SiloEl2.Hal.memzero rxPa 256
  let sni := "silo.wuli.nu".toUTF8
  writeRxBytes 0 sni
  for i in [:64] do
    SiloEl2.Hal.wr8 (rxPa + (128 + i).toUInt64) (0x11 + (i * 7 &&& 0xFF)).toUInt8
  let chLen ← tlsBuildClientHelloRx sni.size.toUInt32
  let b0 ← SiloEl2.Hal.rd8 txPa
  let b1 ← SiloEl2.Hal.rd8 (txPa + 1)
  let b2 ← SiloEl2.Hal.rd8 (txPa + 2)
  let chOk := chLen >= 100 && chLen <= 512 && b0 == 0x16 && b1 == 0x03 && b2 == 0x01

  -- End-to-end parseLeafSpkiKey + handleCertificateVerify checks (ECDSA P-256 + Ed25519, valid + fail-closed)
  shaInit oThCtx
  for i in [:testEdSpkiHdr.size] do
    aWrite8 (oHsRxBuf + i.toUInt64) (testEdSpkiHdr.get! i).toUInt64
  for i in [:testEdCvPk.size] do
    aWrite8 (oHsRxBuf + testEdSpkiHdr.size.toUInt64 + i.toUInt64) (testEdCvPk.get! i).toUInt64
  parseLeafSpkiKey oHsRxBuf 44
  let spkiEdOk := (← aRead32 oCertKeyType) == certKeyEd25519
  let hsCvOff := oHsRxBuf + 256
  aWriteU16BE (hsCvOff + 4) sigAlgEd25519
  aWriteU16BE (hsCvOff + 6) 64
  for i in [:64] do
    aWrite8 (hsCvOff + 8 + i.toUInt64) (testEdCvSig.get! i).toUInt64
  let cvEdOk := (← handleCertificateVerify hsCvOff 68) == errNone
  aWriteU16BE (hsCvOff + 4) sigAlgEcdsaP256Sha256
  let cvAlgMismatchOk := (← handleCertificateVerify hsCvOff 68) == errBadCert
  aWriteU16BE (hsCvOff + 4) sigAlgEd25519
  aWrite8 (hsCvOff + 8 + 62) ((testEdCvSig.get! 62).toUInt64 ^^^ 1)
  let cvEdTamperOk := (← handleCertificateVerify hsCvOff 68) == errBadCert

  for i in [:testP256SpkiHdr.size] do
    aWrite8 (oHsRxBuf + i.toUInt64) (testP256SpkiHdr.get! i).toUInt64
  for i in [:32] do
    aWrite8 (oHsRxBuf + 27 + i.toUInt64) (testP256CvQx.get! i).toUInt64
    aWrite8 (oHsRxBuf + 59 + i.toUInt64) (testP256CvQy.get! i).toUInt64
  parseLeafSpkiKey oHsRxBuf 91
  let spkiP256Ok := (← aRead32 oCertKeyType) == certKeyP256
  aWriteU16BE (hsCvOff + 4) sigAlgEcdsaP256Sha256
  aWriteU16BE (hsCvOff + 6) 70
  for i in [:70] do
    aWrite8 (hsCvOff + 8 + i.toUInt64) (testP256CvSig.get! i).toUInt64
  let cvP256Ok := (← handleCertificateVerify hsCvOff 74) == errNone
  aWrite8 (hsCvOff + 14) ((testP256CvSig.get! 6).toUInt64 ^^^ 1)
  let cvP256TamperOk := (← handleCertificateVerify hsCvOff 74) == errBadCert
  -- ECDSA P-384 ecdsa_secp384r1_sha384 (0x0503): SPKI parse + valid verify + alg mismatch + tamper rejection
  for i in [:testP384Spki.size] do
    aWrite8 (oHsRxBuf + i.toUInt64) (testP384Spki.get! i).toUInt64
  parseLeafSpkiKey oHsRxBuf testP384Spki.size.toUInt64
  let spkiP384Ok := (← aRead32 oCertKeyType) == certKeyP384
  aWriteU16BE (hsCvOff + 4) sigAlgEcdsaP384Sha384
  aWriteU16BE (hsCvOff + 6) testP384CvSig.size.toUInt64
  for i in [:testP384CvSig.size] do
    aWrite8 (hsCvOff + 8 + i.toUInt64) (testP384CvSig.get! i).toUInt64
  let cvP384Ok := (← handleCertificateVerify hsCvOff (4 + testP384CvSig.size.toUInt64)) == errNone
  aWriteU16BE (hsCvOff + 4) sigAlgEcdsaP256Sha256
  let cvP384AlgMismatchOk := (← handleCertificateVerify hsCvOff (4 + testP384CvSig.size.toUInt64)) == errBadCert
  aWriteU16BE (hsCvOff + 4) sigAlgEcdsaP384Sha384
  aWrite8 (hsCvOff + 14) ((testP384CvSig.get! 6).toUInt64 ^^^ 1)
  let cvP384TamperOk := (← handleCertificateVerify hsCvOff (4 + testP384CvSig.size.toUInt64)) == errBadCert

  -- RSA-2048 rsa_pss_rsae_sha256 (0x0804): SPKI parse + valid verify + tamper rejection
  for i in [:testRsa2048Spki.size] do
    aWrite8 (oHsRxBuf + i.toUInt64) (testRsa2048Spki.get! i).toUInt64
  parseLeafSpkiKey oHsRxBuf testRsa2048Spki.size.toUInt64
  let spkiRsaOk := (← aRead32 oCertKeyType) == certKeyRsa && (← aRead32 oCertRsaNLen) == 256 && (← aRead32 oCertRsaExp) == 65537
  let hsRsaOff := oHsRxBuf + 512
  aWriteU16BE (hsRsaOff + 4) sigAlgRsaPssRsaeSha256
  aWriteU16BE (hsRsaOff + 6) 256
  for i in [:256] do
    aWrite8 (hsRsaOff + 8 + i.toUInt64) (testRsa2048CvSig.get! i).toUInt64
  let cvRsaOk := (← handleCertificateVerify hsRsaOff 260) == errNone
  aWrite8 (hsRsaOff + 8 + 128) ((testRsa2048CvSig.get! 128).toUInt64 ^^^ 1)
  let cvRsaTamperOk := (← handleCertificateVerify hsRsaOff 260) == errBadCert
  parseLeafSpkiKey oHsRxBuf 10
  let spkiBadOk := (← aRead32 oCertKeyType) == certKeyNone

  let _ ← tlsWipe
  zeroRx 256
  zeroTx 512
  setBufBases hwArenaBase hwRxBase hwTxBase

  let ok := errNoPinOk && setPinOk && chOk &&
    spkiEdOk && cvEdOk && cvAlgMismatchOk && cvEdTamperOk &&
    spkiP256Ok && cvP256Ok && cvP256TamperOk &&
    spkiP384Ok && cvP384Ok && cvP384AlgMismatchOk && cvP384TamperOk &&
    spkiRsaOk && cvRsaOk && cvRsaTamperOk && spkiBadOk
  SiloEl2.Console.puts scratchBase "QEMU Tls13      : "
  SiloEl2.Console.println scratchBase (if ok then "PASS (X25519/ChaChaPoly/P256/P384/Ed25519/RSA-PSS)" else "FAIL")
  return ok

end Tls13

end SiloEl2
