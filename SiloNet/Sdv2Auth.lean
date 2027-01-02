/-! # SiloNet.Sdv2Auth — Pure Spec-Exact 256-Bit Keyed BLAKE3, `SDV2` Framing & `SILOEL1F` Auth

Hardware-agnostic, pure Lean 4 cryptographic integrity closure shared across:
- **ARM64 EL2 Pixel** (`SiloEl2.BootSlot` `SILOEL1F` trailing `TLV_TYPE_SIG` / `TLV_TYPE_WHIR_PROOF`)
- **ARM64 EL2 BPI-R4** (`SiloEl2.MeshTransit` `:5113` `SILO-MESH` v2 replacing FNV-1a64)
- **x86_64 UEFI Netgate 6100** (`SiloX86` / `SiloApps`)

Strict TCB boundary:
- ZERO `BaseIO`, ZERO MMIO, ZERO `unsafe`, ZERO `partial`, ZERO `extern`, ZERO `sorry`,
  ZERO `Lean.ofReduceBool`.
- Spec-exact 7-round BLAKE3-256 (standard IV, flags `CHUNK_START=1`, `CHUNK_END=2`,
  `PARENT=4`, `ROOT=8`, `KEYED_HASH=16`, full Merkle chunk stack for arbitrary input sizes). -/

namespace SiloNet

namespace Sdv2Auth

/-! ## 1. Wire Constants -/

def sdv1Magic : UInt32 := 0x31564453 -- "SDV1" LE (legacy HMAC-MD5 compat)
def sdv2Magic : UInt32 := 0x32564453 -- "SDV2" LE (256-bit keyed BLAKE3)

def sdv2HdrBodyBytes  : Nat := 20
def sdv2TagBytes      : Nat := 32
def sdv2HeaderBytes   : Nat := 52
def sdv2MaxPayload    : Nat := 1408

def siloEl1fMagic     : UInt64 := 0x46314C454F4C4953 -- "SILOEL1F" LE
def slmn1Magic        : ByteArray := "SLMN0001".toUTF8
def tlvTypeAppId      : UInt16 := 0x0001
def tlvTypeUses       : UInt16 := 0x0002
def tlvTypeSig        : UInt16 := 0x0003 -- 32-byte keyed BLAKE3-256 signature
def tlvTypeWhirProof  : UInt16 := 0x0004 -- WHIR ManifestV2 proof hook payload

/-! ## 2. Little-Endian Byte Helpers & Constant-Time Compare -/

@[inline] def rdU16Le (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 <= b.size then
    (b.get! off).toUInt16 ||| ((b.get! (off + 1)).toUInt16 <<< 8)
  else 0

@[inline] def rdU32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 <= b.size then
    (b.get! off).toUInt32 |||
    ((b.get! (off + 1)).toUInt32 <<< 8) |||
    ((b.get! (off + 2)).toUInt32 <<< 16) |||
    ((b.get! (off + 3)).toUInt32 <<< 24)
  else 0

@[inline] def rdU64Le (b : @& ByteArray) (off : Nat) : UInt64 :=
  (rdU32Le b off).toUInt64 ||| ((rdU32Le b (off + 4)).toUInt64 <<< 32)

def pushU16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v &&& 0xFF).toUInt8).push (v >>> 8).toUInt8

def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8).push
    ((v >>> 16) &&& 0xFF).toUInt8).push (v >>> 24).toUInt8

def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32Le (pushU32Le b v.toUInt32) (v >>> 32).toUInt32

def sliceRange (b : @& ByteArray) (off len : Nat) : ByteArray := Id.run do
  let stop := if off + len <= b.size then off + len else b.size
  if off >= stop then return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity (stop - off)
  for i in [off:stop] do
    out := out.push (b.get! i)
  return out

/-- Constant-time 32-byte equality comparison (no early exit on mismatch). -/
def ctEq32 (a b : @& ByteArray) : Bool := Id.run do
  if a.size != 32 || b.size != 32 then return false
  let mut diff : UInt8 := 0
  for i in [:32] do
    diff := diff ||| (a.get! i ^^^ b.get! i)
  return diff == 0

/-! ## 3. Spec-Exact 7-Round BLAKE3-256 (Arbitrary Length Merkle Tree) -/

private def b3Iv0 : UInt32 := 0x6A09E667
private def b3Iv1 : UInt32 := 0xBB67AE85
private def b3Iv2 : UInt32 := 0x3C6EF372
private def b3Iv3 : UInt32 := 0xA54FF53A
private def b3Iv4 : UInt32 := 0x510E527F
private def b3Iv5 : UInt32 := 0x9B05688C
private def b3Iv6 : UInt32 := 0x1F83D9AB
private def b3Iv7 : UInt32 := 0x5BE0CD19

def flagChunkStart : UInt32 := 1
def flagChunkEnd   : UInt32 := 2
def flagParent     : UInt32 := 4
def flagRoot       : UInt32 := 8
def flagKeyedHash  : UInt32 := 16

private structure B3Cv where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving Inhabited

private def b3IvCv : B3Cv := ⟨b3Iv0, b3Iv1, b3Iv2, b3Iv3, b3Iv4, b3Iv5, b3Iv6, b3Iv7⟩

private def keyBytesToCv (key : @& ByteArray) : B3Cv :=
  ⟨rdU32Le key 0,  rdU32Le key 4,  rdU32Le key 8,  rdU32Le key 12,
   rdU32Le key 16, rdU32Le key 20, rdU32Le key 24, rdU32Le key 28⟩

private def cvToBytes (cv : B3Cv) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 32
  let b := pushU32Le b cv.w0
  let b := pushU32Le b cv.w1
  let b := pushU32Le b cv.w2
  let b := pushU32Le b cv.w3
  let b := pushU32Le b cv.w4
  let b := pushU32Le b cv.w5
  let b := pushU32Le b cv.w6
  pushU32Le b cv.w7

@[inline] private def rotr32 (x s : UInt32) : UInt32 :=
  (x >>> s) ||| (x <<< (32 - s))

@[inline] private def b3G (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b + mx
  let d := rotr32 (d ^^^ a) 16
  let c := c + d
  let b := rotr32 (b ^^^ c) 12
  let a := a + b + my
  let d := rotr32 (d ^^^ a) 8
  let c := c + d
  let b := rotr32 (b ^^^ c) 7
  (a, b, c, d)

/-- Spec-exact 7-round BLAKE3 compression returning the first 8 chaining/root words. -/
private def b3CompressWords
    (cv : B3Cv)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : UInt32)
    (counter : UInt64) (blockLen flags : UInt32) : B3Cv :=
  let s0 := cv.w0; let s1 := cv.w1; let s2 := cv.w2; let s3 := cv.w3
  let s4 := cv.w4; let s5 := cv.w5; let s6 := cv.w6; let s7 := cv.w7
  let s8 := b3Iv0; let s9 := b3Iv1; let s10 := b3Iv2; let s11 := b3Iv3
  let s12 := counter.toUInt32; let s13 := (counter >>> 32).toUInt32
  let s14 := blockLen; let s15 := flags
  -- Round 0
  let (s0, s4, s8, s12)  := b3G s0 s4 s8 s12 m0 m1
  let (s1, s5, s9, s13)  := b3G s1 s5 s9 s13 m2 m3
  let (s2, s6, s10, s14) := b3G s2 s6 s10 s14 m4 m5
  let (s3, s7, s11, s15) := b3G s3 s7 s11 s15 m6 m7
  let (s0, s5, s10, s15) := b3G s0 s5 s10 s15 m8 m9
  let (s1, s6, s11, s12) := b3G s1 s6 s11 s12 m10 m11
  let (s2, s7, s8, s13)  := b3G s2 s7 s8 s13 m12 m13
  let (s3, s4, s9, s14)  := b3G s3 s4 s9 s14 m14 m15
  -- Round 1: [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]
  let (s0, s4, s8, s12)  := b3G s0 s4 s8 s12 m2 m6
  let (s1, s5, s9, s13)  := b3G s1 s5 s9 s13 m3 m10
  let (s2, s6, s10, s14) := b3G s2 s6 s10 s14 m7 m0
  let (s3, s7, s11, s15) := b3G s3 s7 s11 s15 m4 m13
  let (s0, s5, s10, s15) := b3G s0 s5 s10 s15 m1 m11
  let (s1, s6, s11, s12) := b3G s1 s6 s11 s12 m12 m5
  let (s2, s7, s8, s13)  := b3G s2 s7 s8 s13 m9 m14
  let (s3, s4, s9, s14)  := b3G s3 s4 s9 s14 m15 m8
  -- Round 2: [3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1]
  let (s0, s4, s8, s12)  := b3G s0 s4 s8 s12 m3 m4
  let (s1, s5, s9, s13)  := b3G s1 s5 s9 s13 m10 m12
  let (s2, s6, s10, s14) := b3G s2 s6 s10 s14 m13 m2
  let (s3, s7, s11, s15) := b3G s3 s7 s11 s15 m7 m14
  let (s0, s5, s10, s15) := b3G s0 s5 s10 s15 m6 m5
  let (s1, s6, s11, s12) := b3G s1 s6 s11 s12 m9 m0
  let (s2, s7, s8, s13)  := b3G s2 s7 s8 s13 m11 m15
  let (s3, s4, s9, s14)  := b3G s3 s4 s9 s14 m8 m1
  -- Round 3: [10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6]
  let (s0, s4, s8, s12)  := b3G s0 s4 s8 s12 m10 m7
  let (s1, s5, s9, s13)  := b3G s1 s5 s9 s13 m12 m9
  let (s2, s6, s10, s14) := b3G s2 s6 s10 s14 m14 m3
  let (s3, s7, s11, s15) := b3G s3 s7 s11 s15 m13 m15
  let (s0, s5, s10, s15) := b3G s0 s5 s10 s15 m4 m0
  let (s1, s6, s11, s12) := b3G s1 s6 s11 s12 m11 m2
  let (s2, s7, s8, s13)  := b3G s2 s7 s8 s13 m5 m8
  let (s3, s4, s9, s14)  := b3G s3 s4 s9 s14 m1 m6
  -- Round 4: [12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4]
  let (s0, s4, s8, s12)  := b3G s0 s4 s8 s12 m12 m13
  let (s1, s5, s9, s13)  := b3G s1 s5 s9 s13 m9 m11
  let (s2, s6, s10, s14) := b3G s2 s6 s10 s14 m15 m10
  let (s3, s7, s11, s15) := b3G s3 s7 s11 s15 m14 m8
  let (s0, s5, s10, s15) := b3G s0 s5 s10 s15 m7 m2
  let (s1, s6, s11, s12) := b3G s1 s6 s11 s12 m5 m3
  let (s2, s7, s8, s13)  := b3G s2 s7 s8 s13 m0 m1
  let (s3, s4, s9, s14)  := b3G s3 s4 s9 s14 m6 m4
  -- Round 5: [9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7]
  let (s0, s4, s8, s12)  := b3G s0 s4 s8 s12 m9 m14
  let (s1, s5, s9, s13)  := b3G s1 s5 s9 s13 m11 m5
  let (s2, s6, s10, s14) := b3G s2 s6 s10 s14 m8 m12
  let (s3, s7, s11, s15) := b3G s3 s7 s11 s15 m15 m1
  let (s0, s5, s10, s15) := b3G s0 s5 s10 s15 m13 m3
  let (s1, s6, s11, s12) := b3G s1 s6 s11 s12 m0 m10
  let (s2, s7, s8, s13)  := b3G s2 s7 s8 s13 m2 m6
  let (s3, s4, s9, s14)  := b3G s3 s4 s9 s14 m4 m7
  -- Round 6: [11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13]
  let (s0, s4, s8, s12)  := b3G s0 s4 s8 s12 m11 m15
  let (s1, s5, s9, s13)  := b3G s1 s5 s9 s13 m5 m0
  let (s2, s6, s10, s14) := b3G s2 s6 s10 s14 m1 m9
  let (s3, s7, s11, s15) := b3G s3 s7 s11 s15 m8 m6
  let (s0, s5, s10, s15) := b3G s0 s5 s10 s15 m14 m10
  let (s1, s6, s11, s12) := b3G s1 s6 s11 s12 m2 m12
  let (s2, s7, s8, s13)  := b3G s2 s7 s8 s13 m3 m4
  let (s3, s4, s9, s14)  := b3G s3 s4 s9 s14 m7 m13
  ⟨s0 ^^^ s8, s1 ^^^ s9, s2 ^^^ s10, s3 ^^^ s11,
   s4 ^^^ s12, s5 ^^^ s13, s6 ^^^ s14, s7 ^^^ s15⟩

@[inline] private def rdWordPadded (ba : @& ByteArray) (off stop : Nat) : UInt32 :=
  let b0 := if off < stop then (ba.get! off).toUInt32 else 0
  let b1 := if off + 1 < stop then (ba.get! (off + 1)).toUInt32 else 0
  let b2 := if off + 2 < stop then (ba.get! (off + 2)).toUInt32 else 0
  let b3 := if off + 3 < stop then (ba.get! (off + 3)).toUInt32 else 0
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def compressBlockAt (cv : B3Cv) (ba : @& ByteArray) (off blkLen : Nat)
    (counter : UInt64) (flags : UInt32) : B3Cv :=
  let stop := if off + blkLen <= ba.size then off + blkLen else ba.size
  let actualLen : UInt32 := (if stop > off then stop - off else 0).toUInt32
  b3CompressWords cv
    (rdWordPadded ba (off + 0)  stop) (rdWordPadded ba (off + 4)  stop)
    (rdWordPadded ba (off + 8)  stop) (rdWordPadded ba (off + 12) stop)
    (rdWordPadded ba (off + 16) stop) (rdWordPadded ba (off + 20) stop)
    (rdWordPadded ba (off + 24) stop) (rdWordPadded ba (off + 28) stop)
    (rdWordPadded ba (off + 32) stop) (rdWordPadded ba (off + 36) stop)
    (rdWordPadded ba (off + 40) stop) (rdWordPadded ba (off + 44) stop)
    (rdWordPadded ba (off + 48) stop) (rdWordPadded ba (off + 52) stop)
    (rdWordPadded ba (off + 56) stop) (rdWordPadded ba (off + 60) stop)
    counter actualLen flags

private def compressParent (baseCv leftCv rightCv : B3Cv) (baseFlags extraFlags : UInt32) : B3Cv :=
  b3CompressWords baseCv
    leftCv.w0 leftCv.w1 leftCv.w2 leftCv.w3 leftCv.w4 leftCv.w5 leftCv.w6 leftCv.w7
    rightCv.w0 rightCv.w1 rightCv.w2 rightCv.w3 rightCv.w4 rightCv.w5 rightCv.w6 rightCv.w7
    0 64 (baseFlags ||| flagParent ||| extraFlags)

/-- Hash one BLAKE3 chunk (`<= 1024` B) starting at `chunkOff`, returning its output CV. -/
private def hashChunk (baseCv : B3Cv) (baseFlags : UInt32) (ba : @& ByteArray)
    (chunkOff chunkLen : Nat) (chunkIdx : UInt64) (isSingleRoot : Bool) : B3Cv := Id.run do
  if chunkLen == 0 then
    let fl := baseFlags ||| flagChunkStart ||| flagChunkEnd ||| (if isSingleRoot then flagRoot else 0)
    return b3CompressWords baseCv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 chunkIdx 0 fl
  let numBlks := (chunkLen + 63) / 64
  let mut cv := baseCv
  for bi in [:numBlks] do
    let blkOff := chunkOff + bi * 64
    let blkLen := if (bi + 1) * 64 <= chunkLen then 64 else chunkLen - bi * 64
    let mut fl := baseFlags
    if bi == 0 then fl := fl ||| flagChunkStart
    if bi + 1 == numBlks then
      fl := fl ||| flagChunkEnd
      if isSingleRoot then fl := fl ||| flagRoot
    cv := compressBlockAt cv ba blkOff blkLen chunkIdx fl
  return cv

private def blake3Core (baseCv : B3Cv) (baseFlags : UInt32) (data : @& ByteArray) : ByteArray := Id.run do
  if data.size <= 1024 then
    return cvToBytes (hashChunk baseCv baseFlags data 0 data.size 0 true)
  -- Multi-chunk BLAKE3 Merkle tree (exact iterative fixed-depth stack, zero recursion / pop)
  let numChunks := (data.size + 1023) / 1024
  let mut stack : Array B3Cv := Array.replicate 32 b3IvCv
  let mut sp : Nat := 0
  for ci in [:numChunks] do
    let cOff := ci * 1024
    let cLen := if cOff + 1024 <= data.size then 1024 else data.size - cOff
    let isLast := ci + 1 == numChunks
    if isLast then
      -- Final chunk: compress its blocks, then fold remaining stack with ROOT only on outermost parent
      let numBlks := (cLen + 63) / 64
      let mut cv := baseCv
      let lastBlkIdx := numBlks - 1
      for bi in [:lastBlkIdx] do
        let blkOff := cOff + bi * 64
        let fl := baseFlags ||| (if bi == 0 then flagChunkStart else 0)
        cv := compressBlockAt cv data blkOff 64 ci.toUInt64 fl
      let lbOff := cOff + lastBlkIdx * 64
      let lbLen := cLen - lastBlkIdx * 64
      let lbFl := baseFlags ||| (if lastBlkIdx == 0 then flagChunkStart else 0) ||| flagChunkEnd
      if sp == 0 then
        return cvToBytes (compressBlockAt cv data lbOff lbLen ci.toUInt64 (lbFl ||| flagRoot))
      let mut cur := compressBlockAt cv data lbOff lbLen ci.toUInt64 lbFl
      for k in [:sp] do
        let leftCv := stack[sp - 1 - k]!
        let extra := if k + 1 == sp then flagRoot else 0
        cur := compressParent baseCv leftCv cur baseFlags extra
      return cvToBytes cur
    else
      let mut newCv := hashChunk baseCv baseFlags data cOff cLen ci.toUInt64 false
      let mut total := ci + 1
      for _ in [:64] do
        if (total &&& 1) == 0 && sp > 0 then
          sp := sp - 1
          let leftCv := stack[sp]!
          newCv := compressParent baseCv leftCv newCv baseFlags 0
          total := total >>> 1
        else
          break
      if sp < stack.size then
        stack := stack.set! sp newCv
        sp := sp + 1
  return cvToBytes b3IvCv

/-- Spec-exact unkeyed BLAKE3-256 digest (32 bytes). -/
def blake3Hash256 (data : @& ByteArray) : ByteArray :=
  blake3Core b3IvCv 0 data

/-- Spec-exact keyed BLAKE3-256 MAC (32 bytes; requires a 32-byte key). -/
def blake3KeyedHash256 (key32 data : @& ByteArray) : ByteArray :=
  if key32.size != 32 then ByteArray.empty
  else blake3Core (keyBytesToCv key32) flagKeyedHash data

/-- Domain-separated expansion of a legacy 64-bit `devKey` into a 32-byte BLAKE3 key. -/
def deriveKey32FromU64 (domainTag : String) (devKey : UInt64) : ByteArray :=
  let inp := pushU64Le (pushU64Le domainTag.toUTF8 devKey) (devKey ^^^ 0xA5A55A5AF0F00F0F)
  blake3Hash256 inp

/-! ## 4. `SDV2` Packet Framing (Alongside `SDV1` Compat) -/

structure Sdv2Packet where
  cmd     : UInt8
  flags   : UInt8
  seq     : UInt32
  arg0    : UInt32
  arg1    : UInt32
  payload : ByteArray
  tag32   : ByteArray
  deriving Inhabited

inductive FrameKind where
  | v2 (pkt : Sdv2Packet)
  | v1Compat (hdr20 : ByteArray) (payload : ByteArray) (auth8 : UInt64)
  | invalid
  deriving Inhabited

/-- Pack a 256-bit keyed BLAKE3 `SDV2` frame (`52 + payload.size` bytes). -/
def packSdv2 (key32 : @& ByteArray) (cmd flags : UInt8) (seq arg0 arg1 : UInt32)
    (payload : @& ByteArray) : Option ByteArray :=
  if key32.size != 32 || payload.size > sdv2MaxPayload then none
  else
    let hdr20 :=
      pushU32Le ByteArray.empty sdv2Magic
        |>.push cmd
        |>.push flags
        |> (fun b => pushU16Le b payload.size.toUInt16)
        |> (fun b => pushU32Le b seq)
        |> (fun b => pushU32Le b arg0)
        |> (fun b => pushU32Le b arg1)
    let tag32 := blake3KeyedHash256 key32 (hdr20 ++ payload)
    some (hdr20 ++ tag32 ++ payload)

/-- Verify constant-time 256-bit keyed BLAKE3 tag and unpack an `SDV2` frame. -/
def unpackSdv2 (key32 : @& ByteArray) (pkt : @& ByteArray) : Option Sdv2Packet :=
  if key32.size != 32 then none
  else if pkt.size < sdv2HeaderBytes then none
  else if rdU32Le pkt 0 != sdv2Magic then none
  else
    let payLen := (rdU16Le pkt 6).toNat
    if payLen > sdv2MaxPayload || pkt.size != sdv2HeaderBytes + payLen then none
    else
      let hdr20   := sliceRange pkt 0 sdv2HdrBodyBytes
      let gotTag  := sliceRange pkt sdv2HdrBodyBytes sdv2TagBytes
      let payload := sliceRange pkt sdv2HeaderBytes payLen
      let expTag  := blake3KeyedHash256 key32 (hdr20 ++ payload)
      if !ctEq32 gotTag expTag then none
      else
        some {
          cmd     := pkt.get! 4
          flags   := pkt.get! 5
          seq     := rdU32Le pkt 8
          arg0    := rdU32Le pkt 12
          arg1    := rdU32Le pkt 16
          payload := payload
          tag32   := gotTag
        }

/-- Classify an incoming UDP/5111 frame as authenticated `SDV2`, legacy `SDV1` compat, or invalid. -/
def classifyFrame (key32 : @& ByteArray) (pkt : @& ByteArray) (allowV1Compat : Bool := true) : FrameKind :=
  if pkt.size < 4 then .invalid
  else
    let m := rdU32Le pkt 0
    if m == sdv2Magic then
      match unpackSdv2 key32 pkt with
      | some p => .v2 p
      | none   => .invalid
    else if allowV1Compat && m == sdv1Magic && pkt.size >= 28 then
      let payLen := (rdU16Le pkt 6).toNat
      if payLen <= sdv2MaxPayload && pkt.size == 28 + payLen then
        .v1Compat (sliceRange pkt 0 20) (sliceRange pkt 28 payLen) (rdU64Le pkt 20)
      else .invalid
    else .invalid

/-- Strict sequence monotonicity guard for authenticated `SDV2` packets. -/
@[inline] def isSdv2ReplaySafe (lastSeq nextSeq : UInt32) : Bool :=
  nextSeq > lastSeq

/-! ## 5. `SILOEL1F` Trailing `TLV_TYPE_SIG` (`0x0003`) & `TLV_TYPE_WHIR_PROOF` (`0x0004`) -/

structure El1fTrailingAuth where
  sig32?     : Option ByteArray := none
  sigOff     : Nat := 0          -- offset inside `payload` where `TLV_TYPE_SIG` record starts
  whirProof? : Option ByteArray := none
  hasSlmn1   : Bool := false
  deriving Inhabited

/-- Parse trailing `TLV_TYPE_SIG` (`0x0003`) and `TLV_TYPE_WHIR_PROOF` (`0x0004`) records
    from a `SLMN0001` manifest appended inside a `SILOEL1F` payload. -/
def parseManifestTrailingAuth (payload : @& ByteArray) (manOff manLen : Nat) : Option El1fTrailingAuth := Id.run do
  if manLen == 0 then return some {}
  if manLen < 32 || manOff + manLen > payload.size then return none
  let mag := sliceRange payload manOff 8
  if mag != slmn1Magic then return none
  let tlvCnt := (rdU16Le payload (manOff + 30)).toNat
  let mut off := manOff + 32
  let manEnd := manOff + manLen
  let mut sig32? : Option ByteArray := none
  let mut sigOff : Nat := 0
  let mut whir?  : Option ByteArray := none
  for _ in [:tlvCnt] do
    if off + 4 > manEnd then return none
    let ty  := rdU16Le payload off
    let len := (rdU16Le payload (off + 2)).toNat
    if off + 4 + len > manEnd then return none
    let val := sliceRange payload (off + 4) len
    if ty == tlvTypeSig then
      if len != 32 || sig32?.isSome then return none
      sig32? := some val
      sigOff := off
    else if ty == tlvTypeWhirProof then
      if whir?.isSome then return none
      whir? := some val
    off := off + 4 + len
  if off != manEnd then return none
  return some { sig32? := sig32?, sigOff := sigOff, whirProof? := whir?, hasSlmn1 := true }

/-- Verify a `SILOEL1F` image's trailing keyed BLAKE3-256 `TLV_TYPE_SIG` record (if present or required).
    The signature covers `payload[0 .. sigOff)` — i.e. the raw EL1 binary plus the manifest header and
    all preceding TLV records (`APP_ID`, `USES`, etc.). -/
def verifyEl1fTrailingSig (key32 : @& ByteArray) (img : @& ByteArray)
    (requireSig : Bool := false) : Option El1fTrailingAuth :=
  if img.size < 64 then none
  else if rdU64Le img 0 != siloEl1fMagic then none
  else
    let plen := (rdU64Le img 8).toNat
    if plen == 0 || 64 + plen != img.size then none
    else
      let manOff := (rdU32Le img 32).toNat
      let manLen := (rdU32Le img 36).toNat
      let payload := sliceRange img 64 plen
      match parseManifestTrailingAuth payload manOff manLen with
      | none => none
      | some auth =>
        match auth.sig32? with
        | none =>
          if requireSig then none else some auth
        | some gotSig =>
          if key32.size != 32 then none
          else
            -- Signature must be computed over everything before `TLV_TYPE_SIG`
            let signedBytes := sliceRange payload 0 auth.sigOff
            let expSig := blake3KeyedHash256 key32 signedBytes
            if ctEq32 gotSig expSig then some auth else none

/-! ## 6. Machine-Checked Security Theorems (0 `sorry`, 0 `Lean.ofReduceBool`) -/

theorem sdv2_header_bytes_eq : sdv2HeaderBytes = 52 := rfl

theorem sdv2_magic_ne_sdv1 : sdv2Magic ≠ sdv1Magic := by decide

theorem tlv_type_sig_val : tlvTypeSig = 0x0003 := rfl

theorem tlv_type_whir_proof_val : tlvTypeWhirProof = 0x0004 := rfl

theorem unpackSdv2_rejects_short (key32 pkt : ByteArray) (h : pkt.size < sdv2HeaderBytes) :
    unpackSdv2 key32 pkt = none := by
  unfold unpackSdv2
  by_cases hk : key32.size != 32
  · simp [hk]
  · simp [hk, h]

theorem unpackSdv2_rejects_bad_magic (key32 pkt : ByteArray) (h : rdU32Le pkt 0 ≠ sdv2Magic) :
    unpackSdv2 key32 pkt = none := by
  unfold unpackSdv2
  by_cases hk : key32.size != 32
  · simp [hk]
  · by_cases hs : pkt.size < sdv2HeaderBytes
    · simp [hk, hs]
    · simp [hk, hs, h]

theorem unpackSdv2_rejects_overlong (key32 pkt : ByteArray) (h : (rdU16Le pkt 6).toNat > sdv2MaxPayload) :
    unpackSdv2 key32 pkt = none := by
  unfold unpackSdv2
  by_cases hk : key32.size != 32
  · simp [hk]
  · by_cases hs : pkt.size < sdv2HeaderBytes
    · simp [hk, hs]
    · by_cases hm : rdU32Le pkt 0 != sdv2Magic
      · simp [hk, hs, hm]
      · simp [hk, hs, hm, h]

theorem classifyFrame_empty_invalid (key32 : ByteArray) (allowV1 : Bool) :
    classifyFrame key32 ByteArray.empty allowV1 = .invalid := by
  unfold classifyFrame
  have h0 : ByteArray.empty.size = 0 := by rfl
  simp [h0]

/-! ## 7. Deterministic Self-Test (Official BLAKE3 KATs + SDV2 + SILOEL1F Auth) -/

private def hexNib (n : UInt8) : Char :=
  let v := (n &&& 0x0F).toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

def bytesToHex (b : @& ByteArray) : String := Id.run do
  let mut cs : List Char := []
  for i in [:b.size] do
    let x := b.get! i
    cs := cs ++ [hexNib (x >>> 4), hexNib x]
  return String.ofList cs

def selfTest : Bool := Id.run do
  -- 1. Official BLAKE3-256 KATs (empty, "abc", 1025 B multi-chunk, keyed "abc", keyed 1025 B)
  let kEmpty := bytesToHex (blake3Hash256 ByteArray.empty) ==
    "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
  let kAbc := bytesToHex (blake3Hash256 "abc".toUTF8) ==
    "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
  let mut b1025 := ByteArray.emptyWithCapacity 1025
  for i in [:1025] do
    b1025 := b1025.push (i % 251).toUInt8
  let k1025 := bytesToHex (blake3Hash256 b1025) ==
    "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"
  let mut key32 := ByteArray.emptyWithCapacity 32
  for i in [:32] do
    key32 := key32.push i.toUInt8
  let kKeyedAbc := bytesToHex (blake3KeyedHash256 key32 "abc".toUTF8) ==
    "6da54495d8152f2bcba87bd7282df70901cdb66b4448ed5f4c7bd2852b8b5532"
  let kKeyed1025 := bytesToHex (blake3KeyedHash256 key32 b1025) ==
    "82223147a9b804a0c3f9a921b8d8aee250d1a51bb76be72152e6d5e8f27349b3"
  let katOk := kEmpty && kAbc && k1025 && kKeyedAbc && kKeyed1025

  -- 2. SDV2 roundtrip + tamper + wrong-key + v1 compat + replay check
  let payload := "SILO-SDV2-BLAKE3-PAYLOAD".toUTF8
  let some pkt := packSdv2 key32 0x05 0x01 42 0x1122 0x3344 payload | return false
  let rtOk := match unpackSdv2 key32 pkt with
    | some p => p.cmd == 0x05 && p.flags == 0x01 && p.seq == 42 && p.arg0 == 0x1122 && p.arg1 == 0x3344 && p.payload == payload
    | none => false
  let badBody := pkt.set! (sdv2HeaderBytes + 2) ((pkt.get! (sdv2HeaderBytes + 2)) ^^^ 0x01)
  let badTag  := pkt.set! (sdv2HdrBodyBytes + 3) ((pkt.get! (sdv2HdrBodyBytes + 3)) ^^^ 0x80)
  let wrongKey := key32.set! 0 ((key32.get! 0) ^^^ 0xFF)
  let tamperOk :=
    (unpackSdv2 key32 badBody).isNone &&
    (unpackSdv2 key32 badTag).isNone &&
    (unpackSdv2 wrongKey pkt).isNone &&
    isSdv2ReplaySafe 41 42 &&
    !isSdv2ReplaySafe 42 42 &&
    !isSdv2ReplaySafe 42 41
  -- Synthetic SDV1 compat frame (28 B header + 4 B payload)
  let v1Pkt := pushU32Le ByteArray.empty sdv1Magic
    |>.push 0x01 |>.push 0x00
    |> (fun b => pushU16Le b 4)
    |> (fun b => pushU32Le b 7)
    |> (fun b => pushU32Le b 0)
    |> (fun b => pushU32Le b 0)
    |> (fun b => pushU64Le b 0x0102030405060708)
    |> (fun b => b ++ ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD])
  let compatOk :=
    (match classifyFrame key32 pkt true with | .v2 _ => true | _ => false) &&
    (match classifyFrame key32 v1Pkt true with | .v1Compat _ _ _ => true | _ => false) &&
    (match classifyFrame key32 v1Pkt false with | .invalid => true | _ => false)

  -- 3. SILOEL1F trailing TLV_TYPE_SIG + TLV_TYPE_WHIR_PROOF positive + tamper check
  let el1Bin := ByteArray.mk #[0x14, 0x00, 0x00, 0x00, 0xDE, 0xAD, 0xBE, 0xEF]
  let appId := "silo.net.dns".toUTF8
  let whirHook := ByteArray.mk #[0x57, 0x48, 0x49, 0x52, 0x01, 0x02, 0x03, 0x04]
  let appTlv := pushU16Le (pushU16Le ByteArray.empty tlvTypeAppId) appId.size.toUInt16 ++ appId
  let whirTlv := pushU16Le (pushU16Le ByteArray.empty tlvTypeWhirProof) whirHook.size.toUInt16 ++ whirHook
  let totalManLen := 32 + appTlv.size + whirTlv.size + (4 + 32)
  let manHdr :=
    slmn1Magic ++
    pushU32Le ByteArray.empty 1 ++
    pushU32Le ByteArray.empty totalManLen.toUInt32 ++
    pushU64Le ByteArray.empty 0 ++
    pushU32Le ByteArray.empty 0 ++
    pushU16Le ByteArray.empty appId.size.toUInt16 ++
    pushU16Le ByteArray.empty 3 -- APP_ID, WHIR_PROOF, SIG
  let preSig := el1Bin ++ manHdr ++ appTlv ++ whirTlv
  let sig32 := blake3KeyedHash256 key32 preSig
  let sigTlv := pushU16Le (pushU16Le ByteArray.empty tlvTypeSig) 32 ++ sig32
  let fullPay := preSig ++ sigTlv
  let imgHdr :=
    pushU64Le ByteArray.empty siloEl1fMagic ++
    pushU64Le ByteArray.empty fullPay.size.toUInt64 ++
    pushU64Le ByteArray.empty 0 ++
    pushU64Le ByteArray.empty 0 ++
    pushU32Le ByteArray.empty el1Bin.size.toUInt32 ++
    pushU32Le ByteArray.empty totalManLen.toUInt32 ++
    ByteArray.mk (Array.replicate 24 0)
  let img := imgHdr ++ fullPay
  let el1fPos := match verifyEl1fTrailingSig key32 img true with
    | some a => a.hasSlmn1 && a.sig32? == some sig32 && a.whirProof? == some whirHook
    | none => false
  let badImg := img.set! 64 ((img.get! 64) ^^^ 0x01)
  let el1fNeg := (verifyEl1fTrailingSig key32 badImg true).isNone &&
                 (verifyEl1fTrailingSig wrongKey img true).isNone

  return katOk && rtOk && tamperOk && compatOk && el1fPos && el1fNeg

end Sdv2Auth

end SiloNet
