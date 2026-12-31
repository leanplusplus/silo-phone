import Init.Data.MutByteSlice
import Secp.Sha256
import SecpCt.Sha256Words

/-! # SiloNet.Sha256Slice — Zero-Allocation Streaming FIPS 180-4 SHA-256 over `MutByteSlice`

Streams 64-byte blocks directly from DMA / staging memory via `MutByteSlice.getU32BE` and
`SecpCt.Sha256.{rounds0..rounds3, schedule}` with **zero heap allocations per block**,
allocating only a single <=128 B padding tail + 32 B digest at the end.
Shared between ARM64 EL2 (`SiloEl2.Mt7996.sha256PhysMem`) and x86_64 UEFI (`SiloX86.BlockDev`). -/

namespace SiloNet

namespace Sha256Slice

@[inline] def compressWords (h : Secp.Sha256.State)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : Secp.Sha256.State :=
  let (a, b, c, d, e, f, g, hh) :=
    SecpCt.Sha256.rounds0 h.h0 h.h1 h.h2 h.h3 h.h4 h.h5 h.h6 h.h7
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) :=
    SecpCt.Sha256.schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, hh) :=
    SecpCt.Sha256.rounds1 a b c d e f g hh
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) :=
    SecpCt.Sha256.schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, hh) :=
    SecpCt.Sha256.rounds2 a b c d e f g hh
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) :=
    SecpCt.Sha256.schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, hh) :=
    SecpCt.Sha256.rounds3 a b c d e f g hh
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  ⟨h.h0 + a, h.h1 + b, h.h2 + c, h.h3 + d, h.h4 + e, h.h5 + f, h.h6 + g, h.h7 + hh⟩

/-- Hashes `[0, s.size)` of a `MutByteSlice` with 0 heap allocations in the 64-byte block loop. -/
def hashMutSlice (s : @& MutByteSlice) : BaseIO ByteArray := do
  let total : UInt32 := s.size
  let initH := Secp.Sha256.H0
  let mut h0 : UInt32 := initH.h0
  let mut h1 : UInt32 := initH.h1
  let mut h2 : UInt32 := initH.h2
  let mut h3 : UInt32 := initH.h3
  let mut h4 : UInt32 := initH.h4
  let mut h5 : UInt32 := initH.h5
  let mut h6 : UInt32 := initH.h6
  let mut h7 : UInt32 := initH.h7
  let mut off : UInt32 := 0
  while off + 64 <= total do
    let w0  ← s.getU32BE (off + 0)
    let w1  ← s.getU32BE (off + 4)
    let w2  ← s.getU32BE (off + 8)
    let w3  ← s.getU32BE (off + 12)
    let w4  ← s.getU32BE (off + 16)
    let w5  ← s.getU32BE (off + 20)
    let w6  ← s.getU32BE (off + 24)
    let w7  ← s.getU32BE (off + 28)
    let w8  ← s.getU32BE (off + 32)
    let w9  ← s.getU32BE (off + 36)
    let w10 ← s.getU32BE (off + 40)
    let w11 ← s.getU32BE (off + 44)
    let w12 ← s.getU32BE (off + 48)
    let w13 ← s.getU32BE (off + 52)
    let w14 ← s.getU32BE (off + 56)
    let w15 ← s.getU32BE (off + 60)
    let stNext := compressWords ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    h0 := stNext.h0; h1 := stNext.h1; h2 := stNext.h2; h3 := stNext.h3
    h4 := stNext.h4; h5 := stNext.h5; h6 := stNext.h6; h7 := stNext.h7
    off := off + 64
  let mut h : Secp.Sha256.State := ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  let mut tail := ByteArray.emptyWithCapacity 128
  let mut i : UInt32 := off
  while i < total do
    tail := tail.push (← s.getU8 i)
    i := i + 1
  tail := tail.push 0x80
  while tail.size % 64 != 56 do
    tail := tail.push 0
  let bits : UInt64 := total.toUInt64 * 8
  for k in [:8] do
    let shift : UInt64 := ((7 - k) * 8).toUInt64
    tail := tail.push ((bits >>> shift) &&& 0xFF).toUInt8
  let b0 := SecpCt.Sha256.blockAt tail 0
  h := compressWords h b0.w0 b0.w1 b0.w2 b0.w3 b0.w4 b0.w5 b0.w6 b0.w7
                       b0.w8 b0.w9 b0.w10 b0.w11 b0.w12 b0.w13 b0.w14 b0.w15
  if tail.size >= 128 then
    let b1 := SecpCt.Sha256.blockAt tail 64
    h := compressWords h b1.w0 b1.w1 b1.w2 b1.w3 b1.w4 b1.w5 b1.w6 b1.w7
                         b1.w8 b1.w9 b1.w10 b1.w11 b1.w12 b1.w13 b1.w14 b1.w15
  return h.toBytes

/-- Convenience wrapper hashing `[basePa, basePa + len)` in physical/DMA memory. -/
@[inline] def hashPhysMem (basePa : UInt64) (len : UInt32) : BaseIO ByteArray :=
  hashMutSlice (MutByteSlice.fromRawAddr basePa len)

end Sha256Slice

end SiloNet
