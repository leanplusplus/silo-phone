import SiloNet.Packet
import Secp.Sha256
import SecpCt.Keys

/-! # SiloNet.Bip340Auth — Pure BIP-340 Schnorr Challenge-Response Auth (`:5112`)

Hardware-agnostic wire-protocol helpers shared between BPI-R4 (`SiloEl2.BpiRemote`),
Netgate 6100 (`SiloX86.NetControl`), and future Pixel / modem remote control planes.
Callers supply a 64-bit hardware entropy/counter sample (`Hal.cntpct` or `rdtsc`). -/

namespace SiloNet

namespace Bip340Auth

open SiloNet.Packet

/-- Standard Silo authenticated remote-control TCP port (`:5112`). -/
def mgmtPort : UInt16 := 5112

/-- 8-byte wire banner preceding the 32-byte Schnorr challenge. -/
def challengePrefix : ByteArray := "SILOAUTH".toUTF8

/-- Provisioned 32-byte x-only BIP-340 admin public key (`~/.config/silo/bpi-r4.key`). -/
def adminPubkey : ByteArray :=
  ByteArray.mk #[
    0x89, 0x20, 0xB7, 0x26, 0x50, 0x76, 0xDB, 0x0C,
    0xB1, 0xA0, 0xA6, 0x99, 0xE5, 0xB1, 0x68, 0x71,
    0x47, 0x9B, 0x95, 0xCF, 0xA9, 0xFD, 0xB2, 0xA1,
    0x31, 0x4B, 0x17, 0x1F, 0x7E, 0x81, 0x11, 0xE7
  ]

/-- Derives a 32-byte SHA-256 auth challenge from caller-supplied 64-bit entropy + peer tuple. -/
def deriveChallenge (entropy64 : UInt64) (peerIp : UInt32) (peerPort : UInt16) (seq : UInt32) : ByteArray := Id.run do
  let mut seed := ByteArray.emptyWithCapacity 24
  seed := push32Be seed (entropy64 >>> 32).toUInt32
  seed := push32Be seed (entropy64 &&& 0xFFFFFFFF).toUInt32
  seed := push32Be seed peerIp
  seed := push16Be seed peerPort
  seed := push32Be seed seq
  return Secp.Sha256.hash seed

/-- Builds the 40-byte `"SILOAUTH" || challenge[32]` TCP hello banner. -/
def buildHelloBanner (challenge : @& ByteArray) : ByteArray :=
  appendBytes challengePrefix challenge

/-- Verifies a 64-byte BIP-340 Schnorr signature over a 32-byte challenge. -/
def verifyChallenge (sig challenge : @& ByteArray) (pubkey : @& ByteArray := adminPubkey) : Bool :=
  sig.size == 64 && challenge.size == 32 && SecpCt.verify sig challenge pubkey

/-- Verifies a 64-byte BIP-340 Schnorr signature over a 32-byte SHA-256 digest (e.g. OTA image). -/
def verifyDigest (sig digest : @& ByteArray) (pubkey : @& ByteArray := adminPubkey) : Bool :=
  sig.size == 64 && digest.size == 32 && SecpCt.verify sig digest pubkey

/-- Pure self-test: challenge derivation, banner layout, and BIP-340 sign/verify/bit-flip rejection. -/
def selfTest : Bool := Id.run do
  let ch := deriveChallenge 0x0123456789ABCDEF 0xC0A80265 54321 1
  let banner := buildHelloBanner ch
  let bannerOk := ch.size == 32 && banner.size == 40 &&
    bytesEq (sliceBytes banner 0 8) challengePrefix &&
    bytesEq (sliceBytes banner 8 32) ch
  let testSk := Secp.Sha256.hash "silo-net-bip340-test-sk".toUTF8
  let testPk := match (SecpCt.scalar? testSk).bind (fun d => (SecpCt.publicPoint d).map SecpCt.Affine.xBytes) with
    | some pk => pk
    | none => ByteArray.empty
  let aux := Secp.Sha256.hash "silo-net-aux".toUTF8
  let authOk := match SecpCt.signVerified testSk ch aux with
    | some sig =>
      let good := verifyChallenge sig ch testPk
      let badSig := Id.run do
        let mut b := ByteArray.emptyWithCapacity 64
        for i in [:64] do
          b := b.push (if i == 0 then byteAt sig 0 ^^^ 0x01 else byteAt sig i)
        return b
      let bad := verifyChallenge badSig ch testPk
      good && !bad
    | none => false
  return bannerOk && authOk

end Bip340Auth

end SiloNet
