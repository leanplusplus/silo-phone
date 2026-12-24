# The vault's Bitcoin signer

The Winnow guest (EL1) must never hold the recovery words or a private key, and must not be able to get a
payment signed that the person did not see. So EL2 holds the words, reads the payment itself, shows it on a
screen only EL2 can draw on, takes the touch itself, and signs. Signet only: the coin type is fixed at 1.

## What it promises

1. No answer to an app contains the words, a private key, or a nonce.
2. It signs only a transaction it built itself from the fields it showed.
3. Every output that is not proved to be the wallet's own is shown, with its whole address and amount.
4. The fee shown is inputs minus outputs. The amounts of the inputs are the app's word, but BIP 341 signs over
   all of them, so a lie makes the signature worthless. It cannot make the real fee larger than shown.
5. An approval is a touch, down and up inside the button, on EL2's own screen. The guest does not run while that
   screen is up, and nothing sent over USB or the serial console counts as a touch on a real phone.
6. New words come only from a hardware random source. Without one, the vault refuses to make a wallet.
7. All key arithmetic is in `@[secret]` cells and every such function passes `lean-bincheck --strict` on the
   linked arm64 image.

## Found in the code around it, and what the signer does about it

- `Drbg` starts from the clock alone, and `random.bytes` marks it seeded even when no hardware source answered
  (`SecElem.allowSlowHwSeedRef` is off by default). Fine for a nonce's extra randomness, not for new words. So
  `Btc/Random.lean` returns bytes only from a hardware source: the firmware's SMCCC TRNG (`TRNG_RND64`) if it
  reports one, else at least eight good, distinct 48-bit reads of the ST54L, hashed together with `Drbg` output.
  Otherwise `none`, and `bitcoin.create` says why. QEMU (`isQemuVirt`, which a guest cannot set) may use a test
  source.
- `GR` streams the live display over USB. While the vault's screen is up it is refused, whatever is on it.
- `GT`, `GK`, `GS` (tap, key, scroll) come from a computer. On a real phone they never reach the vault's
  screen: while it is up they are refused. In QEMU, where there is no panel, the tap command is the touch.
- Loading another guest, switching guests, the camera, a call, or a restart command while the screen is up
  declines the request first.

## What it does not promise

- At rest the words are as safe as the rest of `SILO_NV1`: its key comes from the flash's own disk GUID, so a
  person who can read the flash can read them. That has to change before this holds real coins.

- The words are ordinary text while they are typed in the app to restore a wallet, while they are on the
  screen, and briefly while they are read from or written to storage.
- An approval has no PIN: whoever holds the unlocked phone can approve.

## Modules

| Module | Job | Imports |
|---|---|---|
| `Secp`, `SecpCt` | secp256k1 and BIP 340, from winnow-lean 0.9.46 (b1e4253), changed in `SecretNonce` and `SecretOps` so that the phone's compiler takes them and the audit is clean | |
| `SiloEl2/Btc/Keys.lean` (+ `Btc/Words.lean` list, `Btc/Sha512.lean`) | BIP 39, BIP 32, BIP 86 in secret cells | `SecpCt` |
| `SiloEl2/Btc/Tx.lean` | the request, its checks, addresses, serialization, BIP 341 sighash. Pure, no secrets | `Secp`, `SecpCt.Keys` |
| `SiloEl2/Btc/Random.lean` | bytes from a hardware source, or none | `SecElem`, `Drbg` |
| `SiloEl2/Btc/View.lean` | what can be shown and what a touch can mean | `Tx` |
| `SiloEl2/Btc/Signer.lean` | the one pending request, its state machine, storage | the above, `VaultStore`, `Drbg` |
| `SiloEl2/Btc/Screen.lean` | drawing the review and mapping a touch to a button | `View`, `Oled` |
| `SiloEl2/Btc/SelfTest.lean` | published vectors, run in the QEMU security image | all |

### `Btc/Keys.lean`

```lean
structure Account where            -- public
  key33 : ByteArray                -- compressed public key of m/86'/1'/0'
  chain : ByteArray                -- its chain code, 32 bytes
def wordsOfEntropy   : ByteArray → Option String           -- 16 bytes → 12 words, 32 → 24
def entropyOfWords   : String → Option ByteArray           -- 12 or 24 words, checksum verified; else none
def accountOf        : (entropy : ByteArray) → Option (AccountSecret × Account)   -- AccountSecret is @[secret]
def outputKey        : Account → (change : Bool) → (index : UInt32) → Option ByteArray   -- BIP 86 x-only output key, public math
def signInput        : @& AccountSecret → Account → (change : Bool) → (index : UInt32) → (sighash aux : ByteArray) → Option ByteArray
```
`signInput` derives the child, applies the Taproot tweak, signs, and verifies under `outputKey` before returning.
Ownership annotations (`@*`, `@&`) may be adjusted to what the compiler wants. No passphrase.

### `Btc/Tx.lean`

```lean
structure Input  where txid : ByteArray /- 32, as displayed (big-endian) -/; vout : UInt32; sats : UInt64; change : Bool; index : UInt32
inductive Dest   where | script (spk : ByteArray) | change (index : UInt32)
structure Output where dest : Dest; sats : UInt64
structure Request where inputs : List Input; outputs : List Output; lockTime : UInt32
structure Payment where address : String; sats : UInt64
structure Review where payments : List Payment; changeSats : UInt64; feeSats : UInt64; totalIn : UInt64; vsize : Nat; lockTime : UInt32
def check     : (keyAt : Bool → UInt32 → Option ByteArray) → Request → Except String (Plan × Review)
def sighashes : Plan → List ByteArray                       -- one 32-byte SIGHASH_DEFAULT digest per input
def finish    : Plan → (signatures : List ByteArray) → Option (ByteArray /- raw -/ × ByteArray /- txid as displayed -/)
```
Version 2, sequence `0xFFFFFFFD`, SIGHASH_DEFAULT. `check` refuses: no input or no output; more than 64 inputs or
4 payments; more than one change output; a repeated outpoint; an amount or a sum above 21 million coins; a zero
amount; outputs above inputs; a script with no standard address on signet (P2TR, P2WPKH, P2WSH, P2PKH, P2SH); a
fee above 1000 sat/vB. Also refused: a lock time of 500,000,000 or
more, which would be a date. Any other lock time than 0 is shown as the first block the payment can be in, because it
is signed and can hold a payment back for years. A payment to an address that happens to be the wallet's own is still shown as a payment.

## Calls (`HVC_CAP_CALL`, family `bitcoin`, bit 48, only for `com.btcswift.app`)

| Call | Answer |
|---|---|
| `bitcoin.info {}` | `{ok, exists, network:"signet", publicKey?, chainCode?, busy}` |
| `bitcoin.create {}` | `{ok, ticket}`; EL2 shows the new words |
| `bitcoin.import {words}` | `{ok, ticket}`; EL2 asks |
| `bitcoin.showWords {}` | `{ok, ticket}` |
| `bitcoin.erase {}` | `{ok, ticket}`; EL2 asks |
| `bitcoin.sign {inputs:[{txid,vout,sats,change,index}], outputs:[{script,sats} or {changeIndex,sats}], lockTime}` | `{ok, ticket}`, or `{ok:false, code, message}` at once if `check` refuses |
| `bitcoin.result {ticket}` | `{ok, state:"waiting" / "approved" / "declined" / "failed", tx?, txid?, message?}` |

`change` is a boolean, `txid`, `script`, `tx` are hex, the rest are numbers. One request at a time: another gets
`busy`. A ticket is a random number below 2^53 and is forgotten once its final state has been read. `busy` means that
the person is being asked: a finished request nobody read (the app was restarted) gives way to the next one. `create`, `import` need
`exists = false`; the others need `exists = true`.

The guest's step returns before EL2 shows anything. EL2 then owns the whole screen and every touch until the
person decides, two minutes pass, the screen sleeps, or the person leaves with a hardware button (all three
decline). Then EL2 runs one ordinary step of the guest, which reads the result. Touches in the first 700 ms, or
already down when the screen appeared, are ignored.

The app can read the display's memory when it runs. So the vault's screen is overwritten before any guest runs again,
whichever way it ended, and no guest on any core may run while words are in it.

Approve is offered only on the last page, and only after every earlier page has been on the screen. Text is never cut:
what does not fit goes on another page, or the request fails.

## Storage

Entropy is kept in `VaultStore` under EL2's own app id, where no app call can reach it. A wallet made by an older
build (`signet_mnemonic` in Winnow's keychain, or in the NV snapshot) is moved there on start and removed from the
app's keychain; the app can no longer read, write or list that key. The NV snapshot format does not change.
