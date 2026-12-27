# The vault's Bitcoin signer

The Winnow guest (EL1) must never hold the recovery words or a private key, and must not be able to get a
payment signed that the person did not see. So EL2 holds the words, reads the payment itself, shows it on a
screen only EL2 can draw on, takes the touch itself, and signs. Signet only: the coin type is fixed at 1.

It is in the image that boots, and the Winnow app has no other way to a wallet. All of this has run in QEMU only, not
yet on a phone.

## What it promises

1. No answer to an app contains the words, a private key, or a nonce.
2. It signs only a transaction it built itself from the fields it showed.
3. Every output that is not proved to be the wallet's own is shown, with its whole address and amount.
4. The fee shown is inputs minus outputs. The amounts of the inputs are the app's word, but BIP 341 signs over
   all of them, so a lie makes the signature worthless. It cannot make the real fee larger than shown.
5. An approval is a touch, down and up inside the button, on EL2's own screen. The guest does not run while that
   screen is up, the other guests are shut out of it, and nothing sent over USB or the serial console counts as a touch on a real phone.
6. New words come only from a hardware random source. Without one, the vault refuses to make a wallet.
7. All key arithmetic is in `@[secret]` cells and every such function passes `lean-bincheck --strict` on the
   linked arm64 image.

## What had to change around it

- **Random numbers.** `Drbg` starts from the clock, and nothing tells when a better seed has failed. That will do for a
  nonce's extra randomness, not for new words. So `Btc/Random.lean` takes bytes only from the firmware's SMCCC TRNG, or
  else from at least eight good, distinct 48-bit reads of the ST54L, hashed together with `Drbg` output. Otherwise
  `bitcoin.create` fails and says why. QEMU (`isQemuVirt`, which a guest cannot set) uses a test source.
- **Who asks.** The network guest had the app's request rings mapped, and EL2 did not look at who called. It could have
  posted `bitcoin.*` as Winnow and read the words of a `bitcoin.import`. Now the app's two rings are mapped for VMID 0
  alone, the network guest has a pair of its own, and EL2 picks the pair, and the manifest, by the VMID that called.
  `bitcoin.*` needs Winnow's id and VMID 0.
- **Reading through EL2.** `HVC_CONSOLE_WRITE` and `HVC_BLK_READ` copied from and to memory the caller could not touch
  itself. The first now prints only what the caller has mapped; the second cannot write below 0x180000 of the shared
  window, where the rings are.

- **The app's memory.** The table that EL2 gives the processor for the app was made from an old layout, and had 62 MiB in
  it that are not the app's. Now `Hal.arenaBase` and the four constants after it are the only definition of the layout,
  and the app has its own 64 MiB, the 2 MiB it shares with EL2, and no other page.
- **The cable before the PIN.** The console took every command while the phone was locked, `GF` too, which wrote an app
  into the memory where the launcher was waiting. Now it takes only `N` (the state), `GU` (the PIN), and `X` and
  `GD` 1 (panic). Anything else is refused. What follows it is thrown away, a little on each turn, so that the PIN can
  be typed on the glass meanwhile. When nothing has come for half a second, the console says `ERR locked: enter the PIN
  first` and takes the next command. An upload that pauses for longer than that is read as commands from there on.

`GuestProbe.lean` is a hostile service guest that tries all of this in QEMU.

## What it does not promise

- At rest the words are as safe as the rest of `SILO_NV2`: its key comes from the storage PIN (4 to 12 digits, at
  most 6 on the touch screen) and the flash's disk GUID, by 4096 rounds of PBKDF2. A person who can read the flash
  can try every short PIN on a computer. That has to change before this holds real coins.
- Without a storage PIN (none set, or skipped at boot) nothing is saved, and the words are gone at the next restart.
  So `bitcoin.create` and `bitcoin.import` refuse and ask the person to set a PIN first.
- The words are ordinary text while they are typed in the app to restore a wallet, while they are on the
  screen, and briefly while they are read from or written to storage.
- An approval asks for no PIN. The storage PIN is asked once, at boot: whoever holds the phone after that can approve.
- **Whoever has a cable to the running phone, or the phone with its unlocked bootloader, can replace the vault itself.**
  The console command `GO` writes a new EL2 into `boot_b` and restarts. It checks the image's header and a hash that
  the same sender gives, but no signature, no PIN and no touch. It is refused only while the phone is locked, while the
  vault's screen is up, or when the flash does not say that slot A, the way back, is good.
  Fastboot does the same to a phone that is off. The words on the flash stay sealed under the PIN, but the new EL2 sees
  the PIN when it is next typed. After such a restart, or `F` (restart into fastboot), the old memory is not cleared
  either; whether it survives the reset is not known. `F` too is refused while the phone is locked or the vault's screen
  is up. This has to change before this holds real coins.
- Whoever has the cable can use up the free tries for the PIN, and make the owner wait up to an hour.
- Every program loaded as `com.btcswift.app` counts as Winnow, also one loaded over USB. It can ask; the person decides.
- Change that goes to an address with a high number is marked on the screen from number 1000 on only. Another wallet
  that is given the words usually stops looking after 20 unused addresses in a row, so a hostile app can hide change
  from it at number 900, say, and the screen says just "Back to you". This vault still signs for it once an app names the
  number. EL2 does not know which addresses were used, and a warning from 20 on would come up in every wallet that has
  been used for a while.
- Memory that is given back to the heap is not zeroed, so traces of the words can stay in EL2's memory until it is used
  again. No guest has that memory mapped.
- An erase overwrites both snapshots as EL2 sees them. The flash chip may keep the old physical blocks for some time;
  EL2 does not ask it to purge them. Who can read the chip itself, and has the PIN, may find them.
- If one of the two places on the flash cannot be written for good, a change can no longer be saved. The vault says so
  and makes no new wallet; there is no third place.

## Modules

| Module | Job | Imports |
|---|---|---|
| `Secp`, `SecpCt` | secp256k1 and BIP 340, from winnow-lean 0.9.46 (b1e4253), unchanged | |
| `SiloEl2/Btc/Keys.lean` (+ `Btc/Words.lean` list, `Btc/Sha512.lean`) | BIP 39, BIP 32, BIP 86 in secret cells | `SecpCt` |
| `SiloEl2/Btc/Tx.lean` | the request, its checks, addresses, serialization, BIP 341 sighash. Pure, no secrets | `Secp`, `SecpCt.Keys` |
| `SiloEl2/Btc/Random.lean` | bytes from a hardware source, or none | `SecElem`, `Drbg` |
| `SiloEl2/Btc/View.lean` | what can be shown and what a touch can mean | `Tx` |
| `SiloEl2/Btc/Signer.lean` | the one pending request, its state machine, storage | the above, `VaultStore`, `Drbg` |
| `SiloEl2/TwoSlots.lean` | the order of the writes to the flash, so that no fault loses a wallet | |
| `SiloEl2/Btc/Screen.lean` | drawing the review and mapping a touch to a button | `View`, `Oled` |
| `SiloEl2/Btc/Calls.lean` | the seven calls: strict reading, answers as JSON | `Signer`, `CapJson` |
| `SiloEl2/VaultScreen.lean` | the loop while the screen is up: touches, keys, calls, time | `Screen`, `ServiceManager` |
| `TxProofs`, `SignerProofs`, `ScreenProofs`, `TwoSlotsProofs` | what is proved of `Tx`, `Signer`, `Screen` and `TwoSlots` | |
| `SiloEl2/Btc/SelfTest.lean`, `SiloEl2/VaultScreenTest.lean` | published vectors and tests, run in QEMU | all |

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
structure Review where payments : List Payment; changeSats : UInt64; changeIndex : UInt32; feeSats : UInt64; totalIn : UInt64; vsize : Nat; lockTime : UInt32
def check     : (keyAt : Bool → UInt32 → Option ByteArray) → Request → Except String (Plan × Review)
def sighashes : Plan → List ByteArray                       -- one 32-byte SIGHASH_DEFAULT digest per input
def finish    : Plan → (signatures : List ByteArray) → Option (ByteArray /- raw -/ × ByteArray /- txid as displayed -/)
```
Version 2, sequence `0xFFFFFFFD`, SIGHASH_DEFAULT. `check` refuses: no input or no output; more than 64 inputs or
4 payments; more than one change output; a repeated outpoint; an amount or a sum above 21 million coins; a zero
amount; outputs above inputs; a script with no standard address on signet (P2TR, P2WPKH, P2WSH, P2PKH, P2SH); a
fee above 1000 sat/vB. Also refused: a lock time of 500,000,000 or
more, which would be a date. Any other lock time than 0 is shown as the first block the payment can be in, because it
is signed and can hold a payment back for years.

Change may go to any address of the wallet, however high its number. Another wallet that is given the words stops looking
after some unused addresses, usually 20, and may not find it. From number 1000 on the screen says, under "Back to you",
"To your address number 1,000" and "Other wallets may not find it from your recovery words." Below that it says nothing
(see "What it does not promise").

A payment to an address that happens to be the wallet's own is still shown as a payment.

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

`change` is a boolean, `txid`, `script`, `tx` are hex, the rest are whole numbers. A request has exactly the fields
above, each once; anything else is `malformed`, and too many inputs or outputs are refused before one is read. The
largest payment, 64 inputs, fits into one slot of the ring. A refusal is `{ok:false, code, message}` with one of the codes
`malformed`, `busy`, `noWallet`, `walletExists`, `noPin`, `oldText`, `noRandomness`, `badWords`, `badPayment`,
`unknownTicket`, `storage`. One request at a time: another gets
`busy`. A ticket is a random number below 2^53 and is forgotten once its final state has been read. `busy` means that
the person is being asked: a finished request nobody read (the app was restarted) gives way to the next one. `create`, `import` need
`exists = false`; the others need `exists = true`.

## The screen

The app's step returns first. Then `askPerson` in `Core.lean`, on core 0, has `VaultScreen.run` show the request until
the person decides or it is declined: after two minutes, by any key of the phone, by an incoming call, or because the
screen sleeps or the app is not in front. Then the app gets one ordinary step and finds the answer. While the screen is
up the radios and a running call go on.

A touch counts if it went down and up on the same button of the same page. A finger that was on the glass before, or
came down in the first 700 ms of a page, does nothing until it is lifted and put down again.

The app cannot read the display, but the media guest (VMID 6, core 3) has both frame buffers mapped, and the guests on
cores 1 to 3 run on. So, in this order:

1. `Oled.vaultSurfaceRef` is set. While it is, `HVC_FB_SUBMIT` and `HVC_FB_FLIP` are refused, nothing else in EL2 draws
   (top bar, camera badge, dashboard, progress, PIN pad), and every console command over USB or Wi-Fi is refused,
   `GR`, `GT`, `GK`, `GS`, `GF` and `GU` among them. Only `P` (the log) and the Wi-Fi link's own three packets get
   through. In QEMU, which has no glass, `GT` is the finger; a test sees the screen by copying QEMU's memory.
2. Media loses both buffers, the TLB is flushed on all cores, and every page is checked to be gone. If one is not, the
   request fails and nothing is shown.
3. The request is drawn. If it does not fit the screen at all, it fails.
4. At the end the picture is overwritten; only then does Media get its buffers back.

If EL2 crashes in between, the panic handler overwrites the picture before anything else, and keeps registers and stack
out of the report.

Approve is offered only on the last page, and only after every earlier page has been on the screen. Text is never cut:
what does not fit goes on another page, or the request fails.

## Storage

Entropy is kept in `VaultStore` under EL2's own app id, where no app call can reach it. That is memory; what lasts is the
NV snapshot, a sealed block that is on the flash twice. Every save writes the older slot first, reads it back, and only
then writes the same block into the other one. So:

- An approval counts only once both slots hold the change. One slot that cannot be read costs no wallet, and after an
  erase the words are in neither.
- If a write fails, the old state is written out again. If that works, the app is told that nothing was changed. If it
  does not, the app is told that the vault does not know (`failed`, with its own message), for a write can do its work
  and still report an error. The main loop then tries again every half a minute until both slots hold what is in memory.
- If the power fails, the next start finds the state before the change or the one after it, and puts it into both slots.
- A start that finds something newer which the PIN does not open, or a slot it cannot read, does not go on over it: it
  may be the only place of a wallet. The PIN screen says so. The same PIN once more, typed on the glass, gives it up; over
  USB that cannot be done.

`TwoSlotsProofs.change_is_honest` proves, for every way in which each write can fail, that both answers are true and that
a start always finds the old state or the new one. It is about the functions of `TwoSlots.lean`, which the phone runs, on
a model of the flash. `tools/test_pin_limit.sh` tries all four points on the whole of `NvConfig` and the signer: a refused write, one that lands but reports an error, one that cannot be read back, a torn one, an
unreadable slot, and a power failure between the writes. No real flash was tried.

The storage PIN: over USB or Wi-Fi it can be changed only with the current one, which counts as a try. The first PIN of
a new phone is saved at once, so it cannot be replaced either. A change counts only when both slots are sealed under the
new PIN; then the old one opens neither. If it fails the old PIN stays, and if that cannot be written either, the answer
says that it may be the one or the other.

The snapshot's format is the old one: its field `signetMnemonic` holds the words. On start `Signer.adopt` takes them
into the vault, those of an older build too. The app's keychain knows no `signet_mnemonic` any more, under any service
name. Text the vault cannot take over (no 12 or 24 valid words, or a second wallet) is never dropped: it goes back into
every snapshot, start-up says so on the console, and no new wallet is made while it is there (`oldText`). A snapshot is
not written if the wallet in memory cannot be read, if there are two, or if the flash holds settings that were not opened.
