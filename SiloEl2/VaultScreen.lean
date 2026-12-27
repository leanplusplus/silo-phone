import SiloEl2.Btc.Screen
import SiloEl2.Btc.Signer
import SiloEl2.ServiceManager

/-! # SiloEl2.VaultScreen — asking the person

When an app has asked the vault for something, EL2 takes the display and the touch for itself until the person has
answered. This runs on core 0, in the place of the main loop and after the app's step has returned, so no app runs in
that time. The guests of the other cores go on; what they could reach of the display is taken from them first.

`Btc/Signer.lean` decides what an answer means and `Btc/Screen.lean` draws it. Here is only what lies between them:
which touch counts, and that nobody else sees or changes the screen. -/

namespace SiloEl2
namespace VaultScreen
open Btc

/-! ## Which touch counts -/

/-- What the touch chip says. `same`: nothing new. -/
inductive Finger where
  | same
  | down (x y : UInt32)
  | up

/-- The finger on the glass, since the page was drawn. -/
inductive Hold where
  | off
  /-- It counts for nothing until it is lifted: it came too early, or beside the buttons. -/
  | idle
  /-- It came down on this button. `inside`: that is where it was last seen. -/
  | on (button : Button) (inside : Bool)

/-- For this long after a page is drawn a touch does not count: it was meant for what was there before. -/
def settling : UInt64 := 700

def Hold.next (buttonAt : UInt32 → UInt32 → Option Button) (settled : Bool) : Hold → Finger → Hold
  | hold, .same => hold
  | _, .up => .off
  | .off, .down x y =>
    match buttonAt x y with
    | some b => if settled then .on b true else .idle
    | none => .idle
  | .idle, .down _ _ => .idle
  | .on b _, .down x y => .on b (buttonAt x y == some b)

/-- A button is pressed when the finger is lifted from the one it came down on. -/
def Hold.pressed : Hold → Finger → Option Button
  | .on b true, .up => some b
  | _, _ => none

def Hold.isDown : Hold → Bool
  | .off => false
  | _ => true

/-- A touch that began before the page had settled presses nothing, wherever the finger goes. -/
theorem early_presses_nothing (buttonAt : UInt32 → UInt32 → Option Button) (x y : UInt32) (later : List Finger)
    (h : ∀ f ∈ later, f ≠ .up) :
    (later.foldl (Hold.next buttonAt true) (Hold.next buttonAt false .off (.down x y))).pressed .up = none := by
  have start : Hold.next buttonAt false .off (.down x y) = .idle := by
    simp only [Hold.next]; split <;> rfl
  rw [start]
  suffices later.foldl (Hold.next buttonAt true) .idle = .idle by rw [this]; rfl
  induction later with
  | nil => rfl
  | cons f t ih =>
    have : Hold.next buttonAt true .idle f = .idle := by
      cases f with
      | same => rfl
      | down => rfl
      | up => exact absurd rfl (h _ (List.mem_cons_self ..))
    rw [List.foldl_cons, this]
    exact ih fun f hf => h f (List.mem_cons_of_mem _ hf)

/-! ## The loop -/

/-- The phone around the screen. Tests put a script in its place. -/
structure Phone where
  now : BaseIO UInt64
  /-- Asks the touch chip. It needs to be told whether the finger was down. -/
  finger : (wasDown : Bool) → BaseIO Finger
  /-- Lets the radios and a running call go on, and says whether something is more urgent than the question: a key of
  the phone, or somebody calling. Then the request is declined. -/
  interrupted : BaseIO Bool
  pause : BaseIO Unit

private structure Page where
  number : Nat
  drawnAt : UInt64

private def showPage (fb : @& Hal.FbSurface) (phone : Phone) (ticket : UInt64) (view : View) (pages number : Nat) :
    BaseIO Page := do
  Screen.draw fb view number
  Signer.pageShown ticket number pages
  return { number, drawnAt := ← phone.now }

/-- Until the request is answered. -/
private partial def watch (fb : @& Hal.FbSurface) (phone : Phone) (ticket : UInt64) (view : View) (pages : Nat)
    (page : Page) (hold : Hold) : BaseIO Unit := do
  if ← phone.interrupted then
    Signer.leave
  Signer.tick
  if (← Signer.currentTicket) != some ticket then return
  let finger ← phone.finger hold.isDown
  let buttonAt (x y : UInt32) := Screen.buttonAt view (Screen.sizeOf fb) page.number x.toNat y.toNat
  let settled := (← phone.now) >= page.drawnAt + settling
  let next := hold.next buttonAt settled finger
  match hold.pressed finger with
  | some .next =>
    if page.number + 1 < pages then
      watch fb phone ticket view pages (← showPage fb phone ticket view pages (page.number + 1)) next
    else watch fb phone ticket view pages page next
  | some .back =>
    if page.number > 0 then
      watch fb phone ticket view pages (← showPage fb phone ticket view pages (page.number - 1)) next
    else watch fb phone ticket view pages page next
  | some answer =>
    Signer.press ticket answer
    watch fb phone ticket view pages page next
  | none =>
    phone.pause
    watch fb phone ticket view pages page next

/-- Shows the request that is waiting, if there is one, until it is answered. Afterwards the screen is black and the
display is free again; the caller draws the top bar and lets the app take one step. `fingerDown`: there is a finger on
the glass already. Returns whether anything was shown. -/
def run (isQemuVirt : Bool) (fb : @& Hal.FbSurface) (phone : Phone) (fingerDown : Bool) : BaseIO Bool := do
  let some ticket ← Signer.currentTicket | return false
  let some view ← Signer.currentView | return false
  let pages := Screen.pageCount view (Screen.sizeOf fb)
  if pages == 0 || fb.fbBase == 0 then
    Signer.cannotShow ticket
    return false
  -- First the flag: from here on nobody swaps the buffers or draws. Then Media loses the buffers. Then the drawing.
  Oled.vaultSurfaceRef.set (some
    { fbBase := fb.fbBase, width := fb.width, height := fb.height, stride := fb.stride, maxBytes := fb.maxBytes })
  if ← ServiceManager.takeDisplayFromMedia then
    if let some shown ← Oled.activeSurfaceRef.get then
      if shown.fbBase != fb.fbBase then Oled.deconSetScanoutBase isQemuVirt fb.fbBase
    let first ← showPage fb phone ticket view pages 0
    watch fb phone ticket view pages first (if fingerDown then .idle else .off)
    Screen.wipe fb
  else
    Signer.cannotShow ticket
  Oled.vaultSurfaceRef.set none
  ServiceManager.giveDisplayToMedia
  return true

end VaultScreen
end SiloEl2
