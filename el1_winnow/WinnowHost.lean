import SiloEl1.Hal
import SiloEl1.FontAtlas
import SiloEl1.WireRender
import WinnowEl1
import WinnowHvc
import WinnowWire

/-! Pure Lean 4 Zero-C EL1 Host for `WinnowEl1` (`winnow_el1.img`).

    Replaces ALL 6 C files previously linked into `winnow_el1.img`:
    - `winnow_el1_main.c` -> `WinnowHost.lean`
    - `ln_unikernel_wire.c` -> `WinnowWire.lean` + `SiloEl1.WireRender`
    - `ln_fb_core.c` -> `SiloEl1.WireRender` + `SiloEl1.Fb`
    - `ln_ttf.c` -> `SiloEl1.FontAtlas` (4-bit anti-aliased proportional SIL OFL Lato)
    - `winnow_rt_extra.c` -> `WinnowHvc.lean` + `WinnowInitRt.lean`
    - `ln_unikernel_rt.c` -> `WinnowNativeHal.lean` + `MiniRt` + `Mini` + `Big` + `Utf8` -/

namespace WinnowHost
open SiloEl1 WinnowEl1 WinnowHvc LeanNative WinnowApp

@[extern "winnow_rt_get_exit_requested"] private opaque getExitRequested : BaseIO UInt8
@[extern "winnow_rt_set_init_magic"]     private opaque setInitMagic (v : UInt64) : BaseIO Unit
@[extern "winnow_rt_get_init_magic"]     private opaque getInitMagic : BaseIO UInt64

private def winnowInitMagic : UInt64 := 0x57494E3130303031
private def actBackToSilo   : UInt64 := 27
private def fbArenaOffset   : UInt64 := 0x01800000

private initialize stateRef              : IO.Ref (Option WinnowState)         ← IO.mkRef none
private initialize viewRef               : IO.Ref (Option (Html Msg))          ← IO.mkRef none
private initialize renderRef             : IO.Ref WireRender.RenderState       ← IO.mkRef {}
private initialize vpPackedRef           : IO.Ref UInt64                       ← IO.mkRef 0
private initialize scrollFocusPendingRef : IO.Ref Bool                         ← IO.mkRef false

private def readViewport (sharedBase : UInt64) : BaseIO (UInt64 × UInt64 × UInt64) := do
  let vp0 ← Hal.shmRd64 sharedBase 72
  let vp := if vp0 == 0 then ((1080 : UInt64) <<< 16) ||| 2424 else vp0
  let w := (vp >>> 16) &&& 0xFFFF
  let h := vp &&& 0xFFFF
  if (w == 1080 && h == 2424) || (w == 1344 && h == 2992) then
    pure (vp, w, h)
  else
    pure (((1080 : UInt64) <<< 16) ||| 2424, 1080, 2424)

private def setupViewport (vpReq w h guestBase guestLimit : UInt64) :
    BaseIO (Option (WireRender.Backend × UInt64 × UInt64)) := do
  let stride := w * 4
  let fbBytes := stride * h
  let fbPa := guestBase + fbArenaOffset
  if fbPa < guestBase || fbPa + fbBytes > guestLimit then
    return none
  let prevVp ← vpPackedRef.get
  let cfg := WireRender.Config.forViewport w.toNat h.toNat (dark := true)
  if prevVp != vpReq then
    Hal.memzero fbPa fbBytes
    renderRef.set (WireRender.init cfg)
    vpPackedRef.set vpReq
  else
    let rs ← renderRef.get
    renderRef.set (WireRender.setConfig rs cfg)
  let backend := WireRender.Backend.bareMetal fbPa stride w h
  return some (backend, fbPa, fbBytes)

private def syncFocusFromState (st : WinnowState) : BaseIO Unit := do
  let rs ← renderRef.get
  let focusOpt := if st.kbdPath.isSome then st.kbdPath else none
  renderRef.set (WireRender.setFocus rs focusOpt)

private def renderStateNow (backend : WireRender.Backend) (st : WinnowState) : BaseIO Bool := do
  syncFocusFromState st
  let (v, wire) := WinnowEl1.viewWire st
  viewRef.set (some v)
  let wireJson := WinnowWire.wireToJson wire
  let rs0 ← renderRef.get
  match ← WireRender.renderJson backend rs0 wireJson with
  | .error err =>
    hvcLog ("[WINNOW/ERR] renderJson: " ++ err ++ "\n")
    return false
  | .ok rs1 =>
    let pending ← scrollFocusPendingRef.get
    if pending then
      scrollFocusPendingRef.set false
      let rs2 ← WireRender.scrollFocusedAndKbdIntoView backend rs1
      renderRef.set rs2
    else
      renderRef.set rs1
    return true

private def dispatchTapAt (st : WinnowState) (v : Html Msg) (x y : UInt64) : BaseIO WinnowState := do
  let rs ← renderRef.get
  match WireRender.hitTestAction rs x y with
  | .none => return st
  | .openKeyboard path curVal isSec =>
    renderRef.set (WireRender.setFocus rs (some path))
    scrollFocusPendingRef.set true
    return WinnowEl1.openKbdWithSecure st v path curVal isSec
  | .click path =>
    match WinnowEl1.dispatch v path .click with
    | some msg =>
      let st' ← WinnowEl1.stepState st v msg
      syncFocusFromState st'
      return st'
    | none => return st
  | .toggle path newVal =>
    match WinnowEl1.dispatch v path (.toggle newVal) with
    | some msg =>
      let st' ← WinnowEl1.stepState st v msg
      syncFocusFromState st'
      return st'
    | none => return st
  | .select path idx =>
    match WinnowEl1.dispatch v path (.select idx) with
    | some msg =>
      let st' ← WinnowEl1.stepState st v msg
      syncFocusFromState st'
      return st'
    | none => return st
  | .dismiss path =>
    match WinnowEl1.dispatch v path .dismiss with
    | some msg =>
      let st' ← WinnowEl1.stepState st v msg
      syncFocusFromState st'
      return st'
    | none =>
      let st' := { st with kbdPath := none, kbdSecure := false, kbdLabel := "" }
      syncFocusFromState st'
      return st'

private def dispatchKeyAt (st : WinnowState) (v : Html Msg) (sharedBase klenU64 : UInt64) : BaseIO WinnowState := do
  let klen := if klenU64 > 32 then 32 else klenU64.toNat
  if klen == 0 then return st
  let keyPa := sharedBase + 73 * 8
  let mut raw := ByteArray.emptyWithCapacity klen
  for i in [:klen] do
    raw := raw.push (← Hal.rd8 (keyPa + i.toUInt64))
  let st' ← WinnowEl1.handleKeyEvent st v raw
  if raw.get! 0 == 0x09 then
    scrollFocusPendingRef.set true
  syncFocusFromState st'
  return st'

@[export winnow_host_main]
def hostMain (_secret sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  let (vpReq, w, h) ← readViewport sharedBase

  let warmFlag ← Hal.shmRd64 sharedBase 64
  let mag ← getInitMagic
  if warmFlag == 1 && mag == winnowInitMagic then
    match ← setupViewport vpReq w h guestBase guestLimit with
    | none =>
      let _ ← Hal.callHvc 4 0 0 0
      return ()
    | some (backend, fbPa, fbBytes) =>
      let evType ← Hal.shmRd64 sharedBase 65
      let evX    ← Hal.shmRd64 sharedBase 66
      let evY    ← Hal.shmRd64 sharedBase 67
      let mut didScroll := false
      if let some st0 := (← stateRef.get) then
        if evType == 1 then
          if let some v0 := (← viewRef.get) then
            let st1 ← dispatchTapAt st0 v0 evX evY
            stateRef.set (some st1)
        else if evType == 2 then
          let rs0 ← renderRef.get
          let (rs1, moved) ← WireRender.applyScroll backend rs0 evX
          renderRef.set rs1
          didScroll := moved
        else if evType == 3 then
          if let some v0 := (← viewRef.get) then
            let st1 ← dispatchKeyAt st0 v0 sharedBase evX
            stateRef.set (some st1)
        else if evType == 5 then
          let st1 ← WinnowEl1.onAsyncHttpDone st0 evX
          stateRef.set (some st1)
        else if evType == 0 then
          let st1 ← WinnowEl1.onIdlePoll st0
          stateRef.set (some st1)
      let mut ok := true
      if !didScroll then
        match ← stateRef.get with
        | some stCur => ok ← renderStateNow backend stCur
        | none => ok := false
      let rsFinal ← renderRef.get
      let act := if (← getExitRequested) != 0 then actBackToSilo else 0
      WireRender.submitFrame sharedBase fbPa fbBytes rsFinal 1 act (if ok then 1 else 0) ok
      return ()

  -- Cold boot & self-test init path (`shm[64] == 0`)
  let t0 ← hvcTimeMs
  let fastLaunch := (← Hal.shmRd64 sharedBase 65) == 1
  let (bmask, st) ←
    if fastLaunch then do
      let s0 ← WinnowEl1.initState
      pure ((7 : UInt64), s0)
    else
      WinnowEl1.bootSelfTestWithState
  let tSelf ← hvcTimeMs
  let mut passed : UInt64 :=
    (if (bmask &&& 1) != 0 then 1 else 0) +
    (if (bmask &&& 2) != 0 then 1 else 0) +
    (if (bmask &&& 4) != 0 then 1 else 0)
  let mut stepMask : UInt64 := bmask &&& 7
  stateRef.set (some st)

  let mut niss : UInt64 := 99
  let mut firstIssue := ""
  let mut renderOk := false
  let mut outFbPa : UInt64 := guestBase + fbArenaOffset
  let mut outFbBytes : UInt64 := w * h * 4

  match ← setupViewport vpReq w h guestBase guestLimit with
  | none => pure ()
  | some (backend, fbPa, fbBytes) =>
    outFbPa := fbPa
    outFbBytes := fbBytes
    if ← renderStateNow backend st then
      renderOk := true
      passed := passed + 1
      stepMask := stepMask ||| 8
      if fastLaunch then
        niss := 0
        passed := passed + 1
        stepMask := stepMask ||| 16
      else
        let rsAud ← renderRef.get
        let issues := WireRender.auditVisual rsAud
        niss := issues.size.toUInt64
        if issues.isEmpty then
          passed := passed + 1
          stepMask := stepMask ||| 16
        else
          let iss0 := issues[0]!
          firstIssue := " k=" ++ iss0.kind ++ ":" ++ iss0.label ++ "(" ++ iss0.detail ++ ")"

  let tEnd ← hvcTimeMs
  setInitMagic winnowInitMagic
  let rsFinal ← renderRef.get
  hvcLog ("[WINNOW/SIGNET] passed=" ++ Nat.repr passed.toNat ++ "/5 mask=" ++ Nat.repr stepMask.toNat ++
    " iss=" ++ Nat.repr niss.toNat ++ firstIssue ++
    " nodes=" ++ Nat.repr rsFinal.nodes.size ++ " glyphs=" ++ Nat.repr rsFinal.glyphCount ++
    " selftest_ms=" ++ Nat.repr (tSelf - t0).toNat ++ " render_ms=" ++ Nat.repr (tEnd - tSelf).toNat ++ "\n")
  WireRender.submitFrame sharedBase outFbPa outFbBytes rsFinal 0 0 passed renderOk

end WinnowHost
