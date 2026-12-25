import LeanNative.Erase
import CryptoKit
import Vault
import App.View
import App.Step
import App.Letter

/-! Standalone EL1 MailVault v3 guest application (`SILOEL1F`, tag `MVAULT01`, `appId = "nu.wuli.mailvault"`) on Silo EL2.
    Reuses real `Vault` (E2EE P-256+AES-256-GCM HPKE) and real `MV.stepAll` / `MV.view` from
    `/Users/posix4e/code/mailvault-v3` (read-only), backed exclusively by Silo EL2 unified `CapBroker`
    (`HVC_CAP_CALL = 0x0200` + `ln_cap_abi.h` SPSC JSON control ring — zero bespoke `HVC 14..17`). -/

namespace MailVaultEl1
open Lean LeanNative Vault MV

@[extern "mv_hvc_time_ms"]             opaque hvcTimeMs           : BaseIO UInt64
@[extern "mv_hvc_wall_ms"]             opaque hvcWallMs           : BaseIO UInt64
@[extern "mv_cap_timezone_offset_sec"] opaque capTzOffsetSec      : BaseIO UInt64
@[extern "mv_hvc_rng_bytes"]           opaque hvcRngBytes         (n : UInt32) : BaseIO ByteArray
@[extern "mv_hvc_kv_get"]              opaque hvcKvGet            (key : @& String) : BaseIO ByteArray
@[extern "mv_hvc_kv_put"]              opaque hvcKvPut            (key : @& String) (val : @& ByteArray) : BaseIO UInt8
@[extern "mv_hvc_kv_del"]              opaque hvcKvDel            (key : @& String) : BaseIO UInt8
@[extern "mv_hvc_net_status"]          opaque hvcNetStatus        : BaseIO UInt32
@[extern "mv_cap_http_request"]        opaque capHttpRequest      (method url extraHdrs : @& String) (body : @& ByteArray) : BaseIO (UInt32 × ByteArray)
@[extern "mv_cap_http_start"]          opaque capHttpStart        (method url extraHdrs : @& String) (body : @& ByteArray) : BaseIO UInt64
@[extern "mv_cap_http_poll"]           opaque capHttpPoll         (reqId : UInt64) : BaseIO (UInt32 × ByteArray)
@[extern "mv_cap_raw_call"]            opaque capRawCall          (capName argsJson : @& String) : BaseIO String
@[extern "mv_hvc_request_exit_silo"]   opaque hvcRequestExitSilo  : BaseIO Unit
@[extern "mv_hvc_log"]                 opaque hvcLog              (s : @& String) : BaseIO Unit

private def mvHwDeviceKeyId : String := "mv_device_hw_key"

structure MineState where
  origin : String
  device : Vault.Device

inductive AsyncMvKind where
  | keysRefresh (afterCmds : List MV.Cmd)
  | firstMail (gen : Nat)
  | syncLog (gen : Nat) (why : String) (seq : Nat) (gotAcc : Nat) (pagesLeft : Nat)
  | moreList (gen : Nat) (l : MV.Lst)
  | fetchObj (gen : Nat) (r : MV.Row) (a : MV.Around)
  | sendOp (gen : Nat) (opId : String)
  | sweepCount (gen : Nat)
  | sweepOp (gen : Nat) (op : String)
  | draftsList (gen : Nat)
  | postDraft (gen : Nat) (id : String) (edits : Nat)
  | dropDraft (gen : Nat) (id : String)
  | deliverSend (gen : Nat) (id sending : String)
  | saySettle (gen : Nat) (id sending : String)
  | healthGet (gen : Nat)
  | gmailGet (gen : Nat)
  | devicesGet (gen : Nat)
  | setPrefPost (gen : Nat)
  | factSenders (gen : Nat)
  | factRulings (gen : Nat) (withClosed : Bool) (withNudge : Bool)
  | factBoxes (gen : Nat) (rulings : List MV.Ruling) (withClosed : Bool) (withNudge : Bool)
  | factCounts (gen : Nat)
  | factPrefs (gen : Nat) (counts : List (String × Nat))
  | rulePost (gen : Nat)
  | boxPost (gen : Nat)
  | unlockRecipe (gen : Nat) (origin passphrase was name : String)
  | unlockPost (gen : Nat) (origin was name : String) (opener : Vault.Opener)
  | unlockDevices (gen : Nat) (origin name : String) (dev : Vault.Device)
  | unlockKeys (gen : Nat) (origin name : String) (dev : Vault.Device)

structure AsyncMvJob where
  method  : String
  url     : String
  hdrs    : String
  body    : ByteArray
  urgent  : Bool := true
  kind    : AsyncMvKind

structure MvEl1State where
  model             : MV.Model := {}
  mine              : Option MineState := none
  bodies            : List (String × Vault.Opened) := [] -- bounded RAM cache (<= 12 opened objects)
  clipboard         : String := ""
  netOnline         : Bool := false
  provisionedOrigin : String := ""
  kbdPath           : Option (List Nat) := none
  kbdText           : String := ""
  kbdSuffix         : String := ""
  kbdMulti          : Bool := false
  kbdSecure         : Bool := false
  kbdLabel          : String := ""
  kbdUpper          : Bool := false
  kbdSymbols        : Bool := false
  pendingSettle     : Option (String × Nat) := none
  httpInFlight      : Option (UInt64 × AsyncMvJob) := none
  httpQueue         : List AsyncMvJob := []
  deriving Inhabited

/-! ## Helpers: Clock, Keychain, HTTP over Unified `CapBroker` (`HVC_CAP_CALL = 0x0200`) -/

private def currentNowMs : BaseIO Nat := do
  let w ← hvcWallMs
  if w > 0 then return w.toNat
  -- Fallback baseline before first HTTP Date: anchor (2026-12-17T00:00:00Z + uptime)
  let up ← hvcTimeMs
  return 1797465600000 + up.toNat

private def readZoneMs : BaseIO Int := do
  let tzRaw ← capTzOffsetSec
  if tzRaw != 0 then
    let sec : Int :=
      if (tzRaw &&& 0x8000000000000000) != 0 then
        -((0x10000000000000000 - tzRaw.toNat : Nat) : Int)
      else
        (tzRaw.toNat : Int)
    return sec * 1000
  let b ← hvcKvGet "mv_zone_sec"
  if b.size == 4 then
    let u : UInt32 :=
      (b.get! 0).toUInt32 ||| ((b.get! 1).toUInt32 <<< 8) |||
      ((b.get! 2).toUInt32 <<< 16) ||| ((b.get! 3).toUInt32 <<< 24)
    let sec : Int :=
      if (u &&& 0x80000000) != 0 then
        -((0x100000000 - u.toNat : Nat) : Int)
      else
        (u.toNat : Int)
    return sec * 1000
  return 0

private def kvGetStr (k : String) : BaseIO String := do
  let b ← hvcKvGet k
  if b.size == 0 then return ""
  return (String.fromUTF8? b).getD ""

private def formatHeaders (hdrs : Array String) : String := Id.run do
  let mut out := ""
  let n := hdrs.size / 2
  for i in [:n] do
    let k := hdrs[2 * i]!
    let v := hdrs[2 * i + 1]!
    out := out ++ k ++ ": " ++ v ++ "\r\n"
  return out

private def siloServer (origin : String) : Vault.Server :=
  let cleanOrigin := (origin.trimAscii.toString.dropEndWhile (· == '/')).toString
  { origin := cleanOrigin
    access := #[] -- Origin/SPKI pin + CF-Access Service Token headers enforced/injected by EL2 CapBroker
    http := fun method url headers body => do
      let extra := formatHeaders headers
      let (st, respBody) ← capHttpRequest method url extra body
      if st == 0 then
        throw (IO.userError "offline")
      let ours := (String.fromUTF8? respBody).any (·.startsWith "{\"ok\":")
      let eff := if st == 401 && !ours then 302 else st.toNat
      return (eff, respBody) }

private def cachedRespServer (origin : String) (st : UInt32) (respBody : ByteArray) : Vault.Server :=
  let cleanOrigin := (origin.trimAscii.toString.dropEndWhile (· == '/')).toString
  { origin := cleanOrigin
    access := #[]
    http := fun _ _ _ _ => do
      if st == 0 then
        throw (IO.userError "offline")
      let ours := (String.fromUTF8? respBody).any (·.startsWith "{\"ok\":")
      let eff := if st == 401 && !ours then 302 else st.toNat
      return (eff, respBody) }

private def cleanOriginUrl (origin : String) : String :=
  (origin.trimAscii.toString.dropEndWhile (· == '/')).toString

private def mkAuthHdrs (cred? : Option ByteArray) (isJson : Bool := false) (extra : Array String := #[]) : String :=
  let auth := (cred?.map fun c => #["x-mailvault-credential", "Vault " ++ Vault.toBase64 c]).getD #[]
  let ctype := if isJson then #["content-type", "application/json"] else #[]
  formatHeaders (auth ++ ctype ++ extra)

private def mkJsonJob (origin method path : String) (cred? : Option ByteArray) (body? : Option Json)
    (urgent : Bool) (kind : AsyncMvKind) : AsyncMvJob :=
  { method := method
    url := cleanOriginUrl origin ++ path
    hdrs := mkAuthHdrs cred? body?.isSome
    body := (body?.map fun b => b.compress.toUTF8).getD ByteArray.empty
    urgent := urgent
    kind := kind }

private def mkRangeJob (origin path : String) (cred : ByteArray) (rangeLen : Nat)
    (urgent : Bool) (kind : AsyncMvKind) : AsyncMvJob :=
  { method := "GET"
    url := cleanOriginUrl origin ++ path
    hdrs := mkAuthHdrs (some cred) false #["range", s!"bytes=0-{rangeLen - 1}"]
    body := ByteArray.empty
    urgent := urgent
    kind := kind }

private def enqueueAsyncJob (st : MvEl1State) (job : AsyncMvJob) : MvEl1State :=
  if job.urgent then
    { st with httpQueue := job :: st.httpQueue }
  else
    { st with httpQueue := st.httpQueue ++ [job] }

private def enqueueFactJobs (st : MvEl1State) (m : MineState) (gen : Nat) : MvEl1State :=
  let o := m.origin
  let c := some m.device.secret
  let jobs : List AsyncMvJob := [
    mkJsonJob o "GET" "/api/senders" c none false (.factSenders gen),
    mkJsonJob o "GET" "/api/rulings" c none false (.factRulings gen false false),
    mkJsonJob o "GET" "/api/counts"  c none false (.factCounts gen)
  ]
  { st with httpQueue := st.httpQueue ++ jobs }

private def runAsk (x : Vault.Ask α) : BaseIO (Except Vault.Failure α) := do
  match ← x.run.toBaseIO with
  | .ok r => return r
  | .error _ => return .error ⟨"no-connection", "The vault did not answer. Check the connection."⟩

private def parseJsonResp (origin : String) (status : UInt32) (body : ByteArray) : BaseIO (Except Vault.Failure Json) := do
  let s := cachedRespServer origin status body
  runAsk (s.json "GET" "/cached" none none)

private def kickAsyncQueue (st0 : MvEl1State) : BaseIO MvEl1State := do
  if st0.httpInFlight.isSome then return st0
  let rec go : Nat → MvEl1State → BaseIO MvEl1State
    | 0, st => return st
    | fuel' + 1, st => do
      match st.httpQueue with
      | [] => return st
      | job :: rest =>
        let rid ← capHttpStart job.method job.url job.hdrs job.body
        if rid != 0 then
          return { st with httpInFlight := some (rid, job), httpQueue := rest }
        else
          go fuel' { st with httpQueue := rest }
  go 8 st0

/-! ## Parsing helpers matching App/Perform.lean -/

private def countsOf (j : Json) : List (String × Nat) :=
  Lst.every.filterMap fun l => (j.getObjValAs? Nat l.key).toOption.map (l.key, ·)

private def prefsOf (j : Json) : MV.Prefs :=
  { expiryDays := (j.getObjValAs? Nat "expiryDays").toOption.getD 90
    swipeLeft := (j.getObjValAs? String "swipeLeft").toOption.getD "snooze"
    swipeRight := (j.getObjValAs? String "swipeRight").toOption.getD "done"
    gmailArchive := (j.getObjValAs? Bool "gmailArchive").toOption.getD false
    junkCheck := (j.getObjValAs? Bool "junkCheck").toOption.getD true
    sender := (j.getObjValAs? String "sender").toOption.getD "" }

private def edgeOf (j : Json) : MV.Edge := do
  match (← (j.getObjValAs? String "next").toOption).splitOn "." with
  | [p, id] => some (← p.toNat?, id)
  | _ => none

private def rulingsOf (ring : Vault.Ring) (j : Json) : List MV.Ruling :=
  (j.getArr?.toOption.getD #[]).toList.filterMap fun r => do
    let mark ← (r.getObjValAs? String "mark").toOption
    let epoch ← (r.getObjValAs? Nat "epoch").toOption
    let plain ← (← ring.at epoch).key.open "MailVault 3".toUTF8 s!"sender\n{mark}\n{epoch}".toUTF8
      (← ofBase64? (← (r.getObjValAs? String "sealed").toOption))
    return { mark
             sender := ← String.fromUTF8? plain
             block := (r.getObjValAs? String "what").toOption == some "block"
             caught := (r.getObjValAs? Nat "caught").toOption.getD 0 }

private def whyText : String → String
  | "too-late" => "It expired more than 7 days ago, and is erased."
  | "expired" => "It has expired."
  | "cannot-snooze" => "Sent and Junk mail cannot be snoozed."
  | "unknown" => "It is gone from the vault."
  | "not-yours" => "It was kept by someone else."
  | _ => ""

private def judged (a : MV.Around) (r : MV.Row) (e : MV.Env) (body : Json) :
    Vault.Junk.Result × String × Option Vault.Unsubscribe.Offer :=
  let i := MV.junkInput a.senders a.known a.wrote r e body
  let v := Vault.Junk.check i
  (v, (match Vault.Junk.labelOf i v with | some .spam => "spam" | some .phishing => "phishing" | none => ""),
   Vault.Unsubscribe.unsubscribe v.verdict i)

private def cacheBody (bodies : List (String × Vault.Opened)) (id : String) (o : Vault.Opened) :
    List (String × Vault.Opened) :=
  ((id, o) :: bodies.filter (·.1 != id)).take 12

private def refreshKeysIfNeeded (m : MineState) (items : Array Json) :
    BaseIO (MineState × List (Except String MV.Row)) := do
  let read (ring : Vault.Ring) := items.toList.filterMap (MV.Row.ofItem? ring)
  let rows := read m.device.ring
  let unknown := rows.any fun r => match r with
    | .ok { locked := some (e, _), .. } => (m.device.ring.at e).isNone
    | _ => false
  if !unknown then return (m, rows)
  let s := siloServer m.origin
  match ← runAsk (do
    let j ← Vault.keysOf s m.device
    let ring ← Vault.openRing j m.device.id m.device.key
    return (j, ring)) with
  | .ok (j, ring) =>
    let _ ← hvcKvPut "mv_keys_json" j.compress.toUTF8
    let m' := { m with device := { m.device with ring } }
    return (m', read ring)
  | .error _ => return (m, rows)

private def fetchFacts (m : MineState) (gen : Nat) : BaseIO (List MV.Host) := do
  let s := siloServer m.origin
  let me : Vault.Session := { credential := m.device.secret, ring := m.device.ring }
  let mut out : List MV.Host := []
  match ← runAsk (do
    let j ← s.json "GET" "/api/senders" me.credential
    let accounts := (← Vault.field (α := List Json) j "accounts").filterMap fun a => do
      return (← (a.getObjValAs? String "address").toOption, (a.getObjValAs? String "state").toOption == some "on")
    return ({ domains := ← Vault.field j "domains", accounts, addresses := ← Vault.field j "addresses" } : MV.Senders)) with
  | .ok senders => out := out ++ [.senders gen senders]
  | .error _ => pure ()
  match ← runAsk (do
    let r ← Vault.field (α := Json) (← s.json "GET" "/api/rulings" me.credential) "rulings"
    let b := (← Vault.field (α := List Json) (← s.json "GET" "/api/boxes" me.credential) "boxes").filterMap fun x =>
      (x.getObjValAs? String "address").toOption
    return (rulingsOf me.ring r, b)) with
  | .ok (rulings, boxes) => out := out ++ [.sorted gen rulings boxes]
  | .error _ => pure ()
  match ← runAsk (do
    let c ← s.json "GET" "/api/counts" me.credential
    let p ← s.json "GET" "/api/prefs" me.credential
    return (countsOf c, prefsOf p)) with
  | .ok (counts, prefs) => out := out ++ [.facts gen counts prefs]
  | .error _ => pure ()
  return out

private def applyHostMsgs (st : MvEl1State) (hs : List MV.Host) : MvEl1State × List MV.Cmd :=
  hs.foldl (init := (st, [])) fun (cur, accCs) h =>
    let (m', cs) := MV.stepAll (.host h) cur.model
    -- Always keep plain-text reading enabled on Silo framebuffer (no WKWebView)
    let m'' := if m'.letter.isSome then { m' with asText := true } else m'
    ({ cur with model := m'' }, accCs ++ cs)

private def postFail (st : MvEl1State) (gen : Nat) (what : String) (f : Vault.Failure) : MvEl1State × List MV.Cmd :=
  let h := if f.code == "revoked" then MV.Host.revoked else MV.Host.failed gen what f.code f.advice
  applyHostMsgs st [h]

private def ensureRing (st : MvEl1State) : BaseIO (MvEl1State × Option MineState) := do
  match st.mine with
  | none => return (st, none)
  | some m =>
    if !m.device.ring.isEmpty then return (st, some m)
    let s := siloServer m.origin
    match ← runAsk (do
      let j ← Vault.keysOf s m.device
      let ring ← Vault.openRing j m.device.id m.device.key
      return (j, ring)) with
    | .ok (j, ring) =>
      let _ ← hvcKvPut "mv_keys_json" j.compress.toUTF8
      let m' := { m with device := { m.device with ring } }
      return ({ st with mine := some m' }, some m')
    | .error _ => return (st, some m)

/-! ## Non-Blocking Async Command Runner & Priority Queue for `MV.Cmd` -/

private def maxCmdFuel : Nat := 32

private def enqueueWithRing (st : MvEl1State) (cmd : MV.Cmd) (jobFn : MineState → AsyncMvJob) : MvEl1State :=
  match st.mine with
  | none => st
  | some m =>
    if m.device.ring.isEmpty then
      enqueueAsyncJob st (mkJsonJob m.origin "GET" "/api/keys" (some m.device.secret) none true (.keysRefresh [cmd]))
    else
      enqueueAsyncJob st (jobFn m)

partial def runCmds (fuel : Nat) (st : MvEl1State) : List MV.Cmd → BaseIO MvEl1State
  | [] => kickAsyncQueue st
  | c :: rest => do
    if fuel == 0 then return ← kickAsyncQueue st
    let nextFuel := fuel - 1
    match c with
    | .open' url =>
      if url == "silo://exit" then hvcRequestExitSilo
      runCmds nextFuel st rest
    | .copy text =>
      runCmds nextFuel { st with clipboard := text } rest
    | .times t zone =>
      let day := (MV.civil zone t).weekday
      let ts := [
        ("Tomorrow", MV.atHour zone t 1 8),
        ("Saturday", MV.atHour zone t (MV.daysTo 6 day) 8),
        ("Monday", MV.atHour zone t (MV.daysTo 1 day) 8)
      ]
      let (st1, cs1) := applyHostMsgs st [.times ts]
      runCmds nextFuel st1 (cs1 ++ rest)
    | .settle id edits =>
      -- Defer encrypted draft POST until keyboard dismiss / Back / Send so typing stays instant
      runCmds nextFuel { st with pendingSettle := some (id, edits) } rest
    | .leave sending =>
      let (st1, cs1) := applyHostMsgs st [.due sending]
      runCmds nextFuel st1 (cs1 ++ rest)
    | .first gen =>
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "GET" "/api/mail?limit=40" (some m.device.secret) none true (.firstMail gen)
      runCmds nextFuel st1 rest
    | .sync gen why seq _ =>
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "GET" s!"/api/log?after={seq}&limit=100" (some m.device.secret) none true (.syncLog gen why seq 0 4)
      runCmds nextFuel st1 rest
    | .more gen l after =>
      let path := s!"/api/list?name={l.key}&limit=40" ++ (after.map fun (p, i) => s!"&after={p}.{i}").getD ""
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "GET" path (some m.device.secret) none true (.moreList gen l)
      runCmds nextFuel st1 rest
    | .fetch gen r a =>
      match st.bodies.lookup r.id with
      | some o =>
        if (o.part 0).isSome then
          match ((o.part 0).bind String.fromUTF8?).bind (Json.parse · |>.toOption) with
          | none =>
            let (st1, cs1) := postFail st gen "letter" ⟨"damaged", "This message could not be opened. The others are not touched."⟩
            runCmds nextFuel st1 (cs1 ++ rest)
          | some body =>
            let (l0, _) := MV.letterOf r.id body
            let l := match r.env with
              | some e =>
                let (v, label, offer) := judged a r e body
                { l0 with looks := some v, label, offer, ready := true }
              | none => { l0 with ready := true }
            let (st1, cs1) := applyHostMsgs st [.letter gen l]
            runCmds nextFuel st1 (cs1 ++ rest)
        else
          let st1 := enqueueWithRing st c fun m =>
            mkRangeJob m.origin s!"/api/mail/{r.id}" m.device.secret 131072 true (.fetchObj gen r a)
          runCmds nextFuel st1 rest
      | none =>
        let st1 := enqueueWithRing st c fun m =>
          mkRangeJob m.origin s!"/api/mail/{r.id}" m.device.secret 131072 true (.fetchObj gen r a)
        runCmds nextFuel st1 rest
    | .send gen op =>
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "POST" "/api/ops" (some m.device.secret) (some op.json) true (.sendOp gen op.id)
      runCmds nextFuel st1 rest
    | .sweepCount gen seq box =>
      let path := s!"/api/sweep?asOf={seq}" ++ (box.map fun b => "&box=" ++ b.replace "+" "%2B").getD ""
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "GET" path (some m.device.secret) none true (.sweepCount gen)
      runCmds nextFuel st1 rest
    | .sweep gen op seq count box =>
      let body := Json.mkObj [
        ("op", op),
        ("do", Json.mkObj ([("act", Json.str "sweep"), ("asOf", toJson seq), ("count", toJson count)] ++
          (box.map fun b => ("box", Json.str b)).toList))
      ]
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "POST" "/api/ops" (some m.device.secret) (some body) true (.sweepOp gen op)
      runCmds nextFuel st1 rest
    | .drafts gen =>
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "GET" "/api/drafts" (some m.device.secret) none false (.draftsList gen)
      runCmds nextFuel st1 rest
    | .post gen p =>
      match st.mine with
      | none => runCmds nextFuel st rest
      | some m =>
        if m.device.ring.isEmpty then
          let st1 := enqueueAsyncJob st (mkJsonJob m.origin "GET" "/api/keys" (some m.device.secret) none true (.keysRefresh [c]))
          runCmds nextFuel st1 rest
        else
          let d := { p.draft with files := p.draft.files.map fun f => { f with home := p.id } }
          let sealedRes ← runAsk (do
            let some e := m.device.ring.newest | Vault.fail "damaged" "This device has no key of the vault."
            let some sealed ← (Vault.sealDraft e.number e.key.publicKey p.id d : IO _) | Vault.fail "damaged" "The draft could not be sealed."
            return (e.number, sealed))
          match sealedRes with
          | .error f =>
            let (st1, cs1) := postFail st gen "post" f
            runCmds nextFuel st1 (cs1 ++ rest)
          | .ok (ep, sealed) =>
            let body := Json.mkObj [("id", p.id), ("was", p.version), ("epoch", ep), ("sealed", toBase64 sealed)]
            let st1 := enqueueAsyncJob st (mkJsonJob m.origin "POST" "/api/drafts" (some m.device.secret) (some body) true (.postDraft gen p.id p.edits))
            runCmds nextFuel st1 rest
    | .drop gen id version =>
      let body := Json.mkObj [("id", id), ("was", version)]
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "POST" "/api/drafts/drop" (some m.device.secret) (some body) true (.dropDraft gen id)
      runCmds nextFuel st1 rest
    | .deliver gen p sending =>
      let body := p.draft.request sending p.id p.version
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "POST" "/api/send" (some m.device.secret) (some body) true (.deliverSend gen p.id sending)
      runCmds nextFuel st1 rest
    | .say gen id sending sent =>
      let body := Json.mkObj [("id", sending), ("sent", sent)]
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "POST" "/api/send/settle" (some m.device.secret) (some body) true (.saySettle gen id sending)
      runCmds nextFuel st1 rest
    | .health gen =>
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "GET" "/api/health" (some m.device.secret) none true (.healthGet gen)
      runCmds nextFuel st1 rest
    | .gmail gen =>
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "GET" "/api/gmail" (some m.device.secret) none true (.gmailGet gen)
      runCmds nextFuel st1 rest
    | .devices gen =>
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "GET" "/api/devices" (some m.device.secret) none true (.devicesGet gen)
      runCmds nextFuel st1 rest
    | .setPref gen j =>
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "POST" "/api/prefs" (some m.device.secret) (some j) true (.setPrefPost gen)
      runCmds nextFuel st1 rest
    | .rule gen sender what =>
      let body := Json.mkObj [("sender", Json.str sender), ("what", toJson what)]
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "POST" "/api/rulings" (some m.device.secret) (some body) true (.rulePost gen)
      runCmds nextFuel st1 rest
    | .setBox gen a on =>
      let body := Json.mkObj [("address", Json.str a), ("on", Json.bool on)]
      let st1 := enqueueWithRing st c fun m =>
        mkJsonJob m.origin "POST" "/api/boxes" (some m.device.secret) (some body) true (.boxPost gen)
      runCmds nextFuel st1 rest
    | .search gen token line _ _ want =>
      let needle := line.trimAscii.toString.toLower
      let allRows := st.model.held.rows.toList.map (·.2)
      let matched :=
        if needle.isEmpty then []
        else allRows.filter fun r =>
          match r.env with
          | none => false
          | some e =>
            let hay := (e.subject ++ " " ++ e.sender.name ++ " " ++ e.sender.address ++ " " ++ e.preview).toLower
            (hay.splitOn needle).length > 1
      let taken := matched.take want
      let (st1, cs1) := applyHostMsgs st [.found gen token taken allRows.length allRows.length none true true]
      runCmds nextFuel st1 (cs1 ++ rest)
    | .unlock gen origin passphrase was name =>
      let st1 := enqueueAsyncJob st (mkJsonJob origin "GET" "/api/recipe" none none true (.unlockRecipe gen origin passphrase was name))
      runCmds nextFuel st1 rest
    | .lock =>
      runCmds nextFuel { st with mine := none, bodies := [], httpQueue := [] } rest
    | .signOut me online =>
      if online then
        if let some m := st.mine then
          let body := Json.mkObj [("ids", Json.arr #[Json.str me])]
          let _ ← capHttpStart "POST" (cleanOriginUrl m.origin ++ "/api/devices/revoke") (mkAuthHdrs (some m.device.secret) true) body.compress.toUTF8
      let _ ← (CryptoKit.PrivateKey.deleteHardware mvHwDeviceKeyId : IO Bool).toBaseIO
      let _ ← hvcKvDel "mv_device_id"
      let _ ← hvcKvDel "mv_device_secret"
      let _ ← hvcKvDel "mv_device_key"
      let _ ← hvcKvDel "mv_device_key_id"
      let _ ← hvcKvDel "mv_keys_json"
      runCmds nextFuel { st with mine := none, bodies := [], httpQueue := [] } rest
    | .erase =>
      let _ ← (CryptoKit.PrivateKey.deleteHardware mvHwDeviceKeyId : IO Bool).toBaseIO
      let _ ← hvcKvDel "mv_device_id"
      let _ ← hvcKvDel "mv_device_secret"
      let _ ← hvcKvDel "mv_device_key"
      let _ ← hvcKvDel "mv_device_key_id"
      let _ ← hvcKvDel "mv_keys_json"
      runCmds nextFuel { st with mine := none, bodies := [], httpQueue := [] } rest
    | _ =>
      runCmds nextFuel st rest

/-- Processes EL2 `evType = 5` (`HTTP_READY`) completion for MailVault's non-blocking async HTTP queue. -/
def onAsyncHttpDone (st0 : MvEl1State) (reqId : UInt64) : BaseIO MvEl1State := do
  match st0.httpInFlight with
  | none => kickAsyncQueue st0
  | some (rid, job) =>
    if rid != reqId then return st0
    let (status, respBody) ← capHttpPoll reqId
    let stBase := { st0 with httpInFlight := none }
    let origin := match stBase.mine with
      | some m => m.origin
      | none => stBase.provisionedOrigin
    match job.kind with
    | .keysRefresh afterCmds =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      match ← parseJsonResp m.origin status respBody with
      | .ok j =>
        match ← runAsk (Vault.openRing j m.device.id m.device.key) with
        | .ok ring =>
          let _ ← hvcKvPut "mv_keys_json" j.compress.toUTF8
          let m' := { m with device := { m.device with ring } }
          runCmds maxCmdFuel { stBase with mine := some m' } afterCmds
        | .error _ => runCmds maxCmdFuel stBase afterCmds
      | .error _ => runCmds maxCmdFuel stBase afterCmds
    | .firstMail gen =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      let parsed ← runAsk (do
        let j ← (cachedRespServer m.origin status respBody).json "GET" "/api/mail?limit=40" none none
        let items ← Vault.field (α := Array Json) j "items"
        let nextSeq ← Vault.field (α := Nat) j "next"
        return (items, nextSeq))
      match parsed with
      | .error f =>
        let (st1, cs1) := postFail stBase gen "first" f
        runCmds maxCmdFuel st1 cs1
      | .ok (items, nextSeq) =>
        let rows := items.toList.filterMap (MV.Row.ofItem? m.device.ring)
        let unknown := rows.any fun r => match r with
          | .ok { locked := some (e, _), .. } => (m.device.ring.at e).isNone
          | _ => false
        let last : MV.Edge :=
          if items.size < 40 then none
          else items.back?.bind fun i => do
            return (← (i.getObjValAs? Nat "arrived").toOption, ← (i.getObjValAs? String "id").toOption)
        let nowMs ← currentNowMs
        let hs : List MV.Host := [
          .mail gen rows items.toList (some nextSeq) (some last) false,
          .synced gen { at' := nowMs, why := "first mail", got := items.size, ended := "done" }
        ]
        let stA := { stBase with model := { stBase.model with now := nowMs } }
        let (st1, cs1) := applyHostMsgs stA hs
        let st2 := enqueueFactJobs st1 m gen
        let st3 :=
          if unknown then
            enqueueAsyncJob st2 (mkJsonJob m.origin "GET" "/api/keys" (some m.device.secret) none true (.keysRefresh [.first gen]))
          else st2
        runCmds maxCmdFuel st3 cs1
    | .syncLog gen why seq gotAcc pagesLeft =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      let parsed ← runAsk (do
        let j ← (cachedRespServer m.origin status respBody).json "GET" "/api/log" none none
        let items ← Vault.field (α := Array Json) j "items"
        let next ← Vault.field (α := Nat) j "next"
        let more ← Vault.field (α := Bool) j "more"
        let drafts := (j.getObjValAs? Bool "drafts").toOption == some true
        return (items, next, more, drafts))
      match parsed with
      | .error f =>
        let (st1, cs1) := postFail stBase gen "sync" f
        runCmds maxCmdFuel st1 cs1
      | .ok (items, next, more, drafts) =>
        let got' := gotAcc + items.size
        let rows := items.toList.filterMap (MV.Row.ofItem? m.device.ring)
        let mut hs : List MV.Host := []
        if items.size > 0 || next != seq then
          hs := hs ++ [.mail gen rows items.toList (some next) none more]
        if drafts then
          hs := hs ++ [.stale gen]
        let (st1, cs1) := applyHostMsgs stBase hs
        if more && pagesLeft > 1 then
          let st2 := enqueueAsyncJob st1 (mkJsonJob m.origin "GET" s!"/api/log?after={next}&limit=100" (some m.device.secret) none true (.syncLog gen why next got' (pagesLeft - 1)))
          runCmds maxCmdFuel st2 cs1
        else
          let nowMs ← currentNowMs
          let (st2, cs2) := applyHostMsgs { st1 with model := { st1.model with now := nowMs } }
            [.synced gen { at' := nowMs, why, got := got', ended := "done" }]
          let st3 := enqueueFactJobs st2 m gen
          runCmds maxCmdFuel st3 (cs1 ++ cs2)
    | .moreList gen l =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      let parsed ← runAsk (do
        let j ← (cachedRespServer m.origin status respBody).json "GET" "/api/list" none none
        return (← Vault.field (α := Array Json) j "items", edgeOf j))
      match parsed with
      | .error f =>
        let (st1, cs1) := postFail stBase gen "more" f
        runCmds maxCmdFuel st1 cs1
      | .ok (items, edge) =>
        let rows := items.toList.filterMap (MV.Row.ofItem? m.device.ring)
        let (st1, cs1) := applyHostMsgs stBase [.paged gen l rows items.toList edge]
        runCmds maxCmdFuel st1 cs1
    | .fetchObj gen r a =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      let s := cachedRespServer m.origin status respBody
      let me : Vault.Session := { credential := m.device.secret, ring := m.device.ring }
      match ← runAsk (Vault.opening s me r.id (first := 131072)) with
      | .error f =>
        let (st1, cs1) := postFail stBase gen "letter" f
        runCmds maxCmdFuel st1 cs1
      | .ok o =>
        let stCached := { stBase with bodies := cacheBody stBase.bodies r.id o }
        match ((o.part 0).bind String.fromUTF8?).bind (Json.parse · |>.toOption) with
        | none =>
          let (st1, cs1) := postFail stCached gen "letter" ⟨"damaged", "This message could not be opened. The others are not touched."⟩
          runCmds maxCmdFuel st1 cs1
        | some body =>
          let (l0, _) := MV.letterOf r.id body
          let l := match r.env with
            | some e =>
              let (v, label, offer) := judged a r e body
              { l0 with looks := some v, label, offer, ready := true }
            | none => { l0 with ready := true }
          let (st1, cs1) := applyHostMsgs stCached [.letter gen l]
          runCmds maxCmdFuel st1 cs1
    | .sendOp gen opId =>
      match ← parseJsonResp origin status respBody with
      | .ok j =>
        let skipped := (j.getObjValAs? (Array Json) "skipped").toOption.getD #[]
        let whys := (skipped.toList.filterMap fun k => (k.getObjValAs? String "why").toOption.map whyText).filter (!·.isEmpty)
        let changed := (j.getObjValAs? (List String) "changed").toOption.getD []
        let (st1, cs1) := applyHostMsgs stBase [.acked gen opId changed whys.length (whys.headD "")]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        if MV.waits f.code || f.code == "revoked" || f.code == "refused" || f.code == "no-credential" then
          let (st1, cs1) := postFail stBase gen "send" f
          runCmds maxCmdFuel st1 cs1
        else
          let (st1, cs1) := applyHostMsgs stBase [.acked gen opId [] 1 s!"The vault did not do that. {f.advice}"]
          runCmds maxCmdFuel st1 cs1
    | .sweepCount gen =>
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "GET" "/api/sweep" none none
        return (← Vault.field (α := Nat) j "count", ← Vault.field (α := Nat) j "toread"))
      match parsed with
      | .ok (cnt, tr) =>
        let (st1, cs1) := applyHostMsgs stBase [.sweepable gen cnt tr]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "count" f
        runCmds maxCmdFuel st1 cs1
    | .sweepOp gen op =>
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "POST" "/api/ops" none none
        Vault.field (α := List String) j "changed")
      match parsed with
      | .ok ch =>
        let (st1, cs1) := applyHostMsgs stBase [.swept gen op ch]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "sweep" f
        runCmds maxCmdFuel st1 cs1
    | .draftsList gen =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      let parsed ← runAsk (do
        let j ← (cachedRespServer m.origin status respBody).json "GET" "/api/drafts" none none
        Vault.field (α := List Json) j "drafts")
      match parsed with
      | .ok items =>
        let ds := items.filterMap (MV.Theirs.ofJson? m.device.ring)
        let (st1, cs1) := applyHostMsgs stBase [.drafts gen ds]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "drafts" f
        runCmds maxCmdFuel st1 cs1
    | .postDraft gen id edits =>
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "POST" "/api/drafts" none none
        Vault.field (α := Nat) j "version")
      match parsed with
      | .ok ver =>
        let (st1, cs1) := applyHostMsgs stBase [.posted gen id edits ver]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "post" f
        runCmds maxCmdFuel st1 cs1
    | .dropDraft gen id =>
      match ← parseJsonResp origin status respBody with
      | .ok _ =>
        let (st1, cs1) := applyHostMsgs stBase [.dropped gen id]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "drop" f
        runCmds maxCmdFuel st1 cs1
    | .deliverSend gen id sending =>
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "POST" "/api/send" none none
        return (← Vault.field (α := String) j "state", (j.getObjValAs? String "code").toOption.getD ""))
      match parsed with
      | .ok (state, code) =>
        let (st1, cs1) := applyHostMsgs stBase [.sent gen id sending state code]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "deliver" f
        runCmds maxCmdFuel st1 cs1
    | .saySettle gen id sending =>
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "POST" "/api/send/settle" none none
        return (← Vault.field (α := String) j "state", (j.getObjValAs? String "code").toOption.getD ""))
      match parsed with
      | .ok (state, code) =>
        let (st1, cs1) := applyHostMsgs stBase [.closed, .sent gen id sending state code]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "say" f
        runCmds maxCmdFuel st1 cs1
    | .healthGet gen =>
      let nowMs ← currentNowMs
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "GET" "/api/health" none none
        let needs := (← Vault.field (α := List Json) j "needs").filterMap fun n => do
          return { what := ← (n.getObjValAs? String "what").toOption
                   which := (n.getObjValAs? String "which").toOption.getD ""
                   since := (n.getObjValAs? Nat "since").toOption
                   n := (n.getObjValAs? Nat "n").toOption.getD 0 }
        let week := ["direct", "gmail", "import", "again"].filterMap fun k =>
          ((j.getObjVal? "week").toOption.bind fun w => (w.getObjValAs? Nat k).toOption).map (k, ·)
        return ({ needs, week, checked := (j.getObjValAs? Nat "checked").toOption, asked := nowMs,
                  held := ← Vault.field j "held", expiring := ← Vault.field j "expiring" } : MV.Health))
      match parsed with
      | .ok h =>
        let (st1, cs1) := applyHostMsgs stBase [.health gen h]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "health" f
        runCmds maxCmdFuel st1 cs1
    | .gmailGet gen =>
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "GET" "/api/gmail" none none
        return (← Vault.field (α := List Json) j "accounts").filterMap fun a => do
          return ({ address := ← (a.getObjValAs? String "address").toOption
                    lapsed := (a.getObjValAs? String "state").toOption != some "on"
                    fetched := (a.getObjValAs? Nat "okAt").toOption
                    listed := (a.getObjValAs? Nat "listed").toOption.getD 0
                    doubts := (a.getObjValAs? Nat "doubts").toOption.getD 0 } : MV.Gmail))
      match parsed with
      | .ok gs =>
        let (st1, cs1) := applyHostMsgs stBase [.gmail gs]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "gmail" f
        runCmds maxCmdFuel st1 cs1
    | .devicesGet gen =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      match ← runAsk (Vault.holders (cachedRespServer m.origin status respBody) m.device.secret) with
      | .ok (_, all) =>
        let ps := all.toList.map fun h =>
          ({ id := h.id, kind := h.kind, name := h.name, seen := h.seen, abilities := h.abilities } : MV.Peer)
        let (st1, cs1) := applyHostMsgs stBase [.devices ps]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "devices" f
        runCmds maxCmdFuel st1 cs1
    | .setPrefPost gen =>
      match ← parseJsonResp origin status respBody with
      | .ok r =>
        let (st1, cs1) := applyHostMsgs stBase [.prefs (prefsOf r)]
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "prefs" f
        runCmds maxCmdFuel st1 cs1
    | .factSenders gen =>
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "GET" "/api/senders" none none
        let accounts := (← Vault.field (α := List Json) j "accounts").filterMap fun a => do
          return (← (a.getObjValAs? String "address").toOption, (a.getObjValAs? String "state").toOption == some "on")
        return ({ domains := ← Vault.field j "domains", accounts, addresses := ← Vault.field j "addresses" } : MV.Senders))
      match parsed with
      | .ok senders =>
        let (st1, cs1) := applyHostMsgs stBase [.senders gen senders]
        runCmds maxCmdFuel st1 cs1
      | .error _ => kickAsyncQueue stBase
    | .factRulings gen withClosed withNudge =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      let parsed ← runAsk (do
        let j ← (cachedRespServer m.origin status respBody).json "GET" "/api/rulings" none none
        let r ← Vault.field (α := Json) j "rulings"
        return rulingsOf m.device.ring r)
      match parsed with
      | .ok rs =>
        let st1 := enqueueAsyncJob stBase (mkJsonJob m.origin "GET" "/api/boxes" (some m.device.secret) none withClosed (.factBoxes gen rs withClosed withNudge))
        kickAsyncQueue st1
      | .error f =>
        if withClosed then
          let (st1, cs1) := postFail stBase gen "rule" f
          runCmds maxCmdFuel st1 cs1
        else kickAsyncQueue stBase
    | .factBoxes gen rulings withClosed withNudge =>
      let parsed ← runAsk (do
        let j ← (cachedRespServer origin status respBody).json "GET" "/api/boxes" none none
        return (← Vault.field (α := List Json) j "boxes").filterMap fun x =>
          (x.getObjValAs? String "address").toOption)
      match parsed with
      | .ok bs =>
        let hs : List MV.Host :=
          (if withClosed then [.closed] else []) ++ [.sorted gen rulings bs] ++ (if withNudge then [.nudge gen] else [])
        let (st1, cs1) := applyHostMsgs stBase hs
        runCmds maxCmdFuel st1 cs1
      | .error f =>
        if withClosed then
          let (st1, cs1) := postFail stBase gen "rule" f
          runCmds maxCmdFuel st1 cs1
        else kickAsyncQueue stBase
    | .factCounts gen =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      match ← parseJsonResp m.origin status respBody with
      | .ok c =>
        let st1 := enqueueAsyncJob stBase (mkJsonJob m.origin "GET" "/api/prefs" (some m.device.secret) none false (.factPrefs gen (countsOf c)))
        kickAsyncQueue st1
      | .error _ => kickAsyncQueue stBase
    | .factPrefs gen counts =>
      match ← parseJsonResp origin status respBody with
      | .ok p =>
        let (st1, cs1) := applyHostMsgs stBase [.facts gen counts (prefsOf p)]
        runCmds maxCmdFuel st1 cs1
      | .error _ => kickAsyncQueue stBase
    | .rulePost gen =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      match ← parseJsonResp m.origin status respBody with
      | .ok _ =>
        let st1 := enqueueAsyncJob stBase (mkJsonJob m.origin "GET" "/api/rulings" (some m.device.secret) none true (.factRulings gen true false))
        kickAsyncQueue st1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "rule" f
        runCmds maxCmdFuel st1 cs1
    | .boxPost gen =>
      let some m := stBase.mine | return ← kickAsyncQueue stBase
      match ← parseJsonResp m.origin status respBody with
      | .ok _ =>
        let st1 := enqueueAsyncJob stBase (mkJsonJob m.origin "GET" "/api/rulings" (some m.device.secret) none true (.factRulings gen true true))
        kickAsyncQueue st1
      | .error f =>
        let (st1, cs1) := postFail stBase gen "rule" f
        runCmds maxCmdFuel st1 cs1
    | .unlockRecipe gen uOrigin passphrase was name =>
      let s := cachedRespServer uOrigin status respBody
      match ← runAsk (do
        let (salt, rounds) ← Vault.recipe s
        let o ← match Vault.settle passphrase with
          | .error e => Vault.fail "bad-passphrase" e
          | .ok p => match Vault.Opener.ofPassphrase p salt rounds with
            | some o => pure o
            | none => Vault.fail "unavailable" "The passphrase could not be worked into a key."
        return o) with
      | .error f =>
        let (st1, cs1) := postFail stBase gen "unlock" f
        runCmds maxCmdFuel st1 cs1
      | .ok o =>
        let body := Json.mkObj [("by", Json.str o.by'), ("proof", Vault.toBase64 o.proof)]
        let st1 := enqueueAsyncJob stBase (mkJsonJob uOrigin "POST" "/api/unlock" none (some body) true (.unlockPost gen uOrigin was name o))
        kickAsyncQueue st1
    | .unlockPost gen uOrigin was name o =>
      let s := cachedRespServer uOrigin status respBody
      match ← runAsk (do
        let me ← Vault.unlock s o
        let _ ← (CryptoKit.PrivateKey.deleteHardware mvHwDeviceKeyId : IO _)
        let hwKey ← match ← (CryptoKit.PrivateKey.createHardware mvHwDeviceKeyId : IO _) with
          | some k => pure k
          | none => (CryptoKit.PrivateKey.generate : IO _)
        let devId ← (Vault.newId : IO _)
        let devSec ← (CryptoKit.random 32 : IO _)
        let d : Vault.Device := { id := devId, secret := devSec, key := hwKey, ring := me.ring }
        let keys ← Vault.lockAll me.ring [(d.id, d.key.publicKey)]
        return (d, keys)) with
      | .error f =>
        let (st1, cs1) := postFail stBase gen "unlock" f
        runCmds maxCmdFuel st1 cs1
      | .ok (d, keys) =>
        let body := Json.mkObj <|
          [("by", Json.str o.by'), ("proof", Vault.toBase64 o.proof),
           ("device", Vault.noteOf d.id name d.key.publicKey d.secret),
           ("keys", Json.arr keys)] ++
          (if !was.isEmpty then [("was", Json.str was)] else [])
        let st1 := enqueueAsyncJob stBase (mkJsonJob uOrigin "POST" "/api/devices" none (some body) true (.unlockDevices gen uOrigin name d))
        kickAsyncQueue st1
    | .unlockDevices gen uOrigin name d =>
      match ← parseJsonResp uOrigin status respBody with
      | .error f =>
        let (st1, cs1) := postFail stBase gen "unlock" f
        runCmds maxCmdFuel st1 cs1
      | .ok _ =>
        let st1 := enqueueAsyncJob stBase (mkJsonJob uOrigin "GET" "/api/keys" (some d.secret) none true (.unlockKeys gen uOrigin name d))
        kickAsyncQueue st1
    | .unlockKeys gen uOrigin name d =>
      match ← parseJsonResp uOrigin status respBody with
      | .error f =>
        let (st1, cs1) := postFail stBase gen "unlock" f
        runCmds maxCmdFuel st1 cs1
      | .ok kj =>
        let cleanO := cleanOriginUrl uOrigin
        let _ ← hvcKvPut "mv_origin" cleanO.toUTF8
        let _ ← hvcKvPut "mv_device_id" d.id.toUTF8
        let _ ← hvcKvPut "mv_device_secret" d.secret
        if d.key.isHardware then
          let _ ← hvcKvDel "mv_device_key"
          let _ ← hvcKvPut "mv_device_key_id" mvHwDeviceKeyId.toUTF8
        else
          let _ ← hvcKvPut "mv_device_key" d.key.toBytes
        let _ ← hvcKvPut "mv_device_name" name.toUTF8
        let _ ← hvcKvPut "mv_keys_json" kj.compress.toUTF8
        let stU := { stBase with mine := some { origin := cleanO, device := d } }
        let (st1, cs1) := applyHostMsgs stU [.unlocked gen d.id {}]
        runCmds maxCmdFuel st1 cs1

/-! ## Initialization (Instant First-Frame: Zero Blocking Network Calls!) -/

@[export ln_uk_init_state]
def initState : BaseIO MvEl1State := do
  let origin ← kvGetStr "mv_origin"
  let nameRaw ← kvGetStr "mv_device_name"
  let name := if nameRaw.isEmpty then "Silo Phone" else nameRaw
  let devId ← kvGetStr "mv_device_id"
  let devSec ← hvcKvGet "mv_device_secret"
  let hwKeyIdRaw ← kvGetStr "mv_device_key_id"
  let hwKeyId := if hwKeyIdRaw.isEmpty then mvHwDeviceKeyId else hwKeyIdRaw
  let hwKeyOpt : Option CryptoKit.PrivateKey ←
    match ← (CryptoKit.PrivateKey.loadHardware hwKeyId : IO (Option CryptoKit.PrivateKey)).toBaseIO with
    | .ok opt => pure opt
    | .error _ => pure none
  let privKeyOpt : Option CryptoKit.PrivateKey ←
    match hwKeyOpt with
    | some hk => pure (some hk)
    | none =>
      let devKeyBytes ← hvcKvGet "mv_device_key"
      pure (CryptoKit.PrivateKey.ofBytes? devKeyBytes)
  let nowMs ← currentNowMs
  let zoneMs ← readZoneMs
  let nonceBytes ← hvcRngBytes 8
  let nonce := if nonceBytes.size == 8 then Vault.hexOf nonceBytes else "0000000000000000"

  match privKeyOpt with
  | some privKey =>
    if !origin.isEmpty && !devId.isEmpty && devSec.size == 32 then
      let netSt ← hvcNetStatus
      let dhcpUp := (netSt &&& 2) != 0
      let baseDev : Vault.Device := { id := devId, secret := devSec, key := privKey, ring := [] }
      let cachedKeys ← hvcKvGet "mv_keys_json"
      let cachedRing : Vault.Ring :=
        match (String.fromUTF8? cachedKeys).bind (Json.parse · |>.toOption) with
        | some kj =>
          match Id.run (do
            let mut ring : Vault.Ring := []
            for k in (kj.getObjValAs? (Array Json) "keys").toOption.getD #[] do
              let some n := (k.getObjValAs? Nat "epoch").toOption | continue
              let some pubB := (k.getObjValAs? String "public").toOption.bind Vault.ofBase64? | continue
              let some sealB := (k.getObjValAs? String "sealed").toOption.bind Vault.ofBase64? | continue
              if let some e := Vault.Epoch.unlock n ⟨pubB⟩ devId privKey sealB then
                ring := e :: ring
            return ring) with
          | r => r
        | none => []
      let mine : MineState := { origin, device := { baseDev with ring := cachedRing } }
      let st0 : MvEl1State := { mine := some mine, netOnline := dhcpUp, provisionedOrigin := origin }
      let (m1, cs1) := MV.stepAll (.host (.booted "phone" origin name devId true nonce (some {}) [] {} nowMs zoneMs)) st0.model
      if dhcpUp then
        if cachedRing.isEmpty then
          -- Fetch keys asynchronously first, then run startup cmds — frame 1 renders immediately!
          let stQ := enqueueAsyncJob { st0 with model := m1 } (mkJsonJob origin "GET" "/api/keys" (some devSec) none true (.keysRefresh cs1))
          kickAsyncQueue stQ
        else
          runCmds maxCmdFuel { st0 with model := m1 } cs1
      else
        return { st0 with model := { m1 with fetching := false, syncing := false, net := .offline } }
    else
      let netSt ← hvcNetStatus
      let dhcpUp := (netSt &&& 2) != 0
      let (m1, cs1) := MV.stepAll (.host (.booted "phone" origin name "" false nonce none [] {} nowMs zoneMs)) {}
      runCmds maxCmdFuel { model := m1, netOnline := dhcpUp, provisionedOrigin := origin } cs1
  | none =>
    let netSt ← hvcNetStatus
    let dhcpUp := (netSt &&& 2) != 0
    let (m1, cs1) := MV.stepAll (.host (.booted "phone" origin name "" false nonce none [] {} nowMs zoneMs)) {}
    runCmds maxCmdFuel { model := m1, netOnline := dhcpUp, provisionedOrigin := origin } cs1

/-! ## Silo View Adaptation (Nav Bar Budgeting + Back to Silo + Inline Keyboard) -/

private def exitMsg : MV.Msg := .host (.test "__silo_exit" "")

private def kbdBtn (lbl cmd : String) (role : ButtonRole := .secondary) : Html MV.Msg :=
  .button lbl role (some (.host (.test "__kbd" cmd)))

private def repeatBulletStr (n : Nat) : String := Id.run do
  let mut out := ""
  for _ in [:n] do
    out := out.push '•'
  return out

private def kbdSection (st : MvEl1State) : Html MV.Msg :=
  let r0 := ["1","2","3","4","5","6","7","8","9","0"]
  let rowsList : List (List String) :=
    if st.kbdSymbols then
      [ r0
      , ["!","@","#","$","%","^","&","*","(",")"]
      , ["-","_","=","+","[","]","{","}","\\","|","~"]
      , [";",":","'","\"",",",".","<",">","/","?","<="]
      , if st.kbdMulti then ["abc","`","SPC","RET","CLR","OK"] else ["abc","`","SPC","CLR","OK"] ]
    else if st.kbdUpper then
      [ r0
      , ["Q","W","E","R","T","Y","U","I","O","P"]
      , ["A","S","D","F","G","H","J","K","L"]
      , ["aa","Z","X","C","V","B","N","M","<="]
      , if st.kbdMulti then ["SYM","SPC","RET","CLR","OK"] else ["SYM","SPC","CLR","OK"] ]
    else
      [ r0
      , ["q","w","e","r","t","y","u","i","o","p"]
      , ["a","s","d","f","g","h","j","k","l"]
      , ["Aa","z","x","c","v","b","n","m","<="]
      , if st.kbdMulti then ["SYM","SPC","RET","CLR","OK"] else ["SYM","SPC","CLR","OK"] ]
  let rows : List (Html MV.Msg) := rowsList.map fun ks =>
    .row (ks.map fun k => kbdBtn k k (if k == "OK" then .primary else .secondary))
  let singleLine := String.ofList (st.kbdText.toList.map fun c => if c == '\n' then ' ' else c)
  let rawDisp :=
    if st.kbdSecure then repeatBulletStr st.kbdText.length
    else singleLine
  let disp :=
    if rawDisp.length > 26 then "..." ++ (rawDisp.drop (rawDisp.length - 23)).toString
    else rawDisp
  let hdr :=
    if st.kbdLabel.isEmpty then s!"Keyboard: {disp}_"
    else s!"{st.kbdLabel}: {disp}_"
  let hint :=
    if st.kbdMulti then "Aa/aa: case | SYM/abc: symbols | RET: newline | <=: del"
    else "Aa/aa: case | SYM/abc: symbols | <=: del"
  .section hdr hint rows

private partial def attachKbdToList (kbd : Html MV.Msg) : List (Html MV.Msg) → List (Html MV.Msg) × Bool
  | [] => ([], false)
  | c :: cs =>
    match attachKbdToList kbd cs with
    | (cs', true) => (c :: cs', true)
    | (_, false) =>
      match c with
      | .sheet t d scs lt sz =>
        let (scs', ok) := attachKbdToList kbd scs
        if ok then (.sheet t d scs' lt sz :: cs, true) else (.sheet t d (scs ++ [kbd]) lt sz :: cs, true)
      | .list items => (.list (items ++ [kbd]) :: cs, true)
      | other => (other :: cs, false)

private def attachKbdToChildren (cs : List (Html MV.Msg)) (st : MvEl1State) : List (Html MV.Msg) :=
  if st.kbdPath.isNone then cs
  else
    let kbd := kbdSection st
    let (cs', ok) := attachKbdToList kbd cs
    if ok then cs' else cs ++ [kbd]

private def compactActionLabel (s : String) : String :=
  match s with
  | "Search mail" => "Search"
  | "New message" => "Write"
  | "Expire now" => "Expire"
  | "Reply to all" => "Reply all"
  | "Not to read" => "Unread"
  | "Not snoozed" => "Unsnooze"
  | _ => s

private partial def compactBtn : Html MV.Msg → Html MV.Msg
  | .button lbl _ onClick => .button (compactActionLabel lbl) .secondary onClick
  | .identified id h => .identified id (compactBtn h)
  | .decorated d h => .decorated { d with symbol := "" } (compactBtn h)
  | other => other

private def chunk3 (xs : List (Html MV.Msg)) : List (List (Html MV.Msg)) :=
  match xs with
  | [] => []
  | [a] => [[a]]
  | [a, b] => [[a, b]]
  | a :: b :: c :: rest => [a, b, c] :: chunk3 rest
termination_by xs.length

private partial def extractToolbars (cs : List (Html MV.Msg)) : List (Html MV.Msg) × List (Html MV.Msg) :=
  match cs with
  | [] => ([], [])
  | c :: rest =>
    let (btnsRest, keepRest) := extractToolbars rest
    match c with
    | .toolbar tcs _ => (tcs ++ btnsRest, keepRest)
    | other => (btnsRest, other :: keepRest)

private def lockedStatusSection (st : MvEl1State) : List (Html MV.Msg) :=
  if st.model.phase != .locked then []
  else
    let netVal := if st.netOnline then "Connected" else "Offline (Settings)"
    let provVal :=
      if !st.provisionedOrigin.isEmpty then st.provisionedOrigin
      else if !st.model.origin.isEmpty then "Manual URL"
      else "Not provisioned ('GM' or type URL)"
    let hint :=
      if st.model.origin.isEmpty || st.model.passphrase.isEmpty then
        [Html.tone .secondary (.text "Enter Vault address and Passphrase to enable Unlock." .footnote)]
      else if !st.netOnline then
        [Html.tone .warning (.text "Network is offline — connect Wi-Fi or Cellular in Silo Settings before unlocking." .footnote)]
      else []
    [.section "Connection & Setup" ""
      ([ .labeled "Network" netVal
       , .labeled "Vault Config" provVal ] ++ hint)]

private def siloizeStr (s : String) : String :=
  if s == "On this iPhone" then "On this phone"
  else s.replace "this iPhone" "this phone"

private partial def siloizeHtml : Html MV.Msg → Html MV.Msg
  | .identified id h => .identified id (siloizeHtml h)
  | .decorated d h => .decorated d (siloizeHtml h)
  | .section hdr ftr cs => .section (siloizeStr hdr) (siloizeStr ftr) (cs.map siloizeHtml)
  | .list cs => .list (cs.map siloizeHtml)
  | .col cs => .col (cs.map siloizeHtml)
  | .row cs => .row (cs.map siloizeHtml)
  | .sheet t d cs lt sz => .sheet (siloizeStr t) d (cs.map siloizeHtml) lt sz
  | .screen t b cs r lt d => .screen (siloizeStr t) b (cs.map siloizeHtml) r lt d
  | .text s st => .text (siloizeStr s) st
  | other => other

private partial def adaptForSilo (st : MvEl1State) : Html MV.Msg → Html MV.Msg
  | .identified id h => .identified id (adaptForSilo st h)
  | .decorated d h => .decorated d (adaptForSilo st h)
  | .screen title back cs onRefresh largeTitle depth =>
    let (tbBtns, contentCs) := extractToolbars cs
    let navBtns : List (Html MV.Msg) :=
      (if onRefresh.isSome then [.button "Sync" .plain onRefresh] else []) ++
      (if back.isNone then [.button "Silo" .plain (some exitMsg)] else [])
    let topBar : List (Html MV.Msg) := if navBtns.isEmpty then [] else [.toolbar navBtns]
    let actionRows : List (Html MV.Msg) :=
      (chunk3 (tbBtns.map compactBtn)).map fun grp => .row grp
    let bodyCs := attachKbdToChildren (actionRows ++ contentCs.map siloizeHtml ++ lockedStatusSection st) st
    .screen (siloizeStr title) back (topBar ++ bodyCs) onRefresh largeTitle depth
  | other => siloizeHtml other

@[export ln_uk_view_wire]
def viewWire (st : MvEl1State) : Html MV.Msg × Wire :=
  let v := adaptForSilo st (MV.view st.model)
  (v, v.toWire)

private partial def unwrapHtml : Html MV.Msg → Html MV.Msg
  | .identified _ h => unwrapHtml h
  | .decorated _ h => unwrapHtml h
  | h => h

private def isSecureInputKind : LeanNative.InputKind → Bool
  | .secure => true
  | _ => false

private def isMultiInputKind : LeanNative.InputKind → Bool
  | .multiline | .letter => true
  | _ => false

private def splitFirst (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | [] | [_] => none
  | first :: rest => some (first, sep ++ String.intercalate sep rest)

private def splitReplyQuote (s : String) : String × String :=
  match splitFirst s "\n\nOn " with
  | some (pre, suf) =>
    if (suf.splitOn " wrote:\n").length > 1 then (pre, suf)
    else (s, "")
  | none =>
    match splitFirst s "\n\n---------- Forwarded message ----------\n" with
    | some (pre, suf) => (pre, suf)
    | none => (s, "")

private def inputPropsAt (v : Html MV.Msg) (path : List Nat) (fallback : String) :
    String × Bool × Bool × String :=
  match v.at? path with
  | some h =>
    match unwrapHtml h with
    | .input k lbl pl val _ _ => (val, isSecureInputKind k, isMultiInputKind k, if lbl.isEmpty then pl else lbl)
    | .field pl val _ _ => (val, false, false, pl)
    | _ => (fallback, false, false, "")
  | none => (fallback, false, false, "")

private partial def collectInputPathsAux (h : Html MV.Msg) (revPath : List Nat) : List (List Nat) :=
  match unwrapHtml h with
  | .input .. | .field .. => [revPath.reverse]
  | node =>
    let cs := node.children
    let rec go (i : Nat) : List (Html MV.Msg) → List (List Nat)
      | [] => []
      | c :: rest => collectInputPathsAux c (i :: revPath) ++ go (i + 1) rest
    go 0 cs

private def collectInputPaths (v : Html MV.Msg) : List (List Nat) :=
  collectInputPathsAux v []

private def closeKbdState (st : MvEl1State) : MvEl1State :=
  { st with kbdPath := none, kbdText := "", kbdSuffix := "", kbdMulti := false, kbdSecure := false, kbdLabel := "" }

private def flushPendingSettle (st : MvEl1State) : BaseIO MvEl1State := do
  match st.pendingSettle with
  | none => return st
  | some (id, edits) =>
    let st0 := { st with pendingSettle := none }
    let (st1, cs1) := applyHostMsgs st0 [.settled id edits]
    runCmds maxCmdFuel st1 cs1

def openKbdWithSecure (st : MvEl1State) (v : Html MV.Msg) (path : List Nat) (fallbackVal : String) (wireIsSec : Bool) : MvEl1State :=
  let (realVal, isSecTree, isMulti, lbl) := inputPropsAt v path fallbackVal
  let isSec := isSecTree || wireIsSec || lbl == "Passphrase"
  let (editText, editSuffix) := if isMulti then splitReplyQuote realVal else (realVal, "")
  { st with kbdPath := some path, kbdText := editText, kbdSuffix := editSuffix, kbdMulti := isMulti, kbdSecure := isSec, kbdLabel := lbl }

@[export ln_uk_open_kbd]
def openKbd (st : MvEl1State) (v : Html MV.Msg) (path : List Nat) (fallbackVal : String) : MvEl1State :=
  openKbdWithSecure st v path fallbackVal false

@[export ln_uk_kbd_active]
def kbdActive (st : MvEl1State) : UInt8 :=
  if st.kbdPath.isSome then 1 else 0

@[export ln_uk_kbd_path]
def kbdPathList (st : MvEl1State) : List Nat :=
  st.kbdPath.getD []

@[export ln_uk_dispatch]
def dispatch (v : Html MV.Msg) (path : List Nat) (ev : LeanNative.Event) : Option MV.Msg :=
  v.dispatch path ev

private def setKbdTextAndDispatch (st : MvEl1State) (nextText : String) (v : Html MV.Msg) : BaseIO MvEl1State := do
  let st1 := { st with kbdText := nextText }
  let fullText := nextText ++ st.kbdSuffix
  match st.kbdPath with
  | none => return st1
  | some path =>
    match v.dispatch path (.input fullText) with
    | some appMsg =>
      let (m1, cs) := MV.stepAll appMsg st1.model
      runCmds maxCmdFuel { st1 with model := m1 } cs
    | none => return st1

private def applyKbdCmd (st : MvEl1State) (cmd : String) (v : Html MV.Msg) : BaseIO MvEl1State := do
  if cmd == "DONE" || cmd == "OK" then
    let stClosed := closeKbdState st
    return (← flushPendingSettle stClosed)
  if cmd == "Aa" then
    return { st with kbdUpper := true }
  if cmd == "aa" then
    return { st with kbdUpper := false }
  if cmd == "SYM" then
    return { st with kbdSymbols := true }
  if cmd == "123" || cmd == "abc" then
    return { st with kbdSymbols := if cmd == "abc" then false else !st.kbdSymbols }
  let nextText :=
    if cmd == "CLR" then ""
    else if cmd == "BKSP" || cmd == "DEL" || cmd == "<=" then String.ofList st.kbdText.toList.dropLast
    else if cmd == "SPC" then st.kbdText ++ " "
    else if cmd == "RET" then st.kbdText ++ "\n"
    else st.kbdText ++ cmd
  setKbdTextAndDispatch st nextText v

@[export ln_uk_key_event]
def handleKeyEvent (st : MvEl1State) (v : Html MV.Msg) (raw : ByteArray) : BaseIO MvEl1State := do
  if raw.size == 0 then return st
  let b0 := raw.get! 0
  if b0 == 0x1B then
    if st.kbdPath.isSome then
      return (← flushPendingSettle (closeKbdState st))
    return st
  if b0 == 0x09 then
    let stFlushed ← flushPendingSettle st
    let inputs := collectInputPaths v
    match inputs with
    | [] => return stFlushed
    | first :: _ =>
      let nextPath :=
        match stFlushed.kbdPath with
        | none => first
        | some cur =>
          let rec findNext : List (List Nat) → List Nat
            | [] => first
            | [p] => if p == cur then first else first
            | p :: q :: rest => if p == cur then q else findNext (q :: rest)
          findNext inputs
      return openKbd stFlushed v nextPath ""
  -- Ensure an active input field if typing printable chars/backspace without tapping first
  let mut curSt := st
  if curSt.kbdPath.isNone then
    match collectInputPaths v with
    | first :: _ => curSt := openKbd curSt v first ""
    | [] => return curSt
  if b0 == 0x08 || b0 == 0x7F then
    return (← applyKbdCmd curSt "<=" v)
  if b0 == 0x15 then
    return (← applyKbdCmd curSt "CLR" v)
  if b0 == 0x0D || b0 == 0x0A then
    if curSt.kbdMulti then
      return (← applyKbdCmd curSt "RET" v)
    let path := curSt.kbdPath.getD []
    let stClosed ← flushPendingSettle (closeKbdState curSt)
    match v.dispatch path .submit with
    | some appMsg =>
      let (m1, cs) := MV.stepAll appMsg stClosed.model
      return (← runCmds maxCmdFuel { stClosed with model := m1 } cs)
    | none => return stClosed
  -- Printable UTF-8 bytes (>= 0x20, != 0x7F)
  let filtered := ByteArray.mk (raw.data.filter fun b => b >= 0x20 && b != 0x7F)
  match String.fromUTF8? filtered with
  | some s =>
    if s.isEmpty then return curSt
    setKbdTextAndDispatch curSt (curSt.kbdText ++ s) v
  | none => return curSt

@[export ln_uk_step_state]
def stepState (st : MvEl1State) (v : Html MV.Msg) (msg : MV.Msg) : BaseIO MvEl1State := do
  let netSt ← hvcNetStatus
  let stNet := { st with netOnline := (netSt &&& 2) != 0 }
  match msg with
  | .host (.test "__silo_exit" _) =>
    hvcRequestExitSilo
    return stNet
  | .host (.test "__kbd" cmd) =>
    return (← applyKbdCmd stNet cmd v)
  | _ => pure ()
  let (m1, cs) := MV.stepAll msg stNet.model
  let m2 := if m1.letter.isSome then { m1 with asText := true } else m1
  -- Auto-close inline keyboard whenever a non-keyboard UI action / modal dismiss / screen change runs
  let stClosed : MvEl1State := { closeKbdState stNet with
    model := m2
    pendingSettle := if m2.editing.isSome then stNet.pendingSettle else none }
  runCmds maxCmdFuel stClosed cs

/-! ## Boot Self-Test (QEMU EL2 Stage-2 Gate) -/

private def hexDigit? (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87).toUInt8
  else none

private def parseHex (s : String) : ByteArray := go (s.toList.filterMap hexDigit?) .empty
where
  go : List UInt8 → ByteArray → ByteArray
    | a :: b :: rest, out => go rest (out.push (a * 16 + b))
    | _, out => out

private def flipByte (b : ByteArray) (i : Nat) : ByteArray :=
  b.set! i (b.get! i ^^^ 1)

private def testCryptoVectors : BaseIO Bool := do
  -- 1. SHA-256 (FIPS 180-4)
  let shaOk :=
    CryptoKit.sha256 "abc".toUTF8 == parseHex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
    CryptoKit.sha256 .empty == parseHex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  -- 2. HKDF-SHA256 (RFC 5869 Case 1) + bounds
  let ikm := parseHex (String.join (List.replicate 22 "0b"))
  let hkdfOk :=
    CryptoKit.hkdf ikm (parseHex "000102030405060708090a0b0c") (parseHex "f0f1f2f3f4f5f6f7f8f9") 42 ==
      some (parseHex "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865") &&
    (CryptoKit.hkdf ikm .empty .empty 0).isNone &&
    (CryptoKit.hkdf ikm .empty .empty 8161).isNone
  -- 3. PBKDF2-HMAC-SHA256 (RFC 7914 1 round + invalid-arg rejection + multi-round sanity)
  let pbk1 := (CryptoKit.SymmetricKey.ofPassword? "passwd".toUTF8 "salt".toUTF8 1).map (·.toBytes)
  let pbk2 := (CryptoKit.SymmetricKey.ofPassword? "passwd".toUTF8 "salt".toUTF8 2).map (·.toBytes)
  let pbkdfOk :=
    pbk1 == some (parseHex "55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc") &&
    pbk2.isSome && pbk2 != pbk1 &&
    (CryptoKit.SymmetricKey.ofPassword? .empty "salt".toUTF8 1).isNone &&
    (CryptoKit.SymmetricKey.ofPassword? "p".toUTF8 .empty 1).isNone &&
    (CryptoKit.SymmetricKey.ofPassword? "p".toUTF8 "salt".toUTF8 0).isNone &&
    (CryptoKit.SymmetricKey.ofPassword? "p".toUTF8 "salt".toUTF8 (2 ^ 32)).isNone
  -- 4. AES-256-GCM (McGrew & Viega test case 16)
  let gcmOk :=
    match CryptoKit.SymmetricKey.ofBytes? (parseHex "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308") with
    | none => false
    | some k =>
      let iv := parseHex "cafebabefacedbaddecaf888"
      let a := parseHex "feedfacedeadbeeffeedfacedeadbeefabaddad2"
      let p := parseHex "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"
      let c := parseHex "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f66276fc6ece0f4e1768cddf8853bb2d551b"
      k.seal iv a p == some c &&
      k.open iv a c == some p &&
      (k.open iv .empty c).isNone &&
      (k.open (flipByte iv 0) a c).isNone &&
      (k.open (iv.push 0) a c).isNone &&
      (k.seal (iv.push 0) a p).isNone &&
      (k.open iv a (flipByte c 0)).isNone &&
      (k.open iv a (flipByte c (c.size - 1))).isNone &&
      (k.open iv a (c.extract 0 (c.size - 1))).isNone
  -- 5. P-256 + RFC 9180 Appendix A.3.1 + MailVault Cloudflare Worker WebCrypto AES-256-GCM vector
  let skRm := parseHex "f3ce7fdae57e1a310d87f1ebbde6f328be0a99cdbcadf4d6589cf29de4b8ffd2"
  let pkRm := parseHex "04fe8c19ce0905191ebc298a9245792531f26f0cece2460639e8bc39cb7f706a826a779b4cf969b8a0e539c7f62fb3d30ad6aa8f80e30f1d128aafd68a2ce72ea0"
  let enc := parseHex "04a92719c6195d5085104f469a8b9814d5838ff72b60501e2c4466e5e67b325ac98536d7b61a1af4b78e5b7f951c0900be863c403ce65c9bfcb9382657222d18c4"
  let info := parseHex "4f6465206f6e2061204772656369616e2055726e"
  let aad0 := parseHex "436f756e742d30"
  let ct0 := parseHex "5ad590bb8baa577f8619db35a36311226a896e7342a6d836d8b7bcd2f20b6c7f9076ac232e3ab2523f39513434"
  let sealedWebCrypto := parseHex "04a92719c6195d5085104f469a8b9814d5838ff72b60501e2c4466e5e67b325ac98536d7b61a1af4b78e5b7f951c0900be863c403ce65c9bfcb9382657222d18c4518c46e6810fbc55362f7d5995b0f54339d93664ca44e5c74d0f289c4f7983b4781b193de04ad3319f177244de"
  let pt := parseHex "4265617574792069732074727574682c20747275746820626561757479"
  let hpkeVecOk :=
    match CryptoKit.PrivateKey.ofBytes? skRm with
    | none => false
    | some r =>
      r.publicKey.bytes == pkRm &&
      r.openWithSuiteOfRFC9180A3 info aad0 (enc ++ ct0) == some pt &&
      r.open info aad0 sealedWebCrypto == some pt &&
      (r.openWithSuiteOfRFC9180A3 .empty aad0 (enc ++ ct0)).isNone &&
      (r.openWithSuiteOfRFC9180A3 info .empty (enc ++ ct0)).isNone &&
      (r.open info aad0 (enc ++ ct0)).isNone &&
      (CryptoKit.PrivateKey.ofBytes? (ByteArray.mk (Array.replicate 32 0))).isNone &&
      (CryptoKit.PrivateKey.ofBytes? (skRm.extract 0 31)).isNone
  -- 6. Fresh HPKE seal/open + tamper & off-curve rejection
  let hpkeRtOk ← match ← (do
    let me ← CryptoKit.PrivateKey.generate
    let other ← CryptoKit.PrivateKey.generate
    let msg := "Proof pages for the autumn catalogue".toUTF8
    let some s1 ← me.publicKey.seal info aad0 msg | return false
    let some s2 ← me.publicKey.seal info aad0 msg | return false
    let badOffCurve ← (CryptoKit.PublicKey.mk (flipByte me.publicKey.bytes 40)).seal info aad0 msg
    let badEmpty ← (CryptoKit.PublicKey.mk .empty).seal info aad0 msg
    return s1.size == msg.size + 81 &&
      s1 != s2 &&
      me.open info aad0 s1 == some msg &&
      (other.open info aad0 s1).isNone &&
      (me.open info aad0 (flipByte s1 0)).isNone &&
      (me.open info aad0 (flipByte s1 (s1.size - 1))).isNone &&
      badOffCurve.isNone && badEmpty.isNone : IO Bool).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  let ok := shaOk && hkdfOk && pbkdfOk && gcmOk && hpkeVecOk && hpkeRtOk
  hvcLog s!"[MAILVAULT/CRYPTO] p256 sha={shaOk} hkdf={hkdfOk} pbkdf={pbkdfOk} gcm={gcmOk} rfc9180_a3_webcrypto={hpkeVecOk} rt={hpkeRtOk}\n"
  return ok

private def testVaultRoundTrip : BaseIO Bool := do
  match ← (do
    let ep ← Vault.Epoch.begin 1
    let dev ← CryptoKit.PrivateKey.generate
    let holderId := "0123456789abcdef0123456789abcdef"
    let some lockedKey ← ep.lock holderId dev.publicKey | return false
    let some unlockedEp := Vault.Epoch.unlock 1 ep.key.publicKey holderId dev lockedKey | return false
    let ring : Vault.Ring := [unlockedEp]
    let msgId := "abcdef0123456789abcdef0123456789"
    -- Envelope seal + open
    let envJson := Json.mkObj [
      ("from", Json.mkObj [("name", "Ada"), ("address", "ada@example.com")]),
      ("to", Json.arr #[Json.mkObj [("name", "Alex"), ("address", "alex@wuli.nu")]]),
      ("cc", Json.arr #[]),
      ("more", toJson (0 : Nat)),
      ("subject", "Hello from Silo P-256"),
      ("preview", "Pure Lean HPKE on ARM64 EL1"),
      ("attachments", Json.arr #[]),
      ("unparsed", Json.bool false)
    ]
    let some sealedEnv ← ep.key.publicKey.seal "MailVault 3".toUTF8 s!"envelope\n{msgId}\n1".toUTF8 envJson.compress.toUTF8 | return false
    let envOk := match Vault.openEnvelope ring msgId 1 sealedEnv >>= MV.Env.ofJson? with
      | some e => e.subject == "Hello from Silo P-256" && e.sender.address == "ada@example.com"
      | none => false
    -- Object seal + open + MV.letterOf
    let bodyJson := Json.mkObj [
      ("text", "First paragraph on Silo.\n\nSecond paragraph."),
      ("html", "<p>HTML body</p>"),
      ("headers", Json.arr #[])
    ]
    let some obj ← Vault.sealObject ep msgId [("body.json", "application/json", bodyJson.compress.toUTF8)] | return false
    let objOk := match Vault.openObject ring msgId obj with
      | none => false
      | some opened =>
        match (opened.part 0 >>= String.fromUTF8?) >>= (Json.parse · |>.toOption) with
        | none => false
        | some bj =>
          let (ltr, _) := MV.letterOf msgId bj
          ltr.text == "First paragraph on Silo.\n\nSecond paragraph." && !ltr.html.isEmpty
    return envOk && objOk : IO Bool).toBaseIO with
  | .ok b =>
    hvcLog s!"[MAILVAULT/VAULT] e2ee_roundtrip={b}\n"
    return b
  | .error _ => return false

private def strContains (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def testCapBrokerAndIsolation : BaseIO Bool := do
  -- 1. random.bytes over CapBroker (HVC 0x0200)
  let r1 ← hvcRngBytes 32
  let r2 ← hvcRngBytes 32
  let rngOk := r1.size == 32 && r2.size == 32 && r1 != r2
  -- 2. keychain.{set,get,delete} namespaced under nu.wuli.mailvault
  let kvSetOk := (← hvcKvPut "__mv_selftest_kv" "silo-cap-ok".toUTF8) != 0
  let kvGetVal ← hvcKvGet "__mv_selftest_kv"
  let kvDelOk := (← hvcKvDel "__mv_selftest_kv") != 0
  let kvGoneVal ← hvcKvGet "__mv_selftest_kv"
  let kcOk := kvSetOk && kvGetVal == "silo-cap-ok".toUTF8 && kvDelOk && kvGoneVal.isEmpty
  -- 3. clock.now & clock.timezone over CapBroker
  let clkRaw ← capRawCall "clock.now" "{}"
  let tzRaw ← capRawCall "clock.timezone" "{}"
  let clkOk := strContains clkRaw "\"monoMs\":" && strContains tzRaw "\"id\":"
  -- 4. Hardware P-256 Device.key lifecycle via CapBroker key.{create,public,agree,delete}
  let hwTestId := "__mv_selftest_hw_dev"
  let hwOk ← match ← (do
    let _ ← CryptoKit.PrivateKey.deleteHardware hwTestId
    let some hwDev ← CryptoKit.PrivateKey.createHardware hwTestId | return false
    let some hwLoaded ← CryptoKit.PrivateKey.loadHardware hwTestId | return false
    if !hwDev.isHardware || !hwDev.toBytes.isEmpty || hwDev.publicKey != hwLoaded.publicKey then
      let _ ← CryptoKit.PrivateKey.deleteHardware hwTestId
      return false
    let ep ← Vault.Epoch.begin 7
    let holderId := "fedcba9876543210fedcba9876543210"
    let some lockedKey ← ep.lock holderId hwDev.publicKey | do
      let _ ← CryptoKit.PrivateKey.deleteHardware hwTestId
      return false
    let some unlockedEp := Vault.Epoch.unlock 7 ep.key.publicKey holderId hwLoaded lockedKey | do
      let _ ← CryptoKit.PrivateKey.deleteHardware hwTestId
      return false
    let epMatches := unlockedEp.key.publicKey == ep.key.publicKey && !unlockedEp.key.isHardware
    let delOk ← CryptoKit.PrivateKey.deleteHardware hwTestId
    let goneOpt ← CryptoKit.PrivateKey.loadHardware hwTestId
    return epMatches && delOk && goneOpt.isNone : IO Bool).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  -- 5. Cross-app isolation & manifest gating: nu.wuli.mailvault MUST NOT access Winnow secrets or cam/audio/ble
  let winnowKc ← capRawCall "keychain.get" "{\"service\":\"com.btcswift.app\",\"key\":\"signet_mnemonic\"}"
  let camDeny ← capRawCall "camera.list" "{}"
  let audDeny ← capRawCall "audio.open" "{\"direction\":\"duplex\"}"
  let bleDeny ← capRawCall "ble.state" "{}"
  let httpDeny ← capRawCall "http.get" "{\"url\":\"https://evil.example.invalid/steal\"}"
  let isoOk :=
    strContains winnowKc "-25300" &&
    strContains camDeny "\"kind\":\"denied\"" &&
    strContains audDeny "\"kind\":\"denied\"" &&
    strContains bleDeny "\"kind\":\"denied\"" &&
    strContains httpDeny "\"origin-denied\""
  let ok := rngOk && kcOk && clkOk && hwOk && isoOk
  hvcLog s!"[MAILVAULT/CAPBROKER] rng={rngOk} kc={kcOk} clk={clkOk} hw_p256={hwOk} iso={isoOk}\n"
  return ok

@[export ln_uk_boot_self_test]
def bootSelfTest : BaseIO UInt64 := do
  -- Bit 0: Unified CapBroker (random.bytes, keychain.*, clock.*, hw key.{create,public,agree,delete}, isolation)
  let tCap ← testCapBrokerAndIsolation
  -- Bit 1: Pure-Lean CryptoKit RFC 9180 A.3.1 + WebCrypto AES-256-GCM + AES-GCM + SHA/HKDF/PBKDF2
  let tCrypto ← testCryptoVectors
  -- Bit 2: Real MailVault v3 Epoch/Envelope/Object E2EE round-trip + MV.view Wire check
  let tVault ← testVaultRoundTrip
  let st ← initState
  let (v0, wire) := viewWire st
  let tWire := match wire with | .screen .. | .decorated _ (.screen ..) => true | _ => false
  -- Security regression check: Passphrase keyboard preview MUST mask bullets & NEVER leak cleartext
  let tMask ← do
    let inputs := collectInputPaths v0
    match inputs.getLast? with
    | none => pure true
    | some ppPath =>
      let stOpened := openKbdWithSecure st v0 ppPath "" false
      let stTyped := { stOpened with kbdText := "s3cr3t" }
      let (_, wTyped) := viewWire stTyped
      let wJson := wTyped.toJson.compress
      pure (stOpened.kbdSecure && strContains wJson "••••••_" && !strContains wJson "s3cr3t")
  let tQuote :=
    splitReplyQuote "\n\nOn 24 Dec 2026 at 20:15, Alex wrote:\n> hi\n" == ("", "\n\nOn 24 Dec 2026 at 20:15, Alex wrote:\n> hi\n") &&
    splitReplyQuote "Hello!\n\nOn 24 Dec 2026 at 20:15, Alex wrote:\n> hi\n" == ("Hello!", "\n\nOn 24 Dec 2026 at 20:15, Alex wrote:\n> hi\n") &&
    splitReplyQuote "Plain draft" == ("Plain draft", "")
  let mask : UInt64 :=
    (if tCap then 1 else 0) |||
    (if tCrypto then 2 else 0) |||
    (if tVault && tWire && tMask && tQuote then 4 else 0)
  return mask

end MailVaultEl1
