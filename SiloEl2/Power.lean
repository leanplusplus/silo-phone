import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Gicv3

/-! Pure Lean 4 Tensor G4 (`stallion` & `komodo`) GPIO Buttons, OLED Sleep/Wake,
    PSCI `SYSTEM_OFF`, and `MAX77779` Fuel Gauge / Charger / TCPC VBUS Driver. -/

namespace SiloEl2

namespace Power

-- GPIO_ALIVE (`pinctrl_0@154D0000`) button lines (verified on both komodo & stallion)
private def gpa4DatAddr : UInt64 := 0x154D0084
private def gpa6DatAddr : UInt64 := 0x154D00A4
private def gpa4PowerMask   : UInt32 := 0x00000001 -- gpa4-0 (KEY_POWER, active-low)
private def gpa4VolDownMask : UInt32 := 0x00000002 -- gpa4-1 (KEY_VOLUMEDOWN, active-low)
private def gpa6VolUpMask   : UInt32 := 0x00000004 -- gpa6-2 (KEY_VOLUMEUP, active-low)

def btnPower   : UInt64 := 1
def btnVolUp   : UInt64 := 2
def btnVolDown : UInt64 := 4

def psciSystemOffFid    : UInt64 := 0x84000008
def psciSystemResetFid  : UInt64 := 0x84000009
def psciSystemReset2Fid : UInt64 := 0xC4000012
def smcCmdPrivReg       : UInt64 := 0x82000504

-- Verified Tensor G4 (`zuma`) PMU_ALIVE deep standby registers (`exynos-cpupm.h`, `flexpmu_cal_*_zuma.h`)
def pmuInform0Addr          : UInt64 := 0x15460800 -- PMU_ALLOWED_C2 = 1
def cpuInform0Addr          : UInt64 := 0x15460860 -- CPU_INFORM[0]
def cluster1NoncpuStatus    : UInt64 := 0x15461504 -- bit 0 == 0 => cluster 1 off
def cluster2NoncpuStatus    : UInt64 := 0x15461704 -- bit 0 == 0 => cluster 2 off
def cpuInformC1             : UInt32 := 0
def cpuInformC2             : UInt32 := 1
def cpuInformCpd            : UInt32 := 2
def cpuInformSicd           : UInt32 := 3
def cpuInformSleep          : UInt32 := 4

-- Verified ABL-left-on Power Domains (`flexpmu_cal_local_zuma.h`)
def pmuPdG3dCfg             : UInt64 := 0x15461A80
def pmuPdEmbeddedG3dCfg     : UInt64 := 0x15461C80
def pmuPdDpubCfg            : UInt64 := 0x15461D00
def pmuPdDpuf0Cfg           : UInt64 := 0x15461D80
def pmuPdDpuf1Cfg           : UInt64 := 0x15461E00
def pmuPdMfcCfg             : UInt64 := 0x15462080
def pmuPdAocCfg             : UInt64 := 0x15462280
def pmuPdAurCfg             : UInt64 := 0x15462300
def pmuPdIspfeCfg           : UInt64 := 0x15462480
def pmuPdTpuCfg             : UInt64 := 0x15462500
def pmuPdHsi0Cfg            : UInt64 := 0x15462A80

/-- Per-stage runtime bench toggles for 5-stage host-owned Tensor G4 deep standby.
    Stages 1 (SICD/CPD + `PMU_INFORM0`) and 2 (wake-safe `DSIM0` ULPS + `DECON0` stop)
    passed live `komodo` wake verification with `faults=0` and default `true`.
    Stages 3 (G3D/PD-off + AoC), 4 (USB-gated), and 5 (UFS AH8 clk/PHY stop) default `false`. -/
structure StandbyStages where
  stage1Sicd       : Bool := true  -- 'En'/'EN'
  stage2DpuOff     : Bool := true  -- 'Eo'/'EO' (wake-safe ULPS + DECON0 stop; dpuPdOffEnabled=false)
  stage3PdsDvfsAoc : Bool := false -- 'Ej'/'EJ'
  stage4UsbOff     : Bool := false -- 'Ex'/'EX' (strictly gated on !vbusPres)
  stage5UfsAh8     : Bool := false -- 'Ee'/'EE'
  deriving BEq, Inhabited

/-- Descriptor for an ABL-left-on PMU power domain managed by Stage 3. -/
structure PdDesc where
  bit     : UInt32
  name    : String
  cfgAddr : UInt64
  deriving Inhabited

def extraPowerDomains : Array PdDesc := #[
  { bit := 0, name := "G3D",     cfgAddr := pmuPdG3dCfg },
  { bit := 1, name := "EMB_G3D", cfgAddr := pmuPdEmbeddedG3dCfg },
  { bit := 2, name := "TPU",     cfgAddr := pmuPdTpuCfg },
  { bit := 3, name := "AUR",     cfgAddr := pmuPdAurCfg },
  { bit := 4, name := "ISPFE",   cfgAddr := pmuPdIspfeCfg },
  { bit := 5, name := "MFC",     cfgAddr := pmuPdMfcCfg }
]

-- `hsi2c_6@0x108D0000` (always-on BLK_PERIC0, ABL active)
private def hsi2c6Base        : UInt64 := 0x108D0000
private def i2cRegCtl         : UInt64 := 0x0000
private def i2cRegFifoCtl     : UInt64 := 0x0004
private def i2cRegIntEn       : UInt64 := 0x0020
private def i2cRegIntStat     : UInt64 := 0x0024
private def i2cRegFifoStat    : UInt64 := 0x0030
private def i2cRegTxData      : UInt64 := 0x0034
private def i2cRegRxData      : UInt64 := 0x0038
private def i2cRegConf        : UInt64 := 0x0040
private def i2cRegAutoConf    : UInt64 := 0x0044
private def i2cRegTransStat   : UInt64 := 0x0050
private def i2cRegAddr        : UInt64 := 0x0070

private def addrTcpc : UInt64 := 0x25 -- max77759tcpc
private def addrFg   : UInt64 := 0x36 -- max77779fg
private def addrChg  : UInt64 := 0x69 -- max77779chrg

private def regFgRepSoc     : UInt64 := 0x07
private def regFgVCell      : UInt64 := 0x1A
private def regFgTemp       : UInt64 := 0x1B
private def regFgCurrent    : UInt64 := 0x1C
private def regFgAvgCurrent : UInt64 := 0x1D
private def regChgDetails01 : UInt64 := 0xB8
private def regChgDetails02 : UInt64 := 0xB9
private def regChgCnfg00    : UInt64 := 0xBC -- MAX77779_CHG_CNFG_00 (MODE[3:0]: 0x05=CHGR_BUCK_ON, 0x00=ALL_OFF)
private def regChgCnfg06    : UInt64 := 0xC2 -- MAX77779_CHG_CNFG_06 (CHGPROT[3:2])
private def regChgCnfg09    : UInt64 := 0xC5 -- MAX77779_CHG_CNFG_09 (CHGIN_ILIM[6:0])
private def regChgCnfg12    : UInt64 := 0xC8 -- MAX77779_CHG_CNFG_12 (CHGINSEL bit 5)
private def regTcpcPwrStat  : UInt64 := 0x1E

private def okBit : UInt64 := (1 : UInt64) <<< 63

def dimTimeoutMs         : UInt64 := 30000
def sleepTimeoutMs       : UInt64 := 60000
def saverDimTimeoutMs    : UInt64 := 15000
def saverSleepTimeoutMs  : UInt64 := 30000
def komodoCapMah         : UInt64 := 5060
def stallionCapMah       : UInt64 := 5100
def el1PowerShmOff       : UInt64 := 0x0700
def el1PowerShmMagic     : UInt32 := 0x50575231 -- "PWR1"

inductive PowerScreenState where
  | awake
  | dimmed
  | sleeping
  deriving Inhabited

instance : BEq PowerScreenState where
  beq a b :=
    match a, b with
    | .awake,    .awake    => true
    | .dimmed,   .dimmed   => true
    | .sleeping, .sleeping => true
    | _,         _         => false

structure InactivityActions where
  dimTransition   : Bool := false
  sleepTransition : Bool := false
  wakeTransition  : Bool := false
  deriving BEq, Inhabited

structure InactivityState where
  screenState      : PowerScreenState := .awake
  lastActivityMs   : UInt64 := 0
  autoSleepEnabled : Bool   := true
  deriving Inhabited

structure ButtonState where
  prevMask        : UInt64 := 0
  pwrDownMs       : UInt64 := 0
  pwrHeldFired    : Bool   := false
  volDownMs       : UInt64 := 0
  volDownFired    : Bool   := false
  screenSleeping  : Bool   := false
  deriving Inhabited

structure ButtonActions where
  sleepToggle     : Bool := false
  powerOff        : Bool := false
  volUpPress      : Bool := false
  volDownFastboot : Bool := false

initialize btnStateRef        : IO.Ref ButtonState     ← IO.mkRef {}
initialize inactivityStateRef : IO.Ref InactivityState ← IO.mkRef {}
initialize isQemuRef          : IO.Ref Bool            ← IO.mkRef false
initialize batPctRef          : IO.Ref UInt32          ← IO.mkRef 255
initialize vcellMvRef         : IO.Ref UInt64          ← IO.mkRef 0
initialize currMaS16Ref       : IO.Ref UInt64          ← IO.mkRef 0
initialize avgCurrMaS16Ref    : IO.Ref UInt64          ← IO.mkRef 0
initialize tempDcS16Ref       : IO.Ref UInt64          ← IO.mkRef 0
initialize chgDtls01Ref       : IO.Ref UInt64          ← IO.mkRef 0
initialize chgDtls02Ref       : IO.Ref UInt64          ← IO.mkRef 0
initialize chargingRef        : IO.Ref Bool            ← IO.mkRef false
initialize vbusPresRef        : IO.Ref Bool            ← IO.mkRef true
initialize fgOnlineRef        : IO.Ref Bool            ← IO.mkRef false
initialize lastPollMsRef      : IO.Ref UInt64          ← IO.mkRef 0
initialize lastIdleFallbackRef : IO.Ref UInt64         ← IO.mkRef 0
initialize batterySaverManualRef : IO.Ref Bool         ← IO.mkRef false
initialize batterySaverAutoRef   : IO.Ref Bool         ← IO.mkRef false
initialize chargeLimit80Ref      : IO.Ref Bool         ← IO.mkRef false
initialize chargeLimitHeldRef    : IO.Ref Bool         ← IO.mkRef false
initialize isStallionBoardRef    : IO.Ref Bool         ← IO.mkRef false
initialize standbyStagesRef      : IO.Ref StandbyStages ← IO.mkRef {}
initialize pmuInform0ArmedRef    : IO.Ref Bool         ← IO.mkRef false
initialize pmuInform0RcRef       : IO.Ref UInt64       ← IO.mkRef 0
initialize s1BlockReasonRef      : IO.Ref String       ← IO.mkRef "unarmed"
initialize extraPdsSavedMaskRef  : IO.Ref UInt32       ← IO.mkRef 0
initialize lastCpuInformRef      : IO.Ref UInt32       ← IO.mkRef 0
initialize lastPsciParamUsedRef  : IO.Ref UInt64       ← IO.mkRef 0
initialize secondariesParkedHook : IO.Ref (Option (BaseIO Bool)) ← IO.mkRef none
initialize fdtPsciParamsRef      : IO.Ref (Array UInt32) ← IO.mkRef #[]

-- Continuous battery usage accounting (pure integer math, zero floats)
initialize accLastMsRef         : IO.Ref UInt64        ← IO.mkRef 0
initialize accScreenOnMsRef     : IO.Ref UInt64        ← IO.mkRef 0
initialize accSleepMsRef        : IO.Ref UInt64        ← IO.mkRef 0
initialize accAwakeUahRef       : IO.Ref UInt64        ← IO.mkRef 0
initialize accSleepUahRef       : IO.Ref UInt64        ← IO.mkRef 0
initialize accPeakDrawMwRef     : IO.Ref UInt64        ← IO.mkRef 0
initialize accLastDrawMwRef     : IO.Ref UInt64        ← IO.mkRef 0
initialize accLastDrawMaRef     : IO.Ref UInt64        ← IO.mkRef 0

/-- Pure active-low decoder for Pixel 10a (`stallion`) / 9 Pro XL (`komodo`) GPIO keys. -/
def decodeButtons (gpa4Dat gpa6Dat : UInt32) : UInt64 :=
  let bPower   : UInt64 := if (gpa4Dat &&& gpa4PowerMask) == 0 then btnPower else 0
  let bVolUp   : UInt64 := if (gpa6Dat &&& gpa6VolUpMask) == 0 then btnVolUp else 0
  let bVolDown : UInt64 := if (gpa4Dat &&& gpa4VolDownMask) == 0 then btnVolDown else 0
  bPower ||| bVolUp ||| bVolDown

def readButtons (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let p4 ← Hal.probeRd32 gpa4DatAddr
  let p6 ← Hal.probeRd32 gpa6DatAddr
  if p4 == 0xDEADFA17 || p6 == 0xDEADFA17 then return 0
  return decodeButtons p4 p6

/-- Returns `true` when physical Volume-Up (`gpa6-2`, active-low) is held on hardware. -/
def isVolUpHeld (isQemuVirt : Bool) : BaseIO Bool := do
  if isQemuVirt then return false
  let mask ← readButtons false
  return (mask &&& btnVolUp) != 0

/-- Pure GPIO debounce + short/long-press state machine (`>= 3000ms` Power => `SYSTEM_OFF`,
    short Power => OLED sleep/wake toggle, VolUp rising edge => tab cycle, VolDown `>= 150ms` => fastboot). -/
def stepButtonState (st : ButtonState) (curMask nowMs : UInt64) : ButtonState × ButtonActions :=
  let pwrNow  := (curMask &&& btnPower) != 0
  let pwrPrev := (st.prevMask &&& btnPower) != 0
  let upNow   := (curMask &&& btnVolUp) != 0
  let upPrev  := (st.prevMask &&& btnVolUp) != 0
  let dnNow   := (curMask &&& btnVolDown) != 0
  let dnPrev  := (st.prevMask &&& btnVolDown) != 0

  let (pwrDownMs', pwrHeldFired', doPowerOff, doSleepToggle, sleeping') :=
    if pwrNow && !pwrPrev then
      (nowMs, false, false, false, st.screenSleeping)
    else if pwrNow && pwrPrev then
      if !st.pwrHeldFired && nowMs >= st.pwrDownMs && nowMs - st.pwrDownMs >= 3000 then
        (st.pwrDownMs, true, true, false, st.screenSleeping)
      else
        (st.pwrDownMs, st.pwrHeldFired, false, false, st.screenSleeping)
    else if !pwrNow && pwrPrev then
      if !st.pwrHeldFired then
        (0, false, false, true, !st.screenSleeping)
      else
        (0, false, false, false, st.screenSleeping)
    else
      (0, false, false, false, st.screenSleeping)

  let volUpEdge := upNow && !upPrev
  let sleeping'' := if volUpEdge then false else sleeping'

  let (volDownMs', volDownFired', doFastboot) :=
    if dnNow && !dnPrev then
      (nowMs, false, false)
    else if dnNow && dnPrev then
      if !st.volDownFired && nowMs >= st.volDownMs && nowMs - st.volDownMs >= 150 then
        (st.volDownMs, true, true)
      else
        (st.volDownMs, st.volDownFired, false)
    else
      (0, false, false)

  let st' : ButtonState := {
    prevMask := curMask
    pwrDownMs := pwrDownMs'
    pwrHeldFired := pwrHeldFired'
    volDownMs := volDownMs'
    volDownFired := volDownFired'
    screenSleeping := sleeping''
  }
  let act : ButtonActions := {
    sleepToggle := doSleepToggle
    powerOff := doPowerOff
    volUpPress := volUpEdge
    volDownFastboot := doFastboot
  }
  (st', act)

def pollButtons (isQemuVirt : Bool) (nowMs : UInt64) : BaseIO ButtonActions := do
  if isQemuVirt then return {}
  let mask ← readButtons false
  let st ← btnStateRef.get
  let (st', act) := stepButtonState st mask nowMs
  btnStateRef.set st'
  return act

def isScreenSleeping : BaseIO Bool := do
  return (← btnStateRef.get).screenSleeping

def seedQemuSim : BaseIO Unit := do
  isQemuRef.set true
  batPctRef.set 92
  vcellMvRef.set 4160
  currMaS16Ref.set 0xFECE -- -306 mA simulated awake idle draw
  avgCurrMaS16Ref.set 0xFEE0 -- -288 mA
  tempDcS16Ref.set 285 -- +28.5C
  chargingRef.set false
  fgOnlineRef.set true

def screenStateName (s : PowerScreenState) : String :=
  match s with
  | .awake    => "awake"
  | .dimmed   => "dimmed"
  | .sleeping => "sleeping"

def clampIdleMode (m : UInt8) : UInt8 :=
  if m <= 3 then m else 1 -- invalid mode safely clamps to 1 (wfet)

def idleModeName (m : UInt8) : String :=
  match clampIdleMode m with
  | 0 => "spin"
  | 1 => "wfet"
  | 2 => "cnthp_wfi"
  | 3 => "psci_suspend"
  | _ => "wfet"

def setIdleMode (m : UInt8) : BaseIO Unit :=
  Hal.setIdleModeRaw (clampIdleMode m)

def getIdleMode : BaseIO UInt8 :=
  Hal.getIdleModeRaw

/-- Pure inactivity auto-sleep state transition with configurable `(dimMs, slpMs)`. -/
def stepInactivityStateWithTimeouts (st : InactivityState) (nowMs dimMs slpMs : UInt64) :
    InactivityState × InactivityActions :=
  if !st.autoSleepEnabled then
    (st, {})
  else
    let elapsed := if nowMs >= st.lastActivityMs then nowMs - st.lastActivityMs else 0
    match st.screenState with
    | .awake =>
      if elapsed >= slpMs then
        ({ st with screenState := .sleeping }, { sleepTransition := true })
      else if elapsed >= dimMs then
        ({ st with screenState := .dimmed }, { dimTransition := true })
      else
        (st, {})
    | .dimmed =>
      if elapsed >= slpMs then
        ({ st with screenState := .sleeping }, { sleepTransition := true })
      else
        (st, {})
    | .sleeping =>
      (st, {})

/-- Pure inactivity auto-sleep state transition (`30s` dim, `60s` sleep). -/
def stepInactivityState (st : InactivityState) (nowMs : UInt64) : InactivityState × InactivityActions :=
  stepInactivityStateWithTimeouts st nowMs dimTimeoutMs sleepTimeoutMs

def setBoardIsStallion (isStallion : Bool) : BaseIO Unit :=
  isStallionBoardRef.set isStallion

def setSecondariesParkedHook (fn? : Option (BaseIO Bool)) : BaseIO Unit :=
  secondariesParkedHook.set fn?

def getStandbyStages : BaseIO StandbyStages :=
  standbyStagesRef.get

def setStandbyStage (stageIdx : UInt8) (en : Bool) : BaseIO Unit :=
  standbyStagesRef.modify fun st =>
    match stageIdx with
    | 1 => { st with stage1Sicd := en }
    | 2 => { st with stage2DpuOff := en }
    | 3 => { st with stage3PdsDvfsAoc := en }
    | 4 => { st with stage4UsbOff := en }
    | 5 => { st with stage5UfsAh8 := en }
    | _ => st

def isStage1SicdEnabled : BaseIO Bool :=
  return (← standbyStagesRef.get).stage1Sicd

/-- Pure Stage 1 helper choosing `CPU_INFORM[0]` (`1=C2`, `2=CPD`, `3=SICD`). -/
def chooseSleepCpuInform (stage1On secondariesParked : Bool) (c1Noncpu c2Noncpu : UInt32) : UInt32 :=
  if !stage1On || !secondariesParked then cpuInformC2
  else if (c1Noncpu &&& 1) == 0 && (c2Noncpu &&& 1) == 0 then cpuInformSicd
  else cpuInformCpd

/-- Pure Stage 1 helper selecting the deepest valid FDT `arm,psci-suspend-param`.
    Returns `0` (safe retention) if no FDT params were parsed. -/
def selectPsciSuspendParam (fdtParams : Array UInt32) (wantSicd : Bool) : UInt64 := Id.run do
  if !wantSicd || fdtParams.isEmpty then return 0
  let mut best : UInt32 := 0
  let mut bestScore : UInt32 := 0
  for p in fdtParams do
    if p != 0 then
      let isPd : UInt32 := if (p &&& 0x00010000) != 0 then 1 else 0
      let affLvl : UInt32 := (p >>> 24) &&& 0x3
      let score : UInt32 := (isPd <<< 4) ||| (affLvl <<< 2) ||| 1
      if score > bestScore || (score == bestScore && p > best) then
        bestScore := score
        best := p
  return best.toUInt64

/-- Records why Stage 1 `PMU_INFORM0` arming was skipped (shown in `E9`). -/
def setStage1BlockReason (reason : String) : BaseIO Unit :=
  s1BlockReasonRef.set reason

/-- Arms `PMU_INFORM0 (0x15460800 = 1)` via `SMC_CMD_PRIV_REG` so TF-A permits C2/CPD/SICD. -/
def armPmuInform0 (isQemuVirt : Bool) : BaseIO Bool := do
  if isQemuVirt then
    pmuInform0ArmedRef.set true
    pmuInform0RcRef.set 0
    s1BlockReasonRef.set "none"
    return true
  let rc ← Hal.smc4Allowlisted false smcCmdPrivReg pmuInform0Addr 1 1
  pmuInform0RcRef.set rc
  let ok := rc != 0xFFFFFFFFFFFFFFFF
  if ok then
    pmuInform0ArmedRef.set true
    s1BlockReasonRef.set "none"
  else
    s1BlockReasonRef.set "smc_err"
  return ok

private def pmuWriteCpuInform (isQemuVirt : Bool) (val : UInt32) : BaseIO Unit := do
  lastCpuInformRef.set val
  if !isQemuVirt then
    let _ ← Hal.smc4Allowlisted false smcCmdPrivReg cpuInform0Addr 0xFFFFFFFF val.toUInt64

private def pmuSetPdPower (cfgAddr : UInt64) (on : Bool) : BaseIO Bool := do
  let want : UInt64 := if on then 1 else 0
  let statusAddr := cfgAddr + 4
  let cur ← Hal.probeRd32 cfgAddr
  if cur == 0xDEADFA17 then return false
  let _ ← Hal.smc4Allowlisted false smcCmdPrivReg cfgAddr 1 want
  for _ in [:5000] do
    let st ← Hal.probeRd32 statusAddr
    if st == 0xDEADFA17 then return false
    if (st.toUInt64 &&& 1) == want then return true
  return false

/-- Stage 3: probes & powers off ABL-left-on PDs (`G3D`, `EMB_G3D`, `TPU`, `AUR`, `ISPFE`, `MFC`).
    Skips `ISPFE` when `skipIspfe = true` (camera viewfinder open). Returns mask of PDs turned off. -/
def powerOffExtraPds (isQemuVirt skipIspfe : Bool) : BaseIO UInt32 := do
  if isQemuVirt then
    let mask : UInt32 := if skipIspfe then 0x2F else 0x3F
    extraPdsSavedMaskRef.set mask
    return mask
  let mut offMask : UInt32 := 0
  for pd in extraPowerDomains do
    if skipIspfe && pd.bit == 4 then continue
    let st ← Hal.probeRd32 (pd.cfgAddr + 4)
    if st != 0xDEADFA17 && (st &&& 1) == 1 then
      if ← pmuSetPdPower pd.cfgAddr false then
        offMask := offMask ||| ((1 : UInt32) <<< pd.bit)
  extraPdsSavedMaskRef.set offMask
  return offMask

/-- Stage 3 wake: restores only non-ISPFE PDs that we powered off (keeps `ISPFE` off until Camera opens). -/
def restoreExtraPdsOnWake (isQemuVirt : Bool) : BaseIO Unit := do
  let mask ← extraPdsSavedMaskRef.get
  if mask == 0 then return ()
  if !isQemuVirt then
    for pd in extraPowerDomains do
      if pd.bit == 4 then continue -- ISPFE restored on demand by CameraCsis with TZPC SMC
      if (mask &&& ((1 : UInt32) <<< pd.bit)) != 0 then
        let _ ← pmuSetPdPower pd.cfgAddr true
  extraPdsSavedMaskRef.set 0

def getBatterySaverManual : BaseIO Bool := batterySaverManualRef.get

def isBatterySaverAuto : BaseIO Bool := batterySaverAutoRef.get

def isBatterySaverActive : BaseIO Bool := do
  return (← batterySaverManualRef.get) || (← batterySaverAutoRef.get)

def setBatterySaverManual (en : Bool) : BaseIO Unit :=
  batterySaverManualRef.set en

def getChargeLimit80 : BaseIO Bool := chargeLimit80Ref.get

def isChargeLimitHeld : BaseIO Bool := chargeLimitHeldRef.get

def setChargeLimit80Flag (en : Bool) : BaseIO Unit := do
  chargeLimit80Ref.set en
  if !en then chargeLimitHeldRef.set false

def recordActivity (nowMs : UInt64) : BaseIO Unit := do
  let st ← inactivityStateRef.get
  inactivityStateRef.set { st with screenState := .awake, lastActivityMs := nowMs }
  let bst ← btnStateRef.get
  if bst.screenSleeping then
    btnStateRef.set { bst with screenSleeping := false }

def pollInactivity (nowMs : UInt64) : BaseIO InactivityActions := do
  let bst ← btnStateRef.get
  let st0 ← inactivityStateRef.get
  let stInit :=
    if st0.lastActivityMs == 0 then { st0 with lastActivityMs := nowMs }
    else if bst.screenSleeping && st0.screenState != .sleeping then { st0 with screenState := .sleeping }
    else st0
  let saver ← isBatterySaverActive
  let dimMs := if saver then saverDimTimeoutMs else dimTimeoutMs
  let slpMs := if saver then saverSleepTimeoutMs else sleepTimeoutMs
  let (st', act) := stepInactivityStateWithTimeouts stInit nowMs dimMs slpMs
  inactivityStateRef.set st'
  if act.sleepTransition && !bst.screenSleeping then
    btnStateRef.set { bst with screenSleeping := true }
  return act

def getScreenState : BaseIO PowerScreenState := do
  let bst ← btnStateRef.get
  if bst.screenSleeping then return .sleeping
  return (← inactivityStateRef.get).screenState

def setAutoSleepEnabled (en : Bool) : BaseIO Unit := do
  let st ← inactivityStateRef.get
  inactivityStateRef.set { st with autoSleepEnabled := en }

def isAutoSleepEnabled : BaseIO Bool := do
  return (← inactivityStateRef.get).autoSleepEnabled

def wakeScreen : BaseIO Bool := do
  let now ← Hal.timeMs
  let st ← btnStateRef.get
  let ist ← inactivityStateRef.get
  let wasNonAwake := st.screenSleeping || ist.screenState != .awake
  if !wasNonAwake then
    inactivityStateRef.set { ist with lastActivityMs := now }
    return false
  btnStateRef.set { st with screenSleeping := false }
  inactivityStateRef.set { ist with screenState := .awake, lastActivityMs := now }
  return true

def toggleSleep : BaseIO Bool := do
  let now ← Hal.timeMs
  let st ← btnStateRef.get
  let ist ← inactivityStateRef.get
  let next := !st.screenSleeping
  btnStateRef.set { st with screenSleeping := next }
  if next then
    inactivityStateRef.set { ist with screenState := .sleeping }
  else
    inactivityStateRef.set { ist with screenState := .awake, lastActivityMs := now }
  return next

/-- Issues PSCI `SYSTEM_OFF` (`0x84000008`) via allowlisted SMC on hardware. -/
def psciSystemOff (isQemuVirt : Bool) : BaseIO Unit := do
  Hal.wdtDisarm
  if isQemuVirt then return ()
  let _ ← Hal.smc4Allowlisted false psciSystemOffFid 0 0 0

/-- Issues PSCI `SYSTEM_RESET` (`0x84000009`, fallback `SYSTEM_RESET2` `0xC4000012`) via allowlisted SMC on hardware. -/
def psciSystemReset (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  let _ ← Hal.smc4Allowlisted false psciSystemResetFid 0 0 0
  let _ ← Hal.smc4Allowlisted false psciSystemReset2Fid 0 0 0

/-- Enters low-power CPU idle according to runtime `idleMode`
    (`0=spin`, `1=wfet`, `2=cnthp_wfi`, `3=psci_suspend`).
    Always falls back cleanly to `wfetWait` / `evnt_wfe` if a deeper mode is unavailable. -/
def idleSleepMs (isQemuVirt : Bool) (ms : UInt64) : BaseIO Unit := do
  isQemuRef.set isQemuVirt
  if ms == 0 then return ()
  let frq ← Hal.cntfrq
  let ticks := (frq * ms) / 1000
  if ticks == 0 then return ()
  let mode ← getIdleMode
  let t0 ← Hal.cntpct
  match clampIdleMode mode with
  | 0 =>
    Hal.spinWait ticks
  | 1 =>
    Hal.wfetWait ticks
  | 2 =>
    let rc ← Gicv3.wfiTimerWait isQemuVirt ticks
    if rc != 0 then
      lastIdleFallbackRef.set rc
      Hal.wfetWait ticks
  | _ =>
    let stages ← standbyStagesRef.get
    let sleeping ← isScreenSleeping
    let (informVal, psciParam) ←
      if stages.stage1Sicd && sleeping then do
        if !(← pmuInform0ArmedRef.get) then
          let _ ← armPmuInform0 isQemuVirt
        let parked ←
          match ← secondariesParkedHook.get with
          | some fn => fn
          | none => pure true
        let c1 ← if isQemuVirt then pure 0 else Hal.probeRd32 cluster1NoncpuStatus
        let c2 ← if isQemuVirt then pure 0 else Hal.probeRd32 cluster2NoncpuStatus
        let c1v := if c1 == 0xDEADFA17 then 1 else c1
        let c2v := if c2 == 0xDEADFA17 then 1 else c2
        let inf := chooseSleepCpuInform true parked c1v c2v
        pmuWriteCpuInform isQemuVirt inf
        let pp := selectPsciSuspendParam (← fdtPsciParamsRef.get) (inf >= cpuInformCpd)
        lastPsciParamUsedRef.set pp
        pure (inf, pp)
      else
        pure (0, 0)
    let rc ← Gicv3.psciSuspendWaitWithParam isQemuVirt ticks psciParam
    if informVal != 0 then
      pmuWriteCpuInform isQemuVirt cpuInformC1
    if rc != 0 then
      lastIdleFallbackRef.set rc
      let rc2 ← Gicv3.wfiTimerWait isQemuVirt ticks
      if rc2 != 0 then
        Hal.wfetWait ticks
  let t1 ← Hal.cntpct
  if t1 >= t0 then Hal.recordIdleTicks (t1 - t0)

/-- Interrupt-driven `CNTHP` timer sleep (ensures GICv3 is initialized first on primary core). -/
def waitTimerMs (isQemuVirt : Bool) (ms : UInt64) : BaseIO Unit := do
  if ms == 0 then return ()
  let ready ← if ← Gicv3.isReady then pure true else Gicv3.initPrimary isQemuVirt
  let frq ← Hal.cntfrq
  let ticks := (frq * ms) / 1000
  if ticks > 0 then
    if ready then
      Gicv3.sleepCnthpTicks ticks
    else
      Hal.idleWait ticks

/-! ## MAX77779 Telemetry Scaling (Exact Integer Math, Zero Floats) -/

def scaleVcellMv (raw16 : UInt64) : UInt64 :=
  let v := raw16 &&& 0xFFFF
  (v + (v <<< 2)) >>> 6

def scaleSocPct (raw16 : UInt64) : UInt64 :=
  let p := (raw16 &&& 0xFFFF) >>> 8
  if p > 100 then 100 else p

def scaleCurrMaSigned16 (raw16 : UInt64) : UInt64 :=
  let r := raw16 &&& 0xFFFF
  if (r &&& 0x8000) != 0 then
    let mag := (0x10000 - r) &&& 0xFFFF
    let ma  := (mag + (mag <<< 2)) >>> 4
    (0x10000 - (ma &&& 0xFFFF)) &&& 0xFFFF
  else
    ((r + (r <<< 2)) >>> 4) &&& 0xFFFF

def scaleTempDeciCSigned16 (raw16 : UInt64) : UInt64 :=
  let r := raw16 &&& 0xFFFF
  if (r &&& 0x8000) != 0 then
    let mag := (0x10000 - r) &&& 0xFFFF
    let dc  := ((mag <<< 3) + (mag <<< 1)) >>> 8
    (0x10000 - (dc &&& 0xFFFF)) &&& 0xFFFF
  else
    (((r <<< 3) + (r <<< 1)) >>> 8) &&& 0xFFFF

def isChargingFromRegs (currMaS16 chgDtls02 : UInt64) : Bool :=
  let chgIn := (chgDtls02 &&& 0x30) != 0 -- CHGIN_STS(5) | WCIN_STS(4)
  let posCurr := currMaS16 > 0 && (currMaS16 &&& 0x8000) == 0
  chgIn || posCurr

/-- Pure integer idle percentage (`0..100`). -/
def calcIdlePct (idleTicks totalTicks : UInt64) : UInt64 :=
  if totalTicks == 0 then 0
  else if idleTicks >= totalTicks then 100
  else (idleTicks * 100) / totalTicks

def getIdlePct : BaseIO UInt64 := do
  let ep ← Hal.ensureIdleEpoch
  let now ← Hal.cntpct
  let idle ← Hal.getIdleTicks
  let total := if now >= ep then now - ep else 0
  return calcIdlePct idle total

/-- Pure signed power calculation in mW from `vcell` (mV) and signed-16 `curr` (mA).
    Returns `(isNegative, absMw)`. -/
def calcPowerMwSigned (vcellMv currMaS16 : UInt64) : Bool × UInt64 :=
  let c := currMaS16 &&& 0xFFFF
  let isNeg := (c &&& 0x8000) != 0
  let magMa := if isNeg then (0x10000 - c) &&& 0xFFFF else c
  let mw := (vcellMv * magMa) / 1000
  (isNeg && mw != 0, mw)

/-- Pure discharge micro-amp-hour increment from signed-16 current (`mA`) over `dtMs`.
    Only counts discharging current (`curr < 0`). `uAh = (absMa * dtMs) / 3600`. -/
def dischargeDeltaUah (currMaS16 dtMs : UInt64) : UInt64 :=
  let c := currMaS16 &&& 0xFFFF
  if (c &&& 0x8000) == 0 || dtMs == 0 then 0
  else
    let absMa := (0x10000 - c) &&& 0xFFFF
    (absMa * dtMs) / 3600

/-- Pure average discharge current (`mA`) from accumulated `uAh` over `elapsedMs`. -/
def calcAvgDrainMa (uAh elapsedMs : UInt64) : UInt64 :=
  if elapsedMs < 1000 then 0
  else (uAh * 3600) / elapsedMs

/-- Pure estimated remaining battery hours in tenths (`202` = `20.2h`) from `socPct`, `capMah`, `avgMa`. -/
def estimateHoursTenths (socPct capMah avgMa : UInt64) : UInt64 :=
  if avgMa == 0 || socPct == 0 || socPct > 100 then 0
  else (socPct * capMah) / (avgMa * 10)

/-- Pure `MAX77779_CHG_CNFG_00` (`0xBC`) buck-only value (`0x04 = BUCK_ON`, charger OFF, SYS powered from VBUS). -/
def chgrModeBuckOnlyVal (origCnfg00 : UInt64) : UInt64 :=
  (origCnfg00 &&& 0xF0) ||| 0x04

/-- Pure `MAX77779_CHG_CNFG_00` (`0xBC`) normal charge value (`0x05 = CHGR_BUCK_ON`). -/
def chgrModeChargeOnVal (origCnfg00 : UInt64) : UInt64 :=
  (origCnfg00 &&& 0xF0) ||| 0x05

/-- Pure hysteresis state machine for opt-in 80% Charge Limit (holds at `>=80%`, resumes at `<=75%`). -/
def nextChargeLimitHold (enabled currentlyHeld : Bool) (socPct : UInt32) : Bool :=
  if !enabled then false
  else if socPct <= 100 && socPct >= 80 then true
  else if socPct <= 75 then false
  else currentlyHeld

/-- Pure auto-Battery-Saver hysteresis (`<=20%` discharging enables; charging or `>=25%` clears). -/
def nextAutoBatterySaver (currentlyAuto charging fgOnline : Bool) (socPct : UInt32) : Bool :=
  if !fgOnline || charging then false
  else if socPct <= 20 then true
  else if socPct >= 25 then false
  else currentlyAuto

/-! ## Exynos `hsi2c_6@0x108D0000` Master Transfer (Non-Clobbering) -/

private partial def i2cPollTransDone (bus : UInt64) (fuel : UInt32) : BaseIO UInt32 := do
  if fuel == 0 then return 0
  let st ← Hal.rd32 (bus + i2cRegIntStat)
  if (st.toUInt64 &&& 0x0F80) != 0 then
    Hal.wr32 (bus + i2cRegIntStat) st
    return st
  i2cPollTransDone bus (fuel - 1)

private partial def i2cDrainRx (bus : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let fs ← Hal.rd32 (bus + i2cRegFifoStat)
  if (fs.toUInt64 &&& ((1 : UInt64) <<< 24)) == 0 then
    let _ ← Hal.rd32 (bus + i2cRegRxData)
    i2cDrainRx bus (fuel - 1)

private partial def i2cPollRxByte (bus : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let fs ← Hal.rd32 (bus + i2cRegFifoStat)
  if (fs.toUInt64 &&& ((1 : UInt64) <<< 24)) == 0 then
    let b ← Hal.rd32 (bus + i2cRegRxData)
    return ((1 : UInt64) <<< 8) ||| (b.toUInt64 &&& 0xFF)
  i2cPollRxByte bus (fuel - 1)

private def hsi2c6ReadReg (isQemuVirt : Bool) (slaveAddr7 reg8 : UInt64) (read2Bytes : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  if (← Hal.probeRd32 hsi2c6Base) == 0xDEADFA17 then return 0
  let st0 ← Hal.rd32 (hsi2c6Base + i2cRegIntStat)
  Hal.wr32 (hsi2c6Base + i2cRegIntStat) st0
  i2cDrainRx hsi2c6Base 32

  Hal.wr32 (hsi2c6Base + i2cRegAddr) ((slaveAddr7 &&& 0x7F) <<< 10).toUInt32
  Hal.wr32 (hsi2c6Base + i2cRegFifoCtl) 0x00010013
  let ctl0 ← Hal.rd32 (hsi2c6Base + i2cRegCtl)
  Hal.wr32 (hsi2c6Base + i2cRegCtl) ((ctl0.toUInt64 &&& 0xFFFFFF3F) ||| 0x00000089).toUInt32
  let conf0 ← Hal.rd32 (hsi2c6Base + i2cRegConf)
  Hal.wr32 (hsi2c6Base + i2cRegConf) (conf0.toUInt64 ||| 0x80000000).toUInt32
  Hal.wr32 (hsi2c6Base + i2cRegIntEn) 0x00000FC3
  Hal.wr32 (hsi2c6Base + i2cRegAutoConf) 0x80000001
  Hal.wr32 (hsi2c6Base + i2cRegTxData) (reg8 &&& 0xFF).toUInt32

  let stTx ← i2cPollTransDone hsi2c6Base 60000
  if (stTx.toUInt64 &&& 0x0080) == 0 then
    let ts ← Hal.rd32 (hsi2c6Base + i2cRegTransStat)
    Hal.wr32 (hsi2c6Base + i2cRegIntEn) 0
    return (0x10000000 : UInt64) ||| ((ts.toUInt64 &&& 0xFFFF) <<< 16) ||| (stTx.toUInt64 &&& 0xFFFF)

  Hal.wr32 (hsi2c6Base + i2cRegCtl) ((ctl0.toUInt64 &&& 0xFFFFFF3F) ||| 0x00000049).toUInt32
  let rxLen : UInt32 := if read2Bytes then 2 else 1
  Hal.wr32 (hsi2c6Base + i2cRegAutoConf) (0x80030000 ||| rxLen)

  let r0 ← i2cPollRxByte hsi2c6Base 60000
  let r1 : UInt64 ← if read2Bytes then i2cPollRxByte hsi2c6Base 60000 else pure ((1 : UInt64) <<< 8)
  let _ ← i2cPollTransDone hsi2c6Base 60000
  Hal.wr32 (hsi2c6Base + i2cRegIntEn) 0
  if (r0 >>> 8) == 1 && (r1 >>> 8) == 1 then
    let lo := r0 &&& 0xFF
    let hi := if read2Bytes then (r1 &&& 0xFF) else 0
    return okBit ||| (hi <<< 8) ||| lo
  else
    let ts ← Hal.rd32 (hsi2c6Base + i2cRegTransStat)
    return (0x20000000 : UInt64) ||| (ts.toUInt64 &&& 0xFFFF)

private def hsi2c6WriteReg (isQemuVirt : Bool) (slaveAddr7 reg8 val8 : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  if (← Hal.probeRd32 hsi2c6Base) == 0xDEADFA17 then return 0
  let st0 ← Hal.rd32 (hsi2c6Base + i2cRegIntStat)
  Hal.wr32 (hsi2c6Base + i2cRegIntStat) st0
  i2cDrainRx hsi2c6Base 32

  Hal.wr32 (hsi2c6Base + i2cRegAddr) ((slaveAddr7 &&& 0x7F) <<< 10).toUInt32
  Hal.wr32 (hsi2c6Base + i2cRegFifoCtl) 0x00010013
  let ctl0 ← Hal.rd32 (hsi2c6Base + i2cRegCtl)
  Hal.wr32 (hsi2c6Base + i2cRegCtl) ((ctl0.toUInt64 &&& 0xFFFFFF3F) ||| 0x00000089).toUInt32
  let conf0 ← Hal.rd32 (hsi2c6Base + i2cRegConf)
  Hal.wr32 (hsi2c6Base + i2cRegConf) (conf0.toUInt64 ||| 0x80000000).toUInt32
  Hal.wr32 (hsi2c6Base + i2cRegIntEn) 0x00000FC3
  Hal.wr32 (hsi2c6Base + i2cRegAutoConf) 0x80020002 -- MASTER_RUN | STOP_AFTER_TRANS | 2 bytes
  Hal.wr32 (hsi2c6Base + i2cRegTxData) (reg8 &&& 0xFF).toUInt32
  Hal.wr32 (hsi2c6Base + i2cRegTxData) (val8 &&& 0xFF).toUInt32

  let stTx ← i2cPollTransDone hsi2c6Base 60000
  Hal.wr32 (hsi2c6Base + i2cRegIntEn) 0
  if (stTx.toUInt64 &&& 0x0080) == 0 then
    let ts ← Hal.rd32 (hsi2c6Base + i2cRegTransStat)
    return (0x10000000 : UInt64) ||| ((ts.toUInt64 &&& 0xFFFF) <<< 16) ||| (stTx.toUInt64 &&& 0xFFFF)
  return okBit ||| (val8 &&& 0xFF)

/-- Reads `MAX77759` TCPC `POWER_STATUS(0x1E)` bit 2 (`VBUS_PRES`). Returns `none` if I2C probe unavailable. -/
def readTcpcVbus (isQemuVirt : Bool) : BaseIO (Option Bool) := do
  if isQemuVirt then return none
  let r ← hsi2c6ReadReg false addrTcpc regTcpcPwrStat false
  if (r &&& okBit) == 0 then return none
  let pres := (r &&& 0x04) != 0
  vbusPresRef.set pres
  return some pres

/-- Applies opt-in 80% Charge Limit via `MAX77779_CHG_CNFG_00` (`0xBC`):
    sets `MODE[3:0] = 0x04` (`BUCK_ON`, VBUS powers SYS without charging battery) when SOC `>= 80%`,
    and restores `0x05` (`CHGR_BUCK_ON`) below `75%` or when disabled. Never clobbers `0x00` suspend. -/
def applyChargeLimit80 (isQemuVirt : Bool) : BaseIO Bool := do
  let en ← chargeLimit80Ref.get
  let prevHeld ← chargeLimitHeldRef.get
  let pct ← batPctRef.get
  let nextHeld := nextChargeLimitHold en prevHeld pct
  chargeLimitHeldRef.set nextHeld
  if isQemuVirt then return true
  if (← Hal.probeRd32 hsi2c6Base) == 0xDEADFA17 then return false
  let curRaw ← hsi2c6ReadReg false addrChg regChgCnfg00 false
  if (curRaw &&& okBit) == 0 then return false
  let cur := curRaw &&& 0xFF
  let curMode := cur &&& 0x0F
  -- Only transition between normal charging (`0x05`) and buck-only hold (`0x04`); never disturb suspend (`0x00`) or OTG.
  if curMode != 0x04 && curMode != 0x05 then return true
  let want := if nextHeld then chgrModeBuckOnlyVal cur else chgrModeChargeOnVal cur
  if want == cur then return true
  let wr ← hsi2c6WriteReg false addrChg regChgCnfg00 want
  let rb ← hsi2c6ReadReg false addrChg regChgCnfg00 false
  return (wr &&& okBit) != 0 && (rb &&& okBit) != 0 && (rb &&& 0xFF) == want

/-- Always restores normal `MAX77779_CHGR_MODE_CHGR_BUCK_ON` (`0x05`) if held in `BUCK_ON` (`0x04`)
    before power-off, reset, or disabling 80% Charge Limit. -/
def restoreNormalCharging (isQemuVirt : Bool) : BaseIO Unit := do
  chargeLimitHeldRef.set false
  if isQemuVirt then return ()
  if (← Hal.probeRd32 hsi2c6Base) == 0xDEADFA17 then return ()
  let curRaw ← hsi2c6ReadReg false addrChg regChgCnfg00 false
  if (curRaw &&& okBit) == 0 then return ()
  let cur := curRaw &&& 0xFF
  if (cur &&& 0x0F) == 0x04 then
    let _ ← hsi2c6WriteReg false addrChg regChgCnfg00 (chgrModeChargeOnVal cur)

/-- Enables or disables opt-in 80% Charge Limit and immediately updates `MAX77779` charger mode. -/
def setChargeLimit80 (isQemuVirt : Bool) (en : Bool) : BaseIO Bool := do
  chargeLimit80Ref.set en
  if !en then
    restoreNormalCharging isQemuVirt
    return true
  applyChargeLimit80 isQemuVirt

/-- Updates continuous battery usage accounting (`screenOnMs`, `sleepMs`, `awakeUah`, `sleepUah`, `peakDrawMw`). -/
def updateBatteryAccounting (nowMs : UInt64) : BaseIO Unit := do
  let prev ← accLastMsRef.get
  accLastMsRef.set nowMs
  if prev == 0 || nowMs <= prev then return ()
  let dt := nowMs - prev
  if dt > 300000 then return () -- ignore bogus clock jumps
  let sleeping ← isScreenSleeping
  let cur ← currMaS16Ref.get
  let avg ← avgCurrMaS16Ref.get
  let useCur := if cur != 0 then cur else avg
  let vc ← vcellMvRef.get
  let (isNeg, absMw) := calcPowerMwSigned vc useCur
  if isNeg && absMw > (← accPeakDrawMwRef.get) then
    accPeakDrawMwRef.set absMw
  let dUah := dischargeDeltaUah useCur dt
  if sleeping then
    accSleepMsRef.set ((← accSleepMsRef.get) + dt)
    accSleepUahRef.set ((← accSleepUahRef.get) + dUah)
  else
    accScreenOnMsRef.set ((← accScreenOnMsRef.get) + dt)
    accAwakeUahRef.set ((← accAwakeUahRef.get) + dUah)

/-- Polls `MAX77779` Fuel Gauge (`0x36`), Charger (`0x69`), and `MAX77759` TCPC (`0x25`).
    Throttled to every 5000 ms unless `force = true`. Returns `true` if UI-visible battery state changed. -/
def pollTelemetry (isQemuVirt : Bool) (nowMs : UInt64) (force : Bool := false) : BaseIO Bool := do
  isQemuRef.set isQemuVirt
  if isQemuVirt then
    updateBatteryAccounting nowMs
    return false
  let prevMs ← lastPollMsRef.get
  if !force && prevMs != 0 && nowMs < prevMs + 5000 then return false
  lastPollMsRef.set nowMs

  let prevPct ← batPctRef.get
  let prevChg ← chargingRef.get
  let prevHeld ← chargeLimitHeldRef.get

  let rSoc ← hsi2c6ReadReg false addrFg regFgRepSoc true
  let rVcl ← hsi2c6ReadReg false addrFg regFgVCell true
  let rCur ← hsi2c6ReadReg false addrFg regFgCurrent true
  let rAvg ← hsi2c6ReadReg false addrFg regFgAvgCurrent true
  let rTmp ← hsi2c6ReadReg false addrFg regFgTemp true
  let rD01 ← hsi2c6ReadReg false addrChg regChgDetails01 false
  let rD02 ← hsi2c6ReadReg false addrChg regChgDetails02 false
  let _ ← readTcpcVbus false

  if (rSoc &&& okBit) != 0 then
    fgOnlineRef.set true
    batPctRef.set (scaleSocPct rSoc).toUInt32
  if (rVcl &&& okBit) != 0 then
    vcellMvRef.set (scaleVcellMv rVcl)
  if (rCur &&& okBit) != 0 then
    currMaS16Ref.set (scaleCurrMaSigned16 rCur)
  if (rAvg &&& okBit) != 0 then
    avgCurrMaS16Ref.set (scaleCurrMaSigned16 rAvg)
    if (rCur &&& okBit) == 0 then
      currMaS16Ref.set (scaleCurrMaSigned16 rAvg)
  if (rTmp &&& okBit) != 0 then
    tempDcS16Ref.set (scaleTempDeciCSigned16 rTmp)
  if (rD01 &&& okBit) != 0 then
    chgDtls01Ref.set (rD01 &&& 0xFF)
  if (rD02 &&& okBit) != 0 then
    chgDtls02Ref.set (rD02 &&& 0xFF)

  let _ ← applyChargeLimit80 false
  let heldNow ← chargeLimitHeldRef.get
  let chgRaw := isChargingFromRegs (← avgCurrMaS16Ref.get) (← chgDtls02Ref.get)
  let chg := chgRaw && !heldNow
  chargingRef.set chg
  let autoSaver := nextAutoBatterySaver (← batterySaverAutoRef.get) chg (← fgOnlineRef.get) (← batPctRef.get)
  batterySaverAutoRef.set autoSaver
  updateBatteryAccounting nowMs
  return (← batPctRef.get) != prevPct || chg != prevChg || heldNow != prevHeld

/-- Syncs live power telemetry, battery usage accounting, Battery Saver, and 80% Charge Limit
    state into `sharedBase + 0x0700` (`64 B`, magic `"PWR1"`) for Settings EL1. -/
def syncEl1PowerShm (sharedBase : UInt64) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let base := sharedBase + el1PowerShmOff
  let fgOn ← fgOnlineRef.get
  let chg ← chargingRef.get
  let vbus ← vbusPresRef.get
  let savMan ← batterySaverManualRef.get
  let savAuto ← batterySaverAutoRef.get
  let lim80 ← chargeLimit80Ref.get
  let limHeld ← chargeLimitHeldRef.get
  let flg : UInt32 :=
    (if fgOn then 1 else 0) |||
    (if chg then 2 else 0) |||
    (if vbus then 4 else 0) |||
    (if savMan then 8 else 0) |||
    (if savAuto then 16 else 0) |||
    (if lim80 then 32 else 0) |||
    (if limHeld then 64 else 0)
  let vc ← vcellMvRef.get
  let cur ← currMaS16Ref.get
  let avg ← avgCurrMaS16Ref.get
  let tmp ← tempDcS16Ref.get
  let onMs ← accScreenOnMsRef.get
  let slpMs ← accSleepMsRef.get
  let awkUah ← accAwakeUahRef.get
  let slpUah ← accSleepUahRef.get
  let pkMw ← accPeakDrawMwRef.get
  let lastMw ← accLastDrawMwRef.get
  let lastMa ← accLastDrawMaRef.get
  let pct ← batPctRef.get
  let idlPct ← getIdlePct
  let idlMode ← getIdleMode
  let capMah := if ← isStallionBoardRef.get then stallionCapMah else komodoCapMah
  let totUah := awkUah + slpUah
  let totMs := onMs + slpMs
  let avgMaAcc := calcAvgDrainMa totUah totMs
  let effCurMa : UInt64 :=
    if avgMaAcc > 0 then avgMaAcc
    else if lastMa > 0 then lastMa
    else
      let c := if avg != 0 then avg else cur
      if (c &&& 0x8000) != 0 then (0x10000 - (c &&& 0xFFFF)) &&& 0xFFFF else 0
  let estH10 := estimateHoursTenths pct.toUInt64 capMah effCurMa
  Hal.wr32LeMem base el1PowerShmMagic
  Hal.wr32LeMem (base + 4) flg
  Hal.wr32LeMem (base + 8) vc.toUInt32
  Hal.wr32LeMem (base + 12) (cur &&& 0xFFFF).toUInt32
  Hal.wr32LeMem (base + 16) (avg &&& 0xFFFF).toUInt32
  Hal.wr32LeMem (base + 20) (tmp &&& 0xFFFF).toUInt32
  Hal.wr32LeMem (base + 24) (onMs / 1000).toUInt32
  Hal.wr32LeMem (base + 28) (slpMs / 1000).toUInt32
  Hal.wr32LeMem (base + 32) (awkUah / 100).toUInt32
  Hal.wr32LeMem (base + 36) (slpUah / 100).toUInt32
  Hal.wr32LeMem (base + 40) estH10.toUInt32
  Hal.wr32LeMem (base + 44) pkMw.toUInt32
  Hal.wr32LeMem (base + 48) lastMw.toUInt32
  Hal.wr32LeMem (base + 52) pct
  Hal.wr32LeMem (base + 56) idlPct.toUInt32
  Hal.wr32LeMem (base + 60) idlMode.toUInt32
  Hal.dcacheCivac base 64

private def fmtSigned16 (v : UInt64) : String :=
  if (v &&& 0x8000) != 0 then "-" ++ Nat.repr ((0x10000 - (v &&& 0xFFFF))).toNat
  else "+" ++ Nat.repr (v &&& 0xFFFF).toNat

/-- Compact battery usage & preservation telemetry line (`'Eg'`). -/
def usageStatsString : BaseIO String := do
  let pct ← batPctRef.get
  let vc ← vcellMvRef.get
  let cur ← currMaS16Ref.get
  let avg ← avgCurrMaS16Ref.get
  let tmp ← tempDcS16Ref.get
  let onMs ← accScreenOnMsRef.get
  let slpMs ← accSleepMsRef.get
  let awkUah ← accAwakeUahRef.get
  let slpUah ← accSleepUahRef.get
  let pkMw ← accPeakDrawMwRef.get
  let lastMw ← accLastDrawMwRef.get
  let lastMa ← accLastDrawMaRef.get
  let savMan ← batterySaverManualRef.get
  let savAuto ← batterySaverAutoRef.get
  let lim80 ← chargeLimit80Ref.get
  let limHeld ← chargeLimitHeldRef.get
  let capMah := if ← isStallionBoardRef.get then stallionCapMah else komodoCapMah
  let awkMa := calcAvgDrainMa awkUah onMs
  let slpMa := calcAvgDrainMa slpUah slpMs
  let totMa := calcAvgDrainMa (awkUah + slpUah) (onMs + slpMs)
  let effMa := if totMa > 0 then totMa else lastMa
  let estH10 := estimateHoursTenths pct.toUInt64 capMah effMa
  return "BATT_STATS bat=" ++ (if pct <= 100 then Nat.repr pct.toNat ++ "%" else "--") ++
    " vcell=" ++ Nat.repr vc.toNat ++ "mV" ++
    " curr=" ++ fmtSigned16 cur ++ "mA" ++
    " avgCurr=" ++ fmtSigned16 avg ++ "mA" ++
    " temp01=" ++ fmtSigned16 tmp ++
    " screenOnS=" ++ Nat.repr (onMs / 1000).toNat ++
    " sleepS=" ++ Nat.repr (slpMs / 1000).toNat ++
    " awakeUah=" ++ Nat.repr awkUah.toNat ++
    " sleepUah=" ++ Nat.repr slpUah.toNat ++
    " awakeMa=" ++ Nat.repr awkMa.toNat ++
    " sleepMa=" ++ Nat.repr slpMa.toNat ++
    " peakMw=" ++ Nat.repr pkMw.toNat ++
    " lastDrawMw=" ++ Nat.repr lastMw.toNat ++
    " lastDrawMa=" ++ Nat.repr lastMa.toNat ++
    " estH10=" ++ Nat.repr estH10.toNat ++
    " saver=" ++ (if savMan then "manual" else if savAuto then "auto" else "off") ++
    " lim80=" ++ (if lim80 then "1" else "0") ++
    " limHeld=" ++ (if limHeld then "1" else "0") ++ "\n"

def getBatteryUi : BaseIO (UInt32 × Bool × Bool) := do
  return (← batPctRef.get, ← chargingRef.get, (← btnStateRef.get).screenSleeping)

private def fmtPowerMw (vcellMv currMaS16 : UInt64) : String :=
  let (isNeg, absMw) := calcPowerMwSigned vcellMv currMaS16
  (if isNeg then "-" else "+") ++ Nat.repr absMw.toNat

private def hexChar (n : UInt64) : Char :=
  let d := n &&& 0xF
  if d < 10 then Char.ofNat (48 + d.toNat) else Char.ofNat (87 + d.toNat)

def setFdtPsciParams (params : Array UInt32) : BaseIO Unit :=
  fdtPsciParamsRef.set params

/-- Compact status & live read-only PD probe for the 5-stage deep standby pipeline (`'E9'`). -/
def standbyStatusString (isQemuVirt : Bool) : BaseIO String := do
  let st ← standbyStagesRef.get
  let inform0 ← pmuInform0ArmedRef.get
  let inf0Rc ← pmuInform0RcRef.get
  let s1Blk ← s1BlockReasonRef.get
  let lastInf ← lastCpuInformRef.get
  let lastPp ← lastPsciParamUsedRef.get
  let extraMask ← extraPdsSavedMaskRef.get
  let c1 ← if isQemuVirt then pure 0 else Hal.probeRd32 cluster1NoncpuStatus
  let c2 ← if isQemuVirt then pure 0 else Hal.probeRd32 cluster2NoncpuStatus
  let mut pdStr := ""
  if !isQemuVirt then
    for pd in extraPowerDomains do
      let v ← Hal.probeRd32 (pd.cfgAddr + 4)
      let ch := if v == 0xDEADFA17 then "?" else if (v &&& 1) == 1 then "1" else "0"
      pdStr := pdStr ++ " " ++ pd.name ++ "=" ++ ch
    let dpub ← Hal.probeRd32 (pmuPdDpubCfg + 4)
    let dpuf0 ← Hal.probeRd32 (pmuPdDpuf0Cfg + 4)
    let dpuf1 ← Hal.probeRd32 (pmuPdDpuf1Cfg + 4)
    let hsi0 ← Hal.probeRd32 (pmuPdHsi0Cfg + 4)
    let aoc ← Hal.probeRd32 (pmuPdAocCfg + 4)
    let bitOf (x : UInt32) := if x == 0xDEADFA17 then "?" else if (x &&& 1) == 1 then "1" else "0"
    pdStr := pdStr ++ " DPUB=" ++ bitOf dpub ++ " DPUF0=" ++ bitOf dpuf0 ++
      " DPUF1=" ++ bitOf dpuf1 ++ " HSI0=" ++ bitOf hsi0 ++ " AOC=" ++ bitOf aoc
  return "STANDBY s1=" ++ (if st.stage1Sicd then "1" else "0") ++
    " s2=" ++ (if st.stage2DpuOff then "1" else "0") ++
    " s3=" ++ (if st.stage3PdsDvfsAoc then "1" else "0") ++
    " s4=" ++ (if st.stage4UsbOff then "1" else "0") ++
    " s5=" ++ (if st.stage5UfsAh8 then "1" else "0") ++
    " inf0=" ++ (if inform0 then "1" else "0") ++
    " inf0Rc=" ++ Console.hex64Str inf0Rc ++
    " s1Blk=" ++ s1Blk ++
    " cpuInf=" ++ Nat.repr lastInf.toNat ++
    " psciP=" ++ Console.hex64Str lastPp ++
    " c1=" ++ Console.hex64Str c1.toUInt64 ++
    " c2=" ++ Console.hex64Str c2.toUInt64 ++
    " pdOff=" ++ Console.hex64Str extraMask.toUInt64 ++
    pdStr ++ "\n"

private def fmtHex (v : UInt64) (digits : Nat) : String := Id.run do
  let mut chars : List Char := []
  for i in [:digits] do
    chars := hexChar (v >>> (i * 4).toUInt64) :: chars
  return "0x" ++ String.ofList chars

/-- Read-only probe of CPU idle capabilities: `ID_AA64ISAR2_EL1` (`FEAT_WFxT`),
    `GICv3` distributor/redistributor/ICC registers, `CNTHP_EL2` verification state,
    and `PSCI_FEATURES` for `CPU_SUSPEND` (`0xC4000001`). -/
def probeCpuIdleCaps : BaseIO String := do
  let isQemu ← isQemuRef.get
  let isar2 ← Hal.readIsar2
  let wfxt := isar2 &&& 0xF
  let gicdCtlr ← Gicv3.gicv3DiagWord isQemu 0
  let gicdTyper ← Gicv3.gicv3DiagWord isQemu 1
  let gicrTyper ← Gicv3.gicv3DiagWord isQemu 2
  let gicrWaker ← Gicv3.gicv3DiagWord isQemu 3
  let gicrPidr2 ← Gicv3.gicv3DiagWord isQemu 4
  let gicrIgrp0 ← Gicv3.gicv3DiagWord isQemu 5
  let gicrIsen0 ← Gicv3.gicv3DiagWord isQemu 6
  let iccSre ← Gicv3.gicv3DiagWord isQemu 7
  let iccPmr ← Gicv3.gicv3DiagWord isQemu 8
  let iccIgrp1 ← Gicv3.gicv3DiagWord isQemu 9
  let iccHppir1 ← Gicv3.gicv3DiagWord isQemu 10
  let wfiState ← Gicv3.gicv3DiagWord isQemu 11
  let wfiDiag ← Gicv3.gicv3DiagWord isQemu 12
  let wfiCnt ← Gicv3.gicv3DiagWord isQemu 13
  let psciFeat ← Gicv3.gicv3DiagWord isQemu 14
  let psciRet ← Gicv3.gicv3DiagWord isQemu 15
  let psciCnt ← Gicv3.gicv3DiagWord isQemu 16
  let gicrPa ← Gicv3.gicv3DiagWord isQemu 17
  let mode ← getIdleMode
  let fb ← lastIdleFallbackRef.get
  let fdtPsci ← fdtPsciParamsRef.get
  let mut psciList := "["
  let mut firstP := true
  for p in fdtPsci do
    if !firstP then psciList := psciList ++ ","
    firstP := false
    psciList := psciList ++ fmtHex p.toUInt64 8
  psciList := psciList ++ "]"
  return "CPUIDLE mode=" ++ Nat.repr mode.toNat ++ "(" ++ idleModeName mode ++ ")" ++
    " fb=" ++ fmtHex fb 2 ++
    " isar2=" ++ fmtHex isar2 16 ++
    " wfxt=" ++ Nat.repr wfxt.toNat ++
    " gicd=" ++ fmtHex gicdCtlr 8 ++ "/" ++ fmtHex gicdTyper 8 ++
    " gicrPa=" ++ fmtHex gicrPa 8 ++
    " gicr=" ++ fmtHex gicrTyper 8 ++ "/" ++ fmtHex gicrWaker 8 ++ "/" ++ fmtHex gicrPidr2 8 ++
    " igrp0=" ++ fmtHex gicrIgrp0 8 ++ " isen0=" ++ fmtHex gicrIsen0 8 ++
    " icc=" ++ fmtHex iccSre 2 ++ "/" ++ fmtHex iccPmr 2 ++ "/" ++ fmtHex iccIgrp1 2 ++ "/" ++ fmtHex iccHppir1 4 ++
    " wfiSt=" ++ (if wfiState == 1 then "ok" else if wfiState == 0 then "untested" else "fail") ++
    " wfiDiag=" ++ fmtHex wfiDiag 10 ++ " wfiCnt=" ++ Nat.repr wfiCnt.toNat ++
    " psciFeat=" ++ fmtHex psciFeat 16 ++ " psciRet=" ++ fmtHex psciRet 16 ++ " psciCnt=" ++ Nat.repr psciCnt.toNat ++
    " fdtPsci=" ++ psciList ++ "\n"

def statusString (isQemuVirt : Bool) : BaseIO String := do
  -- Non-blocking read-only telemetry: returns cached FG/charger state immediately (<1ms) + live GPIO buttons
  isQemuRef.set isQemuVirt
  let btns ← readButtons isQemuVirt
  let pct ← batPctRef.get
  let chg ← chargingRef.get
  let vc ← vcellMvRef.get
  let cur ← currMaS16Ref.get
  let avg ← avgCurrMaS16Ref.get
  let tmp ← tempDcS16Ref.get
  let vbus ← vbusPresRef.get
  let fgOn ← fgOnlineRef.get
  let slp ← isScreenSleeping
  let scSt ← getScreenState
  let idlePct ← getIdlePct
  let mode ← getIdleMode
  let pctStr := if pct <= 100 then Nat.repr pct.toNat ++ "%" else "--"
  return "PWR bat=" ++ pctStr ++
    " fg=" ++ (if fgOn then "1" else "0") ++
    " chg=" ++ (if chg then "1" else "0") ++
    " vcell=" ++ Nat.repr vc.toNat ++ "mV" ++
    " curr=" ++ fmtSigned16 cur ++ "mA" ++
    " avgCurr=" ++ fmtSigned16 avg ++ "mA" ++
    " pwr=" ++ fmtPowerMw vc (if avg != 0 then avg else cur) ++ "mW" ++
    " temp01=" ++ fmtSigned16 tmp ++
    " vbus=" ++ (if vbus then "1" else "0") ++
    " btns=" ++ fmtHex btns 1 ++
    " sleep=" ++ (if slp then "1" else "0") ++
    " screen=" ++ screenStateName scSt ++
    " idlePct=" ++ Nat.repr idlePct.toNat ++ "%" ++
    " idleMode=" ++ Nat.repr mode.toNat ++
    " idle=" ++ idleModeName mode ++ "\n"

/-- Pure helper computing MAX77779 `CHG_CNFG_00` (`0xBC`) CHGIN-suspend value:
    clears `MODE[3:0]` to `0x00` (`MAX77779_CHGR_MODE_ALL_OFF`) while preserving upper bits `[7:4]`. -/
def chginSuspendVal (origCnfg00 : UInt64) : UInt64 :=
  origCnfg00 &&& 0xF0

/-- Pure signed-16 to biased unsigned (`+32768`) decoder (`-32768..+32767` -> `0..65535`).
    Avoids `Int` runtime helpers (`lean_int_add`/`lean_int_ediv`) in bare-metal EL2. -/
def s16ToBiased (v : UInt64) : UInt64 :=
  (v &&& 0xFFFF) ^^^ 0x8000

/-- Pure biased unsigned (`0..65535`) to signed-16 (`UInt64` low 16 bits) encoder. -/
def biasedToS16 (b : UInt64) : UInt64 :=
  (b &&& 0xFFFF) ^^^ 0x8000

/-- Pure signed-16 integer mean from `(sumBiased, count)` using pure `UInt64` arithmetic. -/
def meanBiased16 (sumBiased count : UInt64) : UInt64 :=
  if count == 0 then 0
  else biasedToS16 (sumBiased / count)

/-- Safe timed MAX77779 CHGIN input-suspend battery-draw measurement.
    Temporarily writes `suspendVal` to `addrChg` register `cnfgReg`, samples MAX77779 FG
    `Current(0x1C)` & `AvgCurrent(0x1D)` for `durationMs` (clamped to `1500..10000` ms) using
    `idleSleepMs` slices (preserving active CPU idle mode + USB keep-alive!), computes settled
    mean battery draw after the first 1s buck-off transient, and ALWAYS unconditionally restores
    `orig` before returning. -/
def measureBatteryDrawSuspendedMs (isQemuVirt : Bool) (cnfgReg suspendVal durationMs : UInt64) : BaseIO String := do
  if isQemuVirt then
    return "BATT_DRAW qemu=1 skipped\n"
  if (← Hal.probeRd32 hsi2c6Base) == 0xDEADFA17 then
    return "BATT_DRAW err=i2c_fault\n"
  let origRaw ← hsi2c6ReadReg false addrChg cnfgReg false
  if (origRaw &&& okBit) == 0 then
    return "BATT_DRAW err=read_orig reg=" ++ fmtHex cnfgReg 2 ++ " raw=" ++ fmtHex origRaw 8 ++ "\n"
  let orig := origRaw &&& 0xFF
  let susp := suspendVal &&& 0xFF
  let clampedMs :=
    if durationMs < 1500 then 1500
    else if durationMs > 10000 then 10000
    else durationMs
  let steps : Nat := (clampedMs / 500).toNat
  let wrRes ← hsi2c6WriteReg false addrChg cnfgReg susp
  let rbSusp ← hsi2c6ReadReg false addrChg cnfgReg false
  let suspOk := (wrRes &&& okBit) != 0 && (rbSusp &&& okBit) != 0 && (rbSusp &&& 0xFF) == susp
  let mut lastVc : UInt64 := 0
  let mut lastCur : UInt64 := 0
  let mut lastAvg : UInt64 := 0
  let mut lastTmp : UInt64 := 0
  let mut lastD1 : UInt64 := 0
  let mut lastD2 : UInt64 := 0
  let mut samples : Nat := 0
  let mut settledSumBiased : UInt64 := 0
  let mut settledCnt : UInt64 := 0
  let mut minCurBiased : UInt64 := 0xFFFF
  let mut maxCurBiased : UInt64 := 0
  if suspOk then
    for idx in [:steps] do
      -- Use active CPU idle mode in 250ms slices so we measure TRUE idle draw (not busy-spin!)
      idleSleepMs false 250
      idleSleepMs false 250
      let rVcl ← hsi2c6ReadReg false addrFg regFgVCell true
      let rCur ← hsi2c6ReadReg false addrFg regFgCurrent true
      let rAvg ← hsi2c6ReadReg false addrFg regFgAvgCurrent true
      let rTmp ← hsi2c6ReadReg false addrFg regFgTemp true
      let rD1 ← hsi2c6ReadReg false addrChg regChgDetails01 false
      let rD2 ← hsi2c6ReadReg false addrChg regChgDetails02 false
      if (rVcl &&& okBit) != 0 then lastVc := scaleVcellMv rVcl
      if (rCur &&& okBit) != 0 then
        lastCur := scaleCurrMaSigned16 rCur
        -- Skip first 2 ticks (1000ms) so CHGIN buck-off transient settles cleanly
        if idx >= 2 then
          let cb := s16ToBiased lastCur
          settledSumBiased := settledSumBiased + cb
          settledCnt := settledCnt + 1
          if cb < minCurBiased then minCurBiased := cb
          if cb > maxCurBiased then maxCurBiased := cb
      if (rAvg &&& okBit) != 0 then lastAvg := scaleCurrMaSigned16 rAvg
      if (rTmp &&& okBit) != 0 then lastTmp := scaleTempDeciCSigned16 rTmp
      if (rD1 &&& okBit) != 0 then lastD1 := rD1 &&& 0xFF
      if (rD2 &&& okBit) != 0 then lastD2 := rD2 &&& 0xFF
      samples := samples + 1
  -- ALWAYS unconditionally restore original CHGIN register (retry up to 3x)
  let mut restoredVal : UInt64 := 0xFF
  let mut restoreOk : Bool := false
  for _ in [:3] do
    let _ ← hsi2c6WriteReg false addrChg cnfgReg orig
    let rb ← hsi2c6ReadReg false addrChg cnfgReg false
    if (rb &&& okBit) != 0 then
      restoredVal := rb &&& 0xFF
      if restoredVal == orig then
        restoreOk := true
        break
  let meanCur := if settledCnt > 0 then meanBiased16 settledSumBiased settledCnt else lastCur
  let minCur := if settledCnt > 0 then biasedToS16 minCurBiased else lastCur
  let maxCur := if settledCnt > 0 then biasedToS16 maxCurBiased else lastCur
  let (meanNeg, meanMw) := calcPowerMwSigned lastVc meanCur
  if meanNeg && meanMw > 0 then
    accLastDrawMwRef.set meanMw
    let absMa := (0x10000 - (meanCur &&& 0xFFFF)) &&& 0xFFFF
    accLastDrawMaRef.set absMa
    if meanMw > (← accPeakDrawMwRef.get) then
      accPeakDrawMwRef.set meanMw
  let mode ← getIdleMode
  let scSt ← getScreenState
  return "BATT_DRAW reg=" ++ fmtHex cnfgReg 2 ++
    " orig=" ++ fmtHex orig 2 ++
    " susp=" ++ fmtHex susp 2 ++
    " suspOk=" ++ (if suspOk then "1" else "0") ++
    " ms=" ++ Nat.repr clampedMs.toNat ++
    " samples=" ++ Nat.repr samples ++
    " screen=" ++ screenStateName scSt ++
    " idle=" ++ idleModeName mode ++
    " vcell=" ++ Nat.repr lastVc.toNat ++ "mV" ++
    " meanCurr=" ++ fmtSigned16 meanCur ++ "mA" ++
    " curr=" ++ fmtSigned16 lastCur ++ "mA" ++
    " minCurr=" ++ fmtSigned16 minCur ++ "mA" ++
    " maxCurr=" ++ fmtSigned16 maxCur ++ "mA" ++
    " avgCurr=" ++ fmtSigned16 lastAvg ++ "mA" ++
    " pwr=" ++ fmtPowerMw lastVc meanCur ++ "mW" ++
    " temp01=" ++ fmtSigned16 lastTmp ++
    " d01=" ++ fmtHex lastD1 2 ++ " d02=" ++ fmtHex lastD2 2 ++
    " restored=" ++ fmtHex restoredVal 2 ++
    " restoreOk=" ++ (if restoreOk then "1" else "0") ++ "\n"

/-- Backwards-compatible 8-second explicit-register CHGIN-suspend measurement. -/
def measureBatteryDrawSuspended (isQemuVirt : Bool) (cnfgReg suspendVal : UInt64) : BaseIO String :=
  measureBatteryDrawSuspendedMs isQemuVirt cnfgReg suspendVal 8000

/-- Safe timed CHGIN-suspend true battery-draw measurement using verified Pixel 9 `MAX77779_CHG_CNFG_00` (`0xBC`).
    Reads `orig` from `0xBC`, sets `MODE[3:0] = 0x00` (`ALL_OFF`), samples FG for `durationMs`
    (default 4000ms) in `idleSleepMs` slices, and unconditionally restores `orig`. -/
def measureBatteryDrawMs (isQemuVirt : Bool) (durationMs : UInt64 := 4000) : BaseIO String := do
  if isQemuVirt then
    return "BATT_DRAW qemu=1 skipped\n"
  if (← Hal.probeRd32 hsi2c6Base) == 0xDEADFA17 then
    return "BATT_DRAW err=i2c_fault\n"
  let origRaw ← hsi2c6ReadReg false addrChg regChgCnfg00 false
  if (origRaw &&& okBit) == 0 then
    return "BATT_DRAW err=read_cnfg00 raw=" ++ fmtHex origRaw 8 ++ "\n"
  let orig := origRaw &&& 0xFF
  measureBatteryDrawSuspendedMs false regChgCnfg00 (chginSuspendVal orig) durationMs

/-- Default 4-second live CHGIN-suspend true battery-draw measurement (suitable for console `'EU'`). -/
def measureBatteryDrawLive (isQemuVirt : Bool) : BaseIO String :=
  measureBatteryDrawMs isQemuVirt 4000

/-- Probes MAX77779 charger configuration registers (`0xB0..0xC8`) read-only,
    reporting CHGIN/FG state without writing any charger register. -/
def measureBatteryDraw (isQemuVirt : Bool) : BaseIO String := do
  if isQemuVirt then
    return "BATT_DRAW qemu=1 skipped (no MAX77779)\n"
  if (← Hal.probeRd32 hsi2c6Base) == 0xDEADFA17 then
    return "BATT_DRAW err=i2c_fault\n"
  let mut dump := "BATT_DRAW probe chg(0x69):"
  for off in [:25] do
    let reg := 0xB0 + off.toUInt64
    let r ← hsi2c6ReadReg false addrChg reg false
    if (r &&& okBit) != 0 then
      dump := dump ++ " " ++ fmtHex reg 2 ++ "=" ++ fmtHex (r &&& 0xFF) 2
    else
      dump := dump ++ " " ++ fmtHex reg 2 ++ "=ERR"
  let rVcl ← hsi2c6ReadReg false addrFg regFgVCell true
  let rCur ← hsi2c6ReadReg false addrFg regFgCurrent true
  let rAvg ← hsi2c6ReadReg false addrFg regFgAvgCurrent true
  let rTmp ← hsi2c6ReadReg false addrFg regFgTemp true
  let rTcpc ← hsi2c6ReadReg false addrTcpc regTcpcPwrStat false
  let vc := if (rVcl &&& okBit) != 0 then scaleVcellMv rVcl else 0
  let cur := if (rCur &&& okBit) != 0 then scaleCurrMaSigned16 rCur else 0
  let avg := if (rAvg &&& okBit) != 0 then scaleCurrMaSigned16 rAvg else 0
  let tmp := if (rTmp &&& okBit) != 0 then scaleTempDeciCSigned16 rTmp else 0
  let vbus := if (rTcpc &&& okBit) != 0 then (if (rTcpc &&& 0x04) != 0 then "1" else "0") else "?"
  return dump ++
    " | vcell=" ++ Nat.repr vc.toNat ++ "mV" ++
    " curr=" ++ fmtSigned16 cur ++ "mA" ++
    " avgCurr=" ++ fmtSigned16 avg ++ "mA" ++
    " pwr=" ++ fmtPowerMw vc (if avg != 0 then avg else cur) ++ "mW" ++
    " temp01=" ++ fmtSigned16 tmp ++
    " vbus=" ++ vbus ++
    " cnfg00=0xbc(ready)\n"

def selfTestPower (scratchBase : UInt64) : BaseIO Bool := do
  let btnOk :=
    decodeButtons 0xFFFFFFFF 0xFFFFFFFF == 0 &&
    decodeButtons 0xFFFFFFFE 0xFFFFFFFF == btnPower &&
    decodeButtons 0xFFFFFFFD 0xFFFFFFFF == btnVolDown &&
    decodeButtons 0xFFFFFFFF 0xFFFFFFFB == btnVolUp &&
    decodeButtons 0xFFFFFFFC 0xFFFFFFFB == (btnPower ||| btnVolDown ||| btnVolUp)
  let s0 : ButtonState := {}
  let (s1, a1) := stepButtonState s0 btnPower 1000
  let (s2, a2) := stepButtonState s1 0 1250
  let shortSleepOk := !a1.sleepToggle && !a1.powerOff && a2.sleepToggle && s2.screenSleeping && !a2.powerOff
  let (s3, a3) := stepButtonState s2 btnPower 2000
  let (_, a4) := stepButtonState s3 btnPower 5100
  let longOffOk := !a3.powerOff && a4.powerOff
  let (_, aUp) := stepButtonState {} btnVolUp 100
  let (sd1, aDn1) := stepButtonState {} btnVolDown 100
  let (_, aDn2) := stepButtonState sd1 btnVolDown 300
  let volOk := aUp.volUpPress && !aDn1.volDownFastboot && aDn2.volDownFastboot
  let scaleOk :=
    scaleVcellMv 0xD000 == 4160 &&
    scaleSocPct 0x5580 == 85 &&
    scaleCurrMaSigned16 3200 == 1000 &&
    scaleCurrMaSigned16 0xF9C0 == 0xFE0C &&
    scaleTempDeciCSigned16 0x1900 == 250 &&
    isChargingFromRegs 500 0 &&
    isChargingFromRegs 0xFE00 0x20 &&
    !isChargingFromRegs 0xFE00 0 &&
    Hal.isSmcAllowlisted psciSystemOffFid 0 0
  let inactOk :=
    let i0 : InactivityState := { screenState := .awake, lastActivityMs := 1000, autoSleepEnabled := true }
    let (i1, ia1) := stepInactivityState i0 30999
    let (i2, ia2) := stepInactivityState i1 31000
    let (i3, ia3) := stepInactivityState i2 60999
    let (i4, ia4) := stepInactivityState i3 61000
    let (i5, ia5) := stepInactivityState i0 90000
    let iDis : InactivityState := { screenState := .awake, lastActivityMs := 1000, autoSleepEnabled := false }
    let (i6, ia6) := stepInactivityState iDis 90000
    i1.screenState == .awake && !ia1.dimTransition && !ia1.sleepTransition &&
    i2.screenState == .dimmed && ia2.dimTransition && !ia2.sleepTransition &&
    i3.screenState == .dimmed && !ia3.sleepTransition &&
    i4.screenState == .sleeping && ia4.sleepTransition &&
    i5.screenState == .sleeping && ia5.sleepTransition &&
    i6.screenState == .awake && !ia6.dimTransition && !ia6.sleepTransition
  let modeOk :=
    clampIdleMode 0 == 0 &&
    clampIdleMode 1 == 1 &&
    clampIdleMode 2 == 2 &&
    clampIdleMode 3 == 3 &&
    clampIdleMode 4 == 1 &&
    clampIdleMode 255 == 1 &&
    idleModeName 0 == "spin" &&
    idleModeName 1 == "wfet" &&
    idleModeName 2 == "cnthp_wfi" &&
    idleModeName 3 == "psci_suspend"
  let mathOk :=
    calcIdlePct 0 0 == 0 &&
    calcIdlePct 0 1000 == 0 &&
    calcIdlePct 750 1000 == 75 &&
    calcIdlePct 1500 1000 == 100 &&
    calcPowerMwSigned 4000 0xFEE0 == (true, 1152) &&
    calcPowerMwSigned 4200 500 == (false, 2100) &&
    calcPowerMwSigned 4000 0 == (false, 0) &&
    fmtPowerMw 4000 0xFEE0 == "-1152" &&
    fmtPowerMw 4200 500 == "+2100" &&
    chginSuspendVal 0x05 == 0x00 &&
    chginSuspendVal 0xA5 == 0xA0 &&
    s16ToBiased 0xFECE == 32462 &&
    biasedToS16 32462 == 0xFECE &&
    meanBiased16 (s16ToBiased 0xFED4 * 3) 3 == 0xFED4 &&
    meanBiased16 (s16ToBiased 200 * 3) 3 == 200 &&
    dischargeDeltaUah 0xFE0C 3600 == 500 &&
    dischargeDeltaUah 500 3600 == 0 &&
    calcAvgDrainMa 500 3600 == 500 &&
    estimateHoursTenths 80 5060 200 == 202 &&
    chgrModeBuckOnlyVal 0x05 == 0x04 &&
    chgrModeChargeOnVal 0xA4 == 0xA5 &&
    nextChargeLimitHold true false 80 &&
    nextChargeLimitHold true true 78 &&
    !nextChargeLimitHold true true 75 &&
    !nextChargeLimitHold false true 95 &&
    nextAutoBatterySaver false false true 20 &&
    nextAutoBatterySaver true false true 23 &&
    !nextAutoBatterySaver true false true 25 &&
    !nextAutoBatterySaver true true true 15
  let t0 ← Hal.timeMs
  setIdleMode 1
  idleSleepMs true 5
  let t1 ← Hal.timeMs
  let wfiSleepOk := t1 >= t0 + 3
  let pStrT ← statusString true
  let pStrF ← statusString false
  let drawQ ← measureBatteryDraw true
  let drawLiveQ ← measureBatteryDrawLive true
  let strOk := pStrT.startsWith "PWR bat=" && pStrF.startsWith "PWR bat=" &&
    drawQ.startsWith "BATT_DRAW qemu=1" && drawLiveQ.startsWith "BATT_DRAW qemu=1"
  -- 5-stage deep standby pure helpers, toggles & PD power-off/restore
  let savedSt ← standbyStagesRef.get
  let s1Def := savedSt.stage1Sicd && savedSt.stage2DpuOff && !savedSt.stage3PdsDvfsAoc &&
    !savedSt.stage4UsbOff && !savedSt.stage5UfsAh8
  setStandbyStage 1 true; setStandbyStage 2 true; setStandbyStage 3 true
  setStandbyStage 4 true; setStandbyStage 5 true
  let stAll ← getStandbyStages
  let stOnOk := stAll.stage1Sicd && stAll.stage2DpuOff && stAll.stage3PdsDvfsAoc &&
    stAll.stage4UsbOff && stAll.stage5UfsAh8
  setStandbyStage 1 false; setStandbyStage 2 false; setStandbyStage 3 false
  setStandbyStage 4 false; setStandbyStage 5 false
  let stOff ← getStandbyStages
  let stOffOk := !stOff.stage1Sicd && !stOff.stage2DpuOff && !stOff.stage3PdsDvfsAoc &&
    !stOff.stage4UsbOff && !stOff.stage5UfsAh8
  let sicdOk :=
    chooseSleepCpuInform false true 0 0 == cpuInformC2 &&
    chooseSleepCpuInform true false 0 0 == cpuInformC2 &&
    chooseSleepCpuInform true true 1 0 == cpuInformCpd &&
    chooseSleepCpuInform true true 0 1 == cpuInformCpd &&
    chooseSleepCpuInform true true 0 0 == cpuInformSicd &&
    selectPsciSuspendParam #[] true == 0 &&
    selectPsciSuspendParam #[0x00010002, 0x01010010, 0x02010020] true == 0x02010020 &&
    selectPsciSuspendParam #[0x00010002, 0x01010010] false == 0
  let pdMaskNoSkip ← powerOffExtraPds true false
  let pdMaskSkip ← powerOffExtraPds true true
  restoreExtraPdsOnWake true
  let pdOk := pdMaskNoSkip == 0x3F && pdMaskSkip == 0x2F &&
    (← extraPdsSavedMaskRef.get) == 0 &&
    pmuInform0Addr == 0x15460800 && cpuInform0Addr == 0x15460860 &&
    cluster1NoncpuStatus == 0x15461504 && cluster2NoncpuStatus == 0x15461704 &&
    Hal.isSmcAllowlisted smcCmdPrivReg pmuInform0Addr 1 &&
    Hal.isSmcAllowlisted smcCmdPrivReg cpuInform0Addr 0xFFFFFFFF &&
    Hal.isSmcAllowlisted smcCmdPrivReg pmuPdHsi0Cfg 1
  let stStr ← standbyStatusString true
  let stageOk := s1Def && stOnOk && stOffOk && sicdOk && pdOk && stStr.startsWith "STANDBY s1="
  standbyStagesRef.set savedSt
  let ok := btnOk && shortSleepOk && longOffOk && volOk && scaleOk &&
    inactOk && modeOk && mathOk && wfiSleepOk && strOk && stageOk
  Console.puts scratchBase "QEMU Power/FG   : "
  Console.println scratchBase (if ok then "PASS (GPIO/FG/WFET/INACT/5STAGE)" else "FAIL")
  return ok

end Power

end SiloEl2
