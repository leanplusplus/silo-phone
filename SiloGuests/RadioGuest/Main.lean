import SiloPlatform.Types
import RadioGuest.WifiWpaGuest
import RadioGuest.WifiCtrlGuest
import RadioGuest.ModemFsGuest
import RadioGuest.ModemCtrlGuest

/-! Unified `RadioGuest` Host Test & Verification Entrypoints (`WifiDriverGuest` + `ModemDriverGuest`). -/

namespace RadioGuest

def runHostKats : Bool :=
  WifiWpaGuest.runWpaKatPure && ModemCtrlGuest.runModemPureKat

end RadioGuest
