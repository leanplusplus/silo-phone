import SiloPlatform.Types
import SiloMirage.El1Runtime

/-! Portable `HelloMirage` Unikernel written purely against `SiloPlatform.PlatformEnv`. -/

namespace SiloMirage

namespace HelloMirage

private def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def runHello (env : @& SiloPlatform.PlatformEnv) (liveFn peakFn : BaseIO UInt64) : BaseIO UInt64 := do
  let t0 ← env.clock.nowMs
  let f30 := fib 30
  let t1 ← env.clock.nowMs
  let live ← liveFn
  let peak ← peakFn
  let line := "[MIRAGE/HELLO] boot_ms=" ++ Nat.repr t0.toNat ++
    " fib30=" ++ Nat.repr f30 ++
    " heap_live=" ++ Nat.repr live.toNat ++ "B" ++
    " heap_peak=" ++ Nat.repr peak.toNat ++ "B" ++
    " dt_ms=" ++ Nat.repr (t1 - t0).toNat ++ "\n"
  SiloPlatform.writeStr env.console line
  return 0

@[export silo_hello_main]
def mirageMain : BaseIO UInt64 :=
  runHello El1Runtime.mkPlatformEnv El1Runtime.heapLive El1Runtime.heapPeak

end HelloMirage

end SiloMirage
