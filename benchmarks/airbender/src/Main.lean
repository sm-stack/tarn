import Whir
open Adder.Surface Adder.Surface.View Airbender
set_option adder.closedFrames true
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

def verify : View (List Nat) := do
  let cd ← context
  require! (← View.callValue) == 0
  require! chain cd == 1
  require! ((cd 284 >>> 248) &&& 3) == 0
  let initial ← startGkr (Array.replicate words (0 : Nat))
  require! initial[valid]! == 1
  let reduced ← compress initial
  let s ← circuit reduced
  require! s[valid]! == 1
  require! s[cursor]! == whirStart-8
  let batch ← handoff s
  require! batch[valid]! == 1
  let result ← whir batch
  require! result[valid]! == 1
  require! result[cursor]! == (← View.calldataLength)
  require! (← terminal result) == 1
  -- The registry expects the public input first, then the chain hash.
  return [cd 40, cd 72]
