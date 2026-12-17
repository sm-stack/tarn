import Whir
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Airbender
open scoped Adder.Surface.WordOps
open State (valid cursor)
set_option adder.closedFrames true
set_option maxRecDepth 32000

def verify : View (List Nat) := adder_do
  unchecked do
    let cd ← context
    require! (← View.callValue) == 0
    require! chain cd == 1
    require! ((cd 284 >>> 248) &&& 3) == 0
    let initial ← startGkr State.zeros
    require! initial[valid] == 1
    let reduced ← compress initial
    let s ← circuit reduced
    require! s[valid] == 1
    require! s[cursor] == whirStart-8
    let batch ← handoff s
    require! batch[valid] == 1
    let result ← whir batch
    require! result[valid] == 1
    require! result[cursor] == (← View.calldataLength)
    require! (← terminal result) == 1
    -- The registry expects the public input first, then the chain hash.
    return [cd 40, cd 72]
