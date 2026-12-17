import Whir
open Adder.Surface Airbender
open scoped Adder.Surface.WordOps
open State (valid cursor)
set_option maxRecDepth 32000

def verify : View (List Nat) := View.withCall <| adder_do
  unchecked do
    require! (← View.callValue) == 0
    require! chain == 1
    require! ((loadWord 284 >>> 248) &&& 3) == 0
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
    return [loadWord 40, loadWord 72]
