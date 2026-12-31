import Tarn
import Whir
open Tarn.Surface Airbender
open scoped Tarn.Surface.WordOps
open State (valid cursor)
set_option maxRecDepth 32000

def verify : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    require! (← Pure.callValue) == 0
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
    require! result[cursor] == (← Pure.calldataLength)
    require! (← terminal result) == 1
    -- The registry expects the public input first, then the chain hash.
    return [loadWord 40, loadWord 72]

/-- The ordered entry verifies the packed calldata without changing storage. -/
def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM verify)

plain_kernel dispatch
