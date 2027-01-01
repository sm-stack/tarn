import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 64 (0 : Nat)
    xs[0] := loadWord 0
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i
      xs[i] := a * 7 + i
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i
      xs[i] := a * 11 + i
    return [xs[loadWord 32 &&& 63]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
