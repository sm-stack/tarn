import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 64 (0 : Nat)
    xs[0] := loadWord 0
    let b := loadWord 32
    let i := loadWord 64 &&& 63
    for j in [0:16] do
      if j = b then break
      let a1 := xs[j]
      let a := a1 + 1
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[j] := a
      let a2 := xs[j]
      let a := a2 + 2
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[j] := a
      let a3 := xs[j]
      let a := a3 + 3
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[j] := a
      let a4 := xs[j]
      let a := a4 + 4
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[j] := a
    return [xs[i]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
