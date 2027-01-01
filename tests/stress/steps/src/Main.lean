import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 64 (0 : Nat)
    xs[0] := loadWord 0
    let k := loadWord 32
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
    let k := loadWord 64
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
    let k := loadWord 96
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
    let k := loadWord 128
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
    let k := loadWord 160
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
    let k := loadWord 192
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
    let k := loadWord 224
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
    let k := loadWord 256
    for i in [0:32] do
      let a := xs[i]
      xs[i+32] := a + i + k
      xs[i] := a * 7 + k
    return [xs[loadWord 320 &&& 63]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
