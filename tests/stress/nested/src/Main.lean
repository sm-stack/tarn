import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def mix (a b : Nat) : Nat :=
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
  a

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 64 (0 : Nat)
    xs[0] := loadWord 0
    let b := loadWord 32
    for i in [0:16] do
      let a := xs[i]
      let a := a + 1
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[i] := a
      let a := xs[i]
      let a := a + 2
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[i] := a
      let a := xs[i]
      xs[i+16] := mix (mix (mix a b) b) b
    let b := loadWord 64
    for i in [0:16] do
      let a := xs[i]
      let a := a + 1
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[i] := a
      let a := xs[i]
      let a := a + 2
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[i] := a
      let a := xs[i]
      xs[i+16] := mix (mix (mix a b) b) b
    let b := loadWord 96
    for i in [0:16] do
      let a := xs[i]
      let a := a + 1
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[i] := a
      let a := xs[i]
      let a := a + 2
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      let a := a * b + b
      xs[i] := a
      let a := xs[i]
      xs[i+16] := mix (mix (mix a b) b) b
    let mut image := Array.replicate 2 (0 : Nat)
    image[0] := xs[0]
    image[1] := xs[16]
    let digest ← Pure.keccakArray image 0 2 32
    xs[0] := digest
    return [xs[loadWord 320 &&& 63]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
