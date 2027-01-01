import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 64 (0 : Nat)
    xs[0] := loadWord 0
    let b := loadWord 32
    let i := loadWord 64 &&& 63
    let a1 := xs[i]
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
    xs[i] := a
    let mut image1 := Array.replicate 2 (0 : Nat)
    image1[0] := xs[0]
    image1[1] := xs[16]
    let digest ← Pure.keccakArray image1 0 2 32
    xs[0] := digest
    let a2 := xs[i]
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
    xs[i] := a
    let mut image2 := Array.replicate 2 (0 : Nat)
    image2[0] := xs[0]
    image2[1] := xs[16]
    let digest ← Pure.keccakArray image2 0 2 32
    xs[0] := digest
    let a3 := xs[i]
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
    xs[i] := a
    let mut image3 := Array.replicate 2 (0 : Nat)
    image3[0] := xs[0]
    image3[1] := xs[16]
    let digest ← Pure.keccakArray image3 0 2 32
    xs[0] := digest
    let a4 := xs[i]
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
    xs[i] := a
    let mut image4 := Array.replicate 2 (0 : Nat)
    image4[0] := xs[0]
    image4[1] := xs[16]
    let digest ← Pure.keccakArray image4 0 2 32
    xs[0] := digest
    return [xs[i]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
