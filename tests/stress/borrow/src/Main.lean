import Tarn
open Tarn.Surface
open scoped Tarn.Surface.WordOps

def act : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 32 (0 : Nat)
    xs[loadWord 96 &&& 31] := loadWord 0
    let mut image := Array.replicate 2 (0 : Nat)
    image[0] := xs[0]
    image[1] := xs[1]
    let digest ← Pure.keccakArray image 0 2 32
    xs[1] := digest
    -- The hash borrowed a suffix. Keep enough reads live to force spills
    -- while the original array still holds the result and the input.
    let x0 := xs[0]
    let x1 := xs[1]
    let x2 := xs[2]
    let x3 := xs[3]
    let x4 := xs[4]
    let x5 := xs[5]
    let x6 := xs[6]
    let x7 := xs[7]
    let x8 := xs[8]
    let x9 := xs[9]
    let x10 := xs[10]
    let x11 := xs[11]
    let x12 := xs[12]
    let x13 := xs[13]
    let x14 := xs[14]
    let x15 := xs[15]
    let b := loadWord 32
    let value := xs[loadWord 64 &&& 31]
    let value := value * b + x0
    let value := value * b + x1
    let value := value * b + x2
    let value := value * b + x3
    let value := value * b + x4
    let value := value * b + x5
    let value := value * b + x6
    let value := value * b + x7
    let value := value * b + x8
    let value := value * b + x9
    let value := value * b + x10
    let value := value * b + x11
    let value := value * b + x12
    let value := value * b + x13
    let value := value * b + x14
    let value := value * b + x15
    xs[31] := value
    return [xs[0], xs[31]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM act)
plain_kernel dispatch
