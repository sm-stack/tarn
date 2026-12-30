/- One body calls functions 32 times, each on the result of the last. -/
import Tarn.Prelude
open Tarn.Surface

@[internal] def absorb (a : Array Nat) (x k : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut acc := x
    for j in [0:8] do
      acc := Tarn.wmulmod (Tarn.wadd a[j] acc) k 2130706433
    return acc

@[internal] def stir (a : Array Nat) (x k : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut acc := k
    for j in [0:8] do
      acc := Tarn.wmulmod (Tarn.wxor a[j] acc) x 2130706433
    if acc = 0 then throw [1]
    return Tarn.wadd acc 1

def chain : Pure Nat := tarn_do
  unchecked do
    let mut a := Array.replicate 8 0
    for i in [0:8] do
      a[i] := (← Pure.loadWord (Tarn.wmul 32 i))
    let y ← Pure.loadWord 256
    let x0 := y
    let x1 ← absorb a x0 3
    let x2 ← stir a x1 5
    let x3 ← absorb a x2 7
    let x4 ← stir a x3 9
    let x5 ← absorb a x4 11
    let x6 ← stir a x5 13
    let x7 ← absorb a x6 15
    let x8 ← stir a x7 17
    let x9 ← absorb a x8 19
    let x10 ← stir a x9 21
    let x11 ← absorb a x10 23
    let x12 ← stir a x11 25
    let x13 ← absorb a x12 27
    let x14 ← stir a x13 29
    let x15 ← absorb a x14 31
    let x16 ← stir a x15 33
    let x17 ← absorb a x16 35
    let x18 ← stir a x17 37
    let x19 ← absorb a x18 39
    let x20 ← stir a x19 41
    let x21 ← absorb a x20 43
    let x22 ← stir a x21 45
    let x23 ← absorb a x22 47
    let x24 ← stir a x23 49
    let x25 ← absorb a x24 51
    let x26 ← stir a x25 53
    let x27 ← absorb a x26 55
    let x28 ← stir a x27 57
    let x29 ← absorb a x28 59
    let x30 ← stir a x29 61
    let x31 ← absorb a x30 63
    let x32 ← stir a x31 65
    return x32
