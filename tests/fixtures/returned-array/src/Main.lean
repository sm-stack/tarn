/- A frame returns an array of eight words and loops in other frames read it. -/
import Tarn.Prelude
open Tarn.Surface

@[internal] def load (start : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut a := Array.replicate 8 0
    for i in [0:8] do
      a[i] := (← Pure.loadWord (Tarn.wadd start (Tarn.wmul 32 i)))
    return a

@[internal] def row (a b : Array Nat) (i : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut s := 0
    for j in [0:8] do
      s := Tarn.wmulmod (Tarn.wadd s a[j]) b[Tarn.wand (Tarn.wadd i j) 7] 2130706433
    return s

@[internal] def rows (a b : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut acc := 0
    for i in [0:8] do
      let s ← row a b i
      acc := Tarn.wxor acc s
    return acc

def correlate : Pure Nat := tarn_do
  let a ← load 0
  let b ← load 256
  let c ← rows a b
  let d ← rows b a
  return Tarn.wxor c (Tarn.wmul 3 d)
