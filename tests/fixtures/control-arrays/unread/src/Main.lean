import Tarn.Prelude
open Tarn Tarn.Prelude

/-- Entry `i` becomes the sum of all entries and `i`. It takes `mode`
and does not read it. -/
@[internal] def step (a : Array Word) (mode i : Word) : May (Array Word) := kernel_do
  let mut a := a
  let mut s := i
  for j in [0:4] do
    s := wadd s a[j]!
  a[i] := s
  return a

/-- The loop returns an array alone and takes a word from outside. -/
@[external "unread(uint256,uint256)(uint256,uint256)"]
def unread (n mode : Word) : May (Word × Word) := kernel_do
  let n := wand n 15
  let mut out := zeros 16
  out[0] := 5
  for i in [1:n] do
    out := (← step out mode i)
  return (out[2]!, mode)
