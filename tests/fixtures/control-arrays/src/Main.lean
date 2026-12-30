import Tarn
open Tarn Tarn.Prelude

-- The widest computed array below: results longer than this revert.
set_option tarn.returnWords 8

def squares (n : Word) : May (Array Word) := kernel_do
  require! (n < 9)
  let n := wand n 15
  let mut out := zeros n
  for i in [0:n] do
    out[i] := i * i
  return out

def taggedBytes (tag : Word) (xs : CallBytes) := (tag, xs)

def both (a b : CallBytes) := (a, b)

def vector (x : Word) : May (Word × Array U256) := kernel_do
  let mut a := zeros 3
  a[0] := x
  a[1] := x + 1
  a[2] := x + 2
  return (x, a)

contract [squares "squares(uint256)(uint256[])", taggedBytes "tagged(uint256,bytes)(uint256,bytes)", both "both(bytes,bytes)(bytes,bytes)", vector "vector(uint256)(uint256,uint256[])"]
