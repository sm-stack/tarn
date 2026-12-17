import Adder.Prelude
open Adder Adder.Prelude

-- The widest computed array below: results longer than this revert.
set_option adder.returnWords 8

@[external "squares(uint256)(uint256[])"]
def squares (n : Word) : May (Array Word) := kernel_do
  require! (n < 9)
  let n := wand n 15
  let mut out := zeros n
  for i in [0:n] do
    out[i] := i * i
  return out

@[external "tagged(uint256,bytes)(uint256,bytes)"]
def taggedBytes (tag : Word) (xs : BytesSlice) := (tag, xs)

@[external "both(bytes,bytes)(bytes,bytes)"]
def both (a b : BytesSlice) := (a, b)

@[external "vector(uint256)(uint256,uint256[])"]
def vector (x : Word) : May (Word × Array U256) := kernel_do
  let mut a := zeros 3
  a[0] := x
  a[1] := x + 1
  a[2] := x + 2
  return (x, a)
