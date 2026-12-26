import Tarn.Prelude
open Tarn Tarn.Surface
open scoped Tarn.Surface.WordOps

/- A table of numerals named above a branch and read below it, where the code
   after the branch is a loop of one turn that takes the array it writes. -/

error! BadRound()

@[internal] def low (input : Array Nat) (x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[0] := s[1] ^^^ x
    return s

@[internal] def high (input : Array Nat) (x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[1] := s[0] ^^^ (x >>> 8)
    return s

@[internal] def step (input : Array Nat) (round x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let roots : Array Nat := #[0x293b319b108c8a, 0x5fd71148d95a18, 0xdec53d5a27f171]
    if round == 0 then
      s ← low s x
    else
      s ← high s x
    s[2] := s[2] ^^^ roots[round]
    return s

@[external "numerals(uint256,uint256)(uint256,uint256,uint256)"]
def numerals (round x : Nat) : Pure (Nat × Nat × Nat) := tarn_do
  require! round < 3, BadRound
  unchecked do
    let mut s := Array.replicate 3 (0 : Nat)
    s[0] := x
    s[1] := 1
    s ← step s round x
    return (s[0], s[1], s[2])
