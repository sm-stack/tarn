import Tarn.Prelude
open Tarn Tarn.Surface
open scoped Tarn.Surface.WordOps

/- An array that goes from turn to turn. Laid out as three calls it costs the
   least and has no proof: `GenArr` refuses the entry's read of its first word.
   The next layout has one. -/

@[internal] def step (input : Array Nat) (round x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    if round == 0 then
      s[0] := s[1] ^^^ x
    else
      s[1] := s[0] ^^^ (x >>> 8)
    s[2] := s[2] ^^^ (x >>> round)
    return s

@[external "handed(uint256)(uint256,uint256,uint256)"]
def handed (x : Nat) : Pure (Nat × Nat × Nat) := tarn_do
  unchecked do
    let mut s := Array.replicate 3 (0 : Nat)
    for round in [0:3] do
      s ← step s round x
    return (s[0], s[1], s[2])
