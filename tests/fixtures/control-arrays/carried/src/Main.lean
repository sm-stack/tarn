import Tarn.Prelude
open Tarn Tarn.Surface
open scoped Tarn.Surface.WordOps

/- A branch that holds a loop and reads the words it changes. It becomes a loop
   of one turn at most, and `dst`, `claim` and `digest` start in its state: they
   are not handed over a second time beside it. -/

@[external "carried(uint256,uint256)(uint256)"]
def carried (seed start : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut s := Array.replicate 96 (0 : Nat)
    let mut digest := seed
    let mut dst := 8
    let mut claim := start
    for r in [0:5] do
      s[0] := (digest + r) &&& 0xffffffff
      for j in [0:4] do
        s[4+j] := digest >>> (8*j)
      digest := digest * 3 + s[0]
      if r < 4 then
        let x := s[0] * 7 + digest
        s[dst] := digest
        s[dst+1] := x
        for k in [0:6] do
          claim := claim + s[dst+k] * x
          s[dst+k] := claim
        dst := dst + 12
    return claim + s[9] + s[40]
