/-
A kernel written with `Build` whose modulus is not the default: the
Goldilocks prime, 2^64 - 2^32 + 1, named by `modulo` before any node.
`goldRounds(x, n)` starts from `x` and, `n` times, adds the turn's constant
and raises to the seventh power, the power Poseidon takes over this prime.
`n` is required to be at most the table's length.

The table is where `Build` itself uses the modulus: an entry is written as
its residue. The last constant here is above the modulus, so the kernel
holds 4 for it, and the Solidity, which adds the constant as it is written,
agrees only if that residue was taken modulo this prime.
-/
import Adder.Build

open Adder

namespace Control

/-- The Goldilocks prime. -/
def goldilocks : Nat := 0xffffffff00000001

/-- Eight constants; the last is `goldilocks + 4`. -/
def goldConstants : List Nat :=
  [0xb585f766f2144405, 0x7746a55f43921ad7, 0xb2fb0d31cee799b4, 0x0f6760a4803427d7,
   0xe10d666650f4e012, 0x8cae14cb07d09bf1, 0xd438539c95f63e9f, 0xffffffff00000005]

def goldRounds : K (List V) := do
  modulo goldilocks
  let x ← arg 0
  let n ← argWord 1
  require (← below n (← num 9))
  loopWith (argCount 1) [x] fun turn s =>
    match s with
    | [x] => do
      let y ← x + (← turn.entry goldConstants)
      let y2 ← y * y
      let y4 ← y2 * y2
      let y6 ← y4 * y2
      return [← y6 * y]
    | _ => pure s

end Control
