/-
A loop that reads a constant for each turn from a table: `rounds(x, n)` starts
from `x` and, `n` times, adds the turn's constant and raises to the fifth
power. A turn's constant is chosen by the turns left, so the last turn uses
the first entry. `n` is required to be at most the table's length.

No artifact is kept of `rounds` and nothing is proved of its code: the
function is proved as `roundsPlain` (`Plain.lean`), and each check lays
`rounds` out again and compares the bytes with that artifact's.
-/
import Adder.Proof.Build

open Adder

namespace Control

/-- Sixteen constants: the byte `i + 1`, thirty-two times. -/
def roundConstants : List Nat :=
  (List.range 16).map fun i => (i + 1) * 0x0101010101010101010101010101010101010101010101010101010101010101

def rounds : K (List V) := do
  let x ← arg 0
  let n ← argWord 1
  require (← below n (← num 17))
  loopWith n [x] fun turn s =>
    match s with
    | [x] => do
      let y ← x + (← turn.entry roundConstants)
      let y2 ← y * y
      let y4 ← y2 * y2
      return [← y4 * y]
    | _ => pure s

end Control
