/-
The two loops once more, as ordinary Lean functions: `pow` and `rounds`
written with `iterate` and the arithmetic of `Plain.lean`, and read as
kernels by `plain_kernel`. Each compiles to the bytes of the kernel written
with `Build` (`Pow.lean`, `Rounds.lean`): the nodes it is read as are the
same.

In `powPlain` the step reads `x` from outside the loop; the kernel carries
it in its state, which `Pow.lean` does by hand. In `roundsPlain` the turn's
constant is `entryAt` of the turns left, so the last turn reads the first
entry.
-/
import Adder.Read
import Control.Rounds

open Adder

namespace Control

/-- `x ^ n` in the field: 1, multiplied by `x`, `n` times. -/
def powPlain (x n : Nat) : Nat := iterate n 1 fun _ acc => fmul acc x

plain_kernel powPlain

/-- From `x` as a field element, `n` times: add the turn's constant and
    raise to the fifth power. It reverts with no data where `n` is more
    than the sixteen constants there are. -/
def roundsPlain (x n : Nat) : Outcome :=
  let start := felt x
  .require (wlt n 17) [] <|
  .returns [iterate n start fun r y =>
    let z := fadd y (entryAt roundConstants r)
    let z2 := fmul z z
    let z4 := fmul z2 z2
    fmul z4 z]

plain_kernel roundsPlain

end Control
