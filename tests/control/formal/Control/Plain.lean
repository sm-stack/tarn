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

plain_kernel powPlain unrolled 4 8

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

/-! ### Functions kept as functions

`@[plain_fn]` keeps a function a function of the kernel where another calls
it: its code is laid out once. The two functions below are stated like any
other, by what they are; each also has the kernel where `powerOf` and
`bothOf` are written out where they are called (`twoPowersPlain.placed`),
if that can be read: `towerPlain`'s would hold a loop inside a loop. -/

/-- `x ^ n` in the field. A function that holds a loop. -/
@[plain_fn] def powerOf (x n : Nat) : Nat := iterate n 1 fun _ acc => fmul acc x

/-- `x ^ n + (x + 1) ^ n`: one function, called twice. -/
def twoPowersPlain (x n : Nat) : Nat := fadd (powerOf x n) (powerOf (fadd x 1) n)

plain_kernel twoPowersPlain

/-- `a ^ n + x ^ n`: a function that calls a function. -/
@[plain_fn] def bothOf (a x n : Nat) : Nat := fadd (powerOf a n) (powerOf x n)

/-- From `x`, `m` times `acc := acc ^ n + x ^ n`: a loop whose body calls a
    function, which calls the function that holds a loop. -/
def towerPlain (x n m : Nat) : Nat :=
  (iterate m (felt x, felt x, n) fun _ s => (bothOf s.1 s.2.1 s.2.2, s.2.1, s.2.2)).1

plain_kernel towerPlain

/-- `x * x` where `c` is not zero mod p and `x + x` where it is: a function
    that branches. -/
@[plain_fn] def pickedOf (c x : Nat) : Nat := choose (felt c) (fmul x x) (fadd x x)

/-- The function that branches, called twice. -/
def twoPicksPlain (c d x : Nat) : Nat := fadd (pickedOf c x) (pickedOf d x)

plain_kernel twoPicksPlain

/-- One of four words by `n`: `x + 1` at 0, `3 * x` at 1, `x xor 5` at 2 and
    `not x` at any other word. A function with a chain of tests of one
    word, which the code takes as one jump by a table. -/
@[plain_fn] def wayOf (n x : Nat) : Nat :=
  choose (weq n 0) (wadd x 1) <| choose (weq n 1) (wmul x 3) <| choose (weq n 2) (wxor x 5) (wnot x)

/-- That function, called twice. -/
def twoWaysPlain (n k x : Nat) : Nat := wadd (wayOf n x) (wayOf k x)

plain_kernel twoWaysPlain

/-- Seven more than one of four words by `n`: `x` itself at 0, `3 * x` at 1,
    `x xor 5` at 2 and `not x` at any other word. The chain of tests is in
    the kernel's own code, `n` may be any word, and the side for 0 computes
    nothing: the table's byte for 0 leads to where the sides meet. -/
def skipWayPlain (n x : Nat) : Nat :=
  wadd 7 <| choose (weq n 0) x <| choose (weq n 1) (wmul x 3) <| choose (weq n 2) (wxor x 5) (wnot x)

plain_kernel skipWayPlain

end Control
