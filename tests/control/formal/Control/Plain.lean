/-
Kernels read from ordinary Lean functions, written with the arithmetic of
`Plain.lean` and read by `plain_kernel`.

`roundsPlain` is the loop of `Rounds.lean` as a function: it compiles to
the bytes of the kernel written with `Build`, which each check compares.
The turn's constant is `entryAt` of the turns left, so the last turn reads
the first entry.

The others are functions that call functions (`@[plain_fn]`), chains of
tests of one word, and functions that write their results where a hash
takes them.
-/
import Adder.Read
import Control.Rounds

open Adder

namespace Control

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
it: its code is laid out once. The function below is stated like any other,
by what it is; it also has the kernel where `powerOf` is written out where
it is called (`twoPowersPlain.placed`); the optimizer keeps the cheaper
of the two, and `artifacts/two-powers-plain.form` says which. -/

/-- `x ^ n` in the field. A function that holds a loop. -/
@[plain_fn] def powerOf (x n : Nat) : Nat := iterate n 1 fun _ acc => fmul acc x

/-- `x ^ n + (x + 1) ^ n`: one function, called twice. -/
def twoPowersPlain (x n : Nat) : Nat := fadd (powerOf x n) (powerOf (fadd x 1) n)

plain_kernel twoPowersPlain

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

/-! ### Results written where a hash takes them

The results of `bothOf` are each read once, as parts of one hash: the
optimizer has the function write them where the hash reads them, at an
address each call gives it, and leave nothing on the stack. -/

/-- The sum and the difference of two words. -/
@[plain_fn] def bothOf (a b : Nat) : Nat × Nat := (wadd a b, wsub a b)

/-- A hash of 92 bytes: 24 of `a`, the first 16 of each result of two
    calls, and the first 4 of `c`. A result is stored as a whole word, so
    the last one's store runs over those 4 bytes: they are stored after
    the last call, where every other part is stored before the first. -/
def landThen (cd : Call) (a b c : Nat) : Nat :=
  let (s0, d0) := bothOf a b
  let (s1, d1) := bothOf b c
  keccakOf cd [(a, 8, 24), (s0, 0, 16), (d0, 0, 16), (s1, 0, 16), (d1, 0, 16), (c, 0, 4)]

plain_kernel landThen

/-- The same hash in a function: the calls that write into it are made by
    a function's code, and the hash's memory is that function's own. -/
@[plain_fn] def landed (cd : Call) (a b c : Nat) : Nat :=
  let (s0, d0) := bothOf a b
  let (s1, d1) := bothOf b c
  keccakOf cd [(a, 8, 24), (s0, 0, 16), (d0, 0, 16), (s1, 0, 16), (d1, 0, 16), (c, 0, 4)]

/-- That function, called twice. -/
def landIn (cd : Call) (a b c : Nat) : Nat := wxor (landed cd a b c) (landed cd c b a)

plain_kernel landIn

end Control
