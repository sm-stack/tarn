/-
Kernels read from ordinary Lean functions, written with the arithmetic of
`Plain.lean` and read by `plain_kernel`.

`roundsPlain` is the loop of `Rounds.lean` as a function: it compiles to
the bytes of the kernel written with `Build`, which each check compares.
The turn's constant is `entryAt` of the turns left, so the last turn reads
the first entry.

The others are functions that call functions (`@[plain_fn]`), chains of
tests of one word, functions that write their results where a hash
takes them, and a value and a condition chosen by one test.
-/
import Adder.Surface.Read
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

/-! ### A jump by a table in a function that writes its results

The function that writes where a hash takes its results holds a chain of
tests of a count under a mask, which its code takes as one jump by a
table: the count has four values and each has its place. The sides hash
a different number of times, so where they meet, what each wrote of
memory is no longer known. -/

/-- The first 16 bytes of `x` hashed after those of `y`. -/
def mixed (cd : Call) (y x : Nat) : Nat := keccakOf cd [(y, 0, 16), (x, 0, 16)]

/-- `x` hashed so as many times as `n` says, three at most. -/
def mixedBy (cd : Call) (y x n : Nat) : Nat :=
  choose (weq n 0) x <|
    choose (weq n 1) (mixed cd y x) <|
      choose (weq n 2) (mixed cd y (mixed cd y x)) (mixed cd y (mixed cd y (mixed cd y x)))

/-- The complements of two words, each hashed with the other word as
    often as two bits of `n` say: bits 0 and 1 for the first, 2 and 3 for
    the second. A complement is read by its chain alone, so the side that
    hashes nothing has nothing to do. -/
@[plain_fn] def twoMixed (cd : Call) (n a b : Nat) : Nat × Nat :=
  (mixedBy cd b (wnot a) (wand n 3), mixedBy cd a (wnot b) (wand (wshr 2 n) 3))

/-- A hash of 88 bytes: 24 of `a` and the first 16 of each result of two
    calls, the second by the next four bits of `n` with the words
    exchanged. -/
def landWays (cd : Call) (n a b : Nat) : Nat :=
  let (s0, d0) := twoMixed cd n a b
  let (s1, d1) := twoMixed cd (wshr 4 n) b a
  keccakOf cd [(a, 8, 24), (s0, 0, 16), (d0, 0, 16), (s1, 0, 16), (d1, 0, 16)]

plain_kernel landWays

/-! ### A value and a condition one test chooses

A function that requires gives what it requires as a result, and its
caller asks (`calls.md`). So a branch between a call and something else
chooses two results by one test, and they are two branches of the
kernel, each with a side that reads one result of the call. A call
leaves all its results at once: it is made before both, whichever side
is then taken. -/

/-- The quotient of two words, and whether there is one. -/
@[plain_fn] def quotientOf (a b : Nat) : Nat × Nat := (wdiv a b, wlt 0 b)

/-- By `t`, that quotient with its condition, or the sum, which asks
    nothing: the two chosen in a function, a call on one side. -/
@[plain_fn] def eitherOf (t a b : Nat) : Nat × Nat :=
  let (q, ok) := quotientOf a b
  (choose t q (wadd a b), choose t ok 1)

/-- By the low bit of `t`, `eitherOf` of the rest of `t`, or `b / a`, and
    it reverts with no data where the one chosen has no quotient: the two
    chosen in the kernel's own code, a call on each side. -/
def pickPair (t a b : Nat) : Outcome :=
  let (x, okX) := eitherOf (wshr 1 t) a b
  let (y, okY) := quotientOf b a
  let low := wand t 1
  .require (choose low okX okY) [] <|
  .returns [choose low x y]

plain_kernel pickPair

/-! ### A choice whose sides are made outside it

Three choices of one test, the second between the quotients of two calls
whose conditions are read whichever side is taken. Each call is then
made outside the sides, after the first choice, and the second choice
reads there what the first cannot wait for: the first and the third are
one branch and the second is its own. -/

/-- By the low bit of `t`: `a + 1`, `a / b` and `b - 1`, or `3 a`,
    `b / a` and `b xor a`; and whether both quotients have a divisor. -/
def pickApart (t a b : Nat) : List Nat :=
  let low := wand t 1
  let x := choose low (wadd a 1) (wmul a 3)
  let (q, okQ) := quotientOf a b
  let (r, okR) := quotientOf b a
  [x, choose low q r, choose low (wsub b 1) (wxor b a), wand okQ okR]

plain_kernel pickApart

/-! ### A function computed as a second graph says

`adder lean --hint` takes a second graph of a function the kernel calls:
the same function computed another way (`docs/design/layers.md`).
`blend` applies two matrices one after the other; the graph is of
`blendHint`, their product applied once. Nothing is stated of
`blendHint`: the code is proved to compute `blendTwice`, whatever the
graph was. -/

/-- The square of `13 (3 a + 5 b) + 17 (7 a + 11 b)` in the field. -/
@[plain_fn] def blend (a b : Nat) : Nat :=
  let x := fadd (fmul 3 a) (fmul 5 b)
  let y := fadd (fmul 7 a) (fmul 11 b)
  let z := fadd (fmul 13 x) (fmul 17 y)
  fmul z z

/-- That function of its own result and `b`: one function, called twice. -/
def blendTwice (a b : Nat) : Nat := blend (blend a b) b

plain_kernel blendTwice

/-- `blend` with the two matrices multiplied: the square of
    `158 a + 252 b`. The optimizer's hint, read from its graph alone. -/
def blendHint (a b : Nat) : Nat :=
  let z := fadd (fmul 158 a) (fmul 252 b)
  fmul z z

plain_kernel blendHint

/-! ### Values each read once, long after they are made

Nine calls of one function, and then their eighteen results folded from
the first made. In the order as written the eighteen lie on the stack
when the fold begins and the first is eighteen deep, past DUP16: with
the function called or written out where it is called, no copy is laid
out by the search the Makefile asks for (`--swap 6`: the one with swaps
to any depth is not made, `docs/design/layout.md`). The optimizer then
runs each operation where the first that reads it needs it, and a call
is made, or a pair computed, where the fold comes to it. -/

/-- Two words made of `x` and a number. -/
@[plain_fn] def twoOf (x k : Nat) : Nat × Nat :=
  (wxor x k, wadd x k)

/-- The eighteen words of nine calls, as the digits of a number in base 3,
    the first made the highest. -/
def lateSum (x : Nat) : Nat :=
  let (a0, b0) := twoOf x 1
  let (a1, b1) := twoOf x 2
  let (a2, b2) := twoOf x 3
  let (a3, b3) := twoOf x 4
  let (a4, b4) := twoOf x 5
  let (a5, b5) := twoOf x 6
  let (a6, b6) := twoOf x 7
  let (a7, b7) := twoOf x 8
  let (a8, b8) := twoOf x 9
  let s := wadd (wmul a0 3) b0
  let s := wadd (wmul (wadd (wmul s 3) a1) 3) b1
  let s := wadd (wmul (wadd (wmul s 3) a2) 3) b2
  let s := wadd (wmul (wadd (wmul s 3) a3) 3) b3
  let s := wadd (wmul (wadd (wmul s 3) a4) 3) b4
  let s := wadd (wmul (wadd (wmul s 3) a5) 3) b5
  let s := wadd (wmul (wadd (wmul s 3) a6) 3) b6
  let s := wadd (wmul (wadd (wmul s 3) a7) 3) b7
  wadd (wmul (wadd (wmul s 3) a8) 3) b8

plain_kernel lateSum

/-! ### A helper that requires, and one condition required twice

A helper that is not `@[plain_fn]` is given what follows it and asks
before it: the reader writes it out where it is called, and the function
is one with a requirement a call. Called twice with one divisor it
requires one node twice. The code tests it twice, and the second test
cannot fail: the generator proves so from the first, where it used to
look for a second requirement after the first and find none. -/

/-- `a / b`, required not to be by zero: then what follows. -/
def checkedDiv (a b : Nat) (rest : Nat → Outcome) : Outcome :=
  .require (wlt 0 b) [] <| rest (wdiv a b)

/-- `(a / b + 1) / b`, each quotient required to have a divisor. -/
def askTwice (a b : Nat) : Outcome :=
  checkedDiv a b fun q =>
  checkedDiv (wadd q 1) b fun r =>
  .returns [r]

plain_kernel askTwice

/-! ### A choice between outcomes

An `if` between two ways to end, each with a requirement of its own: one
asked by the helper above, one with an error. The kernel language has no
such choice. The reader writes each side's requirement as one asked only
where the test takes that side, and what is returned as a choice of the
two results (`docs/design/reader.md`). -/

/-- Where `a < b` the quotient `b / a`, by the helper that requires its
    divisor; else the difference, required to be below 1000. -/
def sideAsk (a b : Nat) : Outcome :=
  if wlt a b ≠ 0 then
    checkedDiv b a fun q => .returns [q]
  else
    .requireElse (wlt (wsub a b) 1000) 0x8aa0e18c <|
    .returns [wsub a b]

plain_kernel sideAsk

/-! ### A branch on a word of the call as it is

A choice whose test is an argument word that nothing reads before it: the
branch itself loads the word (`docs/design/calls.md`). -/

/-- `x` where `c` is not zero, else `y`. -/
def pickWord (c x y : Nat) : Nat := choose c x y

plain_kernel pickWord

/-! ### Many tests, each choosing two values

Bits of one word, each a test of its own that chooses two values. One
branch for a test is cheaper than two whichever way the test goes, and
there are more ways through the tests than can be walked one by one: the
two layouts are compared a test at a time (`docs/design/layout.md`). -/

/-- For each of the low bits of `x` that is set, `a` grows by the bit's
    place and `b` is tripled. -/
def bitPairs (x : Nat) : List Nat :=
  let (a, b) := (List.range 18).foldl (fun ((a, b) : Nat × Nat) i =>
    let bit := wand x (2 ^ i)
    (choose bit (wadd a (i + 1)) a, choose bit (wmul b 3) b)) (x, 1)
  [a, b]

plain_kernel bitPairs

end Control
