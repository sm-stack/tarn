/-
Kernels with functions: a body of the kernel that is laid out once in the
code and called, with a return address, from wherever its results are
wanted.

`power` holds a loop. `twoPowers` calls it twice. `both` is a function that
calls a function, and `tower` calls `both` in every turn of a loop, so that
a loop runs inside a loop, through a function.

`inPlace` of either kernel is the same computation with each function
written out where it is called, as a kernel with no call.
-/
import Adder.Build
import Control.Rounds

open Adder

namespace Control

/-- `x ^ n`: start from 1 and multiply by `x`, `n` times. A function that
    holds a loop. -/
def power : K Fn :=
  fnOf 1 1 fun xs ws =>
    match xs, ws with
    | [x], [n] => do
      let one ← const 1
      let out ← loop n [one, x] fun s =>
        match s with
        | [acc, x] => do return [← acc * x, x]
        | _ => pure s
      return (out.take 1, [])
    | _, _ => pure ([], [])

/-- `x ^ n + (x + 1) ^ n`: one function, called twice. -/
def twoPowers : K (List V) := do
  let pw ← power
  let x ← arg 0
  let n ← argWord 1
  let a ← pw.one [x] [n]
  let b ← pw.one [← x + (← const 1)] [n]
  return [← a + b]

/-- `a ^ n + x ^ n`: a function that calls a function. -/
def both (pw : Fn) : K Fn :=
  fnOf 2 1 fun xs ws =>
    match xs, ws with
    | [a, x], [n] => do
      let p ← pw.one [a] [n]
      let q ← pw.one [x] [n]
      return ([← p + q], [])
    | _, _ => pure ([], [])

/-- From `x`, `m` times `acc := acc ^ n + x ^ n`: a loop that calls a
    function in every turn, which calls the function that holds a loop. -/
def tower : K (List V) := do
  let pw ← power
  let f ← both pw
  let x ← arg 0
  let n ← argWord 1
  let m ← argWord 2
  let out ← loopOf m [x, x] [n] fun _ s w =>
    match s, w with
    | [acc, x], [n] => do return ([← f.one [acc, x] [n], x], [n])
    | _, _ => pure (s, w)
  return out.1.take 1

/-- `x * x` where `c` is not zero mod p and `x + x` where it is: a function
    that branches. Its code computes only the side it needs, and both
    sides come back to the one return. -/
def picked : K Fn :=
  fnOf 2 0 fun xs _ =>
    match xs with
    | [c, x] => do
      let cond ← c + (← const 0)
      let square ← x * x
      let twice ← x + x
      return ([← ite cond.asWord square twice], [])
    | _ => pure ([], [])

/-- `picked c x + picked d x`: the function that branches, called twice. -/
def twoPicks : K (List V) := do
  let pick ← picked
  let c ← arg 0
  let d ← arg 1
  let x ← arg 2
  let a ← pick.one [c, x] []
  let b ← pick.one [d, x] []
  return [← a + b]

/-- The hash of two words: a function that writes memory, where a hash
    takes its words from. -/
def hashed : K Fn :=
  fnOf 0 2 fun _ ws =>
    match ws with
    | [a, b] => do return ([], [← hashWords [a, b]])
    | _ => pure ([], [])

/-- The one word of a call that gives one. -/
def wordOf (f : Fn) (ws : List Word) : K Word := do
  let (_, out) ← f.call [] ws
  match out with
  | [w] => return w
  | _ => num 0

/-- From `x`, `n` times `y := hash(y, c)`, where `c` is the turn's constant
    from a table: a loop that reads a table and calls a function that
    writes memory. The table is copied into memory once, before the loop,
    and is still there after each call: the function writes elsewhere. -/
def hashRounds : K (List V) := do
  let hash ← hashed
  let x ← argWord 0
  let n ← argWord 1
  require (← below n (← num 17))
  let (_, out) ← loopOf n [] [x] fun turn _ ws =>
    match ws with
    | [y] => do
      let c ← turn.entry roundConstants
      return ([], [← wordOf hash [y, c.asWord]])
    | _ => pure ([], ws)
  return out.map Word.asOutput

/-- `hash(hash(a, b), b)`, the inner hash the kernel's own and the outer one
    a call: the kernel wrote its two words where the function then writes
    its own, so what the checker knew of that memory is gone after the
    call. -/
def twoHashes : K (List V) := do
  let hash ← hashed
  let a ← argWord 0
  let b ← argWord 1
  let first ← hashWords [a, b]
  return [(← wordOf hash [first, b]).asOutput]

end Control
