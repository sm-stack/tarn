/- Loops in the turns of loops. A `break` leaves the loop it is written in and
   the turn around it goes on with what follows that loop. `at_` has the shape
   of a price oracle: for each age asked for, a binary search over checkpoints
   in storage. Nothing here is what a contract would be for.

   Not here: a loop inside one that writes a list, which tests/lists has, and a
   `return` from a loop, which the reader refuses. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

error! NoCheckpoint (time : U256)
event! Found (indexed target : U256) (place : U256) (value : U256)

storage! Book { count : U256, times : Mapping U256 U256, values : Mapping U256 U256, total : U256 }

namespace Nested

/-- Two loops with no `break`: the inner one carries two words of the outer. -/
@[external "pairs(uint256,uint256)(uint256,uint256)"]
def pairs (n m : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  let mut runs : U256 := 0
  for i in [0:n.val] do
    for j in [0:m.val] do
      let part ← (Word256.ofNat i : U256) * (Word256.ofNat j : U256)
      sum ← sum + part
      runs ← runs + (1 : U256)
    sum ← sum + (Word256.ofNat i : U256)
  return [sum.val,runs.val]

/-- The inner loop is left at `x`, and the turn around it goes on. -/
@[external "upTo(uint256,uint256,uint256)(uint256,uint256)"]
def upTo (n m x : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  let mut hits : U256 := 0
  for i in [0:n.val] do
    for j in [0:m.val] do
      if (Word256.ofNat j : U256) = x then break
      sum ← sum + (Word256.ofNat j : U256)
    hits ← hits + (1 : U256)
    sum ← sum + (Word256.ofNat i : U256)
  return [sum.val,hits.val]

/-- Add a checkpoint. Times go up. -/
@[external "push(uint256,uint256)"]
def push (time value : U256) : Tx Unit := tarn_do
  let k ← Book.count.get
  if k ≠ 0 then
    let last ← Book.times.get (← k - (1 : U256))
    Core.req (last < time) (NoCheckpoint time)
  Book.times.set k time
  Book.values.set k value
  Book.count.set (← k + (1 : U256))

/-- For each `i < n` the last checkpoint not after `now - i * step`, by a
    binary search of at most `rounds` turns that ends early on a hit, and the
    sum of their values. A target before the first checkpoint reverts. -/
@[external "at_(uint256,uint256,uint256)(uint256)"]
def at_ (now step n : U256) : Tx (List Nat) := tarn_do
  let count ← Book.count.get
  let mut sum : U256 := 0
  let mut target : U256 := now
  for _ in [0:n.val] do
    let mut lo : U256 := 0
    let mut hi : U256 := count
    for _ in [0:256] do
      if lo ≥ hi then break
      let mid ← (← lo + hi) / (2 : U256)
      let time ← Book.times.get mid
      if time ≤ target then
        lo ← mid + (1 : U256)
      else
        hi := mid
    Core.req (0 < lo) (NoCheckpoint target)
    let k ← lo - (1 : U256)
    let value ← Book.values.get k
    Found.emit target k value
    sum ← sum + value
    target ← target - step
  return [sum.val]

/-- Three loops, one in another. -/
@[external "deep(uint256,uint256,uint256)(uint256)"]
def deep (a b c : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  for i in [0:a.val] do
    for j in [0:b.val] do
      for k in [0:c.val] do
        let part ← (← (Word256.ofNat i : U256) * (Word256.ofNat j : U256)) + (Word256.ofNat k : U256)
        sum ← sum + part
      sum ← sum + (1 : U256)
    sum ← sum + (Word256.ofNat i : U256)
  return [sum.val]

/-- Three loops, each with a way out, and a write in the innermost. -/
@[external "cut(uint256,uint256,uint256,uint256)(uint256,uint256)"]
def cut (n x y z : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  let mut last : U256 := 0
  for i in [0:n.val] do
    if (Word256.ofNat i : U256) = x then break
    for j in [0:n.val] do
      if (Word256.ofNat j : U256) = y then break
      for k in [0:n.val] do
        if (Word256.ofNat k : U256) = z then
          last ← last + (7 : U256)
          break
        sum ← sum + (1 : U256)
        Book.total.set sum
      sum ← sum + (Word256.ofNat j : U256)
    last ← last + (Word256.ofNat i : U256)
  return [sum.val,last.val]

tx_dispatch dispatch [pairs, upTo, push, at_, deep, cut]
end Nested
