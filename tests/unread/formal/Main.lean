/- A step with three results whose caller takes two. With `join_after = 0` in
   Tarn.toml each `if` that is not the end of its method becomes one join, and
   nothing reads the word that one of them has for the third. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

/-- `x - y` modulo 2^256. -/
def less (x y : U256) : U256 := ⟨wsub x.val y.val,by unfold wsub; exact Nat.mod_lt _ (by decide)⟩

structure Moved where
  moved : U256
  paid : U256
  fee : U256

/-- The end of a step of a swap: the lesser of two amounts, what was asked
    for where that is less, and a fee. -/
def moveOf (x y : U256) : Tx Moved := do
  let moved ← if x < y then pure y else x + y
  let asked := less 0 x
  let paid ← if asked < moved then pure asked else pure moved
  if y < x then return ⟨moved,paid,less x y⟩
  else return ⟨moved,paid,← moved * (3 : U256)⟩

tx_inline moveOf

/-- Leaves out what was paid, which both ways of the last `if` hand on. -/
@[external "move(uint256,uint256)(uint256,uint256)"]
def move (x y : U256) : Tx (List Nat) := do
  let s ← moveOf x y
  sstore 9 s.moved.val
  return [s.moved.val,s.fee.val]

tx_dispatch dispatch [move]
