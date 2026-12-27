/- A method with many arguments and a long body. The rules of the table take
   one argument of a method after another, and simp goes through all below it
   each time. When that was the opened body, this table was past the steps
   that one run of simp has (`maxSteps`), though each method alone is far
   below. The limit is as it was: only what is counted against it changed. -/
import Tarn.Tx.Dispatch

namespace Arms
open Tarn hiding dispatch
open Tarn.Tx

storage! Store { last : U256, other : U256 }

def step (x : U256) : Tx U256 := tarn_do
  let y ← x + (3 : U256)
  Store.last.set x
  return y

def four (x : U256) : Tx U256 := tarn_do
  let a ← step x
  let b ← step a
  let c ← step b
  let d ← step c
  return d

def sixteen (x : U256) : Tx U256 := tarn_do
  let a ← four x
  let b ← four a
  let c ← four b
  let d ← four c
  return d

@[external "long(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)(uint256)"]
def long (a b c d e f g h i j k l : U256) : Tx U256 := tarn_do
  let u ← sixteen a
  let v ← sixteen b
  let w ← sixteen c
  let x ← sixteen d
  let s ← u + v
  let t ← w + x
  let y ← sixteen s
  let z ← sixteen t
  let m ← e + f
  let n ← g + h
  let o ← i + j
  let p ← k + l
  let q ← m + n
  let r ← o + p
  Store.other.set q
  Store.last.set r
  let r ← y + z
  return r

@[external "short(uint256)(uint256)"]
def short (a : U256) : Tx U256 := step a

tx_dispatch entry [long, short]

/-- info: 'Arms.entry.specialized.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms entry.specialized.same

end Arms
