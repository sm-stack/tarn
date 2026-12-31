import Tarn

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Zeros

/-- The first list remains live below the table. -/
def fill (xs : CallArray U256) (n : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (n.val < 2^16)) []
  let mut kept : Array U256 := #[]
  for i in [0:xs.len] do kept := kept.push (← xs.item i)
  let t : Array U256 := Array.replicate n.val 0
  returnBytes (wordsBytes [32,wmul 32 (wadd xs.len n.val)] ++
    wordsBytes (kept.toList.map (·.val)) ++ wordsBytes (t.toList.map (·.val)))

/-- A nonzero word must keep the write loop. -/
def ones (n : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (n.val < 2^16)) []
  let mut t : Array U256 := #[]
  for _ in [0:n.val] do t := t.push 1
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

/-- Both tables stay live until the return reads them in memory order. -/
def pair (n m : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (n.val < 2^16)) []
  Core.req (decide (m.val < 2^16)) []
  let a : Array U256 := Array.replicate n.val 0
  let b : Array U256 := Array.replicate m.val 0
  returnBytes (wordsBytes [32,wmul 32 (wadd n.val m.val)] ++
    wordsBytes (a.toList.map (·.val)) ++ wordsBytes (b.toList.map (·.val)))

contract dispatch [fill "fill(uint256[],uint256)(bytes)", ones "ones(uint256)(uint256[])", pair "pair(uint256,uint256)(bytes)"]

end Zeros
