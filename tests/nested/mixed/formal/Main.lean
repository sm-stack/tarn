/- Loops in the turns of loops beside what else a turn may have: an `if` whose
   sides meet, another loop, a call and words of other types. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Mixed { written : U256, step : U256, next : Mapping U256 U256, owner : Mapping U256 Address }

namespace Mixed

/-- The inner loop is in one side of an `if`, whose sides meet in the turn. -/
@[external "armed(uint256,uint256,uint256)(uint256)"]
def armed (from_ n x : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := x
  for i in [0:n.val] do
    if from_ < (Word256.ofNat i : U256) then
      for j in [0:n.val] do
        let v ← Mixed.next.get (Word256.ofNat j : U256)
        if v = x then break
        sum ← sum + v
    else
      sum ← sum + (3 : U256)
    Mixed.written.set sum
    sum ← sum + (← Mixed.step.get)
  return [sum.val]

/-- Two loops in a turn, and one after them all. -/
@[external "twice(uint256,uint256)(uint256)"]
def twice (n x : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  for i in [0:n.val] do
    for j in [0:n.val] do
      if (Word256.ofNat j : U256) = x then break
      sum ← sum + (Word256.ofNat i : U256)
    for k in [0:5] do
      if sum < (Word256.ofNat k : U256) then break
      sum ← sum + (1 : U256)
  for i in [0:n.val] do
    if (Word256.ofNat i : U256) = x then break
    sum ← sum + (2 : U256)
  return [sum.val]

/-- An address and a flag, which the turn reads after the inner loop. -/
@[external "find(address,uint256)(uint256,address)"]
def find (who : Address) (n : U256) : Tx (List Nat) := tarn_do
  let mut hits : U256 := 0
  let mut last : Address := who
  for i in [0:n.val] do
    let mut seen := false
    for j in [0:n.val] do
      let o ← Mixed.owner.get (← (Word256.ofNat i : U256) + (Word256.ofNat j : U256))
      if o = last then
        seen := true
        break
      last := o
    if seen then
      hits ← hits + (1 : U256)
  return [hits.val, last.val]

/-- Offers more ether until the account takes it, `n` times. -/
@[external "paid(address,uint256)(uint256)"]
def paid (who : Address) (n : U256) : Tx (List Nat) := tarn_do
  let mut refused : U256 := 0
  for _ in [0:n.val] do
    for j in [0:n.val] do
      let r ← Tx.call who.val j (← gas) []
      if r.1 then break
      refused ← refused + (1 : U256)
  return [refused.val]

/-- Four loops, of which the two inner ones have a way out. -/
@[external "four(uint256,uint256)(uint256)"]
def four (n most : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  for _ in [0:n.val] do
    for _ in [0:n.val] do
      for _ in [0:n.val] do
        for l in [0:n.val] do
          if (Word256.ofNat l : U256) = (2 : U256) then break
          sum ← sum + (1 : U256)
        if most < sum then break
  return [sum.val]

tx_dispatch dispatch [armed, twice, find, paid, four]
end Mixed
