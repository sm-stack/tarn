import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

@[external "left(uint256[],uint256)(uint256[])"]
def left (xs : CallArray U256) (k : U256) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:xs.len] do out := out ++ [(← xs.item i).val]
  if k.val < 8 then
    sstore 0 k.val
    returnBytes (encoded [.ofWords out])
  else
    Core.req (decide (wmod k.val 10 < 10)) []
    returnBytes (wordsBytes [32,0])

@[external "right(uint256[],uint256)(uint256[])"]
def right (xs : CallArray U256) (k : U256) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:xs.len] do out := out ++ [(← xs.item i).val]
  if k.val < 8 then
    Core.req (decide (wmod k.val 10 < 10)) []
    returnBytes (wordsBytes [32,0])
  else
    sstore 0 k.val
    returnBytes (encoded [.ofWords out])

@[external "replace(uint256[],uint256,uint256)(uint256[])"]
def replace (xs : CallArray U256) (x y : U256) : Tx (List Nat) := tarn_do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do t := t.push (← xs.item i)
  Core.req (decide (x.val = y.val)) []
  let old ← Checked.get t y.val
  t ← Checked.set t y.val (Word256.ofNat (wadd old.val 1))
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

tx_dispatch dispatch [left, right, replace]
