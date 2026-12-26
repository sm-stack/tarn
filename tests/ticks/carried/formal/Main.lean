/- A loop that carries eight words beside four that it only reads, as many as
   the `swap` of Uniswap V3 does. Two of them start as zero and two as a word
   that the caller keeps, so the stack before the loop has several slots with
   the first value of one word. What the loop computes means nothing. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Carried {
  words : Mapping U256 U256
}

/-- `x` after a turn: `y` is the next word that is carried, `step` what the
    turn read and `p` a word that stays. -/
def mix (x y step p : U256) : U256 :=
  ⟨wadd x.val (wand y.val (wor step.val p.val)),Nat.mod_lt _ (by decide)⟩

@[external "cross(uint256,uint256,uint256,uint256,uint256)(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)"]
def cross (turns amount limit fee key : U256) : Tx (List Nat) := do
  let mut left := amount
  let mut paid : U256 := 0
  let mut price ← Carried.words.get key
  let mut tick ← Carried.words.get fee
  let mut growth ← Carried.words.get price
  let mut taken : U256 := 0
  let mut liquidity ← Carried.words.get tick
  let mut last := limit
  for _ in [0:turns.val] do
    if left = paid then break
    let step ← Carried.words.get left
    left := mix left paid step amount
    paid := mix paid price step limit
    price := mix price tick step fee
    tick := mix tick growth step key
    growth := mix growth taken step amount
    taken := mix taken liquidity step limit
    liquidity := mix liquidity last step fee
    last := mix last left step key
  Carried.words.set key paid
  return [left.val,paid.val,price.val,tick.val,growth.val,taken.val,liquidity.val,last.val]

/-- A hash of packed parts beside the loop. The check of a loop asks that every
    node of the contract is a word, and this one is. -/
@[external "keyed(address,uint256)(uint256)"]
def keyed (owner : Address) (tick : U256) : Tx U256 := do
  let key ← Core.hashPacked [(owner.val,12,20), (tick.val,29,3)]
  Carried.words.get (Word256.ofNat key)

tx_dispatch dispatch [cross, keyed]
