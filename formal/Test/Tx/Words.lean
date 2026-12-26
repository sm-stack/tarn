/- What the reader takes of the words that pure arithmetic makes, and of a
   packed field that is set to zero. A long method and calls in a row
   go through the links that are theorems of their own. Words of the machine
   are cut to 256 bits, and an `if` may pick one of two numbers. -/
import Tarn.Tx.Dispatch

namespace Test.Tx.Words
open Tarn hiding dispatch
open Tarn.Tx

storage! Pair { low : U112, high : U112, fee : U16, sum : U256 }

/-- A sixth, as a word with its bound. -/
def sixth (x : U256) : U256 := ⟨wdiv x.val 6,by
  unfold wdiv
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.bound⟩

tx_inline sixth

/-- Such a word is an operand of checked sums and differences. -/
@[external "split(uint256)(uint256)"]
def split (x : U256) : Tx U256 := tarn_do
  let kept ← x - sixth x
  let old ← Pair.low.get
  let new ← old + sixth kept
  Pair.low.set new
  return new

/-- Zero always fits. Another constant is not read yet. -/
@[external "reset()()"]
def reset : Tx (List Nat) := tarn_do
  Pair.high.set 0
  Pair.fee.set 0
  return []

def tell (to x : U256) : Tx Unit := tarn_do
  let r ← Tx.call to.val 0 (W - 1) (callData 0x01020304 [x.val])
  succeed r

tx_inline tell

/-- More than sixteen tests before a call, and as many after it. -/
@[external "long(uint256,uint256)(uint256)"]
def long (to x : U256) : Tx U256 := tarn_do
  let a ← x + x
  let b ← a + x
  let c ← b + a
  let d ← c + b
  let e ← d + c
  let f ← e + d
  let g ← f + e
  let h ← g + f
  Pair.low.set h
  let i ← h + g
  let j ← i + h
  let k ← j + i
  let l ← k + j
  let m ← l + k
  let n ← m + l
  Pair.high.set n
  tell to n
  let old ← Pair.sum.get
  let o ← old + n
  let p ← o + n
  Pair.sum.set p
  tell to p
  let q ← p + o
  Pair.sum.set q
  return q

tx_dispatch entry [split, reset, long]

/-- info: 'Test.Tx.Words.entry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms entry.stdCore

/-! ### Words of the machine and an `if` between numbers -/

/-- `ofNat` cuts to 256 bits. What is left is an operand of checked sums. -/
@[external "used(uint256,uint256)(uint256)"]
def used (base most : U256) : Tx U256 := do
  let start ← gas
  sstore 0 base.val
  let price ← Tx.gasprice
  let price : U256 := if most.val < price then most else Word256.ofNat price
  let spent ← (Word256.ofNat start : U256) - (Word256.ofNat (← gas) : U256)
  (← spent + base) * price

/-- An `if` picks a value, a gas limit, a key and the largest word. -/
@[external "stipend(address,uint256)()"]
def stipend (to : Address) (x : U256) : Tx (List Nat) := do
  let r ← Tx.call to.val (if x = 0 then 0 else 7) (if x < 9 then 2300 else x.val) []
  Core.req r.1 []
  sstore (if x = 0 then x.val else 5) (if x < 7 then 2^256-1 else 0)
  return []

tx_dispatch relayed [used, stipend]

/-- info: 'Test.Tx.Words.relayed.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms relayed.stdCore

/-- Nothing says that the sum is below 2^256. -/
@[external "wide(uint256)()"]
def wide (x : U256) : Tx (List Nat) := do
  sstore 0 (if x = 0 then x.val + 5 else 0)
  return []
/-- error: unsupported ordered Ap operation -/
#guard_msgs in tx_dispatch wides [wide]

end Test.Tx.Words
