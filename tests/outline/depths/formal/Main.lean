/- A helper that computes from two words, used where they lie at other depths
   of the stack. Its copies have the same instructions but for the DUPs and
   SWAPs, so no stretch of the code repeats. Over the limit of bytes one body
   takes their place all the same. The Makefile makes the limit up. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Depths

storage! Book {
  total : U256,
  held : Mapping U256 U256
}

theorem high_lt {x : Nat} (h : x < 2^256) : wshr 128 x < 2^256 := by
  unfold wshr
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
  · decide

/-- `x * c / 2^128` if `bits` has the bit. -/
def factor (bits x : U256) (bit c : Nat) : Tx U256 :=
  if wand bits.val bit = 0 then pure x else pure ⟨wshr 128 (wmul x.val c),high_lt (Nat.mod_lt _ (by decide))⟩

def scaled (bits x : U256) : Tx U256 := do
  let r ← factor bits x 0x1 0xfffcb933bd6fad37aa2d162d1a594001
  let r ← factor bits r 0x2 0xfff97272373d413259a46990580e213a
  let r ← factor bits r 0x4 0xfff2e50f5f656932ef12357cf3c7fdcc
  let r ← factor bits r 0x8 0xffe5caca7e10e4e61c3624eaa0941cd0
  let r ← factor bits r 0x10 0xffcb9843d60f6159c9db58835c926644
  let r ← factor bits r 0x20 0xff973b41fa98c081472e6896dfb254c0
  let r ← factor bits r 0x40 0xff2ea16466c96a3843ec78b326b52861
  let r ← factor bits r 0x80 0xfe5dee046a99a2a811c461f1969c3053
  let r ← factor bits r 0x100 0xfcbe86c7900a88aedcffc83b479aa3a4
  let r ← factor bits r 0x200 0xf987a7253ac413176f2b074cf7815e54
  let r ← factor bits r 0x400 0xf3392b0822b70005940c7a398e4b70f3
  let r ← factor bits r 0x800 0xe7159475a2c29b7443b29c7fa6e889d9
  let r ← factor bits r 0x1000 0xd097f3bdfd2022b8845ad8f792aa5825
  let r ← factor bits r 0x2000 0xa9f746462d870fdf8a65dc1f90e061e5
  let r ← factor bits r 0x4000 0x70d869a156d2a1b890bb3df62baf32f7
  factor bits r 0x8000 0x31be135f97d08fd981231505542fcfa6

@[external "one(uint256,uint256)(uint256)"]
def one (bits x : U256) : Tx U256 := scaled bits x

/-- `bits` is read again after the helper, below what was read before it. -/
@[external "keep(uint256,uint256,uint256)"]
def keep (id bits x : U256) : Tx Unit := do
  let old ← Book.held.get id
  let total ← Book.total.get
  let y ← scaled bits x
  Book.held.set id (← old + y)
  Book.total.set (← (← total + y) + bits)

/-- Two words are read before the helper and used after it with `bits`. -/
@[external "move(uint256,uint256,uint256)(uint256)"]
def move (from_ to bits : U256) : Tx U256 := do
  let a ← Book.held.get from_
  let b ← Book.held.get to
  let total ← Book.total.get
  let y ← scaled bits a
  let left ← a - y
  Book.held.set from_ left
  Book.held.set to (← b + y)
  Book.total.set (← total - bits)
  return (← left * b)

end Depths

open Depths

tx_dispatch dispatch [Depths.one, Depths.keep, Depths.move]
