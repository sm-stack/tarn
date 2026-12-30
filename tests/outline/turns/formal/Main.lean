/- Three methods with one loop, where only two numbers in the turn differ. What
   comes before them, the test of the loop included, is one body when the code
   has to fit a limit. So the head of a loop is a JUMPDEST right before a JUMP
   into shared code, and the turn ends at that JUMPDEST and not in the body. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Turns

def LOCK : Nat := 0x929eee14

/-- Reads the words of an array by hand, and marks and logs each. Every word is
    below 100 and their marks have no bit, so all of them are zero. -/
def scan (step rate : Nat) : Tx (List Nat) := tarn_do
  let offset := (← View.argument 4).val
  let size ← Core.callSize
  Core.req (decide (offset < 2^64) && decide (wadd offset 0x23 < size)) []
  let count := (← View.argument (wadd 4 offset)).val
  Core.req (decide (count < 2^64)) []
  let first := wadd offset 36
  Core.req (decide (wadd first (wmul 32 count) ≤ size)) []
  Core.req (decide ((← tload LOCK) = 0)) (panicPayload 0x11)
  let mut marks : U256 := 0
  for i in [0:count] do
    let x := (← View.argument (wadd first (wmul 32 i))).val
    Core.req (decide (x < 100)) (panicPayload 0x12)
    marks := Word256.ofNat (wor marks.val (wmul x rate))
    tstore (wadd x step) (wadd (wmul x x) 7)
    logWords [7 * step, x] [marks.val, i]
  Core.req (decide (marks = 0)) (panicPayload 0x13)
  return [1]

@[external "one(uint256[])(uint256)"]
def one : Tx (List Nat) := scan 1 1000003

@[external "two(uint256[])(uint256)"]
def two : Tx (List Nat) := scan 2 2000006

@[external "three(uint256[])(uint256)"]
def three : Tx (List Nat) := scan 3 3000009

tx_dispatch dispatch [raw one, raw two, raw three]

end Turns
