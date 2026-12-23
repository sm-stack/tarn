/- A counter that starts at the number its constructor is given and stops at
   100. `dispatch` is the entry and `create` the constructor that Tarn.toml
   names. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

-- The library has a `dispatch` of its own, and here the name is the entry's.
open Tarn hiding dispatch
open Tarn.Tx

storage! Counter { value : U256 }

event! Incremented (indexed who : Address) (value : U256)

error! LimitReached (value : U256)

@[external "count()(uint256)"]
def count : View U256 := Counter.value.get

/-- Adds one and returns the new count. At 100 it reverts. -/
@[external "increment()(uint256)"]
def increment : Tx U256 := tarn_do
  let sender ← caller
  let old ← Counter.value.get
  -- What has to hold, and the error where it does not. `[]` is no data.
  Core.req (old < 100) (LimitReached old)
  -- `←`, not `:=`: a checked `+`, `-`, `*`, `/` or `%` can revert, so it is
  -- a step like a read.
  let new ← old + (1 : U256)
  Counter.value.set new
  -- `caller` is a word. `Address.ofWord` takes its low 160 bits.
  Incremented.emit (Address.ofWord sender) new
  return new

tx_dispatch dispatch [count, increment]

def construct (start : U256) : Tx Unit := Counter.value.set start

tx_constructor create := construct
