/- A counter that starts at the number its constructor is given. `dispatch`
   is the entry and `create` the constructor that Tarn.toml names. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

-- The library has a `dispatch` of its own, and here the name is the entry's.
open Tarn hiding dispatch
open Tarn.Tx

storage! Counter { value : U256 }

event! Incremented (indexed who : Address) (value : U256)

@[external "count()(uint256)"]
def count : View U256 := Counter.value.get

/-- Adds one and returns the new count. An overflow reverts. -/
@[external "increment()(uint256)"]
def increment : Tx U256 := tarn_do
  let sender ← caller
  let old ← Counter.value.get
  -- `←`, not `:=`: a checked `+` can revert, so it is a step like a read.
  let new ← old + (1 : U256)
  Counter.value.set new
  -- `caller` is a word. `Address.ofWord` takes its low 160 bits.
  Incremented.emit (Address.ofWord sender) new
  return new

-- Room for Lean to read the entry. Raise them if it reports either limit.
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [count, increment]

def construct (start : U256) : Tx Unit := Counter.value.set start

tx_constructor create := construct
