/- Two helpers whose ways part and meet again, each used by several methods.
   With `opt = "size"` a helper is one body with the join in it, and one way
   there ends in a JUMP that does not leave the body. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Shared

storage! Book {
  total : U256,
  allowed : Mapping Address (Mapping Address Bool),
  held : Mapping Address U256
}

/-- One side makes a test and leaves no word. -/
def authorized (owner : Address) : Tx Unit := do
  let sender := Address.ofWord (← caller)
  if sender ≠ owner then
    Core.req (← Book.allowed.get owner sender) (stringPayload "unauthorized")

/-- Both sides leave a word, which is tested where they meet. -/
def trusted (owner : Address) : Tx Unit := do
  let sender := Address.ofWord (← caller)
  let allowed ← if sender = owner then pure true else Book.allowed.get owner sender
  Core.req allowed (stringPayload "not trusted")

@[external "keep(address,uint256)"]
def keep (owner : Address) (x : U256) : Tx Unit := do
  authorized owner
  Book.held.set owner x

@[external "more(address,uint256)"]
def more (owner : Address) (x : U256) : Tx Unit := do
  authorized owner
  Book.held.set owner (← (← Book.held.get owner) + x)

@[external "less(address,uint256)"]
def less (owner : Address) (x : U256) : Tx Unit := do
  authorized owner
  Book.held.set owner (← (← Book.held.get owner) - x)

@[external "move(address,uint256)"]
def move (owner : Address) (x : U256) : Tx Unit := do
  authorized owner
  let old ← Book.held.get owner
  Book.held.set owner (← old - x)
  Book.total.set (← old + x)

@[external "times(address,uint256)"]
def times (owner : Address) (x : U256) : Tx Unit := do
  authorized owner
  Book.held.set owner (← (← Book.held.get owner) * x)

@[external "parts(address,uint256)"]
def parts (owner : Address) (x : U256) : Tx Unit := do
  authorized owner
  Book.held.set owner (← x / (← Book.held.get owner))

@[external "scale(uint256,address)"]
def scale (x : U256) (owner : Address) : Tx Unit := do
  trusted owner
  Book.held.set owner (← (← Book.held.get owner) * x)

@[external "split(uint256,address)"]
def split (x : U256) (owner : Address) : Tx Unit := do
  trusted owner
  Book.held.set owner (← (← Book.held.get owner) / x)

@[external "rest(uint256,address)"]
def rest (x : U256) (owner : Address) : Tx Unit := do
  trusted owner
  Book.held.set owner (← (← Book.held.get owner) % x)

@[external "gain(uint256,address)"]
def gain (x : U256) (owner : Address) : Tx Unit := do
  trusted owner
  Book.held.set owner (← (← Book.held.get owner) + x)

end Shared

open Shared

tx_dispatch dispatch [Shared.keep, Shared.more, Shared.less, Shared.move, Shared.times, Shared.parts, Shared.scale, Shared.split, Shared.rest, Shared.gain]
