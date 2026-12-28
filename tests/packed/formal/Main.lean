/- Two neighbors in one slot that change together. The second is read from the
   word that has the first in it. A shift takes it down, and what is above it
   needs a mask. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

-- What a tick of Uniswap V3 has in its last slot.
struct! Info {
  sum : I56,
  each : U160,
  time : U32,
  on : Bool
}

storage! Pool { infos : Mapping U256 Info }

/-- `x - y` modulo 2^256. -/
def less (x y : U256) : U256 := ⟨wsub x.val y.val,by unfold wsub; exact Nat.mod_lt _ (by decide)⟩

def low (bits : Nat) (x : U256) : U256 := ⟨wand x.val (2^bits-1),Nat.lt_of_le_of_lt Nat.and_le_left x.bound⟩

/-- `Tick.cross`: two neighbors, each less what it was. The second is read
    from the word that has the first in it. -/
@[external "cross(uint256,uint256,uint256)"]
def cross (i each time : U256) : Tx Unit := do
  let t ← Pool.infos.at i
  Info.each.setAt t (low 160 (less each (← Info.each.getAt t)))
  Info.time.setAt t (low 32 (less time (← Info.time.getAt t)))

tx_dispatch dispatch [cross]
