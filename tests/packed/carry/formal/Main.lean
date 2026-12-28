/- The upper field of one word at the bottom of another. No mask cuts it there:
   the shift that reads it leaves nothing above. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

-- `last` fills its slot to the top, and `first` starts at its bottom.
struct! Ends {
  first : U56,
  rest : U144,
  last : U56
}

storage! Pool { ends : Mapping U256 Ends }

/-- The upper field of one word goes to the bottom of another, whose next
    field is read before and after. -/
@[external "carry(uint256,uint256)(uint144,uint144)"]
def carry (i j : U256) : Tx (List Nat) := do
  let s ← Pool.ends.at i
  let t ← Pool.ends.at j
  let was ← Ends.rest.getAt t
  Ends.first.setAt t (← Ends.last.getAt s)
  let x ← Ends.rest.getAt t
  return [was.val,x.val]

tx_dispatch dispatch [carry]
