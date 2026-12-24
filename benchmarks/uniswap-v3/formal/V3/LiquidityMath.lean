-- SPDX-License-Identifier: GPL-2.0-or-later
/- Liquidity and a change of it. LiquidityMath.sol of v3-core 1.0.1 has this
   function and reverts with a string. The `0.8` branch has the sum in place,
   and it panics. So does this. -/
import Tarn.Tx.Signed
import Tarn.Tx.Schema

namespace V3
open Tarn Tarn.Tx

/-- The sum of a `uint128` and an `int128`, as a `uint128`. -/
def addDelta (x : U256) (y : I128) : Tx U256 := do
  if y < 0 then
    x - (← (← y.neg).toU128)
  else
    let z ← x + (← y.toU128)
    -- Panic(0x11), as for the sums above.
    Core.req (z.val ≤ 2^128 - 1) (callData 0x4e487b71 [0x11])
    return z

-- The reader opens these where they are called.
tx_inline addDelta

end V3
