-- SPDX-License-Identifier: GPL-2.0-or-later
/- UnsafeMath.sol of Uniswap v3-core. -/
import FullMath

namespace V3
open Tarn Tarn.Tx FullMath

/-- `x / y`, rounded up. It is 0 where `y` is. -/
def divRoundingUp (x y : U256) : U256 := word (wadd (wdiv x.val y.val) (wlt 0 (wmod x.val y.val)))

-- The reader opens these where they are called.
tx_inline divRoundingUp

end V3
