-- SPDX-License-Identifier: GPL-2.0-or-later
/- BitMath.sol of Uniswap v3-core. The original halves the word eight times,
   and here CLZ (EIP-7939, Osaka) counts the zeros above the highest bit. -/
import FullMath

namespace V3
open Tarn Tarn.Tx FullMath

/-- The index of the highest bit that is set. -/
def mostSignificantBit (x : U256) : Tx U256 := do
  Core.req (x.val ≠ 0) []
  return word (wsub 255 (wclz x.val))

/-- The index of the lowest bit that is set: `x & -x` has no other. -/
def leastSignificantBit (x : U256) : Tx U256 := do
  Core.req (x.val ≠ 0) []
  return word (wsub 255 (wclz (wand x.val (wsub 0 x.val))))

-- The reader opens these where they are called.
tx_inline mostSignificantBit
tx_inline leastSignificantBit

end V3
