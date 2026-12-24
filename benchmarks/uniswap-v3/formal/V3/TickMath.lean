-- SPDX-License-Identifier: GPL-2.0-or-later
/- TickMath.sol of Uniswap v3-core: the price `1.0001^tick` as the root of it,
   a Q64.96, and back. The constants, the order of the products and what each
   rounds are those of the original, so the results are the same to the bit. -/
import FullMath
import Tarn.Tx.Schema

namespace V3
open Tarn Tarn.Tx FullMath

error! T
error! R

/-- The least and the greatest tick are `-MAX_TICK` and `MAX_TICK`. -/
abbrev MAX_TICK : Nat := 887272

/-- The price at the least tick. -/
abbrev MIN_SQRT_RATIO : Nat := 4295128739

/-- The price at the greatest tick. A price is below it. -/
abbrev MAX_SQRT_RATIO : Nat := 1461446703485210103287273052203988822378723970342

/-- `ratio * c / 2^128` if the tick has the bit. -/
def factor (tick ratio : U256) (bit c : Nat) : Tx U256 :=
  if wand tick.val bit = 0 then pure ratio else once (wshr 128 (wmul ratio.val c)) (wshr_lt _ (Nat.mod_lt _ (by decide)))

/-- `1.0001^(-tick/2)` as a Q128.128, for a tick up to MAX_TICK. -/
def ratioAt (tick : U256) : Tx U256 := do
  let r := if wand tick.val 0x1 = 0 then word (2^128) (by decide) else word 0xfffcb933bd6fad37aa2d162d1a594001 (by decide)
  let r ← factor tick r 0x2 0xfff97272373d413259a46990580e213a
  let r ← factor tick r 0x4 0xfff2e50f5f656932ef12357cf3c7fdcc
  let r ← factor tick r 0x8 0xffe5caca7e10e4e61c3624eaa0941cd0
  let r ← factor tick r 0x10 0xffcb9843d60f6159c9db58835c926644
  let r ← factor tick r 0x20 0xff973b41fa98c081472e6896dfb254c0
  let r ← factor tick r 0x40 0xff2ea16466c96a3843ec78b326b52861
  let r ← factor tick r 0x80 0xfe5dee046a99a2a811c461f1969c3053
  let r ← factor tick r 0x100 0xfcbe86c7900a88aedcffc83b479aa3a4
  let r ← factor tick r 0x200 0xf987a7253ac413176f2b074cf7815e54
  let r ← factor tick r 0x400 0xf3392b0822b70005940c7a398e4b70f3
  let r ← factor tick r 0x800 0xe7159475a2c29b7443b29c7fa6e889d9
  let r ← factor tick r 0x1000 0xd097f3bdfd2022b8845ad8f792aa5825
  let r ← factor tick r 0x2000 0xa9f746462d870fdf8a65dc1f90e061e5
  let r ← factor tick r 0x4000 0x70d869a156d2a1b890bb3df62baf32f7
  let r ← factor tick r 0x8000 0x31be135f97d08fd981231505542fcfa6
  let r ← factor tick r 0x10000 0x9aa508b5b7a84e1c677de54f3e99bc9
  let r ← factor tick r 0x20000 0x5d6af8dedb81196699c329225ee604
  let r ← factor tick r 0x40000 0x2216e584f5fa1ea926041bedfe98
  let r ← factor tick r 0x80000 0x48a170391f7dc42444e8fa2
  return r

/-- The root of the price at a tick, rounded up. -/
def getSqrtRatioAtTick (tick : I24) : Tx U256 := do
  let size : U256 := if tick < 0 then word (wsub 0 tick.val) else ⟨tick.val,tick.bound⟩
  let size ← once size.val size.bound
  if MAX_TICK < size.val then throw T
  let r ← ratioAt size
  let r := if 0 < tick then word (wdiv (2^256-1) r.val) (wdiv_lt (by decide) _) else r
  let r ← once r.val r.bound
  -- Below 2^192, so the sum does not wrap, and the result has 160 bits.
  once (wshr 32 (wadd r.val (2^32-1))) (wshr_lt _ (Nat.mod_lt _ (by decide)))

/-- One more bit of the logarithm: `r` squared, a Q1.127, and halved if that
    is 2 or more. The bit is `r / 2^128` before it is halved. -/
def square (r : Nat) : Nat := wshr 127 (wmul r r)

def halved (r : Nat) : Nat := wshr (wshr 128 (square r)) (square r)

theorem halved_lt (r : Nat) : halved r < 2^256 := wshr_lt _ (wshr_lt _ (Nat.mod_lt _ (by decide)))

/-- The greatest tick whose price is at most this one. -/
def getTickAtSqrtRatio (sqrtPriceX96 : U256) : Tx I24 := do
  if sqrtPriceX96.val < MIN_SQRT_RATIO ∨ MAX_SQRT_RATIO ≤ sqrtPriceX96.val then throw R
  let ratio := wshl 32 sqrtPriceX96.val
  let zeros := wclz ratio
  -- The highest bit goes to bit 127.
  let r0 ← once (wshr 128 (wshl zeros ratio)) (wshr_lt _ (wshl_lt ..))
  -- `log2(ratio) - 128`, with 64 bits after the point of which 14 are made.
  let log := wshl 64 (wsub 127 zeros)
  let log := wor log (wshl 63 (wshr 128 (square r0.val)))
  let r1 ← once (halved r0.val) (halved_lt _)
  let log := wor log (wshl 62 (wshr 128 (square r1.val)))
  let r2 ← once (halved r1.val) (halved_lt _)
  let log := wor log (wshl 61 (wshr 128 (square r2.val)))
  let r3 ← once (halved r2.val) (halved_lt _)
  let log := wor log (wshl 60 (wshr 128 (square r3.val)))
  let r4 ← once (halved r3.val) (halved_lt _)
  let log := wor log (wshl 59 (wshr 128 (square r4.val)))
  let r5 ← once (halved r4.val) (halved_lt _)
  let log := wor log (wshl 58 (wshr 128 (square r5.val)))
  let r6 ← once (halved r5.val) (halved_lt _)
  let log := wor log (wshl 57 (wshr 128 (square r6.val)))
  let r7 ← once (halved r6.val) (halved_lt _)
  let log := wor log (wshl 56 (wshr 128 (square r7.val)))
  let r8 ← once (halved r7.val) (halved_lt _)
  let log := wor log (wshl 55 (wshr 128 (square r8.val)))
  let r9 ← once (halved r8.val) (halved_lt _)
  let log := wor log (wshl 54 (wshr 128 (square r9.val)))
  let r10 ← once (halved r9.val) (halved_lt _)
  let log := wor log (wshl 53 (wshr 128 (square r10.val)))
  let r11 ← once (halved r10.val) (halved_lt _)
  let log := wor log (wshl 52 (wshr 128 (square r11.val)))
  let r12 ← once (halved r11.val) (halved_lt _)
  let log := wor log (wshl 51 (wshr 128 (square r12.val)))
  let r13 ← once (halved r12.val) (halved_lt _)
  let log := wor log (wshl 50 (wshr 128 (square r13.val)))
  let root ← once (wmul log 255738958999603826347141)
  let low : I24 := ⟨sarW 128 (wsub root.val 3402992956809132418596140100660247210),Kernel.sarW_lt _ (Nat.mod_lt _ (by decide))⟩
  let high : I24 := ⟨sarW 128 (wadd root.val 291339464771989622907027621153398088495),Kernel.sarW_lt _ (Nat.mod_lt _ (by decide))⟩
  if low = high then return low
  if (← getSqrtRatioAtTick high) ≤ sqrtPriceX96 then return high else return low

-- The reader opens these where they are called.
tx_inline T
tx_inline R
tx_inline MAX_TICK
tx_inline MIN_SQRT_RATIO
tx_inline MAX_SQRT_RATIO
tx_inline factor
tx_inline ratioAt
tx_inline getSqrtRatioAtTick
tx_inline square
tx_inline halved
tx_inline getTickAtSqrtRatio

end V3
