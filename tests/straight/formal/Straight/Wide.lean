/-
Twenty words mixed three times: each round makes every word anew from
three words of the round before, taken from all over the state, so
that up to forty words are alive at once and each is read three times,
where the stack has seventeen slots within reach. The optimizer sends
words to memory as it lays the code out, the one read furthest ahead
first, and takes a place again once its word has been read for the
last time. Keeping the sixteen most read in memory, the other way it
has, does not make a build here.

What it does not do: anything else. Words, not residues, so that the
code is the structured kernel's (the straight-line emitter of field
arithmetic keeps only constants in memory).
-/
import Adder.Surface.Read

open Adder

namespace Straight

/-- `wide(uint256 x, uint256 y)`: twenty words `x * (i + 1) + y`, then
    three rounds in which word `i` becomes itself and the product of
    words `7 i + 3` and `i + 11` (modulo 20) of the round before; the
    sum of the twenty words, all modulo 2^256. -/
def wide (x y : Nat) : List Nat :=
  let a0_0 := wadd (wmul x 1) y
  let a0_1 := wadd (wmul x 2) y
  let a0_2 := wadd (wmul x 3) y
  let a0_3 := wadd (wmul x 4) y
  let a0_4 := wadd (wmul x 5) y
  let a0_5 := wadd (wmul x 6) y
  let a0_6 := wadd (wmul x 7) y
  let a0_7 := wadd (wmul x 8) y
  let a0_8 := wadd (wmul x 9) y
  let a0_9 := wadd (wmul x 10) y
  let a0_10 := wadd (wmul x 11) y
  let a0_11 := wadd (wmul x 12) y
  let a0_12 := wadd (wmul x 13) y
  let a0_13 := wadd (wmul x 14) y
  let a0_14 := wadd (wmul x 15) y
  let a0_15 := wadd (wmul x 16) y
  let a0_16 := wadd (wmul x 17) y
  let a0_17 := wadd (wmul x 18) y
  let a0_18 := wadd (wmul x 19) y
  let a0_19 := wadd (wmul x 20) y
  let a1_0 := wadd a0_0 (wmul a0_3 a0_11)
  let a1_1 := wadd a0_1 (wmul a0_10 a0_12)
  let a1_2 := wadd a0_2 (wmul a0_17 a0_13)
  let a1_3 := wadd a0_3 (wmul a0_4 a0_14)
  let a1_4 := wadd a0_4 (wmul a0_11 a0_15)
  let a1_5 := wadd a0_5 (wmul a0_18 a0_16)
  let a1_6 := wadd a0_6 (wmul a0_5 a0_17)
  let a1_7 := wadd a0_7 (wmul a0_12 a0_18)
  let a1_8 := wadd a0_8 (wmul a0_19 a0_19)
  let a1_9 := wadd a0_9 (wmul a0_6 a0_0)
  let a1_10 := wadd a0_10 (wmul a0_13 a0_1)
  let a1_11 := wadd a0_11 (wmul a0_0 a0_2)
  let a1_12 := wadd a0_12 (wmul a0_7 a0_3)
  let a1_13 := wadd a0_13 (wmul a0_14 a0_4)
  let a1_14 := wadd a0_14 (wmul a0_1 a0_5)
  let a1_15 := wadd a0_15 (wmul a0_8 a0_6)
  let a1_16 := wadd a0_16 (wmul a0_15 a0_7)
  let a1_17 := wadd a0_17 (wmul a0_2 a0_8)
  let a1_18 := wadd a0_18 (wmul a0_9 a0_9)
  let a1_19 := wadd a0_19 (wmul a0_16 a0_10)
  let a2_0 := wadd a1_0 (wmul a1_3 a1_11)
  let a2_1 := wadd a1_1 (wmul a1_10 a1_12)
  let a2_2 := wadd a1_2 (wmul a1_17 a1_13)
  let a2_3 := wadd a1_3 (wmul a1_4 a1_14)
  let a2_4 := wadd a1_4 (wmul a1_11 a1_15)
  let a2_5 := wadd a1_5 (wmul a1_18 a1_16)
  let a2_6 := wadd a1_6 (wmul a1_5 a1_17)
  let a2_7 := wadd a1_7 (wmul a1_12 a1_18)
  let a2_8 := wadd a1_8 (wmul a1_19 a1_19)
  let a2_9 := wadd a1_9 (wmul a1_6 a1_0)
  let a2_10 := wadd a1_10 (wmul a1_13 a1_1)
  let a2_11 := wadd a1_11 (wmul a1_0 a1_2)
  let a2_12 := wadd a1_12 (wmul a1_7 a1_3)
  let a2_13 := wadd a1_13 (wmul a1_14 a1_4)
  let a2_14 := wadd a1_14 (wmul a1_1 a1_5)
  let a2_15 := wadd a1_15 (wmul a1_8 a1_6)
  let a2_16 := wadd a1_16 (wmul a1_15 a1_7)
  let a2_17 := wadd a1_17 (wmul a1_2 a1_8)
  let a2_18 := wadd a1_18 (wmul a1_9 a1_9)
  let a2_19 := wadd a1_19 (wmul a1_16 a1_10)
  let a3_0 := wadd a2_0 (wmul a2_3 a2_11)
  let a3_1 := wadd a2_1 (wmul a2_10 a2_12)
  let a3_2 := wadd a2_2 (wmul a2_17 a2_13)
  let a3_3 := wadd a2_3 (wmul a2_4 a2_14)
  let a3_4 := wadd a2_4 (wmul a2_11 a2_15)
  let a3_5 := wadd a2_5 (wmul a2_18 a2_16)
  let a3_6 := wadd a2_6 (wmul a2_5 a2_17)
  let a3_7 := wadd a2_7 (wmul a2_12 a2_18)
  let a3_8 := wadd a2_8 (wmul a2_19 a2_19)
  let a3_9 := wadd a2_9 (wmul a2_6 a2_0)
  let a3_10 := wadd a2_10 (wmul a2_13 a2_1)
  let a3_11 := wadd a2_11 (wmul a2_0 a2_2)
  let a3_12 := wadd a2_12 (wmul a2_7 a2_3)
  let a3_13 := wadd a2_13 (wmul a2_14 a2_4)
  let a3_14 := wadd a2_14 (wmul a2_1 a2_5)
  let a3_15 := wadd a2_15 (wmul a2_8 a2_6)
  let a3_16 := wadd a2_16 (wmul a2_15 a2_7)
  let a3_17 := wadd a2_17 (wmul a2_2 a2_8)
  let a3_18 := wadd a2_18 (wmul a2_9 a2_9)
  let a3_19 := wadd a2_19 (wmul a2_16 a2_10)
  let s0 := a3_0
  let s1 := wadd s0 a3_1
  let s2 := wadd s1 a3_2
  let s3 := wadd s2 a3_3
  let s4 := wadd s3 a3_4
  let s5 := wadd s4 a3_5
  let s6 := wadd s5 a3_6
  let s7 := wadd s6 a3_7
  let s8 := wadd s7 a3_8
  let s9 := wadd s8 a3_9
  let s10 := wadd s9 a3_10
  let s11 := wadd s10 a3_11
  let s12 := wadd s11 a3_12
  let s13 := wadd s12 a3_13
  let s14 := wadd s13 a3_14
  let s15 := wadd s14 a3_15
  let s16 := wadd s15 a3_16
  let s17 := wadd s16 a3_17
  let s18 := wadd s17 a3_18
  let s19 := wadd s18 a3_19
  [s19]

plain_kernel wide

end Straight
