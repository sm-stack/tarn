-- SPDX-License-Identifier: MIT
/- `a * b / d` on words, exact where the product takes 512 bits: the method of
   Remco Bloemen (https://2π.com/21/muldiv, MIT), as FullMath.sol of Uniswap
   v3-core has it. It needs nothing else of this directory.

   Both functions revert with no data where the quotient is no word or `d` is
   0. FullMathProof.lean proves exactly that. -/
import Tarn.Tx.Schema

namespace FullMath
open Tarn Tarn.Tx

/-- A word of the wrapping arithmetic as a U256. -/
abbrev word (x : Nat) (bound : x < 2^256 := by exact Nat.mod_lt _ (by decide)) : U256 := ⟨x,bound⟩

theorem wshl_lt (n x : Nat) : wshl n x < 2^256 := by
  unfold wshl; split
  · exact Nat.mod_lt _ (by decide)
  · decide
theorem wshr_lt (n : Nat) {x : Nat} (h : x < 2^256) : wshr n x < 2^256 := by
  unfold wshr; split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
  · decide
theorem wdiv_lt {x : Nat} (h : x < 2^256) (y : Nat) : wdiv x y < 2^256 := by
  unfold wdiv; split
  · decide
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) h

theorem wmulmod_lt (a b : Nat) (d : U256) : wmulmod a b d.val < 2^256 := by
  unfold wmulmod; split
  · decide
  · exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))) d.bound

/-- `x`, which the reader binds to a name. It writes a `let` out at each use,
    and six steps of Newton's method would double what is written each time.
    The division by 1 stays in the code, 8 gas with its PUSH. -/
def once (x : Nat) (bound : x < 2^256 := by exact Nat.mod_lt _ (by decide)) : Tx U256 := word x bound / (1 : U256)

/-- The high word of `a * b`: the product modulo 2^256 - 1 less the product
    modulo 2^256. -/
def high (a b : Nat) : Nat :=
  let all := wmulmod a b (2^256-1)
  let low := wmul a b
  wsub (wsub all low) (wlt all low)

/-- One step to the inverse of `o` modulo 2^256. It doubles the bits that are
    right. -/
def better (o x : Nat) : Nat := wmul x (wsub 2 (wmul o x))

/-- `a * b / d`, rounded down. -/
def mulDiv (a b d : U256) : Tx U256 := do
  let h := high a.val b.val
  let l := wmul a.val b.val
  if h = 0 then
    Core.req (d.val ≠ 0) []
    word l / d
  else
    Core.req (h < d.val) []
    -- Less the remainder, the product is a multiple of `d`.
    let r ← once (wmulmod a.val b.val d.val) (wmulmod_lt a.val b.val d)
    let h ← once (wsub h (wlt l r.val))
    let l ← once (wsub l r.val)
    -- `d` is `t * o` with `t` a power of 2 and `o` odd. Divide both by `t`.
    let t ← once (wand d.val (wsub 0 d.val)) (Nat.lt_of_le_of_lt Nat.and_le_left d.bound)
    let o ← once (wdiv d.val t.val) (wdiv_lt d.bound _)
    let q ← once (wor (wdiv l.val t.val) (wmul h.val (wadd (wdiv (wsub 0 t.val) t.val) 1)))
      (Nat.or_lt_two_pow (wdiv_lt l.bound _) (Nat.mod_lt _ (by decide)))
    -- An odd number has an inverse modulo 2^256. The first has 4 bits right.
    let x ← once (better o.val (better o.val (wxor (wmul 3 o.val) 2)))
    let x ← once (better o.val (better o.val x.val))
    once (wmul q.val (better o.val (better o.val x.val)))

/-- `a * b / d`, rounded up if `up`: one more if there is a remainder. -/
def mulDivRound (a b d : U256) (up : Bool) : Tx U256 := do
  let q ← mulDiv a b d
  let more := wmul (Tx.boolWord up) (wlt 0 (wmulmod a.val b.val d.val))
  -- `q` is no greater than `q + 1` unless that wraps.
  Core.req (q.val ≤ wadd q.val more) []
  return word (wadd q.val more)

/-- `a * b / d`, rounded up. -/
def mulDivRoundingUp (a b d : U256) : Tx U256 := mulDivRound a b d true

-- The reader opens these where they are called.
tx_inline word
tx_inline once
tx_inline high
tx_inline better
tx_inline mulDiv
tx_inline mulDivRound
tx_inline mulDivRoundingUp

end FullMath
