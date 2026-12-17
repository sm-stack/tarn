-- SPDX-License-Identifier: MIT
import Adder.Prelude
set_option adder.coreOnly true
open Adder.Surface
private theorem shiftedProduct_lt (i a b : Nat) :
    Adder.wshr i (Adder.wmul a b) < 2^256 := by
  unfold Adder.wshr
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  · decide

section
open Adder.Surface.WordOps

@[adder_pure] def maxCoins : Nat := 8

@[adder_pure] def closeEnough (a b : Nat) : Nat :=
  Adder.wlt (Adder.choose (Adder.wlt a b) (b - a) (a - b)) 2

@[adder_pure] def mulOverflow (a b : Nat) : Nat :=
  Adder.wiszero (Adder.wiszero a) &&& Adder.wiszero (Adder.weq (a * b / a) b)

def overflow : List Nat := Adder.selectorBytes 0x4e487b71 ++ Adder.wordBytes 0x11
def zeroDivisor : List Nat := Adder.selectorBytes 0x4e487b71 ++ Adder.wordBytes 0x12

-- Remco Bloemen's (6,7) approximation, https://xn--2-umb.com/22/exp-ln
@[adder_pure] def q96Mul (a b : Nat) := Adder.sarW 96 (a * b)

@[adder_pure] def numerator (r : Nat) : Nat :=
  let t := q96Mul (r + 1346386616545796478920950773328) r + 57155421227552351082224309758442
  let a := q96Mul (t + r - 94201549194550492254356042504812) t + 28719021644029726153956944680412240
  a * r + (4385272521454847904659076985693276 <<< 96)

@[adder_pure] def denominator (r : Nat) : Nat :=
  let q := r - 2855989394907223263936484059900
  let q := q96Mul q r + 50020603652535783019961831881945
  let q := q96Mul q r - 533845033583426703283633433725380
  let q := q96Mul q r + 3604857256930695427073651918091429
  let q := q96Mul q r - 14423608567350463180887372962807573
  q96Mul q r + 26449188498355588339934803723976023

-- The input guard bounds |binary| below 2^104 and the unbiased exponent to [-60, 195].
-- With |r| < 2^95 the signed polynomial products fit in 256 bits.
@[adder_pure] def reduceExp (x : Nat) : Nat × Nat :=
  let ln2 := 54916777467707473351141471128
  let binary := Adder.sdivW (x <<< 78) 3814697265625
  -- Bias by 64 whole units before dividing so floor rounds both signs.
  -- ln2 is even and less than 2^96, so adjacent numerators are more
  -- than one Q96 unit apart and the half-unit tie is exact.
  let biased := binary + 64 * ln2
  let k := (biased + ln2 / 2) / ln2
  (biased - k * ln2, k)

-- |r| < 2^95. Bounding each Horner step by half the previous
-- magnitude plus the coefficient gives q > 18*10^33 and
-- |p| < 21*10^33 * 2^96. In particular the divisor is nonzero.
@[adder_pure] def expWad (x : Nat) : Nat :=
  let pair := reduceExp x
  let r := pair.1
  let k := pair.2
  let ratio := Adder.sdivW (numerator r) (denominator r)
  let factor := 3822833074963236453042738258902158003155416615667
  (ratio * factor) >>> (259 - k)

@[external]
def exp (x : I256) : View U256 :=
  Adder.Core.branch (Adder.sltW (-41446531673892822313 : I256).val x.val = 0) (Adder.Core.ret 0)
    (Adder.Core.branch (Adder.sltW x.val (135305999368893231589 : I256).val = 0) (Adder.Core.fail [])
      (Adder.Core.ret ⟨expWad x.val, by unfold expWad; exact shiftedProduct_lt _ _ _⟩))

end

set_option adder.closedFrames true

@[plain_fn] def productD (off n d : Nat) : View Nat := adder_do
  let mut p := d
  for i in [0:n] do
    let raw ← Adder.Core.callWord (Adder.wadd off (Adder.wmul i 32))
    require! mulOverflow p d == 0, overflow
    require! raw != 0, zeroDivisor
    p := Adder.wdiv (Adder.wmul p d) raw
  return p

@[plain_fn] def invariant (off ampWord nWord : Nat) : View Nat := adder_do
  let n : U256 := Checked.Operand.pack nWord
  let mut sum := 0
  for i in [0:nWord] do
    let raw ← Adder.Core.callWord (Adder.wadd off (Adder.wmul i 32))
    let next := Adder.wadd sum raw
    require! next >= sum, overflow
    sum := next
  let count := Adder.choose sum 255 0
  let amp : U256 := Checked.Operand.pack (Adder.choose sum ampWord 0)
  let ann ← amp * n
  let scale := Adder.wexp nWord nWord
  let mut d := sum
  let mut done := Adder.wiszero sum
  for _ in [0:count] do
    let product ← productD off nWord d
    let p := Adder.wdiv product scale
    let term := Adder.wdiv (Adder.wmul ann.val sum) 100
    let top := Adder.wadd term (Adder.wmul p nWord)
    let num := Adder.wmul top d
    let less := Adder.wsub ann.val 100
    let base := Adder.wdiv (Adder.wmul less d) 100
    let nextN := Adder.wadd nWord 1
    let den := Adder.wadd base (Adder.wmul nextN p)
    -- n is at most eight. The larger product (n + 1) * p bounds n * p.
    let badTop := Adder.wor (mulOverflow ann.val sum) (Adder.wor (Adder.wlt top term) (mulOverflow top d))
    let badBase := Adder.wor (Adder.wlt ann.val 100) (mulOverflow less d)
    let badDen := Adder.wor (mulOverflow nextN p) (Adder.wlt den base)
    require! Adder.wor badTop (Adder.wor badBase badDen) == 0, overflow
    require! den != 0, zeroDivisor
    let next := Adder.wdiv num den
    done := closeEnough next d
    d := next
    if done != 0 then break
  require! done != 0
  return d

@[external]
def get_D (xp : CallArray U256) (amp n : U256) : View U256 := adder_do
  let n := n.val
  require! xp.len <= maxCoins && n == xp.len
  return Checked.Operand.pack (← invariant xp.off amp.val n)

@[plain_fn] def newton (dw coeff linear : Nat) : View Nat := adder_do
  let mut y := dw
  let mut done := 0
  for _ in [0:255] do
    let square := Adder.wmul y y
    let num := Adder.wadd square coeff
    let total := Adder.wadd (Adder.wadd y y) linear
    -- y² fits exactly when the high half is zero. Then 2y fits too.
    let bad := Adder.wor (Adder.wshr 128 y) (Adder.wor (Adder.wlt num square)
      (Adder.wor (Adder.wlt total linear) (Adder.wlt total dw)))
    require! bad == 0, overflow
    let den := Adder.wsub total dw
    require! den != 0, zeroDivisor
    let next := Adder.wdiv num den
    -- y < 2^128 above. The only possible false positive of this
    -- modular distance test is y = 0 and next = 2^256 - 1. Then the
    -- numerator is coeff, bounded by a checked multiple of 100 < max.
    done := Adder.wlt (Adder.wadd (Adder.wsub next y) 1) 3
    y := next
    if done != 0 then break
  require! done != 0
  return y

-- Skip the unknown balance. replacement = n keeps every other balance.
@[plain_fn] def solveY (off nw aw dw target replacement x : Nat) : View Nat := adder_do
  let n : U256 := Checked.Operand.pack nw
  let amp : U256 := Checked.Operand.pack aw
  let ann ← amp * n
  let mut sum := 0
  let d : U256 := Checked.Operand.pack dw
  let mut c := dw
  for k in [0:Adder.wsub nw 1] do
    let i := Adder.wadd k (Adder.wiszero (Adder.wlt k target))
    let raw ← Adder.Core.callWord (Adder.wadd off (Adder.wmul i 32))
    let balance := Adder.choose (Adder.weq i replacement) x raw
    let previous : U256 := Checked.Operand.pack sum
    let coin : U256 := Checked.Operand.pack balance
    let total ← previous + coin
    let prev : U256 := Checked.Operand.pack c
    let product ← prev * d
    let den := Adder.wmul nw balance
    -- n is positive by the index guard. Division detects a wrapped product.
    require! Adder.wdiv den nw == balance, overflow
    require! den != 0, zeroDivisor
    c := Adder.wdiv product.val den
    sum := total.val
  let cd := Adder.wmul c dw
  let scaled := Adder.wmul cd 100
  let an := Adder.wmul ann.val nw
  let bad := Adder.wor (mulOverflow c dw) (Adder.wiszero (Adder.weq (Adder.wdiv scaled 100) cd))
  require! Adder.wor bad (Adder.wiszero (Adder.weq (Adder.wdiv an nw) ann.val)) == 0, overflow
  require! an != 0, zeroDivisor
  let hund := Adder.wmul dw 100
  let b := Adder.wadd sum (Adder.wdiv hund ann.val)
  require! Adder.wor (Adder.wiszero (Adder.weq (Adder.wdiv hund 100) dw)) (Adder.wlt b sum) == 0, overflow
  let y ← newton dw (Adder.wdiv scaled an) b
  return y

-- Canonical negative indices have large unsigned values and fail the n bound.
@[external]
def get_y (i j : I128) (x : U256) (xp : CallArray U256)
    (amp d n : U256) : View U256 := adder_do
  require! xp.len <= maxCoins && n.val <= xp.len
  require! i.val < n.val && j.val < n.val && i != j
  return Checked.Operand.pack (← solveY xp.off n.val amp.val d.val j.val i.val x.val)

@[external]
def get_y_D (amp : U256) (i : I128) (xp : CallArray U256)
    (d n : U256) : View U256 := adder_do
  require! xp.len <= maxCoins && n.val <= xp.len && i.val < n.val
  return Checked.Operand.pack (← solveY xp.off n.val amp.val d.val i.val n.val 0)
