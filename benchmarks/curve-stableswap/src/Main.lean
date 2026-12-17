-- SPDX-License-Identifier: MIT
import Adder.Prelude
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
def exp (x : I256) : View U256 := adder_do
  if Adder.sltW (-41446531673892822313 : I256).val x.val = 0 then
    return 0
  else
    if Adder.sltW x.val (135305999368893231589 : I256).val = 0 then
      revert! []
    else
      return ⟨expWad x.val, by exact shiftedProduct_lt _ _ _⟩

end

set_option adder.closedFrames true

section
open Adder.Surface.WordOps

@[adder_pure] def balanceOffset (off i : Nat) := off + i * 32
@[adder_pure] def otherCoins (n : Nat) := n - 1
@[adder_pure] def skipIndex (k target : Nat) := k + Adder.wiszero (Adder.wlt k target)

end

-- n is bounded by maxCoins, so the scale fits in a word.
def coinScale (n : U256) : View U256 := adder_do
  return ⟨Adder.wexp n.val n.val, by exact Nat.mod_lt _ (by decide)⟩

def productD (off : Nat) (n d : U256) : View U256 := adder_do
  let mut p : U256 := d
  for i in [0:n.val] do
    let balance ← View.wordAt (balanceOffset off i)
    let product ← p * d
    p ← product / balance
  return p

@[plain_fn] def invariant (off : Nat) (amp n : U256) : View U256 := adder_do
  let mut sum : U256 := 0
  for i in [0:n.val] do
    let balance ← View.wordAt (balanceOffset off i)
    sum ← sum + balance
  -- A zero sum returns zero before any amplification arithmetic.
  let count := Adder.choose sum.val 255 0
  let active := if sum == 0 then (0 : U256) else amp
  let ann ← active * n
  let scale ← coinScale n
  let mut d : U256 := sum
  let mut done := Adder.wiszero sum.val
  for _ in [0:count] do
    let product ← productD off n d
    let p ← product / scale
    let amplified ← ann * sum
    let term ← amplified / 100
    let weighted ← p * n
    let top ← term + weighted
    let num ← top * d
    let less ← ann - 100
    let scaled ← less * d
    let base ← scaled / 100
    let nextN ← n + 1
    let contribution ← nextN * p
    let den ← base + contribution
    let next ← num / den
    done := closeEnough next.val d.val
    d := next
    if done != 0 then break
  require! done != 0
  return d

@[external]
def get_D (xp : CallArray U256) (amp n : U256) : View U256 := adder_do
  require! xp.len <= maxCoins && n.val == xp.len
  return ← invariant xp.off amp n

def newton (d coeff linear : U256) : View U256 := adder_do
  let mut y : U256 := d
  let mut done := 0
  for _ in [0:255] do
    let sq ← y * y
    let num ← sq + coeff
    let twoY ← y + y
    let total ← twoY + linear
    let den ← total - d
    let next ← num / den
    done := closeEnough next.val y.val
    y := next
    if done != 0 then break
  require! done != 0
  return y

-- Skip the unknown balance. replacement = n keeps every other balance.
@[plain_fn] def solveY (off : Nat) (n amp d : U256) (target replacement : Nat) (x : U256) : View U256 := adder_do
  let ann ← amp * n
  let mut sum : U256 := 0
  let mut c : U256 := d
  for k in [0:otherCoins n.val] do
    let i := skipIndex k target
    let raw ← View.wordAt (balanceOffset off i)
    let balance := if i == replacement then x else raw
    sum ← sum + balance
    let product ← c * d
    let den ← n * balance
    c ← product / den
  let cd ← c * d
  let scaled ← cd * 100
  let an ← ann * n
  let coeff ← scaled / an
  let hund ← d * 100
  let offset ← hund / ann
  let linear ← sum + offset
  return ← newton d coeff linear

-- Canonical negative indices have large unsigned values and fail the n bound.
@[external]
def get_y (i j : I128) (x : U256) (xp : CallArray U256)
    (amp d n : U256) : View U256 := adder_do
  require! xp.len <= maxCoins && n.val <= xp.len
  require! i.val < n.val && j.val < n.val && i != j
  return ← solveY xp.off n amp d j.val i.val x

@[external]
def get_y_D (amp : U256) (i : I128) (xp : CallArray U256)
    (d n : U256) : View U256 := adder_do
  require! xp.len <= maxCoins && n.val <= xp.len && i.val < n.val
  return ← solveY xp.off n amp d i.val n.val 0
