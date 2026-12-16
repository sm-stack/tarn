-- SPDX-License-Identifier: MIT
import Adder.Prelude
open Adder.Surface Adder.Surface.WordOps

def precision : Nat := 100
def maxCoins : Nat := 8

def closeEnough (a b : Nat) : Nat :=
  Adder.wlt (Adder.choose (Adder.wlt a b) (b - a) (a - b)) 2

-- A scalar loop inside a dispatch arm cannot revert directly. Carry its
-- first panic out to the handler. Overflow precedes division by zero.
def productOverflow (a b : Nat) : Nat :=
  Adder.wiszero (Adder.wiszero a) &&& Adder.wiszero (Adder.weq (a * b / a) b)

def panicCode (overflow divisor : Nat) :=
  Adder.choose overflow 0x11 (Adder.choose divisor 0 0x12)

-- The generic panic payload selects the array reader. Use its constant encoding here.
def overflow : List Nat := Adder.selectorBytes 0x4e487b71 ++ Adder.wordBytes 0x11
def zeroDivisor : List Nat := Adder.selectorBytes 0x4e487b71 ++ Adder.wordBytes 0x12

-- Specialize to word lanes so the scalar reader sees constant panic payloads.
def checkedMul (a b : Nat) : May Nat := do
  if productOverflow a b ≠ 0 then throw overflow else return a * b

def checkedAdd (a b : Nat) : May Nat := do
  let c := a + b
  if c < a then throw overflow else return c

theorem checkedMul_eq (a b : Nat) : checkedMul a b = (Checked.mul a b : May Nat) := rfl
theorem checkedAdd_eq (a b : Nat) : checkedAdd a b = (Checked.add a b : May Nat) := rfl

example : zeroDivisor = panicPayload 0x12 := rfl

def checkCode (code : Nat) : May Unit := do
  if code = 0x11 then throw overflow
  if code = 0x12 then throw zeroDivisor

-- Remco Bloemen's (6,7) approximation, https://xn--2-umb.com/22/exp-ln
def q96Mul (a b : Nat) := Adder.sarW 96 (a * b)

def numerator (r : Nat) : Nat :=
  let t := q96Mul (r + 1346386616545796478920950773328) r + 57155421227552351082224309758442
  let a := q96Mul (t + r - 94201549194550492254356042504812) t + 28719021644029726153956944680412240
  a * r + (4385272521454847904659076985693276 <<< 96)

def denominator (r : Nat) : Nat :=
  let q := r - 2855989394907223263936484059900
  let q := q96Mul q r + 50020603652535783019961831881945
  let q := q96Mul q r - 533845033583426703283633433725380
  let q := q96Mul q r + 3604857256930695427073651918091429
  let q := q96Mul q r - 14423608567350463180887372962807573
  q96Mul q r + 26449188498355588339934803723976023

-- The input guard bounds |binary| below 2^104 and k to [-60, 195].
-- With |r| < 2^95 the signed polynomial products fit in 256 bits.
def reduceExp (x : Nat) : Nat × Nat :=
  let ln2 := 54916777467707473351141471128
  let binary := Adder.sdivW (x <<< 78) 3814697265625
  let k := Adder.sarW 96 (Adder.sdivW (binary <<< 96) ln2 + (1 <<< 95))
  (binary - k * ln2, k)

-- Return the value, denominator and scaling check together so the caller
-- can report the first failure in Solidity evaluation order.
def expWad (x : Nat) : Nat × Nat × Nat :=
  let (r, k) := reduceExp x
  let p := numerator r
  let q := denominator r
  let ratio := Adder.sdivW p q
  let factor := 3822833074963236453042738258902158003155416615667
  let scaled := ratio * factor
  (scaled >>> (195 - k), q, Adder.weq (scaled / factor) ratio)

@[external]
def exp (x : I256) : View U256 := fun _ => do
  if x ≤ -41446531673892822313 then return 0
  if x ≥ 135305999368893231589 then throw []
  let (result, q, fits) := expWad x.val
  if q = 0 then throw zeroDivisor
  if fits = 0 then throw overflow
  return Checked.Operand.pack result

@[plain_fn] def productD (cd : Adder.Call) (off n d : Nat) : Nat × Nat :=
  Adder.iterate n (d, 0) fun remaining (p, code) =>
    let balance := cd.word (off + (n - remaining) * 32)
    let err := panicCode (productOverflow p d) balance
    (p * d / balance, Adder.choose code code err)

def invariant (off amp n : Nat) : View Nat := fun cd => do
  let mut sum := 0
  let mut code := 0
  for i in [0:n] do
    let next := sum + cd.word (off + i * 32)
    code := Adder.wlt next sum
    if code ≠ 0 then break
    sum := next
  if code ≠ 0 then throw overflow
  if sum = 0 then return 0
  let ann ← checkedMul amp n
  -- Now 1 ≤ n ≤ 8, so n + 1 and n^n both fit and the scale is nonzero.
  let scale := Adder.wexp n n
  let mut d := sum
  let mut done := 0
  for _ in [0:255] do
    let prev := d
    let (product, inner) := productD cd off n d
    let p := product / scale
    let term := ann * sum / precision
    let top := term + p * n
    let num := top * d
    let base := (ann - precision) * d / precision
    let den := base + (n + 1) * p
    let badNum := productOverflow ann sum ||| productOverflow n p |||
      Adder.wlt top term ||| productOverflow top d
    let badDen := Adder.wlt ann precision ||| productOverflow (ann - precision) d |||
      productOverflow (n + 1) p ||| Adder.wlt den base
    code := Adder.choose inner inner (panicCode (badNum ||| badDen) den)
    d := num / den
    done := closeEnough d prev
    if (done ||| code) ≠ 0 then break
  checkCode code
  if done = 0 then throw []
  return d

@[external]
def get_D (xp : CallArray U256) (amp n : U256) : View U256 := do
  let n := n.val
  require! xp.len <= maxCoins && n == xp.len
  return Checked.Operand.pack (← invariant xp.off amp.val n)

-- Skip the unknown balance. replacement = n keeps every other balance.
def solveY (off n amp d target replacement x : Nat) : View Nat := fun cd => do
  let ann ← checkedMul amp n
  let mut sum := 0
  let mut c := d
  let mut code := 0
  for k in [0:n - 1] do
    let i := k + Adder.wiszero (Adder.wlt k target)
    let balance := Adder.choose (Adder.weq i replacement) x (cd.word (off + i * 32))
    let next := sum + balance
    let den := n * balance
    -- The index guard establishes n > 0, so division detects a wrapped product.
    let badDen := Adder.wiszero (Adder.weq (den / n) balance)
    code := panicCode (Adder.wlt next sum ||| productOverflow c d ||| badDen) den
    if code ≠ 0 then break
    sum := next
    c := c * d / den
  checkCode code
  let num ← checkedMul (← checkedMul c d) precision
  let den ← checkedMul ann n
  if den = 0 then throw zeroDivisor
  c := num / den
  -- The previous checked division establishes ann ≠ 0.
  let b ← checkedAdd sum ((← checkedMul d precision) / ann)
  let mut y := d
  let mut done := 0
  for _ in [0:255] do
    let prev := y
    let square := y * y
    let num := square + c
    let total := 2 * y + b
    let den := total - d
    -- If y² fits, so does 2y. The high half tests both at once.
    let bad := (y >>> 128) ||| Adder.wlt num square ||| Adder.wlt total b ||| Adder.wlt total d
    code := panicCode bad den
    y := num / den
    done := closeEnough y prev
    if (done ||| code) ≠ 0 then break
  checkCode code
  if done = 0 then throw []
  return y

-- Canonical negative indices have large unsigned values and fail the n bound.
@[external]
def get_y (i j : I128) (x : U256) (xp : CallArray U256)
    (amp d n : U256) : View U256 := do
  require! xp.len <= maxCoins && n.val <= xp.len
  require! i.val < n.val && j.val < n.val && i != j
  return Checked.Operand.pack (← solveY xp.off n.val amp.val d.val j.val i.val x.val)

@[external]
def get_y_D (amp : U256) (i : I128) (xp : CallArray U256)
    (d n : U256) : View U256 := do
  require! xp.len <= maxCoins && n.val <= xp.len && i.val < n.val
  return Checked.Operand.pack (← solveY xp.off n.val amp.val d.val i.val n.val 0)
