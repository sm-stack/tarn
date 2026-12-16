-- SPDX-License-Identifier: MIT
import Adder.Prelude
open Adder.Prelude
open Adder (choose sarW sdivW sltW wexp)

def precision : Word := 100
def maxCoins : Word := 8

-- Solidity Panic(uint256) payloads.
def overflow := Adder.selectorBytes 0x4e487b71 ++ Adder.wordBytes 0x11
def zeroDivisor := Adder.selectorBytes 0x4e487b71 ++ Adder.wordBytes 0x12

def plus (a b : Word) : May Word := do
  let c := a + b
  if c < a then throw overflow
  return c

def mulOverflow (a b : Word) : Word :=
  (a != 0) &&& (a * b / a != b)

-- A loop in a dispatch branch returns its first failure to the handler.
def panicCode (bad divisor : Word) : Word :=
  choose bad 0x11 (choose (divisor == 0) 0x12 0)

def times (a b : Word) : May Word := do
  let c := a * b
  if mulOverflow a b != 0 then throw overflow
  return c

def quotient (a b : Word) : May Word := do
  if b == 0 then throw zeroDivisor
  return a / b

def closeEnough (a b : Word) : Word :=
  choose (a < b) (b - a) (a - b) <= 1

-- Skip the unknown balance. replacement = n means keep all other balances.
def solveY (cd : Call) (off n amp d target replacement x : Word) : May Word := do
  let ann ← times amp n
  let mut sum := 0
  let mut c := d
  let mut fault := 0
  for k in [0:n - 1] do
    let index := k + (target <= k)
    let balance := choose (index == replacement) x (cd (off + index * 32))
    let next := sum + balance
    let den := n * balance
    let bad := (next < sum) ||| mulOverflow c d ||| mulOverflow n balance
    fault := panicCode bad den
    if fault != 0 then break
    sum := next
    c := c * d / den
  if fault == 0x11 then throw overflow
  if fault == 0x12 then throw zeroDivisor
  c ← quotient (← times (← times c d) precision) (← times ann n)
  let b ← plus sum (← quotient (← times d precision) ann)
  let mut y := d
  let mut done := 0
  for _ in [0:255] do
    let prev := y
    let square := y * y
    let num := square + c
    let twice := 2 * y
    let total := twice + b
    let den := total - d
    let bad := mulOverflow y y ||| (num < square) ||| mulOverflow 2 y ||| (total < twice) ||| (total < d)
    fault := panicCode bad den
    y := num / den
    done := closeEnough y prev
    if (done ||| fault) != 0 then break
  if fault == 0x11 then throw overflow
  if fault == 0x12 then throw zeroDivisor
  require! done
  return y

-- A nonnegative canonical int128 has all 129 high bits clear.
def validIndex (i n : Word) : Word :=
  ((i >>> 127) == 0) &&& (i < n)

def getY (cd : Call) : May (List Word) := do
  let (off, len) ← abiUintArray cd 3
  let i := arg0 cd
  let j := arg1 cd
  let n := argWord cd 6
  require! len <= maxCoins && n <= len
  require! validIndex i n && validIndex j n && i != j
  let y ← solveY cd off n (argWord cd 4) (argWord cd 5) j i (argWord cd 2)
  return [y]

def getYD (cd : Call) : May (List Word) := do
  let (off, len) ← abiUintArray cd 2
  let n := argWord cd 4
  let i := arg1 cd
  require! len <= maxCoins && n <= len && validIndex i n
  let y ← solveY cd off n (arg0 cd) (argWord cd 3) i n 0
  return [y]

-- A kept inner loop cannot throw. Preserve its first panic for the caller.
@[plain_fn] def productD (cd : Call) (off n d : Word) : Word × Word :=
  Adder.iterate n (d, 0) fun remaining (p, fault) =>
    let balance := cd (off + (n - remaining) * 32)
    let v := p * d
    let code := panicCode (mulOverflow p d) balance
    (v / balance, choose fault fault code)

def getD (cd : Call) : May (List Word) := do
  let (off, n) ← abiUintArray cd 0
  require! n <= maxCoins && n == argWord cd 2
  let mut sum := 0
  let mut fault := 0
  for k in [0:n] do
    let next := sum + cd (off + k * 32)
    fault := next < sum
    if fault != 0 then break
    sum := next
  if fault != 0 then throw overflow
  if sum == 0 then return [0]
  let ann ← times (arg1 cd) n
  -- Here 1 <= n <= 8, so n + 1 and n^n both fit.
  let scale := wexp n n
  if scale == 0 then throw zeroDivisor
  let mut d := sum
  let mut done := 0
  for _ in [0:255] do
    let prev := d
    let (product, innerFault) := productD cd off n d
    let p := product / scale
    let term := ann * sum / precision
    let top := term + p * n
    let num := top * d
    let base := (ann - precision) * d / precision
    let den := base + (n + 1) * p
    let badNum := mulOverflow ann sum ||| mulOverflow p n ||| (top < term) ||| mulOverflow top d
    let badDen := (ann < precision) ||| mulOverflow (ann - precision) d ||| mulOverflow (n + 1) p ||| (den < base)
    fault := choose innerFault innerFault (panicCode (badNum ||| badDen) den)
    d := num / den
    done := closeEnough d prev
    if (done ||| fault) != 0 then break
  if fault == 0x11 then throw overflow
  if fault == 0x12 then throw zeroDivisor
  require! done
  return [d]

-- Remco Bloemen's (6,7) approximation, https://xn--2-umb.com/22/exp-ln
-- Signed products are rescaled by arithmetic right shift, divisions truncate.
def q96Mul (a b : Word) : Word := sarW 96 (a * b)

def expWad (cd : Call) : May (List Word) := do
  let x := arg0 cd
  if sltW (0 - 41446531673892822313) x == 0 then return [0]
  require! sltW x 135305999368893231589
  -- The input guard bounds |binary| below 2^104 and k to [-60, 195].
  -- With |r| < 2^95 the signed polynomial products fit in 256 bits.
  let ln2 := 54916777467707473351141471128
  let binary := sdivW (x <<< 78) 3814697265625
  let k := sarW 96 (sdivW (binary <<< 96) ln2 + (1 <<< 95))
  let r := binary - k * ln2
  let t := q96Mul (r + 1346386616545796478920950773328) r + 57155421227552351082224309758442
  let a := q96Mul (t + r - 94201549194550492254356042504812) t + 28719021644029726153956944680412240
  let p := a * r + (4385272521454847904659076985693276 <<< 96)
  let q := r - 2855989394907223263936484059900
  let q := q96Mul q r + 50020603652535783019961831881945
  let q := q96Mul q r - 533845033583426703283633433725380
  let q := q96Mul q r + 3604857256930695427073651918091429
  let q := q96Mul q r - 14423608567350463180887372962807573
  let q := q96Mul q r + 26449188498355588339934803723976023
  if q == 0 then throw zeroDivisor
  let ratio := sdivW p q
  let factor := 3822833074963236453042738258902158003155416615667
  let scaled := ratio * factor
  if scaled / factor != ratio then throw overflow
  return [scaled >>> (195 - k)]

-- Signed scalar types require explicit word decoding on this Adder revision.
def stableSwap (cd : Call) : May (List Word) :=
  dispatchMay! cd [
    ("get_y(int128,int128,uint256,uint256[],uint256,uint256,uint256)(uint256)", getY cd),
    ("get_D(uint256[],uint256,uint256)(uint256)", getD cd),
    ("get_y_D(uint256,int128,uint256[],uint256,uint256)(uint256)", getYD cd),
    ("exp(int256)(uint256)", expWad cd)]
