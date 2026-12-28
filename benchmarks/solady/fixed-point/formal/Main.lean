-- SPDX-License-Identifier: MIT
/- FixedPointMathLib.sol of Solady: numbers with 18 decimals, quotients of a
   product of 512 bits, roots, `exp` and `ln`. Where the library has two
   versions, `sqrt`, `cbrt` and `lnWad` are those of src/utils/clz, which take
   the size of a word from CLZ (EIP-7939, Osaka). Constants, order and rounding
   are the original's, so the results are the same to the bit. -/
import Words
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Solady

error! MulWadFailed
error! DivWadFailed
error! FullMulDivFailed
error! ExpOverflow
error! LnWadUndefined
error! RPowOverflow

abbrev WAD : U256 := 1000000000000000000

abbrev MAX : U256 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-! ### Products and quotients -/

/-- `x * y / WAD`, rounded down. -/
@[external "mulWad(uint256,uint256)(uint256)"]
def mulWad (x y : U256) : Tx U256 := do
  if div MAX y < x then
    if y ≠ 0 then throw MulWadFailed
  return div (mul x y) WAD

/-- `x * y / WAD`, rounded up. -/
@[external "mulWadUp(uint256,uint256)(uint256)"]
def mulWadUp (x y : U256) : Tx U256 := do
  let z := mul x y
  if div z y ≠ x then
    if y ≠ 0 then throw MulWadFailed
  return add (iszero (iszero (mod z WAD))) (div z WAD)

/-- `x * WAD / y`, rounded down. -/
@[external "divWad(uint256,uint256)(uint256)"]
def divWad (x y : U256) : Tx U256 := do
  if mul y (lt x (add 1 (div MAX WAD))) = 0 then throw DivWadFailed
  return div (mul x WAD) y

/-- `x * WAD / y`, rounded up. -/
@[external "divWadUp(uint256,uint256)(uint256)"]
def divWadUp (x y : U256) : Tx U256 := do
  if mul y (lt x (add 1 (div MAX WAD))) = 0 then throw DivWadFailed
  let z := mul x WAD
  return add (iszero (iszero (mod z y))) (div z y)

/-- One step to the inverse of `d` modulo 2^256. It doubles the bits that are
    right. -/
def better (d inv : U256) : U256 := mul inv (sub 2 (mul d inv))

/-- `x * y / d`, rounded down, where the product may take 512 bits. The method
    is that of Remco Bloemen (https://2π.com/21/muldiv, MIT). -/
def quotient (x y d : U256) : Tx U256 := do
  let z := mul x y
  -- The product is a word and `d` is not 0.
  if mul (or (iszero x) (eq (div z x) y)) d ≠ 0 then return div z d
  let mm := mulmod x y MAX
  let p1 := sub mm (add z (lt mm z))
  if ¬ p1 < d then throw FullMulDivFailed
  -- Less the remainder, the product is a multiple of `d`.
  let r := mulmod x y d
  -- `d` is `t` times an odd number, with `t` a power of 2.
  let t := and d (sub 0 d)
  let d := div d t
  -- The first inverse has 4 bits right.
  let inv := xor 2 (mul 3 d)
  let inv := better d inv
  let inv := better d inv
  let inv := better d inv
  let inv := better d inv
  let inv := better d inv
  return mul (or (mul (sub p1 (lt z r)) (add (div (sub 0 t) t) 1)) (div (sub z r) t)) (better d inv)

@[external "fullMulDiv(uint256,uint256,uint256)(uint256)"]
def fullMulDiv (x y d : U256) : Tx U256 := quotient x y d

/-- `x * y / d`, rounded up. -/
@[external "fullMulDivUp(uint256,uint256,uint256)(uint256)"]
def fullMulDivUp (x y d : U256) : Tx U256 := do
  let z ← quotient x y d
  if mulmod x y d = 0 then return z
  let z := add z 1
  if z = 0 then throw FullMulDivFailed
  return z

/-! ### Roots -/

/-- A step of Newton's method for the square root. -/
def nearer (x z : U256) : U256 := shr 1 (add z (div x z))

/-- The square root, rounded down. -/
@[external "sqrt(uint256)(uint256)"]
def sqrt (x : U256) : Tx U256 := do
  let z := shl (shr 1 (sub 256 (clz x))) 1
  let z := nearer x z
  let z := nearer x z
  let z := nearer x z
  let z := nearer x z
  let z := nearer x z
  let z := nearer x z
  return sub z (lt (div x z) z)

/-- A step of Newton's method for the cube root. -/
def nearer3 (x z : U256) : U256 := div (add (add (div x (mul z z)) z) z) 3

/-- The cube root, rounded down. The original has its seed and its steps from
    snekmate and from 0x-settler: see LICENSE. -/
@[external "cbrt(uint256)(uint256)"]
def cbrt (x : U256) : Tx U256 := do
  let b := sub 257 (clz x)
  let z := shr 7 (shl (div b 3) (add 90 (mul 26 (mod b 3))))
  let z := nearer3 x z
  let z := nearer3 x z
  let z := nearer3 x z
  let z := nearer3 x z
  let z := nearer3 x z
  return sub z (lt (div x (mul z z)) z)

/-! ### Powers and logarithms

`expWad` and `lnWad` are those of Remco Bloemen (https://2π.com/22/exp-ln, MIT). -/

/-- `x * y / 2^96` for signed words. -/
def mul96 (x y : U256) : U256 := sar 96 (mul x y)

/-- `e^x` with 18 decimals, rounded down. -/
@[external "expWad(int256)(int256)"]
def expWad (x : I256) : Tx I256 := do
  if x ≤ .ofInt (-41446531673892822313) then return 0
  if ¬ x < .ofInt 135305999368893231589 then throw ExpOverflow
  -- From 18 decimals to 96 bits after the point: `5^18` is 3814697265625.
  let x := sdiv (shl 78 ⟨x.val,x.bound⟩) 3814697265625
  -- `e^x` is `2^k * e^x'` with `x'` in reach of `ln(2) / 2`.
  let k := sar 96 (add (sdiv (shl 96 x) 54916777467707473351141471128) 0x800000000000000000000000)
  let x := sub x (mul k 54916777467707473351141471128)
  -- A rational approximation with 6 and 7 terms.
  let y := add x 1346386616545796478920950773328
  let y := add (mul96 y x) 57155421227552351082224309758442
  let p := sub (add y x) 94201549194550492254356042504812
  let p := add (mul96 p y) 28719021644029726153956944680412240
  let p := add (mul p x) (shl 96 4385272521454847904659076985693276)
  let q := sub x 2855989394907223263936484059900
  let q := add (mul96 q x) 50020603652535783019961831881945
  let q := sub (mul96 q x) 533845033583426703283633433725380
  let q := add (mul96 q x) 3604857256930695427073651918091429
  let q := sub (mul96 q x) 14423608567350463180887372962807573
  let q := add (mul96 q x) 26449188498355588339934803723976023
  let r := sdiv p q
  -- The scale of the approximation, `2^k` and the 18 decimals at once.
  let r := shr (sub 195 k) (mul r 3822833074963236453042738258902158003155416615667)
  return ⟨r.val,r.bound⟩

/-- `ln x` with 18 decimals, rounded down. -/
@[external "lnWad(int256)(int256)"]
def lnWad (x : I256) : Tx I256 := do
  if ¬ 0 < x then throw LnWadUndefined
  let x : U256 := ⟨x.val,x.bound⟩
  -- `x` is `2^(159 - r)` times a number from 1 to 2, with 96 bits after the point.
  let r := clz x
  let x := shr 159 (shl r x)
  -- A rational approximation with 8 and 8 terms.
  let p := add (mul96 (add 3273285459638523848632254066296 x) x) 24828157081833163892658089445524
  let p := add (mul96 p x) 43456485725739037958740375743393
  let p := sub (mul96 p x) 11111509109440967052023855526967
  let p := sub (mul96 p x) 45023709667254063763336534515857
  let p := sub (mul96 p x) 14706773417378608786704636184526
  let p := sub (mul p x) (shl 96 795164235651350426258249787498)
  let q := add 5573035233440673466300451813936 x
  let q := add 71694874799317883764090561454958 (mul96 x q)
  let q := add 283447036172924575727196451306956 (mul96 x q)
  let q := add 401686690394027663651624208769553 (mul96 x q)
  let q := add 204048457590392012362485061816622 (mul96 x q)
  let q := add 31853899698501571402653359427138 (mul96 x q)
  let q := add 909429971244387300277376558375 (mul96 x q)
  let p := sdiv p q
  -- The scale of the approximation, `k * ln 2`, `ln(2^96 / 10^18)` and the 18 decimals.
  let p := mul 1677202110996718588342820967067443963516166 p
  let p := add (mul 16597577552685614221487285958193947469193820559219878177908093499208371 (sub 159 r)) p
  let p := add 600920179829731861736702779321621459595472258049074101567377883020018308 p
  let r := sar 174 p
  return ⟨r.val,r.bound⟩

/-- `x^y` for numbers that have `b` as their 1, each product rounded to the
    nearest. -/
@[external "rpow(uint256,uint256,uint256)(uint256)"]
def rpow (x y b : U256) : Tx U256 := do
  if x = 0 then return mul b (iszero y)
  let half := shr 1 b
  let mut x := x
  let mut z := xor b (mul (xor b x) (and y 1))
  let mut y := shr 1 y
  -- `y` has 256 bits, so it is 0 before the turns end.
  for _ in [0:256] do
    if y = 0 then break
    let xx := mul x x
    let xxRound := add xx half
    if or (lt xxRound xx) (shr 128 x) ≠ 0 then throw RPowOverflow
    x := div xxRound b
    if and y 1 ≠ 0 then
      let zx := mul z x
      let zxRound := add zx half
      if or (xor (div zx x) z) (lt zxRound zx) ≠ 0 then
        if x ≠ 0 then throw RPowOverflow
      z := div zxRound b
    y := shr 1 y
  return z

end Solady

open Solady

tx_dispatch dispatch [mulWad, mulWadUp, divWad, divWadUp, expWad, lnWad, fullMulDiv, fullMulDivUp, rpow, sqrt, cbrt]
