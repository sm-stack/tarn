/- What the checker works out of the least and the most that a word can be, on
   small graphs. tests/counts has loops that need it. -/
import Tarn.Tx.Buffer

namespace Tarn.Tx.DAG
open Kernel

/-- The bounds of node `n` of `g` with facts `fs`. -/
private def of (g : Nodes) (fs : List Nat) (n : Nat) (k := 8) : Nat × Nat := let b := bounds (bare g) fs k n; (b.lo,b.hi)

private def all : Nat × Nat := (0,W-1)

/-! ### Operations

Words 0 and 1 are any. With both among the facts each is below 2^160. -/

private def two (o : Op) (k : Nat) : Nodes := [.wvar 0,.num k,.op o [0,1],.op o [1,0]]

-- A sum and a product that cannot wrap, and one that can.
example : (of (two .add 5) [0] 2,of (two .mul 6) [0] 2) = ((5,2^160+4),(0,6*(2^160-1))) := by decide +kernel
example : (of (two .add 5) [] 2,of (two .mul 6) [] 2,of (two .mul (2^96+1)) [0] 2) = (all,all,all) := by decide +kernel
-- The largest that does not wrap.
example : (of [.num (W-6),.num 5,.op .add [0,1]] [] 2,of [.num (W-5),.num 5,.op .add [0,1]] [] 2) = ((W-1,W-1),all) := by decide +kernel
example : (of [.num (2^255),.num 1,.op .mul [0,1]] [] 2,of [.num (2^255),.num 2,.op .mul [0,1]] [] 2) = ((2^255,2^255),all) := by decide +kernel

-- A difference counts only where it cannot go below zero.
example : (of (two .sub (2^160)) [0] 3,of (two .sub (2^160-2)) [0] 3,of (two .sub 1) [0] 2) = ((1,2^160),all,all) := by decide +kernel

-- By zero a quotient and a remainder are zero, and no word is at most zero less one.
example : (of (two .div 3) [] 2,of (two .div 3) [0] 3,of (two .div 0) [] 2) = ((0,(W-1)/3),(0,3),(0,W-1)) := by decide +kernel
example : (of (two .mod 7) [] 2,of (two .mod 7) [0] 3,of (two .mod 0) [] 2) = ((0,6),(0,7),(0,0)) := by decide +kernel
-- A word below the modulus is its own remainder.
example : of [.num 5,.num 7,.op .mod [0,1]] [] 2 = (5,5) := by decide +kernel

example : (of (two .and 255) [] 2,of (two .and 255) [] 3,of (two .and (2^200)) [0] 2) = ((0,255),(0,255),(0,2^160-1)) := by decide +kernel

-- A shift takes its amount first. By 256 or more all bits are gone.
example : (of (two .shr 200) [] 3,of (two .shr 200) [] 2,of (two .shr 256) [] 3,of (two .shr (2^255)) [] 3) =
  ((0,2^56-1),(0,200),(0,0),(0,0)) := by decide +kernel
example : (of (two .shl 5) [0] 3,of (two .shl 96) [0] 3,of (two .shl 97) [0] 3,of (two .shl 256) [0] 3,of (two .shl 1) [0] 2) =
  ((0,32*(2^160-1)),(0,2^96*(2^160-1)),all,all,all) := by decide +kernel

-- A test is zero or one, and of any other operation nothing is known.
example : (of (two .lt 5) [] 2,of (two .eq 5) [] 2,of [.wvar 0,.op .iszero [0]] [] 1) = ((0,1),(0,1),(0,1)) := by decide +kernel
example : (of (two .xor 5) [0] 2,of (two .exp 1) [0] 2,of [.wvar 0,.op .not [0]] [0] 1) = (all,all,all) := by decide +kernel

/-! ### A power of two that holds a length

`2^(256 - clz x)` is more than `x` and no more than twice that. -/

private def power (n : Nat) : Nodes := [.wvar 0,.num n,.op .lt [0,1],.num 2,.op .mul [3,0],.op .clz [4],.num 256,.op .sub [6,5],.num 1,.op .shl [7,8]]

example : (of (power (2^64)) [2,0] 5,of (power (2^64)) [2,0] 7,of (power (2^64)) [2,0] 9) = ((191,256),(0,65),(1,2^65)) := by decide +kernel
-- 24 elements are fewer than 25, and 64 is the power of two above 48.
example : of (power 25) [2] 9 = (1,64) := by decide +kernel
-- Of any word it may be 2^256, which is zero.
example : of (power (2^64)) [] 9 = all := by decide +kernel
example : (of [.num 0,.op .clz [0]] [] 1,of [.num (W-1),.op .clz [0]] [] 1,of [.wvar 0,.op .clz [0]] [] 1) = ((256,256),(0,0),(0,256)) := by decide +kernel

/-! ### Tests

Nodes 2 and 3 are `x < 9` and `9 < x`, and 4 and 5 say that these are not so. -/

private def tests : Nodes := [.wvar 0,.num 9,.op .lt [0,1],.op .lt [1,0],.op .iszero [2],.op .iszero [3],
  .wvar 6,.op .lt [6,0],.op .iszero [7],.op .iszero [8]]

example : (of tests [2] 0,of tests [3] 0,of tests [4] 0,of tests [5] 0) = ((0,8),(10,W-1),(9,W-1),(0,9)) := by decide +kernel
example : of tests [2,4] 6 = all := by decide +kernel
-- Word 6 is below word 0, or word 0 is no more than word 6. With no depth the tests
-- of word 0 do not count.
example : (of tests [2,7] 6,of tests [2,7] 6 0,of tests [3,8] 6,of tests [2,8] 6) = ((0,7),(0,W-2),(10,W-1),all) := by decide +kernel
-- The zero of a zero is no test of this form.
example : of tests [2,9] 6 = all := by decide +kernel

/-! ### How deep it looks, and what a bound is for -/

private def deep : Nodes := [.num 1,.op .add [0,0],.op .add [1,1],.op .add [2,2]]

example : (of deep [] 3 3,of deep [] 3 2) = ((8,8),all) := by decide +kernel
-- An operand that is no node before this one says nothing.
example : (of [.num 1,.op .and [0,2],.num 3] [] 1,of [.op .and [0,0]] [] 0) = (all,all) := by decide +kernel

private def most (g : Nodes) (fs : List Nat) (n : Nat) : Nat := atMost (bare g) fs n

-- A bound that a test states stays as it was, and one past 2^160 is no bound.
example : (most (power (2^64)) [2,0] 0,most (power (2^64)) [2,0] 9,most (two .div 3) [0] 2,most (two .div 3) [] 2) =
  (2^64,2^65,(2^160-1)/3,W) := by decide +kernel

-- The checker takes the power of two of a length for the count of a loop, and not
-- that of any word, a sum that may wrap or a difference that may go below zero.
example : (few (bare (power (2^64))) [2,0] 9,few (bare (power (2^64))) [] 9,few (bare (two .add 5)) [] 2,few (bare (two .sub 1)) [0] 2) =
  (true,false,false,false) := by decide +kernel

/-- info: 'Tarn.Tx.DAG.bounds_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounds_ok

end Tarn.Tx.DAG
