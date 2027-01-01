/- What the checker works out of the least and the most that a word can be, on
   small graphs. tests/counts has loops that need it. -/
import Tarn.Tx.Buffer
import Tarn.Tx.Stride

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

-- A test is zero or one. XOR keeps the larger bit width.
example : (of (two .lt 5) [] 2,of (two .eq 5) [] 2,of [.wvar 0,.op .iszero [0]] [] 1) = ((0,1),(0,1),(0,1)) := by decide +kernel
example : (of (two .xor 5) [0] 2,of (two .exp 1) [0] 2,of [.wvar 0,.op .not [0]] [0] 1) = ((0,2^160-1),all,all) := by decide +kernel

-- Four words per record. The previous record is one or eight records
-- back. Selecting three instead of one could wrap at the second record.
private def indexBy (delta : Nat) : Nodes :=
  [.wvar 0,.num 62,.op .lt [0,1],.num 2,.op .add [0,3],.num 8,.op .lt [4,5],.num delta,
   .op .mul [6,7],.num 8,.op .xor [9,8],.op .sub [4,10],.num 4,.op .mul [12,11],.num 3,.op .add [13,14]]
example : (bounds (bare (indexBy 9)) [2] 8 15).hi = 255 := by decide +kernel
example : (bounds (bare (indexBy 11)) [2] 8 15).hi = W-1 := by decide +kernel

-- The loop filled 256 cells. A pair of three-bit digits selects the
-- record and only the first four offsets fit, even with a masked digit.
private def windowAt (offset : Nat) : Nodes :=
  [.wvar 0,.num 256,.op .lt [0,1],.op .iszero [2],.wvar 4,.wvar 5,.num 1,.num 6,
   .op .eq [4,5],.op .mul [8,7],.op .xor [6,9],.op .and [4,10],.op .and [5,10],
   .num 8,.op .mul [13,11],.op .add [14,12],.op .mul [8,15],.num 4,.op .mul [17,16],
   .num offset,.op .add [18,19]]

example : isBelow (bare (windowAt 3)) [3] 20 0 = true ∧
    isBelow (bare (windowAt 4)) [3] 20 0 = false ∧
    isBelow (bare (windowAt 3)) [] 20 0 = false := by decide +kernel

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
-- Word 6 is below word 0, or word 0 is no more than word 6. Tests take no depth.
example : (of tests [2,7] 6,of tests [2,7] 6 0,of tests [3,8] 6,of tests [2,8] 6) = ((0,7),(0,7),(10,W-1),all) := by decide +kernel
-- The zero of a zero is no test of this form.
example : of tests [2,9] 6 = all := by decide +kernel

/-! ### Chains of tests

Words 1 and 2 are any and word 4 is word 0 below 2^32. Nodes 6, 8 and 10 say
`1 ≤ 4`, `1 ≤ 2` and `2 ≤ 1`, node 11 `2 < 4` and node 12 `4 < 1`. Node 14 is a third
of word 1 or less. -/

private def chain : Nodes := [.wvar 0,.wvar 1,.wvar 2,.num (2^32-1),.op .and [0,3],
  .op .lt [4,1],.op .iszero [5],.op .lt [2,1],.op .iszero [7],.op .lt [1,2],.op .iszero [9],
  .op .lt [2,4],.op .lt [4,1],.num 3,.op .div [1,13]]

-- The bound comes from how the other word is made, whichever way the test is written.
example : (of chain [6] 1,of chain [11] 2) = ((0,2^32-1),(0,2^32-2)) := by decide +kernel
-- Over a word between them, in either order of the tests, and through an operand.
example : (of chain [8,11] 1,of chain [11,8] 1,of chain [8,11] 14) = ((0,2^32-2),(0,2^32-2),(0,(2^32-2)/3)) := by decide +kernel
-- With no test, one from below, one against a word of which nothing is known and
-- half of a chain.
example : (of chain [] 1,(of chain [12] 1).2,of chain [8] 1,of chain [11] 1) = (all,W-1,all,all) := by decide +kernel
-- Words that are no more than each other are equal. A circle ends, and what bounds
-- one of them bounds both.
example : (of chain [8,10] 1,of chain [8,10,11] 1,of chain [8,10,6] 2) = (all,(0,2^32-2),(0,2^32-1)) := by decide +kernel
-- Tests that cannot all hold: `2 < 4`, `4 < 1` and `1 ≤ 2`. The rounds end there too.
example : (of chain [11,12,8] 1).2 < 2^32 := by decide +kernel

/-- Words 0 to `n`, each below the next one, and the last below 2^32. -/
private def long (n : Nat) : Nodes := (List.range (n+1)).map .wvar ++ [.num (2^32)] ++
  (List.range (n+1)).map fun i => .op .lt [i,i+1]
-- The chain may be longer than the depth, whatever order the tests come in.
example : (of (long 20) ((List.range 21).map (· + 22)) 0,of (long 20) ((List.range 21).map (42 - ·)) 0 0) =
  ((0,2^32-21),(0,2^32-21)) := by decide +kernel

/-! Tests that a sum does not wrap. Each compares word 0 with one that is made from
it, so there is a way from word 0 back to itself for each of them. Word 3 is
word 1 below 2^32 and node 5 says `0 ≤ 3`. Node `9+4*i` says that word 0 is no
more than its sum with word `6+4*i`, which is node `7+4*i`. -/

private def sums (n : Nat) : Nodes := [.wvar 0,.wvar 1,.num (2^32-1),.op .and [1,2],.op .lt [3,0],.op .iszero [4]] ++
  (List.range n).flatMap fun i => [.wvar (i+2),.op .add [0,6+4*i],.op .lt [7+4*i,0],.op .iszero [8+4*i]]
private def noWrap (n : Nat) : List Nat := (List.range n).map fun i => 9+4*i

-- A table has each word once, so more depth costs no more than as much again for
-- each step. With each way followed on its own, ten tests would take ten times as
-- long for each step, and there are eight.
example : (of (sums 10) (5::noWrap 10) 0,of (sums 10) (noWrap 10++[5]) 0) = ((0,2^32-1),(0,2^32-1)) := by decide +kernel
example : of (sums 20) (5::noWrap 20) 0 = (0,2^32-1) := by decide +kernel
-- They bound nothing by themselves, and the sums can be any word.
example : (of (sums 10) (noWrap 10) 0,of (sums 10) (5::noWrap 10) 7) = (all,all) := by decide +kernel
-- A list of words has none twice.
example : Bounds.add [1,2,1,3] [2] = [3,1,2] := by decide +kernel

-- On a path whose tests cannot all hold the least can be above the most. No power
-- of such a word is worked out.
example : (Bounds.two .shl ⟨2^200,3⟩ ⟨1,2⟩).hi = 16 ∧ (Bounds.two .shl ⟨2^200,3⟩ ⟨1,2⟩).lo = 2^256 := by decide +kernel
#guard (Bounds.two .shl ⟨2^200,3⟩ ⟨1,2⟩).lo == 2^256

/-! The tests that a path keeps before a list is open. -/

private def before (g : Nodes) (yes : Bool) (x : Nat) : List Nat := learn (bare g) 16 yes x []
example : (before chain true 6,before chain true 11,before chain false 5) = ([6],[11],[]) := by decide +kernel
-- The test came out the other way, or is not of two words.
example : (before chain false 6,before chain false 11,before tests true 3) = ([5],[],[]) := by decide +kernel
-- It is gone once a word that it may read has another value.
example : (kept chain [1] (before chain true 6),kept chain [20] (before chain true 6)) = ([],[6]) := by decide +kernel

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
-- Nor a word that no test ties to a small one, or only the wrong way around.
example : (few (bare chain) (before chain true 6) 1,few (bare chain) [] 1,few (bare chain) (before chain true 12) 1) =
  (true,false,false) := by decide +kernel

-- A count rounded up after subtracting padding. The two copies of the
-- unpadded length are equal by their structure. Neither an insufficient
-- addend nor a non-Boolean multiplier justifies the bound.
private def paddedCount (bias bit : Nat) : Nodes :=
  [.wvar 0,.num 63,.op .and [0,1],.num 2,.op .sub [2,3],.op .and [0,1],
   .op .xor [5,4],.num bit,.op .mul [7,6],.op .xor [2,8],.num bias,
   .op .add [9,10],.num 3,.op .div [11,12]]

example : (most (paddedCount 2 1) [] 13,most (paddedCount 1 1) [] 13,most (paddedCount 2 2) [] 13) =
    (65,W,W) := by decide +kernel

/-- info: 'Tarn.Tx.DAG.Bounds.rounded_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bounds.rounded_ok

/-- info: 'Tarn.Tx.DAG.bounds_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounds_ok

-- place - gap*k stays inside the outer length only if the difference is safe.
private def holes : Nodes :=
  [.wvar 0,.wvar 1,.wvar 2,.wvar 3,.op .mul [2,3],.op .sub [1,4],
   .op .lt [1,0],.op .lt [1,4],.op .iszero [7],.num 16,.op .mod [2,9],
   .op .lt [4,1],.op .lt [0,1],.op .iszero [12],.num 0,.op .lt [14,4]]

example : isBelow (bare holes) [6,8] 5 0 = true ∧ isBelow (bare holes) [6] 5 0 = false ∧
    isBelow (bare holes) [8] 5 0 = false := by decide +kernel
example : isBelow (bare holes) [] 10 9 = true ∧ isBelow (bare holes) [6,11] 4 0 = true ∧
    isBelow (bare holes) [8,13,15] 5 0 = true ∧ isBelow (bare holes) [8,13] 5 0 = false := by decide +kernel

-- The guard covers the reversed index even when the inner length varies.
-- At the largest length the last record ends exactly at the buffer limit.
private def records : Nodes :=
  [.wvar 0,.num 8,.op .lt [0,1],.num 1,.op .add [0,3],.wvar 5,.op .lt [5,4],
   .op .sub [4,3],.op .sub [7,5],.num 3,.op .mul [9,8],.num 5,.op .add [11,10],
   .num 27,.num 26]

example : isBelow (bare records) [2,6] 12 13 = true ∧
    isBelow (bare records) [2,6] 12 14 = false ∧
    isBelow (bare records) [2] 12 13 = false ∧
    isBelow (bare records) [6] 12 13 = false := by decide +kernel

/-- info: 'Tarn.Tx.DAG.belowReverse_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms belowReverse_ok

private def strideGraph : Nodes := [.num 64,.num 2,.num 3,.num (W-64),.word 4,.op .lt [4,2]]

-- From 64 backwards, two words end at zero. Three would wrap.
-- From W-64 forwards, even an unused endpoint at W would wrap.
example : (Stride.mk true 32).fits (bare strideGraph) [] 0 1 = true ∧
    (Stride.mk true 32).fits (bare strideGraph) [] 0 2 = false ∧
    (Stride.mk false 32).fits (bare strideGraph) [] 3 1 = false := by decide +kernel

example : (Stride.mk false 32).fits (bare strideGraph) [5] 0 4 = true ∧
    (Stride.mk false 32).fits (bare strideGraph) [] 0 4 = false ∧
    (Stride.mk false 0).fits (bare strideGraph) [5] 0 4 = false := by decide +kernel

/-- info: 'Tarn.Tx.DAG.Stride.step_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Stride.step_ok

end Tarn.Tx.DAG
