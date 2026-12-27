/- Which way a JUMPI goes, from the code alone. A test of ISZERO(x) may be
   made on it or on `x`, and one of an EQ on the XOR of the two words. What
   is said of its two ways changes with that. -/
import Tarn.Tx.Generate

namespace Test.Tx.Fork
open Tarn.Tx.DAG Tarn.Kernel

-- 1 is the ISZERO of 0, 3 that of 2.
private def nodes : Nodes := [.wvar 0,.op .iszero [0],.wvar 1,.op .iszero [2]]
private def w : Witness := ⟨nodes,[0,1,2,3],nodes,[0,1,2,3],[],[]⟩

/-- JUMPI, two bytes and a JUMPDEST at 3, with `top` tested. -/
private def ways (top i : Nat) (code := [0x57,0x00,0x00,0x5b]) : Option (CState × CState) :=
  fork nodes w code ⟨0,[.lit 3,.is top,.lit 7],[]⟩ i

private def on := cut 1 [.lit 7]
private def off := cut 3 [.lit 7]

-- First where the word is not zero, then where it is.
example : ways 1 1 = some (off,on) := by decide +kernel
example : ways 0 0 = some (off,on) := by decide +kernel
-- The code tests `x` for ISZERO(x), and the ways change places.
example : ways 0 1 = some (on,off) := by decide +kernel
-- Not the other way round, and not for another word.
example : ways 1 0 = none ∧ ways 2 1 = none ∧ ways 0 3 = none ∧ ways 3 1 = none := by decide +kernel
-- Another instruction, and a jump to no JUMPDEST.
example : ways 0 1 [0x50,0x00,0x00,0x5b] = none ∧ ways 0 1 [0x57,0x00,0x00,0x00] = none := by decide +kernel

-- 2 is the EQ of the words 0 and 1, 3 their XOR, 4 that of 1 and 1, and 6
-- that of 1 and 0.
private def pair : Nodes := [.wvar 0,.wvar 1,.op .eq [0,1],.op .xor [0,1],.op .xor [1,1],.op .sub [0,1],.op .xor [1,0]]
private def test (top i : Nat) : Option (CState × CState) :=
  fork pair ⟨pair,[0,1,2,3,4,5,6],pair,[0,1,2,3,4,5,6],[],[]⟩ [0x57,0x00,0x00,0x5b] ⟨0,[.lit 3,.is top,.lit 7],[]⟩ i

-- The XOR is not zero just where the EQ is, so its ways change places.
example : test 2 2 = some (off,on) ∧ test 3 2 = some (on,off) := by decide +kernel
-- Not the XOR of other words, no other operation, and not an EQ for the XOR.
example : test 4 2 = none ∧ test 5 2 = none ∧ test 2 3 = none := by decide +kernel
/- Nor the XOR with its operands in the other order. It is the same word, but
   the rule compares them in place and has nothing to say of it. -/
example : test 6 2 = none := by decide +kernel

/- An EQ has a second node, 3, with the operands in the other order, and it is
   nearer to 4, the ISZERO of the first. A code that ends at the test of 4
   has to name the first. -/
private def twice : Nodes := [.wvar 0,.wvar 1,.op .eq [0,1],.op .eq [1,0],.op .iszero [2]]
private def named (focus : Nat) : Option (List Tag) := do
  let w : Witness := ⟨twice,[0,1,2,3,4],twice,[0,1,2,3,4],[],[]⟩
  return (← (span w [0x14,0x60,0x05,0x57,0x00,0x5b] ⟨0,[.is 0,.is 1],[]⟩ none (some focus)).toOption).2.tags

#guard named 4 == some [.lit 5,.is 2]
#guard named 3 == some [.lit 5,.is 3]

end Test.Tx.Fork
