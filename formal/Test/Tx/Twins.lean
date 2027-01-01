/- Two nodes for one sum, one with its terms turned around, and a span that ends
   with it. The generator takes the node that what follows reads. A contract
   where that decides is tests/names: `brief` and `itemSeen` add 100 to a word
   from either side. -/
import Tarn.Tx.Generate

namespace Test.Tx.Twins
open Tarn Tarn.Tx.DAG Tarn.Kernel

-- An ABI check can discard the value of an unrestricted field. Its
-- source read still needs a fact, even when only the offset was lowered.
#guard (propose [.num 4, .read 0] "U 4\nread 0" "U 4" "0 lit 4 |").isOk

/-- The first word of the calldata, 100, and their sum both ways round. -/
private def nodes : Witness := ⟨[.word 0,.num 100,.op .add [0,1],.op .add [1,0]],[],[],[],[],[]⟩

/-- PUSH1 100, PUSH0, CALLDATALOAD, ADD. -/
private def code : List Nat := [0x60,100,0x5f,0x35,0x01]

/-- The stack where the span ends, if what follows takes the nodes `ids`. -/
private def ends (ids : List Nat) : Option (List Tag) :=
  (span nodes code ⟨0,[],[]⟩ (some code.length) (takes := fun t => t.pc == code.length && ids.any (t.tags == [.is ·]))).toOption.map (·.2.tags)

#guard ends [2] == some [.is 2]
#guard ends [3] == some [.is 3]
#guard ends [2,3] == some [.is 2]
-- Where neither will do, the end is the one that it was without the question.
#guard ends [] == some [.is 2]

-- PUSH1 4, CALLDATALOAD, DUP1, ADD, PUSH1 4, CALLDATALOAD, ADD.
-- The first sum uses the literal word twice. The second needs the read ID.
private def reads (off : Nat) : Option (List Nat × List Tag) := do
  let w : Witness := ⟨[.word 4,.num off,.read 1,.op .add [0,0],.op .add [3,2]],[],[],[],[],[]⟩
  let bytes := [0x60,4,0x35,0x80,0x01,0x60,4,0x35,0x01]
  let (b,t) ← (span w bytes ⟨0,[],[]⟩ none).toOption
  return (b.witness,t.tags)

#guard reads 4 == some ([3,2,4],[.is 4])
#guard reads 36 == none

-- PUSH1 4, CALLDATALOAD, PUSH1 4, CALLDATALOAD, SUB. Naming only the
-- second load suggests [2,3], but replay consumes 2 at the first load.
-- The other operand order is the one that replays.
private def difference : Option (List Nat × List Tag) := do
  let w : Witness := ⟨[.word 4,.num 4,.read 1,.op .sub [2,0],.op .sub [0,2]],[],[],[],[],[]⟩
  let bytes := [0x60,4,0x35,0x60,4,0x35,0x03]
  let (b,t) ← (span w bytes ⟨0,[],[]⟩ none).toOption
  return (b.witness,t.tags)

#guard difference == some ([2,4],[.is 4])

end Test.Tx.Twins
