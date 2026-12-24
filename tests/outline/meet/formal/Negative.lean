/- Joins inside shared code. A JUMP there that is taken for one that leaves
   the body, that goes to another place or that lands on no JUMPDEST is
   refused by every method that runs through it, and by no other. So is an
   arm that leaves another word at the join. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

/-- The methods that run through the body of `authorized` and of `trusted`. -/
private def authorized : List (Block × Info) := [(keepBlock,keepInfo),(moreBlock,moreInfo),(lessBlock,lessInfo),(moveBlock,moveInfo),(timesBlock,timesInfo),(partsBlock,partsInfo)]
private def trusted : List (Block × Info) := [(scaleBlock,scaleInfo),(splitBlock,splitInfo)]
/-- These two have the helper in place, in another order. -/
private def neither : List (Block × Info) := [(restBlock,restInfo),(gainBlock,gainInfo)]

private def accepts (l : Layout) (bs : List Nat) (a : Block × Info) : Bool :=
  blockHolds tidied.nodes witness l bs infos a.1 a.2

/-- The first `old` in the code replaced: all of `users` refuse it, and all the
    rest, whose bytes are as they were, still hold. -/
private def rejected (users others : List (Block × Info)) (old new : List Nat) : Bool :=
  match patch code 0 old new with
  | some bs => users.all (fun a => !accepts cuts bs a) && (others ++ neither).all (accepts cuts bs)
  | none => false

theorem original : ((authorized ++ trusted ++ neither).all (accepts cuts code)) = true := by decide +kernel

/-! ### The JUMP to the join -/

private def put (pc n : Nat) : Layout := {cuts with sites := cuts.sites.put (pc+1) pc n}
private def hop (pc n : Nat) (users others : List (Block × Info)) : Bool :=
  cuts.sites.get pc == some n && users.all (accepts (put pc n) code) &&
    users.all (fun a => !accepts (put pc 0) code a) && (others ++ neither).all (accepts (put pc 0) code)

/-- With no word above the return address it is one that leaves the body. -/
theorem rejectHop : (hop 0x2aa 2 authorized trusted && hop 0x2fd 3 trusted authorized) = true := by decide +kernel

/-- PUSH2 join, JUMP: to where the other arm starts. -/
theorem rejectTarget : (rejected authorized trusted [0x61,0x02,0xaf,0x56] [0x61,0x02,0xab,0x56] &&
    rejected trusted authorized [0x61,0x03,0x04,0x56] [0x61,0x02,0xfe,0x56]) = true := by decide +kernel

/-! ### What is there -/

/-- The hash at the join of `authorized`, up to the JUMP out of the body. -/
private def last := [0x5f,0x52,0x60,0x02,0x60,0x20,0x52,0x60,0x40,0x5f,0x20,0x90,0x56]
/-- The start of the join of `trusted`, up to where it goes if the word is 1.
    `gain` has the same instructions, and goes elsewhere. -/
private def tested := [0x90,0x61,0x03,0x32]
/-- The join starts with a byte that is no JUMPDEST. -/
theorem rejectJoin : (rejected authorized trusted (0x5b::last) (0x58::last) &&
    rejected trusted authorized ([0x50,0x50,0x5b] ++ tested) ([0x50,0x50,0x58] ++ tested)) = true := by decide +kernel

/-- PUSH1 1, SWAP3: the owner itself is not trusted. -/
theorem rejectWord : rejected trusted authorized ([0x60,0x01,0x92,0x50,0x50,0x5b] ++ tested)
    ([0x60,0x00,0x92,0x50,0x50,0x5b] ++ tested) = true := by
  decide +kernel

end Verified
