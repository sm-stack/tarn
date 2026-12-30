/- Where the turns of loops in loops go, each changed in one place: of the
   runtime, or of the flow that the source was read as. The check of the
   method refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

/-! ### Jumps

`cut` has three loops with a way out each. The one of the outermost ends the
method. -/

private def refused := refuses tidied.nodes witness cuts code infos cutBlock cutInfo
private def stood := stands tidied.nodes witness cuts code infos cutBlock cutInfo

-- The innermost loop is left with seven more in `last`.
private def inner := [0x60,0x07,0x88,0x01,0x97,0x88,0x10,0x60,0xa5,0x57,0x60,0xf1,0x56]
-- The loop around it is left.
private def middle := [0x5b,0x60,0xd0,0x56]
-- The next turn of the innermost loop, after a write.
private def again := [0x60,0x03,0x55,0x60,0xea,0x56]

theorem original : (stood inner && stood middle && stood again) = true := by decide +kernel

/-- On to the next turn, out of the loop around it, and to the next turn there. -/
theorem rejectInner :
    (refused inner [0x60,0x07,0x88,0x01,0x97,0x88,0x10,0x60,0xa5,0x57,0x60,0xea,0x56] &&
     refused inner [0x60,0x07,0x88,0x01,0x97,0x88,0x10,0x60,0xa5,0x57,0x60,0xd0,0x56] &&
     refused inner [0x60,0x07,0x88,0x01,0x97,0x88,0x10,0x60,0xa5,0x57,0x60,0xc9,0x56]) = true := by decide +kernel
/-- On to the next turn, to where the loop inside ends, and to the next turn of
    the outermost loop. -/
theorem rejectMiddle :
    (refused middle [0x5b,0x60,0xc9,0x56] && refused middle [0x5b,0x60,0xf1,0x56] &&
     refused middle [0x5b,0x60,0x5e,0x56]) = true := by decide +kernel
/-- Out of the loop after one turn. -/
theorem rejectAgain : refused again [0x60,0x03,0x55,0x60,0xf1,0x56] = true := by decide +kernel

/-! ### What the graph says of a turn -/

/-- `p` with `f` done to each head and to the end of each turn. -/
private def changed (head : Head → Head) (next : List Nat → List Nat → Flow) : Flow → Flow
  | .loop h a p => .loop (head h) (changed head next a) (changed head next p)
  | .choose i a b => .choose i (changed head next a) (changed head next b)
  | .require i d p => .require i d (changed head next p)
  | .write t x y p => .write t x y (changed head next p)
  | .read q j p => .read q j (changed head next p)
  | .next js ys => next js ys
  | p => p

private def holds (head : Head → Head) (next : List Nat → List Nat → Flow) (b : Block) (i : Info) : Bool :=
  blockHolds tidied.nodes witness cuts code infos {b with body := changed head next b.body} i

private def either (head : Head → Head) (next : List Nat → List Nat → Flow) : Bool :=
  holds head next upToBlock upToInfo || holds head next cutBlock cutInfo

/-- The words that say whether a turn leaves. -/
private def flags : Flow → List Nat
  | .loop h a p => h.flag.toList ++ flags a ++ flags p
  | .choose _ a b => flags a ++ flags b
  | .require _ _ p | .write _ _ _ p | .read _ _ p => flags p
  | _ => []

private def node (n : Nat) := tidied.nodes.idxOf (.num n)

/-- The turns that say `a` say `b`. -/
private def says (a b : Nat) (js ys : List Nat) : Flow := .next js <| match js,ys with
  | j::_,y::ys => cond ((flags upToBlock.body ++ flags cutBlock.body).contains j && isNum (bare tidied.nodes) y a) (node b) y :: ys
  | _,_ => ys

theorem originalFlow : (holds id .next upToBlock upToInfo && holds id .next cutBlock cutInfo &&
    holds id (says 0 0) cutBlock cutInfo && holds id (says 1 1) cutBlock cutInfo) = true := by decide +kernel

/-- A turn that leaves says that it does not, and one that does not that it does. -/
theorem rejectFlag : (either id (says 1 0) || either id (says 0 1)) = false := by decide +kernel
/-- The head of a loop says of no turn that it leaves, or that one does where
    none can. -/
theorem rejectHead : (either (fun h => {h with quits := false}) .next || either (fun h => {h with quits := true}) .next) = false := by
  decide +kernel
/-- The words that a turn ends with change places, or are one less or one more. -/
theorem rejectCarried :
    (either id (fun js ys => .next js ys.reverse) || either id (fun js ys => .next js ys.dropLast) ||
     either id (fun js ys => .next js (ys ++ ys.take 1))) = false := by decide +kernel
/-- The end of a turn names the words of another loop. -/
theorem rejectOther : either id (fun js ys => .next (js.map (· + 1)) ys) = false := by decide +kernel

/-- What lies on the stack after the search of `at_` is from before it, or the
    search carries it. The time that a turn read is neither. -/
theorem rejectKept :
    let after (j : Nat) := unbound witness [196,197,198] [216] ⟨0,[.is (witness.atN j)],[]⟩
    (after 189 && after 197 && !after 216) = true := by decide +kernel

end Verified
