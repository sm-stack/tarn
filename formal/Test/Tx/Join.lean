/- The search for the witness of a join in codes written by hand, for each
   place where the join can lie: after both arms or between them. What a
   source gives is in tests/join. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Generate

namespace Test.Tx.Join
open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

/-- `y = if x then 5 else 7`, and `y` is returned. -/
private def entry : DAG.Entry :=
  ⟨[.word 0,.num 5,.num 7,.wvar 3],.branch 0 (.alias 1 3 .pass) (.alias 2 3 .pass) (.finish [3])⟩
private def node (i : Nat) (tag : Tag) : Tarn.Kernel.Entry := .node ⟨i,tag,[]⟩
private def witness : Witness :=
  ⟨entry.nodes,List.range 4,entry.nodes,List.range 4,[node 0 (.word 0),node 1 (.lit 5),node 2 (.lit 7),node 3 (.is 3)],List.range 4⟩

/-- Whether the search finds spans and joins that the checker takes. -/
private def found (code : List Nat) : Bool :=
  match discover entry witness code 0 entry.body (cut 0 []) none with
  | .ok d => accepts entry witness (layout d.spans d.joins) code
  | .error _ => false

private def test (yes : Nat) := [0x5f,0x35,0x60,yes,0x57]
private def rest := [0x5b,0x5f,0x52,0x60,0x20,0x5f,0xf3]

-- The last arm falls into the join, or jumps back to it.
#guard found (test 10 ++ [0x60,7,0x60,14,0x56] ++ [0x5b,0x60,5,0x5b] ++ rest)
#guard found (test 17 ++ [0x60,7,0x60,10,0x56] ++ rest ++ [0x5b,0x60,5,0x60,10,0x56])
-- It goes to itself, or to the byte after the join.
#guard !found (test 17 ++ [0x60,7,0x60,10,0x56] ++ rest ++ [0x5b,0x60,5,0x60,17,0x56])
#guard !found (test 17 ++ [0x60,7,0x60,10,0x56] ++ rest ++ [0x5b,0x60,5,0x60,11,0x56])

end Test.Tx.Join

/-! ### What reads and links, with a join for each `if` and with none -/

namespace Test.Tx.Joined
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

storage! Kept {
  tick : I24,
  net : I128
}

/-- A signed word leaves both sides. -/
@[external "turn(bool)"]
def turn (back : Bool) : Tx Unit := do
  let net ← Kept.net.get
  let net ← if back then net.neg else pure net
  Kept.net.set net

/-- A loop from an argument, in a method that returns nothing. -/
@[external "walk(bool,int24)"]
def walk (back : Bool) (start : I24) : Tx Unit := do
  let mut tick := start
  for _ in [0:16] do
    if tick < 5 then break
    tick ← tick + (if back then .ofInt (-60) else 60 : I24)
  Kept.tick.set tick

tx_dispatch apart [Joined.turn, Joined.walk]
set_option tarn.joins 0 in
tx_dispatch met [Joined.turn, Joined.walk]

end Test.Tx.Joined
