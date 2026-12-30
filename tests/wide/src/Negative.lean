import Tarn
/- What the checks that `tx_segments` splits refuse, and the tables whose
   blocks it cannot name. The original passes each check that refuses the change. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified

/-! ### The tries written out -/

private def moved (x : DAG.Graph) : DAG.Graph := {x with nodes := x.nodes.put 9 1 (.num 7)}

/-- Another node at one place, and a node fewer. -/
theorem rejectTidyNode :
    (({tidyMatch with a := {tidyMatch.a with graph := tidyMatch.a.graph.put 9 1 (.num 7)}} : Match).fits fused tidied ||
      ({tidyMatch with b := {tidyMatch.b with nodes := tidyMatch.b.nodes-1}} : Match).fits fused tidied) = false := by
  decide +kernel
theorem rejectGraphs :
    (Kernel.graphOk tidied.nodes (moved tries.src).nodes tries.src.size ||
      Kernel.graphOk witness.mid (moved tries.mid).nodes tries.mid.size ||
      Kernel.graphOk witness.low (moved tries.low).nodes tries.low.size) = false := by decide +kernel
/-- Without the entries that the pairs and the facts go by. -/
theorem rejectFacts : Stretch.facts.ok {tries with facts := .nil} witness 0 8 = false := by decide +kernel
theorem rejectPairs : (Stretch.pairs 8).ok {tries with facts := .nil} witness 0 8 = false := by decide +kernel
theorem rejectRewrite : Stretch.rewrite.ok {tries with rewrite := .nil} witness 0 64 = false := by decide +kernel

/-! ### An arm at a time -/

private noncomputable def arm (m : Match) (b : Entry) (i : Nat) : Bool := (m.arms tidy fused b).getD i false

/-- The table with its third arm in the place of the second too. -/
private def swapped : Flow → Flow
  | .choose i p (.choose j _ (.choose k q r)) => .choose i p (.choose j q (.choose k q r))
  | p => p

theorem rejectOtherArm :
    (arm tidyMatch tidied 1 && !arm tidyMatch {tidied with body := swapped tidied.body} 1) = true := by decide +kernel
/-- Only that arm: the one before it is as it was. -/
theorem keepOtherArms : arm tidyMatch {tidied with body := swapped tidied.body} 0 = true := by decide +kernel
theorem rejectPlaces : arm {tidyMatch with to := .nil} tidied 1 = false := by decide +kernel

end Verified

/-! ### Names

A method with a call has two blocks inside it, `pay1` and `pay2`. A method that
is called `pay1` too leaves them without a name, and so does an entry with no
table. Each is refused before anything is proved of the code. The witness has
its own name here, since that of `Verified` comes with an order for the table
of 32 methods. -/

namespace Twice

def witness := Verified.witness

def pay (dst : Address) : Tx U256 := tarn_do
  let r ← Tx.call dst.val 0 50000 []
  succeed r
  return 0

def pay1 : View U256 := Guild.quota.get

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
contract table [pay1 "other()(uint256)", pay "pay(address)(uint256)"]

namespace Other
def pay1 : View U256 := Guild.delay.get
end Other

/- Two handlers of one name are read, and each has its theorems. -/
contract both [pay1 "other()(uint256)", Other.pay1 "other()(uint256)"]
example : both = both.read.run := both.stdCore
example := both.link.pay1_1
example := both.pay1.same_1

/-- error: two blocks of Twice.table would be pay1, name the blocks: `states [..]` -/
#guard_msgs in tx_segments table Verified.code witness Verified.cuts Verified.states

end Twice

namespace Alone

def witness := Verified.witness

def entry : Tx (List Nat) := tarn_do
  let r ← Tx.call 1 0 50000 []
  succeed r
  return [0]

plain_kernel entry

/-- error: Alone.entry has no table of methods to name its arms by, name the blocks: `states [..]` -/
#guard_msgs in tx_segments entry Verified.code witness Verified.cuts Verified.states

end Alone

/-! An order is for the table that the build made it for. `Twice.table` has two
methods. The order for the 32 asks for numbers 0 and 5 in its first leaf, `supply`
and `approve`. -/
namespace Another

/-- error: the order of Twice.table: no method 5 -/
#guard_msgs in tx_segments Twice.table Verified.code Verified.witness Verified.cuts Verified.states

end Another
