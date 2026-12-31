/- The check of the loop asks that each node of the contract is a word. The
   hash of packed parts in the other method is one, and a node that may be
   none is refused. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

set_option maxRecDepth 16000

namespace Verified

private def holds (more : List Node) : Bool := blockHolds (tidied.nodes ++ more) witness cuts code infos crossBlock crossInfo

/-- A hash of parts is among the nodes, and the block of the loop is taken. -/
theorem hashBeside : (tidied.nodes.any (· matches .hash ..) && holds [] && holds [.hash [0,1] [(0,52)]]) = true := by
  decide +kernel
/-- One more node, which the code never reads: a constant of the modulus. -/
theorem rejectNoWord : holds [.const 5] = false := by decide +kernel

end Verified
