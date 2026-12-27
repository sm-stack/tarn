/- An entry whose method goes on to the fallback after its bytes. `asked_same`
   does not take it for the source, where the original passes. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified
noncomputable section

private def ordered (b : DAG.Entry) : Bool :=
  orders askedMatch askedTables askedMoves0 Ends.dispatch.read b

example : ordered asked = true := by decide +kernel

/-- `p` with `f` done to who takes bytes and to what follows. -/
private def after (f : Out → Flow → Out × Flow) : Flow → Flow
  | .choose i a b => .choose i (after f a) (after f b)
  | .branch i a b p => .branch i (after f a) (after f b) p
  | .method p => .method (after f p)
  | .require i d p => .require i d (after f p)
  | .read q j p => .read q j (after f p)
  | .built b i s l o p => .built b i s l (f o p).1 (f o p).2
  | p => p

private def refused (f : Out → Flow → Out × Flow) : Bool :=
  let b : DAG.Entry := ⟨asked.nodes,after f asked.body⟩
  !decide (b.body = asked.body) && !ordered b

-- The log of `tell`, and then the fallback in place of the end.
theorem rejectLogGoesOn : refused (fun | .log ts,_ => (.log ts,.pass) | o,p => (o,p)) = true := by decide +kernel
-- The bytes of `echo` in a revert, and those of `refuse` returned.
theorem rejectReverts : refused (fun | .ret,p => (.revert,p) | o,p => (o,p)) = true := by decide +kernel
theorem rejectReturns : refused (fun | .revert,p => (.ret,p) | o,p => (o,p)) = true := by decide +kernel

end
end Verified
