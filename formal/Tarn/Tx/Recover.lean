/- What a source says of ecrecover, precompile 1. The step that runs it and
   its proof are in RecoverProof. -/
import Tarn.Tx.Run

namespace Tarn.Tx

/-- The word ecrecover leaves, zero for an invalid signature. A failed call
    reverts. -/
def recover (h v r s : Nat) : Tx Nat := fun cd own =>
  match precompileWord cd.toCall .ecRecover ([h,v,r,s].flatMap wordBytes) with
  | none => .reverts []
  | some w => .pure w own

end Tarn.Tx
