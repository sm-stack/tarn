import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG
namespace Verified
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- Recheck the child in isolation so the refusal cannot come from the
-- different deployment address of the changed runtime.
private noncomputable def validCopy (bytes : List Nat) :=
  let r := interval0.site
  let m := r.names.move
  Procedure.ArrayCall.check r.nodes r.words r.layout bytes r.home r.count
    (m program.entry.window.top) r.start r.done_ (program.before0.cut.body.map m)
    ((r.params.map m).map r.words.atN)

theorem childByte :
    (match patch runtime0 0 [0x93,0x92,0x91,0x51] [0x93,0x92,0x91,0x52] with
    | some changed => !validCopy changed
    | none => false) = true := by decide +kernel
end Verified
