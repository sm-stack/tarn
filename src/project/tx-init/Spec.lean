import Main
import Tarn.Tx.Spec.Auto

open Tarn.Tx

theorem count_value : Tx.RefinesTotal .any (fun _ _ => True) (liftM count)
    (fun _ s => Counter.value.field.value s) := by
  tarn_spec
