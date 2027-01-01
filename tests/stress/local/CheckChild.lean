import Probe

open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Tarn.Tx.Procedure.ArrayCall.Local
namespace Probe

theorem childOk : check child code = true := by decide +kernel

end Probe
