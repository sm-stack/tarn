import Probe

open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Tarn.Tx.Procedure.ArrayCall.Local
namespace Probe

theorem badReturn : ({one with back := 12} : Site).valid outer (code.set 7 12) 0 5 4 first = false := by decide +kernel

end Probe
