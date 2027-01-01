import Probe

open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Tarn.Tx.Procedure.ArrayCall.Local
namespace Probe

-- The altered exit still returns to the link, but substitutes n for quiet.
theorem badQuiet : check child
    (code.take 41 ++ [0x50,0x90,0x50,0x90,0x91,0x50] ++ code.drop 47) = false := by decide +kernel

end Probe
