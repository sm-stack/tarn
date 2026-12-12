import Adder.Export
import Arr.Functions
import Arr.Rom
import Arr.Nested

/-- `lake env lean --run Export.lean <kernel>` prints the kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["sort-unique"] => Adder.exportArrays Arr.sortUnique.kernel
  | ["layer"] => Adder.exportArrays Arr.layer.kernel
  | ["batch-inv"] => Adder.exportArrays Arr.batchInv.kernel
  | ["run-max"] => Adder.exportArrays Arr.runMax.kernel
  | ["pack-runs"] => Adder.exportArrays Arr.packRuns.kernel
  | ["window"] => Adder.exportArrays Arr.window.kernel
  | ["tariff"] => Adder.exportArrays Arr.tariff.kernel
  | ["score"] => Adder.exportArrays Arr.score.kernel
  | ["distribute"] => Adder.exportArrays Arr.distribute.kernel
  | ["scan-rows"] => Adder.exportArrays Arr.scanRows.kernel
  | _ =>
    IO.eprintln "usage: sort-unique | layer | batch-inv | run-max | pack-runs | window | tariff | score | distribute | scan-rows"
    return 1
  return 0
