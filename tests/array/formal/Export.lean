import Adder.Export
import Arr.Functions

/-- `lake env lean --run Export.lean <kernel>` prints the kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["sort-unique"] => Adder.exportArrays Arr.sortUnique.kernel
  | ["layer"] => Adder.exportArrays Arr.layer.kernel
  | ["batch-inv"] => Adder.exportArrays Arr.batchInv.kernel
  | ["run-max"] => Adder.exportArrays Arr.runMax.kernel
  | ["pack-runs"] => Adder.exportArrays Arr.packRuns.kernel
  | ["window"] => Adder.exportArrays Arr.window.kernel
  | _ =>
    IO.eprintln "usage: sort-unique | layer | batch-inv | run-max | pack-runs | window"
    return 1
  return 0
