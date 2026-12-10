import Adder.Export
import Arr.Kernels

/-- `lake env lean --run Export.lean <kernel>` prints the kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["sort-unique"] => Adder.exportArrays Arr.sortUniqueK
  | ["layer"] => Adder.exportArrays Arr.layerK
  | ["batch-inv"] => Adder.exportArrays Arr.batchInvK
  | ["run-max"] => Adder.exportArrays Arr.runMaxK
  | ["sort-read"] => Adder.exportArrays Arr.sortReadK
  | ["run-max-read"] => Adder.exportArrays Arr.runMaxReadK
  | _ =>
    IO.eprintln "usage: sort-unique | layer | batch-inv | run-max | sort-read | run-max-read"
    return 1
  return 0
