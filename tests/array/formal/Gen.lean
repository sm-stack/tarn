import Adder.GenArr
import Arr.Kernels

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "sort-unique" :: rest => Adder.Kernel.GenArr.main Arr.sortUniqueK "Arr.sortUniqueK" ["Arr.Kernels"] rest
  | "layer" :: rest => Adder.Kernel.GenArr.main Arr.layerK "Arr.layerK" ["Arr.Kernels"] rest
  | "batch-inv" :: rest => Adder.Kernel.GenArr.main Arr.batchInvK "Arr.batchInvK" ["Arr.Kernels"] rest
  | "run-max" :: rest => Adder.Kernel.GenArr.main Arr.runMaxK "Arr.runMaxK" ["Arr.Kernels"] rest
  | "sort-read" :: rest => Adder.Kernel.GenArr.main Arr.sortReadK "Arr.sortReadK" ["Arr.Kernels"] rest
  | "run-max-read" :: rest => Adder.Kernel.GenArr.main Arr.runMaxReadK "Arr.runMaxReadK" ["Arr.Kernels"] rest
  | _ => do
    IO.eprintln "usage: sort-unique | layer | batch-inv | run-max | sort-read | run-max-read, then the generator's arguments"
    return 1
