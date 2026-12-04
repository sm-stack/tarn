import Adder.Export
import Calldata.Build
import Calldata.Sum
import Calldata.Horner
import Calldata.Peek

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["sum-build"] => Adder.exportGraph Calldata.sumBuild
  | ["sum"] => Adder.exportGraph Calldata.sum.kernel
  | ["sum-checked"] => Adder.exportGraph Calldata.sumChecked.kernel
  | ["horner"] => Adder.exportGraph Calldata.horner.kernel
  | ["horner-checked"] => Adder.exportGraph Calldata.hornerChecked.kernel
  | ["peek"] => Adder.exportGraph Calldata.peek.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: sum-build, sum, sum-checked, horner, horner-checked, peek"
    return 1
  return 0
