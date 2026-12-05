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
  | ["sum-by4"] => Adder.exportGraph Calldata.sum.by4.kernel
  | ["sum-checked"] => Adder.exportGraph Calldata.sumChecked.kernel
  | ["sum-checked-by4"] => Adder.exportGraph Calldata.sumChecked.by4.kernel
  | ["horner"] => Adder.exportGraph Calldata.horner.kernel
  | ["horner-by4"] => Adder.exportGraph Calldata.horner.by4.kernel
  | ["horner-checked"] => Adder.exportGraph Calldata.hornerChecked.kernel
  | ["horner-checked-by4"] => Adder.exportGraph Calldata.hornerChecked.by4.kernel
  | ["peek"] => Adder.exportGraph Calldata.peek.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: sum-build, sum, sum-checked, horner, horner-checked, peek"
    return 1
  return 0
