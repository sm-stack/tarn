import Adder.Export
import Starknet.Columns

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["pedersen-x"] => Adder.exportGraph Starknet.pedersenPointsX.kernel
  | ["column"] => Adder.exportContract Starknet.column
  | _ =>
    IO.eprintln "usage: <kernel>, one of: pedersen-x, column"
    return 1
  return 0
