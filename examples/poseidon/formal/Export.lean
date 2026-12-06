import Adder.Export
import Poseidon.T3

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["t3"] => Adder.exportGraph Poseidon.poseidonT3.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: t3"
    return 1
  return 0
