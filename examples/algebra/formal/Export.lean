import Adder.Export
import Algebra.Plain

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["plain"] => Adder.exportGraph Algebra.plain
  | _ =>
    IO.eprintln "usage: <kernel>, one of: plain"
    return 1
  return 0
