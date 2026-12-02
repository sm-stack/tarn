import Adder.Export
import Control.Pick

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["pick"] => Adder.exportGraph Control.pick
  | _ =>
    IO.eprintln "usage: <kernel>, one of: pick"
    return 1
  return 0
