import Adder.Export
import Mimc.Sponge

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["sponge"] => Adder.exportGraph Mimc.mimcSponge.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: sponge"
    return 1
  return 0
