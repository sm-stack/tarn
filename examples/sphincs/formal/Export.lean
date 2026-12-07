import Adder.Export
import Sphincs.Verify

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify"] => Adder.exportGraph Sphincs.verify.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: verify"
    return 1
  return 0
