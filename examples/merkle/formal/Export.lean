import Adder.Export
import Merkle.Verify

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify"] => Adder.exportGraph Merkle.verify.kernel
  | ["verify-checked"] => Adder.exportGraph Merkle.verifyChecked.kernel
  | ["pair"] => Adder.exportGraph Merkle.pair.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: verify, verify-checked, pair"
    return 1
  return 0
