import Adder.Export
import Merkle.Verify

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify"] => Adder.exportGraph Merkle.verify.kernel
  | ["verify-by4"] => Adder.exportGraph Merkle.verify.by4.kernel
  | ["verify-by8"] => Adder.exportGraph Merkle.verify.by8.kernel
  | ["verify-checked"] => Adder.exportGraph Merkle.verifyChecked.kernel
  | ["verify-checked-by4"] => Adder.exportGraph Merkle.verifyChecked.by4.kernel
  | ["verify-checked-by8"] => Adder.exportGraph Merkle.verifyChecked.by8.kernel
  | ["pair"] => Adder.exportGraph Merkle.pair.kernel
  | ["verify-at"] => Adder.exportGraph Merkle.verifyAt.kernel
  | ["verify-at-by4"] => Adder.exportGraph Merkle.verifyAt.by4.kernel
  | ["verify-at-by8"] => Adder.exportGraph Merkle.verifyAt.by8.kernel
  | ["step-at"] => Adder.exportGraph Merkle.stepAt.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: verify, verify-checked, pair, verify-at, step-at"
    return 1
  return 0
