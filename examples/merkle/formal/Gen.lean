import Adder.Gen
import Merkle.Verify

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "verify-by1" :: rest =>
    Adder.Gen.main Merkle.verify.kernel "Merkle.verify.kernel" ["Merkle.Verify"] rest (some "Merkle.verify.denote")
  | "verify-by4" :: rest =>
    Adder.Gen.main Merkle.verify.by4.kernel "Merkle.verify.by4.kernel" ["Merkle.Verify"] rest (some "Merkle.verify.by4.denote")
  | "verify-by8" :: rest =>
    Adder.Gen.main Merkle.verify.by8.kernel "Merkle.verify.by8.kernel" ["Merkle.Verify"] rest (some "Merkle.verify.by8.denote")
  | "verify-checked-by1" :: rest =>
    Adder.Gen.main Merkle.verifyChecked.kernel "Merkle.verifyChecked.kernel" ["Merkle.Verify"] rest (some "Merkle.verifyChecked.outcome")
  | "verify-checked-by4" :: rest =>
    Adder.Gen.main Merkle.verifyChecked.by4.kernel "Merkle.verifyChecked.by4.kernel" ["Merkle.Verify"] rest (some "Merkle.verifyChecked.by4.outcome")
  | "verify-checked-by8" :: rest =>
    Adder.Gen.main Merkle.verifyChecked.by8.kernel "Merkle.verifyChecked.by8.kernel" ["Merkle.Verify"] rest (some "Merkle.verifyChecked.by8.outcome")
  | "pair" :: rest => Adder.Gen.main Merkle.pair.kernel "Merkle.pair.kernel" ["Merkle.Verify"] rest
  | "verify-at-by1" :: rest =>
    Adder.Gen.main Merkle.verifyAt.kernel "Merkle.verifyAt.kernel" ["Merkle.Verify"] rest (some "Merkle.verifyAt.denote")
  | "verify-at-by4" :: rest =>
    Adder.Gen.main Merkle.verifyAt.by4.kernel "Merkle.verifyAt.by4.kernel" ["Merkle.Verify"] rest (some "Merkle.verifyAt.by4.denote")
  | "verify-at-by8" :: rest =>
    Adder.Gen.main Merkle.verifyAt.by8.kernel "Merkle.verifyAt.by8.kernel" ["Merkle.Verify"] rest (some "Merkle.verifyAt.by8.denote")
  | "step-at" :: rest => Adder.Gen.main Merkle.stepAt.kernel "Merkle.stepAt.kernel" ["Merkle.Verify"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: verify, verify-checked, pair, verify-at, step-at"
    return 1
