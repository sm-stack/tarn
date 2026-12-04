import Adder.Gen
import Merkle.Verify

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "verify" :: rest => Adder.Gen.main Merkle.verify.kernel "Merkle.verify.kernel" ["Merkle.Verify"] rest
  | "verify-checked" :: rest => Adder.Gen.main Merkle.verifyChecked.kernel "Merkle.verifyChecked.kernel" ["Merkle.Verify"] rest
  | "pair" :: rest => Adder.Gen.main Merkle.pair.kernel "Merkle.pair.kernel" ["Merkle.Verify"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: verify, verify-checked, pair"
    return 1
