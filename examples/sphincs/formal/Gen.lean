import Adder.Gen
import Sphincs.Verify

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "verify" :: rest => Adder.Gen.main Sphincs.verify.kernel "Sphincs.verify.kernel" ["Sphincs.Verify"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: verify"
    return 1
