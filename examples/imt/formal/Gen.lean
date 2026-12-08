import Adder.Gen
import Imt.Verify

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "verify" :: rest =>
    Adder.Gen.main Imt.verify.kernel "Imt.verify.kernel" ["Imt.Verify"] rest (some "Imt.verify.outcome")
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: verify"
    return 1
