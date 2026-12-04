import Adder.Gen
import Starknet.Columns

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "pedersen-x" :: rest =>
    Adder.Gen.main Starknet.pedersenPointsX.kernel "Starknet.pedersenPointsX.kernel" ["Starknet.Columns"] rest
  -- The function of `Starknet.column`.
  | "column" :: rest =>
    Adder.Gen.contractMain
      [⟨0x5ed86d5c, Starknet.pedersenPointsXChecked.kernel, "Starknet.pedersenPointsXChecked.kernel"⟩]
      ["Starknet.Columns"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: pedersen-x, column"
    return 1
