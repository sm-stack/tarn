import Adder.Gen
import Calldata.Build
import Calldata.Sum
import Calldata.Horner
import Calldata.Peek

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "sum-build" :: rest => Adder.Gen.main Calldata.sumBuild "Calldata.sumBuild" ["Calldata.Build"] rest
  | "sum" :: rest => Adder.Gen.main Calldata.sum.kernel "Calldata.sum.kernel" ["Calldata.Sum"] rest
  | "sum-checked" :: rest => Adder.Gen.main Calldata.sumChecked.kernel "Calldata.sumChecked.kernel" ["Calldata.Sum"] rest
  | "horner" :: rest => Adder.Gen.main Calldata.horner.kernel "Calldata.horner.kernel" ["Calldata.Horner"] rest
  | "horner-checked" :: rest => Adder.Gen.main Calldata.hornerChecked.kernel "Calldata.hornerChecked.kernel" ["Calldata.Horner"] rest
  | "peek" :: rest => Adder.Gen.main Calldata.peek.kernel "Calldata.peek.kernel" ["Calldata.Peek"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: sum-build, sum, sum-checked, horner, horner-checked, peek"
    return 1
