import Adder.Gen
import Calldata.Build
import Calldata.Sum
import Calldata.Horner
import Calldata.Peek

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "sum-build" :: rest => Adder.Gen.main Calldata.sumBuild "Calldata.sumBuild" ["Calldata.Build"] rest
  | "sum-by1" :: rest =>
    Adder.Gen.main Calldata.sum.kernel "Calldata.sum.kernel" ["Calldata.Sum"] rest (some "Calldata.sum.denote")
  | "sum-by4" :: rest =>
    Adder.Gen.main Calldata.sum.by4.kernel "Calldata.sum.by4.kernel" ["Calldata.Sum"] rest (some "Calldata.sum.by4.denote")
  | "sum-checked-by1" :: rest =>
    Adder.Gen.main Calldata.sumChecked.kernel "Calldata.sumChecked.kernel" ["Calldata.Sum"] rest (some "Calldata.sumChecked.outcome")
  | "sum-checked-by4" :: rest =>
    Adder.Gen.main Calldata.sumChecked.by4.kernel "Calldata.sumChecked.by4.kernel" ["Calldata.Sum"] rest (some "Calldata.sumChecked.by4.outcome")
  | "horner-by1" :: rest =>
    Adder.Gen.main Calldata.horner.kernel "Calldata.horner.kernel" ["Calldata.Horner"] rest (some "Calldata.horner.denote")
  | "horner-by4" :: rest =>
    Adder.Gen.main Calldata.horner.by4.kernel "Calldata.horner.by4.kernel" ["Calldata.Horner"] rest (some "Calldata.horner.by4.denote")
  | "horner-checked-by1" :: rest =>
    Adder.Gen.main Calldata.hornerChecked.kernel "Calldata.hornerChecked.kernel" ["Calldata.Horner"] rest (some "Calldata.hornerChecked.outcome")
  | "horner-checked-by4" :: rest =>
    Adder.Gen.main Calldata.hornerChecked.by4.kernel "Calldata.hornerChecked.by4.kernel" ["Calldata.Horner"] rest (some "Calldata.hornerChecked.by4.outcome")
  | "peek" :: rest => Adder.Gen.main Calldata.peek.kernel "Calldata.peek.kernel" ["Calldata.Peek"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: sum-build, sum, sum-checked, horner, horner-checked, peek"
    return 1
