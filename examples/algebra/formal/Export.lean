import Adder.Export
import Algebra.Plain
import Algebra.Both
import Algebra.Gold
import Algebra.Mixed

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["plain"] => Adder.exportGraph Algebra.plain
  | ["both"] => Adder.exportGraph Algebra.both.kernel
  | ["gold"] => Adder.exportGraph Algebra.goldRound.kernel
  | ["mixed"] => Adder.exportContract Algebra.mixed
  | _ =>
    IO.eprintln "usage: <kernel>, one of: plain, both, gold, mixed"
    return 1
  return 0
