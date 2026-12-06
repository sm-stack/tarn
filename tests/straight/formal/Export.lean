import Adder.Export
import Straight.Mix
import Straight.Sixteen

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["mix"] => Adder.exportGraph Straight.mix.kernel
  | ["sixteen"] => Adder.exportGraph Straight.sixteen.kernel
  | ["sixteen-build"] => Adder.exportGraph Straight.sixteenBuild
  | _ =>
    IO.eprintln "usage: <kernel>, one of: mix, sixteen, sixteen-build"
    return 1
  return 0
