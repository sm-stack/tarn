import Adder.Surface.Export
import Straight.Mix
import Straight.Sixteen
import Straight.Wide

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["mix"] => Adder.exportGraph Straight.mix.kernel
  | ["sixteen"] => Adder.exportGraph Straight.sixteen.kernel
  | ["sixteen-build"] => Adder.exportGraph Straight.sixteenBuild
  | ["wide"] => Adder.exportGraph Straight.wide.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: mix, sixteen, sixteen-build, wide"
    return 1
  return 0
