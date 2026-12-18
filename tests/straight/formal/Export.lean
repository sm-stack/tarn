import Tarn.Surface.Export
import Straight.Mix
import Straight.Sixteen
import Straight.Wide

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["mix"] => Tarn.exportGraph Straight.mix.kernel
  | ["sixteen"] => Tarn.exportGraph Straight.sixteen.kernel
  | ["sixteen-build"] => Tarn.exportGraph Straight.sixteenBuild
  | ["wide"] => Tarn.exportGraph Straight.wide.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: mix, sixteen, sixteen-build, wide"
    return 1
  return 0
