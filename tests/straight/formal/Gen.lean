import Adder.Gen.Gen
import Straight.Mix
import Straight.Sixteen
import Straight.Wide

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. The
    kernel `sixteen` has two codes, straight-line and as a loop. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "mix" :: rest => Adder.Gen.main Straight.mix.kernel "Straight.mix.kernel" ["Straight.Mix"] rest
  | "sixteen" :: rest => Adder.Gen.main Straight.sixteen.kernel "Straight.sixteen.kernel" ["Straight.Sixteen"] rest
  | "sixteen-build" :: rest => Adder.Gen.main Straight.sixteenBuild "Straight.sixteenBuild" ["Straight.Sixteen"] rest
  | "wide" :: rest => Adder.Gen.main Straight.wide.kernel "Straight.wide.kernel" ["Straight.Wide"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: mix, sixteen, sixteen-build, wide"
    return 1
