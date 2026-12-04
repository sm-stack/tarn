import Adder.Export
import Control.Pick
import Control.Pow
import Control.Rounds
import Control.GoldRounds
import Control.Plain

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["pick"] => Adder.exportGraph Control.pick
  | ["pow"] => Adder.exportGraph Control.pow
  | ["rounds"] => Adder.exportGraph Control.rounds
  | ["gold-rounds"] => Adder.exportGraph Control.goldRounds
  | ["pow-plain"] => Adder.exportGraph Control.powPlain.kernel
  | ["rounds-plain"] => Adder.exportGraph Control.roundsPlain.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: pick, pow, rounds, gold-rounds, pow-plain, rounds-plain"
    return 1
  return 0
