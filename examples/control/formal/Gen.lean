import Adder.Gen
import Control.Pick
import Control.Pow
import Control.Rounds
import Control.GoldRounds
import Control.Plain

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "pick" :: rest => Adder.Gen.main Control.pick "Control.pick" ["Control.Pick"] rest
  | "pow" :: rest => Adder.Gen.main Control.pow "Control.pow" ["Control.Pow"] rest
  | "rounds" :: rest => Adder.Gen.main Control.rounds "Control.rounds" ["Control.Rounds"] rest
  | "gold-rounds" :: rest => Adder.Gen.main Control.goldRounds "Control.goldRounds" ["Control.GoldRounds"] rest
  | "pow-plain" :: rest =>
    Adder.Gen.main Control.powPlain.kernel "Control.powPlain.kernel" ["Control.Plain"] rest
  | "rounds-plain" :: rest =>
    Adder.Gen.main Control.roundsPlain.kernel "Control.roundsPlain.kernel" ["Control.Plain"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: pick, pow, rounds, gold-rounds, pow-plain, rounds-plain"
    return 1
