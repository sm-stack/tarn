import Adder.Export
import Control.Pick
import Control.Pow
import Control.Rounds
import Control.GoldRounds
import Control.Plain
import Control.Calls

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["pick"] => Adder.exportGraph Control.pick
  | ["pow"] => Adder.exportGraph Control.pow
  | ["rounds"] => Adder.exportGraph Control.rounds
  | ["gold-rounds"] => Adder.exportGraph Control.goldRounds
  | ["pow-plain"] => Adder.exportGraph Control.powPlain.kernel
  | ["pow-plain-by4"] => Adder.exportGraph Control.powPlain.by4.kernel
  | ["pow-plain-by8"] => Adder.exportGraph Control.powPlain.by8.kernel
  | ["rounds-plain"] => Adder.exportGraph Control.roundsPlain.kernel
  | ["two-powers"] => Adder.exportGraph Control.twoPowers
  | ["tower"] => Adder.exportGraph Control.tower
  | ["two-powers-flat"] => Adder.exportGraph (Adder.inPlace Control.twoPowers)
  | ["tower-flat"] => Adder.exportGraph (Adder.inPlace Control.tower)
  | ["two-picks"] => Adder.exportGraph Control.twoPicks
  | ["two-picks-flat"] => Adder.exportGraph (Adder.inPlace Control.twoPicks)
  | ["hash-rounds"] => Adder.exportGraph Control.hashRounds
  | ["two-hashes"] => Adder.exportGraph Control.twoHashes
  | ["two-powers-plain"] => Adder.exportGraph Control.twoPowersPlain.kernel
  | ["two-powers-plain-placed"] => Adder.exportGraph Control.twoPowersPlain.placed.kernel
  | ["tower-plain"] => Adder.exportGraph Control.towerPlain.kernel
  | ["two-picks-plain"] => Adder.exportGraph Control.twoPicksPlain.kernel
  | ["two-picks-plain-placed"] => Adder.exportGraph Control.twoPicksPlain.placed.kernel
  | ["two-ways-plain"] => Adder.exportGraph Control.twoWaysPlain.kernel
  | ["skip-way-plain"] => Adder.exportGraph Control.skipWayPlain.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: pick, pow, rounds, gold-rounds, pow-plain, rounds-plain, two-powers, tower, two-powers-flat, tower-flat"
    return 1
  return 0
