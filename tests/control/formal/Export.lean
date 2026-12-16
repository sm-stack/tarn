import Adder.Surface.Export
import Control.Rounds
import Control.GoldRounds
import Control.Plain
import Control.Calls

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["rounds"] => Adder.exportGraph Control.rounds
  | ["gold-rounds"] => Adder.exportGraph Control.goldRounds
  | ["rounds-plain"] => Adder.exportGraph Control.roundsPlain.kernel
  | ["tower"] => Adder.exportGraph Control.tower
  | ["tower-flat"] => Adder.exportGraph (Adder.inPlace Control.tower)
  | ["two-picks"] => Adder.exportGraph Control.twoPicks
  | ["two-picks-flat"] => Adder.exportGraph (Adder.inPlace Control.twoPicks)
  | ["hash-rounds"] => Adder.exportGraph Control.hashRounds
  | ["two-hashes"] => Adder.exportGraph Control.twoHashes
  | ["two-powers-plain"] => Adder.exportGraph Control.twoPowersPlain.kernel
  | ["two-powers-plain-placed"] => Adder.exportGraph Control.twoPowersPlain.placed.kernel
  | ["two-ways-plain"] => Adder.exportGraph Control.twoWaysPlain.kernel
  | ["skip-way-plain"] => Adder.exportGraph Control.skipWayPlain.kernel
  | ["land-then"] => Adder.exportGraph Control.landThen.kernel
  | ["land-in"] => Adder.exportGraph Control.landIn.kernel
  | ["land-ways"] => Adder.exportGraph Control.landWays.kernel
  | ["pick-pair"] => Adder.exportGraph Control.pickPair.kernel
  | ["pick-apart"] => Adder.exportGraph Control.pickApart.kernel
  | ["blend-twice"] => Adder.exportGraph Control.blendTwice.kernel
  | ["blend-hint"] => Adder.exportGraph Control.blendHint.kernel
  | ["late-sum"] => Adder.exportGraph Control.lateSum.kernel
  | ["late-sum-placed"] => Adder.exportGraph Control.lateSum.placed.kernel
  | ["ask-twice"] => Adder.exportGraph Control.askTwice.kernel
  | ["side-ask"] => Adder.exportGraph Control.sideAsk.kernel
  | ["pick-word"] => Adder.exportGraph Control.pickWord.kernel
  | ["bit-pairs"] => Adder.exportGraph Control.bitPairs.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: rounds, gold-rounds, rounds-plain, tower, tower-flat, two-picks, two-picks-flat, hash-rounds, two-hashes, two-powers-plain, two-powers-plain-placed, two-ways-plain, skip-way-plain, land-then, land-in, land-ways, pick-pair, pick-apart, blend-twice, blend-hint, late-sum, late-sum-placed, ask-twice, side-ask, pick-word, bit-pairs"
    return 1
  return 0
