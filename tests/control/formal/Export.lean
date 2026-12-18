import Tarn.Surface.Export
import Control.Rounds
import Control.GoldRounds
import Control.Plain
import Control.Calls

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["rounds"] => Tarn.exportGraph Control.rounds
  | ["gold-rounds"] => Tarn.exportGraph Control.goldRounds
  | ["rounds-plain"] => Tarn.exportGraph Control.roundsPlain.kernel
  | ["tower"] => Tarn.exportGraph Control.tower
  | ["tower-flat"] => Tarn.exportGraph (Tarn.inPlace Control.tower)
  | ["two-picks"] => Tarn.exportGraph Control.twoPicks
  | ["two-picks-flat"] => Tarn.exportGraph (Tarn.inPlace Control.twoPicks)
  | ["hash-rounds"] => Tarn.exportGraph Control.hashRounds
  | ["two-hashes"] => Tarn.exportGraph Control.twoHashes
  | ["two-powers-plain"] => Tarn.exportGraph Control.twoPowersPlain.kernel
  | ["two-powers-plain-placed"] => Tarn.exportGraph Control.twoPowersPlain.placed.kernel
  | ["two-ways-plain"] => Tarn.exportGraph Control.twoWaysPlain.kernel
  | ["skip-way-plain"] => Tarn.exportGraph Control.skipWayPlain.kernel
  | ["land-then"] => Tarn.exportGraph Control.landThen.kernel
  | ["land-in"] => Tarn.exportGraph Control.landIn.kernel
  | ["land-ways"] => Tarn.exportGraph Control.landWays.kernel
  | ["pick-pair"] => Tarn.exportGraph Control.pickPair.kernel
  | ["pick-apart"] => Tarn.exportGraph Control.pickApart.kernel
  | ["blend-twice"] => Tarn.exportGraph Control.blendTwice.kernel
  | ["blend-hint"] => Tarn.exportGraph Control.blendHint.kernel
  | ["late-sum"] => Tarn.exportGraph Control.lateSum.kernel
  | ["late-sum-placed"] => Tarn.exportGraph Control.lateSum.placed.kernel
  | ["ask-twice"] => Tarn.exportGraph Control.askTwice.kernel
  | ["side-ask"] => Tarn.exportGraph Control.sideAsk.kernel
  | ["pick-word"] => Tarn.exportGraph Control.pickWord.kernel
  | ["bit-pairs"] => Tarn.exportGraph Control.bitPairs.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: rounds, gold-rounds, rounds-plain, tower, tower-flat, two-picks, two-picks-flat, hash-rounds, two-hashes, two-powers-plain, two-powers-plain-placed, two-ways-plain, skip-way-plain, land-then, land-in, land-ways, pick-pair, pick-apart, blend-twice, blend-hint, late-sum, late-sum-placed, ask-twice, side-ask, pick-word, bit-pairs"
    return 1
  return 0
