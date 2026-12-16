import Adder.Gen.Gen
import Control.Rounds
import Control.GoldRounds
import Control.Plain
import Control.Calls

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "gold-rounds" :: rest => Adder.Gen.main Control.goldRounds "Control.goldRounds" ["Control.GoldRounds"] rest
  | "rounds-plain" :: rest =>
    Adder.Gen.main Control.roundsPlain.kernel "Control.roundsPlain.kernel" ["Control.Plain"] rest
  | "tower" :: rest => Adder.Gen.main Control.tower "Control.tower" ["Control.Calls"] rest
  | "two-picks" :: rest => Adder.Gen.main Control.twoPicks "Control.twoPicks" ["Control.Calls"] rest
  | "hash-rounds" :: rest => Adder.Gen.main Control.hashRounds "Control.hashRounds" ["Control.Calls"] rest
  | "two-hashes" :: rest => Adder.Gen.main Control.twoHashes "Control.twoHashes" ["Control.Calls"] rest
  -- The kernel the bytes were laid out from: `artifacts/two-powers-plain.form` says which.
  | "two-powers-plain-called" :: rest =>
    Adder.Gen.main Control.twoPowersPlain.kernel "Control.twoPowersPlain.kernel" ["Control.Plain"] rest
      (some "Control.twoPowersPlain.denote")
  | "two-powers-plain-placed" :: rest =>
    Adder.Gen.main Control.twoPowersPlain.placed.kernel "Control.twoPowersPlain.placed.kernel" ["Control.Plain"] rest
      (some "Control.twoPowersPlain.placed.denote")
  | "two-ways-plain" :: rest =>
    Adder.Gen.main Control.twoWaysPlain.kernel "Control.twoWaysPlain.kernel" ["Control.Plain"] rest
  | "skip-way-plain" :: rest =>
    Adder.Gen.main Control.skipWayPlain.kernel "Control.skipWayPlain.kernel" ["Control.Plain"] rest
  | "land-then" :: rest => Adder.Gen.main Control.landThen.kernel "Control.landThen.kernel" ["Control.Plain"] rest
  | "land-in" :: rest => Adder.Gen.main Control.landIn.kernel "Control.landIn.kernel" ["Control.Plain"] rest
  | "land-ways" :: rest => Adder.Gen.main Control.landWays.kernel "Control.landWays.kernel" ["Control.Plain"] rest
  | "pick-pair" :: rest => Adder.Gen.main Control.pickPair.kernel "Control.pickPair.kernel" ["Control.Plain"] rest
  | "pick-apart" :: rest => Adder.Gen.main Control.pickApart.kernel "Control.pickApart.kernel" ["Control.Plain"] rest
  | "blend-twice" :: rest => Adder.Gen.main Control.blendTwice.kernel "Control.blendTwice.kernel" ["Control.Plain"] rest
  -- Both forms of `lateSum` are kept: `artifacts/late-sum.form` says which
  -- the first was laid out from, and `late-sum-called` is the one called.
  | "late-sum-called" :: rest =>
    Adder.Gen.main Control.lateSum.kernel "Control.lateSum.kernel" ["Control.Plain"] rest
      (some "Control.lateSum.denote")
  | "late-sum-placed" :: rest =>
    Adder.Gen.main Control.lateSum.placed.kernel "Control.lateSum.placed.kernel" ["Control.Plain"] rest
      (some "Control.lateSum.placed.denote")
  | "ask-twice" :: rest => Adder.Gen.main Control.askTwice.kernel "Control.askTwice.kernel" ["Control.Plain"] rest
  | "side-ask" :: rest => Adder.Gen.main Control.sideAsk.kernel "Control.sideAsk.kernel" ["Control.Plain"] rest
  | "pick-word" :: rest => Adder.Gen.main Control.pickWord.kernel "Control.pickWord.kernel" ["Control.Plain"] rest
  | "bit-pairs" :: rest => Adder.Gen.main Control.bitPairs.kernel "Control.bitPairs.kernel" ["Control.Plain"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: gold-rounds, rounds-plain, tower, two-picks, hash-rounds, two-hashes, two-powers-plain-called, two-powers-plain-placed, two-ways-plain, skip-way-plain, land-then, land-in, land-ways, pick-pair, pick-apart, blend-twice, late-sum-called, late-sum-placed, ask-twice, side-ask, pick-word, bit-pairs"
    return 1
