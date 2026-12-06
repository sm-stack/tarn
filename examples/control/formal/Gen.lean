import Adder.Gen
import Control.Pick
import Control.Pow
import Control.Rounds
import Control.GoldRounds
import Control.Plain
import Control.Calls

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "pick" :: rest => Adder.Gen.main Control.pick "Control.pick" ["Control.Pick"] rest
  | "pow" :: rest => Adder.Gen.main Control.pow "Control.pow" ["Control.Pow"] rest
  | "rounds" :: rest => Adder.Gen.main Control.rounds "Control.rounds" ["Control.Rounds"] rest
  | "gold-rounds" :: rest => Adder.Gen.main Control.goldRounds "Control.goldRounds" ["Control.GoldRounds"] rest
  | "pow-plain-by1" :: rest =>
    Adder.Gen.main Control.powPlain.kernel "Control.powPlain.kernel" ["Control.Plain"] rest (some "Control.powPlain.denote")
  | "pow-plain-by4" :: rest =>
    Adder.Gen.main Control.powPlain.by4.kernel "Control.powPlain.by4.kernel" ["Control.Plain"] rest (some "Control.powPlain.by4.denote")
  | "pow-plain-by8" :: rest =>
    Adder.Gen.main Control.powPlain.by8.kernel "Control.powPlain.by8.kernel" ["Control.Plain"] rest (some "Control.powPlain.by8.denote")
  | "rounds-plain" :: rest =>
    Adder.Gen.main Control.roundsPlain.kernel "Control.roundsPlain.kernel" ["Control.Plain"] rest
  | "two-powers" :: rest => Adder.Gen.main Control.twoPowers "Control.twoPowers" ["Control.Calls"] rest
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
  | "tower-plain" :: rest =>
    Adder.Gen.main Control.towerPlain.kernel "Control.towerPlain.kernel" ["Control.Plain"] rest
  | "two-picks-plain" :: rest =>
    Adder.Gen.main Control.twoPicksPlain.kernel "Control.twoPicksPlain.kernel" ["Control.Plain"] rest
  | "two-ways-plain" :: rest =>
    Adder.Gen.main Control.twoWaysPlain.kernel "Control.twoWaysPlain.kernel" ["Control.Plain"] rest
  | "skip-way-plain" :: rest =>
    Adder.Gen.main Control.skipWayPlain.kernel "Control.skipWayPlain.kernel" ["Control.Plain"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: pick, pow, rounds, gold-rounds, pow-plain, rounds-plain, two-powers, tower, two-picks, hash-rounds, two-hashes"
    return 1
