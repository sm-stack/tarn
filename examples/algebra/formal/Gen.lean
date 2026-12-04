import Adder.Gen
import Algebra.Plain
import Algebra.Both
import Algebra.Gold
import Algebra.Mixed
import Algebra.Koala
import Algebra.Packed

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "plain" :: rest => Adder.Gen.main Algebra.plain "Algebra.plain" ["Algebra.Plain"] rest
  | "both" :: rest => Adder.Gen.main Algebra.both.kernel "Algebra.both.kernel" ["Algebra.Both"] rest
  | "gold" :: rest => Adder.Gen.main Algebra.goldRound.kernel "Algebra.goldRound.kernel" ["Algebra.Gold"] rest
  | "ext4" :: rest => Adder.Gen.main Algebra.ext4Mul.kernel "Algebra.ext4Mul.kernel" ["Algebra.Koala"] rest
  | "ext5" :: rest => Adder.Gen.main Algebra.ext5Mul.kernel "Algebra.ext5Mul.kernel" ["Algebra.Koala"] rest
  | "packed4" :: rest => Adder.Gen.main Algebra.packed4Mul.kernel "Algebra.packed4Mul.kernel" ["Algebra.Packed"] rest
  | "packed5" :: rest => Adder.Gen.main Algebra.packed5Mul.kernel "Algebra.packed5Mul.kernel" ["Algebra.Packed"] rest
  -- The functions of `Algebra.mixed`, in its order.
  | "mixed" :: rest =>
    Adder.Gen.contractMain
      [⟨0x56d0b49d, Algebra.both.kernel, "Algebra.both.kernel"⟩,
        ⟨0x8f991d8f, Algebra.goldRound.kernel, "Algebra.goldRound.kernel"⟩]
      ["Algebra.Mixed"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: plain, both, gold, ext4, ext5, packed4, packed5, mixed"
    return 1
