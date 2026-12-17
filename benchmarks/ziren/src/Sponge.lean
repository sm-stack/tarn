import Poseidon
set_option adder.coreOnly true

open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open KB

namespace Root

-- The digest is big-endian in the call, one byte per LE32 in the proof.
-- Extract directly from the expected output after checking all 32 words.
@[adder_pure] def unpack (v : Nat) :=
  row (v >>> 248) ((v >>> 240) &&& 255) ((v >>> 232) &&& 255) ((v >>> 224) &&& 255)

end Root
