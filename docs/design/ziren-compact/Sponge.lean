import Poseidon

open Adder Adder.Prelude KB

namespace Root

-- The digest is big-endian in the call, one byte per LE32 in the proof.
-- Extract directly from the expected output after checking all 32 words.
def unpack (v : Word) :=
  row (v >>> 248) ((v >>> 240) &&& 255) ((v >>> 232) &&& 255) ((v >>> 224) &&& 255)

end Root
