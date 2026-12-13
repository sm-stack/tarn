import Adder.Prelude
open Adder Adder.Prelude

namespace Wire

-- One LE32 occupies each big-endian 32-bit lane. The low byte in the
-- lane is the most significant byte of the field. A high byte above 127
-- sets the sign bit directly. For 127, test whether any of the other
-- bytes is nonzero by carrying into bit 24. Adding one to x can carry to
-- a neighbouring lane only if this word is already invalid.
def flags (x : Word) :=
  let mask := 0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
  let nz := mask + ((x >>> 8) &&& mask)
  x ||| ((0x100000001000000010000000100000001000000010000000100000001 + x) &&& (nz >>> 17))

def signs : Word := 0x8000000080000000800000008000000080000000800000008000000080

@[plain_fn] def canonical (cd : Call) (count : Word) : May Word := do
  let mut bad := 0
  for i in [0:((count >>> 5) &&& 0xffff)] do
    let pos := 102 + 128*i
    let a := flags (cd pos) ||| flags (cd (pos+32))
    let b := flags (cd (pos+64)) ||| flags (cd (pos+96))
    bad := bad ||| a ||| b
  -- Overlap the last block. The approved profile has at least 32 fields.
  for j in [0:4] do
    bad := bad ||| flags (cd (102+4*count-128+32*j))
  return wiszero (bad &&& signs)
end Wire
