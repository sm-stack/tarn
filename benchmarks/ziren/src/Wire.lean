import Params
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps

namespace Wire

-- One LE32 occupies each big-endian 32-bit lane. The low byte in the
-- lane is the most significant byte of the field. A high byte above 127
-- sets the sign bit directly. For 127, test whether any of the other
-- bytes is nonzero by carrying into bit 24. Adding one to x can carry to
-- a neighbouring lane only if this word is already invalid.
@[adder_pure] def flags (x : Nat) :=
  let mask := 0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
  let nz := mask + ((x >>> 8) &&& mask)
  x ||| ((0x100000001000000010000000100000001000000010000000100000001 + x) &&& (nz >>> 17))

@[adder_pure] abbrev signs : Nat := 0x8000000080000000800000008000000080000000800000008000000080

end Wire
