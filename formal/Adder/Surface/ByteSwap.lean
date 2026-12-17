/- Byte reversal and absolute calldata reads. Bounds belong to the caller. -/
import Adder.Surface.PreludeSpec

namespace Adder.Surface.ByteSwap

-- Exchange adjacent lanes in parallel. Each mask selects the low half of
-- every pair. The final exchange also drops bits above the requested width.
private def swap (x shift mask : Nat) :=
  wor (wshl shift (wand x mask)) (wand (wshr shift x) mask)

private def pairs (x : Nat) :=
  swap x 8 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
private def quads (x : Nat) :=
  swap (pairs x) 16 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
private def octets (x : Nat) :=
  swap (quads x) 32 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff

@[adder_leaf] def reverse32 (x : Nat) := swap (pairs x) 16 0xffff
@[adder_leaf] def reverse64 (x : Nat) := swap (quads x) 32 0xffffffff
@[adder_leaf] def reverse128 (x : Nat) := swap (octets x) 64 0xffffffffffffffff
@[adder_leaf] def reverse256 (x : Nat) :=
  let halves := swap (octets x) 64 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
  wor (wshl 128 halves) (wshr 128 halves)

-- Calldata reads start at an absolute byte offset and use CALLDATALOAD
-- zero padding. A packed layout checks the enclosing span once.
def le32 (pos : Nat) : View Nat := fun cd => pure (reverse32 (wshr 224 (cd pos)))
def be32 (pos : Nat) : View Nat := readU32 pos
def le64 (pos : Nat) : View Nat := fun cd => pure (reverse64 (wshr 192 (cd pos)))
def le128 (pos : Nat) : View Nat := fun cd => pure (reverse128 (wshr 128 (cd pos)))

end Adder.Surface.ByteSwap

namespace Adder.Surface
export ByteSwap (reverse32 reverse64 reverse128 reverse256 le32 le64 le128 be32)
namespace View
export ByteSwap (reverse32 reverse64 reverse128 reverse256 le32 le64 le128 be32)
end View
end Adder.Surface
