/- Code that forgets a sign, a check or the place of a field, and a layout
   that says another type. Each change is of one place in the checked runtime,
   and the check of the arm refuses it. -/
import Spec
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### Operators -/

-- SWAP1, SDIV, then SHL and SAR by 232, which is int24 of the word.
private def quotient := [0x90,0x05,0x60,0xe8,0x1b,0x60,0xe8,0x1d]
private def guarded := [0x15,0x17,0x61,0x0a,0x28,0x57]

theorem original : (stood div24Block div24Info quotient && stood div24Block div24Info guarded && stood mod24Block mod24Info [0x91,0x07] &&
    stood div256Block div256Info [0x85,0x05] && stood mod256Block mod256Info [0x35,0x07]) = true := by decide +kernel

/-- DIV and MOD for SDIV and SMOD. -/
theorem rejectUnsigned :
    (refused div24Block div24Info quotient [0x90,0x04,0x60,0xe8,0x1b,0x60,0xe8,0x1d] && refused mod24Block mod24Info [0x91,0x07] [0x91,0x06] &&
     refused div256Block div256Info [0x85,0x05] [0x85,0x04] && refused mod256Block mod256Info [0x35,0x07] [0x35,0x06]) = true := by decide +kernel
/-- The result is extended with zeros, or from another bit. -/
theorem rejectExtension :
    (refused div24Block div24Info quotient [0x90,0x05,0x60,0xe8,0x1b,0x60,0xe8,0x1c] &&
     refused div24Block div24Info quotient [0x90,0x05,0x60,0xe0,0x1b,0x60,0xe0,0x1d]) = true := by decide +kernel
/-- `MIN / -1`: one of the two conditions is dropped, or the panic is the one
    of a division by zero. -/
theorem rejectLeast :
    (refused div24Block div24Info guarded [0x15,0x50,0x61,0x0a,0x28,0x57] &&
     refused div24Block div24Info [0x60,0x11,0x60,0x20,0x52] [0x60,0x12,0x60,0x20,0x52]) = true := by decide +kernel
/-- The test of a sum compares without the sign. -/
theorem rejectSumTest : refused add24Block add24Info [0x91,0x82,0x12,0x14] [0x91,0x82,0x10,0x14] = true := by decide +kernel
/-- The six flags compare without the sign. -/
theorem rejectOrder : refused rankBlock rankInfo [0x84,0x12] [0x84,0x10] = true := by decide +kernel

/-! ### Words that are no number of the type -/

/-- The word of an `int24` in the calldata is not looked at. -/
theorem rejectDirty : refused add24Block add24Info [0x62,0xff,0xff,0xff,0x10,0x17] [0x62,0xff,0xff,0xff,0x10,0x50] = true := by
  decide +kernel
/-- A cast takes a word whose high bits are zeros for one that fits. -/
theorem rejectCast : refused toI24Block toI24Info [0x60,0xe8,0x1d,0x81,0x18] [0x60,0xe8,0x1c,0x81,0x18] = true := by decide +kernel
/-- The checks of a `uint8` and of a `uint128` in a struct. -/
theorem rejectMember :
    (refused signBlock signInfo [0x60,0xff,0x10,0x17] [0x60,0xff,0x10,0x50] && refused storeBlock storeInfo [0x8d,0x10,0x82,0x17] [0x8d,0x11,0x82,0x17]) =
      true := by decide +kernel
/-- The answer of another contract is not looked at. -/
theorem rejectAnswer : refused spacingBlock spacingInfo [0x60,0xe8,0x1d,0x81,0x18] [0x60,0xe8,0x1d,0x80,0x18] = true := by decide +kernel

/-! ### Fields that share a slot -/

/-- `liquidityNet` is read as a number without a sign. -/
theorem rejectField : refused setTickBlock setTickInfo [0x54,0x80,0x60,0x80,0x1d] [0x54,0x80,0x60,0x80,0x1c] = true := by decide +kernel
/-- `next` is read without its sign, or from where another field lies. -/
theorem rejectPacked :
    (refused ticksBlock ticksInfo [0x60,0xb0,0x1b,0x60,0xe8,0x1d] [0x60,0xb0,0x1b,0x60,0xe8,0x1c] &&
     refused ticksBlock ticksInfo [0x60,0xb0,0x1b,0x60,0xe8,0x1d] [0x60,0xa8,0x1b,0x60,0xe8,0x1d]) = true := by decide +kernel
/-- `next` is written one byte further down. -/
theorem rejectPlace : refused setTickBlock setTickInfo [0x60,0x38,0x1b] [0x60,0x30,0x1b] = true := by decide +kernel

/-! ### Text -/

/-- One letter of `Error(string)`, and its length. -/
theorem rejectText :
    (refused moveBlock moveInfo [0x74,0x68,0x65,0x20,0x6c] [0x54,0x68,0x65,0x20,0x6c] &&
     refused moveBlock moveInfo [0x60,0x2c,0x60,0x40,0x52] [0x60,0x2b,0x60,0x40,0x52]) = true := by decide +kernel

end Verified

/-! ### The layout

The path of a field does not say its type. The lock does. -/

namespace Same
struct! Info { net : I128, cumulative : I56, next : I24 }
storage! Store { ticks : Mapping I24 Info, tick : I24 }
end Same

-- The same declaration, to show that the names below are all that differs.
namespace Twin
struct! Info { net : I128, cumulative : I56, next : I24 }
storage! Store { ticks : Mapping I24 Info, tick : I24 }
end Twin

namespace Unsigned
struct! Info { net : I128, cumulative : I56, next : U24 }
storage! Store { ticks : Mapping I24 Info, tick : I24 }
end Unsigned

namespace Wider
struct! Info { net : I128, cumulative : I64, next : I24 }
storage! Store { ticks : Mapping I24 Info, tick : I24 }
end Wider

namespace OtherKey
struct! Info { net : I128, cumulative : I56, next : I24 }
storage! Store { ticks : Mapping I32 Info, tick : I24 }
end OtherKey

private def locks (space layout : String) : Bool := layout.replace space "Same" == Same.Store.layout

#guard locks "Twin" Twin.Store.layout
#guard !locks "Unsigned" Unsigned.Store.layout
#guard !locks "Wider" Wider.Store.layout
#guard !locks "OtherKey" OtherKey.Store.layout

example : (Unsigned.Store.ticks,Wider.Store.ticks) = (Same.Store.ticks,Same.Store.ticks) := rfl
