/- Declarations that move a field of a struct in storage. What `storage!`
   lists of the struct changes with each, so the lock refuses them all, though
   the mapping stays where it was. -/
import Statements

open Tarn hiding dispatch
open Tarn.Tx

namespace Same
struct! Position { supplyShares : U256, borrowShares : U128, collateral : U128 }
storage! Store { position : Mapping Bytes32 (Mapping Address Position) }
end Same

-- The same declaration, to show that the names below are all that differs.
namespace Twin
struct! Position { supplyShares : U256, borrowShares : U128, collateral : U128 }
storage! Store { position : Mapping Bytes32 (Mapping Address Position) }
end Twin

-- Two fields of one slot change places.
namespace Swapped
struct! Position { supplyShares : U256, collateral : U128, borrowShares : U128 }
storage! Store { position : Mapping Bytes32 (Mapping Address Position) }
end Swapped

-- The first field goes to the end, and the two that share a slot move up.
namespace Moved
struct! Position { borrowShares : U128, collateral : U128, supplyShares : U256 }
storage! Store { position : Mapping Bytes32 (Mapping Address Position) }
end Moved

-- A field gets narrower, and the one after it another place.
namespace Narrowed
struct! Position { supplyShares : U256, borrowShares : U120, collateral : U128 }
storage! Store { position : Mapping Bytes32 (Mapping Address Position) }
end Narrowed

-- One more field, in a slot of its own.
namespace Grown
struct! Position { supplyShares : U256, borrowShares : U128, collateral : U128, since : U64 }
storage! Store { position : Mapping Bytes32 (Mapping Address Position) }
end Grown

/-- Whether the lock of `Same` takes a layout of `space`: the name of the
    namespace is in the text, and no part of the layout. -/
private def locks (space layout : String) : Bool := layout.replace space "Same" == Same.Store.layout

#guard locks "Twin" Twin.Store.layout
#guard !locks "Swapped" Swapped.Store.layout
#guard !locks "Moved" Moved.Store.layout
#guard !locks "Narrowed" Narrowed.Store.layout
#guard !locks "Grown" Grown.Store.layout

-- The path of the mapping is the same for all: the first version of the lock,
-- which lists no struct, would take each of them.
example : (Swapped.Store.position,Moved.Store.position,Narrowed.Store.position,Grown.Store.position) =
    (Same.Store.position,Same.Store.position,Same.Store.position,Same.Store.position) := rfl

-- The contract's own lock, and its declaration with two members swapped.
namespace Reordered
struct! Market {
  totalSupplyShares : U128, totalSupplyAssets : U128, totalBorrowAssets : U128, totalBorrowShares : U128,
  lastUpdate : U128, fee : U128
}
struct! Position { supplyShares : U256, borrowShares : U128, collateral : U128 }
storage! Morpho {
  owner : Address, feeRecipient : Address, position : Mapping Bytes32 (Mapping Address Position),
  market : Mapping Bytes32 Market, latest : Bytes32
}
end Reordered

#guard Reordered.Morpho.layout.replace "Reordered." "" != include_str "../storage.lock.json"
