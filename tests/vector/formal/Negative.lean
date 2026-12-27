/- Declarations that move an element of a vector or what lies behind it. The
   lock refuses each, also where every field starts at the slot it had. -/
import Main

open Tarn hiding dispatch
open Tarn.Tx

namespace Same
struct! Pair { a : U128, b : U128 }
storage! Store { pairs : Vector Pair 4 }
end Same

-- The same declaration, to show that the names below are all that differs.
namespace Twin
struct! Pair { a : U128, b : U128 }
storage! Store { pairs : Vector Pair 4 }
end Twin

-- One more element, with nothing behind the vector.
namespace Longer
struct! Pair { a : U128, b : U128 }
storage! Store { pairs : Vector Pair 5 }
end Longer

-- Half as many elements of twice the size: the vector covers the same slots.
namespace Wider
struct! Pair { a : U256, b : U256 }
storage! Store { pairs : Vector Pair 2 }
end Wider

-- Words in the place of structs.
namespace Plain
storage! Store { pairs : Vector U256 4 }
end Plain

/-- Whether the lock of `Same` takes a layout of `space`: the name of the
    namespace is in the text, and no part of the layout. -/
private def locks (space layout : String) : Bool := layout.replace space "Same" == Same.Store.layout

#guard locks "Twin" Twin.Store.layout
#guard !locks "Longer" Longer.Store.layout
#guard !locks "Wider" Wider.Store.layout
#guard !locks "Plain" Plain.Store.layout

example : (Longer.Store.pairs.base,Wider.Store.pairs.base,Plain.Store.pairs.base) = (0,0,0) := rfl
