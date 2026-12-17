/- Helper tags shared by the surface library and its elaborator.
   The library definitions precede Forward in the import graph. -/
import Lean.Attributes

namespace Adder.Surface.Forward
open Lean

initialize pureHelpers : TagAttribute ←
  registerTagAttribute `adder_pure "bounded arithmetic helper usable in adder_do"

-- Reserve opaque leaves for library operations that the reader handles
-- directly or whose implementation lies outside the arithmetic grammar.
initialize leafHelpers : TagAttribute ←
  registerTagAttribute `adder_leaf "internal library leaf for adder_do" fun _ => do
    unless (`Adder).isPrefixOf (← getEnv).mainModule do
      throwError "adder_leaf is reserved for the Adder library"

end Adder.Surface.Forward
