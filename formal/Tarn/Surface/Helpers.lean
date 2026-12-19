/- Helper tags shared by the surface library and its elaborator.
   The library definitions precede Forward in the import graph. -/
import Lean.Attributes

namespace Tarn.Surface.Forward
open Lean

-- Deprecated no-op kept so existing contracts still elaborate.
initialize pureHelpers : TagAttribute ←
  registerTagAttribute `pure "deprecated, pure helpers are checked automatically"

-- Reserve opaque leaves for library operations that the reader handles
-- directly or whose implementation lies outside the arithmetic grammar.
initialize leafHelpers : TagAttribute ←
  registerTagAttribute `tarn_leaf "internal library leaf for tarn_do" fun _ => do
    unless (`Tarn).isPrefixOf (← getEnv).mainModule do
      throwError "tarn_leaf is reserved for the Tarn library"

end Tarn.Surface.Forward
