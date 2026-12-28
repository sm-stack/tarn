/- What the build proves of a contract whose code is over the limit: the
   router and its facets together do what the source says. -/
import Main
import Bundled
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

/-- info: 'Bundled.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bundled.bytecode

-- The constructor deploys the router. The facets are there before it.
namespace Created
tx_deploys Facets.create Verified.code code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
