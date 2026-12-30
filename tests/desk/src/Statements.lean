/- What the build proves of a contract that is over the limit of a deployed code
   by itself: the router and its facets do what the source says, and the
   constructor deploys the router where every facet is there. The first is
   `Bundled.bytecode`, whose type `tarn audit` compares. tests/facets writes that
   of a small contract out by hand. -/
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

namespace Created
tx_deploys Bundled.create Verified.code code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bytecode
end Created
