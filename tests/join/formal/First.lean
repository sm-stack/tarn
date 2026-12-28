/- The first checks of the entry in parts, and an end after ten of them. Second
   goes on, and Statements states the claim. The library alone is tested by
   this: a contract is written without such modules. -/
import Main
import Witness
import Tarn.Tx.Segments

namespace Verified
set_option tarn.checks 10 in
set_option tarn.parts 6 in
tx_segments dispatch code witness cuts states
end Verified
