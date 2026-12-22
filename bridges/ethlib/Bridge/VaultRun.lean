/- `Verified.bytecode` of tests/router/vault once more, in a namespace that
   can stand beside the token's. -/
import Safe
import Safe.Witness
import Tarn.Tx.Segments

set_option Elab.async false
set_option maxRecDepth 16000

namespace SafeRun
export Safe.Witness (code witness cuts states)

tx_segments Safe.dispatch code witness cuts states [got, deposit, withdraw, withdrawDone, withdrawFailed,
  total, balanceOf, across, acrossDone, acrossFailed, other]

end SafeRun
