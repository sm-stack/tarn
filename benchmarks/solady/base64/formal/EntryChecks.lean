-- SPDX-License-Identifier: MIT
/- Check the witness in stages to bound the memory of the kernel.
   Statements resumes the proof and states the claim. -/
import Main
import Witness
import Tarn.Tx.Segments

namespace Verified
set_option tarn.checks 4 in
tx_segments dispatch code witness cuts states
end Verified
