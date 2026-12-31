/- Data schedules the checks without stating the claim. -/
import Main
import Witness
import Tarn.Tx.Segments

namespace Verified
set_option tarn.shardWeight 10 in
set_option tarn.shard 0 in
set_option tarn.parts 6 in
tx_segments dispatch code witness cuts states
end Verified
