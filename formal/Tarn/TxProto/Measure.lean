/- Optional benchmark. Run lake env lean Tarn/TxProto/Measure.lean from
   formal/ after building Test. Reload the decisions synchronously,
   excluding imports and the proofs that use the resulting equalities. -/
import Tarn.TxProto.Relay
import Tarn.TxProto.Diamonds
import Tarn.TxProto.Timer

open Tarn.TxProto

set_option Elab.async false

#measure_tx transfer in
example : check transferCode 80 entry transferPlan = true := by decide +kernel

#measure_tx withdraw in
example : check withdrawCode 40 entry withdrawPlan = true := by decide +kernel

#measure_tx batchCall in
example : check batchCode 24 loopHead batchPlan = true := by decide +kernel

#measure_tx balanceDelta in
example : check deltaCode 48 entry deltaPlan = true := by decide +kernel

#measure_tx deltaSegments in
example : checkSegments deltaCode deltaPath = true := by tx_check_segments deltaPath

#measure_tx copy in
example : check copyCode 26 entry copyPlan = true := by decide +kernel

#measure_tx dispatch in
example : checkSegments Relay.code Relay.dispatch = true := by tx_check_segments Relay.dispatch

#measure_tx relayLoop in
example : checkSegments Relay.code Relay.loopPath = true := by tx_check_segments Relay.loopPath

-- Use the same decision wrapper on both sides to isolate the cost
-- of walking the certificates from the cost of splitting goals.
open Tarn.TxProto.Diamonds

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

#measure_tx segments1 in
example : splitCheck 1 = true := by decide +kernel
#measure_tx whole1 in
example : wholeCheck 1 = true := by decide +kernel

#measure_tx segments2 in
example : splitCheck 2 = true := by decide +kernel
#measure_tx whole2 in
example : wholeCheck 2 = true := by decide +kernel

#measure_tx segments4 in
example : splitCheck 4 = true := by decide +kernel
#measure_tx whole4 in
example : wholeCheck 4 = true := by decide +kernel

#measure_tx segments6 in
example : splitCheck 6 = true := by decide +kernel
#measure_tx whole6 in
example : wholeCheck 6 = true := by decide +kernel

#measure_tx segments8 in
example : splitCheck 8 = true := by decide +kernel
#measure_tx whole8 in
example : wholeCheck 8 = true := by decide +kernel
