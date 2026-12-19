/- Optional standalone reader measurements. Main already measures
   transfer and dispatch. Statements measures the actual certificates. -/
import Statements

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 99000

#measure_tx initializeReader in
plain_kernel initToken
#measure_tx totalSupplyReader in
plain_kernel totalSupply
#measure_tx balanceOfReader in
plain_kernel balanceOf
#measure_tx allowanceReader in
plain_kernel allowance
#measure_tx approveReader in
plain_kernel approve
#measure_tx transferFromReader in
plain_kernel transferFrom

#print axioms initToken.stdCore
#print axioms totalSupply.stdCore
#print axioms balanceOf.stdCore
#print axioms allowance.stdCore
#print axioms transfer.stdCore
#print axioms approve.stdCore
#print axioms transferFrom.stdCore
#print axioms dispatch.stdCore
#print axioms Tarn.TxProto.IR.segmented
#print axioms Verified.bytecode
