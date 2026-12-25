/- The same on tests/outline, built for size. Its shared parts return by a jump
   to an address from the stack, and nothing follows the code. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

example : plainCode false Verified.code .glamsterdam (makes := false) = true := EthlibAudit.scanned

example (h : Started cd s Verified.code msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) :
    (Funded (start msg t u g) z → Agree (start msg t u g) z (_root_.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (_root_.dispatch cd s)) :=
  EthlibAudit.started h apart
