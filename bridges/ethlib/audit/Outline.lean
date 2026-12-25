/- The same on tests/outline, built for size. Its shared parts return by a jump
   to an address from the stack, and nothing follows the code. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame}

example : plainCode false Verified.code = true := EthlibAudit.scanned

example (h : Started cd s Verified.code msg t u g z) :
    (Funded (start msg t u g) z → Agree (start msg t u g) z (_root_.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (_root_.dispatch cd s)) :=
  EthlibAudit.started h
