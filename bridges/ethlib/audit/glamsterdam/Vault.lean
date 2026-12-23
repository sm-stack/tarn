/- The same on tests/router/vault. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

example : tightCode false Verified.code .glamsterdam = true := EthlibAudit.scanned

example (h : Started cd s Verified.code msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) (small : SmallInit (start msg t u g) z) :
    (Funded (start msg t u g) z → Agree (start msg t u g) z (Safe.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (Safe.dispatch cd s)) :=
  EthlibAudit.started h apart small
