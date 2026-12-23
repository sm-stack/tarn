/- The same on tests/deployer, where a child's initcode and then an immutable
   word follow the code. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {data : List Nat} {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

example (size : data.length = 32*1)
    (own : cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ Child.code ++ data)
    (h : Started cd s (Verified.code ++ Child.code ++ data) msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) (small : SmallInit (start msg t u g) z) :
    (Funded (start msg t u g) z → Agree (start msg t u g) z (dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (dispatch cd s)) :=
  EthlibAudit.started size own h apart small
