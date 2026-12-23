/- The same on tests/deployer, where a child's initcode and then an immutable
   word follow the code. The theorems keep the binders of `Verified.bytecode`. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

variable {data : List Nat} {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame}

example (size : data.length = 32*1)
    (own : cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ Child.code ++ data)
    (ex : Started cd s (Verified.code ++ Child.code ++ data) msg t u g z) (good : z.error = none) :
    Agree (start msg t u g) z (dispatch cd s) :=
  (EthlibAudit.started size own ex).2 good
