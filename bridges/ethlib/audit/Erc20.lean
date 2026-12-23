/- `tarn audit --ethlib` on tests/erc20: the generated theorems have the types
   that Token.lean states by hand. `make check-ethlib` runs this file in the
   generated package. -/
import EthlibAudit
import Bridge.Create

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame}

/-- `Token.runtime`. -/
example (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  EthlibAudit.refines ex paid

/-- `Token.successful_runtime`. -/
example (ex : Execution cd s Verified.code msg t u g z false)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  EthlibAudit.succeeds ex guarded success

example (h : Started cd s Verified.code msg t u g z) (success : z.error = none) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  (EthlibAudit.started h).2 success
