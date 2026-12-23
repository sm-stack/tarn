/- `tarn audit --ethlib --fork glamsterdam` on tests/erc20: the generated
   theorems have these types. `make check-ethlib-glamsterdam` runs this file
   in the generated package. Of the two premises of the fork `apart` is left:
   the scan proves `small` of a code without CREATE and CREATE2. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

example : tightCode false Verified.code .glamsterdam (makes := false) = true := EthlibAudit.scanned

example (ex : Execution cd s Verified.code msg t u g z true)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (paid : Funded (start msg t u g) z) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  EthlibAudit.refines ex apart paid

example (ex : Execution cd s Verified.code msg t u g z false)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  EthlibAudit.succeeds ex apart guarded success

example (h : Started cd s Verified.code msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) :
    (Funded (start msg t u g) z → Agree (start msg t u g) z (_root_.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (_root_.dispatch cd s)) :=
  EthlibAudit.started h apart
