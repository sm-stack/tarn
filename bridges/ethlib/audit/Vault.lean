/- The same on tests/router/vault, against the premises of `Vault.withdrawal`. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame}

/-- `Vault.plain`. -/
example : tightCode false Verified.code = true := EthlibAudit.scanned

example (ex : Execution cd s Verified.code msg t u g z true) (paid : Funded (start msg t u g) z) :
    Agree (start msg t u g) z (Safe.dispatch cd s) :=
  EthlibAudit.refines ex paid

example (ex : Started cd s Verified.code msg t u g z) (good : z.error = none) :
    Agree (start msg t u g) z (Safe.dispatch cd s) :=
  (EthlibAudit.started ex).2 good
