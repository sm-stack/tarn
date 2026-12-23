/- The same on tests/factory/factory, against the premises of
   `Deploy.deployed`: the wallet's initcode follows the code, and `inspect`
   copies code. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame}

/-- `Deploy.plain`. -/
example : tightCode true Verified.code = true := EthlibAudit.scanned

example (ex : Execution cd s (Verified.code ++ Wallet.initcode) msg t u g z false)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z (Factory.dispatch cd s) :=
  EthlibAudit.succeeds ex guarded success

example (ex : Started cd s (Verified.code ++ Wallet.initcode) msg t u g z)
    (blank : ∀ a, cd.chain.codeAt a = []) (good : z.error = none) :
    Agree (start msg t u g) z (Factory.dispatch cd s) :=
  (EthlibAudit.started blank ex).2 good
