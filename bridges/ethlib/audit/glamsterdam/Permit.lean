/- The same on tests/permit, which calls ecrecover. The premises on that call
   are `Native`, `Signs` and, for every end of a frame, `Served`. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

example (h : Started cd s Verified.code msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (native : Native (start msg t u g) z) (signs : Signs cd.chain) :
    (Served (start msg t u g) z → Funded (start msg t u g) z → Agree (start msg t u g) z (_root_.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (_root_.dispatch cd s)) :=
  EthlibAudit.started h apart native signs

/-- Without `Served` there is a third end. -/
example (h : Started cd s Verified.code msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (native : Native (start msg t u g) z) (signs : Signs cd.chain)
    (paid : Fuelled (start msg t u g) z) :
    Agree (start msg t u g) z (_root_.dispatch cd s) ∨ SameOutcome (.reverts []) z :=
  EthlibAudit.settles h apart native signs paid

/-- `Signs` holds by definition of the call that the bridge reads off a
    message, so there only `Native` is left. -/
example (h : Started (callOf msg) s Verified.code msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (native : Native (start msg t u g) z) (good : z.error = none) :
    Agree (start msg t u g) z (_root_.dispatch (callOf msg) s) :=
  (EthlibAudit.started h apart native signs_eth).2 good
