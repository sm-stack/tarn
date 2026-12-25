/- The same on benchmarks/morpho-blue: built for size, with an immutable word
   behind the code, a call of ecrecover and calls of unknown code. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

variable {data : List Nat}

example : flowCode EthlibAudit.labels false Verified.code (makes := false) = true := EthlibAudit.scanned

example (size : data.length = 32*1) (own : cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ data)
    (h : Started cd s (Verified.code ++ data) msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (native : Native (start msg t u g) z) (signs : Signs cd.chain) :
    (Served (start msg t u g) z → Funded (start msg t u g) z → Agree (start msg t u g) z (_root_.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (_root_.dispatch cd s)) :=
  EthlibAudit.started size own h apart native signs

example (size : data.length = 32*1) (own : cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ data)
    (h : Started cd s (Verified.code ++ data) msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (native : Native (start msg t u g) z) (signs : Signs cd.chain)
    (paid : Fuelled (start msg t u g) z) :
    Agree (start msg t u g) z (_root_.dispatch cd s) ∨ SameOutcome (.reverts []) z :=
  EthlibAudit.settles size own h apart native signs paid
