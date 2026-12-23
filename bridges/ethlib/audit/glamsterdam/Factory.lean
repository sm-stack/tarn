/- The same on tests/factory/factory, whose wallet has its initcode behind
   the code. This one makes contracts, so `small` says something of it. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

example : tightCode true Verified.code .glamsterdam = true := EthlibAudit.scanned

example (h : Started cd s (Verified.code ++ Wallet.initcode) msg t u g z) (blank : ∀ a, cd.chain.codeAt a = [])
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) (small : SmallInit (start msg t u g) z) :
    (Funded (start msg t u g) z → Agree (start msg t u g) z (Factory.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (Factory.dispatch cd s)) :=
  EthlibAudit.started blank h apart small
