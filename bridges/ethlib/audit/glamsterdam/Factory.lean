/- The same on tests/factory/factory, whose wallet has its initcode behind
   the code. This one makes contracts, so `small` stays a premise,
   written out here. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

example : tightCode true Verified.code .glamsterdam = true := EthlibAudit.scanned

example (h : Started cd s (Verified.code ++ Wallet.initcode) msg t u g z) (blank : ∀ a, cd.chain.codeAt a = [])
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (small : ∀ ⦃e⦄, Visit (start msg t u g) z e z → e.running = true →
      Fetches e .create ∨ Fetches e .create2 → ∀ len, e.stack.val[2]? = some len → len.toNat ≤ 49152) :
    (Funded (start msg t u g) z → Agree (start msg t u g) z (Factory.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (Factory.dispatch cd s)) :=
  EthlibAudit.started blank h apart (fun _ => small)
