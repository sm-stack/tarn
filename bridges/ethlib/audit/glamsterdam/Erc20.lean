/- `tarn audit --ethlib --fork glamsterdam` on tests/erc20: the generated
   theorems have these types. `make check-ethlib-glamsterdam` runs this file
   in the generated package. The two premises of the fork are written out. -/
import EthlibAudit

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Execution.Evm (Substate StateGasMeter SYSTEM_ADDRESS)
open EthLib.Execution.State (TransactionState)

variable {cd : TxCall} {s : Own} {msg : EthLib.Execution.Evm.Message .glamsterdam}
  {t : TransactionState} {u : Substate} {g : Nat} {z : EthLib.Execution.Evm.Evm .glamsterdam StateGasMeter}

example (ex : Execution cd s Verified.code msg t u g z true)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (small : ∀ ⦃e⦄, Visit (start msg t u g) z e z → e.running = true →
      Fetches e .create ∨ Fetches e .create2 → ∀ len, e.stack.val[2]? = some len → len.toNat ≤ 49152)
    (paid : Funded (start msg t u g) z) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  EthlibAudit.refines ex apart (fun _ => small) paid

example (ex : Execution cd s Verified.code msg t u g z false)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) (small : SmallInit (start msg t u g) z)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  EthlibAudit.succeeds ex apart small guarded success

example (h : Started cd s Verified.code msg t u g z)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) (small : SmallInit (start msg t u g) z) :
    (Funded (start msg t u g) z → Agree (start msg t u g) z (_root_.dispatch cd s)) ∧
    (z.error = none → Agree (start msg t u g) z (_root_.dispatch cd s)) :=
  EthlibAudit.started h apart small
