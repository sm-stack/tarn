/- The vault of `tests/router/vault` in EthLib. While it pays, no message
   changes its storage or logs in its name, so a withdrawal that returns
   took the amount once. Nothing is assumed of whoever is paid.
   What `Faithful` and `Outer` ask of a message to the vault stays a
   hypothesis: it runs this code and its closed calls match (there are
   none). The vault's ether is not covered. -/
import Bridge.Reentry
import SafeSpec
import Bridge.VaultRun

namespace Osaka.Tx.Vault
open Tarn hiding dispatch Address U256
open Tarn.Tx EthLib.Base
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

theorem locks : Locks Safe.LOCK Safe.dispatch := ⟨Safe.locks.1,Safe.locks.2⟩

/-- Any message sent while the lock is taken, whoever sends it and however
    deep it calls back. -/
theorem untouched {b : Address} {c child : Frame} {msg : Msg} (run : ChildRun c msg child)
    (faithful : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Faithful SafeRun.code c' msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (taken : (seen b c.state).temp Safe.LOCK % W = 1) :
    Unmoved b c.state child.state ∧ (child.error = none → own b child.substate = []) :=
  locked_sound (by decide) SafeRun.bytecode locks run faithful aim spares taken

/-- A frame of the vault that ran `withdraw` and did not fail. -/
theorem withdrawal {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
    {g : Nat} {z : Frame} (ex : Outer SafeRun.code cd s msg t u g z) (good : z.error = none)
    (call : Safe.WithdrawCall cd) (apart : Safe.balanceKey cd cd.sender ≠ Safe.Vault.total) :
    ∃ out p, SameOutcome (.returns out) z ∧ World z.message.currentTarget p z.state z.substate ∧
      Safe.Withdrew cd s (cd.toCall 4) p := by
  obtain ⟨x,hx,ended⟩ := locked_run (by decide) SafeRun.bytecode locks ex good
    (Safe.withdraw_entry cd s call apart)
  cases x with
  | returns out p => exact ⟨out,p,ended.1,ended.2,hx⟩
  | reverts bs => have bad := ended.error; rw [good] at bad; cases bad
  | halts => exact absurd good ended
  | raw | destroys => cases hx

end Osaka.Tx.Vault
