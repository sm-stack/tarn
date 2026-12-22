/- The vault of `tests/router/vault` in EthLib. While it pays, no message
   changes its storage or logs in its name, so a withdrawal that returns
   took the amount once. Nothing is assumed of whoever is paid.
   That a message to the vault runs this code stays a hypothesis. The
   vault's ether is not covered. -/
import Bridge.Scan
import SafeSpec
import Bridge.VaultRun

namespace Osaka.Tx.Vault
open Tarn hiding dispatch Address U256
open Tarn.Tx EthLib.Base
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

theorem locks : Locks Safe.LOCK Safe.dispatch := ⟨Safe.locks.1,Safe.locks.2⟩

/-- The one STATICCALL of the vault is open, in `across`. It copies no code. -/
theorem plain : plainCode false SafeRun.code = true := by decide +kernel

/-- Any message sent while the lock is taken, whoever sends it and however
    deep it calls back. -/
theorem untouched {b : Address} {c child : Frame} {msg : Msg} (run : ChildRun c msg child)
    (carries : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Carries SafeRun.code msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (taken : (seen b c.state).temp Safe.LOCK % W = 1) :
    Unmoved b c.state child.state ∧ (child.error = none → own b child.substate = []) :=
  locked_sound (by decide) SafeRun.bytecode locks run
    (fun inner aim => plain_faithful plain (carries inner aim)) aim spares taken

/-- A frame of the vault that ran `withdraw` and did not fail. The one thing
    asked of the other frames is that a message to the vault runs its code. -/
theorem withdrawal {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
    {g : Nat} {z : Frame} (ex : Started cd s SafeRun.code msg t u g z) (good : z.error = none)
    (back : ∀ {c m c' m'}, Sent (start msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Carries SafeRun.code m')
    (call : Safe.WithdrawCall cd) (apart : Safe.balanceKey cd cd.sender ≠ Safe.Vault.total) :
    ∃ out p, SameOutcome (.returns out) z ∧ World z.message.currentTarget p z.state z.substate ∧
      Safe.Withdrew cd s (cd.toCall 4) p := by
  obtain ⟨x,hx,ended⟩ := locked_run (by decide) SafeRun.bytecode locks (ex.outer plain nofun back) good
    (Safe.withdraw_entry cd s call apart)
  cases x with
  | returns out p => exact ⟨out,p,ended.1,ended.2,hx⟩
  | reverts bs => have bad := ended.error; rw [good] at bad; cases bad
  | halts => exact absurd good ended
  | raw | destroys => cases hx

end Osaka.Tx.Vault
