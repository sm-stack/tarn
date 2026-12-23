/- The vault of `tests/router/vault` in EthLib. While it pays, no message
   changes its storage or logs in its name, so a withdrawal that returns
   took the amount once. Nothing is assumed of whoever is paid.
   That a message to the vault runs this code stays a hypothesis. The
   vault's ether is not covered. -/
import Bridge.Template
import SafeSpec
import BridgeExamples.VaultRun

namespace Osaka.Tx.Vault
open Tarn hiding dispatch Address U256
open Tarn.Tx EthLib.Base
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

theorem locks : Locks Safe.LOCK Safe.dispatch := ⟨Safe.locks.1,Safe.locks.2⟩

private theorem method_locks (m : External.Method) (mem : m ∈ Safe.dispatch.methods) (xs : ABI.ParamsType m.params) :
    Locks Safe.LOCK fun cd => External.run (m.handler cd.toCall xs) cd :=
  ⟨fun cd s => (Safe.method_good m mem xs cd s).1,fun cd s => (Safe.method_good m mem xs cd s).2⟩
private theorem receive_locks (f : External.Entry) (h : some (External.quiet Safe.got) = some f) : Locks Safe.LOCK f := by
  cases h; exact ⟨fun cd s => (Safe.receive_good cd s).1,fun cd s => (Safe.receive_good cd s).2⟩
private theorem fallback_locks : Locks Safe.LOCK (External.quiet Safe.other) :=
  ⟨fun cd s => (Safe.fallback_good cd s).1,fun cd s => (Safe.fallback_good cd s).2⟩

/-- The one STATICCALL of the vault is open, in `across`. It copies no code. -/
theorem plain : tightCode false SafeRun.code = true := by decide +kernel

private theorem scanned : Scanned false SafeRun.code := by
  rw [← List.append_nil SafeRun.code]; exact .front plain []

/-- Any message sent while the lock is taken, whoever sends it and however
    deep it calls back. -/
theorem untouched {b : Address} {c child : Frame} {msg : Msg} (run : ChildRun c msg child)
    (carries : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Carries SafeRun.code msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (taken : (seen b c.state).temp Safe.LOCK % W = 1) :
    Unmoved b c.state child.state ∧ (child.error = none → own b child.substate = []) := by
  obtain ⟨slot,temp,logs⟩ := Template.locked_sound (fits := fun _ => True) (by decide) method_locks receive_locks
    fallback_locks (fun cd s _ => SafeRun.bytecode cd s) (fun _ _ => trivial) scanned run carries aim spares
    ((Nat.mod_eq_of_lt (BitVec.isLt _)).symm.trans taken)
  exact ⟨⟨slot,temp⟩,logs⟩

/-- A frame of the vault that ran `withdraw` and did not fail. The one thing
    asked of the other frames is that a message to the vault runs its code. -/
theorem withdrawal {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
    {g : Nat} {z : Frame} (ex : Started cd s SafeRun.code msg t u g z) (good : z.error = none)
    (back : ∀ {c m c' m'}, Sent (start msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Carries SafeRun.code m')
    (call : Safe.WithdrawCall cd) (apart : Safe.balanceKey cd cd.sender ≠ Safe.Vault.total) :
    ∃ out p, SameOutcome (.returns out) z ∧ World z.message.currentTarget p z.state z.substate ∧
      Safe.Withdrew cd s (cd.toCall 4) p := by
  obtain ⟨out,p,done,output,world⟩ := Template.locked_run (fits := fun _ => True)
    (post := fun _ p => Safe.Withdrew cd s (cd.toCall 4) p) (by decide) method_locks receive_locks fallback_locks
    (fun cd s _ => SafeRun.bytecode cd s) (fun _ _ => trivial) scanned nofun ex trivial good back
    (Safe.withdraw_entry cd s call apart)
  rw [run_message ⟨g,Nat.le_refl _,ex.eth⟩]
  exact ⟨out,p,output,world,done⟩

private theorem open_same {s t : Own} (same : Own.Same s t) (h : Safe.Open s) : Safe.Open t :=
  (same.temp Safe.LOCK (by decide)).trans h

/-- The lock never stays closed: any message that finds it open leaves it
    open. The vault does not hold this where it pays, so it is no
    `Invariant`, and a callee that comes back in finds the lock closed. -/
theorem reopened {b : Address} {c child : Frame} {msg : Msg} (run : ChildRun c msg child)
    (carries : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Carries SafeRun.code msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (before : (c.state.getTransientStorage b (U256.toBeBytes 0)).toNat = 0) :
    (child.state.getTransientStorage b (U256.toBeBytes 0)).toNat = 0 := by
  have after := Template.invariant_sound (I := Safe.Open) (fits := fun _ => True) open_same
    (fun m mem xs => ⟨open_same,fun cd s => (Safe.method_good m mem xs cd s).1,
      fun cd s h => Safe.method_open m mem xs cd s h⟩)
    (fun f h => by
      cases h
      exact ⟨open_same,fun cd s => (Safe.receive_good cd s).1,fun cd s h => (Safe.other_open cd s h).1⟩)
    ⟨open_same,fun cd s => (Safe.fallback_good cd s).1,fun cd s h => (Safe.other_open cd s h).2⟩
    (fun cd s _ => SafeRun.bytecode cd s) (fun _ _ => trivial) scanned run carries aim spares
    ((Nat.mod_eq_of_lt (BitVec.isLt _)).trans before)
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm.trans after

end Osaka.Tx.Vault
