/- What `--invariant SafeSpec.Safe.open_upheld` proves on tests/router/vault,
   against the premises of `Vault.reopened`: the transient word 0, the lock,
   is 0 after any message that finds it so. The theorem holds of every call,
   so of a message to the vault only its code is asked. -/
import EthlibInvariant

open Osaka Osaka.Tx Tarn.Tx
open EthLib.Base
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

example {b : Address} {c child : Frame} {msg : Msg} (run : ChildRun c msg child)
    (carries : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Carries Verified.code msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (before : (c.state.getTransientStorage b (U256.toBeBytes 0)).toNat = 0) :
    (child.state.getTransientStorage b (U256.toBeBytes 0)).toNat = 0 :=
  (Nat.mod_eq_of_lt (BitVec.isLt _)).symm.trans (EthlibInvariant.invariant_message run aim spares
    (fun inner aim => ⟨carries inner aim,trivial,nofun⟩) ((Nat.mod_eq_of_lt (BitVec.isLt _)).trans before))

example {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate} {g : Nat} {z : Frame}
    (h : Started cd s Verified.code msg t u g z) (good : z.error = none)
    (back : ∀ {c m c' m'}, Sent (start msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Carries Verified.code m')
    (before : s.temp 0 % Tarn.W = 0) :
    (z.state.getTransientStorage msg.currentTarget (U256.toBeBytes 0)).toNat = 0 :=
  (Nat.mod_eq_of_lt (BitVec.isLt _)).symm.trans (EthlibInvariant.invariant_frame h good trivial
    (fun sent inner aim => ⟨back sent inner aim,trivial,nofun⟩) before)
