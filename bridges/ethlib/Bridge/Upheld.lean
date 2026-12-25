/- An invariant that a contract keeps for some calls (`Upholds` of
   `Tarn.Tx.Spec.Upholds`) in EthLib. `Template.invariant_run` asks it of every
   call that there is. Here each message that reaches the contract has to be one
   of those that the predicate `ok` picks, which is a premise about the run.

   `upheld_frame` is about a frame of the contract itself, `upheld_message`
   about any message, whoever sends it. Neither assumes anything of the
   contracts that are called but for the messages that they send back.

   What stays a premise, for each message to the contract at any depth:
   - `Picked.code`: it runs the contract's code.
   - `Picked.ok`: the predicate holds of the call that it is.
   - `Picked.native`: only for code that calls ecrecover, that the precompile is
     at address 1.
   And of the contract itself that the message creates none at its address
   (`Spares`). The ether of the contract and the transaction around the message
   are not covered. -/
import Bridge.Scan
import Tarn.Tx.Spec.Upholds

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

variable {ok : TxCall → Prop} {I : Own → Prop}
  {entry : TxCall → Own → Run} {copies calls : Bool} {code : List Nat}
  {fits : TxCall → Prop}

/-- A message as a call of the model, whose chain function has the code of the
    account, or none at all for code that copies an account's. -/
def calledBy (copies : Bool) (msg : Message fork) : TxCall := if copies then callOf msg else heldOf msg

/-- What is asked of a message to the contract. -/
structure Picked (ok : TxCall → Prop) (copies calls : Bool) (code : List Nat) (c : Evm fork Meter)
    (msg : Message fork) : Prop where
  code : Carries code msg
  ok : ok (calledBy copies msg)
  native : calls = true → Natives c msg

/-- Each creation of a run is within the limit of the model. `Tiny.osaka` and
    `Tiny.scanned` prove it. -/
def Tiny (fork : Fork) (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter] [Late fork]
    [Metered fork Meter] (calls : Bool) (code : List Nat) : Prop :=
  ∀ {msg : Message fork} {t u g} {z : Evm fork Meter}, code = bytes msg.code →
    (calls = true → Native (start msg t u g) z) → RunsFrame (start msg t u g) z → SmallInit (start msg t u g) z

theorem Tiny.osaka : Tiny .fusaka Nat calls code := fun _ _ _ => .osaka
theorem Tiny.scanned (scan : Scanned copies code fork (makes := false) (calls := calls)) :
    Tiny fork Meter calls code := fun same native _ => plain_small (same ▸ scan) native
theorem Tiny.modest [m : Modest fork Meter code] : Tiny fork Meter calls code := fun same _ run => m.small same run

/-! The bridge takes an invariant of every call of an entry. So the entry is cut
down to the calls that `ok` picks. `fits` is what the bytecode theorem asks of a
call, such as the account's own code for immutables, and `fit` gives it for the
messages. -/

open Classical in
private noncomputable def cut (ok : TxCall → Prop) (entry : TxCall → Own → Run) (cd : TxCall) (s : Own) : Run :=
  if ok cd then entry cd s else .halts

private theorem cut_keeps (h : Upholds ok I entry) : Keeps I (cut ok entry) where
  same := h.same
  plain cd s := by unfold cut; split <;> first | exact h.plain cd s ‹_› | trivial
  ends cd s i := by unfold cut; split <;> first | exact h.ends cd s ‹_› i | trivial

private theorem cut_runs (runs : ∀ cd s, fits cd → Runs cd s code (entry cd s)) (cd : TxCall) (s : Own)
    (h : ok cd ∧ fits cd) : Runs cd s code (cut ok entry cd s) := by
  unfold cut; rw [ite_eq_left h.1]; exact runs cd s h.2

private theorem picked_faithful {c : Evm fork Meter} {msg : Message fork}
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (scan : Scanned copies code fork (calls := calls)) (tiny : Tiny fork Meter calls code)
    (h : Picked ok copies calls code c msg) :
    Faithful (fun cd => ok cd ∧ fits cd) code c msg := by
  refine ⟨h.code.1,h.code.2,fun s enters => ?_⟩
  have native (on) := h.native on _ enters
  have scan := h.code.2 ▸ scan
  have picked := h.ok
  have held : (heldOf msg).chain.codeAt ((heldOf msg).self % 2^160) = code := by
    rw [h.code.2]; exact ite_eq_left (env (Meter := Meter) msg s.state s.substate 0).self
  unfold calledBy at picked
  cases copies with
  | true => cases enters <;> exact ⟨callOf msg,env ..,⟨picked,fit _ nofun⟩,
      fun _ run => ⟨plain_matches scan (fun _ _ => rfl) (native · _ run) fun _ => rfl,
        plain_discipline scan (native · _ run),tiny h.code.2 (native · _ run) run⟩⟩
  | false => cases enters <;> exact ⟨heldOf msg,held_env ..,⟨picked,fit _ fun _ => held⟩,
      fun _ run => ⟨plain_matches scan nofun (native · _ run) fun _ => rfl,
        plain_discipline scan (native · _ run),tiny h.code.2 (native · _ run) run⟩⟩

/-- Every message leaves the invariant as it found it: a call of the contract,
    and one of anybody who calls it back, at any depth. One that fails does
    too, since EthLib puts the state back. -/
theorem upheld_message {b : Address} {c child : Evm fork Meter} {msg : Message fork} [Apart fork b]
    (upheld : Upholds ok I entry) (runs : ∀ cd s, fits cd → Runs cd s code (entry cd s))
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (scan : Scanned copies code fork (calls := calls)) (tiny : Tiny fork Meter calls code)
    (run : ChildRun c msg child) (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (picked : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Picked ok copies calls code c' msg')
    (before : I (seen b c.state)) : I (seen b child.state) :=
  invariant_sound (cut_runs runs) (cut_keeps upheld) run
    (fun inner aim => picked_faithful fit scan tiny (picked inner aim)) aim spares before

/-- A frame of the contract that succeeds ends with the invariant that it
    started with. -/
theorem upheld_frame {cd : TxCall} {s : Own} {msg : Message fork} {t : TransactionState} {u : Substate} {g : Nat}
    {z : Evm fork Meter} [Apart fork msg.currentTarget]
    (upheld : Upholds ok I entry) (runs : ∀ cd s, fits cd → Runs cd s code (entry cd s))
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (scan : Scanned copies code fork (calls := calls)) (tiny : Tiny fork Meter calls code)
    (blank : copies = true → ∀ a, cd.chain.codeAt a = []) (covered : fits cd)
    (ex : Started cd s code msg t u g z) (good : z.error = none) (mine : ok cd)
    (native : calls = true → Native (start msg t u g) z) (signs : calls = true → Signs cd.chain)
    (picked : ∀ {c m c' m'}, Sent (start (Meter := Meter) msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Picked ok copies calls code c' m')
    (before : I s) : I (seen msg.currentTarget z.state) := by
  have kept := cut_keeps upheld
  have loop : RunsFrame (start msg t u g) z := ⟨g,start_held ..,ex.eth⟩
  have outer : Outer (fun cd => ok cd ∧ fits cd) code cd s msg t u g z :=
    { ex.execution scan blank native signs with
      guarded := ex.guarded scan native
      covered := ⟨mine,covered⟩
      faithful := fun sent inner aim => picked_faithful fit scan tiny (picked sent inner aim)
      small := tiny ex.bytesEq native loop }
  obtain ⟨x,hx,ended⟩ := keeps_run (cut_runs runs) kept outer good (kept.ends cd s before)
  rw [run_message loop] at ended
  cases x with
  | returns _ p | raw _ p => exact upheld.same ended.2.same hx
  | reverts bs => have bad := ended.error; rw [good] at bad; cases bad
  | halts => exact absurd good ended
  | destroys _ p => exact upheld.same ended.same hx

end Osaka.Tx
