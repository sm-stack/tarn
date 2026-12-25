/- The bridge at Glamsterdam, apart from `AxiomsCheck` so that neither replay
   holds both forks. The proofs are the same: each theorem of the bridge is
   stated once for a fork and its meter, and these are what it gives there. -/
import Bridge
import Bridge.Create
import Bridge.Drive
import Bridge.Template
import Bridge.Upheld
import Bridge.RecoverExample

open Osaka Osaka.Tx EthLib.Execution.Evm

/- What a general theorem asks of a fork and of its meter. -/
example : Late .glamsterdam := inferInstance
example : LawfulGasMeter StateGasMeter := inferInstance
example : Exact StateGasMeter := inferInstance

/- The meter follows from the fork. A frame of Glamsterdam that counts gas as
   Osaka does would make `unspilt` hold by `rfl`, so no theorem takes one. -/
example (msg : Glamsterdam.Msg) (t : EthLib.Execution.State.TransactionState) (u : Substate) (g : Nat) :
    Glamsterdam.Frame := start msg t u g
example {Meter : Type} [Metered .glamsterdam Meter] : Meter = StateGasMeter := Metered.glamsterdam

/--
error: failed to synthesize instance of type class
  Metered EthLib.Base.Fork.glamsterdam Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Metered .glamsterdam Nat := inferInstance

/--
error: failed to synthesize instance of type class
  Metered EthLib.Base.Fork.glamsterdam Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (cd : Tarn.Tx.TxCall) (s : Tarn.Tx.Own) (code : List Nat) (msg : Glamsterdam.Msg)
    (t : EthLib.Execution.State.TransactionState) (u : Substate) (g : Nat) (z : Evm .glamsterdam Nat) :
    Prop := Execution cd s code msg t u g z true

/--
error: failed to synthesize instance of type class
  Metered EthLib.Base.Fork.glamsterdam Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (cd : Tarn.Tx.TxCall) (s : Tarn.Tx.Own) (code : List Nat) (msg : Glamsterdam.Msg)
    (t : EthLib.Execution.State.TransactionState) (u : Substate) (g : Nat) (z : Evm .glamsterdam Nat) :
    Prop := Started cd s code msg t u g z

/--
error: failed to synthesize instance of type class
  Metered EthLib.Base.Fork.glamsterdam Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example {e z : Evm .glamsterdam Nat} {r : Tarn.Tx.Run} (ag : Agree e z r) := ag.wp_falls

/-- info: 'Osaka.runs_refines_ethlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.runs_refines_ethlib

/-- info: 'Osaka.no_oog_forgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.no_oog_forgery

/-- info: 'Osaka.runs_refines_ethlib_glamsterdam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.runs_refines_ethlib_glamsterdam

/-- info: 'Osaka.no_oog_forgery_under_arbitrary_gas_glamsterdam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.no_oog_forgery_under_arbitrary_gas_glamsterdam

/-- info: 'Osaka.Tx.runs_refines_ethlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.runs_refines_ethlib

/-- info: 'Osaka.Tx.no_oog_forgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.no_oog_forgery

/-- info: 'Osaka.Tx.runs_refines_ethlib_glamsterdam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.runs_refines_ethlib_glamsterdam

/-- info: 'Osaka.Tx.no_oog_forgery_under_arbitrary_gas_glamsterdam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.no_oog_forgery_under_arbitrary_gas_glamsterdam

/-- info: 'Osaka.Tx.halt_rejected_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.halt_rejected_at

/-- info: 'Osaka.Tx.static_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.static_no_commit

/-- info: 'Osaka.Tx.child_oog_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.child_oog_no_commit

/-- info: 'Osaka.Tx.creation_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.creation_installs

/-- info: 'Osaka.Tx.destroy_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.destroy_ends

/-- info: 'Osaka.Tx.locked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.locked_sound

/-- info: 'Osaka.Tx.invariant_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.invariant_sound

/-- info: 'Osaka.Tx.upheld_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.upheld_message

/-- info: 'Osaka.Tx.upheld_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.upheld_frame

/-- info: 'Osaka.Tx.locked_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.locked_run

/-- info: 'Osaka.Tx.invariant_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.invariant_run

/-- info: 'Osaka.Tx.Agree.wp_gas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Agree.wp_gas

/-- info: 'Osaka.Tx.plain_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.plain_matches

/-- info: 'Osaka.Tx.plain_discipline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.plain_discipline

/-- info: 'Osaka.Tx.Started.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Started.execution

/-- info: 'Osaka.Tx.Started.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Started.guarded

/-- info: 'Osaka.Tx.factory_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.factory_installs

/-- info: 'Osaka.Tx.Template.locked_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.locked_run

/-- info: 'Osaka.Tx.Template.invariant_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.invariant_run

/-- info: 'Osaka.Tx.Template.factory_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Template.factory_run

/-- info: 'Osaka.Tx.Drive.Trace.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Drive.Trace.small

/-- info: 'Osaka.Tx.halt_rejected_glamsterdam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.halt_rejected_glamsterdam

/-- info: 'Osaka.Tx.plain_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.plain_small

/-- info: 'Osaka.Tx.Scanned.any' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Osaka.Tx.Scanned.any

/-- info: 'Osaka.Tx.Scanned.modest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Scanned.modest

/-- info: 'Osaka.Tx.Execution.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Execution.small

/-- info: 'Osaka.Tx.Started.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.Started.small

/-- info: 'Osaka.Metered.glamsterdam' does not depend on any axioms -/
#guard_msgs in
#print axioms Osaka.Metered.glamsterdam

-- The label pass and what it gives, at Glamsterdam.
example {cd : Tarn.Tx.TxCall} {s : Tarn.Tx.Own} {msg : Glamsterdam.Msg}
    {t : EthLib.Execution.State.TransactionState} {u : Substate} {g : Nat} {z : Glamsterdam.Frame}
    {front tail : List Nat} {labels : Labels} {out : Tarn.Tx.Run}
    (read : flowCode labels false front (makes := false) = true)
    (h : Started cd s (front ++ tail) msg t u g z) (model : Tarn.Tx.Runs cd s (front ++ tail) out)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (native : Native (start msg t u g) z) (signs : Signs cd.chain) :
    Discipline (start msg t u g) z ∧ SmallInit (start msg t u g) z ∧
    (Fuelled (start msg t u g) z → Agree (start msg t u g) z out ∨ SameOutcome (.reverts []) z) :=
  have first := labelled_start h.bytesEq.symm read
  have small := label_small read first (fun _ => native) rfl
  have : Apart .glamsterdam msg.currentTarget := ⟨fun _ => apart⟩
  ⟨label_discipline read first fun _ => native,small,h.settles rfl read nofun model small native signs⟩

-- Without `calls` the pass takes no closed call, and nothing is asked of one.
example {msg : Glamsterdam.Msg} {t : EthLib.Execution.State.TransactionState} {u : Substate} {g : Nat}
    {z : Glamsterdam.Frame} {front tail : List Nat} {labels : Labels} (same : bytes msg.code = front ++ tail)
    (read : flowCode labels false front (makes := false) (calls := false) = true) :
    Discipline (start msg t u g) z ∧ SmallInit (start msg t u g) z ∧ Matches ethChain (start msg t u g) z true :=
  have ok : Scanned false (bytes msg.code) .glamsterdam (makes := false) := same ▸ .flow read tail
  ⟨plain_discipline ok.any,plain_small ok,plain_matches ok.any nofun⟩

/-- info: 'Osaka.Tx.RecoverExample.premises_hold_glamsterdam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.Tx.RecoverExample.premises_hold_glamsterdam
