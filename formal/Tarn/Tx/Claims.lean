/- What a Spec claims of a method: how each call ends that starts with `P`.
   Definitions only. Each claim names the answers that it lets other contracts
   give, and with none of them it holds of every method. Whether the frame is
   static, what the call pays and which slots are apart is for `P` to say.
   `Spec/Auto` proves such claims and carries them to the bytecode. -/
import Tarn.Tx.Answers

namespace Tarn.Tx
variable {α : Type}

/-- Every answer of every kind. -/
def Allowed.any : Allowed := fun _ _ _ => True

/-- Along the answers that `allowed` has, each path returns a value and a state
    with `returned`, or ends in another way with `other`. -/
def RunWith.ends (allowed : Allowed) (r : RunWith α) (returned : α → Own → Prop) (other : Resolved → Prop) : Prop :=
  match r with
  | .pure a s => returned a s
  | .raw d s => other (.raw d s)
  | .reverts d => other (.reverts d)
  | .halts => other .halts
  | .destroys to s => other (.destroys to s)
  | .ask q s k => ∀ a, allowed q s a → ends allowed (k a) returned other

namespace Tx

/-- A call with `P` returns, and what it returns and leaves has `Q`. -/
def Succeeds (allowed : Allowed) (P : TxCall → Own → Prop) (x : Tx α) (Q : TxCall → Own → α → Own → Prop) : Prop :=
  ∀ cd s, P cd s → (x cd s).ends allowed (Q cd s) fun _ => False

/-- A call with `P` that returns has `Q`. It may revert or halt instead, so a
    method that always does has every such claim. -/
def OnSuccess (allowed : Allowed) (P : TxCall → Own → Prop) (x : Tx α) (Q : TxCall → Own → α → Own → Prop) : Prop :=
  ∀ cd s, P cd s → (x cd s).ends allowed (Q cd s) fun | .reverts _ | .halts => True | _ => False

/-- Returned values agree with the reference on the initial frame. -/
abbrev Refines (allowed : Allowed) (P : TxCall → Own → Prop) (x : Tx α)
    (spec : TxCall → Own → α) : Prop :=
  OnSuccess allowed P x (fun cd s r _ => r = spec cd s)

/-- Every allowed path returns the value of the reference. -/
abbrev RefinesTotal (allowed : Allowed) (P : TxCall → Own → Prop) (x : Tx α)
    (spec : TxCall → Own → α) : Prop :=
  Succeeds allowed P x (fun cd s r _ => r = spec cd s)

/-- A call with `P` reverts, with any bytes. A write in a static frame halts,
    which is no revert. -/
def Reverts (allowed : Allowed) (P : TxCall → Own → Prop) (x : Tx α) : Prop :=
  ∀ cd s, P cd s → (x cd s).ends allowed (fun _ _ => False) fun | .reverts _ => True | _ => False

/-- A call with `P` reverts with exactly these bytes. -/
def RevertsWith (allowed : Allowed) (P : TxCall → Own → Prop) (x : Tx α) (e : TxCall → Own → List Nat) : Prop :=
  ∀ cd s, P cd s → (x cd s).ends allowed (fun _ _ => False) fun | .reverts d => d = e cd s | _ => False

/-- A call with `P` that starts with `I` and commits ends with it, if each call
    that it makes with `I` comes back with it. -/
def Keeps (I : Own → Prop) (P : TxCall → Own → Prop) (x : Tx α) : Prop :=
  ∀ cd s, P cd s → I s → (x cd s).ends (Preserves I) (fun _ t => I t) (Leaves I)

end Tx
end Tarn.Tx
