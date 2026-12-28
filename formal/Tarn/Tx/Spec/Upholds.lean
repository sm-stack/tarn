/- An invariant as `tarn audit --ethlib --invariant` takes it: three facts of
   the source, for the calls that a predicate picks. `bridges/ethlib` proves
   from them that the invariant lasts through every message of EthLib, if the
   predicate holds of those that reach the contract. For which calls a contract
   keeps its invariant is what the predicate says, such as that the slots that
   their calldata names are apart.

   `tx_plain` proves the second fact, that a method runs no foreign code as the
   account. No statement of a contract reads this file and compilation does not
   use it. -/
import Tarn.Tx.Reenter
import Tarn.Tx.Rules
import Tarn.Tx.Spec.May

namespace Tarn.Tx

/-- `I` is an invariant of the calls that `ok` picks. -/
structure Upholds (ok : TxCall → Prop) (I : Own → Prop) (entry : TxCall → Own → Run) : Prop where
  /-- It reads the storage alone, and as words. -/
  same : ∀ {s t}, Own.Same s t → I s → I t
  /-- No DELEGATECALL and no CALLCODE. -/
  plain : ∀ cd s, ok cd → (entry cd s).allAsks fun q _ => q.sharesStorage = false
  /-- A call that starts with it ends with it, if each call that it makes with
      it comes back with it. -/
  ends : ∀ cd s, ok cd → I s → (entry cd s).wp (Preserves I) (Leaves I)

/-- An action that makes no DELEGATECALL and no CALLCODE. -/
abbrev Tx.Plain {α : Type} (x : Tx α) : Prop := x.Asks fun q => q.sharesStorage = false

namespace Tx.Plain
variable {α : Type}

theorem call {a v g : Nat} {i : List Nat} : (Tx.call a v g i).Plain := Asks.call rfl
theorem create {v : Nat} {salt : Option Nat} {i : List Nat} : (Tx.create v salt i).Plain := Asks.create rfl
theorem static {a g : Nat} {i : List Nat} : (Tx.static a g i).Plain := fun _ _ => ⟨rfl,fun _ => trivial⟩
theorem gas : Tx.gas.Plain := fun _ _ => ⟨rfl,fun _ => trivial⟩
theorem codeSize {a : Nat} : (Tx.codeSize a).Plain := fun _ _ => ⟨rfl,fun _ => trivial⟩
theorem recover {h v r s : Nat} : (Tx.recover h v r s).Plain := fun cd own => by
  unfold Tx.recover; split <;> trivial
theorem hash {xs : List (Nat × Nat × Nat)} : (Core.hashPacked xs : Tx Nat).Plain := fun _ _ => by
  unfold Core.hashPacked; trivial
theorem bubble {d : List Nat} : (Tx.bubble d : Tx α).Plain := fun _ _ => trivial
theorem replyWord {d : List Nat} {i : Nat} : (Tx.replyWord d i).Plain := fun _ _ => by
  unfold Tx.replyWord; split <;> trivial
theorem reads (x : Tx α) [h : OnlyReads x] : x.Plain := .none fun cd s _ _ _ e => by
  rcases h.ends cd s with ⟨_,_,r⟩ | ⟨_,r⟩ | r <;> cases r.symm.trans e
/-- A view of other contracts. -/
theorem query (x : Query α) : (liftM x : Tx α).Plain := fun cd s => by
  have (r : Asking α) : Asks.go (fun q => q.sharesStorage = false) (r.run s) := by
    induction r with
    | ask q reads next ih => exact ⟨by cases q <;> first | rfl | exact absurd reads (by simp [Question.reads]),ih⟩
    | _ => trivial
  exact this (x cd s)
end Tx.Plain

/-- `tx_plain [f, g]` unfolds the names that a source gave its parts and goes
    through the steps, as `tx_silent` does for an action that asks nothing.
    With `using h` it also takes what `h` says of a part. -/
syntax "tx_plain" " [" ident,* "]" (" using " term,+)? : tactic

macro_rules
  | `(tactic| tx_plain [$fs,*]) => `(tactic| tx_plain [$fs,*] using True.intro)
  | `(tactic| tx_plain [$fs,*] using $hs,*) => do
    let (fs,hs) := (fs.getElems,hs.getElems)
    let opens ← if fs.isEmpty then `(tactic| skip) else `(tactic| unfold $fs*)
    `(tactic| (
      $opens:tactic
      repeat' first
        $[| with_reducible exact $hs]*
        | with_reducible refine Tx.Asks.bind ?_ fun _ => ?_
        | with_reducible refine Tx.Asks.branch ?_ ?_
        | with_reducible first
          | exact Tx.Plain.call | exact Tx.Plain.static | exact Tx.Plain.gas | exact Tx.Plain.codeSize
          | exact Tx.Plain.recover | exact Tx.Plain.hash | exact Tx.Plain.create | exact Tx.Plain.bubble
          | exact Tx.Plain.replyWord
        | exact Tx.Plain.reads _
        | exact @Tx.Silent.any _ _ _ inferInstance
        | exact @Tx.Silent.any _ _ _ Tx.Silent.uint256 | exact @Tx.Silent.any _ _ _ Tx.Silent.address'
        | exact @Tx.Silent.any _ _ _ Tx.Silent.bool | exact @Tx.Silent.any _ _ _ Tx.Silent.uint
        | exact @Tx.Silent.any _ _ _ Tx.Silent.bytes32
        | with_reducible exact Tx.Plain.query _
        | dsimp only))

end Tarn.Tx
