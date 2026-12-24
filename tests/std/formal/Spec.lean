/- What the locker does, proved from the lemmas that come with the standard
   modules. About the source of `Verified.bytecode`. Where a token is called,
   the answers are those that `Locked` allows: that nobody gets in while the
   lock is taken is a hypothesis there, and what the token did with its own
   books is not said. -/
import Statements
import Tarn.Tx.StdProof
import Tarn.Tx.Rules
import Tarn.Tx.Frame
import Tarn.Tx.Inverse

namespace LockerSpec
open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Std

variable {cd : TxCall} {s t : Own}

/-! ### The owner -/

/-- Nobody but the owner pauses. For anyone else the call reverts with their
    address, whatever `on` is. For the owner it writes the flag alone. -/
theorem setPaused_ends (allowed : Allowed) (on : Bool) :
    Run.wp allowed (setPaused on cd s) fun
      | .returns out t => out = [] ∧ cd.sender = (Locker.owner.field.value s).val ∧
          Locker.paused.field.value t = on ∧ Locker.owner.field.value t = Locker.owner.field.value s ∧
          ∀ q, q ≠ Locker.paused → t.slot q = s.slot q
      | .reverts e => e = OwnableUnauthorizedAccount (Address.ofWord cd.sender) ∧
          cd.sender ≠ (Locker.owner.field.value s).val
      | .halts => cd.static = true
      | _ => False := by
  unfold setPaused
  rw [Ownable.wp_only]
  refine ⟨fun owner => ?_,fun other => ⟨rfl,other⟩⟩
  have kept := Locker.owner.field.address_beside rfl rfl Locker.paused.field.cell s (boolWord on)
    (by cases on <;> decide) (by decide)
  simp only [Cell.written, tx_wp, tx_frame] at kept
  simp +contextual only [owner, kept, tx_storage, tx_wp, tx_frame]

theorem setPaused_refused {on : Bool} (h : cd.sender ≠ (Locker.owner.field.value s).val) :
    setPaused on cd s = .reverts (OwnableUnauthorizedAccount (Address.ofWord cd.sender)) := Ownable.refused h

/-- A transfer that returned was the owner's, to an address that is not zero,
    and that one is the owner now. The flag in the same word is as it was. -/
theorem transferOwnership_result {next : Address} {out : List Nat} (h : transferOwnership next cd s = .pure out t) :
    cd.sender = (Locker.owner.field.value s).val ∧ next.val ≠ 0 ∧ Locker.owner.field.value t = next ∧
      Locker.paused.field.value t = Locker.paused.field.value s := by
  obtain ⟨old,u,moved,rest⟩ := Inverse.ran h
  obtain ⟨owner,some,_,now⟩ := Ownable.transferred rfl rfl moved
  have kept : u = Locker.owner.field.cell.written s next.val := by
    rw [Ownable.transfer_apply rfl,ite_eq_left owner,ite_eq_right some] at moved
    split at moved <;> cases moved
    rfl
  obtain ⟨_,v,logged,done⟩ := Inverse.ran rest
  cases done
  have flag := Locker.paused.field.bool_beside rfl rfl Locker.owner.field.cell s next.val next.bound (by decide)
  rw [Inverse.emitted logged]
  exact ⟨owner,some,now,kept ▸ flag⟩

/-! ### The lock -/

/-- While the lock is taken neither method starts. -/
theorem deposit_reentered {amount : U256} (h : s.temp lock % W ≠ 0) :
    deposit amount cd s = .reverts ReentrancyGuardReentrantCall := ReentrancyGuard.refused h
theorem withdraw_reentered {amount : U256} (h : s.temp lock % W ≠ 0) :
    withdraw amount cd s = .reverts ReentrancyGuardReentrantCall := ReentrancyGuard.refused h

/-- The credit of an account, in slot 3 with the account as the key. -/
def creditSlot (cd : TxCall) (who : Nat) : Nat := hashPair cd who 3
def creditOf (cd : TxCall) (s : Own) (who : Nat) : Nat := s.slot (creditSlot cd who) % W
def totalOf (s : Own) : Nat := s.slot Locker.total % W

/-- A withdrawal that returned took `amount` from the caller's credit and from
    the total, though the token was called in between, and the lock is free
    again. -/
theorem withdraw_ends (amount : U256) (apart : creditSlot cd cd.sender ≠ Locker.total) :
    Run.wp (Locked lock) (withdraw amount cd s) fun
      | .returns out t => out = [] ∧ amount.val ≤ creditOf cd s cd.sender ∧
          creditOf cd t cd.sender = creditOf cd s cd.sender - amount.val ∧
          totalOf t = totalOf s - amount.val ∧ t.temp lock % W = 0
      | .raw .. | .destroys .. => False
      | _ => True := by
  unfold withdraw
  rw [ReentrancyGuard.wp_guarded]
  refine ⟨fun _ => trivial,fun free => ⟨fun _ => trivial,fun live => ?_⟩⟩
  unfold SafeERC20.transfer
  have other : Locker.total ≠ hashPair cd cd.sender 3 := Ne.symm apart
  simp only [creditSlot] at apart
  simp only [other, tx_storage, tx_wp, tx_frame]
  intro enough _ all _
  refine SafeERC20.wp_confirmed trivial (fun _ => trivial) fun left data st added _ ok _ => ?_
  obtain ⟨⟨slot,_⟩,_⟩ := ReentrancyGuard.kept ok rfl
  have credit : st.slot (hashPair cd cd.sender 3) % W = _ := slot _ (Nat.mod_lt _ (by decide))
  have total : st.slot Locker.total % W = _ := slot Locker.total (by decide)
  simp only [apart, tx_frame] at credit total
  simp +contextual only [ReentrancyGuard.leave, creditOf, creditSlot, totalOf, enough, credit, total, tx_wp, tx_frame]

/-- A deposit that returned added `amount` to both, and neither wrapped. The
    token ran before the books changed, and did not change them. -/
theorem deposit_ends (amount : U256) (apart : creditSlot cd cd.sender ≠ Locker.total) :
    Run.wp (Locked lock) (deposit amount cd s) fun
      | .returns out t => out = [] ∧ Locker.paused.field.value s = false ∧
          creditOf cd t cd.sender = creditOf cd s cd.sender + amount.val ∧
          totalOf t = totalOf s + amount.val ∧ t.temp lock % W = 0
      | .raw .. | .destroys .. => False
      | _ => True := by
  unfold deposit
  rw [ReentrancyGuard.wp_guarded]
  refine ⟨fun _ => trivial,fun free => ⟨fun _ => trivial,fun live => ?_⟩⟩
  unfold SafeERC20.transferFrom
  have other : Locker.total ≠ hashPair cd cd.sender 3 := Ne.symm apart
  simp only [creditSlot] at apart
  simp only [tx_storage, tx_wp, tx_frame]
  intro running
  refine SafeERC20.wp_confirmed trivial (fun _ => trivial) fun left data st added _ ok _ => ?_
  obtain ⟨⟨slot,_⟩,_⟩ := ReentrancyGuard.kept ok rfl
  have credit : st.slot (hashPair cd cd.sender 3) % W = s.slot _ % W := slot _ (Nat.mod_lt _ (by decide))
  have total : st.slot Locker.total % W = s.slot _ % W := slot Locker.total (by decide)
  simp +contextual only [of_decide_eq_false running, apart, other, ReentrancyGuard.leave, creditOf, creditSlot, totalOf,
    credit, total, tx_wp, tx_frame]

/-! ### Axioms -/

/-- info: 'LockerSpec.setPaused_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setPaused_ends
/-- info: 'LockerSpec.setPaused_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setPaused_refused
/-- info: 'LockerSpec.transferOwnership_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transferOwnership_result
/-- info: 'LockerSpec.deposit_reentered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deposit_reentered
/-- info: 'LockerSpec.withdraw_reentered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_reentered
/-- info: 'LockerSpec.withdraw_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_ends
/-- info: 'LockerSpec.deposit_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deposit_ends

end LockerSpec
