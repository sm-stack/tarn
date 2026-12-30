/- What the wallet's constructor leaves, and that nobody but the owner sends
   its ether on or ends it. Which address it has and that the code is
   installed there is for the bridge. -/
import Wallet
import Tarn.Tx.Cases
import Tarn.Tx.Rules

set_option maxRecDepth 16000

namespace Wallet
open Tarn hiding dispatch
open Tarn.Tx

private theorem addr_val {n : Nat} (h : n < 2^160) : (Address.ofWord n).val = n := by
  exact and_mask 160 _ h

/-- Any runtime `image` with one owner after it. The creation frame writes
    slot 0 and returns the image. -/
theorem created {image : List Nat} (bytes : ∀ b ∈ image, b < 256) (owner : Address) (cd : TxCall) (s : Own)
    (free : callValue cd.toCall = 0) (live : cd.static = false) :
    returnedBytes (create image (wordsBytes [owner.val]) cd s) = some (image,s.sstore 0 owner.val) := by
  have value (k : Nat → External.Entry) : (Core.callValue >>= k) cd s = k (callValue cd.toCall) cd s := by
    unfold Core.callValue; rfl
  have a0 : wordAt (wordsBytes [owner.val]) 0 = owner.val :=
    (List.append_nil (wordsBytes [owner.val]) ▸ wordAt_words [] [owner.val] 0 (Nat.zero_lt_succ 0)).trans
      (Nat.mod_eq_of_lt (Nat.lt_trans owner.bound (by decide)))
  have le : owner.val ≤ 2^160-1 := Nat.le_of_lt_succ owner.bound
  have eq : create image (wordsBytes [owner.val]) cd s = deploy image [] cd (s.sstore 0 owner.val) := by
    simp only [create,Constructor.unpaid,value,free,Constructor.addr,codeArg,a0,le,construct,Book.owner.set,tx_field,
      Tx.bind_apply,req_apply,Run.bind,decide_true,ite_true,sstore,write,live,Bool.false_eq_true,ite_false,
      addr_val owner.bound]
  rw [eq,returned_deploy bytes,wordsBytes,List.append_nil]

private theorem stranger {β : Type} {s : Own} {cd : TxCall} (h : cd.sender ≠ wand (s.slot 0 % W) (2^160-1))
    (k : Tx β) : (onlyOwner >>= fun _ => k) cd s = .reverts [] := by
  rw [Tx.bind_apply]
  change Run.bind ((Core.req (decide (cd.sender = wand (s.slot 0 % W) (2^160-1))) [] : Tx Unit) cd s) _ = _
  rw [req_apply,ite_eq_right (by simpa using h)]
  rfl

/-- For anyone but the owner, whatever else the call says. -/
theorem owner_only {s : Own} {cd : TxCall} (h : cd.sender ≠ wand (s.slot 0 % W) (2^160-1)) (to heir : Address)
    (amount : U256) : pay to amount cd s = .reverts [] ∧ close heir cd s = .reverts [] :=
  ⟨stranger h _,stranger h _⟩

/-- The owner's `close` ends the account and names the heir. -/
theorem closed {s : Own} {cd : TxCall} (h : cd.sender = wand (s.slot 0 % W) (2^160-1)) (live : cd.static = false)
    (heir : Address) : close heir cd s = .destroys heir.val s := by
  unfold close
  rw [Tx.bind_apply]
  change Run.bind ((Core.req (decide (cd.sender = wand (s.slot 0 % W) (2^160-1))) [] : Tx Unit) cd s) _ = _
  rw [req_apply,ite_eq_left (by simpa using h)]
  change destroy heir.val cd s = _
  unfold destroy
  rw [live,Nat.mod_eq_of_lt heir.bound]
  rfl

/-- info: 'Wallet.created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms created

/-- info: 'Wallet.owner_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owner_only

/-- info: 'Wallet.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms closed

end Wallet
