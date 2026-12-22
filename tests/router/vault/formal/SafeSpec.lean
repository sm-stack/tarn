/- What the lock of the vault is worth. While it is 1 no call of the contract
   changes its storage or logs, whatever its own callees do (`locks`). And a
   withdrawal that returns took the amount from the caller and from the total
   once, given that the payment came back with the storage untouched, which
   `bridges/ethlib` proves of every callee. Ether is not covered: that the
   account can pay is the callers' to know, and a payment that fails reverts. -/
import Safe
import Tarn.Tx.Rules
import Tarn.Tx.Frame

set_option maxRecDepth 16000

namespace Safe
open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.External

private abbrev plain : Question → Prop := fun q => q.sharesStorage = false

/-- What the lock asks of one run. -/
private def Good (s : Own) (r : Run) : Prop :=
  r.allAsks (fun q _ => plain q) ∧ (s.temp LOCK % W = 1 → s.logs = [] →
    r.wp (Locked LOCK) (Leaves fun t => Own.Same s t ∧ t.logs = []))

private theorem still {s : Own} {r : Run} (asks : r.allAsks fun q t => plain q ∧ t = s)
    (h : r.wp (Locked LOCK) (Leaves (· = s))) : Good s r := by
  constructor
  · clear h
    induction r with
    | ask q t k ih => exact ⟨asks.1.1,fun a => ih a (asks.2 a)⟩
    | _ => trivial
  · intro _ none
    exact Run.wp_mono (fun _ _ _ h => h) (fun x hx => by
      cases x <;> first | trivial | (cases hx; exact ⟨.refl,none⟩)) h

private theorem view_good {α : Type} (x : View α) (f : α → List Nat) (cd : TxCall) (s : Own) :
    Good s ((x.toTx >>= fun a => pure (f a)) cd s) := by
  rw [Tx.bind_apply]
  rcases View.preserves x cd s with ⟨a,h⟩ | ⟨e,h⟩ <;> rw [h]
  · exact ⟨trivial,fun _ none => ⟨.refl,none⟩⟩
  · exact ⟨trivial,fun _ _ => trivial⟩

private theorem credit_asks : credit.Silent := by
  tx_silent [credit, Vault.balances.set, Vault.total.set, Deposited.emit]

private theorem withdraw_asks (amount : U256) : Tx.Asks plain (withdraw amount) := by
  unfold withdraw Vault.balances.set Vault.total.set Withdrawn.emit
  repeat' first | exact .call rfl | exact Tx.Silent.any | refine .bind ?_ fun _ => ?_

/-- The lock's word is read before anything else. -/
private theorem after_credit (k : U256 → Tx (List Nat)) (hk : ∀ a, (k a).Silent)
    (cd : TxCall) (s : Own) : Good s ((credit >>= k) cd s) :=
  ⟨Tx.Asks.ofRun (credit_asks.bind hk).any cd s,fun taken _ => by simp only [credit, taken, tx_wp, tx_frame]⟩

private theorem dispatch_good (cd : TxCall) (s : Own) : Good s (dispatch cd s) := by
  have := credit_asks
  unfold dispatch
  refine route_all (fun e => ⟨trivial,fun _ _ => trivial⟩) ?_ ?_ ?_
  · intro m mem xs
    simp only [dispatch.methods,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact after_credit (fun x => pure [x.val]) (fun _ => inferInstance) cd s
    · refine ⟨(withdraw_asks _).ofRun cd s,fun taken _ => ?_⟩
      change Run.wp _ (withdraw xs.1 cd s) _
      simp only [withdraw, taken, tx_wp, tx_frame]
    · exact view_good total (fun x => [x.val]) cd s
    · exact view_good (balanceOf xs.1) (fun x => [x.val]) cd s
    · exact have h := (Query.preserves (across xs.1 xs.2.1) cd s).keeps (Locked LOCK); still h.1 h.2
  · intro f h
    cases h
    rw [show quiet got = credit >>= fun _ => pure [] from Tx.bind_assoc ..]
    exact after_credit (fun _ => pure []) (fun _ => inferInstance) cd s
  · have silent : (other >>= fun _ => (pure [] : Tx (List Nat))).Silent := by tx_silent [other]
    refine ⟨silent.any.ofRun cd s,fun taken _ => ?_⟩
    change Run.wp _ ((other >>= fun _ => pure []) cd s) _
    simp +contextual only [other, credit, taken, tx_wp, tx_frame]

theorem locks : (∀ cd s, Run.allAsks (fun q _ => q.sharesStorage = false) (dispatch cd s)) ∧
    ∀ cd s, s.temp LOCK % W = 1 → s.logs = [] →
      Run.wp (Locked LOCK) (dispatch cd s) (Leaves fun t => Own.Same s t ∧ t.logs = []) :=
  ⟨fun cd s => (dispatch_good cd s).1,fun cd s => (dispatch_good cd s).2⟩

/-! ### A withdrawal that returns -/

/-- The slot of an account's balance. -/
def balanceKey (cd : TxCall) (who : Nat) : Nat := hashPair cd who 1

/-- `t` is `s` after one withdrawal of `n` by the caller. -/
structure Withdrew (cd : TxCall) (s : Own) (n : Nat) (t : Own) : Prop where
  covered : n ≤ s.slot (balanceKey cd cd.sender) % W ∧ n ≤ s.slot Vault.total % W
  balance : t.slot (balanceKey cd cd.sender) % W = s.slot (balanceKey cd cd.sender) % W - n
  total : t.slot Vault.total % W = s.slot Vault.total % W - n
  others : ∀ k, k < W → k ≠ balanceKey cd cd.sender → k ≠ Vault.total → t.slot k % W = s.slot k % W
  open_ : t.temp LOCK % W = 0
  logs : t.logs = s.logs ++ [⟨[Withdrawn.topic,cd.sender],bytesOf 32 n⟩]

/-- Whoever the caller is and whatever its code does with the payment. The
    premise says that the hash does not put its balance in slot 0. -/
theorem withdraw_paid (cd : TxCall) (s : Own) (amount : U256)
    (apart : balanceKey cd cd.sender ≠ Vault.total) :
    Run.wp (Locked LOCK) (withdraw amount cd s) fun
      | .returns _ t => Withdrew cd s amount.val t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  have small : balanceKey cd cd.sender < W := Nat.mod_lt _ (by decide)
  have apart : balanceKey cd cd.sender ≠ 0 ∧ 0 ≠ balanceKey cd cd.sender := ⟨apart,apart.symm⟩
  unfold balanceKey at apart small
  simp +contextual only [withdraw, Vault.balances.get, Vault.balances.set, Vault.total.get, Vault.total.set,
    Withdrawn.emit, Own.same_iff, apart, tx_wp, tx_frame]
  intro _ _ mine all st added same
  constructor <;> simp +contextual only [balanceKey, Vault.total, mine, all, same, apart, small, tx_frame]

/-- A call of `withdraw(uint256)` as Solidity's encoder makes it. Trailing
    bytes are allowed. -/
structure WithdrawCall (cd : TxCall) : Prop where
  selector : wshr 224 (cd.toCall 0) = 0x2e1a7d4d
  free : callValue cd.toCall = 0
  size : 36 ≤ dataSize cd.toCall

theorem withdraw_dispatched (cd : TxCall) (s : Own) (h : WithdrawCall cd) :
    dispatch cd s = withdraw (Word256.read cd.toCall 4) cd s := by
  have hit := ABI.paid_hit (α := External.Entry) (.error []) (cd := cd.toCall)
    dispatch.distinct (show dispatch.methods[1] ∈ dispatch.methods from List.getElem_mem _)
    h.selector (.inr h.free) h.size (by change ∀ b ∈ ([] : List Nat), b = 0; simp)
  have found : named dispatch.methods cd.toCall = true := by
    simp only [named,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq]
    exact ⟨Nat.le_trans (by decide) h.size,dispatch.methods[1],List.getElem_mem _,h.selector⟩
  have some : dataSize cd.toCall ≠ 0 := fun z => by have := h.size; omega
  unfold dispatch route
  simp only [found,some,ite_true,ite_false]
  unfold External.dispatch
  rw [hit]
  rfl

/-- `withdraw_paid` for the entry. -/
theorem withdraw_entry (cd : TxCall) (s : Own) (h : WithdrawCall cd)
    (apart : balanceKey cd cd.sender ≠ Vault.total) :
    Run.wp (Locked LOCK) (dispatch cd s) fun
      | .returns _ t => Withdrew cd s (cd.toCall 4) t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  rw [withdraw_dispatched cd s h]
  exact withdraw_paid cd s _ apart

/-- info: 'Safe.locks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms locks

/-- info: 'Safe.withdraw_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_entry

end Safe
