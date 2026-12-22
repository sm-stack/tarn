/- What the lock of the vault is worth. While it is 1 no call of the contract
   changes its storage or logs, whatever its own callees do (`locks`). And a
   withdrawal that returns took the amount from the caller and from the total
   once, given that the payment came back with the storage untouched, which
   `bridges/ethlib` proves of every callee. Ether is not covered: that the
   account can pay is the callers' to know, and a payment that fails reverts. -/
import Safe
import Tarn.Tx.Cases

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

/-- The lock's word is read before anything else. -/
private theorem held {β : Type} {s : Own} (taken : s.temp LOCK % W = 1) (k : Tx β) (cd : TxCall) :
    (tload LOCK >>= fun held => Core.req (decide (held = 0)) [] >>= fun _ => k) cd s = .reverts [] := by
  rw [Tx.bind_apply]
  change Run.bind ((Core.req (decide (s.temp LOCK % W = 0)) [] : Tx Unit) cd s) _ = _
  rw [taken,req_apply]
  rfl

private theorem credit_held {s : Own} (taken : s.temp LOCK % W = 1) (cd : TxCall) :
    credit cd s = .reverts [] := held taken _ cd

private theorem credit_asks : Tx.Asks plain credit := by
  unfold credit Vault.balances.set Vault.total.set Deposited.emit mappingSlot
  repeat' first
    | exact .view _ | exact .req _ | exact .add _ _ | exact .write _ | exact .pure _
    | (refine .none ?_; intro cd s q t k h; change RunWith.pure _ _ = _ at h; cases h)
    | refine .bind ?_ fun _ => ?_

private theorem withdraw_asks (amount : U256) : Tx.Asks plain (withdraw amount) := by
  unfold withdraw Vault.balances.set Vault.total.set Withdrawn.emit mappingSlot
  repeat' first
    | exact .view _ | exact .req _ | exact .sub _ _ | exact .write _ | exact .pure _
    | exact .succeed _ | exact .call rfl
    | (refine .none ?_; intro cd s q t k h; change RunWith.pure _ _ = _ at h; cases h)
    | refine .bind ?_ fun _ => ?_

private theorem after_credit {α : Type} (k : U256 → Tx α) (f : α → List Nat) (hk : ∀ a, Tx.Asks plain (k a))
    (cd : TxCall) (s : Own) : Good s ((credit >>= fun a => k a >>= fun b => pure (f b)) cd s) := by
  refine ⟨Tx.Asks.ofRun (.bind credit_asks fun a => .bind (hk a) fun _ => .pure _) cd s,fun taken _ => ?_⟩
  rw [Tx.bind_apply,credit_held taken]
  trivial

private theorem value_asks : Tx.Asks plain received := .none (by
  intro cd s q t k h; change RunWith.pure _ _ = _ at h; cases h)

private theorem dispatch_good (cd : TxCall) (s : Own) : Good s (dispatch cd s) := by
  unfold dispatch
  refine route_all (fun e => ⟨trivial,fun _ _ => trivial⟩) ?_ ?_ ?_
  · intro m mem xs
    simp only [dispatch.methods,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact after_credit (fun x => pure x) (fun x => [x.val]) (fun _ => .pure _) cd s
    · exact ⟨(withdraw_asks _).ofRun cd s,fun taken _ => by
        change Run.wp _ (withdraw xs.1 cd s) _
        rw [show withdraw xs.1 cd s = .reverts [] from held taken _ cd]
        trivial⟩
    · exact view_good total (fun x => [x.val]) cd s
    · exact view_good (balanceOf xs.1) (fun x => [x.val]) cd s
    · exact have h := (Query.preserves (across xs.1 xs.2.1) cd s).keeps (Locked LOCK); still h.1 h.2
  · intro f h
    cases h
    rw [show quiet got = (credit >>= fun _ => (pure () : Tx Unit) >>= fun _ => pure []) from Tx.bind_assoc ..]
    exact after_credit (fun _ => pure ()) (fun _ => []) (fun _ => .pure _) cd s
  · refine ⟨Tx.Asks.ofRun (.bind (.bind value_asks fun _ => .bind (.req _) fun _ => .bind credit_asks fun _ => .pure _)
      fun _ => .pure _) cd s,fun taken _ => ?_⟩
    change Run.wp _ (Run.bind (Run.bind ((Core.req (decide (0 < callValue cd.toCall)) [] : Tx Unit) cd s) _) _) _
    rw [req_apply]
    split
    · change Run.wp _ (Run.bind (Run.bind (credit cd s) _) _) _
      rw [credit_held taken]
      trivial
    · trivial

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

private theorem sub_apply (a b : U256) (cd : TxCall) (s : Own) :
    (a - b : Tx U256) cd s = if b.val ≤ a.val then .pure (Link.debit a b) s else .reverts (Surface.panicPayload 17) := by
  change ((if a.val < b.val then throw (Surface.panicPayload 17) else
    pure (Surface.Checked.Operand.pack (wsub a.val b.val))) : Tx U256) cd s = _
  rw [Link.packSub]
  by_cases h : b.val ≤ a.val
  · rw [ite_eq_right (Nat.not_lt.mpr h),ite_eq_left h]; rfl
  · rw [ite_eq_left (Nat.lt_of_not_le h),ite_eq_right h]; rfl

private theorem debit_val {a b : U256} (h : b.val ≤ a.val) : (Link.debit a b).val = a.val - b.val := by
  have : a.val < W := a.bound
  change (W + a.val - b.val) % W = _
  rw [show W + a.val - b.val = a.val - b.val + W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem debit_word (x : Nat) {b : U256} (h : b.val ≤ x % W) :
    (Link.debit (Word256.ofNat x) b).val = x % W - b.val := debit_val (a := Word256.ofNat x) h

private theorem write_apply (f : Own → Own) (cd : TxCall) (s : Own) :
    Tx.write f cd s = if cd.static then .halts else .pure () (f s) := rfl

private theorem sender_val (cd : TxCall) : (Address.ofWord cd.sender).val = cd.sender :=
  and_mask 160 _ (sender_lt cd)

private theorem get_apply (cd : TxCall) (s : Own) :
    ((Vault.balances.get (Address.ofWord cd.sender) : View U256).toTx) cd s =
      .pure (Word256.ofNat (s.slot (balanceKey cd cd.sender))) s := by
  unfold Vault.balances.get
  rw [sender_val]; rfl

private theorem set_apply (v : U256) (cd : TxCall) (s : Own) :
    Vault.balances.set (Address.ofWord cd.sender) v cd s =
      Tx.write (·.sstore (balanceKey cd cd.sender) v.val) cd s := by
  unfold Vault.balances.set
  rw [sender_val]; rfl

private theorem total_get (cd : TxCall) (s : Own) :
    Vault.total.get.toTx cd s = .pure (Word256.ofNat (s.slot Vault.total)) s := rfl

private theorem total_set (v : U256) (cd : TxCall) (s : Own) :
    Vault.total.set v cd s = Tx.write (·.sstore Vault.total v.val) cd s := rfl

private theorem emit_apply (v : U256) (cd : TxCall) (s : Own) :
    Withdrawn.emit (Address.ofWord cd.sender) v cd s =
      Tx.write (·.emit ⟨[Withdrawn.topic,cd.sender],bytesOf 32 v.val⟩) cd s := by
  unfold Withdrawn.emit
  rw [sender_val]
  show Tx.write (·.emit ⟨_,bytesOf 32 v.val ++ []⟩) cd s = _
  rw [List.append_nil]

/-- Whoever the caller is and whatever its code does with the payment. The
    premise says that the hash does not put its balance in slot 0. -/
theorem withdraw_paid (cd : TxCall) (s : Own) (amount : U256)
    (apart : balanceKey cd cd.sender ≠ Vault.total) :
    Run.wp (Locked LOCK) (withdraw amount cd s) fun
      | .returns _ t => Withdrew cd s amount.val t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  unfold withdraw
  rw [Tx.bind_apply]
  change Run.wp _ (Run.bind ((Core.req (decide (s.temp LOCK % W = 0)) [] : Tx Unit) cd s) _) _
  by_cases live : cd.static = false
  case neg =>
    rw [req_apply]
    split
    · simp only [Run.bind,Tx.bind_apply,tstore,write_apply,show cd.static = true by simpa using live,ite_true]
      trivial
    · trivial
  have write (f : Own → Own) (s : Own) : Tx.write f cd s = .pure () (f s) := by rw [write_apply,live]; rfl
  rw [req_apply]
  split
  case isFalse => trivial
  simp only [Tx.bind_apply,tstore,write,caller,Run.bind,View.lift_eq,get_apply,sub_apply]
  split
  case isFalse => trivial
  rename_i enough
  simp only [Tx.bind_apply,Run.bind,set_apply,write,total_get,sub_apply]
  split
  case isFalse => trivial
  rename_i enough'
  simp only [Tx.bind_apply,Run.bind,total_set,write,Tx.call,live,Bool.false_and,Bool.false_eq_true,ite_false]
  intro a ok
  cases a with
  | failed d => trivial
  | ok d st added =>
    have low {x : Nat} : x % W - amount.val < W := Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.mod_lt _ (by decide))
    have at_ : ((s.tstore LOCK 1).sstore (balanceKey cd cd.sender) (Link.debit
        (Word256.ofNat ((s.tstore LOCK 1).slot (balanceKey cd cd.sender))) amount).val).slot Vault.total = s.slot Vault.total :=
      ite_eq_right (Ne.symm apart)
    generalize hm : Own.sstore (Own.sstore _ _ _) _ _ = m at ok ⊢
    rw [debit_word _ enough',at_,debit_word _ enough] at hm
    rw [at_] at enough'
    subst hm
    obtain ⟨same,none⟩ := ok rfl st added rfl
    subst none
    have small : balanceKey cd cd.sender < W := Nat.mod_lt _ (by decide)
    have new : st.slot (balanceKey cd cd.sender) % W = s.slot (balanceKey cd cd.sender) % W - amount.val :=
      (same.slot _ small).trans (by simp only [Own.sstore,Own.slot,put,apart,ite_true,ite_false]; exact Nat.mod_eq_of_lt low)
    have sum : st.slot Vault.total % W = s.slot Vault.total % W - amount.val :=
      (same.slot _ (by decide)).trans (by simp only [Own.sstore,Own.slot,put,ite_true]; exact Nat.mod_eq_of_lt low)
    change Run.wp _ (Run.bind (Tx.write _ cd _) _) _
    simp only [write,Run.bind,Tx.bind_apply,emit_apply]
    refine ⟨⟨enough,enough'⟩,new,sum,fun k lt nk nt => (same.slot k lt).trans ?_,rfl,?_⟩
    · simp only [Own.sstore,Own.slot,put,nk,nt,ite_false]; rfl
    · change (s.logs ++ []) ++ _ = _
      rw [List.append_nil]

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
