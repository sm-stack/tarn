-- SPDX-License-Identifier: MIT
/- What holds of every call of WETH, and what its deployed code does. Above all
   it is solvent: the ether that it has is at least the supply, whoever a
   withdrawal pays and however often that one calls back. TokenSpec.lean has
   what each method of the token does, and Statements.lean carries it to the
   bytecode: both speak of the same `dispatch`. -/
import Statements
import TokenSpec
import Tarn.Tx.Spec.Methods

namespace WETHSpec
open Tarn hiding dispatch
open Tarn.Tx Token TokenSpec

/-! ### Deposits and withdrawals -/

/-- `deposit` ends in one of these ways and no other. Its caller has as many new
    tokens as it sent wei. -/
theorem deposit_result (allowed : Allowed) (cd : TxCall) (s : Own) (low : held cd cd.sender ≠ SUPPLY) :
    Run.wp allowed (External.quiet deposit cd s) fun
      | .returns out t => out = [] ∧ Minted cd s cd.sender (callValue cd.toCall) t
      | .reverts e => W ≤ supply s + callValue cd.toCall ∧ e = TotalSupplyOverflow
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  have sender : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  refine Run.wp_bind.mpr ?_
  change Run.wp _ ((mintTo (Address.ofWord cd.sender) ⟨callValue cd.toCall,Nat.mod_lt _ (by decide)⟩ >>= fun _ =>
    pure []) cd s) _
  exact mint_wp allowed cd s _ _ (sender.symm ▸ low) (fun h => ⟨h,rfl⟩) id fun _ _ h => ⟨rfl,sender ▸ h⟩

/-- Ether that comes with no calldata is a deposit. -/
theorem receive_deposits (cd : TxCall) (s : Own) (empty : dataSize cd.toCall = 0) :
    dispatch cd s = External.quiet deposit cd s := by
  unfold dispatch External.route
  simp only [empty, ite_true]
  rfl

/-- What is left of a withdrawal once the tokens are gone: `amount` wei go to the
    caller with all the gas and no calldata. Where that fails the call reverts,
    and else it returns with what the receiver has left. -/
def payout (cd : TxCall) (amount : Nat) (m : Own) : Run :=
  .ask .gas m fun g => .ask (.call cd.sender amount (g % W) []) m fun
    | .failed _ => .reverts ETHTransferFailed
    | .ok _ st added => .pure [] (m.afterCall st added)

/-- All that `withdraw` does outside a static frame. It refuses more than the
    caller has. Else exactly these tokens are gone before the ether is. -/
theorem withdraw_result (cd : TxCall) (s : Own) (amount : U256) (low : held cd cd.sender ≠ SUPPLY)
    (live : cd.static = false) :
    External.quiet (withdraw amount) cd s = .reverts InsufficientBalance ∧ balance cd s cd.sender < amount.val ∨
    ∃ m, Burned cd s cd.sender amount.val m ∧
      External.quiet (withdraw amount) cd s = payout cd amount.val m := by
  have sender : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  have ran := burn_wp (fun _ _ _ => True) cd s (Address.ofWord cd.sender) amount (sender.symm ▸ low)
    (k := fun _ => pure []) (post := fun
      | .returns _ t => Burned cd s cd.sender amount.val t
      | .reverts e => balance cd s cd.sender < amount.val ∧ e = InsufficientBalance
      | _ => False) (fun h => ⟨sender ▸ h,rfl⟩) (fun st => by rw [live] at st; cases st) fun _ _ h => sender ▸ h
  have silent : (burnFrom (Address.ofWord cd.sender) amount).Silent := by
    have hash (l : List (Nat × Nat × Nat)) : (liftM (Core.hashPacked l : Query Nat) : Tx Nat).Silent := by
      rw [Query.lift_eq, Query.hash_eq]
      unfold Core.hashPacked
      exact ⟨.none (by intros; exact nofun)⟩
    tx_silent [burnFrom, take, balanceSlot, slotOf, Transfer.emit]
  have quiet := silent.asks cd s
  have whole : External.quiet (withdraw amount) cd s = (burnFrom (Address.ofWord cd.sender) amount >>= fun _ =>
      Tx.gas >>= fun g => Tx.call cd.sender amount.val g [] >>= fun r =>
      Core.req r.1 ETHTransferFailed >>= fun _ => (pure [] : Tx (List Nat))) cd s := by
    change ((burnFrom (Address.ofWord cd.sender) amount >>= fun _ => Tx.gas >>= fun g =>
      Tx.call cd.sender amount.val g [] >>= fun r => Core.req r.1 ETHTransferFailed) >>= fun _ =>
      (pure [] : Tx (List Nat))) cd s = _
    simp only [Tx.bind_assoc]
  rw [whole, Tx.bind_apply]
  rw [Tx.bind_apply] at ran
  cases e : burnFrom (Address.ofWord cd.sender) amount cd s with
  | pure u m =>
    rw [e] at ran
    refine .inr ⟨m,ran,?_⟩
    simp only [Run.bind, Tx.bind_apply, Tx.gas, Tx.call, live, Bool.false_and, Bool.false_eq_true, ite_false,
      Nat.mod_eq_of_lt (sender_lt cd)]
    refine congrArg _ (funext fun g => congrArg _ (funext fun a => ?_))
    cases a <;> unfold Core.req <;> rfl
  | reverts d => rw [e] at ran; obtain ⟨short,rfl⟩ := ran; exact .inl ⟨rfl,short⟩
  | ask => rw [e] at quiet; exact quiet.1.elim
  | _ => rw [e] at ran; exact ran.elim

/-! ### Solvency -/

/-- WETH at rest: the supply is the sum of what `hs` hold, and the ether that
    the contract has covers it. It may have more, that others forced on it. -/
structure Solvent (cd : TxCall) (hs : List Nat) (s : Own) : Prop where
  books : Books cd hs s
  covered : supply s ≤ s.store.balance

/-- WETH at the start of a call: what came with it is not covered by tokens yet. -/
structure Entered (cd : TxCall) (hs : List Nat) (s : Own) : Prop where
  books : Books cd hs s
  covered : supply s + callValue cd.toCall ≤ s.store.balance

/-- The state that a callee finds: the ether sent is gone. A call that fails
    gives it back. -/
def handed (q : Question) (s : Own) (a : q.Answer) : Own :=
  match q, a with
  | .call _ v _ _, .ok .. => { s with store.balance := s.store.balance - v }
  | _, _ => s

/-- Callees that find WETH solvent leave it solvent. `solvent` proves this of
    all who touch the contract only by calling it. -/
def Keeping (cd : TxCall) (hs : List Nat) : Allowed := fun q s a =>
  Solvent cd hs (handed q s a) → Solvent cd hs (s.after q a)

/-- One call of any kind. -/
theorem call_keeps (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs)
    (named : ∀ a ∈ names cd, a ∈ hs) (h : Entered cd hs s) :
    Run.wp (Keeping cd hs) (dispatch cd s) (Leaves (Solvent cd hs)) := by
  have calm {r : Run} (g : r.wp (Keeping cd hs) (Leaves (Calm cd hs s))) :
      r.wp (Keeping cd hs) (Leaves (Solvent cd hs)) :=
    g.imp fun r g => by
      have := h.covered
      cases r <;> first
        | trivial
        | exact ⟨g.books,by rw [g.supply, g.ether]; omega⟩
  have sender : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  have me := names_sender named
  have one := names_one named
  have two := names_two named
  have b := h.books
  have paid : Run.wp (Keeping cd hs) (External.quiet deposit cd s) (Leaves (Solvent cd hs)) :=
    (deposit_result _ cd s (apart.supply _ me)).imp fun r g => by
      cases r with
      | returns _ t =>
        have := h.covered
        exact ⟨(mint_keeps g.2 apart me b).1,by rw [g.2.supply, g.2.ether]; exact this⟩
      | raw | destroys => exact g.elim
      | _ => trivial
  by_cases empty : dataSize cd.toCall = 0
  · rw [receive_deposits cd s empty]; exact paid
  unfold dispatch External.route
  simp only [empty, ite_false]
  split
  case isFalse => trivial
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro sel xs dec
  · exact calm (view_calm (x := name) (f := id) b)
  · exact calm (view_calm (x := symbol) (f := id) b)
  · exact calm (view_calm (x := decimals) (f := id) b)
  · exact calm (view_calm (x := totalSupply) (f := fun a => [a.val]) b)
  · exact calm (read_calm balanceOf_result b)
  · exact calm (read_calm allowance_result b)
  · obtain ⟨e,_⟩ := dec.address_eq
    exact calm (approve_calm apart me (e ▸ one (by rw [sel]; decide)) b)
  · obtain ⟨e,_⟩ := dec.address_eq
    exact calm (transfer_calm apart me (e ▸ one (by rw [sel]; decide)) b)
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.address_eq
    exact calm (transferFrom_calm apart me (e ▸ (two (by rw [sel]; decide)).1) (f ▸ (two (by rw [sel]; decide)).2) b)
  · exact calm (read_calm nonces_result b)
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.address_eq
    exact calm (permit_calm apart (e ▸ (two (by rw [sel]; decide)).1) (f ▸ (two (by rw [sel]; decide)).2) b)
  · refine calm ?_
    change Run.wp _ ((separator.toTx) cd s) _
    simp only [separator, Query.bind_eq, Query.pure_eq, domain_wp, tx_wp]
    exact Calm.same b
  · exact paid
  · change Run.wp _ (External.quiet (withdraw xs.1) cd s) _
    cases live : cd.static with
    | true =>
      refine Run.wp_bind.mpr ?_
      change Run.wp _ (((burnFrom (Address.ofWord cd.sender) xs.1 >>= _) >>= _) cd s) _
      refine Run.wp_bind.mpr (burn_wp _ cd s _ _ (sender.symm ▸ apart.supply _ me) (fun _ => trivial) (fun _ => trivial)
        fun no => by rw [live] at no; cases no)
    | false =>
      rcases withdraw_result cd s xs.1 (apart.supply _ me) live with ⟨e,_⟩ | ⟨m,burned,e⟩ <;> rw [e]
      · trivial
      intro g _ a kept
      cases a with
      | failed => trivial
      | ok d st added =>
        obtain ⟨x,y,_⟩ := burn_keeps burned apart me b
        have := h.covered
        have ether := burned.ether
        exact kept ⟨x,show supply m ≤ m.store.balance - xs.1.val by omega⟩

/-! What others can do to WETH, however deep they nest it. -/

mutual
/-- What a callee can do to WETH and to its ether: nothing but send it more,
    and calls of WETH, one after the other. `ok` says which calls. -/
inductive Touches (ok : TxCall → Prop) : Own → Own → Prop where
  | still {s t : Own} (same : Own.Same s t) (more : s.store.balance ≤ t.store.balance) : Touches ok s t
  | call {cd : TxCall} {s t : Own} {x : Resolved} (fine : ok cd)
      (path : Takes ok (dispatch cd { s with store.balance := s.store.balance + callValue cd.toCall }) x)
      (left : x.left = some t) : Touches ok s t
  | next {s t u : Own} (first : Touches ok s t) (rest : Touches ok t u) : Touches ok s u

/-- A path of one call of WETH, where each callee did to it only that. -/
inductive Takes (ok : TxCall → Prop) : Run → Resolved → Prop where
  | returns {out : List Nat} {s : Own} : Takes ok (.pure out s) (.returns out s)
  | raw {data : List Nat} {s : Own} : Takes ok (.raw data s) (.raw data s)
  | reverts {data : List Nat} : Takes ok (.reverts data) (.reverts data)
  | halts : Takes ok .halts .halts
  | destroys {to : Nat} {s : Own} : Takes ok (.destroys to s) (.destroys to s)
  | ask {q : Question} {s : Own} {k : q.Answer → Run} {a : q.Answer} {x : Resolved}
      (inner : Touches ok (handed q s a) (s.after q a)) (rest : Takes ok (k a) x) : Takes ok (.ask q s k) x
end

/-- The answers of an environment that touches WETH in no other way. -/
def Touched (ok : TxCall → Prop) : Allowed := fun q s a => Touches ok (handed q s a) (s.after q a)

/-- The calls with the hash of `cd` that name nobody but `hs`. -/
def Among (cd : TxCall) (hs : List Nat) (other : TxCall) : Prop :=
  other.chain = cd.chain ∧ ∀ a ∈ names other, a ∈ hs

private theorem seeded_chain {cd other : TxCall} (h : other.chain = cd.chain) (seed who : Nat) :
    seeded other seed who = seeded cd seed who := by
  unfold seeded keccakOf Call.hashParts
  rw [show other.toCall.chain = cd.toCall.chain from h]
private theorem limit_chain {cd other : TxCall} (h : other.chain = cd.chain) (a b : Nat) :
    limitKey other a b = limitKey cd a b := by
  unfold limitKey keccakOf Call.hashParts
  rw [show other.toCall.chain = cd.toCall.chain from h]

private theorem Apart.chain {cd other : TxCall} {hs : List Nat} (h : other.chain = cd.chain) (a : Apart cd hs) :
    Apart other hs := by
  have x : held other = held cd := funext fun _ => seeded_chain h ..
  have y : counter other = counter cd := funext fun _ => seeded_chain h ..
  have z : limitKey other = limitKey cd := funext fun _ => funext fun _ => limit_chain h ..
  obtain ⟨p,q,r,u,v⟩ := a
  unfold Clear at *
  exact ⟨by rwa [x],by rwa [x],by unfold Clear; rwa [x, z],by unfold Clear; rwa [x, y],by rwa [y, z]⟩

private theorem Books.chain {cd other : TxCall} {hs : List Nat} {s : Own} (h : other.chain = cd.chain) :
    Books other hs s ↔ Books cd hs s := by
  have x : balance other s = balance cd s := funext fun _ => congrArg (s.slot · % W) (seeded_chain h ..)
  unfold Books
  rw [x]

private theorem Solvent.same {cd : TxCall} {hs : List Nat} {s t : Own} (same : Own.Same s t)
    (more : s.store.balance ≤ t.store.balance) (h : Solvent cd hs s) : Solvent cd hs t := by
  have total : supply t = supply s := same.slot _ (by decide)
  have cover := h.covered
  exact ⟨h.books.backed.kept total fun a _ => same.slot _ (Nat.mod_lt _ (by decide)),by omega⟩

/-- However deep the calls go. -/
theorem touches_keeps {cd : TxCall} {hs : List Nat} (apart : Apart cd hs) {s t : Own}
    (h : Touches (Among cd hs) s t) : Solvent cd hs s → Solvent cd hs t :=
  h.rec (motive_1 := fun s t _ => Solvent cd hs s → Solvent cd hs t)
    (motive_2 := fun r x _ => ∀ post, r.wp (Keeping cd hs) post → post x)
    (fun same more => .same same more)
    (fun {other s t x} fine _ left path start => by
      have one := call_keeps other hs { s with store.balance := s.store.balance + callValue other.toCall }
        (Apart.chain fine.1 apart) fine.2
        ⟨(Books.chain fine.1).mpr start.books,Nat.add_le_add_right start.covered _⟩
      have same : Keeping other hs = Keeping cd hs := by
        have (s : Own) : Solvent other hs s ↔ Solvent cd hs s :=
          ⟨fun h => ⟨(Books.chain fine.1).mp h.books,h.covered⟩,fun h => ⟨(Books.chain fine.1).mpr h.books,h.covered⟩⟩
        funext q s a
        exact propext ⟨fun f g => (this _).mp (f ((this _).mpr g)),fun f g => (this _).mpr (f ((this _).mp g))⟩
      rw [same] at one
      have done := path _ one
      cases x <;> cases left <;> exact ⟨(Books.chain fine.1).mp done.books,done.covered⟩)
    (fun _ _ first rest start => rest (first start))
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ _ inner rest post h => rest post (h _ inner))

/-- A call of WETH leaves it solvent, whoever it pays and whatever that one
    does, calls of WETH included, if all those calls name nobody but `hs`. -/
theorem always_solvent (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs)
    (named : ∀ a ∈ names cd, a ∈ hs) (h : Entered cd hs s) :
    Run.wp (Touched (Among cd hs)) (dispatch cd s) (Leaves (Solvent cd hs)) :=
  Run.wp_mono (fun _ _ _ again => touches_keeps apart again) (fun _ h => h) (call_keeps cd hs s apart named h)

/-- So there is ether for all that anyone holds. -/
theorem redeemable {cd : TxCall} {hs : List Nat} {s : Own} (h : Solvent cd hs s) {who : Nat} (mem : who ∈ hs) :
    balance cd s who ≤ s.store.balance := Nat.le_trans (h.books.backed.le mem) h.covered

/-- A new contract has no storage and is solvent. -/
theorem fresh_solvent (cd : TxCall) (hs : List Nat) (s : Own) (empty : ∀ k, s.slot k % W = 0) : Solvent cd hs s :=
  ⟨BackedOn.empty (empty _) fun _ _ => empty _,(show supply s = 0 from empty _) ▸ Nat.zero_le _⟩

/-! ### Of the deployed code -/

/-- Whatever anyone sends to the runtime. -/
theorem runtime_solvent (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs)
    (named : ∀ a ∈ names cd, a ∈ hs) (h : Entered cd hs s) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (Touched (Among cd hs)) (Leaves (Solvent cd hs)) :=
  ⟨_,Verified.bytecode cd s,always_solvent cd hs s apart named h⟩

/-- The runtime sent ether with no calldata. -/
theorem runtime_receive (cd : TxCall) (s : Own) (empty : dataSize cd.toCall = 0) (low : held cd cd.sender ≠ SUPPLY) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [] ∧ Minted cd s cd.sender (callValue cd.toCall) t
      | .reverts e => W ≤ supply s + callValue cd.toCall ∧ e = TotalSupplyOverflow
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False :=
  ⟨_,Verified.bytecode cd s,by rw [receive_deposits cd s empty]; exact deposit_result _ cd s low⟩

/-- The runtime called with `withdraw(uint256)`. -/
theorem runtime_withdraw (cd : TxCall) (s : Own) (selected : wshr 224 (cd.toCall 0) = 0x2e1a7d4d)
    (free : callValue cd.toCall = 0) (size : 36 ≤ dataSize cd.toCall) (live : cd.static = false)
    (low : held cd cd.sender ≠ SUPPLY) :
    ∃ r, Runs cd s Verified.code r ∧ (r = .reverts InsufficientBalance ∧ balance cd s cd.sender < cd.toCall 4 ∨
      ∃ m, Burned cd s cd.sender (cd.toCall 4) m ∧
        r = payout cd (cd.toCall 4) m) := by
  refine ⟨_,Verified.bytecode cd s,?_⟩
  rw [show dispatch cd s = _ from External.route_hit (m := dispatch.methods[13]) dispatch.distinct
    (List.getElem_mem _) selected (.inr free) size (f := External.quiet (withdraw (Word256.read cd.toCall 4))) rfl]
  exact withdraw_result cd s (Word256.read cd.toCall 4) low live

/-! ### That the hypotheses can hold

A hash that keeps small accounts and the seeds apart, three accounts and a
state in which all that `always_solvent` asks holds at once. Account 1 takes 4
of its 10 tokens back as ether. -/

namespace Toy

/-- 20 bytes of an account, 12 of a seed and for an allowance 20 of a spender. -/
private def hash (bytes : List Nat) : Nat :=
  2^200 + beNat (bytes.take 20) 0 + 1024 * beNat (bytes.drop 32) 0 + 2^20 * beNat ((bytes.drop 20).take 12) 0

/-- The words of `withdraw(4)`. -/
private def cd : TxCall where
  data i := if i < 4 then [0x2e, 0x1a, 0x7d, 0x4d].getD i 0 else if i = 35 then 4 else 0
  size := 36
  value := 0
  chain := {hash}
  caller := 1
  static := false
  self := 9
  blockCtx := ⟨0,0,0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩

private def accounts : List Nat := [1,2,3]

/-- The supply is 60, of 10, 20 and 30, and somebody forced one wei on it. -/
private def state : Own where
  store := {
    slot := fun k => if k = SUPPLY then 60 else if k = held cd 1 then 10 else if k = held cd 2 then 20
      else if k = held cd 3 then 30 else 0
    temp := fun _ => 0
    balance := 61 }
  logs := []

/-- What `always_solvent` asks, all at once. -/
example : Apart cd accounts ∧ (∀ a ∈ names cd, a ∈ accounts) ∧ Entered cd accounts state :=
  ⟨⟨by decide +kernel,by decide +kernel,by unfold Clear; decide +kernel,by unfold Clear; decide +kernel,
    by decide +kernel⟩,by decide +kernel,by unfold Books; decide +kernel,by decide +kernel⟩

/-- A receiver that only takes the ether is among those that it allows. -/
example (s : Own) (a v g : Nat) (i : List Nat) :
    ∃ st, Touched (Among cd accounts) (.call a v g i) s (.ok [] st []) ∧ st.balance = s.store.balance - v :=
  ⟨{ s.store with balance := s.store.balance - v },.still ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (Nat.le_refl _),rfl⟩

/-- And with one the call returns, so the conclusion is of a withdrawal that
    happens. -/
example : (match dispatch cd state with
    | .ask .gas _ k => match k 5000 with
      | .ask (.call to v _ _) s k => to == 1 && v == 4 && s.store.balance == 61 &&
        match k (.ok [] { s.store with balance := s.store.balance - v } []) with
        | .pure out t => out == [] && balance cd t 1 == 6 && supply t == 56 && t.store.balance == 57
        | _ => false
      | _ => false
    | _ => false) = true := by decide +kernel

end Toy

#guard hashed "Wrapped Ether" = NAME_HASH

/-! No other axiom in any of it. -/

/-- info: 'WETHSpec.deposit_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.deposit_result

/-- info: 'WETHSpec.receive_deposits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.receive_deposits

/-- info: 'WETHSpec.withdraw_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.withdraw_result

/-- info: 'WETHSpec.call_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.call_keeps

/-- info: 'WETHSpec.touches_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.touches_keeps

/-- info: 'WETHSpec.always_solvent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.always_solvent

/-- info: 'WETHSpec.redeemable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.redeemable

/-- info: 'WETHSpec.fresh_solvent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.fresh_solvent

/-- info: 'WETHSpec.runtime_solvent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.runtime_solvent

/-- info: 'WETHSpec.runtime_receive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.runtime_receive

/-- info: 'WETHSpec.runtime_withdraw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WETHSpec.runtime_withdraw

end WETHSpec
