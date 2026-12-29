-- SPDX-License-Identifier: MIT
/- What holds of every call of the vault, and what its deployed code does.
   VaultSpec.lean has what each part of a method does, and Statements.lean
   carries it to the bytecode: both speak of the same `dispatch`. The asset may
   answer what it likes and call the vault back as often and as deep as it
   likes, except where a theorem says `Quiet`. -/
import Statements
import VaultSpec
import Tarn.Tx.Spec.Methods

namespace VaultSpec
open Tarn hiding dispatch
open Tarn.Surface Tarn.Tx Token TokenSpec Vault4626 Nested

/-! ### Every call -/

/-- Whom a call names whose shares it may change: those of TokenSpec.lean, the
    receiver of `deposit` and `mint` and the owner of `withdraw` and `redeem`. -/
def accounts (cd : TxCall) : List Nat :=
  let sel := Prelude.selector cd.toCall
  names cd ++ (if sel ∈ [0x6e553f65, 0x94bf804d] then [Prelude.argWord cd.toCall 1 % 2^160]
    else if sel ∈ [0xb460af94, 0xba087652] then [Prelude.argWord cd.toCall 2 % 2^160] else [])

/-- That no allowance of one owner lies where one of another does, or a nonce.
    Only what is said of allowances needs it. -/
structure Lone (cd : TxCall) (hs : List Nat) : Prop where
  owners : ∀ a ∈ hs, ∀ b ∈ hs, ∀ c ∈ hs, ∀ d ∈ hs, limitKey cd a b = limitKey cd c d → a = c
  counters : ∀ a ∈ hs, ∀ b ∈ hs, ∀ c ∈ hs, limitKey cd a b ≠ counter cd c

/-- The call is a `permit` in the name of `owner`. -/
def Permits (cd : TxCall) (owner : Nat) : Prop :=
  Prelude.selector cd.toCall = 0xd505accf ∧ Prelude.argWord cd.toCall 0 % 2^160 = owner

/-- What the vault writes between two questions, or before the first or after
    the last. -/
structure Step (cd : TxCall) (hs : List Nat) (s t : Own) : Prop where
  books : Books cd hs t
  safe : Safe cd hs s t
  limits : Lone cd hs → ∀ a ∈ hs, ∀ b ∈ hs, a ≠ cd.sender → limit cd t a b ≤ limit cd s a b ∨ Permits cd a

section
variable {cd : TxCall} {hs : List Nat} {s t : Own}

private theorem word (n : Nat) : (Address.ofWord n).val = n % 2^160 := by simp only [tx_frame]

theorem Step.same (b : Books cd hs s) : Step cd hs s s :=
  ⟨b,fun _ _ _ => .inr (Nat.le_add_right ..),fun _ _ _ _ _ _ => .inl (Nat.le_refl _)⟩

/-- Where no allowance changes but those of the sender and one that was used. -/
private theorem same_limits {slots : List Nat} (others : ∀ k, k ∉ slots → t.slot k = s.slot k)
    (out : ∀ a ∈ hs, ∀ b ∈ hs, limitKey cd a b ∉ slots) :
    ∀ a ∈ hs, ∀ b ∈ hs, limit cd t a b = limit cd s a b :=
  fun a x b y => congrArg (· % W) (others _ (out a x b y))

theorem transfer_step {dst amount : Nat} (apart : Apart cd hs) (me : cd.sender ∈ hs) (to : dst ∈ hs) (b : Books cd hs s)
    (h : Moved cd s cd.sender dst amount [] t) : Step cd hs s t := by
  obtain ⟨x,_,z,_⟩ := h.keeps apart me to nofun b
  refine ⟨x,fun who mem ne => .inr (Nat.le_trans (z who mem ne) (Nat.le_add_right ..)),fun _ a p c q _ =>
    .inl (Nat.le_of_eq (same_limits h.others (fun a p c q => ?_) a p c q))⟩
  have clear := apart.limits a p c q
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨clear.2 _ me,clear.2 _ to⟩

/-- An allowance that was used is no larger after it. -/
private theorem used_limits {owner : Nat} {slots : List Nat}
    (clear : ∀ a ∈ hs, ∀ b ∈ hs, limitKey cd a b ∉ slots)
    (others : ∀ k, k ∉ limitKey cd owner cd.sender :: slots → t.slot k = s.slot k)
    (less : limit cd t owner cd.sender ≤ limit cd s owner cd.sender) :
    ∀ a ∈ hs, ∀ b ∈ hs, limit cd t a b ≤ limit cd s a b := by
  intro a p b q
  by_cases e : limitKey cd a b = limitKey cd owner cd.sender
  · unfold limit at *; rw [e]; exact less
  · refine Nat.le_of_eq (congrArg (· % W) (others _ ?_))
    exact fun h => (List.mem_cons.mp h).elim e (clear a p b q)

theorem spent_step {src dst amount : Nat} (apart : Apart cd hs) (me : cd.sender ∈ hs) (from_ : src ∈ hs) (to : dst ∈ hs)
    (b : Books cd hs s) (h : Spent cd s src dst amount t) : Step cd hs s t := by
  have clear := apart.limits _ from_ _ me
  obtain ⟨x,_,z,w⟩ := h.moved.keeps apart from_ to (by simpa using clear) b
  refine ⟨x,fun who mem _ => ?_,fun _ a p c q _ => .inl (used_limits (owner := src) (slots := [held cd src, held cd dst])
    (fun a p c q => ?_) (fun k out => h.moved.others k ?_) ?_ a p c q)⟩
  · by_cases e : who = src
    · subst e
      have small : balance cd s who < W := Nat.mod_lt _ (by decide)
      rcases h.allowed with (p | inf) | le
      · exact .inl p
      · exact .inr (by omega)
      · exact .inr (by omega)
    · exact .inr (Nat.le_trans (z who mem e) (Nat.le_add_right ..))
  · have clear := apart.limits a p c q
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨clear.2 _ from_,clear.2 _ to⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.2.1,out.2.2,out.1⟩
  · have : Decidable (Unlimited cd s src) := inferInstanceAs (Decidable (_ ∨ _))
    by_cases u : Unlimited cd s src
    · exact Nat.le_of_eq (h.stays u)
    · rw [h.used u]; exact Nat.sub_le ..

theorem approved_step {owner spender amount : Nat} {slots : List Nat} (apart : Apart cd hs) (o : owner ∈ hs)
    (p : spender ∈ hs) (clear : ∀ q ∈ slots, Clear cd hs q) (keys : Lone cd hs → ∀ a ∈ hs, ∀ b ∈ hs, limitKey cd a b ∉ slots)
    (who : owner = cd.sender ∨ Permits cd owner) (b : Books cd hs s) (h : Approved cd s owner spender amount slots t) :
    Step cd hs s t := by
  obtain ⟨x,_,z⟩ := h.keeps apart o p clear b
  refine ⟨x,z,fun lone a m c n ne => ?_⟩
  by_cases e : a = owner
  · exact .inr (e ▸ who.resolve_left fun g => ne (e.trans g))
  · refine .inl (Nat.le_of_eq (congrArg (· % W) (h.others _ fun g => ?_)))
    rcases List.mem_cons.mp g with g | g
    · exact e (lone.owners a m c n owner o spender p g)
    · exact keys lone a m c n g

theorem minted_step {dst amount : Nat} (apart : Apart cd hs) (to : dst ∈ hs) (b : Books cd hs s)
    (h : Minted cd s dst amount t) : Step cd hs s t := by
  obtain ⟨x,_,z⟩ := mint_keeps h apart to b
  refine ⟨x,z,fun _ a p c q _ => .inl (Nat.le_of_eq (same_limits h.others (fun a p c q => ?_) a p c q))⟩
  have clear := apart.limits a p c q
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨clear.1,clear.2 _ to⟩

theorem gone_step {owner shares : Nat} (apart : Apart cd hs) (me : cd.sender ∈ hs) (o : owner ∈ hs) (b : Books cd hs s)
    (h : Gone cd s owner shares t) : Step cd hs s t := by
  have clear := apart.limits _ o _ me
  have rest : ∀ a ∈ hs, a ≠ owner → balance cd t a = balance cd s a := fun a mem n =>
    congrArg (· % W) (h.others _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨apart.supply a mem,apart.ne mem o n,(clear.2 _ mem).symm⟩))
  have most := b.backed.le o
  have low := h.covered
  have small : supply s < W := Nat.mod_lt _ (by decide)
  have total : supply t = supply s - shares := h.supply.trans (by unfold wsub W at *; omega)
  have debit := h.debited
  refine ⟨b.backed.step apart.distinct o rest (by omega),fun who mem ne => ?_,fun _ a p c q _ =>
    .inl (used_limits (owner := owner) (slots := [SUPPLY, held cd owner]) (fun a p c q => ?_) (fun k out => h.others k ?_) ?_ a p c q)⟩
  · by_cases e : who = owner
    · subst e
      have small : balance cd s who < W := Nat.mod_lt _ (by decide)
      rcases h.leave with x | (p | inf) | le
      · exact absurd x ne
      · exact .inl p
      · exact .inr (by omega)
      · exact .inr (by omega)
    · exact .inr (rest who mem e ▸ Nat.le_add_right ..)
  · have clear := apart.limits a p c q
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨clear.1,clear.2 _ o⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.2.1,out.2.2,out.1⟩
  · have : Decidable (Unlimited cd s owner) := inferInstanceAs (Decidable (_ ∨ _))
    by_cases u : owner = cd.sender ∨ Unlimited cd s owner
    · exact Nat.le_of_eq (h.stays u)
    · rw [h.used (fun e => u (.inl e)) fun e => u (.inr e)]; exact Nat.sub_le ..

/-! A query leaves the state, whatever other accounts answer. -/

section
variable {α : Type} {allowed : Allowed} {f : α → List Nat} {P : Own → Prop}
theorem asked_leaves {x : Query α} (h : P s) : Run.wp allowed ((x.toTx >>= fun a => pure (f a)) cd s) (Leaves P) := by
  rw [Tx.bind_apply]
  have (r : Asking α) : Run.wp allowed (Run.bind (r.run s) fun a => (pure (f a) : Tx (List Nat)) cd) (Leaves P) := by
    induction r with
    | ok => exact h
    | error | halts => trivial
    | ask q reads next ih => exact fun a _ => ih a
  exact this (x cd s)
theorem seen_leaves {x : View α} (h : P s) : Run.wp allowed ((x.toTx >>= fun a => pure (f a)) cd s) (Leaves P) :=
  view_wp (fun _ => trivial) fun _ => h
end

variable {I : Own → Prop}

/-- One call of any kind, from the moment it starts: what each step of the vault
    keeps holds at its end, if the asset keeps it when it is asked. -/
theorem one_call (apart : Apart cd hs) (named : ∀ a ∈ accounts cd, a ∈ hs) (books : ∀ s, I s → Books cd hs s)
    (quiet : ∀ s l, I s → I (s.emit l)) (step : ∀ s t, I s → Step cd hs s t → I t) (start : I s) :
    Run.wp (Preserves I) (dispatch cd s) (Leaves I) := by
  have own : ∀ a ∈ names cd, a ∈ hs := fun a m => named a (List.mem_append_left _ m)
  have me := names_sender own
  have one := names_one own
  have two := names_two own
  have sender := address_val (sender_lt cd)
  have b := books s start
  have second (h : Prelude.selector cd.toCall ∈ [0x6e553f65, 0x94bf804d]) :
      (Address.ofWord (Prelude.argWord cd.toCall 1)).val ∈ hs := named _ (List.mem_append_right _ (by
    simp only [h, ite_true, word, List.mem_singleton]))
  have third (h : Prelude.selector cd.toCall ∈ [0xb460af94, 0xba087652]) :
      (Address.ofWord (Prelude.argWord cd.toCall 2)).val ∈ hs := named _ (List.mem_append_right _ (by
    have no : Prelude.selector cd.toCall ∉ [0x6e553f65, 0x94bf804d] := fun g => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at g h; omega
    simp only [h, no, ite_true, ite_false, word, List.mem_singleton]))
  have enters {to : Address} {assets shares out : U256} (mem : to.val ∈ hs) :
      Run.wp (Preserves I) ((enter to assets shares >>= fun _ => pure [out.val]) cd s) (Leaves I) :=
    enter_wp (fun _ => trivial) trivial (apart.supply _ mem) fun _ m t _ took minted => by
      obtain ⟨_,_,_,_,keep,rfl,_⟩ := took
      have i : I _ := keep start
      exact quiet _ _ (step _ t i (minted_step apart mem (books _ i) minted))
  have leaves {to owner : Address} {assets shares out : U256} (mem : owner.val ∈ hs) :
      Run.wp (Preserves I) ((leave to owner assets shares >>= fun _ => pure [out.val]) cd s) (Leaves I) :=
    have clear := apart.limits _ mem _ me
    leave_wp (fun _ => trivial) trivial (apart.supply _ mem) (clear.2 _ mem) clear.1 fun _ m t _ gone took => by
      obtain ⟨_,_,_,_,keep,rfl,_⟩ := took
      exact quiet _ _ (keep (step _ m start (gone_step apart me mem b gone)))
  have withdraws (assets : U256) (to owner : Address) (mem : owner.val ∈ hs) :
      Run.wp (Preserves I) ((withdraw assets to owner >>= fun a => pure [a.val]) cd s) (Leaves I) := by
    simp only [withdraw, sharesHeld, balanceSlot, Query.lift_eq, Query.bind_eq, Query.view_eq, View.slot_eq, Tx.bind_assoc,
      slot_wp, tx_wp]
    refine assetsOf_wp (fun _ => trivial) fun _ _ _ _ _ _ => ?_
    simp only [tx_wp]
    exact fun _ => sharesOfUp_wp (fun _ => trivial) fun _ _ _ _ _ _ => leaves mem
  have redeems (shares : U256) (to owner : Address) (mem : owner.val ∈ hs) :
      Run.wp (Preserves I) ((redeem shares to owner >>= fun a => pure [a.val]) cd s) (Leaves I) := by
    simp only [redeem, sharesHeld, balanceSlot, Query.lift_eq, Query.bind_eq, Query.view_eq, View.slot_eq, Tx.bind_assoc,
      slot_wp, tx_wp]
    exact fun _ => assetsOf_wp (fun _ => trivial) fun _ _ _ _ _ _ => leaves mem
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro sel xs dec
  · exact view_leaves (cd := cd) (x := name) start
  · exact view_leaves (cd := cd) (x := symbol) start
  · exact view_leaves (cd := cd) (x := decimals) start
  · exact seen_leaves (x := totalSupply) (f := fun a => [a.val]) start
  · exact asked_leaves (x := balanceOf xs.1) (f := fun a => [a.val]) start
  · exact asked_leaves (x := allowance xs.1 xs.2.1) (f := fun a => [a.val]) start
  · obtain ⟨e,_⟩ := dec.address_eq
    have to : xs.1.val ∈ hs := e ▸ one (by rw [sel]; decide)
    refine (approve_result (Preserves I) cd s xs.1 xs.2.1).imp fun r h => ?_
    cases r with
    | returns => exact step _ _ start (approved_step (slots := []) apart me to nofun (fun _ _ _ _ _ => nofun) (.inl rfl) b h.2)
    | raw | destroys => exact h.elim
    | _ => trivial
  · obtain ⟨e,_⟩ := dec.address_eq
    have to : xs.1.val ∈ hs := e ▸ one (by rw [sel]; decide)
    refine (transfer_result (Preserves I) cd s xs.1 xs.2.1 (apart.ne me to)).imp fun r h => ?_
    cases r with
    | returns => exact step _ _ start (transfer_step apart me to b h.2)
    | raw | destroys => exact h.elim
    | _ => trivial
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.address_eq
    have both := two (by rw [sel]; decide)
    have from_ : xs.1.val ∈ hs := e ▸ both.1
    have to : xs.2.1.val ∈ hs := f ▸ both.2
    have clear := apart.limits _ from_ _ me
    refine (transferFrom_result (Preserves I) cd s xs.1 xs.2.1 xs.2.2.1 (apart.ne from_ to) (clear.2 _ from_) (clear.2 _ to)).imp
      fun r h => ?_
    cases r with
    | returns => exact step _ _ start (spent_step apart me from_ to b h.2)
    | raw | destroys => exact h.elim
    | _ => trivial
  · exact asked_leaves (x := nonces xs.1) (f := fun a => [a.val]) start
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.address_eq
    have both := two (by rw [sel]; decide)
    have o : xs.1.val ∈ hs := e ▸ both.1
    have to : xs.2.1.val ∈ hs := f ▸ both.2
    refine ((permit_result (Preserves I) cd s NAME_HASH xs.1 xs.2.1 _ _ _ _ _ (apart.nonces _ o _ to)).returns fun _ => []).imp fun r h => ?_
    cases r with
    | returns =>
      obtain ⟨_,_,_,_,_,_,_,h⟩ := h
      exact step _ _ start (approved_step apart o to (by simpa using apart.counters _ o)
        (fun lone a m c n g => lone.counters a m c n _ o (List.mem_singleton.mp g))
        (.inr ⟨sel,by rw [← word, ← e]⟩) b h)
    | raw | destroys => exact h.elim
    | _ => trivial
  · exact query_leaves (cd := cd) (x := separator) start
  · exact view_leaves (cd := cd) (x := assetOf) start
  · exact asked_leaves (x := totalAssets) (f := fun a => [a.val]) start
  · exact asked_leaves (x := convertToShares xs.1) (f := fun a => [a.val]) start
  · exact asked_leaves (x := convertToAssets xs.1) (f := fun a => [a.val]) start
  · exact asked_leaves (x := previewDeposit xs.1) (f := fun a => [a.val]) start
  · exact asked_leaves (x := previewMint xs.1) (f := fun a => [a.val]) start
  · exact asked_leaves (x := previewWithdraw xs.1) (f := fun a => [a.val]) start
  · exact asked_leaves (x := previewRedeem xs.1) (f := fun a => [a.val]) start
  · exact seen_leaves (x := maxDeposit xs.1) (f := fun a => [a.val]) start
  · exact seen_leaves (x := maxMint xs.1) (f := fun a => [a.val]) start
  · exact asked_leaves (x := maxWithdraw xs.1) (f := fun a => [a.val]) start
  · exact asked_leaves (x := maxRedeem xs.1) (f := fun a => [a.val]) start
  · obtain ⟨_,dec⟩ := dec.word_eq
    obtain ⟨e,_⟩ := dec.address_eq
    have to : xs.2.1.val ∈ hs := e ▸ second (by rw [sel]; decide)
    change Run.wp _ ((deposit xs.1 xs.2.1 >>= fun a => pure [a.val]) cd s) _
    simp only [deposit, Query.lift_eq, Tx.bind_assoc]
    exact sharesOf_wp (fun _ => trivial) fun _ _ _ _ _ _ => enters to
  · obtain ⟨_,dec⟩ := dec.word_eq
    obtain ⟨e,_⟩ := dec.address_eq
    have to : xs.2.1.val ∈ hs := e ▸ second (by rw [sel]; decide)
    change Run.wp _ ((Vault4626.mint xs.1 xs.2.1 >>= fun a => pure [a.val]) cd s) _
    simp only [Vault4626.mint, Query.lift_eq, Tx.bind_assoc]
    exact assetsOfUp_wp (fun _ => trivial) fun _ _ _ _ _ _ => enters to
  · obtain ⟨_,dec⟩ := dec.word_eq
    obtain ⟨_,dec⟩ := dec.address_eq
    obtain ⟨e,_⟩ := dec.address_eq
    have o : xs.2.2.1.val ∈ hs := e ▸ third (by rw [sel]; decide)
    exact withdraws _ _ _ o
  · obtain ⟨_,dec⟩ := dec.word_eq
    obtain ⟨_,dec⟩ := dec.address_eq
    obtain ⟨e,_⟩ := dec.address_eq
    have o : xs.2.2.1.val ∈ hs := e ▸ third (by rw [sel]; decide)
    exact redeems _ _ _ o
end

/-! Another call on the same chain computes the same slots. -/

section
variable {cd : TxCall} {hs : List Nat} {s : Own}

private theorem same_keys {other : TxCall} (h : other.chain = cd.chain) :
    held other = held cd ∧ limitKey other = limitKey cd ∧ counter other = counter cd := by
  have (parts : List (Nat × Nat × Nat)) : keccakOf other.toCall parts = keccakOf cd.toCall parts := by
    unfold keccakOf Call.hashParts
    rw [show other.toCall.chain = cd.toCall.chain from h]
  exact ⟨funext fun _ => this _,funext fun _ => funext fun _ => this _,funext fun _ => this _⟩

private theorem Apart.chain {other : TxCall} (h : other.chain = cd.chain) (a : Apart cd hs) : Apart other hs := by
  obtain ⟨x,y,z⟩ := same_keys h
  have c : Clear other hs = Clear cd hs := funext fun _ => by unfold Clear; rw [x]
  obtain ⟨p,q,r,u,v⟩ := a
  exact ⟨by rwa [x],by rwa [x],by rwa [y, c],by rwa [z, c],by rwa [y, z]⟩

private theorem Lone.chain {other : TxCall} (h : other.chain = cd.chain) (a : Lone cd hs) : Lone other hs := by
  obtain ⟨_,y,z⟩ := same_keys h
  exact ⟨by rw [y]; exact a.owners,by rw [y, z]; exact a.counters⟩

private theorem same_balance {other : TxCall} (h : other.chain = cd.chain) : TokenSpec.balance other = TokenSpec.balance cd :=
  funext fun _ => funext fun _ => by unfold TokenSpec.balance; rw [(same_keys h).1]
private theorem same_limit {other : TxCall} (h : other.chain = cd.chain) : limit other = limit cd :=
  funext fun _ => funext fun _ => funext fun _ => by unfold limit; rw [(same_keys h).2.1]
private theorem Books.chain {other : TxCall} (h : other.chain = cd.chain) : Books other hs s ↔ Books cd hs s := by
  unfold Books; rw [same_balance h]

/-- The calls with the hash of `cd` that name nobody but `hs`. -/
structure Among (cd : TxCall) (hs : List Nat) (other : TxCall) : Prop where
  chain : other.chain = cd.chain
  named : ∀ a ∈ accounts other, a ∈ hs

private theorem books_same {t : Own} (h : Own.Same s t) (b : Books cd hs s) : Books cd hs t :=
  b.backed.kept (h.slot _ (by decide)) fun _ _ => h.slot _ (Nat.mod_lt _ (by decide))

/-- The supply is the sum of what the accounts have after any call, whatever the
    asset answers and does when it is asked, calls of the vault included. So no
    share is ever made or lost but by the four methods. -/
theorem every_call (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs) (fine : Among cd hs cd)
    (b : Books cd hs s) : Run.wp (Touched dispatch (Among cd hs)) (dispatch cd s) (Leaves (Books cd hs)) :=
  always books_same (fun _ _ f b => one_call (Apart.chain f.chain apart) f.named (fun _ => (Books.chain f.chain).mpr)
    (fun _ _ b => b) (fun _ _ _ h => (Books.chain f.chain).mp h.books) b) fine b

/-- `owner` has at least `least` shares and lets nobody but the trusted ones
    have any. -/
structure Guarded (cd : TxCall) (hs trusted : List Nat) (owner least : Nat) (s : Own) : Prop where
  holds : least ≤ balance cd s owner
  limits : ∀ b ∈ hs, b ∉ trusted → limit cd s owner b = 0

/-- Nobody but the trusted ones takes a share from its owner or gets leave to:
    not in one call and not in all that the asset nests in it. Permit2 has to be
    trusted, whom every token of Solady lets have all, and a `permit` that the
    owner signed is a call of its own. -/
theorem stranger (cd : TxCall) (hs trusted : List Nat) (owner least : Nat) (s : Own) (apart : Apart cd hs)
    (lone : Lone cd hs) (fine : Among cd hs cd) (other : cd.sender ∉ trusted) (unsigned : ¬ Permits cd owner)
    (has : owner ∈ hs) (self : owner ∈ trusted) (permit2 : PERMIT2 ∈ trusted) (b : Books cd hs s)
    (g : Guarded cd hs trusted owner least s) :
    Run.wp (Touched dispatch fun c => Among cd hs c ∧ c.sender ∉ trusted ∧ ¬ Permits c owner) (dispatch cd s)
      (Leaves fun t => Books cd hs t ∧ Guarded cd hs trusted owner least t) := by
  refine always (I := fun t => Books cd hs t ∧ Guarded cd hs trusted owner least t) (fun e ⟨b,g⟩ => ⟨books_same e b,?_⟩)
    (fun c s ⟨f,o,n⟩ i => ?_) ⟨fine,other,unsigned⟩ ⟨b,g⟩
  · have b := e.slot (held cd owner) (Nat.mod_lt _ (by decide))
    exact ⟨Nat.le_trans g.holds (Nat.le_of_eq b.symm),fun a m n =>
      (e.slot (limitKey cd owner a) (Nat.mod_lt _ (by decide))).trans (g.limits a m n)⟩
  · have me := names_sender fun a m => f.named a (List.mem_append_left _ m)
    have ne : owner ≠ c.sender := fun e => o (e ▸ self)
    refine one_call (Apart.chain f.chain apart) f.named (fun _ i => (Books.chain f.chain).mpr i.1) (fun _ _ i => ⟨i.1,i.2.holds,i.2.limits⟩)
      (fun s t i h => ⟨(Books.chain f.chain).mp h.books,?_,fun a m n' => ?_⟩) i
    · have safe := (h.safe _ has ne).resolve_left fun e => o (e ▸ permit2)
      rw [same_balance f.chain, same_limit f.chain, i.2.limits _ me o] at safe
      exact Nat.le_trans i.2.holds safe
    · have less := (h.limits (Lone.chain f.chain lone) _ has a m ne).resolve_right n
      rw [same_limit f.chain, i.2.limits a m n'] at less
      exact Nat.le_zero.mp less

/-- A new vault has no storage, and its books are in order. -/
theorem fresh_books (cd : TxCall) (hs : List Nat) (s : Own) (empty : ∀ k, s.slot k % W = 0) : Books cd hs s :=
  BackedOn.empty (empty _) fun _ _ => empty _
end

/-! ### That the hypotheses can hold

A hash that keeps small accounts and the seeds apart, three accounts and a state
in which all that is asked above holds at once. Account 3 deposits 50 of an asset
of which the vault has 99, for account 2. -/

namespace Toy

/-- The two slots of an account take 32 bytes and an allowance 52. -/
private def hash (bytes : List Nat) : Nat :=
  2^200 * bytes.length + 2^100 * beNat (bytes.take 20) 0 + beNat (bytes.drop 20) 0 % 2^100

/-- The words of `deposit(50,2)`. -/
private def cd : TxCall where
  data i := if i < 4 then [0x6e, 0x55, 0x3f, 0x65].getD i 0 else if i = 35 then 50 else if i = 67 then 2 else 0
  size := 68
  value := 0
  chain := {hash}
  caller := 3
  static := false
  self := 9
  blockCtx := ⟨0,0,0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩

private def holders : List Nat := [1,2,3]

/-- Account 1 has 40 shares and account 2 has 9. -/
private def state : Own where
  store := {
    slot := fun k => if k = SUPPLY then 49 else if k = held cd 1 then 40 else if k = held cd 2 then 9 else 0
    temp := fun _ => 0
    balance := 0 }
  logs := []

/-- What `stranger` asks, and so what `every_call` does, all at once. -/
example : Apart cd holders ∧ Lone cd holders ∧ Among cd holders cd ∧ Books cd holders state ∧
    cd.sender ∉ [1,PERMIT2] ∧ ¬ Permits cd 1 ∧ Guarded cd holders [1,PERMIT2] 1 40 state :=
  ⟨⟨by decide +kernel,by decide +kernel,by unfold Clear; decide +kernel,by unfold Clear; decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,⟨rfl,by decide +kernel⟩,by unfold Books; decide +kernel,by decide +kernel,
    by unfold Permits; decide +kernel,⟨by decide +kernel,by decide +kernel⟩⟩

end Toy

/-! No other axiom in any of it. -/

/-- info: 'VaultSpec.one_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.one_call

/-- info: 'VaultSpec.every_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.every_call

/-- info: 'VaultSpec.stranger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.stranger

/-- info: 'VaultSpec.fresh_books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.fresh_books

/-! ### Of the deployed code

The code of the account is the runtime with the word of the asset after it. -/

/-- Whatever anyone sends to the vault. -/
theorem runtime_every_call (cd : TxCall) (hs : List Nat) (s : Own) (asset : Address) (own : Deployed Verified.code cd asset)
    (apart : Apart cd hs) (fine : Among cd hs cd) (b : Books cd hs s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧
      r.wp (Touched dispatch (Among cd hs)) (Leaves (Books cd hs)) :=
  ⟨_,Verified.bytecode _ rfl cd s own,every_call cd hs s apart fine b⟩

/-- Whatever others than an owner of shares and those whom it trusts send. -/
theorem runtime_stranger (cd : TxCall) (hs trusted : List Nat) (owner least : Nat) (s : Own) (asset : Address)
    (own : Deployed Verified.code cd asset) (apart : Apart cd hs) (lone : Lone cd hs) (fine : Among cd hs cd)
    (other : cd.sender ∉ trusted) (unsigned : ¬ Permits cd owner) (has : owner ∈ hs) (self : owner ∈ trusted)
    (permit2 : PERMIT2 ∈ trusted) (b : Books cd hs s) (g : Guarded cd hs trusted owner least s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧
      r.wp (Touched dispatch fun c => Among cd hs c ∧ c.sender ∉ trusted ∧ ¬ Permits c owner)
        (Leaves fun t => Books cd hs t ∧ Guarded cd hs trusted owner least t) :=
  ⟨_,Verified.bytecode _ rfl cd s own,stranger cd hs trusted owner least s apart lone fine other unsigned has self permit2 b g⟩

/-- A call of a method: its selector, no ether and at least the words of its
    arguments. Bytes after them are allowed. -/
structure CallOf (cd : TxCall) (selector words : Nat) : Prop where
  selected : wshr 224 (cd.toCall 0) = selector
  free : callValue cd.toCall = 0
  size : 4 + 32 * words ≤ dataSize cd.toCall

section
variable (allowed : Allowed) (cd : TxCall) (s : Own) (asset : Address) (h : Nat)
  (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a) (own : Deployed Verified.code cd asset)
include quiet own

/-- The vault called with `deposit(uint256,address)`. Where the asset then has
    `assets` more for the vault, a share is worth no less than before. -/
theorem runtime_deposit (c : CallOf cd 0x6e553f65 2) (to : cd.toCall 36 < 2^160) (apart : held cd (cd.toCall 36) ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => ∃ shares, out = [shares] ∧ shares = toShares (supply s) h (cd.toCall 4) ∧
          Deposited allowed cd s asset h (cd.toCall 36) (cd.toCall 4) shares t ∧
          NoLess (supply s) h (supply t) (h + cd.toCall 4)
      | x => Undone x := by
  have a := address_val to
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[24]) dispatch.distinct
    (List.getElem_mem _) c.selected (.inr c.free) c.size
    (f := deposit (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) >>= fun a => pure [a.val]) (by
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address to]
      rfl)]
  refine ((deposit_result quiet own (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) (by rwa [a])).returns
    fun a => [a.val]).imp fun r h => ?_
  cases r with
  | returns =>
    obtain ⟨n,rfl,eq,d⟩ := h
    rw [a] at d
    exact ⟨_,rfl,eq,d,d.supply ▸ price_in d.fair⟩
  | _ => exact h

/-- The vault called with `mint(uint256,address)`. -/
theorem runtime_mint (c : CallOf cd 0x94bf804d 2) (to : cd.toCall 36 < 2^160) (apart : held cd (cd.toCall 36) ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => ∃ assets, out = [assets] ∧ assets = toAssetsUp (supply s) h (cd.toCall 4) ∧
          Deposited allowed cd s asset h (cd.toCall 36) assets (cd.toCall 4) t ∧ NoLess (supply s) h (supply t) (h + assets)
      | x => Undone x := by
  have a := address_val to
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[25]) dispatch.distinct
    (List.getElem_mem _) c.selected (.inr c.free) c.size
    (f := Vault4626.mint (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) >>= fun a => pure [a.val]) (by
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address to]
      rfl)]
  refine ((mint_result quiet own (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) (by rwa [a])).returns
    fun a => [a.val]).imp fun r h => ?_
  cases r with
  | returns =>
    obtain ⟨n,rfl,eq,d⟩ := h
    rw [a] at d
    exact ⟨_,rfl,eq,d,d.supply ▸ price_in d.fair⟩
  | _ => exact h

omit quiet own in
/-- An owner has no more shares than there are: `Books` says so. -/
private theorem price_after {to owner assets shares : Nat} {t : Own}
    (w : Withdrawn allowed cd s asset h to owner assets shares t) (some_ : balance cd s owner ≤ supply s) :
    assets ≤ h ∧ NoLess (supply s) h (supply t) (h - assets) := by
  have le := Nat.le_trans w.covered some_
  have small : supply s < W := Nat.mod_lt _ (by decide)
  rw [show supply t = supply s - shares from w.supply.trans (by unfold wsub W at *; omega)]
  exact price_out w.fair le

/-- The vault called with `withdraw(uint256,address,address)`. Where the asset
    then has `assets` less for the vault, a share is worth no less than before. -/
theorem runtime_withdraw (c : CallOf cd 0xb460af94 3) (to : cd.toCall 36 < 2^160) (o : cd.toCall 68 < 2^160)
    (apart : held cd (cd.toCall 68) ≠ SUPPLY) (a : limitKey cd (cd.toCall 68) cd.sender ≠ held cd (cd.toCall 68))
    (b : limitKey cd (cd.toCall 68) cd.sender ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => ∃ shares, out = [shares] ∧ shares = toSharesUp (supply s) h (cd.toCall 4) ∧
          Withdrawn allowed cd s asset h (cd.toCall 36) (cd.toCall 68) (cd.toCall 4) shares t ∧
          (balance cd s (cd.toCall 68) ≤ supply s →
            cd.toCall 4 ≤ h ∧ NoLess (supply s) h (supply t) (h - cd.toCall 4))
      | x => Undone x := by
  have x := address_val to
  have y := address_val o
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[26]) dispatch.distinct
    (List.getElem_mem _) c.selected (.inr c.free) c.size
    (f := withdraw (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) (Address.ofWord (cd.toCall 68)) >>=
      fun a => pure [a.val]) (by
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address to]
      change (Prelude.checkedAddress (cd.toCall 68)).bind _ = _
      rw [External.checked_address o]
      rfl)]
  refine ((withdraw_result quiet own (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) (Address.ofWord (cd.toCall 68))
    (by rwa [y]) (by rwa [y]) (by rwa [y])).returns fun a => [a.val]).imp fun r h => ?_
  cases r with
  | returns =>
    obtain ⟨n,rfl,eq,d⟩ := h
    rw [x, y] at d
    exact ⟨_,rfl,eq,d,price_after allowed cd s asset _ d⟩
  | _ => exact h

/-- The vault called with `redeem(uint256,address,address)`. -/
theorem runtime_redeem (c : CallOf cd 0xba087652 3) (to : cd.toCall 36 < 2^160) (o : cd.toCall 68 < 2^160)
    (apart : held cd (cd.toCall 68) ≠ SUPPLY) (a : limitKey cd (cd.toCall 68) cd.sender ≠ held cd (cd.toCall 68))
    (b : limitKey cd (cd.toCall 68) cd.sender ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => ∃ assets, out = [assets] ∧ assets = toAssets (supply s) h (cd.toCall 4) ∧
          Withdrawn allowed cd s asset h (cd.toCall 36) (cd.toCall 68) assets (cd.toCall 4) t ∧
          (balance cd s (cd.toCall 68) ≤ supply s → assets ≤ h ∧ NoLess (supply s) h (supply t) (h - assets))
      | x => Undone x := by
  have x := address_val to
  have y := address_val o
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[27]) dispatch.distinct
    (List.getElem_mem _) c.selected (.inr c.free) c.size
    (f := redeem (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) (Address.ofWord (cd.toCall 68)) >>=
      fun a => pure [a.val]) (by
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address to]
      change (Prelude.checkedAddress (cd.toCall 68)).bind _ = _
      rw [External.checked_address o]
      rfl)]
  refine ((redeem_result quiet own (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) (Address.ofWord (cd.toCall 68))
    (by rwa [y]) (by rwa [y]) (by rwa [y])).returns fun a => [a.val]).imp fun r h => ?_
  cases r with
  | returns =>
    obtain ⟨n,rfl,eq,d⟩ := h
    rw [x, y] at d
    exact ⟨_,rfl,eq,d,price_after allowed cd s asset _ d⟩
  | _ => exact h

/-- What the six methods answer that only say what an amount is worth:
    `convertToShares` and `previewDeposit`, `convertToAssets` and
    `previewRedeem`, `previewMint`, and `previewWithdraw`. Each of the four
    methods above moves what its preview says. -/
def worth (selector S h n : Nat) : Nat :=
  if selector ∈ [0xc6e6f592, 0xef8b30f7] then toShares S h n
  else if selector ∈ [0x07a2d13a, 0x4cdad506] then toAssets S h n
  else if selector = 0xb3d7f6b9 then toAssetsUp S h n else toSharesUp S h n

omit quiet in
private theorem asked {x : Query U256} {n : Nat}
    (hit : dispatch cd s = (x.toTx >>= fun a => pure [a.val]) cd s)
    (result : (x.toTx cd s).ends allowed (fun out t => out.val = n ∧ t = s) Undone) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => out = [n] ∧ t = s
      | x => Undone x := by
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [hit]
  refine (result.returns fun a => [a.val]).imp fun r h => ?_
  cases r with
  | returns => obtain ⟨n,rfl,rfl,rfl⟩ := h; exact ⟨rfl,rfl⟩
  | _ => exact h

/-- The vault called with one of them. -/
theorem runtime_worth (selector : Nat)
    (one : selector ∈ [0xc6e6f592, 0xef8b30f7, 0x07a2d13a, 0x4cdad506, 0xb3d7f6b9, 0x0a28a477]) (c : CallOf cd selector 1) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => out = [worth selector (supply s) h (cd.toCall 4)] ∧ t = s
      | x => Undone x := by
  let n : U256 := Word256.read cd.toCall 4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl | rfl | rfl | rfl
  · exact asked allowed cd s asset own (External.dispatch_hit (m := dispatch.methods[14]) dispatch.distinct
      (List.getElem_mem _) c.selected (.inr c.free) c.size rfl) (sharesOf_result quiet own n)
  · exact asked allowed cd s asset own (External.dispatch_hit (m := dispatch.methods[16]) dispatch.distinct
      (List.getElem_mem _) c.selected (.inr c.free) c.size rfl) (sharesOf_result quiet own n)
  · exact asked allowed cd s asset own (External.dispatch_hit (m := dispatch.methods[15]) dispatch.distinct
      (List.getElem_mem _) c.selected (.inr c.free) c.size rfl) (assetsOf_result quiet own n)
  · exact asked allowed cd s asset own (External.dispatch_hit (m := dispatch.methods[19]) dispatch.distinct
      (List.getElem_mem _) c.selected (.inr c.free) c.size rfl) (assetsOf_result quiet own n)
  · exact asked allowed cd s asset own (External.dispatch_hit (m := dispatch.methods[17]) dispatch.distinct
      (List.getElem_mem _) c.selected (.inr c.free) c.size rfl) (assetsOfUp_result quiet own n)
  · exact asked allowed cd s asset own (External.dispatch_hit (m := dispatch.methods[18]) dispatch.distinct
      (List.getElem_mem _) c.selected (.inr c.free) c.size rfl) (sharesOfUp_result quiet own n)
end

/-- Two calls of the vault, one after the other: the shares that a deposit made
    bring back no more than was paid for them, if the asset has for the vault
    what it had and the deposit. -/
theorem runtime_round_trip (allowed later : Allowed) (cd next : TxCall) (s : Own) (asset : Address) (h : Nat)
    (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a)
    (quiet' : ∀ q s a, later q s a → Quiet next asset (h + cd.toCall 4) q s a)
    (own : Deployed Verified.code cd asset) (own' : Deployed Verified.code next asset)
    (c : CallOf cd 0x6e553f65 2) (to : cd.toCall 36 < 2^160) (apart : held cd (cd.toCall 36) ≠ SUPPLY)
    (c' : CallOf next 0xba087652 3) (to' : next.toCall 36 < 2^160) (o : next.toCall 68 < 2^160)
    (apart' : held next (next.toCall 68) ≠ SUPPLY)
    (a : limitKey next (next.toCall 68) next.sender ≠ held next (next.toCall 68))
    (b : limitKey next (next.toCall 68) next.sender ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => out = [next.toCall 4] →
          ∃ r', Runs next t (Verified.code ++ wordsBytes [asset.val]) r' ∧ r'.wp later fun
            | .returns back _ => ∃ assets, back = [assets] ∧ assets ≤ cd.toCall 4
            | x => Undone x
      | x => Undone x := by
  obtain ⟨r,runs,ends⟩ := runtime_deposit allowed cd s asset h quiet own c to apart
  refine ⟨r,runs,ends.imp fun x e => ?_⟩
  cases x with
  | returns out t =>
    intro made
    obtain ⟨shares,rfl,_,d,_⟩ := e
    have same : shares = next.toCall 4 := (List.cons.inj made).1
    obtain ⟨r',runs',ends'⟩ := runtime_redeem later next t asset _ quiet' own' c' to' o apart' a b
    refine ⟨r',runs',ends'.imp fun y e => ?_⟩
    cases y with
    | returns back u =>
      obtain ⟨assets,rfl,eq,_⟩ := e
      exact ⟨_,rfl,by rw [eq, ← same, d.supply]; exact no_gain d.fair⟩
    | _ => exact e
  | _ => exact e

private theorem codeBytes : ∀ b ∈ Verified.code, b < 256 := by
  unfold Verified.code
  exact fun b => Tarn.Kernel.bytesOf_lt _ _ b

/-- The constructor returns the runtime with the word of the asset after it and
    writes nothing. -/
theorem runtime_create (cd : TxCall) (s : Own) (asset : Address) (rest : List Nat) (free : callValue cd.toCall = 0) :
    let args := wordsBytes [asset.val] ++ rest
    let out := create Verified.code args cd s
    Runs cd s (Created.code ++ (Verified.code ++ args)) out ∧
      returnedBytes out = some (Verified.code ++ wordsBytes [asset.val],s) := by
  dsimp only
  refine ⟨Created.bytecode _ cd s,?_⟩
  have value (k : Nat → External.Entry) : (Core.callValue >>= k) cd s = k (callValue cd.toCall) cd s := by
    unfold Core.callValue; rfl
  have a0 : wordAt _ 0 = asset.val := (wordAt_words rest [asset.val] 0 Nat.zero_lt_one).trans (address_mod asset)
  have la : asset.val ≤ 2^160-1 := Nat.le_of_lt_succ asset.bound
  have eq : create Verified.code (wordsBytes [asset.val] ++ rest) cd s = deploy Verified.code [asset.val] cd s := by
    simp only [create, Constructor.unpaid, value, free, decide_true, Tx.bind_apply, req_apply, ite_true, Run.bind,
      Constructor.addr, codeArg, a0, la, address_same, construct, Config.words]
    rfl
  rw [eq]
  exact returned_deploy codeBytes _ _ _

/-- info: 'VaultSpec.runtime_every_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_every_call

/-- info: 'VaultSpec.runtime_stranger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_stranger

/-- info: 'VaultSpec.runtime_deposit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_deposit

/-- info: 'VaultSpec.runtime_mint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_mint

/-- info: 'VaultSpec.runtime_withdraw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_withdraw

/-- info: 'VaultSpec.runtime_redeem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_redeem

/-- info: 'VaultSpec.runtime_worth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_worth

/-- info: 'VaultSpec.runtime_round_trip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_round_trip

/-- info: 'VaultSpec.runtime_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VaultSpec.runtime_create

end VaultSpec
