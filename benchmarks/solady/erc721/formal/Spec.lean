-- SPDX-License-Identifier: MIT
/- What holds of every call of the token contract, and what its deployed code
   does. NftSpec.lean has what each part of a method does, and Statements.lean
   carries it to the bytecode: both speak of the same `dispatch`. A receiver
   may call the contract back as often and as deep as it likes. -/
import Statements
import NftSpec
import Tarn.Tx.Spec.Methods

namespace NftSpec
open Tarn hiding dispatch
open Tarn.Tx Nft Nested

/-! ### Whom and what a call names -/

section
variable {cd : TxCall}

private theorem address_word (n : Nat) : (Address.ofWord n).val = n % 2^160 := by simp only [tx_frame]

theorem named_sender {hs : List Nat} (named : ∀ a ∈ accounts cd, a ∈ hs) : cd.sender ∈ hs := named _ (by
  unfold accounts; dsimp only; repeat' split
  all_goals exact List.mem_cons_self)

theorem named_two {hs : List Nat} (named : ∀ a ∈ accounts cd, a ∈ hs)
    (h : Prelude.selector cd.toCall ∈ [0x23b872dd, 0x42842e0e, 0xb88d4fde]) :
    (Address.ofWord (Prelude.argWord cd.toCall 0)).val ∈ hs ∧ (Address.ofWord (Prelude.argWord cd.toCall 1)).val ∈ hs := by
  unfold accounts at named
  simp only [h, ite_true, List.forall_mem_cons] at named
  rw [address_word, address_word]
  exact named.2.imp_right And.left

theorem named_one {hs : List Nat} (named : ∀ a ∈ accounts cd, a ∈ hs)
    (h : Prelude.selector cd.toCall ∈ [0x095ea7b3, 0xa22cb465, 0x40c10f19, 0x8832e6e3]) :
    (Address.ofWord (Prelude.argWord cd.toCall 0)).val ∈ hs := by
  have no : Prelude.selector cd.toCall ∉ [0x23b872dd, 0x42842e0e, 0xb88d4fde] := fun g => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g h
    omega
  unfold accounts at named
  simp only [h, no, ite_true, ite_false, List.forall_mem_cons] at named
  rw [address_word]
  exact named.2.1

theorem listed_third {ids : List Nat} (listed : ∀ i ∈ token cd, i ∈ ids)
    (h : Prelude.selector cd.toCall ∈ [0x23b872dd, 0x42842e0e, 0xb88d4fde]) : Prelude.argWord cd.toCall 2 ∈ ids := by
  unfold token at listed
  simp only [h, ite_true, List.forall_mem_cons] at listed
  exact listed.1

theorem listed_second {ids : List Nat} (listed : ∀ i ∈ token cd, i ∈ ids)
    (h : Prelude.selector cd.toCall ∈ [0x095ea7b3, 0x40c10f19, 0x8832e6e3]) : Prelude.argWord cd.toCall 1 ∈ ids := by
  have no : Prelude.selector cd.toCall ∉ [0x23b872dd, 0x42842e0e, 0xb88d4fde] := fun g => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g h
    omega
  unfold token at listed
  simp only [h, no, ite_true, ite_false, List.forall_mem_cons] at listed
  exact listed.1

theorem listed_first {ids : List Nat} (listed : ∀ i ∈ token cd, i ∈ ids)
    (h : Prelude.selector cd.toCall = 0x42966c68) : Prelude.argWord cd.toCall 0 ∈ ids := by
  unfold token at listed
  simpa [h] using listed
end

/-! ### Every call -/

section
variable {cd : TxCall} {hs ids : List Nat} {s : Own} {I : Own → Prop}

/-- One call of any kind, from the moment it starts: what holds after all that
    `Did` allows holds at its end, if whoever is asked keeps it. -/
theorem one_call (apart : Apart cd hs ids) (named : ∀ a ∈ accounts cd, a ∈ hs) (listed : ∀ i ∈ token cd, i ∈ ids)
    (b : Books cd hs ids s) (did : ∀ t, Did cd hs ids s t → I t) :
    Run.wp (Preserves I) (dispatch cd s) (Leaves I) := by
  have start : I s := did s .nothing
  have me := named_sender named
  have sender : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  have ends {t : Own} (h : I t) : Run.wp (Preserves I) ((pure [] : Tx (List Nat)) cd t) (Leaves I) := h
  have moves {src dst : Address} {id : U256} {k : Unit → Tx (List Nat)} (a : src.val ∈ hs) (c : dst.val ∈ hs)
      (i : id.val ∈ ids) (h : ∀ t, I t → Run.wp (Preserves I) (k () cd t) (Leaves I)) :
      Run.wp (Preserves I) ((move src dst id >>= k) cd s) (Leaves I) :=
    move_wp (apart.clear i a c) (fun _ _ => trivial) (fun _ => trivial) fun _ t may _ _ p =>
      h t (did t (.passed i (fun _ => c) (fun _ => may) p))
  have mints {dst : Address} {id : U256} {k : Unit → Tx (List Nat)} (c : dst.val ∈ hs)
      (i : id.val ∈ ids) (h : ∀ t, I t → Run.wp (Preserves I) (k () cd t) (Leaves I)) :
      Run.wp (Preserves I) ((mintTo dst id >>= k) cd s) (Leaves I) :=
    mint_wp (apart.both _ c _ i).1 (fun _ _ => trivial) (fun _ => trivial) fun _ t _ p =>
      h t (did t (.passed i (fun _ => c) (fun h => absurd rfl h) p))
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro sel xs dec
  · exact view_leaves (cd := cd) (x := name) start
  · exact view_leaves (cd := cd) (x := symbol) start
  · exact query_leaves (cd := cd) (x := (tokenURI xs.1)) start
  · exact query_leaves (cd := cd) (x := (Nft.ownerOf xs.1)) start
  · exact query_leaves (cd := cd) (x := (balanceOf xs.1)) start
  · exact query_leaves (cd := cd) (x := (getApproved xs.1)) start
  · exact query_leaves (cd := cd) (x := (isApprovedForAll xs.1 xs.2.1)) start
  · exact query_leaves (cd := cd) (x := supportsInterface) start
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.word_eq
    have i : xs.2.1.val ∈ ids := f ▸ listed_second listed (by rw [sel]; decide)
    exact approve_wp (fun _ _ => trivial) (fun _ => trivial) fun t may h _ => did t (.approved i may h)
  · obtain ⟨e,_⟩ := dec.address_eq
    have o : xs.1.val ∈ hs := e ▸ named_one named (by rw [sel]; decide)
    exact every_set_wp (fun _ => trivial) fun t h => did t (.every o h)
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,dec⟩ := dec.address_eq
    obtain ⟨g,_⟩ := dec.word_eq
    have two := named_two named (by rw [sel]; decide)
    exact moves (e ▸ two.1) (f ▸ two.2) (g ▸ listed_third listed (by rw [sel]; decide)) fun _ h => h
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,dec⟩ := dec.address_eq
    obtain ⟨g,_⟩ := dec.word_eq
    have two := named_two named (by rw [sel]; decide)
    change Run.wp _ (((move xs.1 xs.2.1 xs.2.2.1 >>= fun _ => checkReceived _ _ _ _ _) >>= fun _ => pure []) cd s) _
    rw [Tx.bind_assoc]
    exact moves (e ▸ two.1) (f ▸ two.2) (g ▸ listed_third listed (by rw [sel]; decide)) fun _ h => received_wp h
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,dec⟩ := dec.address_eq
    obtain ⟨g,_⟩ := dec.word_eq
    have two := named_two named (by rw [sel]; decide)
    refine view_wp (fun _ => trivial) fun d => ?_
    change Run.wp _ (((d.bytes.toTx >>= fun bytes => move xs.1 xs.2.1 xs.2.2.1 >>= fun _ => checkReceived _ _ _ _ bytes) >>=
      fun _ => pure []) cd s) _
    rw [Tx.bind_assoc]
    refine view_wp (fun _ => trivial) fun bytes => ?_
    rw [Tx.bind_assoc]
    exact moves (e ▸ two.1) (f ▸ two.2) (g ▸ listed_third listed (by rw [sel]; decide)) fun _ h => received_wp h
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨g,_⟩ := dec.word_eq
    exact mints (e ▸ named_one named (by rw [sel]; decide)) (g ▸ listed_second listed (by rw [sel]; decide)) fun _ h => h
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨g,_⟩ := dec.word_eq
    refine view_wp (fun _ => trivial) fun d => ?_
    change Run.wp _ (((d.bytes.toTx >>= fun bytes => mintTo xs.1 xs.2.1 >>= fun _ => checkReceived _ _ _ _ bytes) >>=
      fun _ => pure []) cd s) _
    rw [Tx.bind_assoc]
    refine view_wp (fun _ => trivial) fun bytes => ?_
    rw [Tx.bind_assoc]
    exact mints (e ▸ named_one named (by rw [sel]; decide)) (g ▸ listed_second listed (by rw [sel]; decide))
      fun _ h => received_wp h
  · obtain ⟨g,_⟩ := dec.word_eq
    have i : xs.1.val ∈ ids := g ▸ listed_first listed sel
    change Run.wp _ ((burnBy (Address.ofWord cd.sender) xs.1 >>= fun _ => pure []) cd s) _
    exact burn_wp (fun some_ => apart.both _ ((b.known _ i).resolve_left some_) _ i) (fun _ _ => trivial)
      (fun _ => trivial) fun _ t may some_ p => did t (.passed i (fun h => absurd rfl h) (fun _ => sender ▸ may) p)

/-! Another call on the same chain computes the same slots. -/

private theorem same_keys {other : TxCall} (h : other.chain = cd.chain) :
    key other = key cd ∧ countKey other = countKey cd ∧ everyKey other = everyKey cd := by
  have (parts : List (Nat × Nat × Nat)) : keccakOf other.toCall parts = keccakOf cd.toCall parts := by
    unfold keccakOf Call.hashParts
    rw [show other.toCall.chain = cd.toCall.chain from h]
  exact ⟨funext fun _ => by unfold key; rw [this],funext fun _ => this _,funext fun _ => funext fun _ => this _⟩

private theorem Apart.chain {other : TxCall} (h : other.chain = cd.chain) (a : Apart cd hs ids) : Apart other hs ids := by
  obtain ⟨x,y,z⟩ := same_keys h
  have w : besides other = besides cd := funext fun _ => by unfold besides; rw [x]
  obtain ⟨p,q,r,u,v⟩ := a
  exact ⟨p,by rwa [x, w],by rwa [y],by rwa [x, y, w],by rwa [x, y, z, w]⟩

private theorem Books.chain {other : TxCall} (h : other.chain = cd.chain) : Books other hs ids s ↔ Books cd hs ids s := by
  obtain ⟨x,y,_⟩ := same_keys h
  have o : ownerOf other s = ownerOf cd s := funext fun _ => by unfold ownerOf; rw [x]
  have c : count other s = count cd s := funext fun _ => by unfold count; rw [y]
  have n : tokensOf other s ids = tokensOf cd s ids := funext fun _ => by unfold tokensOf; rw [o]
  exact ⟨fun ⟨a,b⟩ => ⟨o ▸ a,c ▸ n ▸ b⟩,fun ⟨a,b⟩ => ⟨o ▸ a,c ▸ n ▸ b⟩⟩

private theorem Guarded.chain {other : TxCall} {trusted : List Nat} {owner id : Nat} (h : other.chain = cd.chain) :
    Guarded other hs trusted owner id s ↔ Guarded cd hs trusted owner id s := by
  obtain ⟨x,_,z⟩ := same_keys h
  have o : ownerOf other s = ownerOf cd s := funext fun _ => by unfold ownerOf; rw [x]
  have a : approvedFor other s = approvedFor cd s := funext fun _ => by unfold approvedFor besides; rw [x]
  have e : Every other s = Every cd s := funext fun _ => funext fun _ => by unfold Every; rw [z]
  exact ⟨fun ⟨p,q,r⟩ => ⟨o ▸ p,a ▸ q,e ▸ r⟩,fun ⟨p,q,r⟩ => ⟨o ▸ p,a ▸ q,e ▸ r⟩⟩

private theorem same_words {t : Own} (h : Own.Same s t) :
    ownerOf cd t = ownerOf cd s ∧ approvedFor cd t = approvedFor cd s ∧ count cd t = count cd s ∧
      ∀ a b, Every cd t a b ↔ Every cd s a b := by
  have lt (n : Nat) : n % W < W := Nat.mod_lt _ (by decide)
  refine ⟨funext fun i => ?_,funext fun _ => h.slot _ (lt _),funext fun a => ?_,fun a b => ?_⟩
  · have := congrArg (· % 2^160) (h.slot (key cd i) (lt _))
    exact (low_owner _).symm.trans (this.trans (low_owner _))
  · have := congrArg (· % 2^32) (h.slot (countKey cd a) (lt _))
    exact (low_count _).symm.trans (this.trans (low_count _))
  · unfold Every
    rw [h.slot (everyKey cd a b) (lt _)]
end

/-- The calls with the hash of `cd` that name nobody but `hs` and no token but
    `ids`. -/
structure Among (cd : TxCall) (hs ids : List Nat) (other : TxCall) : Prop where
  chain : other.chain = cd.chain
  named : ∀ a ∈ accounts other, a ∈ hs
  listed : ∀ i ∈ token other, i ∈ ids

section
variable {cd : TxCall} {hs ids : List Nat} {s : Own}

private theorem books_same {t : Own} (h : Own.Same s t) (b : Books cd hs ids s) : Books cd hs ids t := by
  obtain ⟨o,_,c,_⟩ := same_words (cd := cd) h
  have n : tokensOf cd t ids = tokensOf cd s ids := funext fun _ => by unfold tokensOf; rw [o]
  exact ⟨o ▸ b.known,c ▸ n ▸ b.counted⟩

/-- A call leaves the books in order, whatever a receiver does that it asks,
    calls of this contract included. -/
theorem every_call (cd : TxCall) (hs ids : List Nat) (s : Own) (apart : Apart cd hs ids) (fine : Among cd hs ids cd)
    (b : Books cd hs ids s) : Run.wp (Touched dispatch (Among cd hs ids)) (dispatch cd s) (Leaves (Books cd hs ids)) :=
  always books_same (fun _ _ f b => one_call (Apart.chain f.chain apart) f.named f.listed ((Books.chain f.chain).mpr b)
    fun _ did => (Books.chain f.chain).mp (did.books (Apart.chain f.chain apart) (named_sender f.named)
      ((Books.chain f.chain).mpr b))) fine b

/-- Nobody but the trusted ones takes a token from its owner or gets leave to:
    not in one call and not in all that a receiver nests in it. -/
theorem stranger (cd : TxCall) (hs ids trusted : List Nat) (owner id : Nat) (s : Own) (apart : Apart cd hs ids)
    (fine : Among cd hs ids cd) (other : cd.sender ∉ trusted) (has : owner ∈ hs) (some_ : owner ≠ 0)
    (self : owner ∈ trusted) (mem : id ∈ ids) (b : Books cd hs ids s) (g : Guarded cd hs trusted owner id s) :
    Run.wp (Touched dispatch fun c => Among cd hs ids c ∧ c.sender ∉ trusted) (dispatch cd s)
      (Leaves fun t => Books cd hs ids t ∧ Guarded cd hs trusted owner id t) := by
  refine always (I := fun t => Books cd hs ids t ∧ Guarded cd hs trusted owner id t)
    (fun e ⟨b,g⟩ => ⟨books_same e b,?_⟩) (fun c s ⟨f,o⟩ ⟨b,g⟩ => ?_) ⟨fine,other⟩ ⟨b,g⟩
  · obtain ⟨p,q,_,r⟩ := same_words (cd := cd) e
    exact ⟨p ▸ g.owned,q ▸ g.approved,fun a m n h => g.every a m n ((r _ _).mp h)⟩
  · have ap := Apart.chain f.chain apart
    have me := named_sender f.named
    have b := (Books.chain f.chain).mpr b
    exact one_call ap f.named f.listed b fun t did => ⟨(Books.chain f.chain).mp (did.books ap me b),
      (Guarded.chain f.chain).mp (did.guarded ap b me o has some_ self mem ((Guarded.chain f.chain).mpr g))⟩

/-- A new contract has no storage, and its books are in order. -/
theorem fresh_books (cd : TxCall) (hs ids : List Nat) (s : Own) (empty : ∀ k, s.slot k % W = 0) : Books cd hs ids s := by
  have o (i : Nat) : ownerOf cd s i = 0 := (low_owner _).symm.trans (by rw [empty])
  refine ⟨fun i _ => .inl (o i),fun a _ some_ => ?_⟩
  have none_ : tokensOf cd s ids a = 0 := by
    unfold tokensOf
    induction ids with
    | nil => rfl
    | cons i l ih =>
      show (if ownerOf cd s i = a then 1 else 0) + _ = 0
      rw [o, ite_eq_right (Ne.symm some_)]
      exact (Nat.zero_add _).trans ih
  rw [none_]
  exact (low_count _).symm.trans (by rw [empty])
end

/-- No token stays with an account that has code and does not say that it takes
    it, by a safe transfer or a safe mint. All three methods revert then, so the
    state is that before the call. -/
theorem unwilling (cd : TxCall) (s : Own) (to : Nat) (named : to = cd.toCall 36 % 2^160 ∧
      wshr 224 (cd.toCall 0) ∈ [0x42842e0e, 0xb88d4fde] ∨ to = cd.toCall 4 % 2^160 ∧ wshr 224 (cd.toCall 0) = 0x8832e6e3) :
    Run.wp (Unwilling to) (dispatch cd s) fun x => x.left = none := by
  have named : to = (Address.ofWord (Prelude.argWord cd.toCall 1)).val ∧
      Prelude.selector cd.toCall ∈ [0x42842e0e, 0xb88d4fde] ∨ to = (Address.ofWord (Prelude.argWord cd.toCall 0)).val ∧
      Prelude.selector cd.toCall = 0x8832e6e3 := by rw [address_word, address_word]; exact named
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => rfl) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro sel xs dec <;> rw [sel] at named <;>
    try (exfalso; simp at named; done)
  · obtain ⟨_,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.address_eq
    obtain ⟨rfl,_⟩ := named.resolve_right (by simp)
    change Run.wp _ (((move xs.1 xs.2.1 xs.2.2.1 >>= fun _ => checkReceived _ _ _ _ _) >>= fun _ => pure []) cd s) _
    rw [Tx.bind_assoc, ← f]
    exact move_any (post := fun x => x.left = none) (fun _ => rfl) rfl fun _ => refused_wp
  · obtain ⟨_,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.address_eq
    obtain ⟨rfl,_⟩ := named.resolve_right (by simp)
    rw [← f]
    refine view_wp (fun _ => rfl) fun d => ?_
    change Run.wp _ (((d.bytes.toTx >>= fun bytes => move xs.1 xs.2.1 xs.2.2.1 >>= fun _ => checkReceived _ _ _ _ bytes) >>=
      fun _ => pure []) cd s) _
    rw [Tx.bind_assoc]
    refine view_wp (fun _ => rfl) fun bytes => ?_
    rw [Tx.bind_assoc]
    exact move_any (post := fun x => x.left = none) (fun _ => rfl) rfl fun _ => refused_wp
  · obtain ⟨e,_⟩ := dec.address_eq
    obtain ⟨rfl,_⟩ := named.resolve_left (by simp)
    rw [← e]
    refine view_wp (fun _ => rfl) fun d => ?_
    change Run.wp _ (((d.bytes.toTx >>= fun bytes => mintTo xs.1 xs.2.1 >>= fun _ => checkReceived _ _ _ _ bytes) >>=
      fun _ => pure []) cd s) _
    rw [Tx.bind_assoc]
    refine view_wp (fun _ => rfl) fun bytes => ?_
    rw [Tx.bind_assoc]
    exact mint_any (post := fun x => x.left = none) (fun _ => rfl) rfl fun _ => refused_wp

/-! ### That the hypotheses can hold

A hash that keeps small accounts and tokens apart, three accounts, two tokens
and a state in which all that is asked above holds at once. Account 3 has leave
to move token 7 of account 1, and moves it to account 2. -/

namespace Toy

/-- The three uses of the hash take 28, 32 and 48 bytes, and begin with the
    account that they are about. -/
private def hash (bytes : List Nat) : Nat :=
  2^200 * bytes.length + 2^40 * beNat (bytes.take 20) 0 + beNat (bytes.drop 28) 0

/-- The words of `safeTransferFrom(1,2,7)`. -/
private def cd : TxCall where
  data i := if i < 4 then [0x42, 0x84, 0x2e, 0x0e].getD i 0 else if i = 35 then 1 else if i = 67 then 2
    else if i = 99 then 7 else 0
  size := 100
  value := 0
  chain := {hash}
  caller := 3
  static := false
  self := 9
  blockCtx := ⟨0,0,0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩

private def holders : List Nat := [1,2,3]
private def tokens : List Nat := [7,8]

/-- Account 1 has token 7 and account 2 has token 8. -/
private def state : Own where
  store := {
    slot := fun k => if k = key cd 7 then 1 else if k = besides cd 7 then 3 else if k = key cd 8 then 2
      else if k = countKey cd 1 then 1 else if k = countKey cd 2 then 1 else 0
    temp := fun _ => 0
    balance := 0 }
  logs := []

/-- What `every_call` asks, all at once. -/
example : Apart cd holders tokens ∧ Among cd holders tokens cd ∧ Books cd holders tokens state :=
  ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨rfl,by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩

/-- And what `stranger` asks beside it, for token 8. -/
example : cd.sender ∉ [0,2] ∧ Guarded cd holders [0,2] 2 8 state :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by unfold Every; decide +kernel⟩

/-- A receiver that takes the token gets it, so the conclusions are of a
    transfer that happens. -/
example : (match dispatch cd state with
    | .ask (.codeSize to) _ k => match k 1 with
      | .ask .gas _ k => match k 5000 with
        | .ask (.call who v _ _) s k => to == 2 && who == 2 && v == 0 &&
          match k (.ok (bytesOf 32 (0x150b7a02 * 2^224)) s.store []) with
          | .pure out t => out == [] && ownerOf cd t 7 == 2 && count cd t 1 == 0 && count cd t 2 == 2 &&
              approvedFor cd t 7 == 0
          | _ => false
        | _ => false
      | _ => false
    | _ => false) = true := by decide +kernel

end Toy

/-! No other axiom in any of it. -/

/-- info: 'NftSpec.Books.no_more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.Books.no_more

/-- info: 'NftSpec.one_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.one_call

/-- info: 'NftSpec.every_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.every_call

/-- info: 'NftSpec.stranger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.stranger

/-- info: 'NftSpec.unwilling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.unwilling

/-- info: 'NftSpec.fresh_books' depends on axioms: [propext] -/
#guard_msgs in #print axioms NftSpec.fresh_books

/-! ### Of the deployed code -/

/-- Whatever anyone sends to the runtime. -/
theorem runtime_every_call (cd : TxCall) (hs ids : List Nat) (s : Own) (apart : Apart cd hs ids)
    (fine : Among cd hs ids cd) (b : Books cd hs ids s) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (Touched dispatch (Among cd hs ids)) (Leaves (Books cd hs ids)) :=
  ⟨_,Verified.bytecode cd s,every_call cd hs ids s apart fine b⟩

/-- Whatever others than the owner of a token and those whom it trusts send to
    the runtime. -/
theorem runtime_stranger (cd : TxCall) (hs ids trusted : List Nat) (owner id : Nat) (s : Own) (apart : Apart cd hs ids)
    (fine : Among cd hs ids cd) (other : cd.sender ∉ trusted) (has : owner ∈ hs) (some_ : owner ≠ 0)
    (self : owner ∈ trusted) (mem : id ∈ ids) (b : Books cd hs ids s) (g : Guarded cd hs trusted owner id s) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (Touched dispatch fun c => Among cd hs ids c ∧ c.sender ∉ trusted)
      (Leaves fun t => Books cd hs ids t ∧ Guarded cd hs trusted owner id t) :=
  ⟨_,Verified.bytecode cd s,stranger cd hs ids trusted owner id s apart fine other has some_ self mem b g⟩

/-- Why a transfer reverts. -/
inductive Refused (cd : TxCall) (s : Own) (src dst id : Nat) : List Nat → Prop where
  | nobodys (h : ownerOf cd s id = 0) : Refused cd s src dst id TokenDoesNotExist
  | anothers (h : ownerOf cd s id ≠ src) : Refused cd s src dst id TransferFromIncorrectOwner
  | noLeave (h : ¬ May cd s cd.sender src id) : Refused cd s src dst id NotOwnerNorApproved
  | toNobody (h : dst = 0) : Refused cd s src dst id TransferToZeroAddress
  | full (h : count cd s dst = if src = dst then 0 else MOST) : Refused cd s src dst id AccountBalanceOverflow

set_option maxRecDepth 2000 in
/-- The runtime called with `transferFrom(address,address,uint256)`: it moves
    this token and nothing else, for one who may, or it reverts and says why. -/
theorem runtime_transferFrom (cd : TxCall) (s : Own) (selected : wshr 224 (cd.toCall 0) = 0x23b872dd)
    (size : 100 ≤ dataSize cd.toCall) (src : cd.toCall 4 < 2^160) (dst : cd.toCall 36 < 2^160)
    (apart : Clear cd (cd.toCall 68) (cd.toCall 4) (cd.toCall 36)) (allowed : Allowed) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp allowed fun
      | .returns out t => out = [] ∧ May cd s cd.sender (cd.toCall 4) (cd.toCall 68) ∧ cd.toCall 4 ≠ 0 ∧ cd.toCall 36 ≠ 0 ∧
          Passed cd s (cd.toCall 68) (cd.toCall 4) (cd.toCall 36) t
      | .reverts e => Refused cd s (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) e
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  refine ⟨_,Verified.bytecode cd s,?_⟩
  have a : (Address.ofWord (cd.toCall 4)).val = cd.toCall 4 := address_val src
  have b : (Address.ofWord (cd.toCall 36)).val = cd.toCall 36 := address_val dst
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[10]) dispatch.distinct
    (List.getElem_mem _) selected (.inl rfl) size
    (f := External.quiet (transferFrom (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36))
      (Word256.read cd.toCall 68))) (by
      change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
      rw [External.checked_address src]
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address dst]
      rfl)]
  change Run.wp _ ((move _ _ _ >>= fun _ => pure []) cd s) _
  refine move_wp (id := Word256.read cd.toCall 68) (by rw [a, b]; exact apart) ?_ id ?_
  · rw [a, b]
    rintro e (⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩)
    · exact .nobodys h
    · exact .anothers h
    · exact .noLeave h
    · exact .toNobody h
    · exact .full h
  · rw [a, b]
    exact fun _ t may x y p => ⟨rfl,may,x,y,p⟩

/-- No token stays with such an account by a safe transfer or a safe mint. All
    three methods revert, so the state is that before the call. -/
theorem runtime_unwilling (cd : TxCall) (s : Own) (to : Nat) (named : to = cd.toCall 36 % 2^160 ∧
      wshr 224 (cd.toCall 0) ∈ [0x42842e0e, 0xb88d4fde] ∨ to = cd.toCall 4 % 2^160 ∧ wshr 224 (cd.toCall 0) = 0x8832e6e3) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (Unwilling to) fun x => x.left = none :=
  ⟨_,Verified.bytecode cd s,unwilling cd s to named⟩

/-- info: 'NftSpec.runtime_every_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.runtime_every_call

/-- info: 'NftSpec.runtime_stranger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.runtime_stranger

/-- info: 'NftSpec.runtime_transferFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.runtime_transferFrom

/-- info: 'NftSpec.runtime_unwilling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NftSpec.runtime_unwilling

end NftSpec
