-- SPDX-License-Identifier: MIT
/- What Token.lean promises, method by method: what a call that returns has
   changed, how it reverts, and that the supply stays the sum of the balances.
   Spec.lean says what follows for the contract. weth has a copy of this file.

   As the original the source adds to a balance without a check. `no_overflow`
   says why that is no mistake: where the books balance no sum is over the
   supply. The sum is over any finite set of accounts with slots of their own
   that has everyone whom the calls name. It is not over all 2^160 addresses: of
   so many some two share a slot, if a hash of 256 bits behaves as a random one. -/
import Token
import Tarn.Tx.Spec.Auto
import Tarn.Tx.Spec.Backed

namespace TokenSpec
open Tarn hiding dispatch
open Tarn.Tx Token

/-! ### What the storage says -/

/-- The slot of a seed and an account. -/
def seeded (cd : TxCall) (seed who : Nat) : Nat := keccakOf cd.toCall [(who, 12, 20), (seed, 20, 12)]

def held (cd : TxCall) (who : Nat) : Nat := seeded cd 0x87a211a2 who
def counter (cd : TxCall) (who : Nat) : Nat := seeded cd 0x38377508 who
def limitKey (cd : TxCall) (owner spender : Nat) : Nat :=
  keccakOf cd.toCall [(owner, 12, 20), (0x7f5e9f20, 20, 12), (spender, 12, 20)]

def supply (s : Own) : Nat := s.slot SUPPLY % W
def balance (cd : TxCall) (s : Own) (who : Nat) : Nat := s.slot (held cd who) % W
def nonce (cd : TxCall) (s : Own) (who : Nat) : Nat := s.slot (counter cd who) % W
/-- What is stored. `allowance` answers with the largest word for Permit2. -/
def limit (cd : TxCall) (s : Own) (owner spender : Nat) : Nat := s.slot (limitKey cd owner spender) % W

/-! The slot helpers of the source answer with these and ask nothing. -/

theorem slot_wp {allowed : Allowed} {cd : TxCall} {s : Own} {seed : Nat} {who : Address} {k : Nat → Tx (List Nat)}
    {post : Resolved → Prop} : Run.wp allowed (((slotOf seed who).toTx >>= k) cd s) post ↔
      Run.wp allowed (k (seeded cd seed who.val) cd s) post := by
  rw [slotOf, Query.hash_eq]
  unfold Core.hashPacked
  exact Iff.rfl

theorem limit_wp {allowed : Allowed} {cd : TxCall} {s : Own} {owner spender : Address} {k : Nat → Tx (List Nat)}
    {post : Resolved → Prop} : Run.wp allowed (((allowanceSlot owner spender).toTx >>= k) cd s) post ↔
      Run.wp allowed (k (limitKey cd owner.val spender.val) cd s) post := by
  rw [allowanceSlot, Query.hash_eq]
  unfold Core.hashPacked
  exact Iff.rfl

/-! ### Transfers -/

/-- `amount` went from `src` to `dst`, which may be the same account. `slots`
    may differ too, and every balance in another slot is as it was. The balance
    of `dst` is as large as a word: `no_overflow` says when that is the sum. -/
structure Moved (cd : TxCall) (s : Own) (src dst amount : Nat) (slots : List Nat) (t : Own) : Prop where
  covered : amount ≤ balance cd s src
  debited : src ≠ dst → balance cd t src = balance cd s src - amount
  credited : src ≠ dst → balance cd t dst = (balance cd s dst + amount) % W
  itself : src = dst → balance cd t src = balance cd s src
  others : ∀ k, k ∉ held cd src :: held cd dst :: slots → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Transfer.topic, src, dst], bytesOf 32 amount⟩]
  ether : t.store.balance = s.store.balance

private theorem less {a b : Nat} (h : b ≤ a) (lt : a < W) : wsub a b = a - b := by
  unfold wsub W at *
  omega
private theorem slot_lt (s : Own) (q : Nat) : s.slot q % W < W := Nat.mod_lt _ (by decide)

/-- `move`, before any continuation: it reverts where `src` has too little, and
    else it moves. -/
theorem move_wp (allowed : Allowed) (cd : TxCall) (s : Own) (src dst : Address) (amount : U256)
    (apart : src.val ≠ dst.val → held cd src.val ≠ held cd dst.val) {k : Unit → Tx (List Nat)} {post : Resolved → Prop}
    (short : balance cd s src.val < amount.val → post (.reverts InsufficientBalance))
    (halts : cd.static = true → post .halts)
    (goes : cd.static = false → ∀ t, Moved cd s src.val dst.val amount.val [] t → Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((move src dst amount >>= k) cd s) post := by
  simp only [move, take, give, Transfer.emit, balanceSlot, Query.lift_eq, slot_wp, tx_wp, decide_eq_true_eq,
    decide_eq_false_iff_not]
  refine ⟨fun enough => ⟨halts,fun live => ⟨halts,fun _ => ⟨halts,fun _ => ?_⟩⟩⟩,fun no => short (Nat.not_le.mp no)⟩
  have enough : amount.val ≤ balance cd s src.val := enough
  have down : wsub (balance cd s src.val) amount.val = balance cd s src.val - amount.val :=
    less enough (slot_lt ..)
  have small : balance cd s src.val - amount.val < W := Nat.lt_of_le_of_lt (Nat.sub_le ..) (slot_lt ..)
  change Run.wp allowed (k () cd (((s.sstore (held cd src.val) (wsub (balance cd s src.val) amount.val)).sstore
    (held cd dst.val) (wadd ((s.sstore (held cd src.val) (wsub (balance cd s src.val) amount.val)).slot
      (held cd dst.val) % W) amount.val)).emit ⟨[Transfer.topic, src.val, dst.val],wordsBytes [amount.val]⟩)) post
  rw [down]
  refine goes live _ ⟨enough,fun ne => ?_,fun ne => ?_,fun e => ?_,fun q out => ?_,?_,rfl⟩
  · simp only [balance, apart ne, tx_frame]
  · simp only [balance, (apart ne).symm, wadd, tx_frame]
    exact Nat.mod_mod ..
  · rw [← e]
    simp only [balance, tx_frame]
    rw [show s.slot (held cd src.val) % W = balance cd s src.val from rfl]
    unfold wadd
    rw [Nat.sub_add_cancel enough]
    exact (Nat.mod_mod ..).trans (Nat.mod_eq_of_lt (slot_lt ..))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    simp only [out.1, out.2, tx_frame]
  · simp only [tx_frame]; rfl

/-- `transfer` ends in one of these ways and no other. -/
theorem transfer_result (allowed : Allowed) (cd : TxCall) (s : Own) (dst : Address) (amount : U256)
    (apart : cd.sender ≠ dst.val → held cd cd.sender ≠ held cd dst.val) :
    Run.wp allowed (transfer dst amount cd s) fun
      | .returns out t => out = [1] ∧ Moved cd s cd.sender dst.val amount.val [] t
      | .reverts e => balance cd s cd.sender < amount.val ∧ e = InsufficientBalance
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  have me := address_val (sender_lt cd)
  simp only [transfer, tx_wp]
  have := move_wp allowed cd s (Address.ofWord cd.sender) dst amount (by rwa [me])
    (k := fun _ => pure [1]) (post := fun
      | .returns out t => out = [1] ∧ Moved cd s cd.sender dst.val amount.val [] t
      | .reverts e => balance cd s cd.sender < amount.val ∧ e = InsufficientBalance
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False)
  rw [me] at this
  exact this (fun h => ⟨h,rfl⟩) id fun _ _ h => ⟨rfl,h⟩

/-- Whose allowance a transfer does not use up: that of Permit2 and any that
    is infinite. -/
def Unlimited (cd : TxCall) (s : Own) (src : Nat) : Prop := cd.sender = PERMIT2 ∨ limit cd s src cd.sender = W - 1

/-- `amount` went from `src` to `dst` and out of the caller's allowance. -/
structure Spent (cd : TxCall) (s : Own) (src dst amount : Nat) (t : Own) : Prop where
  allowed : Unlimited cd s src ∨ amount ≤ limit cd s src cd.sender
  stays : Unlimited cd s src → limit cd t src cd.sender = limit cd s src cd.sender
  used : ¬ Unlimited cd s src → limit cd t src cd.sender = limit cd s src cd.sender - amount
  moved : Moved cd s src dst amount [limitKey cd src cd.sender] t

/-- What moved after a write to `q`, a slot that has no balance of the two. -/
private theorem Moved.after {cd s m src dst amount t q} (h : Moved cd m src dst amount [] t)
    (same : ∀ k, k ≠ q → m.slot k = s.slot k) (logs : m.logs = s.logs) (ether : m.store.balance = s.store.balance)
    (a : q ≠ held cd src) (b : q ≠ held cd dst) :
    Moved cd s src dst amount [q] t := by
  have x : balance cd m src = balance cd s src := congrArg (· % W) (same _ a.symm)
  have y : balance cd m dst = balance cd s dst := congrArg (· % W) (same _ b.symm)
  refine ⟨x ▸ h.covered,fun n => x ▸ h.debited n,fun n => y ▸ h.credited n,fun e => x ▸ h.itself e,fun k out => ?_,
    logs ▸ h.event,h.ether.trans ether⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  refine (h.others k ?_).trans (same k out.2.2)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨out.1,out.2.1⟩

/-- `transferFrom` ends in one of these ways and no other. -/
theorem transferFrom_result (allowed : Allowed) (cd : TxCall) (s : Own) (src dst : Address) (amount : U256)
    (apart : src.val ≠ dst.val → held cd src.val ≠ held cd dst.val)
    (a : limitKey cd src.val cd.sender ≠ held cd src.val) (b : limitKey cd src.val cd.sender ≠ held cd dst.val) :
    Run.wp allowed (transferFrom src dst amount cd s) fun
      | .returns out t => out = [1] ∧ Spent cd s src.val dst.val amount.val t
      | .reverts e =>
          (¬ Unlimited cd s src.val ∧ limit cd s src.val cd.sender < amount.val ∧ e = InsufficientAllowance) ∨
          (balance cd s src.val < amount.val ∧ e = InsufficientBalance)
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  have me := address_val (sender_lt cd)
  have last (m : Own) (same : ∀ k, k ≠ limitKey cd src.val cd.sender → m.slot k = s.slot k) (logs : m.logs = s.logs)
      (ether : m.store.balance = s.store.balance)
      (fits : Unlimited cd s src.val ∨ amount.val ≤ limit cd s src.val cd.sender)
      (one : Unlimited cd s src.val → m.slot (limitKey cd src.val cd.sender) % W = limit cd s src.val cd.sender)
      (two : ¬ Unlimited cd s src.val →
        m.slot (limitKey cd src.val cd.sender) % W = limit cd s src.val cd.sender - amount.val) :
      Run.wp allowed ((move src dst amount >>= fun _ => pure [1]) cd m) fun
        | .returns out t => out = [1] ∧ Spent cd s src.val dst.val amount.val t
        | .reverts e =>
            (¬ Unlimited cd s src.val ∧ limit cd s src.val cd.sender < amount.val ∧ e = InsufficientAllowance) ∨
            (balance cd s src.val < amount.val ∧ e = InsufficientBalance)
        | .halts => cd.static = true
        | .raw .. | .destroys .. => False := by
    refine move_wp allowed cd m src dst amount apart (fun h => .inr ⟨?_,rfl⟩) id fun _ t h => ⟨rfl,fits,fun u => ?_,
      fun u => ?_,h.after same logs ether a b⟩
    · rwa [show balance cd m src.val = balance cd s src.val from congrArg (· % W) (same _ a.symm)] at h
    all_goals
      have : t.slot (limitKey cd src.val cd.sender) = m.slot (limitKey cd src.val cd.sender) := h.others _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a,b⟩)
      unfold limit
      rw [this]
      first | exact one u | exact two u
  have max (x : Nat) (h : x < 2^256) : (⟨x,h⟩ : U256) = INFINITE ↔ x = W - 1 :=
    ⟨fun e => congrArg Word256.val e,fun e => by subst e; rfl⟩
  simp only [transferFrom, Query.lift_eq, limit_wp, me, max, tx_wp, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨fun other => ⟨fun finite => ⟨fun enough => ⟨id,fun _ => ?_⟩,fun no => ?_⟩,fun inf => ?_⟩,fun p => ?_⟩
  · have finite : ¬ Unlimited cd s src.val := fun h => h.elim other finite
    have enough : amount.val ≤ limit cd s src.val cd.sender := enough
    refine last _ (fun k ne => by simp only [ne, tx_frame]) rfl rfl (.inr enough) (fun u => absurd u finite) fun _ => ?_
    have := less enough (slot_lt ..)
    have small : limit cd s src.val cd.sender - amount.val < W := Nat.lt_of_le_of_lt (Nat.sub_le ..) (slot_lt ..)
    change wsub (limit cd s src.val cd.sender) amount.val = _ at this
    change (if limitKey cd src.val cd.sender = limitKey cd src.val cd.sender then
      wsub (limit cd s src.val cd.sender) amount.val else _) % W = _
    rw [this, ite_eq_left rfl]
    exact Nat.mod_eq_of_lt small
  · exact .inl ⟨fun h => h.elim other finite,Nat.not_le.mp no⟩
  · have u : Unlimited cd s src.val := .inr (Decidable.not_not.mp inf)
    exact last s (fun _ _ => rfl) rfl rfl (.inl u) (fun _ => rfl) fun n => absurd u n
  · have u : Unlimited cd s src.val := .inl (Decidable.not_not.mp p)
    exact last s (fun _ _ => rfl) rfl rfl (.inl u) (fun _ => rfl) fun n => absurd u n

/-! ### Allowances -/

/-- `spender` may take `amount` of `owner`, and only `slots` changed besides. -/
structure Approved (cd : TxCall) (s : Own) (owner spender amount : Nat) (slots : List Nat) (t : Own) : Prop where
  limit : limit cd t owner spender = amount
  others : ∀ k, k ∉ limitKey cd owner spender :: slots → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Approval.topic, owner, spender], bytesOf 32 amount⟩]
  ether : t.store.balance = s.store.balance

/-- `approve` sets the allowance of the caller and of nobody else. Permit2 takes
    only the infinite one that it has anyway. -/
theorem approve_result (allowed : Allowed) (cd : TxCall) (s : Own) (spender : Address) (amount : U256) :
    Run.wp allowed (approve spender amount cd s) fun
      | .returns out t => out = [1] ∧ Approved cd s cd.sender spender.val amount.val [] t
      | .reverts e => spender.val = PERMIT2 ∧ amount ≠ INFINITE ∧ e = Permit2AllowanceIsFixedAtInfinity
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  have me := address_val (sender_lt cd)
  simp only [approve, checkPermit2, allow, Approval.emit, Query.lift_eq, limit_wp, me, tx_wp, decide_eq_true_eq,
    decide_eq_false_iff_not]
  refine ⟨fun _ => ⟨id,fun _ => ⟨id,fun _ => ⟨?_,fun k ne => ?_,?_,rfl⟩⟩⟩,fun no => ?_⟩
  · simp only [limit, tx_frame]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ne
    simp only [ne, tx_frame]
  · simp only [tx_frame]
  · exact ⟨Decidable.not_not.mp fun h => no (.inl h),fun h => no (.inr h)⟩

/-! ### Permits -/

/-! The constants of the source are the hashes of these texts. -/

def hashed (text : String) : Nat := ABI.keccak256 (text.toUTF8.data.toList.map UInt8.toNat)

#guard hashed "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)" = DOMAIN_TYPEHASH
#guard hashed "1" = VERSION_HASH
#guard hashed "Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)" = PERMIT_TYPEHASH

/-- The domain of EIP-712 for a name with this hash, version "1", this chain and
    this contract. -/
def separatorOf (cd : TxCall) (nameHash : Nat) : Nat :=
  keccakOf cd.toCall [(DOMAIN_TYPEHASH, 0, 32), (nameHash, 0, 32), (VERSION_HASH, 0, 32),
    (cd.blockCtx.chainid % W, 0, 32), (cd.self % 2^160, 0, 32)]

theorem domain_wp {allowed : Allowed} {cd : TxCall} {s : Own} {nameHash : Nat} {k : Nat → Tx (List Nat)}
    {post : Resolved → Prop} : Run.wp allowed (((domain nameHash).toTx >>= k) cd s) post ↔
      Run.wp allowed (k (separatorOf cd nameHash) cd s) post := by
  simp only [domain, Query.bind_eq, Query.view_eq, Query.hash_eq]
  unfold Core.hashPacked
  exact Iff.rfl

/-- What the owner signs, by EIP-2612. -/
def digestOf (cd : TxCall) (nameHash owner spender value nonce deadline : Nat) : Nat :=
  keccakOf cd.toCall [(0x1901, 30, 2), (separatorOf cd nameHash, 0, 32),
    (keccakOf cd.toCall [(PERMIT_TYPEHASH, 0, 32), (owner, 0, 32), (spender, 0, 32), (value, 0, 32), (nonce, 0, 32),
      (deadline, 0, 32)], 0, 32)]

/-- The answer of ecrecover for such a digest, `none` where the precompile
    fails, which only gas can bring about. That an account whose key made the
    signature is answered is not a statement of the model. -/
def signerOf (cd : TxCall) (s : Own) (nameHash owner spender value deadline v r z : Nat) : Option Nat :=
  precompileWord cd.toCall .ecRecover
    ([digestOf cd nameHash owner spender value (nonce cd s owner) deadline, v, r, z].flatMap wordBytes)

/-- `permit` ends in one of these ways and no other. So it needs a signature of
    the owner over these very values, this chain, this contract and the nonce
    at hand, and it uses that nonce up. Who sends it does not matter. -/
theorem permit_result (allowed : Allowed) (cd : TxCall) (s : Own) (nameHash : Nat) (owner spender : Address)
    (value deadline v : U256) (r z : Bytes32) (apart : counter cd owner.val ≠ limitKey cd owner.val spender.val) :
    let signer := signerOf cd s nameHash owner.val spender.val value.val deadline.val v.val r.val z.val
    (permitFor nameHash owner spender value deadline v r z cd s).ends allowed
      (fun _ t => cd.blockCtx.timestamp % W ≤ deadline.val ∧ signer = some owner.val ∧ owner ≠ 0 ∧
        (spender.val = PERMIT2 → value = INFINITE) ∧ nonce cd t owner.val = (nonce cd s owner.val + 1) % W ∧
        Approved cd s owner.val spender.val value.val [counter cd owner.val] t)
      fun
      | .reverts e =>
          (spender.val = PERMIT2 ∧ value ≠ INFINITE ∧ e = Permit2AllowanceIsFixedAtInfinity) ∨
          (deadline.val < cd.blockCtx.timestamp % W ∧ e = PermitExpired) ∨
          ((signer ≠ some owner.val ∨ owner = 0) ∧ e = InvalidPermit) ∨ (signer = none ∧ e = [])
      | .halts => cd.static = true
      | _ => False := by
  intro signer
  refine RunWith.ends_iff.mpr ?_
  simp only [permitFor, checkPermit2, allow, Approval.emit, nonceSlot, Query.lift_eq, domain_wp, limit_wp,
    slot_wp, tx_wp, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨fun two => ⟨fun now => ⟨fun w answer => ⟨fun some_ => ⟨fun same => ?_,fun other => ?_⟩,fun zero => ?_⟩,
    fun failed => ?_⟩,fun late => ?_⟩,fun no => ?_⟩
  · have answer : signer = some w := answer
    refine ⟨id,fun _ => ⟨id,fun _ => ⟨id,fun _ => ⟨now,same ▸ answer,fun e => some_ ?_,fun p => two.resolve_left (· p),
      ?_,?_,fun k ne => ?_,?_,rfl⟩⟩⟩⟩
    · rw [same, e]; rfl
    · change ((((s.sstore (counter cd owner.val) (wadd (nonce cd s owner.val) 1)).sstore
        (limitKey cd owner.val spender.val) value.val).emit _).slot (counter cd owner.val)) % W = _
      simp only [apart, tx_frame]
      exact Nat.mod_mod ..
    · simp only [limit, tx_frame]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
      have far : ¬ k = seeded cd 943158536 owner.val := ne.2
      simp only [ne.1, far, tx_frame]
    · simp only [tx_frame]
  · have answer : signer = some w := answer
    exact .inr (.inr (.inl (.inl fun h => other (Option.some.inj (answer.symm.trans h)))))
  · have answer : signer = some w := answer
    refine .inr (.inr (.inl (Decidable.or_iff_not_imp_right.mpr fun ne h => ne ?_)))
    have : owner.val = 0 := (Option.some.inj (answer.symm.trans h)).symm.trans (Decidable.not_not.mp zero)
    rw [← address_same owner, this]; rfl
  · exact .inr (.inr (.inr failed))
  · exact .inr (.inl late)
  · exact .inl ⟨Decidable.not_not.mp fun h => no (.inl h),fun h => no (.inr h)⟩

/-! ### New tokens and burned ones -/

/-- `amount` new tokens are with `dst`, who has as many as a word can say. -/
structure Minted (cd : TxCall) (s : Own) (dst amount : Nat) (t : Own) : Prop where
  supply : supply t = supply s + amount
  credited : balance cd t dst = (balance cd s dst + amount) % W
  others : ∀ k, k ∉ [SUPPLY, held cd dst] → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Transfer.topic, 0, dst], bytesOf 32 amount⟩]
  ether : t.store.balance = s.store.balance

theorem mint_wp (allowed : Allowed) (cd : TxCall) (s : Own) (dst : Address) (amount : U256)
    (low : held cd dst.val ≠ SUPPLY) {k : Unit → Tx (List Nat)} {post : Resolved → Prop}
    (over : W ≤ supply s + amount.val → post (.reverts TotalSupplyOverflow)) (halts : cd.static = true → post .halts)
    (goes : cd.static = false → ∀ t, Minted cd s dst.val amount.val t → Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((mintTo dst amount >>= k) cd s) post := by
  have small : supply s < W := slot_lt ..
  have fits : amount.val < W := amount.bound
  have wrap : supply s ≤ wadd (supply s) amount.val ↔ supply s + amount.val < W := by
    unfold wadd W at *; exact ⟨fun h => by omega,fun h => by omega⟩
  simp only [mintTo, give, Transfer.emit, balanceSlot, Query.lift_eq, slot_wp, tx_wp, decide_eq_true_eq,
    decide_eq_false_iff_not]
  refine ⟨fun h => ⟨halts,fun live => ⟨halts,fun _ => ⟨halts,fun _ => goes live _ ⟨?_,?_,fun q out => ?_,?_,rfl⟩⟩⟩⟩,
    fun h => over (Nat.not_lt.mp fun lt => absurd (wrap.mpr lt) (Nat.not_le.mpr h))⟩
  · have low : ¬ SUPPLY = seeded cd 0x87a211a2 dst.val := Ne.symm low
    have : supply s ≤ wadd (supply s) amount.val := h
    simp only [supply, low, tx_frame]
    exact (Nat.mod_mod ..).trans (Nat.mod_eq_of_lt (wrap.mp this))
  · have low : ¬ seeded cd 0x87a211a2 dst.val = SUPPLY := low
    simp only [balance, held, low, wadd, tx_frame]
    exact Nat.mod_mod ..
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    have far : ¬ q = seeded cd 0x87a211a2 dst.val := out.2
    simp only [out.1, far, tx_frame]
  · simp only [tx_frame]; rfl

/-- `amount` tokens of `src` are gone. The subtraction from the supply has no
    check: `burn_keeps` says why it needs none. -/
structure Burned (cd : TxCall) (s : Own) (src amount : Nat) (t : Own) : Prop where
  covered : amount ≤ balance cd s src
  supply : supply t = wsub (supply s) amount
  debited : balance cd t src = balance cd s src - amount
  others : ∀ k, k ∉ [SUPPLY, held cd src] → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Transfer.topic, src, 0], bytesOf 32 amount⟩]
  ether : t.store.balance = s.store.balance

theorem burn_wp (allowed : Allowed) (cd : TxCall) (s : Own) (src : Address) (amount : U256)
    (low : held cd src.val ≠ SUPPLY) {k : Unit → Tx (List Nat)} {post : Resolved → Prop}
    (short : balance cd s src.val < amount.val → post (.reverts InsufficientBalance))
    (halts : cd.static = true → post .halts)
    (goes : cd.static = false → ∀ t, Burned cd s src.val amount.val t →
      Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((burnFrom src amount >>= k) cd s) post := by
  have low' : ¬ SUPPLY = seeded cd 0x87a211a2 src.val := Ne.symm low
  have low : ¬ seeded cd 0x87a211a2 src.val = SUPPLY := low
  simp only [burnFrom, take, Transfer.emit, balanceSlot, Query.lift_eq, slot_wp, tx_wp, decide_eq_true_eq,
    decide_eq_false_iff_not]
  refine ⟨fun enough => ⟨halts,fun live => ⟨halts,fun _ => ⟨halts,fun _ => goes live _
    ⟨enough,?_,?_,fun q out => ?_,?_,rfl⟩⟩⟩⟩,fun no => short (Nat.not_le.mp no)⟩
  · simp only [supply, low', tx_frame]
    exact Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)
  · simp only [balance, held, low, tx_frame]
    exact (congrArg (· % W) (less enough (slot_lt ..))).trans
      (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (slot_lt ..)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    have far : ¬ q = seeded cd 0x87a211a2 src.val := out.2
    simp only [out.1, far, tx_frame]
  · simp only [tx_frame]; rfl

/-! ### The books -/

/-- `q` has neither the supply nor a balance of `hs`. -/
def Clear (cd : TxCall) (hs : List Nat) (q : Nat) : Prop := q ≠ SUPPLY ∧ ∀ a ∈ hs, q ≠ held cd a

/-- What a contract of Solady takes for granted of Keccak-256, for the accounts
    `hs` alone: that no two of the slots which it computes for them are the same
    where a balance or the supply is one of the two, nor those of a nonce and an
    allowance of one owner. No account is in `hs`
    twice. -/
structure Apart (cd : TxCall) (hs : List Nat) : Prop where
  accounts : hs.Pairwise fun a b => held cd a ≠ held cd b
  supply : ∀ a ∈ hs, held cd a ≠ SUPPLY
  limits : ∀ a ∈ hs, ∀ b ∈ hs, Clear cd hs (limitKey cd a b)
  counters : ∀ a ∈ hs, Clear cd hs (counter cd a)
  nonces : ∀ a ∈ hs, ∀ b ∈ hs, counter cd a ≠ limitKey cd a b

theorem Apart.ne {cd hs a b} (apart : Apart cd hs) (ha : a ∈ hs) (hb : b ∈ hs) (ne : a ≠ b) : held cd a ≠ held cd b := by
  have all := apart.accounts
  clear apart
  induction hs with
  | nil => cases ha
  | cons c l ih =>
    obtain ⟨here,rest⟩ := List.pairwise_cons.mp all
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact absurd (ea.trans eb.symm) ne
    · exact ea ▸ here _ hb
    · exact eb ▸ (here _ ha).symm
    · exact ih ha hb rest

theorem Apart.distinct {cd hs} (apart : Apart cd hs) : hs.Nodup := apart.accounts.imp fun h e => h (congrArg (held cd) e)

/-- The supply is the sum of what the accounts `hs` hold. -/
def Books (cd : TxCall) (hs : List Nat) (s : Own) : Prop := supply s = (hs.map (balance cd s)).sum

/-- The same as the library says it, whose lemmas are used below. -/
theorem Books.backed {cd hs s} (b : Books cd hs s) : BackedOn supply (balance cd) hs s := b

/-- What a call by `cd.sender` may do to the balance of another account: lower
    it by what that one allows the sender, or by any amount where the sender is
    Permit2. -/
def Safe (cd : TxCall) (hs : List Nat) (s t : Own) : Prop :=
  ∀ who ∈ hs, who ≠ cd.sender → cd.sender = PERMIT2 ∨ balance cd s who ≤ balance cd t who + limit cd s who cd.sender

section
variable {cd : TxCall} {hs : List Nat} {s t : Own}

/-- Writes to slots that have nothing of the books. -/
theorem keep_clear {slots : List Nat} (clear : ∀ q ∈ slots, Clear cd hs q) (others : ∀ k, k ∉ slots → t.slot k = s.slot k)
    (b : Books cd hs s) : Books cd hs t ∧ supply t = supply s ∧ Safe cd hs s t := by
  have parts : ∀ a ∈ hs, balance cd t a = balance cd s a := fun a mem =>
    congrArg (· % W) (others _ fun h => (clear _ h).2 a mem rfl)
  have total : supply t = supply s := congrArg (· % W) (others _ fun h => (clear _ h).1 rfl)
  exact ⟨b.backed.kept total parts,total,fun who mem _ => .inr (parts who mem ▸ Nat.le_add_right ..)⟩

theorem Approved.keeps {owner spender amount : Nat} {slots : List Nat} (h : Approved cd s owner spender amount slots t)
    (apart : Apart cd hs) (o : owner ∈ hs) (p : spender ∈ hs) (clear : ∀ q ∈ slots, Clear cd hs q) (b : Books cd hs s) :
    Books cd hs t ∧ supply t = supply s ∧ Safe cd hs s t :=
  keep_clear (fun q mem => (List.mem_cons.mp mem).elim (fun e => by rw [e]; exact apart.limits _ o _ p) (clear q)) h.others b

/-- Where the books balance, two accounts together have no more than there is.
    So the balance of a receiver never wraps. -/
theorem no_overflow {src dst amount : Nat} {slots : List Nat} (h : Moved cd s src dst amount slots t) (b : Books cd hs s)
    (apart : Apart cd hs) (from_ : src ∈ hs) (to : dst ∈ hs) (ne : src ≠ dst) :
    balance cd s dst + amount ≤ supply s ∧ balance cd t dst = balance cd s dst + amount := by
  let g a := if a = src then balance cd s src - amount else balance cd s a
  have one := sum_step (f := balance cd s) (g := g) apart.distinct from_ fun a _ n => ite_eq_right n
  have two : g dst ≤ (hs.map g).sum := part_le to
  have gs : g src = balance cd s src - amount := ite_eq_left rfl
  have gd : g dst = balance cd s dst := ite_eq_right ne.symm
  have low := h.covered
  have fits : balance cd s dst + amount ≤ supply s := by
    unfold Books at b
    omega
  exact ⟨fits,(h.credited ne).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits (slot_lt ..)))⟩

theorem Moved.keeps {src dst amount : Nat} {slots : List Nat} (h : Moved cd s src dst amount slots t)
    (apart : Apart cd hs) (from_ : src ∈ hs) (to : dst ∈ hs) (clear : ∀ q ∈ slots, Clear cd hs q) (b : Books cd hs s) :
    Books cd hs t ∧ supply t = supply s ∧ (∀ who ∈ hs, who ≠ src → balance cd s who ≤ balance cd t who) ∧
      balance cd s src ≤ balance cd t src + amount := by
  have total : supply t = supply s := congrArg (· % W) (h.others _ (by
    simp only [List.mem_cons, not_or]
    exact ⟨(apart.supply _ from_).symm,(apart.supply _ to).symm,fun h => (clear _ h).1 rfl⟩))
  have rest : ∀ a ∈ hs, a ≠ src → a ≠ dst → balance cd t a = balance cd s a := fun a mem n m =>
    congrArg (· % W) (h.others _ (by
      simp only [List.mem_cons, not_or]
      exact ⟨apart.ne mem from_ n,apart.ne mem to m,fun h => (clear _ h).2 a mem rfl⟩))
  by_cases e : src = dst
  · have all : ∀ a ∈ hs, balance cd t a = balance cd s a := fun a mem => by
      by_cases n : a = src
      · rw [n]; exact h.itself e
      · exact rest a mem n fun m => n (m.trans e.symm)
    exact ⟨b.backed.kept total all,total,fun a mem _ => Nat.le_of_eq (all a mem).symm,
      (all _ from_).symm ▸ Nat.le_add_right ..⟩
  · have credit := (no_overflow h b apart from_ to e).2
    have debit := h.debited e
    have low := h.covered
    refine ⟨?_,total,fun a mem n => ?_,by omega⟩
    · let g a := if a = src then balance cd s src - amount else balance cd s a
      have one := sum_step (f := balance cd s) (g := g) apart.distinct from_ fun a _ n => ite_eq_right n
      have two := sum_step (f := g) (g := balance cd t) apart.distinct to fun a mem n => by
        by_cases m : a = src
        · rw [m, debit]; exact (ite_eq_left rfl).symm
        · rw [rest a mem m n]; exact (ite_eq_right m).symm
      have gs : g src = balance cd s src - amount := ite_eq_left rfl
      have gd : g dst = balance cd s dst := ite_eq_right (Ne.symm e)
      unfold Books at *
      omega
    · by_cases m : a = dst
      · subst m; omega
      · exact Nat.le_of_eq (rest a mem n m).symm

theorem mint_keeps {dst amount : Nat} (h : Minted cd s dst amount t) (apart : Apart cd hs) (to : dst ∈ hs)
    (b : Books cd hs s) : Books cd hs t ∧ balance cd t dst = balance cd s dst + amount ∧ Safe cd hs s t := by
  have rest : ∀ a ∈ hs, a ≠ dst → balance cd t a = balance cd s a := fun a mem n =>
    congrArg (· % W) (h.others _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨apart.supply a mem,apart.ne mem to n⟩))
  have most := b.backed.le to
  have total := h.supply
  have top : supply t < W := slot_lt ..
  have credit : balance cd t dst = balance cd s dst + amount := h.credited.trans (Nat.mod_eq_of_lt (by omega))
  refine ⟨b.backed.step apart.distinct to rest (by omega),credit,fun who mem _ => .inr ?_⟩
  by_cases e : who = dst
  · subst e; omega
  · rw [rest who mem e]; exact Nat.le_add_right ..

theorem burn_keeps {src amount : Nat} (h : Burned cd s src amount t) (apart : Apart cd hs) (from_ : src ∈ hs)
    (b : Books cd hs s) : Books cd hs t ∧ supply t + amount = supply s ∧
      ∀ who ∈ hs, who ≠ src → balance cd t who = balance cd s who := by
  have rest : ∀ a ∈ hs, a ≠ src → balance cd t a = balance cd s a := fun a mem n =>
    congrArg (· % W) (h.others _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨apart.supply a mem,apart.ne mem from_ n⟩))
  have most := b.backed.le from_
  have low := h.covered
  have total : supply t = supply s - amount := h.supply.trans (less (Nat.le_trans low most) (slot_lt ..))
  have debit := h.debited
  exact ⟨b.backed.step apart.distinct from_ rest (by omega),by omega,rest⟩
end

/-! ### Every call of the methods that both tokens have

`Calm` is what a call leaves that makes no tokens and burns none. -/

/-- The books still balance, over the same supply. No ether moved, and nobody
    but the caller has lost more than they allowed. -/
structure Calm (cd : TxCall) (hs : List Nat) (s t : Own) : Prop where
  books : Books cd hs t
  supply : supply t = supply s
  safe : Safe cd hs s t
  ether : t.store.balance = s.store.balance

section
variable {allowed : Allowed} {cd : TxCall} {hs : List Nat} {s : Own}

theorem Calm.same (b : Books cd hs s) : Calm cd hs s s := ⟨b,rfl,fun _ _ _ => .inr (Nat.le_add_right ..),rfl⟩

theorem transfer_calm {dst : Address} {amount : U256} (apart : Apart cd hs) (me : cd.sender ∈ hs) (to : dst.val ∈ hs)
    (b : Books cd hs s) : Run.wp allowed (transfer dst amount cd s) (Leaves (Calm cd hs s)) :=
  (transfer_result allowed cd s dst amount (apart.ne me to)).imp fun r h => by
    cases r with
    | returns =>
      obtain ⟨x,y,z,_⟩ := h.2.keeps apart me to nofun b
      exact ⟨x,y,fun who mem ne => .inr (Nat.le_trans (z who mem ne) (Nat.le_add_right ..)),h.2.ether⟩
    | raw | destroys => exact h.elim
    | _ => trivial

theorem transferFrom_calm {src dst : Address} {amount : U256} (apart : Apart cd hs) (me : cd.sender ∈ hs)
    (from_ : src.val ∈ hs) (to : dst.val ∈ hs) (b : Books cd hs s) :
    Run.wp allowed (transferFrom src dst amount cd s) (Leaves (Calm cd hs s)) :=
  have clear := apart.limits _ from_ _ me
  (transferFrom_result allowed cd s src dst amount (apart.ne from_ to) (clear.2 _ from_) (clear.2 _ to)).imp fun r h => by
    cases r with
    | returns =>
      obtain ⟨_,h⟩ := h
      obtain ⟨x,y,z,w⟩ := h.moved.keeps apart from_ to (by simpa using clear) b
      refine ⟨x,y,fun who mem _ => ?_,h.moved.ether⟩
      by_cases e : who = src.val
      · subst e
        have small : balance cd s src.val < W := slot_lt ..
        rcases h.allowed with (p | inf) | le
        · exact .inl p
        · exact .inr (by omega)
        · exact .inr (by omega)
      · exact .inr (Nat.le_trans (z who mem e) (Nat.le_add_right ..))
    | raw | destroys => exact h.elim
    | _ => trivial

theorem approve_calm {spender : Address} {amount : U256} (apart : Apart cd hs) (me : cd.sender ∈ hs)
    (to : spender.val ∈ hs) (b : Books cd hs s) :
    Run.wp allowed (approve spender amount cd s) (Leaves (Calm cd hs s)) :=
  (approve_result allowed cd s spender amount).imp fun r h => by
    cases r with
    | returns =>
      obtain ⟨x,y,z⟩ := h.2.keeps apart me to nofun b
      exact ⟨x,y,z,h.2.ether⟩
    | raw | destroys => exact h.elim
    | _ => trivial

theorem permit_calm {nameHash : Nat} {owner spender : Address} {value deadline v : U256} {r z : Bytes32}
    (apart : Apart cd hs) (o : owner.val ∈ hs) (to : spender.val ∈ hs) (b : Books cd hs s) :
    Run.wp allowed (External.quiet (permitFor nameHash owner spender value deadline v r z) cd s)
      (Leaves (Calm cd hs s)) :=
  ((permit_result allowed cd s nameHash owner spender value deadline v r z (apart.nonces _ o _ to)).returns
    fun _ => []).imp fun r h => by
    cases r with
    | returns =>
      obtain ⟨_,_,_,_,_,_,_,h⟩ := h
      obtain ⟨x,y,w⟩ := h.keeps apart o to (by simpa using apart.counters _ o) b
      exact ⟨x,y,w,h.ether⟩
    | raw | destroys => exact h.elim
    | _ => trivial

/-- A view of the token leaves the state. -/
theorem view_calm {α : Type} {x : View α} {f : α → List Nat} (b : Books cd hs s) :
    Run.wp allowed ((x.toTx >>= fun a => pure (f a)) cd s) (Leaves (Calm cd hs s)) := by
  rw [Tx.bind_apply]
  unfold View.toTx
  split <;> first | exact Calm.same b | trivial


/-! What the read-only methods answer. They leave the state as it is. -/

theorem balanceOf_result {who : Address} : Run.wp allowed (((balanceOf who).toTx >>= fun a => pure [a.val]) cd s)
    fun | .returns out t => out = [balance cd s who.val] ∧ t = s | _ => False := by
  simp only [balanceOf, balanceSlot, Query.bind_eq, Query.view_eq, slot_wp, tx_wp]
  exact rfl

theorem nonces_result {who : Address} : Run.wp allowed (((nonces who).toTx >>= fun a => pure [a.val]) cd s)
    fun | .returns out t => out = [nonce cd s who.val] ∧ t = s | _ => False := by
  simp only [nonces, nonceSlot, Query.bind_eq, Query.view_eq, slot_wp, tx_wp]
  exact rfl

/-- Everybody allows Permit2 everything. -/
theorem allowance_result {owner spender : Address} :
    Run.wp allowed (((allowance owner spender).toTx >>= fun a => pure [a.val]) cd s)
    fun | .returns out t => out = [if spender.val = PERMIT2 then W - 1 else limit cd s owner.val spender.val] ∧ t = s
        | _ => False := by
  by_cases e : spender.val = PERMIT2
  · simp only [allowance, e, ite_true, Query.pure_eq, tx_wp]
    exact rfl
  · simp only [allowance, e, ite_false, Query.bind_eq, Query.view_eq, limit_wp, tx_wp]
    exact rfl

/-- So a method with such an answer is calm. -/
theorem read_calm {r : Run} {out : List Nat} (h : r.wp allowed fun | .returns o t => o = out ∧ t = s | _ => False)
    (b : Books cd hs s) : r.wp allowed (Leaves (Calm cd hs s)) :=
  h.imp fun r h => by
    cases r with
    | returns => obtain ⟨_,rfl⟩ := h; exact Calm.same b
    | _ => exact h.elim

end

/-! ### Whom a call names -/

/-- The sender and the accounts among the arguments. The selectors are of
    `transferFrom` and `permit`, which have two, and of `transfer`, `approve`
    and `mint`, which have one. -/
def names (cd : TxCall) : List Nat :=
  let sel := Prelude.selector cd.toCall
  let first := (Prelude.argWord cd.toCall 0) % 2^160
  if sel ∈ [0x23b872dd, 0xd505accf] then [cd.sender, first, (Prelude.argWord cd.toCall 1) % 2^160]
  else if sel ∈ [0xa9059cbb, 0x095ea7b3, 0x40c10f19] then [cd.sender, first]
  else [cd.sender]

section
variable {cd : TxCall} {hs : List Nat} (named : ∀ a ∈ names cd, a ∈ hs)
include named

theorem names_sender : cd.sender ∈ hs := named _ (by
  unfold names; dsimp only; repeat' split
  all_goals exact List.mem_cons_self)

theorem names_two (h : Prelude.selector cd.toCall ∈ [0x23b872dd, 0xd505accf]) :
    (Address.ofWord (Prelude.argWord cd.toCall 0)).val ∈ hs ∧
    (Address.ofWord (Prelude.argWord cd.toCall 1)).val ∈ hs := by
  unfold names at named
  simp only [h, ite_true, List.forall_mem_cons] at named
  rw [address_word, address_word]
  exact named.2.imp_right And.left

theorem names_one (h : Prelude.selector cd.toCall ∈ [0xa9059cbb, 0x095ea7b3, 0x40c10f19]) :
    (Address.ofWord (Prelude.argWord cd.toCall 0)).val ∈ hs := by
  have no : Prelude.selector cd.toCall ∉ [0x23b872dd, 0xd505accf] := fun g => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g h
    omega
  unfold names at named
  simp only [h, no, ite_true, ite_false, List.forall_mem_cons] at named
  rw [address_word]
  exact named.2.1
end

/-! No other axiom in any of it. -/

/-- info: 'TokenSpec.transfer_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenSpec.transfer_result

/-- info: 'TokenSpec.transferFrom_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenSpec.transferFrom_result

/-- info: 'TokenSpec.approve_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenSpec.approve_result

/-- info: 'TokenSpec.permit_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenSpec.permit_result

/-- info: 'TokenSpec.no_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenSpec.no_overflow

/-- info: 'TokenSpec.balanceOf_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenSpec.balanceOf_result

/-- info: 'TokenSpec.nonces_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenSpec.nonces_result

/-- info: 'TokenSpec.allowance_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenSpec.allowance_result

end TokenSpec
