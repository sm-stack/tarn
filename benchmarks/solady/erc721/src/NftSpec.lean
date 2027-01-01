-- SPDX-License-Identifier: MIT
/- What the methods of Main.lean promise: whose each token is before and after
   a call, who may bring that about, and that every balance is the number of the
   tokens that its account has. Spec.lean says what follows for the contract.

   The number is over any finite set of tokens and of accounts that has all whom
   the calls name. It is not over all 2^256 tokens: of so many some two share a
   slot, if a hash of 256 bits behaves as a random one. -/
import Tarn.Tx.Spec.Patterns
import Main
import Nested
import Tarn.Tx.Spec.Backed
import Tarn.Tx.Spec.Methods

namespace NftSpec
open Tarn hiding dispatch
open Tarn.Tx Nft

/-! ### What the storage says -/

/-- The word of a token: its owner, and 96 bits that no method here reads. -/
def key (cd : TxCall) (id : Nat) : Nat := wadd id (wadd id (keccakOf cd.toCall [(id, 0, 28), (SEED, 0, 4)]))
/-- The slot after it has who is approved for the token. -/
def besides (cd : TxCall) (id : Nat) : Nat := wadd 1 (key cd id)
/-- The word of an account: the number of its tokens, and 224 bits that no
    method here reads. -/
def countKey (cd : TxCall) (who : Nat) : Nat := keccakOf cd.toCall [(who, 12, 20), (SEED_MASKED, 24, 8)]
def everyKey (cd : TxCall) (owner operator : Nat) : Nat :=
  keccakOf cd.toCall [(owner, 12, 20), (SEED_MASKED, 24, 8), (operator, 12, 20)]

/-- Whose the token is, 0 for nobody's. So no token has two owners. -/
def ownerOf (cd : TxCall) (s : Own) (id : Nat) : Nat := s.slot (key cd id) % 2^160
def approvedFor (cd : TxCall) (s : Own) (id : Nat) : Nat := s.slot (besides cd id) % W
def count (cd : TxCall) (s : Own) (who : Nat) : Nat := s.slot (countKey cd who) % 2^32
/-- `operator` may do as `owner` with every token of that one. -/
def Every (cd : TxCall) (s : Own) (owner operator : Nat) : Prop := s.slot (everyKey cd owner operator) % W ≠ 0

/-- Who may move a token of `owner`. -/
def May (cd : TxCall) (s : Own) (who owner id : Nat) : Prop :=
  who = owner ∨ who = approvedFor cd s id ∨ Every cd s owner who

/-! The slot helpers of the source answer with these and ask nothing. -/

section
variable {allowed : Allowed} {cd : TxCall} {s : Own} {k : Nat → Tx (List Nat)} {post : Resolved → Prop}

theorem token_wp {id : U256} : Run.wp allowed (((tokenSlot id).toTx >>= k) cd s) post ↔
    Run.wp allowed (k (key cd id.val) cd s) post := by
  simp only [tokenSlot, Query.bind_eq, Query.hash_eq, Query.pure_eq]
  unfold Core.hashPacked
  exact Iff.rfl
theorem count_wp {who : Address} : Run.wp allowed (((balanceSlot who).toTx >>= k) cd s) post ↔
    Run.wp allowed (k (countKey cd who.val) cd s) post := by
  rw [balanceSlot, Query.hash_eq]
  unfold Core.hashPacked
  exact Iff.rfl
theorem every_wp {owner operator : Address} : Run.wp allowed (((operatorSlot owner operator).toTx >>= k) cd s) post ↔
    Run.wp allowed (k (everyKey cd owner.val operator.val) cd s) post := by
  rw [operatorSlot, Query.hash_eq]
  unfold Core.hashPacked
  exact Iff.rfl
end

/-! ### Words with an owner or a number in their low bits -/

theorem slot_lt (s : Own) (q : Nat) : s.slot q % W < W := Nat.mod_lt _ (by decide)
theorem low_owner (n : Nat) : n % W % 2^160 = n % 2^160 := Nat.mod_mod_of_dvd _ (by decide)
theorem low_count (n : Nat) : n % W % 2^32 = n % 2^32 := Nat.mod_mod_of_dvd _ (by decide)

/-- The word of a token whose owner `a` gives way to `b`. -/
theorem swap_owner {p a b : Nat} (hp : p < W) (ha : a < 2^160) (hb : b < 2^160) (own : p % 2^160 = a) :
    wxor p (wxor a b) < W ∧ wxor p (wxor a b) % 2^160 = b ∧ wxor p (wxor a b) / 2^160 = p / 2^160 := by
  have small : a ^^^ b < 2^160 := Nat.xor_lt_two_pow ha hb
  refine ⟨Nat.xor_lt_two_pow hp (Nat.lt_trans small (by decide)),?_,?_⟩
  · show (p ^^^ (a ^^^ b)) % 2^160 = b
    rw [Nat.xor_mod_two_pow, own, Nat.mod_eq_of_lt small, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · show (p ^^^ (a ^^^ b)) / 2^160 = p / 2^160
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt small, Nat.xor_zero]

/-- The word of a token that nobody has gets the owner `b`. -/
theorem set_owner {p b : Nat} (hp : p < W) (hb : b < 2^160) (own : p % 2^160 = 0) :
    wor p b < W ∧ wor p b % 2^160 = b ∧ wor p b / 2^160 = p / 2^160 := by
  refine ⟨Nat.or_lt_two_pow hp (Nat.lt_trans hb (by decide)),?_,?_⟩
  · show (p ||| b) % 2^160 = b
    rw [Nat.or_mod_two_pow, own, Nat.mod_eq_of_lt hb, Nat.zero_or]
  · show (p ||| b) / 2^160 = p / 2^160
    rw [Nat.or_div_two_pow, Nat.div_eq_of_lt hb, Nat.or_zero]

private theorem owner_val (n : Nat) (h : n < W) : (ownerIn ⟨n,h⟩).val = n % 2^160 := by
  show (Address.ofWord n).val = _
  simp only [tx_frame]
private theorem same_address {a b : Address} : a = b ↔ a.val = b.val :=
  ⟨congrArg _,fun h => by cases a; cases b; cases h; rfl⟩

/-! ### A token that changes hands -/

/-- Token `id` went from `src` to `dst`, where 0 is nobody, as in the event.
    Other slots have what they had, and so have the upper bits of the words that
    changed as long as no balance wraps, which `Passed.keeps` says. -/
structure Passed (cd : TxCall) (s : Own) (id src dst : Nat) (t : Own) : Prop where
  had : ownerOf cd s id = src
  has : ownerOf cd t id = dst
  cleared : src ≠ 0 → approvedFor cd t id = 0
  lost : src ≠ 0 → src ≠ dst → t.slot (countKey cd src) % W = wsub (s.slot (countKey cd src) % W) 1
  got : dst ≠ 0 → src ≠ dst → t.slot (countKey cd dst) % W = wadd (s.slot (countKey cd dst) % W) 1 ∧
    count cd s dst < MOST
  itself : src = dst → t.slot (countKey cd src) % W = s.slot (countKey cd src) % W
  upper : t.slot (key cd id) % W / 2^160 = s.slot (key cd id) % W / 2^160
  others : ∀ k, k ≠ key cd id → (src ≠ 0 → k ≠ besides cd id ∧ k ≠ countKey cd src) → (dst ≠ 0 → k ≠ countKey cd dst) →
    t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Transfer.topic, src, dst, id], []⟩]
  ether : t.store.balance = s.store.balance

/-- What of the slots of a call has to be apart: those of the token and those
    of the two accounts. -/
structure Clear (cd : TxCall) (id src dst : Nat) : Prop where
  left : countKey cd src ≠ key cd id ∧ countKey cd src ≠ besides cd id
  right : countKey cd dst ≠ key cd id ∧ countKey cd dst ≠ besides cd id
  two : src ≠ dst → countKey cd src ≠ countKey cd dst

theorem besides_ne (cd : TxCall) (id : Nat) : besides cd id ≠ key cd id := by
  have : key cd id < W := Nat.mod_lt _ (by decide)
  unfold besides wadd W at *
  omega

section
variable {allowed : Allowed} {cd : TxCall} {s : Own} {k : Unit → Tx (List Nat)} {post : Resolved → Prop}

theorem may_wp {who owner : Address} {id : Nat} {approved : U256} (h : approved.val = approvedFor cd s id) :
    Run.wp allowed ((checkMay who owner approved >>= k) cd s) post ↔
      (May cd s who.val owner.val id → Run.wp allowed (k () cd s) post) ∧
      (¬ May cd s who.val owner.val id → post (.reverts NotOwnerNorApproved)) := by
  have zero (x : Nat) (h : x < 2^256) : (⟨x,h⟩ : U256) = 0 ↔ x = 0 :=
    ⟨fun e => congrArg Word256.val e,fun e => by subst e; rfl⟩
  simp only [checkMay, Query.lift_eq, every_wp, tx_wp, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, zero, h,
    same_address]
  unfold May Every
  by_cases a : who.val = owner.val <;> by_cases b : who.val = approvedFor cd s id <;>
    by_cases c : s.slot (everyKey cd owner.val who.val) % W = 0 <;> simp [a, b, c]

/-- What `clear` leaves. -/
structure Cleared (s : Own) (q : Nat) (m : Own) : Prop where
  zero : m.slot q % W = 0
  others : ∀ k, k ≠ q → m.slot k = s.slot k
  logs : m.logs = s.logs
  ether : m.store.balance = s.store.balance

theorem clear_wp {q : Nat} {approved : U256} (h : approved.val = s.slot q % W) (halts : cd.static = true → post .halts)
    (goes : ∀ m, Cleared s q m → Run.wp allowed (k () cd m) post) :
    Run.wp allowed ((clear q approved >>= k) cd s) post := by
  simp only [clear, tx_wp]
  refine ⟨fun _ => ⟨halts,fun _ => goes _ ⟨?_,fun k ne => ?_,rfl,rfl⟩⟩,fun e => goes _ ⟨?_,fun _ _ => rfl,rfl,rfl⟩⟩
  · simp only [tx_frame]
  · simp only [ne, tx_frame]
  · rw [← h, Decidable.not_not.mp e]; rfl

theorem lose_wp {who : Address} : Run.wp allowed ((lose who >>= k) cd s) post ↔ (cd.static = true → post .halts) ∧
    (cd.static = false → Run.wp allowed (k () cd (s.sstore (countKey cd who.val)
      (wsub (s.slot (countKey cd who.val) % W) 1))) post) := by
  simp only [lose, Query.lift_eq, count_wp, tx_wp]

theorem gain_wp {who : Address} : Run.wp allowed ((gain who >>= k) cd s) post ↔
    (who.val ≠ 0 → (wadd (s.slot (countKey cd who.val) % W) 1 % 2^32 ≠ 0 → (cd.static = true → post .halts) ∧
      (cd.static = false → Run.wp allowed (k () cd (s.sstore (countKey cd who.val)
        (wadd (s.slot (countKey cd who.val) % W) 1))) post)) ∧
      (wadd (s.slot (countKey cd who.val) % W) 1 % 2^32 = 0 → post (.reverts AccountBalanceOverflow))) ∧
    (who.val = 0 → post (.reverts TransferToZeroAddress)) := by
  have mask (n : Nat) : wand n MOST = n % 2^32 := and_low 32 n
  have zero : who = 0 ↔ who.val = 0 := same_address
  simp only [gain, Query.lift_eq, count_wp, tx_wp, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, mask, zero,
    Decidable.not_not]

/-- `move` reverts for one of these reasons or moves the token. -/
theorem move_wp {src dst : Address} {id : U256} (apart : Clear cd id.val src.val dst.val)
    (no : ∀ e, (ownerOf cd s id.val = 0 ∧ e = TokenDoesNotExist) ∨
      (ownerOf cd s id.val ≠ src.val ∧ e = TransferFromIncorrectOwner) ∨
      (¬ May cd s cd.sender src.val id.val ∧ e = NotOwnerNorApproved) ∨
      (dst.val = 0 ∧ e = TransferToZeroAddress) ∨
      (count cd s dst.val = (if src.val = dst.val then 0 else MOST) ∧ e = AccountBalanceOverflow) → post (.reverts e))
    (halts : cd.static = true → post .halts)
    (goes : cd.static = false → ∀ t, May cd s cd.sender src.val id.val → src.val ≠ 0 → dst.val ≠ 0 →
      Passed cd s id.val src.val dst.val t → Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((move src dst id >>= k) cd s) post := by
  have me : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  have ne := besides_ne cd id.val
  obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩,two⟩ := apart
  simp only [move, Query.lift_eq, token_wp, Transfer.emit, tx_wp, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq,
    same_address, owner_val, low_owner]
  refine ⟨fun some_ => ⟨fun own => ?_,fun o => no _ (.inr (.inl ⟨o,rfl⟩))⟩,
    fun none_ => no _ (.inl ⟨Decidable.not_not.mp none_,rfl⟩)⟩
  have own : ownerOf cd s id.val = src.val := own
  have some_ : src.val ≠ 0 := own ▸ some_
  refine (may_wp (id := id.val) rfl).mpr ⟨fun may => ?_,fun o => no _ (.inr (.inr (.inl ⟨me ▸ o,rfl⟩)))⟩
  rw [me] at may
  rw [Tx.bind_assoc]
  refine clear_wp (q := besides cd id.val) (approved := ⟨s.slot (besides cd id.val) % W,slot_lt ..⟩) rfl halts fun m clear => ?_
  obtain ⟨w1,w2,w3⟩ := swap_owner (slot_lt s (key cd id.val)) src.bound dst.bound ((low_owner _).trans own)
  have there (h : src.val ≠ dst.val) : ((m.sstore (key cd id.val) (wxor (s.slot (key cd id.val) % W) (wxor src.val dst.val))).sstore
      (countKey cd src.val) (wsub ((m.sstore (key cd id.val) (wxor (s.slot (key cd id.val) % W)
        (wxor src.val dst.val))).slot (countKey cd src.val) % W) 1)).slot (countKey cd dst.val) = s.slot (countKey cd dst.val) := by
    simp only [(two h).symm, b1, tx_frame]
    exact clear.others _ b2
  have from_ : (m.sstore (key cd id.val) (wxor (s.slot (key cd id.val) % W) (wxor src.val dst.val))).slot
      (countKey cd src.val) = s.slot (countKey cd src.val) := by
    simp only [a1, tx_frame]
    exact clear.others _ a2
  have full (z : wadd (((m.sstore (key cd id.val) (wxor (s.slot (key cd id.val) % W) (wxor src.val dst.val))).sstore
      (countKey cd src.val) (wsub ((m.sstore (key cd id.val) (wxor (s.slot (key cd id.val) % W)
        (wxor src.val dst.val))).slot (countKey cd src.val) % W) 1)).slot (countKey cd dst.val) % W) 1 % 2^32 = 0) :
      count cd s dst.val = if src.val = dst.val then 0 else MOST := by
    by_cases e : src.val = dst.val
    · rw [ite_eq_left e, ← e]
      rw [from_, ← e] at z
      simp only [tx_frame] at z
      have := slot_lt s (countKey cd src.val)
      unfold count
      unfold wadd wsub W at *
      omega
    · rw [ite_eq_right e]
      rw [there e] at z
      unfold count MOST
      unfold wadd W at z
      omega
  simp only [tx_wp, lose_wp, gain_wp]
  refine ⟨halts,fun _ => ⟨halts,fun _ => ⟨fun to => ⟨fun fits => ⟨halts,fun live => ⟨halts,fun _ =>
    goes live _ may some_ to ?_⟩⟩,fun z => no _ (.inr (.inr (.inr (.inr ⟨full z,rfl⟩))))⟩,
    fun z => no _ (.inr (.inr (.inr (.inl ⟨z,rfl⟩))))⟩⟩⟩
  refine ⟨own,?_,fun _ => ?_,fun _ n => ?_,fun _ n => ⟨?_,?_⟩,fun e => ?_,?_,fun q n1 n2 n3 => ?_,?_,clear.ether⟩
  · simp only [ownerOf, a1.symm, b1.symm, tx_frame]
    exact w2
  · simp only [approvedFor, a2.symm, b2.symm, ne, tx_frame]
    exact clear.zero
  · simp only [two n, a1, tx_frame]
    rw [clear.others _ a2]; exact Nat.mod_mod ..
  · rw [there n]
    simp only [tx_frame]
    exact Nat.mod_mod ..
  · rw [there n] at fits
    unfold count MOST
    unfold wadd W at fits
    omega
  · rw [← e]
    simp only [a1, tx_frame]
    rw [clear.others _ a2]
    clear w1 w2 w3 full there from_ fits
    have small : s.slot (countKey cd src.val) % W < W := slot_lt ..
    unfold wadd wsub W at *
    omega
  · simp only [a1.symm, b1.symm, tx_frame]
    rw [Nat.mod_eq_of_lt w1]; exact w3
  · obtain ⟨n4,n5⟩ := n2 some_
    simp only [n1, n5, n3 to, tx_frame]
    exact clear.others _ n4
  · simp only [clear.logs, tx_frame]

/-- `mintTo` reverts for one of these reasons or gives a token that nobody had. -/
theorem mint_wp {dst : Address} {id : U256} (apart : countKey cd dst.val ≠ key cd id.val)
    (no : ∀ e, (ownerOf cd s id.val ≠ 0 ∧ e = TokenAlreadyExists) ∨ (dst.val = 0 ∧ e = TransferToZeroAddress) ∨
      (count cd s dst.val = MOST ∧ e = AccountBalanceOverflow) → post (.reverts e))
    (halts : cd.static = true → post .halts)
    (goes : cd.static = false → ∀ t, dst.val ≠ 0 → Passed cd s id.val 0 dst.val t → Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((mintTo dst id >>= k) cd s) post := by
  have full (z : wadd ((s.sstore (key cd id.val) (wor (s.slot (key cd id.val) % W) dst.val)).slot (countKey cd dst.val) % W) 1 %
      2^32 = 0) : count cd s dst.val = MOST := by
    simp only [apart, tx_frame] at z
    unfold count MOST
    unfold wadd W at z
    omega
  simp only [mintTo, Query.lift_eq, token_wp, Transfer.emit, tx_wp, gain_wp, decide_eq_true_eq, decide_eq_false_iff_not,
    same_address, owner_val, low_owner]
  refine ⟨fun none_ => ⟨halts,fun live => ⟨fun to => ⟨fun fits => ⟨halts,fun _ => ⟨halts,fun _ => goes live _ to ?_⟩⟩,
    fun z => no _ (.inr (.inr ⟨full z,rfl⟩))⟩,fun z => no _ (.inr (.inl ⟨z,rfl⟩))⟩⟩,fun o => no _ (.inl ⟨o,rfl⟩)⟩
  have none_ : ownerOf cd s id.val = 0 := none_
  obtain ⟨w1,w2,w3⟩ := set_owner (slot_lt s (key cd id.val)) dst.bound ((low_owner _).trans none_)
  simp only [apart, tx_frame] at fits
  refine ⟨none_,?_,fun h => absurd rfl h,fun h => absurd rfl h,fun _ _ => ⟨?_,?_⟩,fun e => absurd e.symm to,?_,
    fun q n1 _ n3 => ?_,?_,rfl⟩
  · simp only [ownerOf, apart.symm, tx_frame]
    exact w2
  · simp only [apart, tx_frame]
    exact Nat.mod_mod ..
  · unfold count MOST
    unfold wadd W at fits
    omega
  · simp only [apart.symm, tx_frame]
    rw [Nat.mod_eq_of_lt w1]; exact w3
  · simp only [n1, n3 to, tx_frame]
  · simp only [tx_frame]; rfl

/-- `burnBy` reverts for one of these reasons, or nobody has the token then. -/
theorem burn_wp {who : Address} {id : U256}
    (apart : ownerOf cd s id.val ≠ 0 → countKey cd (ownerOf cd s id.val) ≠ key cd id.val ∧
      countKey cd (ownerOf cd s id.val) ≠ besides cd id.val)
    (no : ∀ e, (ownerOf cd s id.val = 0 ∧ e = TokenDoesNotExist) ∨
      (¬ May cd s who.val (ownerOf cd s id.val) id.val ∧ e = NotOwnerNorApproved) → post (.reverts e))
    (halts : cd.static = true → post .halts)
    (goes : cd.static = false → ∀ t, May cd s who.val (ownerOf cd s id.val) id.val → ownerOf cd s id.val ≠ 0 →
      Passed cd s id.val (ownerOf cd s id.val) 0 t → Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((burnBy who id >>= k) cd s) post := by
  have ne := besides_ne cd id.val
  have own : (ownerIn ⟨s.slot (key cd id.val) % W,slot_lt ..⟩).val = ownerOf cd s id.val :=
    (owner_val _ _).trans (low_owner _)
  simp only [burnBy, Query.lift_eq, token_wp, Transfer.emit, tx_wp, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq,
    same_address, own]
  refine ⟨fun some_ => ?_,fun z => no _ (.inl ⟨Decidable.not_not.mp z,rfl⟩)⟩
  refine (may_wp (id := id.val) rfl).mpr ⟨fun may => ?_,fun o => no _ (.inr ⟨own ▸ o,rfl⟩)⟩
  rw [own] at may
  rw [Tx.bind_assoc]
  refine clear_wp (q := besides cd id.val) (approved := ⟨s.slot (besides cd id.val) % W,slot_lt ..⟩) rfl halts fun m clear => ?_
  have some_ : ownerOf cd s id.val ≠ 0 := some_
  obtain ⟨a1,a2⟩ := apart some_
  obtain ⟨w1,w2,w3⟩ := swap_owner (slot_lt s (key cd id.val)) (Nat.mod_lt _ (by decide)) (by decide : 0 < 2^160) (low_owner _)
  simp only [tx_wp, lose_wp, own]
  refine ⟨halts,fun live => ⟨halts,fun _ => ⟨halts,fun _ => goes live _ may some_ ?_⟩⟩⟩
  have same : wxor (ownerOf cd s id.val) 0 = ownerOf cd s id.val := Nat.xor_zero _
  change wxor _ (wxor (ownerOf cd s id.val) 0) < W at w1
  change wxor _ (wxor (ownerOf cd s id.val) 0) % 2^160 = 0 at w2
  change wxor _ (wxor (ownerOf cd s id.val) 0) / 2^160 = _ at w3
  rw [same] at w1 w2 w3
  refine ⟨rfl,?_,fun _ => ?_,fun _ _ => ?_,fun h => absurd rfl h,fun e => absurd e some_,?_,fun q n1 n2 _ => ?_,?_,
    clear.ether⟩
  · simp only [ownerOf, tx_frame] at a1 w2 ⊢
    simp only [Ne.symm a1, tx_frame]
    exact w2
  · simp only [approvedFor, a2.symm, ne, tx_frame]
    exact clear.zero
  · simp only [a1, tx_frame]
    rw [clear.others _ a2]; exact Nat.mod_mod ..
  · simp only [a1.symm, tx_frame]
    rw [Nat.mod_eq_of_lt w1]; exact w3
  · obtain ⟨n4,n5⟩ := n2 some_
    simp only [n1, n5, tx_frame]
    exact clear.others _ n4
  · simp only [clear.logs, tx_frame]; rfl

/-- `approve` reverts, or it changes the slot of the one approved alone. -/
theorem approve_wp {account : Address} {id : U256} {post : Resolved → Prop}
    (no : ∀ e, (ownerOf cd s id.val = 0 ∧ e = TokenDoesNotExist) ∨
      (¬ (cd.sender = ownerOf cd s id.val ∨ Every cd s (ownerOf cd s id.val) cd.sender) ∧ e = NotOwnerNorApproved) →
      post (.reverts e))
    (halts : cd.static = true → post .halts)
    (goes : ∀ t, (cd.sender = ownerOf cd s id.val ∨ Every cd s (ownerOf cd s id.val) cd.sender) →
      (∀ k, k ≠ besides cd id.val → t.slot k = s.slot k) → approvedFor cd t id.val = account.val → post (.returns [] t)) :
    Run.wp allowed ((approve account id >>= fun _ => pure []) cd s) post := by
  have me : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  have own : (ownerIn ⟨s.slot (key cd id.val) % W,slot_lt ..⟩).val = ownerOf cd s id.val :=
    (owner_val _ _).trans (low_owner _)
  have put : ∀ k, k ≠ besides cd id.val → (s.sstore (besides cd id.val) account.val).slot k = s.slot k :=
    fun k ne => by simp only [ne, tx_frame]
  have got : approvedFor cd (s.sstore (besides cd id.val) account.val) id.val = account.val := by
    simp only [approvedFor, tx_frame]
  have zero (x : Nat) (h : x < 2^256) : (⟨x,h⟩ : U256) = 0 ↔ x = 0 :=
    ⟨fun e => congrArg Word256.val e,fun e => by subst e; rfl⟩
  simp only [approve, Query.lift_eq, token_wp, every_wp, Approval.emit, tx_wp, decide_eq_true_eq, decide_eq_false_iff_not,
    ne_eq, zero, same_address, own, me]
  have done (may : cd.sender = ownerOf cd s id.val ∨ Every cd s (ownerOf cd s id.val) cd.sender) :
      (cd.static = true → post .halts) ∧ (cd.static = false → (cd.static = true → post .halts) ∧ (cd.static = false →
        post (.returns [] ((s.sstore (wadd 1 (key cd id.val)) account.val).emit
          ⟨[Approval.topic, ownerOf cd s id.val, account.val, id.val],[]⟩)))) :=
    ⟨halts,fun _ => ⟨halts,fun _ => goes _ may put got⟩⟩
  refine ⟨fun _ => ⟨fun other => ⟨fun yes => done (.inr yes),fun none_ => no _ (.inr ⟨?_,rfl⟩)⟩,
    fun me => done (.inl (Decidable.not_not.mp me))⟩,fun z => no _ (.inl ⟨Decidable.not_not.mp z,rfl⟩)⟩
  exact fun h => h.elim other fun e => none_ e

/-- `setApprovalForAll` changes one slot, for its sender. -/
theorem every_set_wp {operator : Address} {yes : Bool} {post : Resolved → Prop} (halts : cd.static = true → post .halts)
    (goes : ∀ t, (∀ k, k ≠ everyKey cd cd.sender operator.val → t.slot k = s.slot k) → post (.returns [] t)) :
    Run.wp allowed ((setApprovalForAll operator yes >>= fun _ => pure []) cd s) post := by
  have me : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  simp only [setApprovalForAll, Query.lift_eq, every_wp, ApprovalForAll.emit, tx_wp, me]
  refine ⟨halts,fun _ => ⟨halts,fun _ => goes _ fun k ne => ?_⟩⟩
  simp only [ne, tx_frame]
end

/-! ### Two invariants -/

/-- What a contract of Solady takes for granted of Keccak-256, for the accounts
    `hs` and the tokens `ids` alone: that no two of the slots which it computes
    for them are the same. No token is in `ids` twice. -/
structure Apart (cd : TxCall) (hs ids : List Nat) : Prop where
  distinct : ids.Nodup
  tokens : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j →
    key cd i ≠ key cd j ∧ key cd i ≠ besides cd j ∧ besides cd i ≠ besides cd j
  counts : ∀ a ∈ hs, ∀ b ∈ hs, a ≠ b → countKey cd a ≠ countKey cd b
  both : ∀ a ∈ hs, ∀ i ∈ ids, countKey cd a ≠ key cd i ∧ countKey cd a ≠ besides cd i
  every : ∀ a ∈ hs, ∀ b ∈ hs, (∀ i ∈ ids, everyKey cd a b ≠ key cd i ∧ everyKey cd a b ≠ besides cd i) ∧
    (∀ c ∈ hs, everyKey cd a b ≠ countKey cd c) ∧
    ∀ c ∈ hs, ∀ d ∈ hs, a ≠ c → everyKey cd a b ≠ everyKey cd c d

/-- How many of the tokens `ids` an account has. -/
def tokensOf (cd : TxCall) (s : Own) (ids : List Nat) (who : Nat) : Nat :=
  (ids.map fun i => if ownerOf cd s i = who then 1 else 0).sum

/-- The books of the contract: each balance is the number of the tokens that the
    account has, and every token with an owner is with one of `hs`. -/
structure Books (cd : TxCall) (hs ids : List Nat) (s : Own) : Prop where
  known : ∀ i ∈ ids, ownerOf cd s i = 0 ∨ ownerOf cd s i ∈ hs
  counted : ∀ a ∈ hs, a ≠ 0 → count cd s a = tokensOf cd s ids a

/-- Token `id` is with `owner`, and whoever may move it is among `trusted`: the
    one approved for it, 0 for nobody, and those of `hs` who may do all. -/
structure Guarded (cd : TxCall) (hs trusted : List Nat) (owner id : Nat) (s : Own) : Prop where
  owned : ownerOf cd s id = owner
  approved : approvedFor cd s id ∈ trusted
  every : ∀ a ∈ hs, a ∉ trusted → ¬ Every cd s owner a

section
variable {cd : TxCall} {hs ids : List Nat} {s t : Own}

theorem Apart.clear {id src dst : Nat} (apart : Apart cd hs ids) (i : id ∈ ids) (a : src ∈ hs) (b : dst ∈ hs) :
    Clear cd id src dst := ⟨apart.both _ a _ i,apart.both _ b _ i,apart.counts _ a _ b⟩

/-- Two owners cannot be found for one token, so no token is counted twice. -/
theorem Books.no_more (h : Books cd hs ids s) (distinct : hs.Nodup) (some_ : 0 ∉ hs) :
    (hs.map (count cd s)).sum ≤ ids.length := by
  have e : (hs.map (count cd s)).sum = (hs.map (tokensOf cd s ids)).sum :=
    congrArg List.sum (List.map_congr_left fun a mem => h.counted a mem fun z => some_ (z ▸ mem))
  rw [e]
  clear h e
  induction ids with
  | nil =>
    show (hs.map fun _ => 0).sum ≤ 0
    clear distinct some_
    induction hs with
    | nil => exact Nat.le_refl _
    | cons a l ih => simpa using ih
  | cons i l ih =>
    have split : (hs.map (tokensOf cd s (i :: l))).sum =
        (hs.map fun a => if ownerOf cd s i = a then 1 else 0).sum + (hs.map (tokensOf cd s l)).sum := by
      clear ih distinct some_
      induction hs with
      | nil => rfl
      | cons a hs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        simp only [tokensOf, List.map_cons, List.sum_cons]
        omega
    have one : (hs.map fun a => if ownerOf cd s i = a then 1 else 0).sum ≤ 1 := by
      clear ih split some_
      induction hs with
      | nil => exact Nat.zero_le _
      | cons a hs ih =>
        obtain ⟨out,rest⟩ := List.nodup_cons.mp distinct
        simp only [List.map_cons, List.sum_cons]
        by_cases e : ownerOf cd s i = a
        · have : (hs.map fun b => if ownerOf cd s i = b then 1 else 0).sum = (hs.map fun _ => 0).sum :=
            sum_same fun b mem => ite_eq_right fun e' => out (e.symm.trans e' ▸ mem)
          have none_ : (hs.map fun _ => 0).sum = 0 := by
            clear this ih out rest distinct
            induction hs with
            | nil => rfl
            | cons b hs ih => simpa using ih
          rw [ite_eq_left e, this, none_]
          exact Nat.le_refl _
        · rw [ite_eq_right e, Nat.zero_add]
          exact ih rest
    rw [split, List.length_cons]
    omega

/-- The storage says the same of accounts and tokens. -/
private theorem Books.same (h : Books cd hs ids s) (owners : ∀ i ∈ ids, ownerOf cd t i = ownerOf cd s i)
    (counts : ∀ a ∈ hs, count cd t a = count cd s a) : Books cd hs ids t :=
  ⟨fun i mem => owners i mem ▸ h.known i mem,fun a mem some_ => by
    rw [counts a mem, h.counted a mem some_]
    exact (sum_same fun i m => by rw [owners i m]).symm⟩

/-- Writes to slots that have no owner and no balance. -/
theorem Books.elsewhere (h : Books cd hs ids s) {q : Nat} (others : ∀ k, k ≠ q → t.slot k = s.slot k)
    (tokens : ∀ i ∈ ids, q ≠ key cd i) (accounts : ∀ a ∈ hs, q ≠ countKey cd a) : Books cd hs ids t :=
  h.same (fun i mem => congrArg (· % 2^160) (others _ (tokens i mem).symm))
    fun a mem => congrArg (· % 2^32) (others _ (accounts a mem).symm)

section
variable {id src dst : Nat}

theorem Passed.elsewhere (h : Passed cd s id src dst t) (apart : Apart cd hs ids) (i : id ∈ ids)
    (from_ : src ≠ 0 → src ∈ hs) (to : dst ≠ 0 → dst ∈ hs) {j : Nat} (mem : j ∈ ids) (ne : j ≠ id) :
    t.slot (key cd j) = s.slot (key cd j) ∧ t.slot (besides cd j) = s.slot (besides cd j) := by
  have two := apart.tokens j mem id i ne
  have back := apart.tokens id i j mem ne.symm
  exact ⟨h.others _ two.1 (fun n => ⟨two.2.1,(apart.both _ (from_ n) _ mem).1.symm⟩)
      fun n => (apart.both _ (to n) _ mem).1.symm,
    h.others _ back.2.1.symm (fun n => ⟨two.2.2,(apart.both _ (from_ n) _ mem).2.symm⟩)
      fun n => (apart.both _ (to n) _ mem).2.symm⟩

theorem Passed.keeps (h : Passed cd s id src dst t) (apart : Apart cd hs ids) (i : id ∈ ids)
    (to : dst ≠ 0 → dst ∈ hs) (b : Books cd hs ids s) : Books cd hs ids t := by
  have from_ : src ≠ 0 → src ∈ hs := fun n => h.had ▸ (b.known id i).resolve_left (h.had ▸ n)
  have rest : ∀ j ∈ ids, j ≠ id → ownerOf cd t j = ownerOf cd s j := fun j mem ne =>
    congrArg (· % 2^160) (h.elsewhere apart i from_ to mem ne).1
  refine ⟨fun j mem => ?_,fun a mem some_ => ?_⟩
  · by_cases e : j = id
    · subst e
      rw [h.has]
      by_cases z : dst = 0
      · exact .inl z
      · exact .inr (to z)
    · rw [rest j mem e]; exact b.known j mem
  have now := b.counted a mem some_
  have step : tokensOf cd t ids a + (if ownerOf cd s id = a then 1 else 0) =
      tokensOf cd s ids a + if ownerOf cd t id = a then 1 else 0 :=
    sum_step (f := fun i => if ownerOf cd s i = a then 1 else 0) (g := fun i => if ownerOf cd t i = a then 1 else 0)
      apart.distinct i fun j m n => by rw [rest j m n]
  have part : (if ownerOf cd s id = a then 1 else 0) ≤ tokensOf cd s ids a :=
    part_le (f := fun i => if ownerOf cd s i = a then 1 else 0) i
  rw [h.had, h.has] at step
  rw [h.had] at part
  have old : count cd s a = s.slot (countKey cd a) % W % 2^32 := (low_count _).symm
  have new : count cd t a = t.slot (countKey cd a) % W % 2^32 := (low_count _).symm
  by_cases e : src = a
  · subst e
    by_cases f : src = dst
    · rw [ite_eq_left rfl, ite_eq_left f.symm] at step
      rw [new, h.itself f, ← old]
      omega
    · rw [ite_eq_left rfl, ite_eq_right (Ne.symm f)] at step
      rw [ite_eq_left rfl] at part
      rw [new, h.lost some_ f]
      have := slot_lt s (countKey cd src)
      rw [old] at now
      unfold wsub W at *
      omega
  · rw [ite_eq_right e] at step
    by_cases f : dst = a
    · subst f
      rw [ite_eq_left rfl] at step
      obtain ⟨g,few⟩ := h.got some_ e
      rw [new, g]
      have := slot_lt s (countKey cd dst)
      rw [old] at now few
      unfold wadd MOST W at *
      omega
    · rw [ite_eq_right f] at step
      have : t.slot (countKey cd a) = s.slot (countKey cd a) := h.others _ (apart.both _ mem _ i).1
        (fun n => ⟨(apart.both _ mem _ i).2,apart.counts _ mem _ (from_ n) (Ne.symm e)⟩)
        fun n => apart.counts _ mem _ (to n) (Ne.symm f)
      rw [new, this, ← old]
      omega

/-- Another token went from hand to hand. -/
theorem Passed.guarded {trusted : List Nat} {owner j : Nat} (h : Passed cd s id src dst t) (apart : Apart cd hs ids)
    (i : id ∈ ids) (from_ : src ≠ 0 → src ∈ hs) (to : dst ≠ 0 → dst ∈ hs) (mem : j ∈ ids) (ne : j ≠ id)
    (me : owner ∈ hs) (g : Guarded cd hs trusted owner j s) : Guarded cd hs trusted owner j t := by
  obtain ⟨x,y⟩ := h.elsewhere apart i from_ to mem ne
  refine ⟨(congrArg (· % 2^160) x).trans g.owned,?_,fun a m n e => g.every a m n ?_⟩
  · rw [show approvedFor cd t j = approvedFor cd s j from congrArg (· % W) y]; exact g.approved
  · have far := apart.every owner me a m
    have : t.slot (everyKey cd owner a) = s.slot (everyKey cd owner a) := h.others _ (far.1 id i).1
      (fun n => ⟨(far.1 id i).2,far.2.1 _ (from_ n)⟩) fun n => far.2.1 _ (to n)
    unfold Every at *
    rwa [this] at e
end
end

/-! ### Every call -/

/-- What the calldata names, by the selectors of the methods that change
    something: the sender with the accounts among the arguments, and the token. -/
def accounts (cd : TxCall) : List Nat :=
  let sel := Prelude.selector cd.toCall
  let first := (Prelude.argWord cd.toCall 0) % 2^160
  if sel ∈ [0x23b872dd, 0x42842e0e, 0xb88d4fde] then [cd.sender, first, (Prelude.argWord cd.toCall 1) % 2^160]
  else if sel ∈ [0x095ea7b3, 0xa22cb465, 0x40c10f19, 0x8832e6e3] then [cd.sender, first]
  else [cd.sender]
def token (cd : TxCall) : List Nat :=
  let sel := Prelude.selector cd.toCall
  if sel ∈ [0x23b872dd, 0x42842e0e, 0xb88d4fde] then [Prelude.argWord cd.toCall 2]
  else if sel ∈ [0x095ea7b3, 0x40c10f19, 0x8832e6e3] then [Prelude.argWord cd.toCall 1]
  else if sel = 0x42966c68 then [Prelude.argWord cd.toCall 0]
  else []

/-- All that a call may have done to the storage before it asks a receiver, and
    by whom. After that it does no more. -/
inductive Did (cd : TxCall) (hs ids : List Nat) (s : Own) : Own → Prop where
  | nothing : Did cd hs ids s s
  /-- A token that somebody has is moved or burned by one who may, and one of
      nobody is made. -/
  | passed {id src dst : Nat} {t : Own} (listed : id ∈ ids) (named : dst ≠ 0 → dst ∈ hs)
      (may : src ≠ 0 → May cd s cd.sender src id) (does : Passed cd s id src dst t) : Did cd hs ids s t
  | approved {id : Nat} {t : Own} (listed : id ∈ ids)
      (may : cd.sender = ownerOf cd s id ∨ Every cd s (ownerOf cd s id) cd.sender)
      (others : ∀ k, k ≠ besides cd id → t.slot k = s.slot k) : Did cd hs ids s t
  | every {operator : Nat} {t : Own} (named : operator ∈ hs)
      (others : ∀ k, k ≠ everyKey cd cd.sender operator → t.slot k = s.slot k) : Did cd hs ids s t

section
variable {cd : TxCall} {hs ids : List Nat} {s t : Own}

theorem Did.books (h : Did cd hs ids s t) (apart : Apart cd hs ids) (me : cd.sender ∈ hs) (b : Books cd hs ids s) :
    Books cd hs ids t := by
  cases h with
  | nothing => exact b
  | passed i to _ does => exact does.keeps apart i to b
  | @approved id _ i _ others =>
    have tokens : ∀ j ∈ ids, besides cd id ≠ key cd j := fun j mem e => by
      by_cases n : j = id
      · subst n; exact besides_ne _ _ e
      · exact (apart.tokens j mem _ i n).2.1 e.symm
    exact b.elsewhere others tokens fun a mem => (apart.both a mem _ i).2.symm
  | every op others =>
    exact b.elsewhere others (fun j mem => ((apart.every _ me _ op).1 j mem).1)
      fun a mem => (apart.every _ me _ op).2.1 a mem

/-- One who is not trusted moves no token that is guarded, and nobody whom they
    could make an operator is one of its owner. -/
theorem Did.guarded {trusted : List Nat} {owner id : Nat} (h : Did cd hs ids s t) (apart : Apart cd hs ids)
    (b : Books cd hs ids s) (me : cd.sender ∈ hs) (other : cd.sender ∉ trusted) (has : owner ∈ hs) (some_ : owner ≠ 0)
    (self : owner ∈ trusted) (mem : id ∈ ids) (g : Guarded cd hs trusted owner id s) :
    Guarded cd hs trusted owner id t := by
  have stranger : cd.sender ≠ owner := fun e => other (e ▸ self)
  cases h with
  | nothing => exact g
  | @passed j src dst _ i to may does =>
    by_cases e : id = j
    · subst e
      have src_ : src = owner := does.had.symm.trans g.owned
      subst src_
      rcases may some_ with h | h | h
      · exact absurd h stranger
      · exact absurd (h ▸ g.approved) other
      · exact absurd h (g.every _ me other)
    · exact does.guarded apart i (fun n => does.had ▸ (b.known j i).resolve_left (does.had ▸ n)) to mem e has g
  | @approved j _ i may others =>
    by_cases e : id = j
    · subst e
      rw [g.owned] at may
      exact (may.elim stranger (g.every _ me other)).elim
    · have two := apart.tokens id mem j i e
      refine ⟨(congrArg (· % 2^160) (others _ two.2.1)).trans g.owned,?_,fun a m n h => g.every a m n ?_⟩
      · rw [show approvedFor cd t id = approvedFor cd s id from congrArg (· % W) (others _ two.2.2)]; exact g.approved
      · unfold Every at *
        rwa [others _ ((apart.every _ has _ m).1 j i).2] at h
  | @every op _ mine others =>
    have far := (apart.every _ me _ mine).1 id mem
    refine ⟨(congrArg (· % 2^160) (others _ far.1.symm)).trans g.owned,?_,fun a m n h => g.every a m n ?_⟩
    · rw [show approvedFor cd t id = approvedFor cd s id from congrArg (· % W) (others _ far.2.symm)]; exact g.approved
    · unfold Every at *
      rwa [others _ ((apart.every _ has _ m).2.2 _ me _ mine stranger.symm)] at h

/-! The rules for what a call of a receiver has beside those of the library. -/

theorem gas_wp {allowed : Allowed} {k : Nat → Tx (List Nat)} {post : Resolved → Prop} :
    Run.wp allowed ((Tx.gas >>= k) cd s) post ↔ ∀ g, allowed .gas s g → Run.wp allowed (k (g % W) cd (s.after .gas g)) post :=
  Iff.rfl
theorem word_wp {allowed : Allowed} {d : List Nat} {o : Nat} {k : U256 → Tx (List Nat)} {post : Resolved → Prop} :
    Run.wp allowed ((replyWord d o >>= k) cd s) post ↔
      (o + 32 ≤ d.length → Run.wp allowed (k ⟨replyAt d o,replyAt_lt _ _⟩ cd s) post) ∧ (¬ o + 32 ≤ d.length → post .halts) := by
  rw [Tx.bind_apply]
  unfold replyWord
  split <;> rename_i h
  · exact ⟨fun g => ⟨fun _ => g,fun n => absurd h n⟩,fun g => g.1 h⟩
  · exact ⟨fun g => ⟨fun y => absurd y h,fun _ => g⟩,fun g => g.2 h⟩

/-- The question to a receiver comes last, so what holds before it and is kept
    by all whom it lets in holds at the end. -/
theorem received_wp {I : Own → Prop} {src dst : Address} {id : U256} {n : Nat} {bytes : List Nat} (start : I s) :
    Run.wp (Preserves I) ((checkReceived src dst id n bytes >>= fun _ => pure []) cd s) (Leaves I) := by
  simp only [checkReceived, gas_wp, word_wp, tx_wp, Tx.bind_assoc]
  exact fun _ _ => ⟨fun _ _ _ _ _ keep _ _ _ => keep start,fun _ => start⟩

/-- The answers of a world in which this account has code and does not say that
    it takes a token: it fails, or what it answers is not the selector. -/
def Unwilling (to : Nat) : Allowed := fun q _ a =>
  match q, a with
  | .codeSize who, n => who = to → n % W ≠ 0
  | .call who _ _ _, .ok data _ _ => who = to → replyAt data 0 ≠ 0x150b7a02 * 2^224
  | _, _ => True

theorem refused_wp {src dst : Address} {id : U256} {n : Nat} {bytes : List Nat} :
    Run.wp (Unwilling dst.val) ((checkReceived src dst id n bytes >>= fun _ => pure []) cd s) fun x => x.left = none := by
  have low : dst.val % 2^160 = dst.val := Nat.mod_eq_of_lt dst.bound
  simp only [checkReceived, gas_wp, word_wp, tx_wp, Tx.bind_assoc]
  exact fun _ code => ⟨fun _ _ _ => ⟨fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩,fun _ _ _ no =>
    ⟨fun _ => ⟨fun _ => ⟨fun e => absurd e (no low),fun _ => rfl⟩,fun _ => rfl⟩,fun _ => rfl⟩⟩,
    fun z => absurd (Decidable.not_not.mp z) (code low)⟩

section
variable {allowed : Allowed} {k : Unit → Tx (List Nat)} {post : Resolved → Prop} (no : ∀ e, post (.reverts e))
  (halts : post .halts) (goes : ∀ t, Run.wp allowed (k () cd t) post)
include no halts goes

/-! What comes after these two is all that matters where a revert is as good. -/

theorem move_any {src dst : Address} {id : U256} : Run.wp allowed ((move src dst id >>= k) cd s) post := by
  simp only [move, checkMay, clear, lose, gain, Query.lift_eq, token_wp, count_wp, every_wp, Transfer.emit, tx_wp,
    no, halts, goes, implies_true, and_self]

theorem mint_any {dst : Address} {id : U256} : Run.wp allowed ((mintTo dst id >>= k) cd s) post := by
  simp only [mintTo, gain, Query.lift_eq, token_wp, count_wp, Transfer.emit, tx_wp, no, halts, goes, implies_true, and_self]
end
end
end NftSpec

axioms_within [propext, Quot.sound] for
  NftSpec.token_wp NftSpec.count_wp NftSpec.every_wp
  NftSpec.slot_lt NftSpec.low_owner NftSpec.low_count
  NftSpec.swap_owner NftSpec.set_owner NftSpec.besides_ne
  NftSpec.may_wp NftSpec.clear_wp NftSpec.lose_wp
  NftSpec.gain_wp NftSpec.move_wp NftSpec.mint_wp
  NftSpec.burn_wp NftSpec.approve_wp NftSpec.every_set_wp
  NftSpec.Apart.clear NftSpec.Books.no_more NftSpec.Books.elsewhere
  NftSpec.Passed.elsewhere NftSpec.Passed.keeps NftSpec.Passed.guarded
  NftSpec.Did.books NftSpec.Did.guarded NftSpec.gas_wp
  NftSpec.word_wp NftSpec.received_wp NftSpec.refused_wp
  NftSpec.move_any NftSpec.mint_any
