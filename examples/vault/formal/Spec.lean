/- What the vault promises, proved of Main.lean. Statements.lean carries it to
   the bytecode: both speak of the same `dispatch`.

   The token is foreign code. A theorem here allows it any answer and any
   call back into the vault, and assumes only what the EVM grants, that nobody
   but the vault writes the vault's storage. Whether the token moves the
   balances it says it moved is not covered. -/
import Statements
import Tarn.Tx.Rules
import Tarn.Tx.Frame
import Tarn.Tx.Reenter

namespace VaultSpec
open Tarn hiding dispatch
open Tarn.Tx

/-! ### Words of the storage -/

def managed (s : Own) : Nat := s.slot Vault.managed % W
def supply (s : Own) : Nat := s.slot Vault.supply % W
def key (cd : TxCall) (who : Nat) : Nat := hashPair cd who 3
def sharesAt (cd : TxCall) (s : Own) (who : Nat) : Nat := s.slot (key cd who) % W
def cap (s : Own) : Nat := Vault.cap.of (s.slot 2 % W)
def isPaused (s : Own) : Prop := Vault.paused.of (s.slot 2 % W) = 1

/-- No two accounts share a slot, and none has a slot of the other fields.
    The model leaves the hash open, so this says of it what Solidity's storage
    layout takes for granted of Keccak-256. -/
structure Apart (cd : TxCall) : Prop where
  accounts : ∀ a b, a < 2^160 → b < 2^160 → key cd a = key cd b → a = b
  fields : ∀ a, a < 2^160 → 2 < key cd a

/-- No call of the token is on its way. -/
def Open (s : Own) : Prop := s.temp LOCK % W = 0

/-- The account runs the proved code with these two words after it. -/
def Deployed (cd : TxCall) (asset owner : Address) : Prop :=
  cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ wordsBytes [asset.val, owner.val]

/-! ### Reentrancy -/

/-- While the vault waits for the token, no call of it changes anything. -/
theorem locked (allowed : Allowed) (cd : TxCall) (s : Own) (h : s.temp LOCK % W = 1) :
    Run.wp allowed (dispatch cd s) (Leaves (· = s)) := by
  have view {α : Type} (x : View α) (f : α → List Nat) :
      Run.wp allowed ((x.toTx >>= fun a => pure (f a)) cd s) (Leaves (· = s)) := by
    rw [Tx.bind_apply]
    rcases View.preserves x cd s with ⟨a,e⟩ | ⟨e,e⟩ <;> rw [e]
    · rfl
    · trivial
  rcases External.dispatch_cases dispatch.methods cd s with ⟨e,run⟩ | ⟨m,mem,xs,run⟩ <;>
    rw [show dispatch cd s = _ from run]
  · trivial
  simp only [dispatch.methods, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact view assetOf id
  · exact view ownerOf id
  · exact view totalAssets fun x => [x.val]
  · exact view totalShares fun x => [x.val]
  · exact view (sharesOf xs.1) fun x => [x.val]
  · exact view capOf fun x => [x.val]
  · exact view pausedOf id
  · change Run.wp _ ((deposit xs.1 xs.2.1 >>= fun x => pure [x.val]) cd s) _
    simp only [deposit, whenOpen, h, tx_wp, tx_frame]
  · change Run.wp _ ((redeem xs.1 xs.2.1 >>= fun x => pure [x.val]) cd s) _
    simp only [redeem, whenOpen, h, tx_wp, tx_frame]
  · change Run.wp _ (distribute xs.1 cd s) _
    simp only [distribute, whenOpen, h, tx_wp, tx_frame]
  · change Run.wp _ (setCap xs.1 cd s) _
    simp only [setCap, whenOpen, h, tx_wp, tx_frame]
  · change Run.wp _ (setPaused xs.1 cd s) _
    simp only [setPaused, whenOpen, h, tx_wp, tx_frame]

/-- So whatever the token does, calls of the vault among it, the vault's
    storage is afterwards what it was before the token was called. -/
theorem token_keeps {q : Question} {s : Own} {a : q.Answer} (h : s.temp LOCK % W = 1)
    (re : Reentered dispatch q s a) : Own.Same s (s.after q a) := by
  refine (Reenters.keeps (I := fun t => t.temp LOCK % W = 1 ∧ Own.Same s t) ?_ ?_ re ⟨h,.refl⟩).2
  · exact fun same i => ⟨(same.temp _ (by decide)).trans i.1,i.2.trans same⟩
  · intro cd t i
    refine Run.wp_mono (fun _ _ _ x => x) (fun x hx => ?_) (locked _ cd t i.1)
    cases x <;> first | trivial | (cases hx; exact i)

/-- What is left once the token was called and took it: the same storage, the
    lock open again and any events of calls in between. -/
structure Called (s t : Own) : Prop where
  slot : ∀ k, k < W → t.slot k % W = s.slot k % W
  closed : Open t
  logs : ∃ added, t.logs = s.logs ++ added

private theorem wp_codeSize {allowed : Allowed} {cd : TxCall} {s : Own} {a : Nat} {k : Nat → Tx (List Nat)}
    {post : Resolved → Prop} : Run.wp allowed ((codeSize a >>= k) cd s) post ↔
      ∀ n : Nat, allowed (.codeSize (a % 2^160)) s n → Run.wp allowed (k (n % W) cd s) post := Iff.rfl

private theorem wp_replyWord {allowed : Allowed} {cd : TxCall} {s : Own} {d : List Nat} {off : Nat}
    {k : U256 → Tx (List Nat)} {post : Resolved → Prop} :
    Run.wp allowed ((replyWord d off >>= k) cd s) post ↔
      (off + 32 ≤ d.length → Run.wp allowed (k ⟨replyAt d off,replyAt_lt _ _⟩ cd s) post) ∧
      (¬ off + 32 ≤ d.length → post .halts) := by
  rw [Tx.bind_apply]
  unfold replyWord
  split <;> simp only [*, forall_const, false_implies, true_and, and_true, not_true_eq_false, not_false_eq_true] <;> rfl

/-- One call of the token, before any continuation. A refusal, however the
    token puts it, undoes the whole call of the vault. -/
theorem callAsset_wp {cd : TxCall} {s : Own} {asset owner : Address} (own : Deployed cd asset owner)
    {selector : Nat} {args : List Nat} {k : Unit → Tx (List Nat)} {post : Resolved → Prop}
    (halts : post .halts) (reverts : ∀ e, post (.reverts e))
    (goes : cd.static = false → ∀ t, Called s t → Run.wp (Reentered dispatch) (k () cd t) post) :
    Run.wp (Reentered dispatch) ((callAsset selector args >>= k) cd s) post := by
  simp only [callAsset, Config.asset, Run.wp_immutable own, halts, reverts, tx_wp]
  intro live
  intro d st added re
  have same := token_keeps (by rfl) re
  have left : Called s (((s.tstore LOCK 1).afterCall st added).tstore LOCK 0) :=
    ⟨same.slot,rfl,added,rfl⟩
  simp only [wp_codeSize, wp_replyWord, live, halts, reverts, goes live _ left, tx_wp]

/-! ### Deposits, redemptions and rewards -/

/-- `t` is `s` after a deposit of `assets` that made `out` shares. -/
structure Deposited (cd : TxCall) (s : Own) (assets : Nat) (receiver : Address) (out : Nat) (t : Own) : Prop where
  open_ : Open s
  running : ¬ isPaused s
  capped : managed s + assets ≤ cap s
  amount : out = assets * (supply s + 1000) / (managed s + 1)
  some_ : 0 < out
  managed : managed t = managed s + assets
  supply : supply t = supply s + out
  credited : sharesAt cd t receiver.val = sharesAt cd s receiver.val + out
  others : ∀ k, k < W → k ∉ [0, 1, key cd receiver.val] → t.slot k % W = s.slot k % W
  closed : Open t
  event : ∃ added, t.logs = s.logs ++ added ++
    [⟨[Deposit.topic, cd.sender, receiver.val], bytesOf 32 assets ++ bytesOf 32 out⟩]

/-- `t` is `s` after the caller redeemed `shares` for `out` assets. Neither
    the pause nor the cap is among the conditions. -/
structure Redeemed (cd : TxCall) (s : Own) (shares : Nat) (receiver : Address) (out : Nat) (t : Own) : Prop where
  open_ : Open s
  covered : shares ≤ sharesAt cd s cd.sender ∧ shares ≤ supply s ∧ out ≤ managed s
  amount : out = shares * (managed s + 1) / (supply s + 1000)
  some_ : 0 < out
  managed : managed t = managed s - out
  supply : supply t = supply s - shares
  burned : sharesAt cd t cd.sender = sharesAt cd s cd.sender - shares
  others : ∀ k, k < W → k ∉ [0, 1, key cd cd.sender] → t.slot k % W = s.slot k % W
  closed : Open t
  event : ∃ added, t.logs = s.logs ++ added ++
    [⟨[Redeem.topic, cd.sender, receiver.val], bytesOf 32 out ++ bytesOf 32 shares⟩]

/-- `t` is `s` after the owner added `assets` as a reward. -/
structure Rewarded (cd : TxCall) (s : Own) (assets : Nat) (owner : Address) (t : Own) : Prop where
  open_ : Open s
  byOwner : cd.sender = owner.val
  held : 0 < supply s
  capped : managed s + assets ≤ cap s
  managed : managed t = managed s + assets
  others : ∀ k, k < W → k ≠ 0 → t.slot k % W = s.slot k % W
  closed : Open t
  event : ∃ added, t.logs = s.logs ++ added ++ [⟨[Distributed.topic], bytesOf 32 assets⟩]

/-- A deposit that returns did all of this and nothing else, whatever the
    token answered or called. -/
theorem deposit_result (cd : TxCall) (s : Own) (assets : U256) (receiver asset owner : Address)
    (own : Deployed cd asset owner) (apart : Apart cd) :
    Run.wp (Reentered dispatch) ((deposit assets receiver >>= fun x => pure [x.val]) cd s) fun
      | .returns out t => ∃ n, out = [n] ∧ Deposited cd s assets.val receiver n t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  have small : key cd receiver.val < W := Nat.mod_lt _ (by decide)
  have low := apart.fields _ receiver.bound
  have k0 : key cd receiver.val ≠ 0 ∧ 0 ≠ key cd receiver.val := ⟨by omega,by omega⟩
  have k1 : key cd receiver.val ≠ 1 ∧ 1 ≠ key cd receiver.val := ⟨by omega,by omega⟩
  unfold key at small k0 k1
  simp +contextual only [deposit, whenOpen, OFFSET, Vault.managed.get, Vault.managed.set, Vault.supply.get,
    Vault.supply.set, Vault.shares.get, Vault.shares.set, Vault.cap.get, Vault.paused.get, Deposit.emit,
    k0, k1, tx_wp, tx_frame]
  intro free running _ _ _ _ made s0 fits _ s1 s2
  refine callAsset_wp own trivial (fun _ => trivial) fun live t done => ?_
  obtain ⟨added,logs⟩ := done.logs
  simp only [live, tx_wp]
  refine ⟨_,rfl,⟨free,running,fits,rfl,made,?_,?_,?_,fun k lt out => ?_,done.closed,added,?_⟩⟩
  · exact (done.slot 0 (by decide)).trans (by simp +contextual only [k0, s0, managed, tx_frame])
  · exact (done.slot 1 (by decide)).trans (by simp +contextual only [k1, s1, supply, tx_frame])
  · exact (done.slot _ small).trans (by simp only [s2, sharesAt, key, tx_frame])
  · simp only [key, tx_frame] at out
    simp +contextual only [done.slot, lt, out, tx_frame]
  · simp only [logs, tx_frame]

theorem redeem_result (cd : TxCall) (s : Own) (shares : U256) (receiver asset owner : Address)
    (own : Deployed cd asset owner) (apart : Apart cd) :
    Run.wp (Reentered dispatch) ((redeem shares receiver >>= fun x => pure [x.val]) cd s) fun
      | .returns out t => ∃ n, out = [n] ∧ Redeemed cd s shares.val receiver n t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  have small : key cd cd.sender < W := Nat.mod_lt _ (by decide)
  have low := apart.fields _ (sender_lt cd)
  have k0 : key cd cd.sender ≠ 0 ∧ 0 ≠ key cd cd.sender := ⟨by omega,by omega⟩
  have k1 : key cd cd.sender ≠ 1 ∧ 1 ≠ key cd cd.sender := ⟨by omega,by omega⟩
  unfold key at small k0 k1
  simp +contextual only [redeem, whenOpen, OFFSET, Vault.managed.get, Vault.managed.set, Vault.supply.get,
    Vault.supply.set, Vault.shares.get, Vault.shares.set, Redeem.emit, tx_wp, tx_frame]
  intro free _ held _ _ _ made _ _ s1 s0
  refine callAsset_wp own trivial (fun _ => trivial) fun live t done => ?_
  obtain ⟨added,logs⟩ := done.logs
  simp only [live, tx_wp]
  refine ⟨_,rfl,⟨free,⟨held,s1,s0⟩,rfl,made,?_,?_,?_,fun k lt out => ?_,done.closed,added,?_⟩⟩
  · exact (done.slot 0 (by decide)).trans (by simp only [managed, tx_frame])
  · exact (done.slot 1 (by decide)).trans (by simp only [supply, tx_frame])
  · exact (done.slot _ small).trans (by simp only [k0, k1, sharesAt, key, tx_frame])
  · simp only [key, tx_frame] at out
    simp +contextual only [done.slot, lt, out, tx_frame]
  · simp only [logs, tx_frame]

theorem distribute_result (cd : TxCall) (s : Own) (assets : U256) (asset owner : Address)
    (own : Deployed cd asset owner) :
    Run.wp (Reentered dispatch) (distribute assets cd s) fun
      | .returns out t => out = [] ∧ Rewarded cd s assets.val owner t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  simp +contextual only [distribute, whenOpen, onlyOwner, Config.owner, Run.wp_immutable own, Vault.managed.get,
    Vault.managed.set, Vault.supply.get, Vault.cap.get, Distributed.emit, tx_wp, tx_frame]
  intro free who held s0 fits _
  refine callAsset_wp own trivial (fun _ => trivial) fun live t done => ?_
  obtain ⟨added,logs⟩ := done.logs
  simp only [live, tx_wp]
  refine ⟨free,?_,held,fits,?_,fun k lt out => ?_,done.closed,added,?_⟩
  · rw [← address_val (sender_lt cd), who]
  · exact (done.slot 0 (by decide)).trans (by simp only [s0, managed, tx_frame])
  · simp +contextual only [done.slot, lt, out, tx_frame]
  · simp only [logs, tx_frame]

/-! ### What a share is worth -/

/-- The price of a share, `(managed + 1) / (supply + 1000)`, is not lower in
    `t` than in `s`. -/
def PriceKept (s t : Own) : Prop :=
  (managed s + 1) * (supply t + 1000) ≤ (managed t + 1) * (supply s + 1000)

/-- Rounding never costs those who stay. -/
theorem deposit_price {cd s assets receiver out t} (h : Deposited cd s assets receiver out t) : PriceKept s t := by
  have le : out * (managed s + 1) ≤ assets * (supply s + 1000) := h.amount ▸ Nat.div_mul_le_self ..
  unfold PriceKept
  rw [h.managed, h.supply]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm] at le ⊢
  omega

theorem redeem_price {cd s shares receiver out t} (h : Redeemed cd s shares receiver out t) : PriceKept s t := by
  have le : out * (supply s + 1000) ≤ shares * (managed s + 1) := h.amount ▸ Nat.div_mul_le_self ..
  unfold PriceKept
  rw [h.managed, h.supply]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h.covered.2.2
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h.covered.2.1
  rw [hm, hu] at le ⊢
  simp only [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_mul, Nat.mul_comm] at le ⊢
  omega

theorem reward_price {cd s assets owner t} (h : Rewarded cd s assets owner t) : PriceKept s t := by
  unfold PriceKept
  rw [h.managed, show supply t = supply s from h.others 1 (by decide) (by decide)]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Shares that are redeemed right after the deposit that made them bring back
    no more than was paid. -/
theorem round_trip {cd s assets receiver out t cd' receiver' back u}
    (paid : Deposited cd s assets receiver out t) (took : Redeemed cd' t out receiver' back u) : back ≤ assets := by
  have le : out * (managed s + 1) ≤ assets * (supply s + 1000) := paid.amount ▸ Nat.div_mul_le_self ..
  rw [took.amount, paid.managed, paid.supply]
  refine Nat.div_le_of_le_mul ?_
  simp only [Nat.mul_add, Nat.mul_comm] at le ⊢
  omega

/-! ### The books balance -/

/-- `f 0 + f 1 + .. + f (n-1)`. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_same {f g : Nat → Nat} : ∀ {n}, (∀ a, a < n → g a = f a) → total g n = total f n
  | 0, _ => rfl
  | n+1, h => by
    rw [total, total, total_same fun a lt => h a (Nat.lt_succ_of_lt lt), h n (Nat.lt_succ_self n)]

theorem total_add {f g : Nat → Nat} {k d : Nat} : ∀ {n}, k < n → g k = f k + d →
    (∀ a, a < n → a ≠ k → g a = f a) → total g n = total f n + d
  | 0, lt, _, _ => by omega
  | n+1, lt, at_, rest => by
    rw [total, total]
    by_cases e : k = n
    · subst e
      rw [at_, total_same fun a lt => rest a (by omega) (by omega)]
      omega
    · rw [total_add (by omega) at_ fun a lt => rest a (by omega), rest n (by omega) (Ne.symm e)]
      omega

-- Nothing below may count to 2^160.
attribute [local irreducible] total

/-- The supply is the sum of what all 2^160 accounts hold, and a share is worth
    at least the thousandth part of a unit that it starts with. -/
structure Sound (cd : TxCall) (s : Own) : Prop where
  backed : supply s = total (sharesAt cd s) (2^160)
  priced : supply s + 1000 ≤ 1000 * (managed s + 1)

private theorem priced {s t : Own} (h : supply s + 1000 ≤ 1000 * (managed s + 1)) (kept : PriceKept s t) :
    supply t + 1000 ≤ 1000 * (managed t + 1) := by
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans kept ?_) (Nat.succ_pos (managed s))
  refine Nat.le_trans (Nat.mul_le_mul_left (managed t + 1) h) (Nat.le_of_eq ?_)
  rw [Nat.mul_left_comm, Nat.mul_comm (managed t + 1), Nat.mul_left_comm]

/-- An account other than `who` holds what it did. -/
private theorem holds {cd : TxCall} (apart : Apart cd) {s t : Own} {who : Nat} (w : who < 2^160)
    (rest : ∀ k, k < W → k ∉ [0, 1, key cd who] → t.slot k % W = s.slot k % W) :
    ∀ a, a < 2^160 → a ≠ who → sharesAt cd t a = sharesAt cd s a := by
  intro a lt ne
  have low := apart.fields a lt
  refine rest _ (Nat.mod_lt _ (by decide)) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨by omega,by omega,fun e => ne (apart.accounts a who lt w e)⟩

theorem deposit_sound {cd s assets receiver out t} (apart : Apart cd) (h : Deposited cd s assets receiver out t)
    (sound : Sound cd s) : Sound cd t := by
  refine ⟨?_,priced sound.priced (deposit_price h)⟩
  rw [h.supply, sound.backed]
  exact (total_add receiver.bound h.credited (holds apart receiver.bound h.others)).symm

theorem redeem_sound {cd s shares receiver out t} (apart : Apart cd) (h : Redeemed cd s shares receiver out t)
    (sound : Sound cd s) : Sound cd t := by
  refine ⟨?_,priced sound.priced (redeem_price h)⟩
  have back : sharesAt cd s cd.sender = sharesAt cd t cd.sender + shares := by
    have := h.burned; have := h.covered.1; omega
  have sum := total_add (sender_lt cd) back fun a lt ne => (holds apart (sender_lt cd) h.others a lt ne).symm
  have := sound.backed; have := h.supply
  omega

theorem reward_sound {cd s assets owner t} (apart : Apart cd) (h : Rewarded cd s assets owner t)
    (sound : Sound cd s) : Sound cd t := by
  refine ⟨?_,priced sound.priced (reward_price h)⟩
  rw [show supply t = supply s from h.others 1 (by decide) (by decide), sound.backed]
  refine (total_same fun a lt => ?_).symm
  have := apart.fields a lt
  exact h.others _ (Nat.mod_lt _ (by decide)) (by omega)

/-- A vault that was just created is sound. -/
theorem fresh_sound {cd : TxCall} {s : Own} (apart : Apart cd) (empty : ∀ k, k < W → k ≠ 2 → s.slot k % W = 0) :
    Sound cd s := by
  have zero (n : Nat) : total (fun _ => 0) n = 0 := by
    induction n with
    | zero => unfold total; rfl
    | succ n ih => unfold total; rw [ih]
  have none : supply s = 0 := empty 1 (by decide) (by decide)
  refine ⟨?_,by omega⟩
  rw [none, ← zero (2^160)]
  refine (total_same fun a lt => ?_).symm
  have := apart.fields a lt
  exact empty _ (Nat.mod_lt _ (by decide)) (by omega)

/-- What one account holds is part of the supply. -/
theorem held_le {cd : TxCall} {s : Own} (sound : Sound cd s) {who : Nat} (lt : who < 2^160) :
    sharesAt cd s who ≤ supply s := by
  have split := total_add (f := fun a => if a = who then 0 else sharesAt cd s a) (g := sharesAt cd s)
    (d := sharesAt cd s who) lt (by simp only [ite_true, Nat.zero_add]) fun a _ ne => (ite_eq_right ne).symm
  have := sound.backed
  omega

/-! ### Payments -/

/-- The token took this call, by the reply that SafeERC20 asks for. -/
def Accepted (token : Address) (input : List Nat) : (q : Question) → q.Answer → Prop
  | .call to value _ sent, .ok data _ _ =>
    to = token.val ∧ value = 0 ∧ sent = input ∧ (data.length % W = 0 ∨ replyAt data 0 = 1)
  | _, _ => False

/-- Shares are never free: unless the token accepts the transfer of `assets`
    from the caller to the vault, the deposit reverts. -/
theorem deposit_paid (cd : TxCall) (s : Own) (assets : U256) (receiver asset owner : Address)
    (own : Deployed cd asset owner) :
    Run.wp (fun q _ a => ¬ Accepted asset (callData transferFrom_ [cd.sender, cd.self % 2^160, assets.val]) q a)
      ((deposit assets receiver >>= fun x => pure [x.val]) cd s) fun
      | .reverts _ | .halts => True
      | _ => False := by
  simp +contextual only [deposit, whenOpen, OFFSET, callAsset, Config.asset, Run.wp_immutable own, Accepted,
    Vault.managed.get, Vault.managed.set, Vault.supply.get, Vault.supply.set, Vault.shares.get, Vault.shares.set,
    Vault.cap.get, Vault.paused.get, Deposit.emit, wp_replyWord, tx_wp, tx_frame]
  intros
  rename_i no _ _
  exact fun one => no.2 (congrArg Word256.val one)

/-- Shares are never burned for nothing: unless the token accepts the transfer
    of their assets to `receiver`, the redemption reverts. -/
theorem redeem_paid (cd : TxCall) (s : Own) (shares : U256) (receiver asset owner : Address)
    (own : Deployed cd asset owner) :
    let assets := shares.val * (managed s + 1) / (supply s + 1000)
    Run.wp (fun q _ a => ¬ Accepted asset (callData transfer_ [receiver.val, assets]) q a)
      ((redeem shares receiver >>= fun x => pure [x.val]) cd s) fun
      | .reverts _ | .halts => True
      | _ => False := by
  simp +contextual only [redeem, whenOpen, OFFSET, callAsset, Config.asset, Run.wp_immutable own, Accepted,
    managed, supply, Vault.managed.get, Vault.managed.set, Vault.supply.get, Vault.supply.set, Vault.shares.get,
    Vault.shares.set, Redeem.emit, wp_replyWord, tx_wp, tx_frame]
  intros
  rename_i no _ _
  exact fun one => no.2 (congrArg Word256.val one)

/-- A token that does what it is asked: a call of it returns the word 1. It may
    call the vault meanwhile. -/
def Pays : Allowed := fun q s a => Reentered dispatch q s a ∧ match q, a with
  | .call .., .ok data _ _ => data.length = 32 ∧ replyAt data 0 = 1
  | .call .., .failed _ => False
  | _, _ => True

/-- Nothing that the owner does keeps a holder from leaving. In a sound state
    a holder gets out what `redeem_result` says for any part of its shares
    that is worth a unit, paused or not, whatever the cap is. -/
theorem redeem_open (cd : TxCall) (s : Own) (shares : U256) (receiver asset owner : Address)
    (own : Deployed cd asset owner) (sound : Sound cd s) (small : managed s < 2^120)
    (free : Open s) (live : cd.static = false) (to : receiver ≠ 0)
    (holds : shares.val ≤ sharesAt cd s cd.sender)
    (worth : supply s + 1000 ≤ shares.val * (managed s + 1)) :
    Run.wp Pays ((redeem shares receiver >>= fun x => pure [x.val]) cd s) fun
      | .returns .. => True
      | _ => False := by
  have all : shares.val ≤ supply s := Nat.le_trans holds (held_le sound (sender_lt cd))
  have price := sound.priced
  have a0 : managed s + 1 < W := by have : 2^120 + 1 < W := by decide
                                    omega
  have a1 : supply s + 1000 < W := by have : 1000 * 2^120 < W := by decide
                                      omega
  have a2 : shares.val * (managed s + 1) < W :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (show _ ≤ 1000 * 2^120 by omega) (show _ ≤ 2^120 by omega)) (by decide)
  have a3 : 0 < shares.val * (managed s + 1) / (supply s + 1000) := Nat.div_pos worth (by omega)
  have a4 : shares.val * (managed s + 1) / (supply s + 1000) ≤ managed s :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos _)))
  unfold Open at free
  simp only [managed, supply, sharesAt, key] at a0 a1 a2 a3 a4 all holds
  simp +contextual only [redeem, whenOpen, OFFSET, callAsset, Config.asset, Run.wp_immutable own, Pays,
    Vault.managed.get, Vault.managed.set, Vault.supply.get, Vault.supply.set, Vault.shares.get, Vault.shares.set,
    Redeem.emit, wp_replyWord, free, live, to, a0, a1, a2, a4, all, holds, tx_wp, tx_frame]
  exact ⟨fun _ _ _ _ => ⟨fun _ _ _ _ _ no => no rfl,fun no => no a3⟩,fun no => no holds⟩

/-- A cap has 120 bits. -/
theorem cap_lt (s : Own) : cap s < 2^120 := field_lt (by decide)

/-- Nor is a deposit refused without a reason: one that is worth a share, by
    anyone, goes in while deposits are open and it stays under the cap. -/
theorem deposit_open (cd : TxCall) (s : Own) (assets : U256) (receiver asset owner : Address)
    (own : Deployed cd asset owner) (apart : Apart cd) (sound : Sound cd s)
    (free : Open s) (running : ¬ isPaused s) (live : cd.static = false) (to : receiver ≠ 0)
    (capped : managed s + assets.val ≤ cap s)
    (worth : managed s + 1 ≤ assets.val * (supply s + 1000)) :
    Run.wp Pays ((deposit assets receiver >>= fun x => pure [x.val]) cd s) fun
      | .returns .. => True
      | _ => False := by
  have small := cap_lt s
  have price := sound.priced
  have held := held_le sound receiver.bound
  have big : 1000 * 2^120 * 2^120 + 1001 * 2^120 < W := by decide
  have a0 : managed s + 1 < W := by omega
  have a1 : supply s + 1000 < W := by omega
  have a2 : assets.val * (supply s + 1000) ≤ 1000 * 2^120 * 2^120 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have a3 : 0 < assets.val * (supply s + 1000) / (managed s + 1) := Nat.div_pos worth (by omega)
  have a4 := Nat.div_le_self (assets.val * (supply s + 1000)) (managed s + 1)
  have a5 : assets.val * (supply s + 1000) < W := Nat.lt_of_le_of_lt a2 (by decide)
  have a6 : managed s + assets.val < W := by omega
  have a7 : supply s + assets.val * (supply s + 1000) / (managed s + 1) < W := by omega
  have a8 : sharesAt cd s receiver.val + assets.val * (supply s + 1000) / (managed s + 1) < W := by omega
  have low := apart.fields _ receiver.bound
  have k0 : key cd receiver.val ≠ 0 := by omega
  have k1 : key cd receiver.val ≠ 1 := by omega
  unfold Open at free
  unfold isPaused at running
  simp only [managed, supply, sharesAt, key, cap] at a0 a1 a3 a5 a6 a7 a8 k0 k1 capped
  simp +contextual only [deposit, whenOpen, OFFSET, callAsset, Config.asset, Run.wp_immutable own, Pays,
    Vault.managed.get, Vault.managed.set, Vault.supply.get, Vault.supply.set, Vault.shares.get, Vault.shares.set,
    Vault.cap.get, Vault.paused.get, Deposit.emit, wp_replyWord, free, running, live, to, k0, k1, a0, a1, a5, a6, a7,
    a8, tx_wp, tx_frame]
  exact fun _ _ _ => ⟨fun _ _ => ⟨fun _ _ _ _ _ no => no rfl,fun no => no capped⟩,fun no => no a3⟩

/-- The same of a reward by the owner, once somebody holds shares. -/
theorem distribute_open (cd : TxCall) (s : Own) (assets : U256) (asset owner : Address)
    (own : Deployed cd asset owner) (free : Open s) (live : cd.static = false) (byOwner : cd.sender = owner.val)
    (held : 0 < supply s) (capped : managed s + assets.val ≤ cap s) :
    Run.wp Pays (distribute assets cd s) fun
      | .returns .. => True
      | _ => False := by
  have small := cap_lt s
  have fits : managed s + assets.val < W := by have : 2^120 < W := by decide
                                               omega
  unfold Open at free
  have same : Address.ofWord cd.sender = owner := by
    rw [byOwner]; exact address_same owner
  simp only [managed, supply, cap] at held capped fits
  simp +contextual only [distribute, whenOpen, onlyOwner, Config.owner, callAsset, Config.asset, Run.wp_immutable own,
    Pays, Vault.managed.get, Vault.managed.set, Vault.supply.get, Vault.cap.get, Distributed.emit, wp_replyWord,
    free, live, same, fits, tx_wp, tx_frame]
  exact ⟨fun _ _ => ⟨fun _ _ _ _ _ no => no rfl,fun no => no capped⟩,fun no => no held⟩

/-! ### The owner -/

/-- Nobody else sets the cap, pauses deposits or adds a reward. -/
theorem owner_only (allowed : Allowed) (cd : TxCall) (s : Own) (asset owner : Address)
    (own : Deployed cd asset owner) (free : Open s) (other : cd.sender ≠ owner.val) :
    let refused := fun x => x = Resolved.reverts (NotOwner (Address.ofWord cd.sender))
    (∀ c, Run.wp allowed (setCap c cd s) refused) ∧ (∀ on, Run.wp allowed (setPaused on cd s) refused) ∧
    ∀ n, Run.wp allowed (distribute n cd s) refused := by
  have ne : ¬ Address.ofWord cd.sender = owner := fun e => other (by rw [← e, address_val (sender_lt cd)])
  unfold Open at free
  simp only [setCap, setPaused, distribute, whenOpen, onlyOwner, Config.owner, Run.wp_immutable own, free, ne,
    tx_wp, tx_frame]

/-- The two settings change slot 2 and nothing that a holder owns. -/
theorem settings_keep (cd : TxCall) (s : Own) :
    let kept := Leaves fun t => ∀ k, k ≠ 2 → t.slot k = s.slot k
    (∀ c asset owner, Deployed cd asset owner → Run.wp (fun _ _ _ => True) (setCap c cd s) kept) ∧
    (∀ on asset owner, Deployed cd asset owner → Run.wp (fun _ _ _ => True) (setPaused on cd s) kept) := by
  refine ⟨fun c asset owner own => ?_,fun on asset owner own => ?_⟩ <;>
  simp +contextual only [setCap, setPaused, whenOpen, onlyOwner, Config.owner, Run.wp_immutable own, Vault.cap.set,
    Vault.paused.set, CapSet.emit, PausedSet.emit, tx_wp, tx_frame]

/-! ### Of the deployed code -/

/-- A call as Solidity's encoder makes it: the selector, no ether, a word and
    an address. Bytes after them are allowed. -/
structure CallOf (cd : TxCall) (selector : Nat) : Prop where
  selected : wshr 224 (cd.toCall 0) = selector
  free : callValue cd.toCall = 0
  size : 68 ≤ dataSize cd.toCall
  address : cd.toCall 36 < 2^160

/-- The code of the account, called with `deposit(uint256,address)`. -/
theorem runtime_deposit (cd : TxCall) (s : Own) (asset owner : Address) (own : Deployed cd asset owner)
    (apart : Apart cd) (h : CallOf cd 0x6e553f65) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val, owner.val]) r ∧ r.wp (Reentered dispatch) fun
      | .returns out t => ∃ n, out = [n] ∧ Deposited cd s (cd.toCall 4) (Address.ofWord (cd.toCall 36)) n t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[7]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := deposit (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) >>= fun x => pure [x.val]) (by
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address h.address]
      rfl)]
  exact deposit_result cd s _ _ asset owner own apart

/-- The code of the account, called with `redeem(uint256,address)`. -/
theorem runtime_redeem (cd : TxCall) (s : Own) (asset owner : Address) (own : Deployed cd asset owner)
    (apart : Apart cd) (h : CallOf cd 0x7bde82f2) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val, owner.val]) r ∧ r.wp (Reentered dispatch) fun
      | .returns out t => ∃ n, out = [n] ∧ Redeemed cd s (cd.toCall 4) (Address.ofWord (cd.toCall 36)) n t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[8]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := redeem (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) >>= fun x => pure [x.val]) (by
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address h.address]
      rfl)]
  exact redeem_result cd s _ _ asset owner own apart

private theorem codeBytes : ∀ b ∈ Verified.code, b < 256 := by decide +kernel

/-- The constructor returns the runtime with the two words after it and sets
    the cap. The other slots of a new account are zero, so it is `Sound`. -/
theorem runtime_create (cd : TxCall) (s : Own) (asset owner : Address) (limit : U256) (rest : List Nat)
    (free : callValue cd.toCall = 0) (live : cd.static = false) (fits : limit.val < 2^120) :
    let args := wordsBytes [asset.val, owner.val, limit.val] ++ rest
    let out := create Verified.code args cd s
    Runs cd s (Created.code ++ (Verified.code ++ args)) out ∧
    ∃ t, returnedBytes out = some (Verified.code ++ wordsBytes [asset.val, owner.val],t) ∧
      cap t = limit.val ∧ ∀ q, q ≠ 2 → t.slot q = s.slot q := by
  dsimp only
  refine ⟨Created.bytecode _ cd s,?_⟩
  have value (k : Nat → External.Entry) : (Core.callValue >>= k) cd s = k (callValue cd.toCall) cd s := by
    unfold Core.callValue; rfl
  have a (i : Nat) (h : i < 3) := wordAt_words rest [asset.val, owner.val, limit.val] i h
  have a0 : wordAt _ 0 = asset.val := (a 0 (by decide)).trans (address_mod asset)
  have a1 : wordAt _ 1 = owner.val := (a 1 (by decide)).trans (address_mod owner)
  have a2 : wordAt _ 2 = limit.val := (a 2 (by decide)).trans (word_mod limit)
  have la : asset.val ≤ 2^160-1 := Nat.le_of_lt_succ asset.bound
  have lo : owner.val ≤ 2^160-1 := Nat.le_of_lt_succ owner.bound
  have ll : limit.val ≤ 1329227995784915872903807060280344575 := Nat.le_of_lt_succ fits
  obtain ⟨t,set⟩ : ∃ t, t = s.sstore 2 (withField 0 (2^256 - 1 - (2^120-1)) (s.slot 2 % W) limit.val) := ⟨_,rfl⟩
  refine ⟨t,?_,?_,fun q ne => by simp only [set, ne, tx_frame]⟩
  · have eq : create Verified.code (wordsBytes [asset.val, owner.val, limit.val] ++ rest) cd s =
        deploy Verified.code [asset.val, owner.val] cd t := by
      simp only [create, Constructor.unpaid, value, free, decide_true, Tx.bind_apply, req_apply, ite_true, Run.bind,
        Constructor.addr, Constructor.word, codeArg, a0, a1, a2, la, lo, ll, address_same, construct, Vault.cap.set,
        tx_field, readSlot, sstore, write, live, Config.words, set]
      rfl
    rw [eq]
    exact returned_deploy codeBytes _ _ _
  · simp only [cap, set, ll, tx_frame]

/-! No other axiom in any of it. -/

/-- info: 'VaultSpec.locked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms locked

/-- info: 'VaultSpec.token_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms token_keeps

/-- info: 'VaultSpec.deposit_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deposit_result

/-- info: 'VaultSpec.redeem_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms redeem_result

/-- info: 'VaultSpec.distribute_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms distribute_result

/-- info: 'VaultSpec.deposit_price' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deposit_price

/-- info: 'VaultSpec.redeem_price' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms redeem_price

/-- info: 'VaultSpec.reward_price' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reward_price

/-- info: 'VaultSpec.round_trip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms round_trip

/-- info: 'VaultSpec.deposit_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deposit_sound

/-- info: 'VaultSpec.redeem_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms redeem_sound

/-- info: 'VaultSpec.reward_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reward_sound

/-- info: 'VaultSpec.fresh_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fresh_sound

/-- info: 'VaultSpec.deposit_paid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deposit_paid

/-- info: 'VaultSpec.redeem_paid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms redeem_paid

/-- info: 'VaultSpec.redeem_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms redeem_open

/-- info: 'VaultSpec.deposit_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deposit_open

/-- info: 'VaultSpec.distribute_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms distribute_open

/-- info: 'VaultSpec.owner_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owner_only

/-- info: 'VaultSpec.settings_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms settings_keep

/-- info: 'VaultSpec.runtime_deposit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_deposit

/-- info: 'VaultSpec.runtime_redeem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_redeem

/-- info: 'VaultSpec.runtime_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_create
end VaultSpec
