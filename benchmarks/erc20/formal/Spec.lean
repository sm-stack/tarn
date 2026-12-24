/- What the token promises, proved of Main.lean: how each call ends, what a
   call that returns has changed, and that the supply stays the sum of the
   balances. The sum is over any finite set of accounts with distinct slots
   that holds everyone the calls name, and not over all 2^160 addresses: of so
   many, some two share a slot if a hash of 256 bits behaves as a random one.
   Statements.lean carries it to the bytecode, since both speak of the same
   `dispatch`. The token calls nobody, so no theorem here assumes anything of
   other contracts. -/
import Statements
import Tarn.Tx.Rules
import Tarn.Tx.Frame

namespace TokenSpec
open Tarn hiding dispatch
open Tarn.Tx

/-! ### Words of the storage -/

def key (cd : TxCall) (account : Nat) : Nat := hashPair cd account 0
def balance (cd : TxCall) (s : Own) (account : Nat) : Nat := s.slot (key cd account) % W
def limitKey (cd : TxCall) (owner spender : Nat) : Nat := hashPair cd spender (hashPair cd owner 1)
def limit (cd : TxCall) (s : Own) (owner spender : Nat) : Nat := s.slot (limitKey cd owner spender) % W
def supply (s : Own) : Nat := s.slot Token.supply % W

/-- The accounts `hs` have balances in distinct slots, and none in that of the
    supply. The model leaves the hash open, so this says of it what Solidity's
    storage layout takes for granted of Keccak-256, for these accounts alone.
    No account is in `hs` twice, since its slot would be there twice. -/
structure ApartOn (cd : TxCall) (hs : List Nat) : Prop where
  bound : ∀ a ∈ hs, a < 2^160
  accounts : hs.Pairwise fun a b => key cd a ≠ key cd b
  supply : ∀ a ∈ hs, key cd a ≠ 2

/-- `k` is not the slot of the supply or of a balance of `hs`. -/
def Off (cd : TxCall) (hs : List Nat) (k : Nat) : Prop := k ≠ 2 ∧ ∀ a ∈ hs, k ≠ key cd a

/-- The account runs the proved code with its owner after it. -/
def Deployed (cd : TxCall) (owner : Address) : Prop :=
  cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ wordsBytes [owner.val]

/-- The supply is the sum of the balances of `hs`. -/
def BackedOn (cd : TxCall) (hs : List Nat) (s : Own) : Prop := supply s = (hs.map (balance cd s)).sum

private theorem ApartOn.ne {cd hs a b} (apart : ApartOn cd hs) (ha : a ∈ hs) (hb : b ∈ hs) (ne : a ≠ b) :
    key cd a ≠ key cd b := by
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

private theorem sum_same {f g : Nat → Nat} {hs : List Nat} (h : ∀ a ∈ hs, g a = f a) :
    (hs.map g).sum = (hs.map f).sum := congrArg List.sum (List.map_congr_left h)

/-- One account of `hs` has `d` more and the others what they had. -/
private theorem sum_add {cd : TxCall} {f g : Nat → Nat} {k d : Nat} : ∀ {hs : List Nat}, ApartOn cd hs → k ∈ hs →
    g k = f k + d → (∀ a ∈ hs, a ≠ k → g a = f a) → (hs.map g).sum = (hs.map f).sum + d
  | [], _, mem, _, _ => nomatch mem
  | c :: l, apart, mem, at_, rest => by
    obtain ⟨here,far⟩ := List.pairwise_cons.mp apart.accounts
    simp only [List.map_cons, List.sum_cons]
    by_cases e : c = k
    · subst e
      rw [at_, sum_same fun a m => rest a (List.mem_cons_of_mem _ m) fun e => here a m (by rw [e])]
      omega
    · have mem : k ∈ l := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      rw [rest c List.mem_cons_self e, sum_add ⟨fun a m => apart.bound a (List.mem_cons_of_mem _ m),far,
        fun a m => apart.supply a (List.mem_cons_of_mem _ m)⟩ mem at_ fun a m => rest a (List.mem_cons_of_mem _ m)]
      omega

/-- What one account has is part of the sum. -/
private theorem part_le {f : Nat → Nat} {k : Nat} : ∀ {hs : List Nat}, k ∈ hs → f k ≤ (hs.map f).sum
  | c :: l, mem => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := part_le (f := f) mem
      omega

/-- And so is what two of them have. -/
private theorem parts_le {f : Nat → Nat} {j k : Nat} (ne : j ≠ k) : ∀ {hs : List Nat}, j ∈ hs → k ∈ hs →
    f j + f k ≤ (hs.map f).sum
  | c :: l, hj, hk => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with ej | hj <;> rcases List.mem_cons.mp hk with ek | hk
    · exact absurd (ej.trans ek.symm) ne
    · have := part_le (f := f) hk
      rw [ej]
      omega
    · have := part_le (f := f) hj
      rw [ek]
      omega
    · have := parts_le (f := f) ne hj hk
      omega

/-! ### What a call changes -/

/-- `amount` went from `src` to `dst`, which may be the same account. Two
    slots are written and `others` has the rest, so every balance in another
    slot is as it was. -/
structure Moved (cd : TxCall) (s : Own) (src dst : Address) (amount : Nat) (t : Own) : Prop where
  covered : amount ≤ balance cd s src.val
  debited : src ≠ dst → balance cd t src.val = balance cd s src.val - amount
  credited : balance cd t dst.val = (if src = dst then balance cd s dst.val - amount else balance cd s dst.val) + amount
  others : ∀ k, k ≠ key cd src.val → k ≠ key cd dst.val → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Transfer.topic, src.val, dst.val], bytesOf 32 amount⟩]

/-- How a transfer of `amount` from `src` refuses, in the order of the checks. -/
def Refused (cd : TxCall) (s : Own) (src dst : Address) (amount : U256) (e : List Nat) : Prop :=
  if src = 0 then e = ERC20InvalidSender 0
  else if dst = 0 then e = ERC20InvalidReceiver 0
  else if balance cd s src.val < amount.val then
    e = ERC20InsufficientBalance src ⟨balance cd s src.val,Nat.mod_lt _ (by decide)⟩ amount
  else e = Surface.panicPayload 0x11 ∧ src ≠ dst ∧ W ≤ balance cd s dst.val + amount.val

private theorem move_wp (allowed : Allowed) (cd : TxCall) (s : Own) (src dst : Address) (amount : U256)
    (apart : src ≠ dst → key cd src.val ≠ key cd dst.val) {k : Unit → Tx (List Nat)} {post : Resolved → Prop}
    (halts : cd.static = true → post .halts) (reverts : ∀ e, Refused cd s src dst amount e → post (.reverts e))
    (goes : cd.static = false → ∀ t, src ≠ 0 → dst ≠ 0 → Moved cd s src dst amount.val t → Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((move src dst amount >>= k) cd s) post := by
  simp +contextual only [move, Token.balances.get, Token.balances.set, Transfer.emit, halts, tx_wp, tx_frame]
  have bound : balance cd s src.val < W := Nat.mod_lt _ (by decide)
  refine ⟨fun a => ⟨fun b => ⟨fun c => ⟨fun _ live => ⟨fun fits => ?_,fun over => ?_⟩,fun d => ?_⟩,fun c => ?_⟩,fun b => ?_⟩,
    fun a => ?_⟩
  · refine goes live _ a b ⟨c,fun ne => ?_,?_,fun q n m => ?_,by simp only [tx_frame]⟩
    · have far : ¬ hashPair cd src.val 0 = hashPair cd dst.val 0 := apart ne
      simp only [far, balance, key, tx_frame]
    · by_cases same : src = dst
      · subst same
        simp only [balance, key, tx_frame] at fits ⊢
        exact Nat.mod_eq_of_lt fits
      · have far : ¬ hashPair cd dst.val 0 = hashPair cd src.val 0 := (apart same).symm
        simp only [far, same, balance, key, tx_frame] at fits ⊢
        exact Nat.mod_eq_of_lt fits
    · unfold key at n m
      simp only [n, m, tx_frame]
  · refine reverts _ ?_
    have c : ¬ balance cd s src.val < amount.val := Nat.not_lt.mpr c
    simp only [Refused, a, b, c, ite_false]
    refine ⟨trivial,?_⟩
    split at over
    · rw [sub_mod_word] at over
      unfold balance key at bound c
      omega
    · exact ⟨fun e => ‹¬ _› (by rw [e]),over⟩
  · exact absurd c (Nat.not_le.mpr d)
  · refine reverts _ ?_
    have c : balance cd s src.val < amount.val := Nat.not_le.mp c
    simp only [Refused, a, b, c, ite_false, ite_true]
    rfl
  · refine reverts _ ?_
    simp only [Refused, a, Decidable.not_not.mp b, ite_false, ite_true]
  · refine reverts _ ?_
    simp only [Refused, Decidable.not_not.mp a, ite_true]

/-- `transfer` ends in one of these ways and no other, if the sender and the
    receiver do not share a slot. -/
theorem transfer_result (allowed : Allowed) (cd : TxCall) (s : Own) (dst : Address) (amount : U256)
    (apart : Address.ofWord cd.sender ≠ dst → key cd (Address.ofWord cd.sender).val ≠ key cd dst.val) :
    Run.wp allowed (transfer dst amount cd s) fun
      | .returns out t => out = [1] ∧ Moved cd s (Address.ofWord cd.sender) dst amount.val t
      | .reverts e => Refused cd s (Address.ofWord cd.sender) dst amount e
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  simp only [transfer, tx_wp]
  exact move_wp _ cd s _ _ _ apart id (fun _ h => h) fun _ _ _ _ h => ⟨rfl,h⟩

/-- The sum of the balances does not change, nor does the supply. -/
theorem moved_backed {cd hs s src dst amount t} (apart : ApartOn cd hs) (from_ : src.val ∈ hs) (to : dst.val ∈ hs)
    (h : Moved cd s src dst amount t) (backed : BackedOn cd hs s) : BackedOn cd hs t := by
  have same : supply t = supply s := by
    unfold supply
    rw [h.others _ (apart.supply _ from_).symm (apart.supply _ to).symm]
  unfold BackedOn at backed ⊢
  rw [same, backed]
  -- The balances once the amount left `src`, and before it is with `dst`.
  let mid := fun a => if a = src.val then balance cd s a - amount else balance cd s a
  have out : (hs.map (balance cd s)).sum = (hs.map mid).sum + amount :=
    sum_add apart from_ (by simp only [mid, ite_true]; exact (Nat.sub_add_cancel h.covered).symm)
      fun a _ ne => (ite_eq_right ne).symm
  have into : (hs.map (balance cd t)).sum = (hs.map mid).sum + amount := by
    refine sum_add apart to ?_ fun a mem ne => ?_
    · rw [h.credited]
      by_cases e : src = dst
      · simp only [mid, e, ite_true]
      · have e' : ¬ dst.val = src.val := fun v => e (by rw [← address_same src, ← v, address_same])
        simp only [mid, e, e', ite_false]
    · by_cases e : a = src.val
      · subst e
        simp only [mid, ite_true]
        exact h.debited fun e => ne (by rw [e])
      · simp only [mid, e, ite_false]
        exact congrArg (· % W) (h.others _ (apart.ne mem from_ e) (apart.ne mem to ne))
  rw [out, into]

/-- Where the books balance no transfer overflows, so the check that
    OpenZeppelin leaves out never decides. -/
theorem no_overflow {cd hs s src dst amount e} (from_ : src.val ∈ hs) (to : dst.val ∈ hs) (backed : BackedOn cd hs s)
    (h : Refused cd s src dst amount e) :
    (src = 0 ∧ e = ERC20InvalidSender 0) ∨ (dst = 0 ∧ e = ERC20InvalidReceiver 0) ∨
    ∃ b, b.val = balance cd s src.val ∧ b.val < amount.val ∧ e = ERC20InsufficientBalance src b amount := by
  unfold Refused at h
  by_cases a : src = 0
  · rw [ite_eq_left a] at h
    exact .inl ⟨a,h⟩
  rw [ite_eq_right a] at h
  by_cases b : dst = 0
  · rw [ite_eq_left b] at h
    exact .inr (.inl ⟨b,h⟩)
  rw [ite_eq_right b] at h
  by_cases c : balance cd s src.val < amount.val
  · rw [ite_eq_left c] at h
    exact .inr (.inr ⟨_,rfl,c,h⟩)
  · rw [ite_eq_right c] at h
    obtain ⟨_,ne,over⟩ := h
    have ne : src.val ≠ dst.val := fun e => ne (by rw [← address_same src, e, address_same])
    have parts := parts_le (f := balance cd s) ne from_ to
    have : supply s < W := Nat.mod_lt _ (by decide)
    unfold BackedOn at backed
    exfalso
    omega

/-! ### Allowances -/

/-- `t` is `s` with the allowance of `spender` set. -/
structure Approved (cd : TxCall) (s : Own) (owner spender : Address) (amount : Nat) (t : Own) : Prop where
  limit : limit cd t owner.val spender.val = amount
  others : ∀ k, k ≠ limitKey cd owner.val spender.val → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Approval.topic, owner.val, spender.val], bytesOf 32 amount⟩]

theorem approve_result (allowed : Allowed) (cd : TxCall) (s : Own) (spender : Address) (amount : U256) :
    Run.wp allowed (approve spender amount cd s) fun
      | .returns out t => out = [1] ∧ Approved cd s (Address.ofWord cd.sender) spender amount.val t
      | .reverts e => (cd.sender = 0 ∧ e = ERC20InvalidApprover 0) ∨ (spender = 0 ∧ e = ERC20InvalidSpender 0)
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  simp +contextual only [approve, Token.allowances.set, Approval.emit, tx_wp, tx_frame]
  have sender : Address.ofWord cd.sender = 0 → cd.sender = 0 := fun e => by
    rw [← address_val (sender_lt cd), e]; rfl
  refine ⟨fun _ => ⟨fun _ _ => ⟨?_,fun k ne => ?_,?_⟩,fun e => .inr (Decidable.not_not.mp e)⟩,
    fun e => .inl (sender (Decidable.not_not.mp e))⟩
  · simp only [limit, limitKey, address_val (sender_lt cd), tx_frame]
  · simp only [limitKey, address_val (sender_lt cd)] at ne
    simp only [ne, tx_frame]
  · simp only [address_val (sender_lt cd), tx_frame]

/-- What the allowance is after `transferFrom`: an infinite one stays. -/
def left (cd : TxCall) (s : Own) (src : Address) (amount : Nat) : Nat :=
  if limit cd s src.val cd.sender = W - 1 then W - 1 else limit cd s src.val cd.sender - amount

/-- `amount` went from `src` to `dst`, and out of the caller's allowance. -/
structure Spent (cd : TxCall) (s : Own) (src dst : Address) (amount : Nat) (t : Own) : Prop where
  allowed : amount ≤ limit cd s src.val cd.sender
  limit : limit cd t src.val cd.sender = left cd s src amount
  covered : amount ≤ balance cd s src.val
  debited : src ≠ dst → balance cd t src.val = balance cd s src.val - amount
  credited : balance cd t dst.val = (if src = dst then balance cd s dst.val - amount else balance cd s dst.val) + amount
  others : ∀ k, k ≠ limitKey cd src.val cd.sender → k ≠ key cd src.val → k ≠ key cd dst.val → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Transfer.topic, src.val, dst.val], bytesOf 32 amount⟩]

/-- How `transferFrom` refuses, in the order of the checks. -/
def RefusedSpend (cd : TxCall) (s : Own) (src dst : Address) (amount : U256) (e : List Nat) : Prop :=
  if limit cd s src.val cd.sender = W - 1 then Refused cd s src dst amount e
  else if limit cd s src.val cd.sender < amount.val then
    e = ERC20InsufficientAllowance (Address.ofWord cd.sender) ⟨limit cd s src.val cd.sender,Nat.mod_lt _ (by decide)⟩ amount
  else if src = 0 then e = ERC20InvalidApprover 0
  else if Address.ofWord cd.sender = 0 then e = ERC20InvalidSpender 0
  else Refused cd s src dst amount e

/-- `transferFrom` ends in one of these ways and no other, if the two balances
    and the allowance that it names are in slots of their own. -/
theorem transferFrom_result (allowed : Allowed) (cd : TxCall) (s : Own) (src dst : Address) (amount : U256)
    (apart : src ≠ dst → key cd src.val ≠ key cd dst.val)
    (offSrc : limitKey cd src.val cd.sender ≠ key cd src.val) (offDst : limitKey cd src.val cd.sender ≠ key cd dst.val) :
    Run.wp allowed (transferFrom src dst amount cd s) fun
      | .returns out t => out = [1] ∧ Spent cd s src dst amount.val t
      | .reverts e => RefusedSpend cd s src dst amount e
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  have top (h : limit cd s src.val cd.sender = W - 1) : amount.val ≤ limit cd s src.val cd.sender :=
    h ▸ Nat.le_pred_of_lt amount.bound
  simp +contextual only [transferFrom, Token.allowances.get, Token.allowances.set, INFINITE, tx_wp, tx_frame]
  refine ⟨fun finite => ?_,fun inf => ?_⟩
  · have max : ∀ x h, x = W - 1 → (⟨x,h⟩ : U256) = U256.max := by intro x h e; subst e; rfl
    have finite : ¬ limit cd s src.val cd.sender = W - 1 := fun e => finite (max _ _ e)
    refine ⟨fun enough => ⟨fun a => ⟨fun b => ⟨fun _ live => ?_,fun no => absurd enough (Nat.not_le.mpr no)⟩,fun b => ?_⟩,
      fun a => ?_⟩,fun short => ?_⟩
    · have enough : amount.val ≤ limit cd s src.val cd.sender := enough
      obtain ⟨m,eq⟩ : ∃ m, m = s.sstore (limitKey cd src.val cd.sender) (limit cd s src.val cd.sender - amount.val) := ⟨_,rfl⟩
      have same : ∀ k, k ≠ limitKey cd src.val cd.sender → m.slot k = s.slot k := fun k ne => by
        simp only [eq, ne, tx_frame]
      have heldSrc : balance cd m src.val = balance cd s src.val := congrArg (· % W) (same _ offSrc.symm)
      have heldDst : balance cd m dst.val = balance cd s dst.val := congrArg (· % W) (same _ offDst.symm)
      change Run.wp allowed ((move src dst amount >>= fun _ => pure [1]) cd
        (s.sstore (limitKey cd src.val cd.sender) (limit cd s src.val cd.sender - amount.val))) _
      rw [← eq]
      refine move_wp allowed cd m src dst amount apart (fun st => by rw [live] at st; cases st) (fun e h => ?_)
        fun _ t _ _ h => ⟨rfl,enough,?_,?_,fun ne => ?_,?_,fun k l n o => (h.others k n o).trans (same k l),?_⟩
      · unfold RefusedSpend
        simp only [finite, Nat.not_lt.mpr enough, a, b, ite_false]
        simpa only [Refused, heldSrc, heldDst] using h
      · refine (congrArg (· % W) (h.others _ offSrc offDst)).trans ?_
        simp only [left, finite, eq, ite_false, tx_frame]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.mod_lt _ (by decide)))
      · exact heldSrc ▸ h.covered
      · rw [h.debited ne, heldSrc]
      · rw [h.credited, heldDst]
      · rw [h.event, eq]; rfl
    · have enough : amount.val ≤ limit cd s src.val cd.sender := enough
      simp only [RefusedSpend, finite, Nat.not_lt.mpr enough, a, Decidable.not_not.mp b, ite_true, ite_false]
    · have enough : amount.val ≤ limit cd s src.val cd.sender := enough
      unfold RefusedSpend
      rw [ite_eq_right finite, ite_eq_right (Nat.not_lt.mpr enough), ite_eq_left (Decidable.not_not.mp a)]
    · simp only [RefusedSpend, finite, show limit cd s src.val cd.sender < amount.val from Nat.not_le.mp short,
        ite_true, ite_false]
      rfl
  · have inf : limit cd s src.val cd.sender = W - 1 := congrArg Word256.val (Decidable.not_not.mp inf)
    refine move_wp _ cd s _ _ _ apart id (fun e h => ?_) fun _ t _ _ h => ⟨rfl,top inf,?_,h.covered,h.debited,h.credited,
      fun k _ => h.others k,h.event⟩
    · simp only [RefusedSpend, inf, ite_true]; exact h
    · simp only [left, inf, ite_true]
      rw [← inf]
      exact congrArg (· % W) (h.others _ offSrc offDst)

theorem spent_backed {cd hs s src dst amount t} (apart : ApartOn cd hs) (from_ : src.val ∈ hs) (to : dst.val ∈ hs)
    (off : Off cd hs (limitKey cd src.val cd.sender)) (h : Spent cd s src dst amount t) (backed : BackedOn cd hs s) :
    BackedOn cd hs t := by
  -- The same transfer from the state with the allowance spent already.
  let m := s.sstore (limitKey cd src.val cd.sender) (t.slot (limitKey cd src.val cd.sender))
  have same : ∀ k, k ≠ limitKey cd src.val cd.sender → m.slot k = s.slot k := fun k ne => by
    simp only [m, ne, tx_frame]
  have held : ∀ x ∈ hs, balance cd m x = balance cd s x := fun x mem =>
    congrArg (· % W) (same _ (off.2 x mem).symm)
  refine moved_backed (s := m) apart from_ to ⟨held _ from_ ▸ h.covered,fun ne => by rw [h.debited ne, held _ from_],
    by rw [h.credited, held _ to],fun k n o => ?_,h.event⟩ ?_
  · by_cases e : k = limitKey cd src.val cd.sender
    · subst e; simp only [m, tx_frame]
    · rw [h.others k e n o, same k e]
  · unfold BackedOn at backed ⊢
    rw [sum_same held, ← backed]
    exact congrArg (· % W) (same _ off.1.symm)

/-- An approval names one slot, so it asks nothing of the accounts themselves. -/
theorem approved_backed {cd hs s owner spender amount t} (off : Off cd hs (limitKey cd owner.val spender.val))
    (h : Approved cd s owner spender amount t) (backed : BackedOn cd hs s) : BackedOn cd hs t := by
  unfold BackedOn at backed ⊢
  rw [show (hs.map (balance cd t)).sum = (hs.map (balance cd s)).sum from
    sum_same fun x mem => congrArg (· % W) (h.others _ (off.2 x mem).symm), ← backed]
  exact congrArg (· % W) (h.others _ off.1.symm)

/-! ### New tokens -/

/-- `t` is `s` with `amount` new tokens for `dst`. -/
structure Minted (cd : TxCall) (s : Own) (dst : Address) (amount : Nat) (t : Own) : Prop where
  supply : supply t = supply s + amount
  credited : balance cd t dst.val = balance cd s dst.val + amount
  others : ∀ k, k ≠ Token.supply → k ≠ key cd dst.val → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[Transfer.topic, 0, dst.val], bytesOf 32 amount⟩]

theorem minted_backed {cd hs s dst amount t} (apart : ApartOn cd hs) (to : dst.val ∈ hs)
    (h : Minted cd s dst amount t) (backed : BackedOn cd hs s) : BackedOn cd hs t := by
  unfold BackedOn at backed ⊢
  rw [h.supply, backed]
  exact (sum_add apart to h.credited fun a mem ne =>
    congrArg (· % W) (h.others _ (apart.supply a mem) (apart.ne mem to ne))).symm

private theorem issue_wp (allowed : Allowed) (cd : TxCall) (s : Own) (dst : Address) (amount : U256)
    (low : key cd dst.val ≠ 2) {k : Unit → Tx (List Nat)} {post : Resolved → Prop}
    (halts : cd.static = true → post .halts)
    (reverts : ∀ e, (dst = 0 ∧ e = ERC20InvalidReceiver 0) ∨
      (e = Surface.panicPayload 0x11 ∧ (W ≤ supply s + amount.val ∨ W ≤ balance cd s dst.val + amount.val)) → post (.reverts e))
    (goes : cd.static = false → ∀ t, dst ≠ 0 → Minted cd s dst amount.val t → Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((issue dst amount >>= k) cd s) post := by
  have low : ¬ hashPair cd dst.val 0 = 2 := low
  simp +contextual only [issue, Token.supply.get, Token.supply.set, Token.balances.get, Token.balances.set,
    Transfer.emit, low, halts, tx_wp, tx_frame]
  refine ⟨fun a => ⟨fun f1 live => ⟨fun f2 => goes live _ a ⟨?_,?_,fun q n o => ?_,?_⟩,
    fun over => reverts _ (.inr ⟨rfl,.inr over⟩)⟩,fun over => reverts _ (.inr ⟨rfl,.inl over⟩)⟩,
    fun a => reverts _ (.inl ⟨Decidable.not_not.mp a,rfl⟩)⟩
  · have low : ¬ 2 = hashPair cd dst.val 0 := Ne.symm low
    exact (congrArg (· % W) (by simp only [supply, low, tx_frame])).trans (Nat.mod_eq_of_lt f1)
  · simp only [balance, key, f2, tx_frame]
  · unfold key at o
    simp only [show ¬ q = 2 from n, o, tx_frame]
  · simp only [tx_frame]
    rfl

/-- Only the owner mints. -/
theorem mint_result (allowed : Allowed) (cd : TxCall) (s : Own) (dst owner : Address) (amount : U256)
    (low : key cd dst.val ≠ 2) (own : Deployed cd owner) :
    Run.wp allowed (mint dst amount cd s) fun
      | .returns out t => out = [] ∧ cd.sender = owner.val ∧ Minted cd s dst amount.val t
      | .reverts e => (cd.sender ≠ owner.val ∧ e = OwnableUnauthorizedAccount (Address.ofWord cd.sender)) ∨
          (dst = 0 ∧ e = ERC20InvalidReceiver 0) ∨
          (e = Surface.panicPayload 0x11 ∧ (W ≤ supply s + amount.val ∨ W ≤ balance cd s dst.val + amount.val))
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  simp only [mint, Config.owner, Run.wp_immutable own, tx_wp, tx_frame]
  refine ⟨fun who => issue_wp _ cd s _ _ low id (fun _ h => .inr h) fun _ _ _ h => ⟨rfl,?_,h⟩,fun who => .inl fun e => who ?_⟩
  · rw [← address_val (sender_lt cd), who]
  · rw [e, address_same]

/-! ### Of the deployed code -/

/-- What a call of a method has to look like: its selector, no ether and at
    least the words of its arguments. Bytes after them are allowed. -/
structure CallOf (cd : TxCall) (selector words : Nat) : Prop where
  selected : wshr 224 (cd.toCall 0) = selector
  free : callValue cd.toCall = 0
  size : 4 + 32 * words ≤ dataSize cd.toCall

/-- The code of the account, called with `transfer(address,uint256)`. -/
theorem runtime_transfer (cd : TxCall) (s : Own) (owner : Address) (own : Deployed cd owner)
    (h : CallOf cd 0xa9059cbb 2) (to : cd.toCall 4 < 2^160)
    (apart : Address.ofWord cd.sender ≠ Address.ofWord (cd.toCall 4) →
      key cd (Address.ofWord cd.sender).val ≠ key cd (Address.ofWord (cd.toCall 4)).val) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [owner.val]) r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [1] ∧
          Moved cd s (Address.ofWord cd.sender) (Address.ofWord (cd.toCall 4)) (cd.toCall 36) t
      | .reverts e => Refused cd s (Address.ofWord cd.sender) (Address.ofWord (cd.toCall 4)) (Word256.read cd.toCall 36) e
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[0]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := transfer (Address.ofWord (cd.toCall 4)) (Word256.read cd.toCall 36)) (by
      change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
      rw [External.checked_address to]
      rfl)]
  exact transfer_result _ cd s _ _ apart

/-- The code of the account, called with `transferFrom(address,address,uint256)`. -/
theorem runtime_transferFrom (cd : TxCall) (s : Own) (owner : Address) (own : Deployed cd owner)
    (h : CallOf cd 0x23b872dd 3) (from_ : cd.toCall 4 < 2^160) (to : cd.toCall 36 < 2^160)
    (apart : Address.ofWord (cd.toCall 4) ≠ Address.ofWord (cd.toCall 36) →
      key cd (Address.ofWord (cd.toCall 4)).val ≠ key cd (Address.ofWord (cd.toCall 36)).val)
    (offSrc : limitKey cd (Address.ofWord (cd.toCall 4)).val cd.sender ≠ key cd (Address.ofWord (cd.toCall 4)).val)
    (offDst : limitKey cd (Address.ofWord (cd.toCall 4)).val cd.sender ≠ key cd (Address.ofWord (cd.toCall 36)).val) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [owner.val]) r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [1] ∧
          Spent cd s (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36)) (cd.toCall 68) t
      | .reverts e =>
          RefusedSpend cd s (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36)) (Word256.read cd.toCall 68) e
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[1]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := transferFrom (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36)) (Word256.read cd.toCall 68)) (by
      change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
      rw [External.checked_address from_]
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address to]
      rfl)]
  exact transferFrom_result _ cd s _ _ _ apart offSrc offDst

/-- The code of the account, called with `approve(address,uint256)`. -/
theorem runtime_approve (cd : TxCall) (s : Own) (owner : Address) (own : Deployed cd owner)
    (h : CallOf cd 0x095ea7b3 2) (to : cd.toCall 4 < 2^160) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [owner.val]) r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [1] ∧
          Approved cd s (Address.ofWord cd.sender) (Address.ofWord (cd.toCall 4)) (cd.toCall 36) t
      | .reverts e => (cd.sender = 0 ∧ e = ERC20InvalidApprover 0) ∨
          (Address.ofWord (cd.toCall 4) = 0 ∧ e = ERC20InvalidSpender 0)
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[2]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := approve (Address.ofWord (cd.toCall 4)) (Word256.read cd.toCall 36)) (by
      change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
      rw [External.checked_address to]
      rfl)]
  exact approve_result _ cd s _ _

private theorem codeBytes : ∀ b ∈ Verified.code, b < 256 := by decide +kernel

/-- The constructor returns the runtime with the owner after it and gives the
    owner the first tokens, which are the supply of any accounts that it is
    one of. -/
theorem runtime_create (cd : TxCall) (s : Own) (owner : Address) (amount : U256) (rest : List Nat)
    (low : key cd owner.val ≠ 2)
    (free : callValue cd.toCall = 0) (live : cd.static = false) (someone : owner ≠ 0) (empty : ∀ k, s.slot k = 0) :
    let args := wordsBytes [owner.val, amount.val] ++ rest
    let out := create Verified.code args cd s
    Runs cd s (Created.code ++ (Verified.code ++ args)) out ∧
    ∃ t, returnedBytes out = some (Verified.code ++ wordsBytes [owner.val],t) ∧
      Minted cd s owner amount.val t ∧ supply t = amount.val ∧
      ∀ hs, ApartOn cd hs → owner.val ∈ hs → BackedOn cd hs t := by
  dsimp only
  refine ⟨Created.bytecode _ cd s,?_⟩
  have value (k : Nat → External.Entry) : (Core.callValue >>= k) cd s = k (callValue cd.toCall) cd s := by
    unfold Core.callValue; rfl
  have a (i : Nat) (h : i < 2) := wordAt_words rest [owner.val, amount.val] i h
  have a0 : wordAt _ 0 = owner.val := (a 0 (by decide)).trans (address_mod owner)
  have a1 : wordAt _ 1 = amount.val := (a 1 (by decide)).trans (word_mod amount)
  have lo : owner.val ≤ 2^160-1 := Nat.le_of_lt_succ owner.bound
  have none (k : Nat) : s.slot k % W = 0 := by rw [empty k]; rfl
  have ran : ∃ t, issue owner amount cd s = .pure () t ∧ Minted cd s owner amount.val t := by
    have w := issue_wp (fun _ _ _ => True) cd s owner amount low (k := fun _ => pure []) (post := fun
      | .returns _ t => Minted cd s owner amount.val t
      | _ => False) (fun st => by rw [live] at st; cases st) (fun e h => by
        have : amount.val < W := amount.bound
        rcases h with ⟨h,_⟩ | ⟨_,h | h⟩
        · exact someone h
        · unfold supply at h; rw [none] at h; omega
        · unfold balance at h; rw [none] at h; omega) fun _ t _ h => h
    have silent : (issue owner amount).Silent := by
      tx_silent [issue, Token.supply.set, Token.balances.set, Transfer.emit]
    have quiet := silent.asks cd s
    rw [Tx.bind_apply] at w
    cases h : issue owner amount cd s with
    | pure u t => rw [h] at w; exact ⟨t,rfl,w⟩
    | ask => rw [h] at quiet; exact quiet.1.elim
    | _ => rw [h] at w; exact w.elim
  obtain ⟨t,ran,made⟩ := ran
  have start : supply s = 0 := none 2
  refine ⟨t,?_,made,by rw [made.supply, start, Nat.zero_add],fun hs apart mem => minted_backed apart mem made ?_⟩
  · have eq : create Verified.code (wordsBytes [owner.val, amount.val] ++ rest) cd s =
        deploy Verified.code [owner.val] cd t := by
      simp only [create, Constructor.unpaid, value, free, decide_true, Tx.bind_apply, req_apply, ite_true, Run.bind,
        Constructor.addr, Constructor.word, codeArg, a0, a1, lo, address_same, construct, ran, Config.words]
      rfl
    rw [eq]
    exact returned_deploy codeBytes _ _ _
  · have zero : ∀ l : List Nat, (l.map (balance cd s)).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; exact none _
    exact start.trans (zero hs).symm

/-! ### That the hypotheses can hold

A hash that keeps small words apart, three accounts and a state in which all
that the theorems above ask of `transferFrom` holds at once. Account 3 spends
5 of the 40 that account 1 allows it, for account 2. -/

namespace Toy

/-- Two words of 32 bytes, the first below 1,024. Nothing hashes to 0, 1 or 2. -/
private def hash (bytes : List Nat) : Nat := 3 + beNat (bytes.take 32) 0 + 1024 * beNat (bytes.drop 32) 0

private def cd : TxCall where
  data _ := 0
  size := 100
  value := 0
  chain := {hash}
  caller := 3
  static := false
  self := 9
  blockCtx := ⟨0,0,0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩

private def accounts : List Nat := [1,2,3]

/-- The supply is 60: 10, 20 and 30. -/
private def state : Own where
  store := {
    slot := fun k => if k = 2 then 60 else if k = key cd 1 then 10 else if k = key cd 2 then 20
      else if k = key cd 3 then 30 else if k = limitKey cd 1 3 then 40 else 0
    temp := fun _ => 0
    balance := 0 }
  logs := []

private theorem apart : ApartOn cd accounts := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
private theorem off : Off cd accounts (limitKey cd 1 cd.sender) := by unfold Off; decide +kernel
private theorem backed : BackedOn cd accounts state := by unfold BackedOn; decide +kernel

/-- What `transferFrom_result` and `spent_backed` ask, all at once. -/
example : let src : Address := 1; let dst : Address := 2
    ApartOn cd accounts ∧ Off cd accounts (limitKey cd src.val cd.sender) ∧ BackedOn cd accounts state ∧
    src.val ∈ accounts ∧ dst.val ∈ accounts ∧ (src ≠ dst → key cd src.val ≠ key cd dst.val) ∧
    limitKey cd src.val cd.sender ≠ key cd src.val ∧ limitKey cd src.val cd.sender ≠ key cd dst.val :=
  ⟨apart,off,backed,by decide,by decide,fun _ => by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- And the call returns, so the conclusion is of a transfer that happens. -/
example : (match transferFrom 1 2 ⟨5,by decide⟩ cd state with
    | .pure out t => out == [1] && balance cd t 1 == 5 && balance cd t 2 == 25 && balance cd t 3 == 30 &&
        limit cd t 1 3 == 35 && supply t == 60
    | _ => false) = true := by decide +kernel

end Toy

/-! No other axiom in any of it. -/

/-- info: 'TokenSpec.transfer_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_result

/-- info: 'TokenSpec.transferFrom_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_result

/-- info: 'TokenSpec.approve_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms approve_result

/-- info: 'TokenSpec.mint_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mint_result

/-- info: 'TokenSpec.no_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_overflow

/-- info: 'TokenSpec.moved_backed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms moved_backed

/-- info: 'TokenSpec.spent_backed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spent_backed

/-- info: 'TokenSpec.approved_backed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms approved_backed

/-- info: 'TokenSpec.minted_backed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms minted_backed

/-- info: 'TokenSpec.runtime_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_transfer

/-- info: 'TokenSpec.runtime_transferFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_transferFrom

/-- info: 'TokenSpec.runtime_approve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_approve

/-- info: 'TokenSpec.runtime_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_create

end TokenSpec
