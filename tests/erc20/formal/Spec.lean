/- Functional claims about the source of Verified.bytecode. No global
   assumption on Keccak, the initial balances or the rest of storage. -/
import Statements
import Tarn.TxProto.Normalize

namespace TokenSpec
open Tarn hiding dispatch
open Tarn.TxProto

def key (cd : TxCall) (owner : Nat) := hashPair cd owner 2
def balance (cd : TxCall) (s : Own) (owner : Nat) := s.slot (key cd owner) % W

-- Both transfer selectors execute the same debit, reload, credit and event.
def debit (cd : TxCall) (s : Own) (src n : Nat) :=
  s.sstore (key cd src) (balance cd s src - n)

def moved (cd : TxCall) (s : Own) (src dst n : Nat) :=
  let d := debit cd s src n
  (d.sstore (key cd dst) (balance cd d dst + n)).emit
    ⟨[Transfer.topic, src, dst], bytesOf 32 n⟩

def CanMove (cd : TxCall) (s : Own) (src dst n : Nat) : Prop :=
  cd.static = false ∧ n ≤ balance cd s src ∧ balance cd (debit cd s src n) dst + n < W

def post (cd : TxCall) (s : Own) :=
  moved cd s cd.sender (cd.toCall 4) (cd.toCall 36)

def Enabled (cd : TxCall) (s : Own) : Prop :=
  dataSize cd.toCall = 68 ∧ cd.toCall 4 < 2^160 ∧ CanMove cd s cd.sender (cd.toCall 4) (cd.toCall 36)

def Succeeds (r : Run) : Prop := ∃ out s, r = .pure out s

private theorem size_apply (cd : TxCall) (s : Own) :
    (Core.callSize : Tx Nat) cd s = .pure (dataSize cd.toCall) s := by
  unfold Core.callSize
  rfl

private theorem sub_apply (cd : TxCall) (s : Own) (x y : U256) :
    (x - y : Tx U256) cd s =
      if x.val < y.val then .reverts (Surface.panicPayload 17)
      else .pure (Link.debit x y) s := by
  change (Surface.Checked.sub x y : Tx U256) cd s = _
  unfold Surface.Checked.sub
  change ((if x.val < y.val then throw (Surface.panicPayload 17) else
    pure (Surface.Checked.Operand.pack (wsub x.val y.val))) : Tx U256) cd s = _
  rw [Link.packSub]
  split <;> rfl

private theorem add_apply (cd : TxCall) (s : Own) (x y : U256) :
    (x + y : Tx U256) cd s =
      if x.val + y.val < W then .pure (Link.credit x y) s
      else .reverts (Surface.panicPayload 17) := by
  change (Surface.Checked.add x y : Tx U256) cd s = _
  unfold Surface.Checked.add
  change ((if (x.val + y.val) % W < x.val then throw (Surface.panicPayload 17) else
    pure (Surface.Checked.Operand.pack (wadd x.val y.val))) : Tx U256) cd s = _
  rw [Link.packAdd]
  have hx : x.val < W := x.bound
  have hy : y.val < W := y.bound
  by_cases ok : x.val + y.val < W
  · rw [Nat.mod_eq_of_lt ok, ite_eq_left ok, ite_eq_right (by omega)]
    rfl
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt ok), Nat.mod_eq_of_lt (by omega),
    ite_eq_right ok, ite_eq_left (by omega)]
  rfl

private theorem move_result (cd : TxCall) (s t : Own) (out : List Nat) (a b : Nat) (n : U256) :
    moveTokens a b n cd s = .pure out t ↔
      CanMove cd s a b n.val ∧ out = [1] ∧ t = moved cd s a b n.val := by
  simp only [moveTokens, Tx.bind_apply, Ledger.balances, mappingSlot, List.foldl,
    Run.bind, readSlot, sub_apply, sstore, CanMove]
  split
  · rename_i low
    simp only [Run.bind, reduceCtorEq, false_iff, key, balance]
    omega
  rename_i enough
  have funds := Nat.le_of_not_gt enough
  simp only [Run.bind, Tx.bind_apply, write, Link.debit, masked_debit funds]
  split
  · rename_i static
    simp only [Run.bind, reduceCtorEq, static, Bool.true_eq_false, false_and]
  rename_i nonstatic
  simp only [Run.bind, mappingSlot, List.foldl, readSlot, add_apply, Transfer, logWord, TxProto.emit, Tx.bind_apply,
    Bool.not_eq_true _ |>.mp nonstatic, true_and, balance, key, funds, debit]
  split
  · rename_i fits
    simp only [Run.bind, Tx.bind_apply, Tx.pure_apply, write, ite_eq_right nonstatic, Link.credit,
      Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (show n.val < W from n.bound), RunWith.pure.injEq, fits, true_and,
      moved, debit, balance, key]
    exact and_congr eq_comm eq_comm
  · rename_i fails
    simp only [Run.bind, reduceCtorEq, fails, false_and]

theorem transfer_result (cd : TxCall) (s t : Own) (out : List Nat) :
    transfer cd s = .pure out t ↔ Enabled cd s ∧ out = [1] ∧ t = post cd s := by
  simp only [transfer, Tx.bind_apply, size_apply, Run.bind, req_apply, decide_eq_true_eq, Enabled]
  split
  · rename_i size
    simp only [Run.bind, Tx.bind_apply, caller, word_apply, req_apply, decide_eq_true_eq, size, true_and]
    split
    · rename_i addr
      have canonical : cd.toCall 4 < 2^160 := by omega
      simp only [canonical, true_and, Run.bind, Tx.bind_apply, argument, move_result, post]
    · rename_i high
      have bad : ¬cd.toCall 4 < 2^160 := by omega
      simp only [Run.bind, reduceCtorEq, bad, false_and]
  · rename_i size
    simp only [Run.bind, reduceCtorEq, size, false_and]

theorem succeeds_iff (cd : TxCall) (s : Own) :
    Succeeds (transfer cd s) ↔ Enabled cd s := by
  constructor
  · rintro ⟨out, t, h⟩
    exact ((transfer_result cd s t out).mp h).1
  · intro h
    exact ⟨[1], post cd s, (transfer_result cd s _ _).mpr ⟨h, rfl, rfl⟩⟩

-- The supply cell must also be disjoint from these two locations. Pairwise
-- separation of the two hashes alone says nothing about the literal slot 0.
structure Separation (cd : TxCall) : Prop where
  pair : key cd cd.sender = key cd (cd.toCall 4) → cd.sender = cd.toCall 4
  source : Ledger.totalSupply ≠ key cd cd.sender
  target : Ledger.totalSupply ≠ key cd (cd.toCall 4)

def Conserved (cd : TxCall) (s t : Own) : Prop :=
    balance cd t cd.sender + balance cd t (cd.toCall 4) =
      balance cd s cd.sender + balance cd s (cd.toCall 4) ∧
    t.slot Ledger.totalSupply = s.slot Ledger.totalSupply ∧
    ∀ k, k ≠ key cd cd.sender → k ≠ key cd (cd.toCall 4) → t.slot k = s.slot k

private theorem move_conservation (cd : TxCall) (s : Own) (a b n : Nat)
    (h : CanMove cd s a b n) :
    let t := moved cd s a b n
    balance cd t a + balance cd t b = balance cd s a + balance cd s b ∧
    ∀ k, k ≠ key cd a → k ≠ key cd b → t.slot k = s.slot k := by
  obtain ⟨_, funds, fits⟩ := h
  constructor
  · have bound : balance cd s a < W := Nat.mod_lt _ (by decide)
    have small := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ n) bound)
    simp only [balance, debit, Own.slot, Own.sstore, put] at fits small funds
    by_cases same : key cd a = key cd b
    · simp only [balance, moved, debit, Own.slot, Own.emit, Own.sstore, put, ← same,
        ite_true, small, Nat.sub_add_cancel funds, Nat.mod_mod]
    · rw [ite_eq_right (Ne.symm same)] at fits
      simp only [balance, moved, debit, Own.slot, Own.emit, Own.sstore, put, ite_eq_right same,
        ite_eq_right (Ne.symm same), ite_true, small, Nat.mod_eq_of_lt fits]
      omega
  · intro k ha hb
    simp only [moved, debit, Own.emit, Own.slot, Own.sstore, put, ite_eq_right ha, ite_eq_right hb]

theorem conservation (cd : TxCall) (s t : Own) (out : List Nat)
    (_different : cd.sender ≠ cd.toCall 4) (safe : Separation cd)
    (ok : transfer cd s = .pure out t) : Conserved cd s t := by
  obtain ⟨⟨_, _, h⟩, _, rfl⟩ := (transfer_result cd s t out).mp ok
  obtain ⟨sum,other⟩ := move_conservation cd s _ _ _ h
  exact ⟨sum, other _ safe.source safe.target, other⟩

private theorem value_apply (cd : TxCall) (s : Own) :
    (Core.callValue : Tx Nat) cd s = .pure (callValue cd.toCall) s := by
  unfold Core.callValue
  rfl

theorem dispatched (cd : TxCall) (s : Own)
    (sel : wshr 224 (cd.toCall 0) = 0xa9059cbb) :
    dispatch cd s = if callValue cd.toCall = 0 then transfer cd s else .reverts [] := by
  simp only [dispatch, Tx.bind_apply, value_apply, Run.bind, req_apply, decide_eq_true_eq]
  split <;> simp only [Run.bind, Tx.bind_apply, word_apply, TxProto.selector, Tx.pure_apply,
    sel, Nat.reduceEqDiff, ite_false, ite_true]

theorem dispatch_succeeds (cd : TxCall) (s : Own) (sel : wshr 224 (cd.toCall 0) = 0xa9059cbb) :
    Succeeds (dispatch cd s) ↔ callValue cd.toCall = 0 ∧ Enabled cd s := by
  rw [dispatched cd s sel]
  split
  · simp only [succeeds_iff, ‹callValue cd.toCall = 0›, true_and]
  · simp [Succeeds, *]

theorem runtime_transfer (cd : TxCall) (s : Own) (sel : wshr 224 (cd.toCall 0) = 0xa9059cbb)
    (free : callValue cd.toCall = 0) (h : Enabled cd s) :
    Runs cd s Verified.code (.pure [1] (post cd s)) := by
  have r := Verified.bytecode cd s
  rw [dispatched cd s sel, ite_eq_left free,
    (transfer_result cd s _ _).mpr ⟨h, rfl, rfl⟩] at r
  exact r

theorem runtime_conservation (cd : TxCall) (s : Own)
    (sel : wshr 224 (cd.toCall 0) = 0xa9059cbb) (free : callValue cd.toCall = 0)
    (h : Enabled cd s) (different : cd.sender ≠ cd.toCall 4) (safe : Separation cd) :
    Runs cd s Verified.code (.pure [1] (post cd s)) ∧ Conserved cd s (post cd s) :=
  ⟨runtime_transfer cd s sel free h, conservation cd s _ [1] different safe
    ((transfer_result cd s _ _).mpr ⟨h, rfl, rfl⟩)⟩

-- Self-credit restores the original masked word even without any hash hypothesis.
theorem self_balance (cd : TxCall) (s t : Own) (out : List Nat)
    (same : cd.toCall 4 = cd.sender) (ok : transfer cd s = .pure out t) :
    balance cd t cd.sender = balance cd s cd.sender := by
  obtain ⟨⟨_, _, _, funds, _⟩, _, rfl⟩ := (transfer_result cd s t out).mp ok
  have bound : balance cd s cd.sender < W := Nat.mod_lt _ (by decide)
  have debit := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ (cd.toCall 36)) bound)
  simp only [balance, Own.slot] at debit funds
  simp only [balance, post, moved, TokenSpec.debit, same, Own.emit, Own.slot, Own.sstore, put,
    ite_true, debit, Nat.sub_add_cancel funds, Nat.mod_mod]

def limitKey (cd : TxCall) (owner spender : Nat) := hashPair cd spender (hashPair cd owner 3)

def approved (cd : TxCall) (s : Own) :=
  let spender := cd.toCall 4
  (s.sstore (limitKey cd cd.sender spender) (cd.toCall 36)).emit
    ⟨[Approval.topic, cd.sender, spender], bytesOf 32 (cd.toCall 36)⟩

def CanApprove (cd : TxCall) : Prop :=
  callValue cd.toCall = 0 ∧ dataSize cd.toCall = 68 ∧ cd.toCall 4 < 2^160 ∧ cd.static = false

private theorem approve_dispatch (cd : TxCall) (s : Own)
    (sel : wshr 224 (cd.toCall 0) = 0x095ea7b3) :
    dispatch cd s = if callValue cd.toCall = 0 then approve cd s else .reverts [] := by
  simp only [dispatch, Tx.bind_apply, value_apply, Run.bind, req_apply, decide_eq_true_eq]
  split <;> simp only [Run.bind, Tx.bind_apply, word_apply, TxProto.selector, Tx.pure_apply,
    sel, Nat.reduceEqDiff, ite_false, ite_true]

theorem approve_result (cd : TxCall) (s t : Own) (out : List Nat)
    (sel : wshr 224 (cd.toCall 0) = 0x095ea7b3) :
    dispatch cd s = .pure out t ↔ CanApprove cd ∧ out = [1] ∧ t = approved cd s := by
  rw [approve_dispatch cd s sel]
  unfold CanApprove
  split
  · rename_i free
    simp only [free, true_and, approve, Tx.bind_apply, size_apply, Run.bind, req_apply, decide_eq_true_eq]
    split
    · rename_i size
      simp only [Run.bind, Tx.bind_apply, caller, word_apply, req_apply, decide_eq_true_eq, size, true_and]
      split
      · rename_i addr
        have canonical : cd.toCall 4 < 2^160 := by omega
        simp only [canonical, true_and, Run.bind, Tx.bind_apply, argument, Ledger.allowances,
          mappingSlot, List.foldl, sstore, write, Approval, logWord, TxProto.emit]
        cases h : cd.static <;> simp only [Run.bind, Tx.bind_apply, write, Tx.pure_apply, h,
          Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, true_and,
          false_and, RunWith.pure.injEq, Nat.mod_eq_of_lt (cd.toCall.word_lt 36), approved, limitKey]
        exact and_congr eq_comm eq_comm
      · have bad : ¬cd.toCall 4 < 2^160 := by omega
        simp only [Run.bind, reduceCtorEq, bad, false_and]
    · rename_i size
      simp only [Run.bind, reduceCtorEq, size, false_and]
  · rename_i paid
    simp only [reduceCtorEq, paid, false_and]

theorem approve_succeeds (cd : TxCall) (s : Own) (sel : wshr 224 (cd.toCall 0) = 0x095ea7b3) :
    Succeeds (dispatch cd s) ↔ CanApprove cd := by
  simp only [Succeeds, approve_result cd s _ _ sel]
  exact ⟨fun ⟨_, _, h⟩ => h.1, fun h => ⟨_, _, h, rfl, rfl⟩⟩

theorem runtime_approve (cd : TxCall) (s : Own) (sel : wshr 224 (cd.toCall 0) = 0x095ea7b3)
    (h : CanApprove cd) :
    let t := approved cd s
    let k := limitKey cd cd.sender (cd.toCall 4)
    Runs cd s Verified.code (.pure [1] t) ∧ t.slot k = cd.toCall 36 ∧
    t.logs = s.logs ++ [⟨[Approval.topic, cd.sender, cd.toCall 4], bytesOf 32 (cd.toCall 36)⟩] ∧
    ∀ q, q ≠ k → t.slot q = s.slot q := by
  have r := Verified.bytecode cd s
  rw [(approve_result cd s _ _ sel).mpr ⟨h, rfl, rfl⟩] at r
  refine ⟨r, ?_, rfl, fun q ne => ?_⟩
  · simp only [approved, Own.slot, Own.sstore, Own.emit, put, ite_true]
  · exact ite_eq_right ne

-- Reverting outcomes carry no poststate. Expose the committed frame of a
-- terminal transaction to state the rollback property directly.
def committed (s : Own) : Run → Option Own
  | .pure _ t | .raw _ t => some t
  | .reverts _ | .halts => some s
  | .calls .. | .asks .. => none

def initialized (cd : TxCall) (s : Own) :=
  let n := cd.toCall 36
  let a := cd.toCall 4
  (((s.sstore Ledger.initialized 1).sstore Ledger.totalSupply n).sstore (key cd a) n).emit
    ⟨[Transfer.topic, 0, a], bytesOf 32 n⟩

structure InitCall (cd : TxCall) : Prop where
  selector : wshr 224 (cd.toCall 0) = 0xcd6dc687
  free : callValue cd.toCall = 0
  size : dataSize cd.toCall = 68
  canonical : cd.toCall 4 < 2^160

private theorem init_result (cd : TxCall) (s : Own) (h : InitCall cd) :
    dispatch cd s = if s.slot Ledger.initialized % W = 0 then
      (if cd.static then .halts else .pure [1] (initialized cd s)) else .reverts [] := by
  have addr : cd.toCall 4 ≤ 0xffffffffffffffffffffffffffffffffffffffff := by
    have := h.canonical
    omega
  simp only [dispatch, Tx.bind_apply, value_apply, Run.bind, req_apply, decide_eq_true_eq,
    h.free, word_apply, TxProto.selector, Tx.pure_apply, h.selector, ite_true]
  simp only [initToken, Tx.bind_apply, size_apply, Run.bind, req_apply, decide_eq_true_eq,
    h.size, word_apply, addr, ite_true, argument, sload]
  split
  · simp only [Run.bind, Tx.bind_apply, Ledger.balances, mappingSlot, List.foldl, sstore, write]
    cases hs : cd.static <;> simp only [Run.bind, Tx.bind_apply, write, Tx.pure_apply, hs,
      Bool.false_eq_true, ite_false, ite_true, Transfer, logWord, TxProto.emit, initialized, key,
      Nat.mod_eq_of_lt (cd.toCall.word_lt 36)]
  · rfl

theorem runtime_initialize (cd : TxCall) (s : Own) (h : InitCall cd) (live : cd.static = false)
    (fresh : s.slot Ledger.initialized % W = 0) (sep : Ledger.initialized ≠ key cd (cd.toCall 4)) :
    let t := initialized cd s
    Runs cd s Verified.code (.pure [1] t) ∧ t.slot Ledger.initialized = 1 ∧
    t.slot Ledger.totalSupply = cd.toCall 36 ∧ t.slot (key cd (cd.toCall 4)) = cd.toCall 36 ∧
    t.logs = s.logs ++ [⟨[Transfer.topic, 0, cd.toCall 4], bytesOf 32 (cd.toCall 36)⟩] ∧
    ∀ q, q ≠ Ledger.initialized → q ≠ Ledger.totalSupply → q ≠ key cd (cd.toCall 4) →
      t.slot q = s.slot q := by
  have r := Verified.bytecode cd s
  rw [init_result cd s h, ite_eq_left fresh, live, ite_eq_right (by decide)] at r
  refine ⟨r, ?_, ?_, ?_, rfl, fun q ha hb hc => ?_⟩
  all_goals simp only [initialized, Own.slot, Own.sstore, Own.emit, put, ite_true, ite_eq_right sep,
    ite_eq_right (show Ledger.initialized ≠ Ledger.totalSupply by decide)]
  · split <;> rfl
  · rw [ite_eq_right hc, ite_eq_right hb, ite_eq_right ha]

theorem runtime_reinitialize (cd : TxCall) (s : Own) (h : InitCall cd)
    (used : s.slot Ledger.initialized = 1) :
    Runs cd s Verified.code (.reverts []) ∧ committed s (dispatch cd s) = some s := by
  have r := Verified.bytecode cd s
  have eq := init_result cd s h
  rw [used, ite_eq_right (by decide)] at eq
  rw [eq] at r ⊢
  exact ⟨r, rfl⟩

-- The second call may have a different caller, owner and amount.
theorem runtime_init_twice (first second : TxCall) (s : Own)
    (h : InitCall first) (h' : InitCall second) (live : first.static = false)
    (fresh : s.slot Ledger.initialized % W = 0)
    (sep : Ledger.initialized ≠ key first (first.toCall 4)) :
    let t := initialized first s
    Runs first s Verified.code (.pure [1] t) ∧ Runs second t Verified.code (.reverts []) ∧
    committed t (dispatch second t) = some t := by
  have mint := runtime_initialize first s h live fresh sep
  exact ⟨mint.1, runtime_reinitialize second _ h' mint.2.1⟩

structure SpendCall (cd : TxCall) : Prop where
  selector : wshr 224 (cd.toCall 0) = 0x23b872dd
  free : callValue cd.toCall = 0
  size : dataSize cd.toCall = 100
  owner : cd.toCall 4 < 2^160
  recipient : cd.toCall 36 < 2^160
  live : cd.static = false

def spendKey (cd : TxCall) := limitKey cd (cd.toCall 4) cd.sender
def limit (cd : TxCall) (s : Own) := s.slot (spendKey cd) % W

def reserved (cd : TxCall) (s : Own) :=
  if limit cd s = W - 1 then s else s.sstore (spendKey cd) (limit cd s - cd.toCall 68)

def spent (cd : TxCall) (s : Own) :=
  moved cd (reserved cd s) (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)

-- The exact guard uses the post-allowance state. This equality needs no
-- non-collision assumption, even for an arbitrary chain hash function.
def CanSpend (cd : TxCall) (s : Own) : Prop :=
  cd.toCall 68 ≤ limit cd s ∧
    CanMove cd (reserved cd s) (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)

theorem spend_result (cd : TxCall) (s t : Own) (out : List Nat) (h : SpendCall cd) :
    dispatch cd s = .pure out t ↔ CanSpend cd s ∧ out = [1] ∧ t = spent cd s := by
  have addr : cd.toCall 4 ≤ 0xffffffffffffffffffffffffffffffffffffffff := by
    have := h.owner
    omega
  have dest : cd.toCall 36 ≤ 0xffffffffffffffffffffffffffffffffffffffff := by
    have := h.recipient
    omega
  simp only [dispatch, Tx.bind_apply, value_apply, Run.bind, req_apply, decide_eq_true_eq,
    h.free, word_apply, TxProto.selector, Tx.pure_apply, h.selector, ite_true, Nat.reduceEqDiff, ite_false]
  simp only [transferFrom, Tx.bind_apply, size_apply, Run.bind, req_apply, decide_eq_true_eq,
    h.size, caller, word_apply, addr, dest, ite_true, argument, Ledger.allowances, mappingSlot,
    List.foldl, readSlot, show U256.max.val = W - 1 from rfl]
  unfold CanSpend spent reserved limit spendKey limitKey
  split
  · rename_i inf
    have enough := Nat.le_pred_of_lt (show cd.toCall 68 < W from cd.toCall.word_lt 68)
    simp only [inf, show cd.toCall 68 ≤ W - 1 from enough, true_and, move_result]
  · simp only [Tx.bind_apply, sub_apply]
    split
    · rename_i low
      simp only [Run.bind, reduceCtorEq, Nat.not_le.mpr low, false_and]
    · rename_i ge
      have enough := Nat.le_of_not_gt ge
      simp only [Run.bind, Tx.bind_apply, sstore, write, h.live, Bool.false_eq_true, ite_false,
        Link.debit, masked_debit enough, enough, true_and, move_result]

structure SpendSeparation (cd : TxCall) : Prop where
  source : spendKey cd ≠ key cd (cd.toCall 4)
  target : spendKey cd ≠ key cd (cd.toCall 36)
  supply : Ledger.totalSupply ≠ spendKey cd
  supplySrc : Ledger.totalSupply ≠ key cd (cd.toCall 4)
  supplyDst : Ledger.totalSupply ≠ key cd (cd.toCall 36)

structure SpendEffects (cd : TxCall) (s t : Own) : Prop where
  conserved : balance cd t (cd.toCall 4) + balance cd t (cd.toCall 36) =
    balance cd s (cd.toCall 4) + balance cd s (cd.toCall 36)
  supply : t.slot Ledger.totalSupply = s.slot Ledger.totalSupply
  event : t.logs = s.logs ++ [⟨[Transfer.topic, cd.toCall 4, cd.toCall 36], bytesOf 32 (cd.toCall 68)⟩]
  other : ∀ q, q ≠ spendKey cd → q ≠ key cd (cd.toCall 4) → q ≠ key cd (cd.toCall 36) →
    t.slot q = s.slot q

private theorem runtime_spend (cd : TxCall) (s : Own) (h : SpendCall cd)
    (safe : SpendSeparation cd) (ok : CanSpend cd s) :
    let t := spent cd s
    Runs cd s Verified.code (.pure [1] t) ∧ SpendEffects cd s t ∧
    t.slot (spendKey cd) = (reserved cd s).slot (spendKey cd) := by
  have r := Verified.bytecode cd s
  rw [(spend_result cd s _ _ h).mpr ⟨ok, rfl, rfl⟩] at r
  obtain ⟨sum,rest⟩ := move_conservation cd _ _ _ _ ok.2
  have keep (q : Nat) (ne : q ≠ spendKey cd) : (reserved cd s).slot q = s.slot q := by
    unfold reserved
    split
    · rfl
    · exact ite_eq_right ne
  refine ⟨r, ⟨sum.trans ?_, (rest _ safe.supplySrc safe.supplyDst).trans (keep _ safe.supply),
    ?_, fun q hk ha hb => (rest q ha hb).trans (keep _ hk)⟩, rest _ safe.source safe.target⟩
  · unfold balance
    rw [keep _ (Ne.symm safe.source), keep _ (Ne.symm safe.target)]
  · unfold spent moved debit reserved
    split <;> rfl

theorem runtime_transferFrom_finite (cd : TxCall) (s : Own) (h : SpendCall cd)
    (safe : SpendSeparation cd) (ok : CanSpend cd s) (finite : limit cd s ≠ W - 1) :
    let t := spent cd s
    Runs cd s Verified.code (.pure [1] t) ∧ SpendEffects cd s t ∧
    t.slot (spendKey cd) = limit cd s - cd.toCall 68 := by
  obtain ⟨r, effects, slot⟩ := runtime_spend cd s h safe ok
  refine ⟨r, effects, slot.trans ?_⟩
  simp only [reserved, ite_eq_right finite, Own.slot, Own.sstore, put, ite_true]

theorem runtime_transferFrom_infinite (cd : TxCall) (s : Own) (h : SpendCall cd)
    (safe : SpendSeparation cd) (ok : CanSpend cd s) (inf : limit cd s = 2^256 - 1) :
    let t := spent cd s
    Runs cd s Verified.code (.pure [1] t) ∧ SpendEffects cd s t ∧
    t.slot (spendKey cd) = s.slot (spendKey cd) := by
  obtain ⟨r, effects, slot⟩ := runtime_spend cd s h safe ok
  exact ⟨r, effects, slot.trans (by rw [reserved, ite_eq_left (show limit cd s = W - 1 from inf)])⟩

#print axioms approve_result
#print axioms approve_succeeds
#print axioms runtime_approve
#print axioms runtime_initialize
#print axioms runtime_reinitialize
#print axioms runtime_init_twice
#print axioms spend_result
#print axioms runtime_transferFrom_finite
#print axioms runtime_transferFrom_infinite
#print axioms transfer_result
#print axioms conservation
#print axioms succeeds_iff
#print axioms dispatched
#print axioms dispatch_succeeds
#print axioms runtime_transfer
#print axioms runtime_conservation
#print axioms self_balance
end TokenSpec
