/- Functional claims about the source of Verified.bytecode. No global
   assumption on Keccak, the initial balances or the rest of storage. -/
import Statements
import Tarn.Tx.Cases

namespace TokenSpec
open Tarn hiding dispatch
open Tarn.Tx

theorem nameEncoding : (wordsBytes (abiString! "Reference")).map Nat.toUInt8 =
    (SolidityABI.encodeTuple [.string] [.bytes "Reference".toUTF8]).data.toList := by decide +kernel

theorem symbolEncoding : (wordsBytes (abiString! "REF")).map Nat.toUInt8 =
    (SolidityABI.encodeTuple [.string] [.bytes "REF".toUTF8]).data.toList := by decide +kernel

def ReadOnly {α : Type} (v : View α) (cd : TxCall) (pre : Own) :=
  (∃ a, v.toTx cd pre = .pure a pre) ∨ (∃ data, v.toTx cd pre = .reverts data)

theorem views (cd : TxCall) (pre : Own) (a b : Address) :
    ReadOnly name cd pre ∧ ReadOnly symbol cd pre ∧ ReadOnly decimals cd pre ∧
    ReadOnly totalSupply cd pre ∧ ReadOnly (balanceOf a) cd pre ∧ ReadOnly (allowance a b) cd pre :=
  ⟨View.preserves _ _ _, View.preserves _ _ _, View.preserves _ _ _,
   View.preserves _ _ _, View.preserves _ _ _, View.preserves _ _ _⟩

private theorem checked_debit {a b : Nat} (h : b ≤ a % W) :
    wsub (a % W) b = a % W - b := by
  unfold wsub
  rw [Nat.add_comm]
  exact masked_debit h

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
  68 ≤ dataSize cd.toCall ∧ cd.toCall 4 < 2^160 ∧ CanMove cd s cd.sender (cd.toCall 4) (cd.toCall 36)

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

private theorem move_result (cd : TxCall) (s t : Own) (out : List Nat) (a b : Address) (n : U256) :
    moveTokens a b n cd s = .pure out t ↔
      CanMove cd s a.val b.val n.val ∧ out = [1] ∧ t = moved cd s a.val b.val n.val := by
  simp only [moveTokens, Ledger.balances.get, Ledger.balances.set, View.lift_eq, View.bind_eq,
    View.map_eq, View.slot_eq, Tx.bind_apply, mappingSlot, List.foldl,
    Run.bind, readSlot, sub_apply, sstore, CanMove]
  split
  · rename_i low
    simp only [Run.bind, reduceCtorEq, false_iff, key, balance]
    omega
  rename_i enough
  have funds := Nat.le_of_not_gt enough
  simp only [Run.bind, Tx.bind_apply, mappingSlot, List.foldl, write, Link.debit, checked_debit funds]
  split
  · rename_i static
    simp only [Run.bind, reduceCtorEq, static, Bool.true_eq_false, false_and]
  rename_i nonstatic
  simp only [Run.bind, mappingSlot, List.foldl, readSlot, add_apply, Transfer.emit, logWords, wordsBytes, List.append_nil, Tx.emit, Tx.bind_apply,
    Bool.not_eq_true _ |>.mp nonstatic, true_and, balance, key, funds, debit]
  split
  · rename_i fits
    simp only [Run.bind, Tx.bind_apply, Tx.pure_apply, mappingSlot, List.foldl, write, ite_eq_right nonstatic, Link.credit,
      Nat.mod_eq_of_lt fits, RunWith.pure.injEq, fits, true_and,
      moved, debit, balance, key]
    exact and_congr eq_comm eq_comm
  · rename_i fails
    simp only [Run.bind, reduceCtorEq, fails, false_and]

private theorem addr_val {x : Nat} (h : x < 2^160) : (Address.ofWord x).val = x :=
  and_mask 160 x h

-- Project the decoded transfer action for the source-only claims.
def transferAction (cd : TxCall) (s : Own) : Run :=
  if 68 ≤ dataSize cd.toCall ∧ cd.toCall 4 < 2^160 then
    transfer (Address.ofWord (cd.toCall 4)) (Word256.read cd.toCall 36) cd s
  else .reverts []

theorem transfer_result (cd : TxCall) (s t : Own) (out : List Nat) :
    transferAction cd s = .pure out t ↔ Enabled cd s ∧ out = [1] ∧ t = post cd s := by
  unfold transferAction Enabled
  split
  · rename_i h
    simp only [transfer, Tx.bind_apply, caller, Run.bind, move_result, post,
      addr_val h.2, addr_val (sender_lt cd), Word256.read, h.1, h.2, true_and]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun e => h ⟨e.1.1,e.1.2.1⟩

theorem succeeds_iff (cd : TxCall) (s : Own) :
    Succeeds (transferAction cd s) ↔ Enabled cd s := by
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
    (ok : transferAction cd s = .pure out t) : Conserved cd s t := by
  obtain ⟨⟨_, _, h⟩, _, rfl⟩ := (transfer_result cd s t out).mp ok
  obtain ⟨sum,other⟩ := move_conservation cd s _ _ _ h
  exact ⟨sum, other _ safe.source safe.target, other⟩

/-- A call of `totalSupply()` in Solidity's encoding returns the stored word
    and leaves the frame alone. -/
theorem totalSupply_encoded (cd : TxCall) (s : Own) (free : cd.value = 0) (allowed : Allowed) :
    ∃ r, Runs (External.input dispatch.methods[1] [] cd) s Verified.code r ∧
      r.wp allowed (· = .returns [s.slot Ledger.totalSupply % W] s) :=
  External.encodedCall_wp dispatch.distinct (List.getElem_mem _) (by decide +kernel) cd s (.inr free)
    (Verified.bytecode _ s) rfl

-- The table is fixed, but calldata (including trailing bytes) is arbitrary.
private theorem selected (cd : TxCall) (ms : List External.Method) (m : External.Method)
    (d : ABI.Distinct ms) (mem : m ∈ ms) (sel : Prelude.selector cd.toCall = m.selector.toNat) :
    ABI.selectMethod cd.toCall (ABI.paidArm cd.toCall) (.error []) ms = ABI.paidArm cd.toCall m := by
  induction ms with
  | nil => cases mem
  | cons a ms ih =>
    obtain ⟨diff,rest⟩ := List.pairwise_cons.mp d
    rw [ABI.selectMethod,sel]
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [weq]
    · have ne : m.selector.toNat ≠ a.selector.toNat :=
        fun e => diff m mem (BitVec.eq_of_toNat_eq e.symm)
      simp [weq,ne,ih rest mem]

private theorem twoArgs (cd : TxCall) (s : Own) (f : Address → U256 → External.Entry)
    (selector : BitVec 32)
    (mem : External.method selector false [.addr,.word] (fun x => f x.1 x.2.1) ∈ dispatch.methods)
    (sel : Prelude.selector cd.toCall = selector.toNat) :
    dispatch cd s = if callValue cd.toCall = 0 then
      if 68 ≤ dataSize cd.toCall ∧ cd.toCall 4 < 2^160 then
        f (Address.ofWord (cd.toCall 4)) (Word256.read cd.toCall 36) cd s else .reverts []
      else .reverts [] := by
  simp only [dispatch, External.dispatch, ABI.dispatch]
  by_cases h : 4 ≤ dataSize cd.toCall
  · rw [ite_eq_left h,selected cd _ _ dispatch.distinct mem sel]
    change External.run (if false || callValue cd.toCall == 0 then
      (if wlt (dataSize cd.toCall) 68 ≠ 0 then .error [] else
       (Prelude.checkedAddress (cd.toCall 4)).bind fun x =>
         .ok (f (Address.ofWord x) (Word256.read cd.toCall 36))) else .error []) cd s = _
    simp only [Prelude.checkedAddress,Prelude.checkedWord,show 1 <<< 160 = (2^160 : Nat) by decide,
      wlt,Bool.false_or,beq_iff_eq]
    by_cases hv : callValue cd.toCall = 0 <;> by_cases hn : dataSize cd.toCall < 68 <;>
      by_cases ha : cd.toCall 4 < 2^160 <;> simp [hv,hn,ha, ← Nat.not_lt] <;> rfl
  · rw [ite_eq_right h,ite_eq_right (show ¬(68 ≤ dataSize cd.toCall ∧ cd.toCall 4 < 2^160) from fun e => h (by omega))]
    split <;> rfl

theorem dispatched (cd : TxCall) (s : Own)
    (sel : wshr 224 (cd.toCall 0) = 0xa9059cbb) :
    dispatch cd s = if callValue cd.toCall = 0 then transferAction cd s else .reverts [] := by
  exact twoArgs cd s transfer 0xa9059cbb (show dispatch.methods[4] ∈ dispatch.methods from List.getElem_mem _) sel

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
    (same : cd.toCall 4 = cd.sender) (ok : transferAction cd s = .pure out t) :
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
  callValue cd.toCall = 0 ∧ 68 ≤ dataSize cd.toCall ∧ cd.toCall 4 < 2^160 ∧ cd.static = false

theorem approve_result (cd : TxCall) (s t : Own) (out : List Nat)
    (sel : wshr 224 (cd.toCall 0) = 0x095ea7b3) :
    dispatch cd s = .pure out t ↔ CanApprove cd ∧ out = [1] ∧ t = approved cd s := by
  rw [twoArgs cd s approve 0x095ea7b3 (show dispatch.methods[5] ∈ dispatch.methods from List.getElem_mem _) sel]
  unfold CanApprove
  split
  · rename_i free
    split
    · rename_i h
      simp only [free,h.1,h.2,true_and,approve,Tx.bind_apply,Run.bind,caller,Ledger.allowances.set,
        mappingSlot,List.foldl,sstore,write,Approval.emit,logWords,wordsBytes,List.append_nil,Tx.emit,
        addr_val h.2,addr_val (sender_lt cd),Word256.read]
      cases hs : cd.static <;> simp only [Run.bind,Tx.bind_apply,write,Tx.pure_apply,hs,
        Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,true_and,
        false_and,RunWith.pure.injEq,approved,limitKey]
      exact and_congr eq_comm eq_comm
    · rename_i h
      exact iff_of_false (by simp) (fun e => h ⟨e.1.2.1,e.1.2.2.1⟩)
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
  | .destroys .. | .ask .. => none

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
    dispatch cd s = if s.slot Ledger.initialized % W = 1 then .reverts []
      else if cd.static then .halts else .pure [1] (initialized cd s) := by
  rw [twoArgs cd s initToken 0xcd6dc687 (show dispatch.methods[0] ∈ dispatch.methods from List.getElem_mem _) h.selector,
    ite_eq_left h.free,ite_eq_left ⟨Nat.le_of_eq h.size.symm,h.canonical⟩]
  simp only [initToken, Ledger.initialized.get, Ledger.initialized.set, Ledger.balances.set,
    Ledger.totalSupply.set, View.lift_eq,View.bind_eq,View.slot_eq,View.pure_eq,Tx.bind_apply,
    readSlot,Run.bind,Tx.pure_apply,req_apply,Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases used : s.slot Ledger.initialized % W = 1 <;> cases hs : cd.static
  all_goals
    simp only [used, hs, not_true_eq_false, not_false_eq_true, Run.bind, Tx.bind_apply, mappingSlot,List.foldl,sstore,write,Tx.pure_apply,
      Bool.false_eq_true,ite_false,ite_true,Transfer.emit,logWords,wordsBytes,List.append_nil,
      Tx.emit,initialized,key,addr_val h.canonical,Word256.read,boolWord]
    <;> rfl

theorem runtime_initialize (cd : TxCall) (s : Own) (h : InitCall cd) (live : cd.static = false)
    (fresh : s.slot Ledger.initialized % W = 0) (sep : Ledger.initialized ≠ key cd (cd.toCall 4)) :
    let t := initialized cd s
    Runs cd s Verified.code (.pure [1] t) ∧ t.slot Ledger.initialized = 1 ∧
    t.slot Ledger.totalSupply = cd.toCall 36 ∧ t.slot (key cd (cd.toCall 4)) = cd.toCall 36 ∧
    t.logs = s.logs ++ [⟨[Transfer.topic, 0, cd.toCall 4], bytesOf 32 (cd.toCall 36)⟩] ∧
    ∀ q, q ≠ Ledger.initialized → q ≠ Ledger.totalSupply → q ≠ key cd (cd.toCall 4) →
      t.slot q = s.slot q := by
  have r := Verified.bytecode cd s
  rw [init_result cd s h, fresh,ite_eq_right (by decide), live, ite_eq_right (by decide)] at r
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
  rw [used, ite_eq_left (by decide)] at eq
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
  have hit := ABI.paid_hit (α := External.Entry) (.error []) (cd := cd.toCall)
    dispatch.distinct (show dispatch.methods[6] ∈ dispatch.methods from List.getElem_mem _)
    h.selector (.inr h.free) (show 100 ≤ dataSize cd.toCall from Nat.le_of_eq h.size.symm)
    (by change ∀ b ∈ ([] : List Nat), b = 0; simp)
  unfold dispatch External.dispatch
  rw [hit]
  change External.run ((Prelude.checkedAddress (cd.toCall 4)).bind fun x =>
    (Prelude.checkedAddress (cd.toCall 36)).bind fun y =>
      .ok (transferFrom (Address.ofWord x) (Address.ofWord y) (Word256.read cd.toCall 68))) cd s = _ ↔ _
  have ok (x : Nat) (hx : x < 2^160) : Prelude.checkedAddress x = .ok x := by
    simp [Prelude.checkedAddress,Prelude.checkedWord,wlt,show 1 <<< 160 = (2^160 : Nat) by decide,hx]
  rw [ok _ h.owner,ok _ h.recipient]
  change transferFrom (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36)) (Word256.read cd.toCall 68) cd s = _ ↔ _
  simp only [transferFrom,Tx.bind_apply,Run.bind,caller,Ledger.allowances.get,Ledger.allowances.set,
    View.lift_eq,View.bind_eq,View.map_eq,View.slot_eq,mappingSlot,List.foldl,readSlot,
    addr_val h.owner,addr_val (sender_lt cd),Word256.read,
    show U256.max.val = W - 1 from rfl]
  unfold CanSpend spent reserved limit spendKey limitKey
  split
  · rename_i inf
    have enough := Nat.le_pred_of_lt (show cd.toCall 68 < W from cd.toCall.word_lt 68)
    simp only [inf, show cd.toCall 68 ≤ W - 1 from enough, true_and, move_result,addr_val h.owner,addr_val h.recipient]
  · simp only [Tx.bind_apply, sub_apply]
    split
    · rename_i low
      simp only [Run.bind, reduceCtorEq, Nat.not_le.mpr low, false_and]
    · rename_i ge
      have enough := Nat.le_of_not_gt ge
      simp only [Run.bind, Tx.bind_apply, mappingSlot,List.foldl,sstore, write, h.live, Bool.false_eq_true, ite_false,
        Link.debit, checked_debit enough, enough, true_and, move_result,addr_val h.owner,addr_val h.recipient]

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

/-! Creation. Arguments are any bytes after the runtime, read as two words. -/

def minted (cd : TxCall) (s : Own) (owner amount : Nat) :=
  (((s.sstore Ledger.initialized 1).sstore Ledger.totalSupply amount).sstore (key cd owner) amount).emit
    ⟨[Transfer.topic, 0, owner], bytesOf 32 amount⟩

theorem create_result (image args : List Nat) (cd : TxCall) (s : Own) :
    create image args cd s =
      if callValue cd.toCall = 0 ∧ wordAt args 0 < 2^160 then
        if cd.static then .halts
        else deploy image [] cd (minted cd s (wordAt args 0) (wordAt args 1))
      else .reverts [] := by
  have value (k : Nat → External.Entry) : (Core.callValue >>= k) cd s = k (callValue cd.toCall) cd s := by
    unfold Core.callValue; rfl
  simp only [create, Constructor.unpaid, value]
  by_cases free : callValue cd.toCall = 0
  case neg => simp only [free, decide_false, Tx.bind_apply, req_apply, Bool.false_eq_true, ite_false, false_and, Run.bind]
  by_cases ok : wordAt args 0 < 2^160
  · have le : wordAt args 0 ≤ 2^160-1 := by omega
    simp only [free, ok, le, Constructor.addr, Constructor.word, codeArg, construct, Ledger.initialized.set,
      Ledger.totalSupply.set, Ledger.balances.set, Transfer.emit, Tx.bind_apply, req_apply, Run.bind,
      decide_true, ite_true, true_and, sstore, write, addr_val ok]
    cases hs : cd.static <;> simp only [hs, Run.bind, Bool.false_eq_true, ite_false, ite_true, Tx.bind_apply,
      write, mappingSlot, List.foldl, logWords, wordsBytes, List.append_nil, Tx.emit, boolWord, minted, key]
    rfl
  · have le : ¬ wordAt args 0 ≤ 2^160-1 := by omega
    simp only [free, ok, le, Constructor.addr, codeArg, Tx.bind_apply, req_apply, Run.bind,
      decide_true, decide_false, ite_true, and_false, ite_false, Bool.false_eq_true]

/-- The creation frame returns exactly the proved runtime and mints once. -/
theorem runtime_create (cd : TxCall) (s : Own) (owner : Address) (amount : U256) (rest : List Nat)
    (free : callValue cd.toCall = 0) (live : cd.static = false)
    (sep : Ledger.initialized ≠ key cd owner.val) :
    let args := wordsBytes [owner.val, amount.val] ++ rest
    let t := minted cd s owner.val amount.val
    let out := create Verified.code args cd s
    Runs cd s (Created.code ++ (Verified.code ++ args)) out ∧
    returnedBytes out = some (Verified.code, t) ∧
    t.slot Ledger.initialized = 1 ∧ t.slot Ledger.totalSupply = amount.val ∧
    t.slot (key cd owner.val) = amount.val ∧
    t.logs = s.logs ++ [⟨[Transfer.topic, 0, owner.val], bytesOf 32 amount.val⟩] ∧
    ∀ q, q ≠ Ledger.initialized → q ≠ Ledger.totalSupply → q ≠ key cd owner.val →
      t.slot q = s.slot q := by
  have a0 : wordAt (wordsBytes [owner.val, amount.val] ++ rest) 0 = owner.val :=
    (wordAt_words rest [owner.val, amount.val] 0 (Nat.zero_lt_succ 1)).trans
      (Nat.mod_eq_of_lt (Nat.lt_trans owner.bound (by decide)))
  have a1 : wordAt (wordsBytes [owner.val, amount.val] ++ rest) 1 = amount.val :=
    (wordAt_words rest [owner.val, amount.val] 1 (Nat.lt_succ_self 1)).trans (Nat.mod_eq_of_lt amount.bound)
  have eq := create_result Verified.code (wordsBytes [owner.val, amount.val] ++ rest) cd s
  rw [a0, a1, ite_eq_left ⟨free, owner.bound⟩, live, ite_eq_right (by decide)] at eq
  refine ⟨Created.bytecode _ cd s, ?_, ?_, ?_, ?_, rfl, fun q ha hb hc => ?_⟩
  · rw [eq, returned_deploy Verified.codeBytes, wordsBytes, List.append_nil]
  all_goals simp only [minted, Own.slot, Own.sstore, Own.emit, put, ite_true, ite_eq_right sep,
    ite_eq_right (show Ledger.initialized ≠ Ledger.totalSupply by decide)]
  · split <;> rfl
  · rw [ite_eq_right hc, ite_eq_right hb, ite_eq_right ha]

/-- Nobody initializes a created token, in this transaction or later. -/
theorem runtime_created_once (first second : TxCall) (s later : Own) (owner : Address) (amount : U256)
    (h : InitCall second) (sep : Ledger.initialized ≠ key first owner.val)
    (kept : later.slot Ledger.initialized = (minted first s owner.val amount.val).slot Ledger.initialized) :
    Runs second later Verified.code (.reverts []) ∧ committed later (dispatch second later) = some later := by
  refine runtime_reinitialize second later h (kept.trans ?_)
  simp only [minted, Own.slot, Own.sstore, Own.emit, put, ite_true, ite_eq_right sep,
    ite_eq_right (show Ledger.initialized ≠ Ledger.totalSupply by decide)]

#print axioms create_result
#print axioms runtime_create
#print axioms runtime_created_once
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

/-- info: 'TokenSpec.totalSupply_encoded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms totalSupply_encoded
end TokenSpec
