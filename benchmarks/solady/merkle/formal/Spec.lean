-- SPDX-License-Identifier: MIT
/- That both functions of Main.lean compare the root with a fold of the hash
   over the proof, and that the runtime does for each call that is encoded as
   Solidity does it. The hash is a parameter of Tarn's model, so nothing is
   said here of KECCAK256: that no other leaf leads to the root rests on it. -/
import Statements

namespace Merkle
open Tarn hiding dispatch
open Tarn.Tx

/-- The hash of two words, the lower one first, as the bytes that they have in
    memory. -/
def node (hash : List Nat → Nat) (a b : Nat) : Nat :=
  hash (bytesOf 32 (min a b) ++ bytesOf 32 (max a b)) % W

/-- The words of the calldata where the decoder found the proof: as many as its
    length, from its first element on. -/
def siblings (cd : TxCall) (proof : CallArray Bytes32) : List Nat :=
  (List.range proof.len).map fun i => cd.toCall.word (wadd proof.off (wmul 32 i))

/-- The hash folded over these words, from the leaf on. -/
def rootOf (cd : TxCall) (proof : CallArray Bytes32) (leaf : Bytes32) : Nat :=
  (siblings cd proof).foldl (node cd.chain.hash) leaf.val

private theorem word_eq {x y : Bytes32} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

private theorem two_words (cd : TxCall) (a b : Nat) :
    keccakOf cd.toCall [(a,0,32),(b,0,32)] = cd.chain.hash (bytesOf 32 a ++ bytesOf 32 b) % W := by
  have whole (n : Nat) : ((wordBytes n).drop 0).take 32 = bytesOf 32 n := by
    rw [List.drop_zero, Kernel.wordBytes_eq]
    exact List.take_of_length_le (Nat.le_of_eq (Kernel.bytesOf_length 32 n))
  show cd.chain.hash (((wordBytes a).drop 0).take 32 ++ (((wordBytes b).drop 0).take 32 ++ [])) % W = _
  rw [whole, whole, List.append_nil]

private theorem pair_eq (a b : Bytes32) (cd : TxCall) (s : Own) :
    ∃ r : Bytes32, pair a b cd s = .pure r s ∧ r.val = node cd.chain.hash a.val b.val := by
  refine ⟨Word256.ofNat (node cd.chain.hash a.val b.val),?_,Nat.mod_mod _ _⟩
  unfold pair node
  by_cases h : b.val < a.val
  · rw [ite_eq_left h, Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h), ← two_words]
    unfold Core.hashPacked
    rfl
  · rw [ite_eq_right h, Nat.min_eq_left (Nat.le_of_not_lt h), Nat.max_eq_right (Nat.le_of_not_lt h), ← two_words]
    unfold Core.hashPacked
    rfl

private theorem item_eq (proof : CallArray Bytes32) {i : Nat} (h : i < proof.len) (cd : TxCall) (s : Own) :
    ∃ r : Bytes32, (liftM (proof.item i) : Tx Bytes32) cd s = .pure r s ∧
      r.val = cd.toCall.word (wadd proof.off (wmul 32 i)) := by
  refine ⟨⟨_,cd.toCall.word_lt _⟩,?_,rfl⟩
  show View.toTx (View.need (decide (i < proof.len)) >>= _) cd s = _
  rw [decide_eq_true h]
  rfl

private theorem siblings_get (cd : TxCall) (proof : CallArray Bytes32) {i : Nat} (h : i < proof.len) :
    (siblings cd proof).drop i = cd.toCall.word (wadd proof.off (wmul 32 i)) :: (siblings cd proof).drop (i + 1) := by
  have len : i < (siblings cd proof).length := by simpa [siblings] using h
  rw [List.drop_eq_getElem_cons len]
  congr 1
  simp [siblings]

theorem climb_eq (proof : CallArray Bytes32) (leaf : Bytes32) (cd : TxCall) (s : Own) :
    ∃ r : Bytes32, climb proof leaf cd s = .pure r s ∧ r.val = rootOf cd proof leaf := by
  unfold climb
  have size : Std.Legacy.Range.size ⟨0,proof.len,1,Nat.zero_lt_one⟩ = proof.len := by simp [Std.Legacy.Range.size]
  show ∃ r, Run.bind (Core.forLoop (m := Tx) (Std.Legacy.Range.size ⟨0,proof.len,1,Nat.zero_lt_one⟩) leaf _ cd s) _ = _ ∧ _
  rw [size]
  unfold Core.forLoop
  suffices ∀ k, k ≤ proof.len → ∀ a : Bytes32, ∃ r : Bytes32,
      turns _ k a cd s = .pure r s ∧
        r.val = ((siblings cd proof).drop (proof.len - k)).foldl (node cd.chain.hash) a.val by
    obtain ⟨r,run,eq⟩ := this proof.len (Nat.le_refl _) leaf
    refine ⟨r,?_,by rw [eq, Nat.sub_self]; rfl⟩
    show Run.bind (turns _ proof.len leaf cd s) _ = _
    rw [run]
    rfl
  intro k
  induction k with
  | zero =>
    intro _ a
    refine ⟨a,rfl,?_⟩
    rw [List.drop_eq_nil_of_le (by simp [siblings])]
    rfl
  | succ k ih =>
    intro le a
    have lt : proof.len - (k + 1) < proof.len := by omega
    obtain ⟨x,read,xv⟩ := item_eq proof lt cd s
    obtain ⟨b,hash,bv⟩ := pair_eq a x cd s
    obtain ⟨r,run,eq⟩ := ih (by omega) b
    refine ⟨r,?_,?_⟩
    · show Run.bind (Run.bind (Run.bind (Run.bind ((liftM (proof.item (0 + (proof.len - min (k + 1) proof.len) * 1)) : Tx Bytes32) cd s) _) _) _) _ = _
      rw [Nat.min_eq_left le, Nat.mul_one, Nat.zero_add, read]
      show Run.bind (Run.bind (Run.bind (Run.bind (pair a x cd s) _) _) _) _ = _
      rw [hash]
      exact run
    · rw [siblings_get cd proof lt, List.foldl_cons, ← xv, ← bv, show proof.len - (k + 1) + 1 = proof.len - k by omega]
      exact eq

/-- `verifyCalldata` returns whether the proof leads from the leaf to the root,
    and never reverts. The ABI decoder can, before it runs. -/
theorem verifyCalldata_exact (proof : CallArray Bytes32) (root leaf : Bytes32) (cd : TxCall) (s : Own) :
    verifyCalldata proof root leaf cd s = .pure (decide (rootOf cd proof leaf = root.val)) s := by
  obtain ⟨r,run,eq⟩ := climb_eq proof leaf cd s
  show Run.bind (climb proof leaf cd s) _ = _
  rw [run, ← eq]
  show RunWith.pure (decide (r = root)) s = _
  exact congrArg (RunWith.pure · s) (decide_eq_decide.mpr ⟨congrArg _,word_eq⟩)

/-- `verify` is the same function. -/
theorem verify_exact (proof : CallArray Bytes32) (root leaf : Bytes32) (cd : TxCall) (s : Own) :
    verify proof root leaf cd s = .pure (decide (rootOf cd proof leaf = root.val)) s :=
  verifyCalldata_exact proof root leaf cd s

/-! ### The runtime -/

/-- `cast sig` prints the same. -/
theorem selectors : dispatch.methods.map (·.selector) = [0x5a9a49c7,0x7ffe9d8c] := rfl

private theorem answer (b : Bool) : boolWord b = if b then 1 else 0 := by cases b <;> rfl

/-- An array of fewer than 2^64 words is the one that the method gets. -/
private theorem taken {α β} {x : Nat × Nat} (k : CallArray α → Tx β) (short : x.2 < 2^64) (cd : TxCall) (s : Own) :
    ((External.sized x).toTx >>= k) cd s = k (External.list x) cd s := by
  show ((View.need (decide (x.2 < 2^64)) >>= fun _ => pure (External.list x)).toTx >>= k) cd s = _
  rw [decide_eq_true short]
  rfl

/-- A proof, a root and a leaf as the ABI decoder of the table has them: of the
    proof, where its words lie and how many there are. -/
abbrev decoded (vs : List SolidityABI.AbiValue) :=
  ABI.decodeArgs [External.param .words,External.param .digest,External.param .digest] vs

/-- The runtime, called with an encoding `vs` of the three arguments, a proof of
    fewer than 2^64 words and no value, returns 1 if the fold over the words of
    the calldata where the decoder puts the proof ends at the root and else 0.
    Both methods. That these words are the ones that `vs` has is
    `Tarn.ABI.Canonical.layout`, and is not said here again. -/
theorem runtime {vs : List SolidityABI.AbiValue} (i : Nat) (hi : i < dispatch.methods.length)
    (canonical : ABI.Canonical dispatch.methods[i] vs) (short : (decoded vs).1.2 < 2^64)
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    let proof : CallArray Bytes32 := External.list (decoded vs).1
    let root : Bytes32 := (decoded vs).2.1
    let leaf : Bytes32 := (decoded vs).2.2.1
    EVM.Runs (External.input dispatch.methods[i] vs cd) s Verified.code
      (.returns [if rootOf (External.input dispatch.methods[i] vs cd) proof leaf = root.val then 1 else 0] s) := by
  have run := Verified.encodedCall (List.getElem_mem hi) canonical cd s (.inr free)
  intro proof root leaf
  match i, hi with
  | 0, _ | 1, _ =>
    refine Eq.mp (congrArg (EVM.Runs _ s Verified.code) ?_) run
    refine (taken (fun p => verify p root leaf >>= fun b => pure [boolWord b]) short _ s).trans ?_
    show Run.bind (verify proof root leaf _ s) _ = _
    rw [verify_exact]
    show RunWith.pure [boolWord _] s = _
    rw [answer]
    simp only [decide_eq_true_eq]

/-- info: 'Merkle.verify_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms verify_exact

/-- info: 'Merkle.runtime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime

end Merkle
