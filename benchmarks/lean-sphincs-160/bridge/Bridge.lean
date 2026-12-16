import Statements
import Statements.Correctness
import Statements.Security
import Proof.Spec.BridgeVerify
import Entry

open leanSphincs Adder
-- Only the evaluation of verification is specialized to a concrete permutation.
-- The upstream security bounds quantify over the random permutation game.
namespace Bridge

theorem chunks_ok : ChunkLaw := by
  intro n hn l hl
  exact Spec.toChunks_flatten hn l hl

theorem standard_verifier (pk : Spec.Bytes) (m : Vector UInt8 Spec.MSG_LEN)
    (sig : Spec.Bytes) :
    (Spec.scheme .standard).verify pk m sig = Spec.verify pk m.toList sig := by
  rfl

open scoped ENNReal in
theorem standard_correctness : Model.Correct (Spec.scheme .standard)
    (failure := fun q => (q : ℝ≥0∞) ^ 2 / 2 ^ 436) :=
  correctness .standard

def publicKey (cd : Call) := high 20 (cd.word 4) ++ high 20 (cd.word 36)
def payload (cd : Call) := message (cd.word 68) (cd.word 100)
def signature (cd : Call) := slice (dataOf cd) (sigStart cd) S160.sigBytes

theorem accepts_equiv_upstream (cd : Call) (oracle : Matches cd)
    (offset : cd.word 132 < 2^64) (root : wshl 96 (wshr 96 (cd.word 36)) = cd.word 36) :
    accepts cd (cd.word 4) (cd.word 36) (cd.word 68) (cd.word 100) (sigStart cd) =
      (run concrete (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat := by
  rw [accepts_eq (hc := oracle) (hp := by unfold sigStart; omega) (hr := root)]
  unfold publicKey payload signature
  rw [show S160.sigBytes = 6772 by decide]
  rw [run_verify (h := concrete_forward) (law := chunks_ok)
    (hp := by simp [high, be_length]) (hr := by simp [high, be_length])
    (hm := by simp [message, high, be_length])]

theorem entry_equiv_upstream (cd : Call) (abi : Canonical cd) (oracle : Matches cd) :
    contract.entry cd = .ok [(run concrete
      (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat] := by
  rw [decode cd abi, ← accepts_equiv_upstream cd oracle (by rw [abi.offset]; decide) abi.root,
    sigStart, abi.offset]

theorem bytecode_equiv_upstream (cd : Call) (abi : Canonical cd) (oracle : Matches cd) :
    Runs cd Verified.code (Outcome.of (.ok [(run concrete
      (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat])) := by
  have proof := Verified.bytecode cd
  change Runs cd Verified.code (Outcome.of (contract.entry cd)) at proof
  rw [entry_equiv_upstream cd abi oracle] at proof
  exact proof

-- Successful execution determines the entry result even for relocated
-- signatures, unaligned offsets and calls with trailing data.
theorem bytecode_returns_one_implies_spec_true (cd : Call) (oracle : Matches cd)
    (ok : Runs cd Verified.code (Outcome.of (.ok [1]))) :
    ValidABI cd ∧ run concrete (Spec.verify (publicKey cd) (payload cd) (signature cd)) = true := by
  have out := (Verified.bytecode cd).unique ok
  change Outcome.of (contract.entry cd) = Outcome.returns [1] at out
  have entry : contract.entry cd = .ok [1] := by
    cases h : contract.entry cd <;> simp [h, Outcome.of] at out ⊢
    exact out
  obtain ⟨abi, accepted⟩ := decode_success cd entry
  rw [accepts_equiv_upstream cd oracle abi.offset abi.root, Bool.toNat_eq_one] at accepted
  exact ⟨abi, accepted⟩

#check leanSphincs.correctness .standard
#check leanSphincs.unforgeabilityStandardUsers
#check leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanSphincs.correctness

/-- info: 'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanSphincs.unforgeabilityStandardUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Verified.bytecode

/-- info: 'Bridge.bytecode_equiv_upstream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bytecode_equiv_upstream

/-- info: 'Bridge.bytecode_returns_one_implies_spec_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bytecode_returns_one_implies_spec_true

end Bridge
