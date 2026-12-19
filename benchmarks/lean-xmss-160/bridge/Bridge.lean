/- Specialize verification to Keccak. Security below quantifies over the
   upstream random permutation game, including the signer's index policy. -/
import Compiled
import Statements.Correctness
import Statements.Security
import ABI

open leanXMSS Tarn
namespace Bridge

theorem bytecode_equiv_upstream (cd : Call) (abi : ValidABI cd) (oracle : Matches cd) :
    Runs cd Verified.code (Outcome.of (.ok [(run concrete
      (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat])) := by
  have proof := Verified.bytecode cd
  change Runs cd Verified.code (Outcome.of (_root_.verify cd)) at proof
  rw [entry_equiv_upstream cd abi oracle] at proof
  exact proof

theorem bytecode_returns_one_implies_spec_true (cd : Call) (oracle : Matches cd)
    (ok : Runs cd Verified.code (Outcome.of (.ok [1]))) :
    ValidABI cd ∧ run concrete (Spec.verify (publicKey cd) (payload cd) (signature cd)) = true := by
  have out := (Verified.bytecode cd).unique ok
  change Outcome.of (_root_.verify cd) = Outcome.returns [1] at out
  have entry : _root_.verify cd = .ok [1] := by
    cases h : _root_.verify cd <;> simp [h, Outcome.of] at out ⊢
    exact out
  obtain ⟨abi, accepted⟩ := (decode cd _).mp entry
  simp only [accepts_equiv_upstream cd oracle, List.cons.injEq, and_true, Bool.toNat_eq_one] at accepted
  exact ⟨abi, accepted⟩

#check leanXMSS.correctness 32
#check leanXMSS.unforgeability 32
#check leanXMSS.unforgeabilityMultiUser 32

/-- info: 'leanXMSS.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanXMSS.correctness

/-- info: 'leanXMSS.unforgeability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanXMSS.unforgeability

/-- info: 'leanXMSS.unforgeabilityMultiUser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanXMSS.unforgeabilityMultiUser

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
