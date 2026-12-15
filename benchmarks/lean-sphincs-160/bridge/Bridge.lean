import Statements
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

def publicKey (cd : Call) := high 20 (cd.word 4) ++ high 20 (cd.word 36)
def payload (cd : Call) := message (cd.word 68) (cd.word 100)
def signature (cd : Call) := slice (dataOf cd) 196 6772

theorem entry_equiv_upstream (cd : Call) (abi : Canonical cd) (oracle : Matches cd) :
    contract.entry cd = .ok [(run concrete
      (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat] := by
  rw [decode cd abi, accepts_eq (hc := oracle) (hr := abi.root)]
  unfold publicKey payload signature
  rw [run_verify (h := concrete_forward) (law := chunks_ok)
    (hp := by simp [high, be_length]) (hr := by simp [high, be_length])
    (hm := by simp [message, high, be_length])]

theorem bytecode_equiv_upstream (cd : Call) (abi : Canonical cd) (oracle : Matches cd) :
    Runs cd Verified.code (Outcome.of (.ok [(run concrete
      (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat])) := by
  have proof := Verified.bytecode cd
  change Runs cd Verified.code (Outcome.of (contract.entry cd)) at proof
  rw [entry_equiv_upstream cd abi oracle] at proof
  exact proof

#check leanSphincs.unforgeabilityStandardUsers
#check leanSphincs.multiUserUnforgeabilityStandardSignMode
#print axioms Verified.bytecode
#print axioms bytecode_equiv_upstream

end Bridge
