import Bridge.CallFree
import SolidityABI.Proofs

namespace Osaka
open Tarn SolidityABI
open EthLib.Execution.Evm (keccak Substate)
open EthLib.Execution.State (TransactionState)

def ethChain : Tarn.Chain :=
  {hash := fun ns => (keccak ⟨(ns.map Nat.toUInt8).toArray⟩).toNat}

def inputOf (msg : Osaka.Msg) : Tarn.Call :=
  ⟨Osaka.mem msg.data, msg.data.size, msg.value.toNat, ethChain⟩

theorem input_ok (msg : Osaka.Msg) (s : TransactionState) (u : Substate) (g : Nat) :
    Osaka.Inputs (inputOf msg) (Osaka.start msg s u g) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro b
  have rt : (Osaka.bytes b).map Nat.toUInt8 = b.data.toList := by
    simp [Osaka.bytes,List.map_map,Function.comp_def,Nat.toUInt8]
  simp only [inputOf,ethChain,rt]
  exact Nat.mod_eq_of_lt (keccak b).isLt

variable {msg : Msg} {s : TransactionState} {u : Substate} {g : Nat} {z : Frame}
  {code : List Nat} {result : May (List Nat)} {ts : List AbiType} {vs : List AbiValue}

private theorem aligned_words (ws : List Nat) : (wordsBytes ws).length = 32 * ws.length := by
  have size (n x : Nat) : (bytesRev n x).length = n := by
    induction n generalizing x <;> simp [bytesRev, *]
  induction ws <;> simp [wordsBytes,bytesOf, *,Nat.mul_succ,Nat.add_comm]

theorem callFree_agrees {out : Outcome}
    (localCode : callFree true code 0 = true)
    (model : Runs (inputOf msg) code out)
    (eth : Executes msg s u g z) (hc : code = bytes msg.code) (success : z.error = none) :
    SameOutcome out z := by
  have ok : callFree true (bytes msg.code) 0 = true := hc ▸ localCode
  exact successful_run_agrees g hc (input_ok msg s u g) model eth
    (matching_of_callFree ok) (discipline_of_callFree ok) success

theorem callFree_abi_agrees {out : Outcome}
    (localCode : callFree true code 0 = true)
    (model : Runs (inputOf msg) code out)
    (eth : Executes msg s u g z) (hc : code = bytes msg.code) (success : z.error = none)
    (wf : WellFormed ts vs) (encoded : payload out = bytes (encodeTuple ts vs)) :
    z.output = encodeTuple ts vs ∧ decodeTuple ts z.output = some vs := by
  have h := (callFree_agrees localCode model eth hc success).output.trans encoded
  have eq : z.output = encodeTuple ts vs := by
    have rt (b : ByteArray) : pack ((bytes b).map Nat.toUInt8) = b := by
      simp [bytes,List.map_map,Function.comp_def,Nat.toUInt8]
    rw [← rt z.output,h,rt]
  exact ⟨eq,eq.symm ▸ decodeTuple_encodeTuple wf⟩

/-- Recover the modeled words and a strict ABI decode from a successful
    local frame with a known canonical output. -/
theorem callFree_returns_abi
    (localCode : callFree true code 0 = true)
    (model : Runs (inputOf msg) code (Outcome.of result))
    (eth : Executes msg s u g z) (hc : code = bytes msg.code) (success : z.error = none)
    (wf : WellFormed ts vs) (output : z.output = encodeTuple ts vs) :
    Runs (inputOf msg) code (.returns (words (encodeTuple ts vs))) ∧
    decodeTuple ts z.output = some vs := by
  have same := callFree_agrees localCode model eth hc success
  have aligned : z.output.size % 32 = 0 := by
    cases result with
    | error err => have bad := same.error; rw [success] at bad; cases bad
    | ok ws =>
      rw [← length_bytes,same.output]
      change (wordsBytes ws).length % 32 = 0
      rw [aligned_words,Nat.mul_mod_right]
  rw [same.aligned success aligned,output] at model
  exact ⟨model, output.symm ▸ decodeTuple_encodeTuple wf⟩

end Osaka
