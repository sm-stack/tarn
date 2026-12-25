import Bridge.CallFree
import Tarn.Proof.AbiDispatch
import SolidityABI.Proofs

namespace Osaka
open Tarn SolidityABI
open EthLib.Base (Fork)
open EthLib.Execution.Evm (keccak Substate Message Evm GasMeter LawfulGasMeter)
open EthLib.Execution.Evm.Precompiles (Ecrecover.compute)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- What EthLib computes: Keccak-256, and ecrecover, whose answer for a bad
    signature has no bytes. No other precompile is given. -/
def ethChain : Tarn.Chain :=
  {hash := fun ns => (keccak ⟨(ns.map Nat.toUInt8).toArray⟩).toNat
   precompile := fun
     | .ecRecover, ns => some (bytes (Ecrecover.compute ⟨(ns.map Nat.toUInt8).toArray⟩))
     | _, _ => none}

def inputOf (msg : Message fork) : Tarn.Call :=
  ⟨Osaka.mem msg.data, msg.data.size, msg.value.toNat, ethChain⟩

theorem input_ok (msg : Message fork) (s : TransactionState) (u : Substate) (g : Nat) :
    Osaka.Inputs (inputOf msg) (Osaka.start (Meter := Meter) msg s u g) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro b
  have rt : (Osaka.bytes b).map Nat.toUInt8 = b.data.toList := by
    simp [Osaka.bytes,List.map_map,Function.comp_def,Nat.toUInt8]
  simp only [inputOf,ethChain,rt]
  exact Nat.mod_eq_of_lt (keccak b).isLt

variable {msg : Message fork} {s : TransactionState} {u : Substate} {g : Nat} {z : Evm fork Meter}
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

/-- Specialize the external EVM bridge to a canonical nonpayable call.
    The output schema and values are supplied by the handler proof. -/
theorem callFree_dispatch_agrees {ms : List ABI.Method} {m : ABI.Method}
    {args : List AbiValue} {enc : ABI.ReturnEncoding}
    (localCode : callFree true code 0 = true)
    (model : Runs (inputOf msg) code (enc.apply (inputOf msg) (ABI.dispatch ms (inputOf msg))))
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (valid : ABI.Canonical m args)
    (input : msg.data = encodeCall m.selector (ABI.abiTypes m.params) args)
    (value : msg.value.toNat = 0)
    (eth : Executes msg s u g z) (hc : code = bytes msg.code) (success : z.error = none)
    (wf : WellFormed ts vs)
    (encoded : payload (enc.apply (inputOf msg)
      (m.handler (inputOf msg) (ABI.decodeArgs m.params args))) = bytes (encodeTuple ts vs)) :
    z.output = encodeTuple ts vs ∧ decodeTuple ts z.output = some vs := by
  have eq : inputOf msg = m.input ethChain args := by
    unfold inputOf
    rw [input,value]
    rfl
  rw [eq] at model encoded
  exact callFree_abi_agrees localCode (eq.symm ▸ ABI.runs_encodeCall distinct mem valid
    ethChain model) eth hc success wf (eq.symm ▸ encoded)

end Osaka
