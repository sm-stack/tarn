import ABI
import Bridge.CallFree

namespace Bridge.Fusaka
open leanXMSS
open EthLib.Execution.Evm (keccak Substate)
open EthLib.Execution.State (TransactionState)

/-- Byte offsets and sizes follow the same ABI guards as the verified entry. -/
def data (msg : Osaka.Msg) : Data := EthLib.Base.byteAtOrZero msg.data
def word (msg : Osaka.Msg) (i : Nat) := Spec.toNat (slice (data msg) i 32)

def ValidABI (msg : Osaka.Msg) : Prop :=
  msg.value.toNat = 0 ∧ msg.data.size % 2^256 = 2596 ∧ word msg 0 / 2^224 = 0xde8f50a1 ∧
  (word msg 4 = 96 ∧ word msg 36 = 192) ∧ word msg 68 = 288 ∧
  (word msg 100 = 40 ∧ word msg 196 = 40) ∧ word msg 292 = 2264 ∧
  (word msg 172 / 2^64 = 0 ∧ word msg 268 / 2^64 = 0) ∧ word msg 2588 / 2^192 = 0

def publicKey (msg : Osaka.Msg) := slice (data msg) 132 40
def payload (msg : Osaka.Msg) := slice (data msg) 228 40
def signature (msg : Osaka.Msg) := slice (data msg) 324 2264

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

theorem data_eq (msg : Osaka.Msg) : dataOf (inputOf msg) = data msg := by
  funext i
  simp only [dataOf,inputOf,Osaka.mem,Osaka.bytes,List.getD_eq_getElem?_getD,
    List.getElem?_map,data,EthLib.Base.byteAtOrZero]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by simpa)]
    simp [ByteArray.getElem_eq_getElem_data,Nat.toUInt8]
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem valid_eq (msg : Osaka.Msg) : Bridge.ValidABI (inputOf msg) ↔ ValidABI msg := by
  simp only [Bridge.ValidABI,read_word,data_eq,ValidABI,word]
  simp only [Tarn.callValue,Tarn.dataSize,inputOf,
    Nat.mod_eq_of_lt msg.value.isLt]
  rfl

end Bridge.Fusaka
