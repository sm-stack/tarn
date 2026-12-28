/- Calls whose arguments are words, addresses and flags, as Solidity encodes
   them, for a Spec. `Verified.encodedCall` and `External.encodedCall_wp` ask for
   `Canonical`, and here it holds of all such arguments, not only of given
   ones. `encoded_hit` says which handler such a call runs and on what.

   No statement of a contract reads this file and compilation does not use it. -/
import Tarn.Proof.AbiWords
import Tarn.Tx.ExternalProof

namespace Tarn.ABI
open SolidityABI

/-- One argument. -/
inductive Arg where
  | word (x : U256)
  | address (x : Address)
  | flag (x : Bool)

namespace Arg

def param : Arg → AbiParam
  | .word _ => .uint256
  | .address _ => .address
  | .flag _ => .bool

/-- As the encoder takes it. -/
def value : Arg → AbiValue
  | .word x => .num x.val
  | .address x => .num x.val
  | .flag x => .flag x

/-- The word that stands for it. -/
def bits : Arg → Nat
  | .word x => x.val
  | .address x => x.val
  | .flag x => x.toNat

/-- As the handler takes it. -/
def given : (a : Arg) → a.param.Value
  | .word x => x
  | .address x => x
  | .flag x => x

/-- The arguments of a method. -/
def all : (xs : List Arg) → ParamsType (xs.map param)
  | [] => ()
  | x :: xs => (x.given,all xs)

private def coded : Arg → Codec
  | .word _ => scalar (· < 2^256)
  | .address _ => scalar (· < 2^160)
  | .flag _ => SolidityABI.flag

private theorem bits_lt (a : Arg) : a.bits < 2^256 := by
  cases a with
  | word x => exact x.bound
  | address x => exact Nat.lt_trans x.bound (by decide)
  | flag x => cases x <;> decide

private theorem put (a : Arg) : a.coded.put a.value = some (be 32 a.bits) := by
  cases a with
  | word x => exact ite_eq_left ⟨x.bound,decide_eq_true x.bound⟩
  | address x => exact ite_eq_left ⟨Nat.lt_trans x.bound (by decide),decide_eq_true x.bound⟩
  | flag => rfl

private theorem known (a : Arg) : SolidityABI.codec a.param.toAbiType = some a.coded := by cases a <;> rfl

private theorem body (a : Arg) : AbiParam.body a.param a.value = be 32 a.bits := by
  show (Option.bind _ _).getD [] = _
  rw [known]
  exact congrArg (Option.getD · []) a.put

private theorem fits (a : Arg) : Fits a.param a.value where
  codec_ok := ⟨a.coded,a.known,by rw [body, put],by cases a <;> rfl,by cases a <;> rfl⟩
  positive := by cases a <;> exact Nat.zero_lt_one
  aligned := by simp [body, be]
  size := by rw [body]; cases a <;> rfl
  range := by
    have back := number_be 32 a.bits a.bits_lt
    rw [body]
    cases a with
    | word => trivial
    | address x =>
      show number (be 32 x.val) < 1 <<< 160
      rw [show number (be 32 x.val) = x.val from back]
      exact x.bound
    | flag x =>
      show number (be 32 x.toNat) < 2
      rw [show number (be 32 x.toNat) = x.toNat from back]
      cases x <;> decide

private theorem valid : ∀ xs : List Arg, Valid (xs.map param) (xs.map value)
  | [] => trivial
  | x :: xs => ⟨x.fits,valid xs⟩

private theorem all_known : ∀ xs : List Arg, codecs (abiTypes (xs.map param)) = some (xs.map coded)
  | [] => rfl
  | x :: xs => by
    show ((SolidityABI.codec x.param.toAbiType).bind fun c =>
      (codecs (abiTypes (xs.map param))).bind fun cs => some (c :: cs)) = _
    rw [known, all_known xs]
    rfl

private theorem words (off : Nat) : ∀ xs : List Arg,
    write (xs.map coded) (xs.map value) off = some ((xs.map bits).flatMap (be 32),[])
  | [] => rfl
  | x :: xs => by
    have one : ∀ (h t : Bytes), write (xs.map coded) (xs.map value) off = some (h,t) →
        write (x.coded :: xs.map coded) (x.value :: xs.map value) off = some (be 32 x.bits ++ h,t) := by
      intro h t rest
      have still : x.coded.dynamic = false := by cases x <;> rfl
      unfold write
      simp only [put, still, rest, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false]
      rfl
    exact one _ _ (words off xs)

/-- All such arguments encode, for a method that takes as many of these types. -/
theorem canonical {α : Type} {m : MethodOf α} (xs : List Arg) (params : m.params = xs.map param)
    (few : xs.length < 2^64) : Canonical m (xs.map value) := by
  refine ⟨params ▸ valid xs,?_,?_⟩
  · show ((codecs (abiTypes m.params)).bind fun cs => putFields cs _).isSome = true
    rw [params, all_known]
    show ((write _ _ (headSize _)).map _).isSome = true
    rw [words]
    rfl
  · have bytes := congrArg List.length (encodeCall_words (sel := m.selector.toNat) (all_known xs) (words _ xs))
    rw [List.length_map, BitVec.ofNat_toNat, BitVec.setWidth_eq] at bytes
    rw [params]
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq bytes) ?_
    have many : ∀ ws : List Nat, (wordsBytes ws).length = 32 * ws.length := by
      intro ws
      induction ws with
      | nil => rfl
      | cons w ws ih => simp only [wordsBytes, List.length_append, Kernel.bytesOf_length, List.length_cons] at *; omega
    rw [List.length_append, Kernel.bytesOf_length, many, List.length_map]
    unfold W
    omega

private theorem read (a : Arg) (i off : Nat) : AbiParam.value i off a.value a.param = a.given := by
  have back := number_be 32 a.bits a.bits_lt
  have body := a.body
  cases a with
  | word x =>
    show Word256.ofNat (number (AbiParam.body .uint256 _)) = x
    rw [show AbiParam.body .uint256 _ = _ from body, back]
    obtain ⟨_,lt⟩ := x
    simp [Word256.ofNat, bits, Nat.mod_eq_of_lt lt]
  | address x =>
    show Address.ofWord (number (AbiParam.body .address _)) = x
    rw [show AbiParam.body .address _ = _ from body, back]
    obtain ⟨v,lt⟩ := x
    have same : (Address.ofWord v).val = v := and_mask 160 v lt
    simp only [bits, Address.ofWord] at *
    congr
  | flag x =>
    show decide (number (AbiParam.body .bool _) = 1) = x
    rw [show AbiParam.body .bool _ = _ from body, back]
    cases x <;> rfl

private theorem read_all : ∀ (xs : List Arg) (i off : Nat), argsAt (xs.map param) (xs.map value) i off = all xs
  | [], _, _ => rfl
  | x :: xs, i, off => by
    show (AbiParam.value i off x.value x.param,argsAt (xs.map param) (xs.map value) _ _) = (x.given,all xs)
    rw [read, read_all]

/-- The handler gets the arguments that were encoded. -/
theorem decode (xs : List Arg) : decodeArgs (xs.map param) (xs.map value) = all xs := read_all ..

end Arg
end Tarn.ABI

namespace Tarn.Tx.External
/-- A call with the encoding of `xs` runs the method's handler on them. For a
    table of `tx_dispatch` the last three hold by `rfl`, `ABI.Arg.decode xs`
    and `rfl`. A statement gives the arguments as the encoder takes them, `.num x.val`. -/
theorem encoded_hit {ms : List Method} {m : Method} (distinct : ABI.Distinct ms) (mem : m ∈ ms) (xs : List ABI.Arg)
    {cd : TxCall} {s : Own} {ys : ABI.ParamsType m.params} {f : Entry} (pay : m.payable = true ∨ cd.value = 0)
    (params : m.params = xs.map ABI.Arg.param) (args : ABI.decodeArgs m.params (xs.map ABI.Arg.value) = ys)
    (runs : m.handler (input m (xs.map ABI.Arg.value) cd).toCall ys = .ok f) (few : Nat.ble (xs.length + 1) (2^64) = true := by rfl) :
    dispatch ms (input m (xs.map ABI.Arg.value) cd) s = f (input m (xs.map ABI.Arg.value) cd) s := by
  rw [dispatch_encodeCall distinct mem (ABI.Arg.canonical xs params (Nat.le_of_ble_eq_true few)) cd s pay]
  unfold invoked
  rw [args, runs]
  rfl

end Tarn.Tx.External
