/- The canonical encoding of a call whose arguments are single words, as the
   bytes that a contract writes: the selector and then each word. For proofs
   about calls that a source makes. -/
import Tarn.Lang
import Tarn.Proof.SolidityWords

namespace SolidityABI
open Tarn

theorem bytes_eq (n x : Nat) : (be n x).map UInt8.toNat = bytesOf n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have step : be (n+1) x = be n (x/256) ++ [x.toUInt8] := by
      unfold be
      rw [List.range_succ_eq_map,List.reverse_cons,List.map_append,← List.map_reverse,List.map_map]
      simp [Function.comp_def,Nat.div_div_eq_div_mul,Nat.pow_succ',Nat.succ_eq_add_one]
    rw [step,List.map_append,ih]
    show _ = (x % 256 :: bytesRev n (x/256)).reverse
    rw [List.reverse_cons]; rfl

/-- One word of the arguments that its type allows. -/
theorem write_word {ok : Nat → Bool} {x off : Nat} {cs : List Codec} {vs : List AbiValue} {h t : Bytes}
    (fits : x < 2^256 ∧ ok x = true) (rest : write cs vs off = some (h,t)) :
    write (scalar ok :: cs) (.num x :: vs) off = some (be 32 x ++ h,t) := by
  have p : (scalar ok).put (.num x) = some (be 32 x) := ite_eq_left fits
  show ((scalar ok).put (.num x)).bind (fun b => (write cs vs off).bind fun r => some (b ++ r.1,r.2)) = _
  rw [p,rest]; rfl

/-- The bytes of a call whose types have the codecs `cs` and whose arguments are
    written as the words `ws`. -/
theorem encodeCall_words {sel : Nat} {ts : List AbiType} {cs : List Codec} {vs : List AbiValue} {ws : List Nat}
    (known : codecs ts = some cs) (words : write cs vs (headSize cs) = some (ws.flatMap (be 32),[])) :
    (encodeCall (.ofNat 32 sel) ts vs).data.toList.map UInt8.toNat = bytesOf 4 (sel % 2^32) ++ wordsBytes ws := by
  have e : encode? ts vs = some (ws.flatMap (be 32)) := by
    show ((codecs ts).bind fun cs => (write cs vs (headSize cs)).map fun (h,t) => h ++ t) = _
    rw [known]
    show (write cs vs (headSize cs)).map _ = _
    rw [words]
    exact congrArg some (List.append_nil _)
  have data : (ws.flatMap (be 32)).map UInt8.toNat = wordsBytes ws := by
    clear words e
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.flatMap_cons,List.map_append,ih,bytes_eq]; rfl
  unfold encodeCall encodeTuple
  rw [e,unpack,unpack,List.map_append,bytes_eq]
  exact congrArg _ data

end SolidityABI
