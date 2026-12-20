/- Executable ABI semantics. The reader may specialize a closed table,
   provided the kernel checks equality with this interpreter. -/
import Tarn.Surface.PreludeSpec
import Tarn.DynamicReturnDef

namespace Tarn.ABI
open Prelude

inductive AbiParam where
  | uint256 | bytes32 | address | bool
  | int (bits : Nat)
  | nat (digest : Bool)
  | field (modulus : Nat) [NeZero modulus]

def AbiParam.Value : AbiParam → Type
  | .uint256 => Tarn.U256
  | .bytes32 => Bytes32
  | .address => Address
  | .bool => Bool
  | .int bits => IntN bits
  | .nat _ => Nat
  | @AbiParam.field p _ => Fp p

def ParamsType : List AbiParam → Type
  | [] => Unit
  | p :: ps => p.Value × ParamsType ps

inductive ReturnEncoding where
  | words | slice | pair

structure Method where
  signature : String
  selector : BitVec 32
  params : List AbiParam
  encoding : ReturnEncoding
  handler : Call → ParamsType params → May (List Nat)

abbrev Result := May (List Nat)

-- Continuations preserve the order of the checks and the first revert.
def readParam (cd : Call) (slot : Nat) : (p : AbiParam) → (p.Value → Result) → Result
  | .uint256, k => k (Word256.read cd (4 + slot * 32))
  | .bytes32, k => k (Word256.read cd (4 + slot * 32))
  | .nat _, k => k (argWord cd slot)
  | .bool, k => (checkedBool (argWord cd slot)).bind fun x => k (decide (x = 1))
  | .address, k => (checkedAddress (argWord cd slot)).bind fun x => k (Address.ofWord x)
  | @AbiParam.field p _, k => (checkedWord (argWord cd slot) p).bind fun x => k (Fp.ofWord x)
  | .int bits, k =>
    let off := wadd 4 (wmul slot 32)
    if bits < 256 then (checkedSigned (cd off) bits).bind fun _ => k (IntN.read cd off)
    else k (IntN.read cd off)

def readParams (cd : Call) : (ps : List AbiParam) → Nat → (ParamsType ps → Result) → Result
  | [], _, k => k ()
  | p :: ps, i, k => readParam cd i p fun x => readParams cd ps (i+1) fun xs => k (x,xs)

def Method.invoke (m : Method) (cd : Call) := readParams cd m.params 0 (m.handler cd)

def dispatchList (cd : Call) (minimum : Nat) : List Method → Result
  | [] => .error []
  | m :: ms =>
    if weq (selector cd) m.selector.toNat ≠ 0 then
      if m.params.length = minimum then m.invoke cd
      else if wlt (dataSize cd) (4 + 32 * m.params.length) ≠ 0 then .error []
      else m.invoke cd
    else dispatchList cd minimum ms

def dispatch (methods : List Method) (cd : Call) : Result :=
  match methods with
  | [] => .error []
  | [m] =>
    if matchSelector cd m.selector.toNat m.params.length ≠ 0 then m.invoke cd
    else .error []
  | m :: n :: ms =>
    let minimum := ((n :: ms).map (·.params.length)).foldl min m.params.length
    if minimum = 0 then
      if wand (wiszero (callValue cd)) (wiszero (wlt (dataSize cd) 4)) ≠ 0 then
        dispatchList cd minimum methods
      else .error []
    else if wor (callValue cd) (wlt (dataSize cd) (4 + 32 * minimum)) ≠ 0 then .error []
    else dispatchList cd minimum methods

end Tarn.ABI
