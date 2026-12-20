/- Executable ABI semantics. The reader may specialize a closed table,
   provided the kernel checks equality with this interpreter. -/
import Tarn.Surface.PreludeSpec
import Tarn.DynamicReturnDef
import Tarn.SolidityABI

namespace Tarn.ABI
open Prelude

inductive AbiParam where
  | tail (element : Option SolidityABI.AbiType) (legacy : Bool)
  | tuple (fields : List SolidityABI.AbiType) (words : Nat) (dynamic : Bool)
  | uint256 | bytes32 | address | bool
  | int (bits : Nat)
  | nat (digest : Bool)
  | field (modulus : Nat) [NeZero modulus]

def AbiParam.Value : AbiParam → Type
  | .tail .. => Nat × Nat
  | .tuple .. => Nat
  | .uint256 => Tarn.U256
  | .bytes32 => Bytes32
  | .address => Address
  | .bool => Bool
  | .int bits => IntN bits
  | .nat _ => Nat
  | @AbiParam.field p _ => Fp p

def AbiParam.toAbiType : AbiParam → SolidityABI.AbiType
  | .tail none _ => .bytes
  | .tail (some t) _ => .dynArray t
  | .tuple ts .. => .tuple ts
  | .bytes32 | .nat true => .bytes32
  | .address => .address
  | .bool => .bool
  | .int bits => .int bits
  | _ => .uint256

def AbiParam.width : AbiParam → Nat
  | .tuple _ n _ => n
  | _ => 1

def AbiParam.dynamic : AbiParam → Bool
  | .tail .. => true
  | .tuple _ _ d => d
  | _ => false

def width (ps : List AbiParam) := (ps.map AbiParam.width).sum

def ParamsType : List AbiParam → Type
  | [] => Unit
  | p :: ps => p.Value × ParamsType ps

inductive ReturnEncoding where
  | words | slice | pair

def ReturnEncoding.apply (cd : Call) (r : May (List Nat)) : ReturnEncoding → Outcome
  | .words => Outcome.of r
  | .slice => Kernel.DynamicReturn.result cd (Outcome.of r)
  | .pair => Kernel.DynamicReturn.Pair.result cd (Outcome.of r)

structure Method where
  signature : String
  selector : BitVec 32
  params : List AbiParam
  encoding : ReturnEncoding
  handler : Call → ParamsType params → May (List Nat)

abbrev Result := May (List Nat)

-- Continuations preserve the order of the checks and the first revert.
def readTail (cd : Call) (w slot : Nat) (bytes legacy : Bool) :=
  if legacy then
    if bytes then abiBytes cd slot else abiUintArray cd slot
  else abiTailAt cd 4 slot (if bytes then fun n => wmul n 32 else id) w

def readParam (cd : Call) (w slot : Nat) : (p : AbiParam) → (p.Value → Result) → Result
  | .tail elem legacy, k => (readTail cd w slot elem.isNone legacy).bind k
  | .tuple _ _ true, k => (abiPointer cd 4 slot w).bind k
  | .tuple _ _ false, k => k (wadd 4 (wmul slot 32))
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

def readParams (cd : Call) (w : Nat) : (ps : List AbiParam) → Nat → (ParamsType ps → Result) → Result
  | [], _, k => k ()
  | p :: ps, i, k => readParam cd w i p fun x => readParams cd w ps (i+p.width) fun xs => k (x,xs)

def Method.invoke (m : Method) (cd : Call) := readParams cd (width m.params) m.params 0 (m.handler cd)

-- A final dynamic slot is already protected by its decoder. Earlier
-- offsets also have to clear the rest of the enclosing head.
def overlaps (cd : Call) (w : Nat) : List AbiParam → Nat → List Nat
  | [], _ => []
  | p :: ps, i =>
    let rest := overlaps cd w ps (i + p.width)
    if p.dynamic && i + 1 < w then wlt (argWord cd i) (32*w) :: rest else rest

def arm (cd : Call) (minimum : Nat) (m : Method) : Result :=
  let w := width m.params
  let checks := overlaps cd w m.params 0 ++
    (if w = minimum then [] else [wlt (dataSize cd) (4 + 32*w)])
  match checks with
  | [] => m.invoke cd
  | h :: t => if t.foldl wor h ≠ 0 then .error [] else m.invoke cd

def dispatchList (cd : Call) (minimum : Nat) : List Method → Result
  | [] => .error []
  | m :: ms =>
    if weq (selector cd) m.selector.toNat ≠ 0 then arm cd minimum m
    else dispatchList cd minimum ms

def single (cd : Call) (m : Method) : Result :=
  let w := width m.params
  let flag := (overlaps cd w m.params 0).foldl (fun a b => wand a (wiszero b))
    (matchSelector cd m.selector.toNat w)
  if flag ≠ 0 then m.invoke cd else .error []

def dispatch (methods : List Method) (cd : Call) : Result :=
  match methods with
  | [] => .error []
  | [m] => single cd m
  | m :: n :: ms =>
    let minimum := ((n :: ms).map (width ·.params)).foldl min (width m.params)
    if minimum = 0 then
      if wand (wiszero (callValue cd)) (wiszero (wlt (dataSize cd) 4)) ≠ 0 then
        dispatchList cd minimum methods
      else .error []
    else if wor (callValue cd) (wlt (dataSize cd) (4 + 32 * minimum)) ≠ 0 then .error []
    else dispatchList cd minimum methods

end Tarn.ABI
