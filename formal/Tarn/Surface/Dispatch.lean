/- Executable ABI semantics. The reader may specialize a closed table,
   provided the kernel checks equality with this interpreter. -/
import Tarn.Surface.AbiRead
import Tarn.Surface.Types
import Tarn.Surface.Return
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

structure MethodOf (α : Type) where
  selector : BitVec 32
  params : List AbiParam
  handler : Call → ParamsType params → May α
  payable : Bool := false

abbrev Method := MethodOf (List Nat)
abbrev Method.selector (m : Method) := MethodOf.selector m

/-- A closed nonpayable table can fuse the common checks. With a fallback,
    check payment only after selecting a method. Decoder failures never
    reach the fallback. -/
inductive Policy (α : Type) where
  | nonpayable
  | perMethod (fallback : May α)

variable {α : Type}

abbrev Result := May (List Nat)

-- Continuations preserve the order of the checks and the first revert.
def readTail (cd : Call) (w slot : Nat) (bytes legacy : Bool) :=
  if legacy then
    if bytes then abiBytes cd slot else abiUintArray cd slot
  else abiTailAt cd 4 slot (if bytes then fun n => wmul n 32 else id) w

def readParam (cd : Call) (w slot : Nat) : (p : AbiParam) → (p.Value → May α) → May α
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

def readParams (cd : Call) (w : Nat) : (ps : List AbiParam) → Nat → (ParamsType ps → May α) → May α
  | [], _, k => k ()
  | p :: ps, i, k => readParam cd w i p fun x => readParams cd w ps (i+p.width) fun xs => k (x,xs)

def MethodOf.invoke (m : MethodOf α) (cd : Call) := readParams cd (width m.params) m.params 0 (m.handler cd)

-- A final dynamic slot is already protected by its decoder. Earlier
-- offsets also have to clear the rest of the enclosing head.
def overlaps (cd : Call) (w : Nat) : List AbiParam → Nat → List Nat
  | [], _ => []
  | p :: ps, i =>
    let rest := overlaps cd w ps (i + p.width)
    if p.dynamic && i + 1 < w then wlt (argWord cd i) (32*w) :: rest else rest

def arm (cd : Call) (minimum : Nat) (m : MethodOf α) : May α :=
  let w := width m.params
  let checks := overlaps cd w m.params 0 ++
    (if w = minimum then [] else [wlt (dataSize cd) (4 + 32*w)])
  match checks with
  | [] => m.invoke cd
  | h :: t => if t.foldl wor h ≠ 0 then .error [] else m.invoke cd

def selectMethod (cd : Call) (hit : MethodOf α → May α) (miss : May α) :
    List (MethodOf α) → May α
  | [] => miss
  | m :: ms =>
    if weq (selector cd) m.selector.toNat ≠ 0 then hit m
    else selectMethod cd hit miss ms

def dispatchList (cd : Call) (minimum : Nat) :=
  selectMethod (α := α) cd (arm cd minimum) (.error [])

def paidArm (cd : Call) (m : MethodOf α) : May α :=
  if m.payable || callValue cd == 0 then arm cd 0 m else .error []

def single (cd : Call) (m : MethodOf α) : May α :=
  let w := width m.params
  let flag := (overlaps cd w m.params 0).foldl (fun a b => wand a (wiszero b))
    (matchSelector cd m.selector.toNat w)
  if flag ≠ 0 then m.invoke cd else .error []

def closed (methods : List (MethodOf α)) (cd : Call) : May α :=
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

def dispatch (methods : List (MethodOf α)) (cd : Call)
    (policy : Policy α := .nonpayable) : May α :=
  match policy with
  | .nonpayable => closed methods cd
  | .perMethod fallback =>
    if 4 ≤ dataSize cd then selectMethod cd (paidArm cd) fallback methods else fallback

/- Statement definitions for canonical inputs and successful dispatch. -/
open SolidityABI

/-- Check the entire exported table independently of any argument values. -/
def layoutsOK (ms : List (MethodOf α)) : Bool :=
  ms.all fun m => m.params.all fun p =>
    match codec p.toAbiType with
    | none => false
    | some c => c.width == 32 * p.width && c.dynamic == p.dynamic && 0 < p.width

def callOf (chain : Chain) (b : ByteArray) : Call :=
  ⟨fun i => (b.data.toList.map UInt8.toNat).getD i 0, b.size, 0, chain⟩

def At (cd : Call) (i : Nat) (bs : Bytes) : Prop :=
  bytesAt cd.data i bs.length = bs.map UInt8.toNat

def Distinct (ms : List (MethodOf α)) := ms.Pairwise fun a b => a.selector ≠ b.selector

-- On arbitrary calldata the decoder can accept padding or trailing bytes.
-- Describe the actual word and slice reads, without requiring re-encoding.
inductive Decodes (cd : Call) (w : Nat) : (ps : List AbiParam) → Nat → ParamsType ps → Prop
  | nil (i) : Decodes cd w [] i ()
  | cons {p ps i} {x : AbiParam.Value p} {xs : ParamsType ps}
      (head : ∀ {β : Type} (k : p.Value → May β), readParam cd w i p k = k x)
      (rest : Decodes cd w ps (i+p.width) xs) :
      Decodes cd w (p :: ps) i (x,xs)

def Via (cd : Call) (m : Method) (out : List Nat) : Prop :=
  selector cd = m.selector.toNat ∧ callValue cd = 0 ∧
  4 + 32 * width m.params ≤ dataSize cd ∧
  ∃ xs, Decodes cd (width m.params) m.params 0 xs ∧ m.handler cd xs = .ok out

def AbiParam.body (p : AbiParam) (v : AbiValue) : Bytes :=
  ((codec p.toAbiType).bind (·.put v)).getD []

def count : AbiValue → Nat
  | .bytes b => b.size
  | .seq vs => vs.length
  | _ => 0

def AbiParam.value (i off : Nat) (v : AbiValue) : (p : AbiParam) → p.Value
  | .tail .. => (36+off, count v)
  | .tuple _ _ d => if d then 4+off else 4+32*i
  | p@(.uint256) => Word256.ofNat (number (p.body v))
  | p@(.bytes32) => Word256.ofNat (number (p.body v))
  | p@(.nat _) => number (p.body v)
  | p@(.bool) => decide (number (p.body v) = 1)
  | p@(.address) => Address.ofWord (number (p.body v))
  | p@(.int _) => ⟨number (p.body v) % W, Kernel.mod_W_lt _⟩
  | p@(@AbiParam.field _ _) => Fp.ofWord (number (p.body v))

def AbiParam.tailSize (p : AbiParam) (v : AbiValue) :=
  if p.dynamic then (p.body v).length else 0

def argsAt : (ps : List AbiParam) → List AbiValue → Nat → Nat → ParamsType ps
  | [], _, _, _ => ()
  | p :: ps, vs, i, off =>
    let v := vs.headD (.num 0)
    (p.value i off v, argsAt ps vs.tail (i+p.width) (off+p.tailSize v))

def decodeArgs (ps : List AbiParam) (vs : List AbiValue) :=
  argsAt ps vs 0 (32 * width ps)

-- Conditions on the encoded value alone. A field has a narrower range
-- than its uint256 wire type. Arrays need one complete head per element.
def AbiParam.range (v : AbiValue) (b : Bytes) : AbiParam → Prop
  | .tail e _ => b = be 32 (count v) ++ b.drop 32 ∧ count v < W ∧
      count v ≤ (b.drop 32).length / 32 * (if e.isNone then 32 else 1)
  | .bool => number b < 2
  | .address => number b < 1 <<< 160
  | @AbiParam.field p _ => number b < p
  | .int bits => bits < 256 → signedFits (number b) bits ≠ 0
  | _ => True

structure Fits (p : AbiParam) (v : AbiValue) : Prop where
  codec_ok : ∃ c, codec p.toAbiType = some c ∧ c.put v = some (p.body v) ∧
    c.width = 32*p.width ∧ c.dynamic = p.dynamic
  positive : 0 < p.width
  aligned : (p.body v).length % 32 = 0
  size : (if p.dynamic then 32 else (p.body v).length) = 32*p.width
  range : p.range v (p.body v)

def Valid : List AbiParam → List AbiValue → Prop
  | [], [] => True
  | p :: ps, v :: vs => Fits p v ∧ Valid ps vs
  | _, _ => False

def abiTypes (ps : List AbiParam) := ps.map AbiParam.toAbiType

/-- Each static body starts at its head slot. Each dynamic body starts
    at the tail cursor, including the length word for bytes and arrays. -/
def Bodies (cd : Call) : List AbiParam → List AbiValue → Nat → Nat → Prop
  | [], [], _, _ => True
  | p :: ps, v :: vs, i, off =>
    At cd (if p.dynamic then 4+off else 4+32*i) (p.body v) ∧
    Bodies cd ps vs (i+p.width) (off+p.tailSize v)
  | _, _, _, _ => False

def MethodOf.input (m : MethodOf α) (chain : Chain) (vs : List AbiValue)
    (value : Nat := 0) : Call :=
  { callOf chain (encodeCall m.selector (abiTypes m.params) vs) with value }

structure Canonical (m : MethodOf α) (vs : List AbiValue) : Prop where
  valid : Valid m.params vs
  encoded : WellFormed (abiTypes m.params) vs
  size : (encodeCall m.selector (abiTypes m.params) vs).size < W

end Tarn.ABI
