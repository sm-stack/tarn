/-! Canonical Solidity ABI encoding and strict decoding shared by Tarn and the EVM bridge. -/
namespace SolidityABI
inductive AbiType where
  | uint (bits : Nat) | int (bits : Nat) | address | bool
  | fixedBytes (n : Nat) | bytes | string
  | fixedArray (t : AbiType) (n : Nat) | dynArray (t : AbiType)
  | tuple (ts : List AbiType)

def AbiType.uint256 := AbiType.uint 256
def AbiType.bytes32 := AbiType.fixedBytes 32

-- Integers and addresses use the unsigned image of the full EVM word.
inductive AbiValue where
  | num (word : Nat) | flag (b : Bool) | bytes (b : ByteArray)
  | seq (items : List AbiValue)

abbrev Bytes := List UInt8
def pack (b : Bytes) : ByteArray := ⟨b.toArray⟩
def be (n x : Nat) : Bytes := (List.range n).reverse.map fun i => (x / 256 ^ i).toUInt8
def number (b : Bytes) := b.foldl (fun n x => 256*n + x.toNat) 0
def encodeWord (x : Nat) := pack (be 32 x)
def pad (n : Nat) := List.replicate ((32 - n % 32) % 32) (0 : UInt8)

-- A reader produces a candidate and its remaining input. Only exact
-- re-encoding of a valid candidate authorizes a successful decode.
structure Codec where
  dynamic : Bool
  width : Nat
  put : AbiValue → Option Bytes
  read : Bytes → AbiValue × Bytes

def scalar (ok : Nat → Bool) : Codec :=
  ⟨false, 32, fun
    | .num x => if x < 2^256 ∧ ok x then some (be 32 x) else none
    | _ => none,
    fun b => (.num (number (b.take 32)), b.drop 32)⟩

def flag : Codec :=
  ⟨false, 32, fun
    | .flag v => some (be 32 v.toNat)
    | _ => none,
    fun b => (.flag (number (b.take 32) == 1), b.drop 32)⟩

def blob (fixed : Option Nat) : Codec :=
  ⟨fixed.isNone, 32, fun
    | .bytes a =>
      if a.size < 2^256 ∧ fixed.getD a.size = a.size then
        some ((if fixed.isNone then be 32 a.size else []) ++ (a.data.toList ++ pad a.size))
      else none
    | _ => none,
    fun b =>
      let n := fixed.getD (number (b.take 32))
      let body := if fixed.isNone then b.drop 32 else b
      (.bytes (pack (body.take n)), (body.drop n).drop (pad n).length)⟩

def headSize (cs : List Codec) := (cs.map Codec.width).sum

-- The offset starts at the total head size and advances only for tails.
def write : List Codec → List AbiValue → Nat → Option (Bytes × Bytes)
  | [], [], _ => some ([], [])
  | c :: cs, v :: vs, off => do
    let b ← c.put v
    if c.dynamic then
      guard (off < 2^256)
      let (h,t) ← write cs vs (off + b.length)
      return (be 32 off ++ h, b ++ t)
    else
      let (h,t) ← write cs vs off
      return (b ++ h, t)
  | _, _, _ => none

def readFields : List Codec → Bytes → Bytes → List AbiValue × Bytes
  | [], _, t => ([], t)
  | c :: cs, h, t =>
    let (v,r) := c.read (if c.dynamic then t else h)
    let (vs,endBytes) := readFields cs (h.drop c.width) (if c.dynamic then r else t)
    (v :: vs, endBytes)

def putFields (cs : List Codec) (vs : List AbiValue) :=
  (write cs vs (headSize cs)).map fun (h,t) => h ++ t

def getFields (cs : List Codec) (b : Bytes) :=
  readFields cs b (b.drop (headSize cs))

def group (cs : List Codec) : Codec :=
  let dyn := cs.any Codec.dynamic
  ⟨dyn, if dyn then 32 else headSize cs, fun
    | .seq vs => putFields cs vs
    | _ => none,
    fun b => let (vs,r) := getFields cs b; (.seq vs,r)⟩

def arrayOf (c : Codec) : Codec :=
  ⟨true, 32, fun
    | .seq vs => do
      guard (vs.length < 2^256)
      let b ← putFields (List.replicate vs.length c) vs
      guard (vs.length ≤ b.length)
      return be 32 vs.length ++ b
    | _ => none,
    fun b =>
      let body := b.drop 32
      let n := min (number (b.take 32)) body.length
      let (vs,r) := getFields (List.replicate n c) body
      (.seq vs,r)⟩

def bitsOK (n : Nat) : Bool := 8 ≤ n && n ≤ 256 && n % 8 == 0

mutual
def codec : AbiType → Option Codec
  | .uint n => if bitsOK n then some (scalar (· < 2^n)) else none
  | .int n => if bitsOK n then
      some (scalar fun x => x < 2^(n-1) || x ≥ 2^256 - 2^(n-1)) else none
  | .address => some (scalar (· < 2^160))
  | .bool => some flag
  | .fixedBytes n => if 1 ≤ n ∧ n ≤ 32 then some (blob (some n)) else none
  | .bytes | .string => some (blob none)
  | .fixedArray t n => if n > 0 then (codec t).map (fun c => group (List.replicate n c)) else none
  | .dynArray t => (codec t).map arrayOf
  | .tuple ts => if ts.isEmpty then none else (codecs ts).map group

def codecs : List AbiType → Option (List Codec)
  | [] => some []
  | t :: ts => return (← codec t) :: (← codecs ts)
end

def encode? (ts : List AbiType) (vs : List AbiValue) :=
  (codecs ts).bind fun cs => putFields cs vs

def WellFormed (ts : List AbiType) (vs : List AbiValue) := (encode? ts vs).isSome = true

def encodeTuple (ts : List AbiType) (vs : List AbiValue) :=
  pack ((encode? ts vs).getD [])

def encodeCall (sel : BitVec 32) (ts : List AbiType) (vs : List AbiValue) :=
  pack (be 4 sel.toNat ++ (encodeTuple ts vs).data.toList)

def decodeTuple (ts : List AbiType) (b : ByteArray) : Option (List AbiValue) := do
  let cs ← codecs ts
  let vs := (getFields cs b.data.toList).1
  let expected ← putFields cs vs
  guard (expected = b.data.toList)
  return vs

def decodeCall (sel : BitVec 32) (ts : List AbiType) (b : ByteArray) := do
  guard (b.data.toList.take 4 = be 4 sel.toNat)
  decodeTuple ts (pack (b.data.toList.drop 4))

end SolidityABI
